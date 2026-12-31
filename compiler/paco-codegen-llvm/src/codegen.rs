use std::collections::{HashMap, HashSet};

use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::intrinsics::Intrinsic;
use inkwell::module::{Linkage, Module};
use inkwell::passes::PassBuilderOptions;
use inkwell::targets::{
    CodeModel, FileType, InitializationConfig, RelocMode, Target as LlvmTarget, TargetMachine, TargetTriple,
};
use inkwell::types::{BasicMetadataTypeEnum, BasicType, BasicTypeEnum, FunctionType, IntType};
use inkwell::values::{BasicMetadataValueEnum, BasicValue, BasicValueEnum, FunctionValue, IntValue, PointerValue};
use inkwell::{AddressSpace, AtomicOrdering, AtomicRMWBinOp, FloatPredicate, IntPredicate, OptimizationLevel};

use crate::c_struct::Callee;
use paco_mir::generator::GeneratorFrame;
use paco_mir::glue::{
    CELL_COUNT_OFFSET, CELL_LOCK, CELL_LOCK_OFFSET, CELL_POISONED_BIT, CELL_UNLOCK, CELL_VALUE_OFFSET, CELL_WRITER,
    CLOSURE_HEADER, CellUnlock, MAX_REGISTER_OWNERS, SLICE_DATA_OFFSET, SLICE_LEN_OFFSET, STATIC_ENV_COUNT,
    VTABLE_HEADER, boxed, crosses_tasks, element_size,
};
use paco_mir::placement::Placement;
use paco_mir::{
    ALLOCATOR_ALIGN, BOX_NEW, BasicBlockId, BinOp, Body, CAbi, Constant, Local, MathOp, ObjectFile, Operand, Place,
    Profile, Rvalue, SigAbi, Statement, Target, Terminator, TypeLayouts, UnOp,
};
use paco_types::{FloatWidth, IntWidth, Type};

use crate::generator::Suspended;

/// The runtime entry points every program may call, with their parameter
/// count and whether they return a status (`i32`), a pointer (`i64`) or
/// nothing. Matches `paco-runtime-ffi`'s `extern "C"` functions.
const FFI_FUNCTIONS: &[(&str, usize, FfiReturn)] = &[
    ("paco_rt_channel", 6, FfiReturn::None),
    ("paco_rt_send", 2, FfiReturn::Status),
    ("paco_rt_recv", 2, FfiReturn::Status),
    ("paco_rt_sender_close", 1, FfiReturn::None),
    ("paco_rt_receiver_close", 1, FfiReturn::None),
    ("paco_rt_join", 4, FfiReturn::Status),
    ("paco_rt_spawn", 4, FfiReturn::Pointer),
    ("paco_rt_spawn_blocking", 4, FfiReturn::Pointer),
    ("paco_rt_start_task", 0, FfiReturn::None),
    ("paco_calloc", 2, FfiReturn::Pointer),
    ("paco_rt_select", 3, FfiReturn::Pointer),
    ("paco_calloc_aligned", 4, FfiReturn::Pointer),
];

#[derive(Clone, Copy)]
enum FfiReturn {
    None,
    Status,
    Pointer,
}

/// Buffers bodies; `finish` lowers them all into one LLVM module.
pub struct LlvmBackend<'a> {
    bodies: Vec<(String, Body)>,
    imports: Vec<(String, Body)>,
    externs: Vec<(String, Vec<Type>, Type)>,
    layouts: &'a TypeLayouts<'a>,
    sources: Option<&'a paco_span::SourceMap>,
}

impl<'a> LlvmBackend<'a> {
    pub fn new(externs: Vec<(String, Vec<Type>, Type)>, layouts: &'a TypeLayouts<'a>) -> Self {
        Self { bodies: Vec::new(), imports: Vec::new(), externs, layouts, sources: None }
    }

    /// Resolves panic locations against `sources`.
    pub fn with_sources(mut self, sources: &'a paco_span::SourceMap) -> Self {
        self.sources = Some(sources);
        self
    }

    /// The optimized LLVM IR text `finish` would compile.
    pub fn ir(&self, target: &Target) -> Result<String, String> {
        let context = Context::create();
        let (module, _) = self.build(&context, target)?;
        Ok(module.print_to_string().to_string())
    }

    fn build<'ctx>(&self, context: &'ctx Context, target: &Target) -> Result<(Module<'ctx>, TargetMachine), String> {
        let machine = target_machine(target)?;
        let module = context.create_module("paco");
        module.set_triple(&machine.get_triple());
        module.set_data_layout(&machine.get_target_data().get_data_layout());
        let locator = self.sources.map(paco_mir::SourceLocator::new);
        let mut generator =
            Generator::new(context, &module, self.layouts, locator.as_ref(), target.profile == Profile::Debug);
        generator.declare(&self.bodies, &self.imports, &self.externs);
        crate::glue::build(&mut generator, &self.bodies, &self.imports);
        generator.frames = self
            .bodies
            .iter()
            .filter(|(_, body)| body.generator_params.is_some())
            .map(|(name, body)| {
                let frame = GeneratorFrame::of(body, self.layouts, |ty| generator.glue.contains_key(ty));
                (name.clone(), std::rc::Rc::new(frame))
            })
            .collect();
        for (name, body) in &self.bodies {
            generator.define(name, body);
        }
        generator.add_function_attributes();
        generator.finish_debug_info();
        if let Some((_, entry)) = self.bodies.iter().find(|(name, _)| name == paco_mir::ENTRY_SYMBOL) {
            let flag = module.add_global(context.i8_type(), None, paco_mir::ENTRY_RETURNS_VALUE_SYMBOL);
            flag.set_initializer(&context.i8_type().const_int((entry.return_ty != Type::Unit) as u64, false));
            flag.set_constant(true);
        }
        if target.triple.as_deref().unwrap_or(std::env::consts::OS).contains("linux") {
            // A section per function lets `--gc-sections` drop the ones nothing
            // calls, and the parts of the runtime only they use.
            for (name, _) in &self.bodies {
                if let Some(function) = module.get_function(name) {
                    function.as_global_value().set_section(Some(&format!(".text.{name}")));
                }
            }
        }
        module.verify().map_err(|error| format!("invalid LLVM module: {}", error.to_string()))?;
        if target.profile == Profile::Release {
            module
                .run_passes("default<O3>", &machine, PassBuilderOptions::create())
                .map_err(|error| format!("LLVM optimization failed: {}", error.to_string()))?;
        }
        Ok((module, machine))
    }
}

impl paco_mir::Backend for LlvmBackend<'_> {
    fn lower_body(&mut self, name: &str, body: &Body) -> Result<(), String> {
        self.bodies.push((name.to_string(), body.clone()));
        Ok(())
    }

    fn declare_body(&mut self, name: &str, body: &Body) -> Result<(), String> {
        self.imports.push((name.to_string(), body.clone()));
        Ok(())
    }

    fn finish(self, target: &Target) -> Result<ObjectFile, String> {
        let context = Context::create();
        let (module, machine) = self.build(&context, target)?;
        let buffer = machine
            .write_to_memory_buffer(&module, FileType::Object)
            .map_err(|error| format!("LLVM object emission failed: {}", error.to_string()))?;
        Ok(buffer.as_slice().to_vec())
    }
}

const MACOS_DEPLOYMENT_TARGET: &str = "11.0";

fn target_machine(target: &Target) -> Result<TargetMachine, String> {
    let config = InitializationConfig::default();
    LlvmTarget::initialize_x86(&config);
    LlvmTarget::initialize_aarch64(&config);
    let triple = match &target.triple {
        Some(triple) => match triple.strip_suffix("-apple-darwin") {
            Some(arch) => TargetTriple::create(&format!("{arch}-apple-macosx{MACOS_DEPLOYMENT_TARGET}")),
            None => TargetTriple::create(triple),
        },
        None => TargetMachine::get_default_triple(),
    };
    let name = triple.as_str().to_string_lossy().into_owned();
    let llvm_target = LlvmTarget::from_triple(&triple)
        .map_err(|error| format!("unsupported target triple `{name}`: {}", error.to_string()))?;
    let level = match target.profile {
        Profile::Release => OptimizationLevel::Aggressive,
        Profile::Debug => OptimizationLevel::None,
    };
    llvm_target
        .create_target_machine(&triple, "generic", "", level, RelocMode::PIC, CodeModel::Default)
        .ok_or_else(|| format!("unsupported target triple `{name}`"))
}

#[derive(Clone, Copy)]
enum Storage<'ctx> {
    Unit,
    /// A scalar whose value is itself used as an address by places rooted
    /// at it (a borrow, or a struct/enum handle).
    Register(PointerValue<'ctx>, BasicTypeEnum<'ctx>),
    /// A scalar that is borrowed: places rooted at it address its slot.
    Stack(PointerValue<'ctx>, BasicTypeEnum<'ctx>),
    Aggregate(PointerValue<'ctx>, u64),
}

pub(crate) struct Generator<'ctx, 'm, 'a> {
    pub(crate) context: &'ctx Context,
    pub(crate) module: &'m Module<'ctx>,
    pub(crate) builder: Builder<'ctx>,
    pub(crate) layouts: &'a TypeLayouts<'a>,
    pub(crate) glue: HashMap<Type, (FunctionValue<'ctx>, FunctionValue<'ctx>)>,
    params: HashMap<String, Vec<Type>>,
    /// The layout of each generator, by its resume function.
    pub(crate) frames: HashMap<String, std::rc::Rc<GeneratorFrame>>,
    /// The convention C uses on the target.
    pub(crate) convention: CAbi,
    /// The functions that pass a struct to C, or take one from it, by value.
    c_abis: HashMap<String, SigAbi>,
    strings: HashMap<String, PointerValue<'ctx>>,
    locator: Option<&'a paco_mir::SourceLocator<'a>>,
    frame_pointers: bool,
    c_strings: HashMap<String, PointerValue<'ctx>>,
    locations: Vec<(Vec<Location<'ctx>>, Location<'ctx>)>,
    here: std::cell::Cell<Location<'ctx>>,
    /// The block and statement being compiled.
    position: std::cell::Cell<(usize, usize)>,
    /// Where the function being defined can panic.
    table: std::cell::RefCell<paco_mir::LocationTable<PointerValue<'ctx>>>,
    /// Stands for `table` in the code until `define_table` writes it.
    table_address: std::cell::Cell<Option<inkwell::values::GlobalValue<'ctx>>>,
    debug_info: Option<DebugInfo<'ctx>>,
    /// The current function's unwind block, made when first needed: it runs
    /// the drops the function owes and returns, for a task unwinding (#144).
    unwind: std::cell::Cell<Option<BasicBlock<'ctx>>>,
    /// Set while the unwind block is emitted: its drops check nothing.
    cleaning: std::cell::Cell<bool>,
}

struct DebugInfo<'ctx> {
    builder: inkwell::debug_info::DebugInfoBuilder<'ctx>,
    unit: inkwell::debug_info::DICompileUnit<'ctx>,
    files: HashMap<String, inkwell::debug_info::DIFile<'ctx>>,
    scope: Option<inkwell::debug_info::DIScope<'ctx>>,
}

type Location<'ctx> = (Option<PointerValue<'ctx>>, u32, u32);

const PANIC_MESSAGES: [&str; 10] = [
    "negative slice length",
    "division by zero",
    "remainder by zero",
    "attempt to divide with overflow",
    "attempt to add with overflow",
    "attempt to subtract with overflow",
    "attempt to multiply with overflow",
    "attempt to negate with overflow",
    "attempt to shift left with overflow",
    "attempt to shift right with overflow",
];

/// The builtins a call to which becomes a call to the runtime's `paco_<name>`.
const RUNTIME_INTRINSICS: [&str; 79] = [
    "string_len_bytes",
    "string_next_char_boundary",
    "string_char_at",
    "string_byte_at",
    "string_slice_utf8",
    "fs_read_to_string",
    "fs_write_string",
    "stdin_read_to_string",
    "stdin_read_line",
    "stderr_write",
    "stdout_write_string",
    "stdout_write_bytes",
    "stdout_flush",
    "stderr_write_string",
    "string_concat",
    "string_join",
    "int_to_string",
    "uint_to_string",
    "bool_to_string",
    "float_to_string",
    "float_to_fixed",
    "char_to_string",
    "arg_count",
    "arg_at",
    "string_as_bytes",
    "string_to_bytes",
    "string_from_bytes",
    "bytes_write_string",
    "string_hash",
    "string_parse_float",
    "slice_sort",
    "rt_sleep_ns",
    "rt_monotonic_ns",
    "rt_wall_ns",
    "rt_scope_open",
    "rt_scope_select",
    "rt_scope_limit",
    "rt_scope_deadline",
    "rt_scope_cancel",
    "rt_scope_wait",
    "rt_scope_close",
    "rt_cancelled",
    "rt_wait_fd",
    "rt_exit",
    "rt_tcp_listen",
    "rt_tcp_port",
    "rt_tcp_stop_listening",
    "rt_tcp_connect",
    "rt_tcp_accept",
    "rt_tcp_read",
    "rt_tcp_read_string",
    "rt_tcp_write",
    "rt_tcp_set_deadline",
    "rt_tcp_close",
    "rt_tls_start",
    "rt_fs_read",
    "rt_fs_write",
    "rt_fs_list",
    "rt_fs_create_dir",
    "rt_fs_create_new_dir",
    "rt_fs_remove_file",
    "rt_fs_remove_dir_all",
    "rt_fs_rename",
    "rt_fs_metadata",
    "rt_fs_canonical",
    "rt_fs_set_executable",
    "rt_process_run",
    "rt_process_replace",
    "rt_env_var",
    "rt_env_current_dir",
    "rt_env_current_exe",
    "rt_env_os",
    "rt_env_arch",
    "rt_path_join",
    "rt_path_is_absolute",
    "rt_path_part",
    "rt_path_split_list",
    "rt_os_error_kind",
    "rt_os_error_message",
];

pub(crate) struct Frame<'ctx, 'b> {
    pub(crate) body: &'b Body,
    pub(crate) function: FunctionValue<'ctx>,
    pub(crate) entry: BasicBlock<'ctx>,
    pub(crate) blocks: Vec<BasicBlock<'ctx>>,
    locals: Vec<Storage<'ctx>>,
    flags: Vec<Option<PointerValue<'ctx>>>,
    pub(crate) sret: Option<PointerValue<'ctx>>,
    /// How the function crosses the C boundary, if structs do so by value.
    pub(crate) c_abi: Option<SigAbi>,
    /// In the resume function of a generator.
    pub(crate) suspended: Option<Suspended<'ctx, 'b>>,
    placement: Placement,
}

impl<'ctx, 'm, 'a> Generator<'ctx, 'm, 'a> {
    fn new(
        context: &'ctx Context,
        module: &'m Module<'ctx>,
        layouts: &'a TypeLayouts<'a>,
        locator: Option<&'a paco_mir::SourceLocator<'a>>,
        frame_pointers: bool,
    ) -> Self {
        let mut generator = Self {
            context,
            module,
            builder: context.create_builder(),
            layouts,
            glue: HashMap::new(),
            params: HashMap::new(),
            frames: HashMap::new(),
            convention: CAbi::of(&module.get_triple().as_str().to_string_lossy()),
            c_abis: HashMap::new(),
            strings: HashMap::new(),
            locator,
            frame_pointers,
            c_strings: HashMap::new(),
            locations: Vec::new(),
            here: std::cell::Cell::new((None, 0, 0)),
            position: std::cell::Cell::new((0, 0)),
            table: Default::default(),
            table_address: std::cell::Cell::new(None),
            debug_info: None,
            unwind: std::cell::Cell::new(None),
            cleaning: std::cell::Cell::new(false),
        };
        if frame_pointers && locator.is_some() {
            let (builder, unit) = module.create_debug_info_builder(
                true,
                inkwell::debug_info::DWARFSourceLanguage::C,
                "paco",
                ".",
                "paco",
                false,
                "",
                0,
                "",
                inkwell::debug_info::DWARFEmissionKind::LineTablesOnly,
                0,
                false,
                false,
                "",
                "",
            );
            generator.debug_info = Some(DebugInfo { builder, unit, files: HashMap::new(), scope: None });
        }
        for message in PANIC_MESSAGES {
            generator.c_string(message);
        }
        let (ptr, i64_) = (generator.ptr().into(), generator.i64().into());
        for (name, params) in [
            ("paco_rt_panic", vec![ptr; 4]),
            ("paco_rt_panic_str", vec![ptr; 4]),
            ("paco_rt_panic_bounds", vec![i64_, i64_, ptr, ptr, ptr]),
            ("paco_rt_panic_range", vec![i64_, i64_, i64_, ptr, ptr, ptr]),
        ] {
            let function = module.add_function(name, generator.fn_type(&params, None), Some(Linkage::External));
            let cold = inkwell::attributes::Attribute::get_named_enum_kind_id("cold");
            function.add_attribute(inkwell::attributes::AttributeLoc::Function, context.create_enum_attribute(cold, 0));
        }
        let count = module.add_global(context.i32_type(), None, "paco_rt_unwinding_count");
        count.set_linkage(Linkage::External);
        module.add_function("paco_rt_unwinding", context.i32_type().fn_type(&[], false), Some(Linkage::External));
        for name in ["paco_rt_cleanup_begin", "paco_rt_cleanup_end"] {
            module.add_function(name, context.void_type().fn_type(&[], false), Some(Linkage::External));
        }
        generator
    }

    fn c_string(&mut self, text: &str) -> PointerValue<'ctx> {
        if let Some(pointer) = self.c_strings.get(text) {
            return *pointer;
        }
        let bytes = self.context.const_string(text.as_bytes(), true);
        let global = self.module.add_global(bytes.get_type(), None, "");
        global.set_initializer(&bytes);
        global.set_constant(true);
        global.set_linkage(Linkage::Private);
        let pointer = global.as_pointer_value();
        self.c_strings.insert(text.to_string(), pointer);
        pointer
    }

    fn locate(&mut self, span: paco_span::Span) -> Location<'ctx> {
        match self.locator.and_then(|locator| locator.locate(span)) {
            Some((file, line, column)) => (Some(self.c_string(file)), line, column),
            None => (None, 0, 0),
        }
    }

    fn add_function_attributes(&self) {
        let mut attributes = Vec::new();
        if self.frame_pointers {
            attributes.push(self.context.create_string_attribute("frame-pointer", "all"));
        }
        // A frame larger than the guard page below the stack must not step
        // over it. On Windows LLVM probes such frames without being asked.
        if !self.module.get_triple().as_str().to_string_lossy().contains("windows") {
            attributes.push(self.context.create_string_attribute("probe-stack", "inline-asm"));
        }
        for function in self.module.get_functions().filter(|function| function.count_basic_blocks() > 0) {
            for attribute in &attributes {
                function.add_attribute(inkwell::attributes::AttributeLoc::Function, *attribute);
            }
        }
    }

    fn finish_debug_info(&mut self) {
        let Some(debug) = &self.debug_info else { return };
        debug.builder.finalize();
        let i32_ = self.context.i32_type();
        self.module.add_basic_value_flag(
            "Debug Info Version",
            inkwell::module::FlagBehavior::Warning,
            i32_.const_int(3, false),
        );
        self.module.add_basic_value_flag(
            "Dwarf Version",
            inkwell::module::FlagBehavior::Warning,
            i32_.const_int(4, false),
        );
    }

    /// Attaches a subprogram for `body` to `function` and sets the location
    /// instructions get until the first statement.
    fn begin_debug_scope(&mut self, name: &str, function: FunctionValue<'ctx>, body: &Body) {
        let Some(debug) = &mut self.debug_info else { return };
        let Some((file, line, column)) = self.locator.and_then(|locator| locator.locate(body.span)) else {
            debug.scope = None;
            return;
        };
        let unit_file = debug.unit.get_file();
        let file = *debug.files.entry(file.to_string()).or_insert_with(|| debug.builder.create_file(file, ""));
        let signature = debug.builder.create_subroutine_type(unit_file, None, &[], 0);
        use inkwell::debug_info::AsDIScope;
        let subprogram = debug.builder.create_function(
            debug.unit.as_debug_info_scope(),
            if name == paco_mir::ENTRY_SYMBOL { "main" } else { name },
            Some(name),
            file,
            line,
            signature,
            false,
            true,
            line,
            0,
            false,
        );
        function.set_subprogram(subprogram);
        debug.scope = Some(subprogram.as_debug_info_scope());
        self.set_debug_location(line, column);
    }

    fn set_debug_location(&self, line: u32, column: u32) {
        if let Some(DebugInfo { builder, scope: Some(scope), .. }) = &self.debug_info
            && line != 0
        {
            let location = builder.create_debug_location(self.context, line, column, *scope, None);
            self.builder.set_current_debug_location(location);
        }
    }

    /// The address of the current location's entry in the function's table,
    /// null when the location is unknown.
    fn location_address(&self) -> PointerValue<'ctx> {
        let (Some(file), line, column) = self.here.get() else { return self.ptr().const_null() };
        let index = self.table.borrow_mut().index(file, line, column);
        let table = self.table_address.get().unwrap_or_else(|| self.module.add_global(self.i8(), None, ""));
        self.table_address.set(Some(table));
        let offset = self.i64().const_int((index * paco_mir::LOCATION_SIZE) as u64, false);
        // SAFETY: `define_table` replaces `table` with an array that has the entry `index`.
        unsafe { table.as_pointer_value().const_gep(self.i8(), &[offset]) }
    }

    /// Writes the locations the function used as a global of its own.
    fn define_table(&self) {
        let Some(placeholder) = self.table_address.take() else { return };
        let i32_ = self.context.i32_type();
        let entry_ty = self.context.struct_type(&[self.ptr().into(), i32_.into(), i32_.into()], false);
        let table = self.table.take();
        let entries: Vec<_> = table
            .entries()
            .iter()
            .map(|(file, line, column)| {
                let position = [line, column].map(|value| i32_.const_int(u64::from(*value), false).into());
                entry_ty.const_named_struct(&[(*file).into(), position[0], position[1]])
            })
            .collect();
        let entries = entry_ty.const_array(&entries);
        let global = self.module.add_global(entries.get_type(), None, "");
        global.set_initializer(&entries);
        global.set_constant(true);
        global.set_linkage(Linkage::Private);
        placeholder.as_pointer_value().replace_all_uses_with(global.as_pointer_value());
        // SAFETY: nothing uses the placeholder any more.
        unsafe { placeholder.delete() };
    }

    /// Calls the runtime panic entry `name` with `leading` and the current
    /// location, then unwinds.
    fn panic_call(&self, name: &str, leading: &[BasicValueEnum<'ctx>]) {
        let location = self.location_address();
        let null = self.ptr().const_null();
        let frame = if self.frame_pointers {
            let intrinsic = Intrinsic::find("llvm.frameaddress")
                .expect("llvm.frameaddress")
                .get_declaration(self.module, &[self.ptr().into()])
                .expect("frameaddress declaration");
            self.call(intrinsic, &[self.context.i32_type().const_zero().into()]).expect("frame address")
        } else {
            null.into()
        };
        let function = match self.builder.get_insert_block().and_then(|block| block.get_parent()) {
            Some(function) if self.frame_pointers => function.as_global_value().as_pointer_value(),
            _ => null,
        };
        let mut args = leading.to_vec();
        args.extend([location.into(), frame, function.into()]);
        self.call(self.module.get_function(name).expect("panic entry declared"), &args);
        self.builder.build_unconditional_branch(self.unwind_block()).expect("br");
    }

    fn current_function(&self) -> FunctionValue<'ctx> {
        self.builder.get_insert_block().and_then(|block| block.get_parent()).expect("inside a function")
    }

    fn unwind_block(&self) -> BasicBlock<'ctx> {
        debug_assert!(!self.cleaning.get(), "the unwind block never unwinds");
        let block = self.unwind.get().unwrap_or_else(|| self.block(self.current_function()));
        self.unwind.set(Some(block));
        block
    }

    /// Branches to `unwinding` when the running task unwinds a panic, else
    /// to `otherwise`. The runtime is asked only while some task unwinds.
    pub(crate) fn branch_if_unwinding(&self, unwinding: BasicBlock<'ctx>, otherwise: BasicBlock<'ctx>) {
        let ask = self.block(self.current_function());
        let count = self.module.get_global("paco_rt_unwinding_count").expect("declared").as_pointer_value();
        let load = self.builder.build_load(self.context.i32_type(), count, "").expect("load");
        let instruction = load.as_instruction_value().expect("load instruction");
        instruction.set_alignment(4).expect("alignment");
        instruction.set_atomic_ordering(AtomicOrdering::Monotonic).expect("atomic");
        self.branch_if(load.into_int_value(), ask, otherwise);
        self.builder.position_at_end(ask);
        let unwinding_fn = self.module.get_function("paco_rt_unwinding").expect("declared");
        let answer = self.call(unwinding_fn, &[]).expect("returns whether the task unwinds");
        self.branch_if(answer.into_int_value(), unwinding, otherwise);
    }

    /// Leaves for the unwind block if the task is unwinding.
    pub(crate) fn check_unwinding(&self) {
        if self.cleaning.get() {
            return;
        }
        let resume = self.block(self.current_function());
        self.branch_if_unwinding(self.unwind_block(), resume);
        self.builder.position_at_end(resume);
    }

    pub(crate) fn call_cleanup(&self, name: &str) {
        self.call(self.module.get_function(name).expect("declared"), &[]);
    }

    /// Panics with `message` when `condition` holds, then continues in a
    /// fresh block.
    fn panic_if(&self, function: FunctionValue<'ctx>, condition: IntValue<'ctx>, message: &str) {
        let text = self.c_strings[message];
        self.fail_if(function, condition, |generator| generator.panic_call("paco_rt_panic_str", &[text.into()]));
    }

    fn fail_if(&self, function: FunctionValue<'ctx>, condition: IntValue<'ctx>, fail: impl FnOnce(&Self)) {
        let failed = self.block(function);
        let passed = self.block(function);
        self.branch_if(condition, failed, passed);
        self.builder.position_at_end(failed);
        fail(self);
        self.builder.position_at_end(passed);
    }

    pub(crate) fn i8(&self) -> IntType<'ctx> {
        self.context.i8_type()
    }

    pub(crate) fn i64(&self) -> IntType<'ctx> {
        self.context.i64_type()
    }

    pub(crate) fn ptr(&self) -> inkwell::types::PointerType<'ctx> {
        self.context.ptr_type(AddressSpace::default())
    }

    pub(crate) fn int(&self, value: i64) -> IntValue<'ctx> {
        self.i64().const_int(value as u64, true)
    }

    fn int_type(&self, width: IntWidth) -> IntType<'ctx> {
        match width.bytes() {
            1 => self.i8(),
            2 => self.context.i16_type(),
            4 => self.context.i32_type(),
            _ => self.i64(),
        }
    }

    pub(crate) fn llvm_ty(&self, ty: &Type) -> Option<BasicTypeEnum<'ctx>> {
        let context = self.context;
        Some(match ty {
            Type::Int(IntWidth::I8 | IntWidth::U8) | Type::Bool => context.i8_type().into(),
            Type::Int(IntWidth::I16 | IntWidth::U16) => context.i16_type().into(),
            Type::Int(IntWidth::I32 | IntWidth::U32) | Type::Char => context.i32_type().into(),
            Type::Int(IntWidth::I64 | IntWidth::U64) => context.i64_type().into(),
            Type::Float(width) => self.float_storage(*width),
            Type::Unit | Type::Never => return None,
            Type::Struct(..)
            | Type::Enum(..)
            | Type::Tuple(_)
            | Type::Array(_)
            | Type::Slice(_)
            | Type::String
            | Type::Borrow { .. }
            | Type::RawPointer { .. }
            | Type::Fn(..) => self.ptr().into(),
            other => panic!("codegen for this type is not implemented yet: {other:?}"),
        })
    }

    fn float_storage(&self, width: FloatWidth) -> BasicTypeEnum<'ctx> {
        match width {
            FloatWidth::F64 => self.context.f64_type().into(),
            FloatWidth::F32 => self.context.f32_type().into(),
            FloatWidth::F16 | FloatWidth::BF16 => self.context.i16_type().into(),
            FloatWidth::F8E4M3 | FloatWidth::F8E5M2 => self.context.i8_type().into(),
        }
    }

    pub(crate) fn is_real_aggregate(&self, ty: &Type) -> bool {
        matches!(ty, Type::Struct(name, _) if self.layouts.has_struct(name))
            || matches!(ty, Type::Enum(..) | Type::Tuple(_) | Type::Array(_) | Type::Slice(_) | Type::String)
            || paco_mir::is_view(ty)
    }

    fn size_align(&self, ty: &Type) -> (u64, u64) {
        match ty {
            Type::Struct(name, args) => {
                let layout = self.layouts.struct_layout(name, args);
                (layout.size, layout.align)
            }
            Type::Enum(name, args) => {
                let layout = self.layouts.enum_layout(name, args);
                (layout.size, layout.align)
            }
            Type::Tuple(items) => {
                let layout = self.layouts.tuple_layout(items);
                (layout.size, layout.align)
            }
            Type::Array(_) => self.layouts.size_align(ty),
            Type::Slice(_) | Type::String | Type::Borrow { .. } => (16, 8),
            other => panic!("not a real aggregate: {other:?}"),
        }
    }

    fn fn_type(&self, params: &[BasicTypeEnum<'ctx>], ret: Option<BasicTypeEnum<'ctx>>) -> FunctionType<'ctx> {
        let params: Vec<BasicMetadataTypeEnum<'ctx>> = params.iter().map(|ty| (*ty).into()).collect();
        match ret {
            Some(ret) => ret.fn_type(&params, false),
            None => self.context.void_type().fn_type(&params, false),
        }
    }

    fn body_fn_type(&self, body: &Body) -> FunctionType<'ctx> {
        let mut params = Vec::new();
        if self.is_real_aggregate(&body.return_ty) {
            params.push(self.ptr().into());
        }
        params.extend(body.locals[..body.param_count].iter().filter_map(|local| self.llvm_ty(&local.ty)));
        self.fn_type(&params, self.llvm_ty(&body.return_ty))
    }

    fn declare(
        &mut self,
        bodies: &[(String, Body)],
        imports: &[(String, Body)],
        externs: &[(String, Vec<Type>, Type)],
    ) {
        let i64_ty: BasicTypeEnum<'ctx> = self.i64().into();
        for (name, params, returns) in FFI_FUNCTIONS {
            let ret: Option<BasicTypeEnum<'ctx>> = match returns {
                FfiReturn::None => None,
                FfiReturn::Status => Some(self.context.i32_type().into()),
                FfiReturn::Pointer => Some(i64_ty),
            };
            let ty = self.fn_type(&vec![i64_ty; *params], ret);
            self.module.add_function(name, ty, Some(Linkage::External));
        }
        for (name, params, return_ty) in externs {
            if let Some(abi) = self.c_abi(params, return_ty) {
                self.declare_c(name, &abi, params, return_ty);
                self.c_abis.insert(name.clone(), abi);
                continue;
            }
            let params: Vec<_> = params.iter().filter_map(|param| self.llvm_ty(param)).collect();
            let ty = self.fn_type(&params, self.llvm_ty(return_ty));
            self.module.add_function(name, ty, Some(Linkage::External));
        }
        for (name, body) in bodies.iter().chain(imports) {
            let params: Vec<Type> = body.locals[..body.param_count].iter().map(|local| local.ty.clone()).collect();
            if let Some(abi) = self.body_c_abi(body) {
                self.declare_c(name, &abi, &params, &body.return_ty);
                self.c_abis.insert(name.clone(), abi);
            } else {
                self.module.add_function(name, self.body_fn_type(body), Some(Linkage::External));
            }
            self.params.insert(name.clone(), params);
        }
    }

    pub(crate) fn runtime_fn(
        &self,
        name: &str,
        params: &[BasicTypeEnum<'ctx>],
        ret: Option<BasicTypeEnum<'ctx>>,
    ) -> FunctionValue<'ctx> {
        self.module
            .get_function(name)
            .unwrap_or_else(|| self.module.add_function(name, self.fn_type(params, ret), Some(Linkage::External)))
    }

    pub(crate) fn call(
        &self,
        function: FunctionValue<'ctx>,
        args: &[BasicValueEnum<'ctx>],
    ) -> Option<BasicValueEnum<'ctx>> {
        let params = function.get_type().get_param_types();
        let args: Vec<BasicMetadataValueEnum<'ctx>> = args
            .iter()
            .zip(params)
            .map(|(arg, param)| self.coerce(*arg, BasicTypeEnum::try_from(param).expect("basic parameter")).into())
            .collect();
        self.builder.build_call(function, &args, "").expect("call").try_as_basic_value().basic()
    }

    /// Calls a runtime helper whose parameter types are the arguments' own.
    pub(crate) fn call_runtime(
        &self,
        name: &str,
        args: &[BasicValueEnum<'ctx>],
        ret: Option<BasicTypeEnum<'ctx>>,
    ) -> Option<BasicValueEnum<'ctx>> {
        let params: Vec<_> = args.iter().map(|arg| arg.get_type()).collect();
        self.call(self.runtime_fn(name, &params, ret), args)
    }

    pub(crate) fn coerce(&self, value: BasicValueEnum<'ctx>, ty: BasicTypeEnum<'ctx>) -> BasicValueEnum<'ctx> {
        if value.get_type() == ty {
            return value;
        }
        let builder = &self.builder;
        match (value, ty) {
            (BasicValueEnum::PointerValue(pointer), BasicTypeEnum::IntType(int)) => {
                builder.build_ptr_to_int(pointer, int, "").expect("ptrtoint").into()
            }
            (BasicValueEnum::IntValue(int), BasicTypeEnum::PointerType(pointer)) => {
                let wide = builder.build_int_z_extend_or_bit_cast(int, self.i64(), "").expect("zext");
                builder.build_int_to_ptr(wide, pointer, "").expect("inttoptr").into()
            }
            (BasicValueEnum::IntValue(int), BasicTypeEnum::IntType(target)) => {
                builder.build_int_cast_sign_flag(int, target, false, "").expect("int cast").into()
            }
            (value, ty) => builder.build_bit_cast(value, ty, "").expect("bitcast"),
        }
    }

    pub(crate) fn as_ptr(&self, value: BasicValueEnum<'ctx>) -> PointerValue<'ctx> {
        self.coerce(value, self.ptr().into()).into_pointer_value()
    }

    pub(crate) fn offset(&self, base: PointerValue<'ctx>, offset: i64) -> PointerValue<'ctx> {
        if offset == 0 {
            return base;
        }
        self.offset_by(base, self.int(offset))
    }

    pub(crate) fn offset_by(&self, base: PointerValue<'ctx>, offset: IntValue<'ctx>) -> PointerValue<'ctx> {
        // SAFETY: inkwell marks GEP unsafe because indices that don't fit the pointee type's
        // structure crash LLVM. One integer index over `i8` is a byte offset, valid for any
        // index value; and without `inbounds`, an address outside the object isn't poison.
        unsafe { self.builder.build_gep(self.i8(), base, &[offset], "").expect("gep") }
    }

    pub(crate) fn load(
        &self,
        ty: BasicTypeEnum<'ctx>,
        address: PointerValue<'ctx>,
        offset: i64,
    ) -> BasicValueEnum<'ctx> {
        let load = self.builder.build_load(ty, self.offset(address, offset), "").expect("load");
        load.as_instruction_value().expect("load instruction").set_alignment(1).expect("alignment");
        load
    }

    pub(crate) fn store(&self, address: PointerValue<'ctx>, offset: i64, value: BasicValueEnum<'ctx>) {
        let store = self.builder.build_store(self.offset(address, offset), value).expect("store");
        store.set_alignment(1).expect("alignment");
    }

    pub(crate) fn memcpy(&self, dest: PointerValue<'ctx>, src: PointerValue<'ctx>, size: u64) {
        if size > 0 {
            self.builder.build_memcpy(dest, 1, src, 1, self.int(size as i64)).expect("memcpy");
        }
    }

    pub(crate) fn block(&self, function: FunctionValue<'ctx>) -> BasicBlock<'ctx> {
        self.context.append_basic_block(function, "")
    }

    pub(crate) fn branch_if(&self, condition: IntValue<'ctx>, then: BasicBlock<'ctx>, otherwise: BasicBlock<'ctx>) {
        let zero = condition.get_type().const_zero();
        let truth = if condition.get_type().get_bit_width() == 1 {
            condition
        } else {
            self.builder.build_int_compare(IntPredicate::NE, condition, zero, "").expect("icmp")
        };
        self.builder.build_conditional_branch(truth, then, otherwise).expect("br");
    }

    fn bool_value(&self, bit: IntValue<'ctx>) -> BasicValueEnum<'ctx> {
        self.builder.build_int_z_extend(bit, self.i8(), "").expect("zext").into()
    }

    fn trap(&self) {
        let trap = Intrinsic::find("llvm.trap").expect("llvm.trap").get_declaration(self.module, &[]).expect("trap");
        self.builder.build_call(trap, &[], "").expect("trap");
        self.builder.build_unreachable().expect("unreachable");
    }

    pub(crate) fn entry_alloca(&self, entry: BasicBlock<'ctx>, size: u64, align: u64) -> PointerValue<'ctx> {
        let builder = self.context.create_builder();
        match entry.get_first_instruction() {
            Some(first) => builder.position_before(&first),
            None => builder.position_at_end(entry),
        }
        let slot = builder.build_alloca(self.i8().array_type(size.max(1) as u32), "").expect("alloca");
        slot.as_instruction().expect("alloca instruction").set_alignment(align.max(1) as u32).expect("alignment");
        slot
    }

    fn define(&mut self, name: &str, body: &Body) {
        let function = self.module.get_function(name).expect("declared");
        for text in body_strings(body) {
            self.string_constant(&text);
        }
        self.begin_debug_scope(name, function, body);
        self.locations = (0..body.blocks.len())
            .map(|block| {
                let statements = (0..body.blocks[block].statements.len())
                    .map(|index| self.locate(body.statement_span(block, index)))
                    .collect();
                (statements, self.locate(body.terminator_span(block)))
            })
            .collect();
        let blocks: Vec<_> = body.blocks.iter().map(|_| self.block(function)).collect();
        let entry = self.context.prepend_basic_block(blocks[0], "entry");
        self.builder.position_at_end(entry);
        let layout = self.frames.get(name).cloned();
        let suspended = layout.as_deref().map(|frame| Suspended {
            frame,
            block: function.get_first_param().expect("the generator's block").into_pointer_value(),
        });
        let borrowed = borrowed_locals(body);
        let placement = Placement::of(body, self.layouts, |ty| self.glue.contains_key(ty));
        let mut params: Vec<_> = function.get_param_iter().collect();
        let c_abi = self.c_abis.get(name).cloned();
        let sret =
            (c_abi.is_none() && self.is_real_aggregate(&body.return_ty)).then(|| params.remove(0).into_pointer_value());
        let taken =
            if c_abi.is_none() && suspended.is_none() { self.taken_params(body, &params) } else { HashMap::new() };
        let mut locals = Vec::with_capacity(body.locals.len());
        for (index, local) in body.locals.iter().enumerate() {
            let kept = suspended.and_then(|kept| self.kept(kept, kept.frame.locals[index]));
            let slot = |size, align| kept.unwrap_or_else(|| self.entry_alloca(entry, size, align));
            locals.push(match self.llvm_ty(&local.ty) {
                None => Storage::Unit,
                Some(_) if self.is_real_aggregate(&local.ty) => {
                    let (size, align) = self.size_align(&local.ty);
                    let local = Local(index as u32);
                    let given = sret.filter(|_| placement.returned.contains(&local)).or(taken.get(&local).copied());
                    Storage::Aggregate(given.unwrap_or_else(|| slot(size, align)), size)
                }
                Some(ty) if borrowed.contains(&(index as u32)) => Storage::Stack(slot(8, 8), ty),
                Some(ty) => Storage::Register(slot(8, 8), ty),
            });
        }
        let flags = body
            .locals
            .iter()
            .enumerate()
            .map(|(index, local)| {
                self.glue.contains_key(&local.ty).then(|| {
                    if let Some(kept) = suspended.and_then(|kept| self.kept(kept, kept.frame.flags[index])) {
                        return kept;
                    }
                    let flag = self.entry_alloca(entry, 1, 1);
                    self.store(flag, 0, self.i8().const_zero().into());
                    flag
                })
            })
            .collect();
        let mut frame = Frame { body, function, entry, blocks, locals, flags, sret, c_abi, suspended, placement };

        if let Some(abi) = frame.c_abi.clone() {
            params = self.receive(&mut frame, &abi);
        }
        let param_locals = (0..body.param_count).filter(|index| self.llvm_ty(&body.locals[*index].ty).is_some());
        for (index, value) in param_locals.zip(params) {
            if !taken.contains_key(&Local(index as u32)) {
                self.write_unowned(&frame, &Place::Local(Local(index as u32)), value);
            }
            self.set_flag(&frame, Local(index as u32), true);
        }
        match suspended {
            Some(suspended) => self.enter_generator(&frame, suspended),
            None => {
                self.builder.build_unconditional_branch(frame.blocks[0]).expect("br");
            }
        }

        for (index, block) in body.blocks.iter().enumerate() {
            self.builder.position_at_end(frame.blocks[index]);
            for (statement_index, statement) in block.statements.iter().enumerate() {
                self.position.set((index, statement_index));
                let here = self.locations[index].0[statement_index];
                self.here.set(here);
                self.set_debug_location(here.1, here.2);
                self.statement(&frame, statement);
            }
            self.position.set((index, block.statements.len()));
            let here = self.locations[index].1;
            self.here.set(here);
            self.set_debug_location(here.1, here.2);
            self.terminator(&frame, &block.terminator);
        }
        if let Some(unwind) = self.unwind.take() {
            self.unwind_through(&frame, unwind);
        }
        self.define_table();
        frame.flags.clear();
        self.builder.unset_current_debug_location();
    }

    /// The parameters that can stay where the caller has them, each with its
    /// address: an aggregate that owns something is moved into the call, so
    /// nothing reads the caller's copy again.
    fn taken_params(&self, body: &Body, params: &[BasicValueEnum<'ctx>]) -> HashMap<Local, PointerValue<'ctx>> {
        (0..body.param_count)
            .filter(|index| self.llvm_ty(&body.locals[*index].ty).is_some())
            .zip(params)
            .filter(|(index, _)| {
                let ty = &body.locals[*index].ty;
                self.is_real_aggregate(ty) && self.glue.contains_key(ty)
            })
            .map(|(index, value)| (Local(index as u32), value.into_pointer_value()))
            .collect()
    }

    /// The slot of the local the current statement or call writes, if the
    /// value can be built right there.
    fn in_place(&self, frame: &Frame<'ctx, '_>, place: &Place) -> Option<PointerValue<'ctx>> {
        let Place::Local(local) = place else { return None };
        let Storage::Aggregate(slot, _) = frame.locals[local.0 as usize] else { return None };
        frame.placement.in_place.contains(&self.position.get()).then_some(slot)
    }

    /// Fills `unwind`, the block a frame leaves through while its task
    /// unwinds: it drops what the frame still owns, as cleanup, and returns.
    fn unwind_through(&self, frame: &Frame<'ctx, '_>, unwind: BasicBlock<'ctx>) {
        self.builder.position_at_end(unwind);
        if frame.flags.iter().flatten().count() > MAX_REGISTER_OWNERS {
            self.keep_in_memory(frame);
        }
        self.cleaning.set(true);
        self.call_cleanup("paco_rt_cleanup_begin");
        self.drop_all_owned(frame);
        self.call_cleanup("paco_rt_cleanup_end");
        self.cleaning.set(false);
        // The caller is unwinding too, and never reads what this returns.
        match (frame.sret, self.llvm_ty(&frame.body.return_ty)) {
            (Some(sret), _) => return self.return_aggregate(frame, sret),
            (None, None) => self.builder.build_return(None),
            (None, Some(ty)) => self.builder.build_return(Some(&ty.const_zero())),
        }
        .expect("ret");
    }

    /// Stops LLVM from promoting to registers the locals `frame` may have to
    /// drop, and their ownership flags, by letting their addresses escape.
    ///
    /// Every call that can unwind jumps to the unwind block, where each
    /// promoted value takes a phi input per call. A function where each call
    /// yields another value to drop then costs the square of its length. The
    /// stores run only while the task unwinds.
    fn keep_in_memory(&self, frame: &Frame<'ctx, '_>) {
        let escaped = self.entry_alloca(frame.entry, 8, 8);
        for (storage, flag) in frame.locals.iter().zip(&frame.flags) {
            let (Some(flag), Storage::Register(slot, _) | Storage::Stack(slot, _) | Storage::Aggregate(slot, _)) =
                (flag, storage)
            else {
                continue;
            };
            for address in [slot, flag] {
                let store = self.builder.build_store(escaped, *address).expect("store");
                store.set_volatile(true).expect("volatile store");
            }
        }
    }

    fn set_flag(&self, frame: &Frame<'ctx, '_>, local: Local, owned: bool) {
        if let Some(flag) = frame.flags[local.0 as usize] {
            self.store(flag, 0, self.i8().const_int(u64::from(owned), false).into());
        }
    }

    pub(crate) fn place_ty(&self, frame: &Frame<'ctx, '_>, place: &Place) -> Type {
        match place {
            Place::Local(local) => frame.body.locals[local.0 as usize].ty.clone(),
            Place::Field { base, field } => self.field_of(&self.place_ty(frame, base), field).0,
            Place::VariantField { base, variant, index } => {
                let (name, args) = enum_name_of(&self.place_ty(frame, base));
                self.layouts.enum_variant_field(&name, &args, variant, *index).0
            }
            Place::Index { base, .. } => slice_elem_of(&self.place_ty(frame, base)),
            Place::Deref { ty, .. } => ty.clone(),
        }
    }

    pub(crate) fn operand_ty(&self, frame: &Frame<'ctx, '_>, operand: &Operand) -> Type {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.place_ty(frame, place),
            Operand::Constant(constant) => match constant {
                Constant::Int(_, width) => Type::Int(*width),
                Constant::Float(_, width) => Type::Float(*width),
                Constant::Bool(_) => Type::Bool,
                Constant::Char(_) => Type::Char,
                Constant::Str(_) => Type::String,
                Constant::Unit => Type::Unit,
                Constant::Type(_) => Type::TypeValue(Box::new(Type::Unknown)),
            },
        }
    }

    fn field_of(&self, base_ty: &Type, field: &str) -> (Type, u64) {
        match base_ty {
            Type::Borrow { ty, .. } => self.field_of(ty, field),
            Type::Tuple(items) => self
                .layouts
                .tuple_field(items, field.parse().unwrap_or_else(|_| panic!("tuple field `{field}` is not an index"))),
            _ => {
                let (name, args) = struct_name_of(base_ty);
                self.layouts.struct_field(&name, &args, field)
            }
        }
    }

    /// The address of what `place` holds, for reaching a part of it: a local that
    /// is a borrow stands for what it points at, wherever the borrow itself is.
    fn held_address(&self, frame: &Frame<'ctx, '_>, place: &Place) -> (PointerValue<'ctx>, Type) {
        match place {
            Place::Local(_) => (self.as_ptr(self.read_place(frame, place)), self.place_ty(frame, place)),
            _ => self.place_address(frame, place),
        }
    }

    fn place_address(&self, frame: &Frame<'ctx, '_>, place: &Place) -> (PointerValue<'ctx>, Type) {
        match place {
            Place::Local(local) => {
                let ty = frame.body.locals[local.0 as usize].ty.clone();
                let address = match frame.locals[local.0 as usize] {
                    Storage::Register(slot, ty) => self.as_ptr(self.load(ty, slot, 0)),
                    Storage::Stack(slot, _) | Storage::Aggregate(slot, _) => slot,
                    // No bytes are read or written through it; it is only not null.
                    Storage::Unit => self.as_ptr(self.context.i64_type().const_int(1, false).into()),
                };
                (address, ty)
            }
            Place::Field { base, field } => {
                let (base_address, base_ty) = self.held_address(frame, base);
                let (field_ty, offset) = self.field_of(&base_ty, field);
                (self.offset(base_address, offset as i64), field_ty)
            }
            Place::VariantField { base, variant, index } => {
                let (base_address, base_ty) = self.held_address(frame, base);
                let (name, args) = enum_name_of(&base_ty);
                let (field_ty, offset) = self.layouts.enum_variant_field(&name, &args, variant, *index);
                (self.offset(base_address, offset as i64), field_ty)
            }
            Place::Index { base, index } => {
                let (base_address, base_ty) = self.held_address(frame, base);
                let elem_ty = slice_elem_of(&base_ty);
                let view = self.elements_at(base_address, &base_ty);
                (self.element_address(frame, view, index, &elem_ty), elem_ty)
            }
            Place::Deref { address, ty } => (self.as_ptr(self.operand(frame, address)), ty.clone()),
        }
    }

    /// Where the elements of the array or slice at `address` start, and how
    /// many there are.
    fn elements_at(&self, address: PointerValue<'ctx>, ty: &Type) -> (PointerValue<'ctx>, IntValue<'ctx>) {
        let ty = strip_borrow(ty);
        if matches!(ty, Type::Array(_)) {
            return (address, self.int(paco_mir::arrays::elements(ty) as i64));
        }
        let data = self.as_ptr(self.load(self.ptr().into(), address, i64::from(SLICE_DATA_OFFSET)));
        (data, self.load(self.i64().into(), address, i64::from(SLICE_LEN_OFFSET)).into_int_value())
    }

    /// The address of element `index` of the `len` elements at `data`,
    /// bounds-checked in every profile.
    fn element_address(
        &self,
        frame: &Frame<'ctx, '_>,
        (data, len): (PointerValue<'ctx>, IntValue<'ctx>),
        index: &Operand,
        elem_ty: &Type,
    ) -> PointerValue<'ctx> {
        let size = element_size(elem_ty, self.layouts);
        let index = self.coerce(self.operand(frame, index), self.i64().into()).into_int_value();
        let out_of_bounds = self.builder.build_int_compare(IntPredicate::UGE, index, len, "").expect("icmp");
        self.fail_if(frame.function, out_of_bounds, |generator| {
            generator.panic_call("paco_rt_panic_bounds", &[index.into(), len.into()]);
        });
        let byte_offset = self.builder.build_int_mul(index, self.int(size as i64), "").expect("mul");
        self.offset_by(data, byte_offset)
    }

    /// `&place[start..end]`, bounds-checked in every profile.
    fn subslice(&self, frame: &Frame<'ctx, '_>, place: &Place, start: &Operand, end: &Operand) -> BasicValueEnum<'ctx> {
        let descriptor = self.as_ptr(self.read_place(frame, place));
        let ty = self.place_ty(frame, place);
        let elem_size = element_size(&slice_elem_of(&ty), self.layouts);
        let (data, len) = self.elements_at(descriptor, &ty);
        let start = self.coerce(self.operand(frame, start), self.i64().into()).into_int_value();
        let end = self.coerce(self.operand(frame, end), self.i64().into()).into_int_value();
        // Unsigned, so that a negative bound is out of range too.
        let past_end = self.builder.build_int_compare(IntPredicate::UGT, end, len, "").expect("icmp");
        let reversed = self.builder.build_int_compare(IntPredicate::UGT, start, end, "").expect("icmp");
        let out_of_bounds = self.builder.build_or(past_end, reversed, "").expect("or");
        self.fail_if(frame.function, out_of_bounds, |generator| {
            generator.panic_call("paco_rt_panic_range", &[start.into(), end.into(), len.into()]);
        });
        let byte_offset = self.builder.build_int_mul(start, self.int(elem_size as i64), "").expect("mul");
        let view = self.entry_alloca(frame.entry, 16, 8);
        self.store(view, i64::from(SLICE_DATA_OFFSET), self.offset_by(data, byte_offset).into());
        let view_len = self.builder.build_int_sub(end, start, "").expect("sub");
        self.store(view, i64::from(SLICE_LEN_OFFSET), view_len.into());
        view.into()
    }

    pub(crate) fn read_place(&self, frame: &Frame<'ctx, '_>, place: &Place) -> BasicValueEnum<'ctx> {
        match place {
            Place::Local(local) => match frame.locals[local.0 as usize] {
                Storage::Register(slot, ty) | Storage::Stack(slot, ty) => self.load(ty, slot, 0),
                Storage::Aggregate(slot, _) => slot.into(),
                Storage::Unit => panic!("operand has no value (unit-typed local {local:?})"),
            },
            _ => {
                let (address, ty) = self.place_address(frame, place);
                if self.is_real_aggregate(&ty) {
                    address.into()
                } else {
                    let llvm_ty = self.llvm_ty(&ty).unwrap_or_else(|| panic!("cannot load a unit-typed field: {ty:?}"));
                    self.load(llvm_ty, address, 0)
                }
            }
        }
    }

    pub(crate) fn write_place(&self, frame: &Frame<'ctx, '_>, place: &Place, value: BasicValueEnum<'ctx>) {
        match place {
            Place::Local(local) => {
                self.drop_local_if_owned(frame, *local, false);
                self.write_unowned(frame, place, value);
                self.set_flag(frame, *local, true);
                // After the write, so a drop that panicked doesn't lose `value`.
                if frame.flags[local.0 as usize].is_some() {
                    self.check_unwinding();
                }
            }
            _ => {
                let (address, ty) = self.place_address(frame, place);
                if self.glue.contains_key(&ty) {
                    self.drop_at(frame, address, &ty);
                    self.store_field(value, &ty, address, 0);
                    self.check_unwinding();
                } else {
                    self.store_field(value, &ty, address, 0);
                }
            }
        }
    }

    /// Drops the `ty` value stored at `address`.
    fn drop_at(&self, frame: &Frame<'ctx, '_>, address: PointerValue<'ctx>, ty: &Type) {
        if !self.glue.contains_key(ty) {
            return;
        }
        let value = if self.is_real_aggregate(ty) {
            address.into()
        } else {
            self.load(self.llvm_ty(ty).expect("owning types are never unit"), address, 0)
        };
        self.drop_value(frame, ty, value);
    }

    fn write_unowned(&self, frame: &Frame<'ctx, '_>, place: &Place, value: BasicValueEnum<'ctx>) {
        match place {
            Place::Local(local) => match frame.locals[local.0 as usize] {
                Storage::Register(slot, ty) | Storage::Stack(slot, ty) => self.store(slot, 0, self.coerce(value, ty)),
                Storage::Aggregate(slot, size) => self.memcpy(slot, self.as_ptr(value), size),
                Storage::Unit => {}
            },
            _ => {
                let (address, ty) = self.place_address(frame, place);
                self.store_field(value, &ty, address, 0);
            }
        }
    }

    pub(crate) fn store_field(&self, value: BasicValueEnum<'ctx>, ty: &Type, dest: PointerValue<'ctx>, offset: i64) {
        if self.is_real_aggregate(ty) {
            let (size, _) = self.size_align(ty);
            self.memcpy(self.offset(dest, offset), self.as_ptr(value), size);
        } else {
            self.store(dest, offset, value);
        }
    }

    fn value_address(&self, frame: &Frame<'ctx, '_>, ty: &Type, value: BasicValueEnum<'ctx>) -> PointerValue<'ctx> {
        if self.is_real_aggregate(ty) {
            return self.as_ptr(value);
        }
        let slot = self.entry_alloca(frame.entry, 8, 8);
        self.store(slot, 0, value);
        slot
    }

    fn drop_value(&self, frame: &Frame<'ctx, '_>, ty: &Type, value: BasicValueEnum<'ctx>) {
        if let Some(&(drop, _)) = self.glue.get(ty) {
            let address = self.value_address(frame, ty, value);
            self.call(drop, &[address.into()]);
        }
    }

    fn clone_value(&self, frame: &Frame<'ctx, '_>, ty: &Type, value: BasicValueEnum<'ctx>) -> BasicValueEnum<'ctx> {
        let Some(&(_, clone)) = self.glue.get(ty) else {
            return value;
        };
        if self.is_real_aggregate(ty) {
            let (size, align) = self.size_align(ty);
            let copy = self.entry_alloca(frame.entry, size, align);
            self.memcpy(copy, self.as_ptr(value), size);
            self.call(clone, &[copy.into()]);
            copy.into()
        } else {
            let address = self.value_address(frame, ty, value);
            self.call(clone, &[address.into()]);
            value
        }
    }

    /// A moved local gives up ownership, a moved field or payload of one is
    /// taken out of it. The borrow checker rejects a move out of anything
    /// else.
    pub(crate) fn owned_operand(&self, frame: &Frame<'ctx, '_>, operand: &Operand) -> BasicValueEnum<'ctx> {
        let ty = self.operand_ty(frame, operand);
        if let Operand::Move(place) = operand
            && self.glue.contains_key(&ty)
            && self.owned_projection(frame, place)
        {
            let (address, _) = self.place_address(frame, place);
            return self.take_at(frame, Some(place), address, &ty).expect("a type that needs drop is never unit");
        }
        let value = self.operand(frame, operand);
        if !self.glue.contains_key(&ty) {
            return value;
        }
        match operand {
            Operand::Move(Place::Local(local)) => {
                self.set_flag(frame, *local, false);
                value
            }
            // An owned string made from a literal.
            Operand::Constant(_) => self.clone_value(frame, &ty, value),
            _ => unreachable!("`{operand:?}` moves a `{}` out of a place its reader does not own", ty.name()),
        }
    }

    /// Whether `place` is a field or payload of a local this frame owns, or
    /// what a `Box` in one holds, reached through aggregates without a `Drop` of their own: moving it
    /// out may take its bytes, since the local then drops the zeroed hole as
    /// nothing.
    fn owned_projection(&self, frame: &Frame<'ctx, '_>, place: &Place) -> bool {
        let owned = |place: &Place| match place {
            Place::Local(local) => !frame.body.is_load_alias(*local),
            place => self.owned_projection(frame, place),
        };
        if let Place::Deref { address, .. } = place
            && let Operand::Copy(pointer) = address.as_ref()
        {
            return boxed(&self.place_ty(frame, pointer), self.layouts).is_some() && owned(pointer);
        }
        let (Place::Field { base, .. } | Place::VariantField { base, .. }) = place else { return false };
        let base_ty = self.place_ty(frame, base);
        let aggregate = match &base_ty {
            Type::Struct(name, _) => self.layouts.has_struct(name),
            Type::Enum(..) | Type::Tuple(_) => true,
            _ => false,
        };
        aggregate && self.layouts.live_offset(&base_ty).is_none() && owned(base)
    }

    /// Moves the `ty` value at `address` out: copies its bytes, then zeroes
    /// them, which every type drops as nothing. `None` for a unit value.
    fn take_at(
        &self,
        frame: &Frame<'ctx, '_>,
        place: Option<&Place>,
        address: PointerValue<'ctx>,
        ty: &Type,
    ) -> Option<BasicValueEnum<'ctx>> {
        let size = element_size(ty, self.layouts);
        let value = if self.is_real_aggregate(ty) {
            let (_, align) = self.size_align(ty);
            let copy = self.entry_alloca(frame.entry, size, align);
            self.memcpy(copy, address, size);
            copy.into()
        } else {
            self.load(self.llvm_ty(ty)?, address, 0)
        };
        self.leave_hole(frame, place, address, size);
        Some(value)
    }

    /// Drops `local` if it owns a value. A drop that panics unwinds right
    /// after unless `then_unwind` is false, for a caller that checks later.
    pub(crate) fn drop_local_if_owned(&self, frame: &Frame<'ctx, '_>, local: Local, then_unwind: bool) {
        let Some(flag) = frame.flags[local.0 as usize] else { return };
        let owned = self.load(self.i8().into(), flag, 0).into_int_value();
        let drop_block = self.block(frame.function);
        let done = self.block(frame.function);
        self.branch_if(owned, drop_block, done);
        self.builder.position_at_end(drop_block);
        let ty = frame.body.locals[local.0 as usize].ty.clone();
        let value = self.read_place(frame, &Place::Local(local));
        self.drop_value(frame, &ty, value);
        self.set_flag(frame, local, false);
        if then_unwind {
            self.check_unwinding();
        }
        self.builder.build_unconditional_branch(done).expect("br");
        self.builder.position_at_end(done);
    }

    fn drop_all_owned(&self, frame: &Frame<'ctx, '_>) {
        for index in (0..frame.body.locals.len()).rev() {
            self.drop_local_if_owned(frame, Local(index as u32), true);
        }
    }

    /// The descriptor of the string literal `text`. It outlives every frame, as
    /// a borrow of a literal may.
    fn string_constant(&mut self, text: &str) -> PointerValue<'ctx> {
        if let Some(pointer) = self.strings.get(text) {
            return *pointer;
        }
        let bytes = self.context.const_string(text.as_bytes(), false);
        let global = self.module.add_global(bytes.get_type(), None, "");
        global.set_initializer(&bytes);
        global.set_constant(true);
        global.set_linkage(Linkage::Private);
        let words = [global.as_pointer_value().into(), self.int(text.len() as i64).into()];
        let descriptor = self.context.const_struct(&words, false);
        let global = self.module.add_global(descriptor.get_type(), None, "");
        global.set_initializer(&descriptor);
        global.set_constant(true);
        global.set_linkage(Linkage::Private);
        let pointer = global.as_pointer_value();
        self.strings.insert(text.to_string(), pointer);
        pointer
    }

    fn operand(&self, frame: &Frame<'ctx, '_>, operand: &Operand) -> BasicValueEnum<'ctx> {
        match operand {
            Operand::Constant(constant) => self.constant(constant),
            Operand::Copy(place) | Operand::Move(place) => self.read_place(frame, place),
        }
    }

    fn constant(&self, constant: &Constant) -> BasicValueEnum<'ctx> {
        match constant {
            Constant::Int(value, width) => {
                self.llvm_ty(&Type::Int(*width)).expect("int").into_int_type().const_int(*value as u64, true).into()
            }
            Constant::Float(bits, width) => match width {
                FloatWidth::F64 => self.context.f64_type().const_float(f64::from_bits(*bits)).into(),
                FloatWidth::F32 => self.context.f32_type().const_float(f64::from(f64::from_bits(*bits) as f32)).into(),
                small => self
                    .float_storage(*small)
                    .into_int_type()
                    .const_int(small.encode(f64::from_bits(*bits)), false)
                    .into(),
            },
            Constant::Bool(value) => self.i8().const_int(u64::from(*value), false).into(),
            Constant::Char(value) => self.context.i32_type().const_int(u64::from(u32::from(*value)), false).into(),
            Constant::Str(text) => self.strings[text].into(),
            Constant::Unit => panic!("a unit value has no runtime representation"),
            Constant::Type(_) => panic!("a `type` value has no runtime representation"),
        }
    }

    fn statement(&self, frame: &Frame<'ctx, '_>, statement: &Statement) {
        match statement {
            Statement::Assign(place, rvalue) => {
                if matches!(place, Place::Local(local) if matches!(frame.body.locals[local.0 as usize].ty, Type::Unit | Type::Never))
                {
                    return;
                }
                if let Some(slot) = self.in_place(frame, place)
                    && self.build_at(frame, slot, rvalue)
                {
                    let Place::Local(local) = place else { unreachable!("only a local is filled in place") };
                    self.set_flag(frame, *local, true);
                    return;
                }
                let value = match rvalue {
                    Rvalue::Use(operand) => self.owned_operand(frame, operand),
                    _ => self.rvalue(frame, rvalue),
                };
                if matches!(rvalue, Rvalue::Load { .. }) {
                    self.write_unowned(frame, place, value);
                } else {
                    self.write_place(frame, place, value);
                }
            }
            Statement::Store { address, value, ty } => {
                if matches!(ty, Type::Unit | Type::Never) {
                    return;
                }
                let address = self.as_ptr(self.operand(frame, address));
                let mut value = self.owned_operand(frame, value);
                if self.is_real_aggregate(ty) {
                    let (size, _) = self.size_align(ty);
                    let boxed = self
                        .call_runtime("paco_alloc", &[self.int(size.max(1) as i64).into()], Some(self.ptr().into()))
                        .expect("malloc returns");
                    self.memcpy(self.as_ptr(boxed), self.as_ptr(value), size);
                    value = boxed;
                }
                self.store(address, 0, value);
            }
            Statement::FreeBox { address, ty } => {
                if self.is_real_aggregate(ty) {
                    let address = self.as_ptr(self.operand(frame, address));
                    let boxed = self.load(self.ptr().into(), address, 0);
                    self.call_runtime("paco_free", &[boxed], None);
                }
            }
            Statement::Drop(Place::Local(local)) => self.drop_local_if_owned(frame, *local, true),
            Statement::Drop(place @ Place::Deref { .. }) => {
                let (address, ty) = self.place_address(frame, place);
                self.drop_at(frame, address, &ty);
            }
            Statement::Forget(Place::Local(local)) => self.set_flag(frame, *local, false),
            Statement::Drop(_) | Statement::Forget(_) | Statement::StorageDead(_) => {}
        }
    }

    /// Computes `rvalue` into `slot`, or returns `false` if it has to be
    /// computed elsewhere first.
    fn build_at(&self, frame: &Frame<'ctx, '_>, slot: PointerValue<'ctx>, rvalue: &Rvalue) -> bool {
        match rvalue {
            Rvalue::Aggregate { ty, variant, fields } if !matches!(ty, Type::Array(_) | Type::Slice(_)) => {
                self.aggregate(frame, ty, variant.as_deref(), fields, Some(slot));
                true
            }
            Rvalue::Use(Operand::Move(place)) => self.take_to(frame, place, slot),
            _ => false,
        }
    }

    fn move_into(&self, frame: &Frame<'ctx, '_>, operand: &Operand, ty: &Type, dest: PointerValue<'ctx>) {
        if let Operand::Move(place) = operand
            && self.take_to(frame, place, dest)
        {
            return;
        }
        let value = self.owned_operand(frame, operand);
        self.store_field(value, ty, dest, 0);
    }

    /// Moves what `place`, a part of a local this frame owns, holds to
    /// `dest`, or returns `false` if `place` is not such a part.
    fn take_to(&self, frame: &Frame<'ctx, '_>, place: &Place, dest: PointerValue<'ctx>) -> bool {
        let ty = self.place_ty(frame, place);
        if !self.is_real_aggregate(&ty) || !self.glue.contains_key(&ty) || !self.owned_projection(frame, place) {
            return false;
        }
        let (address, _) = self.place_address(frame, place);
        let (size, _) = self.size_align(&ty);
        self.memcpy(dest, address, size);
        self.leave_hole(frame, Some(place), address, size);
        true
    }

    /// Makes the frame drop nothing for `place`, whose `size` bytes at
    /// `address` were moved out: every type drops zeroes as nothing.
    fn leave_hole(&self, frame: &Frame<'ctx, '_>, place: Option<&Place>, address: PointerValue<'ctx>, size: u64) {
        let needs_drop = |ty: &Type| self.glue.contains_key(ty);
        let emptied = place.and_then(|place| frame.placement.emptied(frame.body, place, self.layouts, needs_drop));
        if let Some(local) = emptied {
            self.set_flag(frame, local, false);
        } else if size > 0 {
            self.builder.build_memset(address, 1, self.i8().const_zero(), self.int(size as i64)).expect("memset");
        }
    }

    fn rvalue(&self, frame: &Frame<'ctx, '_>, rvalue: &Rvalue) -> BasicValueEnum<'ctx> {
        match rvalue {
            Rvalue::Use(operand) => self.owned_operand(frame, operand),
            Rvalue::Clone(place) => {
                self.clone_value(frame, &self.place_ty(frame, place), self.read_place(frame, place))
            }
            Rvalue::UnaryOp(op, operand) => {
                let ty = self.operand_ty(frame, operand);
                let value = self.operand(frame, operand);
                self.unary(frame, *op, value, &ty)
            }
            Rvalue::BinaryOp(op, left, right) => {
                let ty = self.operand_ty(frame, left);
                let left = self.operand(frame, left);
                let right = self.operand(frame, right);
                if matches!(strip_borrow(&ty), Type::String) {
                    return self.string_binary(frame, *op, left, right);
                }
                if let Type::Float(width) = ty
                    && !matches!(width, FloatWidth::F64 | FloatWidth::F32)
                {
                    let wide_left = self.float_to_f64(left, width);
                    let wide_right = self.float_to_f64(right, width);
                    let result = self.binary(frame, *op, wide_left, wide_right, &Type::Float(FloatWidth::F64));
                    return if result.is_float_value() { self.f64_to_float(result, width) } else { result };
                }
                self.binary(frame, *op, left, right, &ty)
            }
            Rvalue::Cast { operand, target } => {
                let source = self.operand_ty(frame, operand);
                let value = self.operand(frame, operand);
                self.cast(value, &source, target)
            }
            Rvalue::Aggregate { ty, variant, fields } => self.aggregate(frame, ty, variant.as_deref(), fields, None),
            Rvalue::Math(op, args) => {
                let Type::Float(width) = self.operand_ty(frame, &args[0]) else {
                    panic!("`{}` needs a float receiver", op.name())
                };
                let values: Vec<_> = args.iter().map(|arg| self.operand(frame, arg)).collect();
                self.math(*op, &values, width)
            }
            Rvalue::SliceLen(place) => {
                let descriptor = self.as_ptr(self.read_place(frame, place));
                self.load(self.i64().into(), descriptor, i64::from(SLICE_LEN_OFFSET))
            }
            Rvalue::Subslice { place, start, end } => self.subslice(frame, place, start, end),
            Rvalue::Discriminant(place) => {
                let (address, ty) = self.held_address(frame, place);
                let width = self.layouts.enum_tag_width(strip_borrow(&ty));
                let tag = self.load(self.int_type(width).into(), address, 0).into_int_value();
                if width.is_signed() {
                    self.builder.build_int_s_extend(tag, self.i64(), "").expect("sext").into()
                } else {
                    self.builder.build_int_z_extend(tag, self.i64(), "").expect("zext").into()
                }
            }
            Rvalue::Load { address, ty } => {
                let address = self.as_ptr(self.operand(frame, address));
                self.load(self.llvm_ty(ty).expect("cannot load a unit-typed value"), address, 0)
            }
            Rvalue::RawAlloc { size, align, offset } => {
                let kept = frame
                    .suspended
                    .and_then(|kept| self.kept(kept, kept.frame.buffers.get(&self.position.get()).copied()));
                if let Some(kept) = kept {
                    return kept.into();
                }
                // The start of the slot is aligned; the block starts where its
                // byte `offset` is aligned too.
                let start = offset.next_multiple_of(*align) - offset;
                let slot = self.entry_alloca(frame.entry, size + start, *align);
                self.offset(slot, start as i64).into()
            }
            Rvalue::Ref { place, .. } => self.place_address(frame, place).0.into(),
            Rvalue::Quote { .. } => panic!("`quote` is evaluated at compile time"),
            Rvalue::DropGlue(ty) => match self.glue.get(ty) {
                Some(&(drop, _)) => drop.as_global_value().as_pointer_value().into(),
                None => self.ptr().const_null().into(),
            },
            Rvalue::FuncAddr(name) => self
                .module
                .get_function(name)
                .unwrap_or_else(|| panic!("undeclared function `{name}`"))
                .as_global_value()
                .as_pointer_value()
                .into(),
            Rvalue::Generator { resume, args } => self.new_generator(frame, resume, args),
            Rvalue::StaticEnv(thunk) => self.static_env(thunk),
            Rvalue::Vtable { ty, methods } => self.vtable(ty, methods),
        }
    }

    fn vtable(&self, ty: &Type, methods: &[String]) -> BasicValueEnum<'ctx> {
        let (size, align) = self.layouts.size_align(ty);
        let drop = match self.glue.get(ty) {
            Some(&(drop, _)) => drop.as_global_value().as_pointer_value(),
            None => self.ptr().const_null(),
        };
        let mut words: Vec<BasicValueEnum<'ctx>> =
            vec![drop.into(), self.int(size as i64).into(), self.int(align as i64).into()];
        debug_assert_eq!(words.len(), VTABLE_HEADER);
        words.extend(methods.iter().map(|name| {
            let function = self.module.get_function(name);
            let function = function.unwrap_or_else(|| panic!("undeclared function `{name}`"));
            BasicValueEnum::from(function.as_global_value().as_pointer_value())
        }));
        let table = self.context.const_struct(&words, false);
        let global = self.module.add_global(table.get_type(), None, "vtable");
        global.set_initializer(&table);
        global.set_constant(true);
        global.set_linkage(Linkage::Private);
        global.as_pointer_value().into()
    }

    /// The environment of a function item: a constant that is never counted.
    fn static_env(&self, thunk: &str) -> BasicValueEnum<'ctx> {
        let function = self.module.get_function(thunk);
        let function = function.unwrap_or_else(|| panic!("undeclared function `{thunk}`"));
        let contents = self.context.const_struct(
            &[
                self.int(STATIC_ENV_COUNT).into(),
                function.as_global_value().as_pointer_value().into(),
                self.int(0).into(),
            ],
            false,
        );
        let global = self.module.add_global(contents.get_type(), None, "fn_item");
        global.set_initializer(&contents);
        global.set_constant(true);
        global.set_linkage(Linkage::Private);
        self.offset(global.as_pointer_value(), CLOSURE_HEADER).into()
    }

    fn aggregate(
        &self,
        frame: &Frame<'ctx, '_>,
        ty: &Type,
        variant: Option<&str>,
        fields: &[Operand],
        slot: Option<PointerValue<'ctx>>,
    ) -> BasicValueEnum<'ctx> {
        let slot = |size, align| slot.unwrap_or_else(|| self.entry_alloca(frame.entry, size, align));
        match (ty, variant) {
            (Type::Struct(name, args), None) => {
                let layout = self.layouts.struct_layout(name, args);
                let address = slot(layout.size, layout.align);
                if fields.is_empty() && layout.size > 0 {
                    let size = self.int(layout.size as i64);
                    self.builder.build_memset(address, 1, self.i8().const_zero(), size).expect("memset");
                }
                for ((declared, offset), field) in self.layouts.struct_fields(name, args).into_iter().zip(fields) {
                    let mut field_ty = self.operand_ty(frame, field);
                    if matches!(field_ty, Type::Unit) {
                        continue;
                    }
                    if matches!(&field_ty, Type::Borrow { ty, .. } if **ty == declared) {
                        field_ty = declared.clone();
                    }
                    self.move_into(frame, field, &field_ty, self.offset(address, offset as i64));
                }
                self.mark_live(ty, address);
                address.into()
            }
            (Type::Enum(name, args), Some(variant)) => {
                let layout = self.layouts.enum_layout(name, args);
                let address = slot(layout.size, layout.align);
                let tag = self.layouts.enum_variant_index(name, args, variant);
                let tag_ty = self.int_type(self.layouts.enum_tag_width(ty));
                self.store(address, 0, tag_ty.const_int(tag, true).into());
                for (index, field) in fields.iter().enumerate() {
                    let (_, offset) = self.layouts.enum_variant_field(name, args, variant, index);
                    let field_ty = self.operand_ty(frame, field);
                    if matches!(field_ty, Type::Unit) {
                        continue;
                    }
                    self.move_into(frame, field, &field_ty, self.offset(address, offset as i64));
                }
                self.mark_live(ty, address);
                address.into()
            }
            (Type::Tuple(items), None) => {
                let layout = self.layouts.tuple_layout(items);
                let address = slot(layout.size, layout.align);
                for (index, field) in fields.iter().enumerate() {
                    let field_ty = self.operand_ty(frame, field);
                    if matches!(field_ty, Type::Unit) {
                        continue;
                    }
                    let (_, offset) = self.layouts.tuple_field(items, index);
                    self.move_into(frame, field, &field_ty, self.offset(address, offset as i64));
                }
                address.into()
            }
            (Type::Array(args), None) => self.array(frame, ty, &args[0], fields).into(),
            _ => panic!("aggregate codegen is not implemented yet: {ty:?} / {variant:?}"),
        }
    }

    /// An array of `ty` whose first elements are `fields` and whose others are
    /// zero bytes.
    fn array(&self, frame: &Frame<'ctx, '_>, ty: &Type, elem: &Type, fields: &[Operand]) -> PointerValue<'ctx> {
        let (size, align) = self.layouts.size_align(ty);
        let address = self.entry_alloca(frame.entry, size, align);
        if (fields.len() as u64) < paco_mir::arrays::elements(ty) {
            self.builder.build_memset(address, 1, self.i8().const_zero(), self.int(size as i64)).expect("memset");
        }
        let stride = element_size(elem, self.layouts) as i64;
        for (index, field) in fields.iter().enumerate() {
            let field_ty = self.operand_ty(frame, field);
            if matches!(field_ty, Type::Unit) {
                continue;
            }
            let value = self.owned_operand(frame, field);
            self.store_field(value, &field_ty, address, index as i64 * stride);
        }
        address
    }

    fn mark_live(&self, ty: &Type, address: PointerValue<'ctx>) {
        if let Some(offset) = self.layouts.live_offset(ty) {
            self.store(address, offset as i64, self.i8().const_int(1, false).into());
        }
    }

    fn unary(&self, frame: &Frame<'ctx, '_>, op: UnOp, value: BasicValueEnum<'ctx>, ty: &Type) -> BasicValueEnum<'ctx> {
        let builder = &self.builder;
        if let (UnOp::Neg, Type::Int(width), Profile::Debug) = (op, ty, frame.body.profile)
            && width.is_signed()
        {
            let int = value.into_int_value();
            let min = int.get_type().const_int(width.range().0 as u64, true);
            let overflow = builder.build_int_compare(IntPredicate::EQ, int, min, "").expect("icmp");
            self.panic_if(frame.function, overflow, "attempt to negate with overflow");
        }
        match (op, ty) {
            (UnOp::Not, _) => {
                let int = value.into_int_value();
                let zero = int.get_type().const_zero();
                self.bool_value(builder.build_int_compare(IntPredicate::EQ, int, zero, "").expect("icmp"))
            }
            (UnOp::Neg, Type::Float(FloatWidth::F64 | FloatWidth::F32)) => {
                builder.build_float_neg(value.into_float_value(), "").expect("fneg").into()
            }
            (UnOp::Neg, Type::Float(width)) => {
                let int = value.into_int_value();
                let sign = int.get_type().const_int(1u64 << (width.bytes() * 8 - 1), false);
                builder.build_xor(int, sign, "").expect("xor").into()
            }
            (UnOp::Neg, _) => builder.build_int_neg(value.into_int_value(), "").expect("neg").into(),
            (UnOp::BitNot, _) => builder.build_not(value.into_int_value(), "").expect("not").into(),
        }
    }

    fn binary(
        &self,
        frame: &Frame<'ctx, '_>,
        op: BinOp,
        left: BasicValueEnum<'ctx>,
        right: BasicValueEnum<'ctx>,
        ty: &Type,
    ) -> BasicValueEnum<'ctx> {
        let builder = &self.builder;
        match ty {
            Type::Float(_) => {
                let (left, right) = (left.into_float_value(), right.into_float_value());
                let compare =
                    |predicate| self.bool_value(builder.build_float_compare(predicate, left, right, "").expect("fcmp"));
                match op {
                    BinOp::Add => builder.build_float_add(left, right, "").expect("fadd").into(),
                    BinOp::Sub => builder.build_float_sub(left, right, "").expect("fsub").into(),
                    BinOp::Mul => builder.build_float_mul(left, right, "").expect("fmul").into(),
                    BinOp::Div => builder.build_float_div(left, right, "").expect("fdiv").into(),
                    BinOp::Rem => builder.build_float_rem(left, right, "").expect("frem").into(),
                    BinOp::Eq => compare(FloatPredicate::OEQ),
                    BinOp::Ne => compare(FloatPredicate::UNE),
                    BinOp::Lt => compare(FloatPredicate::OLT),
                    BinOp::Le => compare(FloatPredicate::OLE),
                    BinOp::Gt => compare(FloatPredicate::OGT),
                    BinOp::Ge => compare(FloatPredicate::OGE),
                    _ => panic!("operator `{op:?}` is not valid over float operands"),
                }
            }
            Type::Bool | Type::Char | Type::Int(_) => {
                let (left, right) = (left.into_int_value(), right.into_int_value());
                let signed = matches!(ty, Type::Int(width) if width.is_signed());
                let compare = |signed_predicate, unsigned_predicate| {
                    let predicate = if signed { signed_predicate } else { unsigned_predicate };
                    self.bool_value(builder.build_int_compare(predicate, left, right, "").expect("icmp"))
                };
                match (op, ty) {
                    (BinOp::Eq, _) => compare(IntPredicate::EQ, IntPredicate::EQ),
                    (BinOp::Ne, _) => compare(IntPredicate::NE, IntPredicate::NE),
                    (BinOp::And, Type::Bool) => builder.build_and(left, right, "").expect("and").into(),
                    (BinOp::Or, Type::Bool) => builder.build_or(left, right, "").expect("or").into(),
                    // `false` orders before `true`: ordering compares the
                    // 0/1 representation numerically, unsigned (`signed`
                    // is already false for both `Bool` and `Char`).
                    (BinOp::Lt, _) => compare(IntPredicate::SLT, IntPredicate::ULT),
                    (BinOp::Le, _) => compare(IntPredicate::SLE, IntPredicate::ULE),
                    (BinOp::Gt, _) => compare(IntPredicate::SGT, IntPredicate::UGT),
                    (BinOp::Ge, _) => compare(IntPredicate::SGE, IntPredicate::UGE),
                    (_, Type::Bool) => panic!("operator `{op:?}` is not valid over bool operands"),
                    (_, Type::Char) => panic!("operator `{op:?}` is not valid over char operands"),
                    (BinOp::Add | BinOp::Sub | BinOp::Mul, _) => self.checked(frame, op, left, right, signed),
                    (BinOp::Div | BinOp::Rem, _) => self.divide(frame, op, left, right, signed),
                    (BinOp::BitAnd, _) => builder.build_and(left, right, "").expect("and").into(),
                    (BinOp::BitOr, _) => builder.build_or(left, right, "").expect("or").into(),
                    (BinOp::BitXor, _) => builder.build_xor(left, right, "").expect("xor").into(),
                    (BinOp::Shl | BinOp::Shr, _) => self.shift(frame, op, left, right, signed),
                    (BinOp::WrappingAdd, _) => builder.build_int_add(left, right, "").expect("add").into(),
                    (BinOp::WrappingSub, _) => builder.build_int_sub(left, right, "").expect("sub").into(),
                    (BinOp::WrappingMul, _) => builder.build_int_mul(left, right, "").expect("mul").into(),
                    (BinOp::AddOverflows | BinOp::SubOverflows | BinOp::MulOverflows, _) => {
                        let (_, overflow) = self.with_overflow(op, left, right, signed);
                        self.bool_value(overflow)
                    }
                    (BinOp::And | BinOp::Or, _) => panic!("logical operator over int operands is not valid"),
                }
            }
            other => panic!("codegen for binary operands of type {other:?} is not implemented yet"),
        }
    }

    /// Wrapping in release, panicking on overflow in debug.
    fn checked(
        &self,
        frame: &Frame<'ctx, '_>,
        op: BinOp,
        left: IntValue<'ctx>,
        right: IntValue<'ctx>,
        signed: bool,
    ) -> BasicValueEnum<'ctx> {
        let builder = &self.builder;
        if frame.body.profile == Profile::Release {
            return match op {
                BinOp::Add => builder.build_int_add(left, right, ""),
                BinOp::Sub => builder.build_int_sub(left, right, ""),
                _ => builder.build_int_mul(left, right, ""),
            }
            .expect("arith")
            .into();
        }
        let (result, overflow) = self.with_overflow(op, left, right, signed);
        let message = match op {
            BinOp::Add => "attempt to add with overflow",
            BinOp::Sub => "attempt to subtract with overflow",
            _ => "attempt to multiply with overflow",
        };
        self.panic_if(frame.function, overflow, message);
        result
    }

    /// The wrapped result and the overflow flag of an add, subtract or multiply.
    fn with_overflow(
        &self,
        op: BinOp,
        left: IntValue<'ctx>,
        right: IntValue<'ctx>,
        signed: bool,
    ) -> (BasicValueEnum<'ctx>, IntValue<'ctx>) {
        let name = match (op, signed) {
            (BinOp::Add | BinOp::AddOverflows, true) => "llvm.sadd.with.overflow",
            (BinOp::Add | BinOp::AddOverflows, false) => "llvm.uadd.with.overflow",
            (BinOp::Sub | BinOp::SubOverflows, true) => "llvm.ssub.with.overflow",
            (BinOp::Sub | BinOp::SubOverflows, false) => "llvm.usub.with.overflow",
            (_, true) => "llvm.smul.with.overflow",
            (_, false) => "llvm.umul.with.overflow",
        };
        let intrinsic = Intrinsic::find(name)
            .expect("overflow intrinsic")
            .get_declaration(self.module, &[left.get_type().into()])
            .expect("overflow intrinsic declaration");
        let pair = self.call(intrinsic, &[left.into(), right.into()]).expect("pair").into_struct_value();
        let result = self.builder.build_extract_value(pair, 0, "").expect("result");
        let overflow = self.builder.build_extract_value(pair, 1, "").expect("overflow").into_int_value();
        (result, overflow)
    }

    /// Panics in debug on an amount outside `0..bits`; masks it in release.
    fn shift(
        &self,
        frame: &Frame<'ctx, '_>,
        op: BinOp,
        left: IntValue<'ctx>,
        right: IntValue<'ctx>,
        signed: bool,
    ) -> BasicValueEnum<'ctx> {
        let builder = &self.builder;
        let bits = left.get_type().get_bit_width();
        let amount_ty = right.get_type();
        if frame.body.profile == Profile::Debug {
            let limit = amount_ty.const_int(u64::from(bits), false);
            let overflow = builder.build_int_compare(IntPredicate::UGE, right, limit, "").expect("icmp");
            let message = if op == BinOp::Shl {
                "attempt to shift left with overflow"
            } else {
                "attempt to shift right with overflow"
            };
            self.panic_if(frame.function, overflow, message);
        }
        let masked = builder.build_and(right, amount_ty.const_int(u64::from(bits - 1), false), "").expect("and");
        let amount = builder.build_int_cast_sign_flag(masked, left.get_type(), false, "").expect("cast");
        if op == BinOp::Shl {
            builder.build_left_shift(left, amount, "").expect("shl").into()
        } else {
            builder.build_right_shift(left, amount, signed, "").expect("shr").into()
        }
    }

    /// Panics on a zero divisor. Signed `MIN / -1` panics in debug and is
    /// `MIN` in release; `MIN % -1` is 0.
    fn divide(
        &self,
        frame: &Frame<'ctx, '_>,
        op: BinOp,
        left: IntValue<'ctx>,
        right: IntValue<'ctx>,
        signed: bool,
    ) -> BasicValueEnum<'ctx> {
        let builder = &self.builder;
        let ty = left.get_type();
        let zero = builder.build_int_compare(IntPredicate::EQ, right, ty.const_zero(), "").expect("icmp");
        self.panic_if(frame.function, zero, if op == BinOp::Div { "division by zero" } else { "remainder by zero" });
        if !signed {
            return match op {
                BinOp::Div => builder.build_int_unsigned_div(left, right, ""),
                _ => builder.build_int_unsigned_rem(left, right, ""),
            }
            .expect("udiv")
            .into();
        }
        let minus_one = builder.build_int_compare(IntPredicate::EQ, right, ty.const_all_ones(), "").expect("icmp");
        let min = ty.const_int(1u64 << (ty.get_bit_width() - 1), false);
        let is_min = builder.build_int_compare(IntPredicate::EQ, left, min, "").expect("icmp");
        let overflow = builder.build_and(minus_one, is_min, "").expect("and");
        if op == BinOp::Div {
            if frame.body.profile == Profile::Debug {
                self.panic_if(frame.function, overflow, "attempt to divide with overflow");
                return builder.build_int_signed_div(left, right, "").expect("sdiv").into();
            }
            // `MIN / 1` is the wrapped result, and is not undefined.
            let divisor =
                builder.build_select(overflow, ty.const_int(1, false), right, "").expect("select").into_int_value();
            return builder.build_int_signed_div(left, divisor, "").expect("sdiv").into();
        }
        let safe_right =
            builder.build_select(minus_one, ty.const_int(1, false), right, "").expect("select").into_int_value();
        let remainder = builder.build_int_signed_rem(left, safe_right, "").expect("srem");
        builder.build_select(minus_one, ty.const_zero(), remainder, "").expect("select")
    }

    fn math(&self, op: MathOp, values: &[BasicValueEnum<'ctx>], width: FloatWidth) -> BasicValueEnum<'ctx> {
        if !matches!(width, FloatWidth::F64 | FloatWidth::F32) {
            let wide: Vec<_> = values.iter().map(|value| self.float_to_f64(*value, width)).collect();
            let result = self.math(op, &wide, FloatWidth::F64);
            return self.f64_to_float(result, width);
        }
        let intrinsic = match op {
            MathOp::Sqrt => Some("llvm.sqrt"),
            MathOp::Abs => Some("llvm.fabs"),
            MathOp::Min => Some("llvm.minimum"),
            MathOp::Max => Some("llvm.maximum"),
            _ => None,
        };
        if let Some(name) = intrinsic {
            let function = Intrinsic::find(name)
                .expect("float intrinsic")
                .get_declaration(self.module, &[values[0].get_type()])
                .expect("float intrinsic declaration");
            return self.call(function, values).expect("float");
        }
        let symbol = op.runtime_symbol().expect("a runtime math function");
        let wide: Vec<_> = values.iter().map(|value| self.float_to_f64(*value, width)).collect();
        let result = self.call_runtime(symbol, &wide, Some(self.context.f64_type().into())).expect("f64");
        self.f64_to_float(result, width)
    }

    fn float_to_f64(&self, value: BasicValueEnum<'ctx>, width: FloatWidth) -> BasicValueEnum<'ctx> {
        let f64_ty = self.context.f64_type();
        match width {
            FloatWidth::F64 => value,
            FloatWidth::F32 => {
                self.builder.build_float_ext(value.into_float_value(), f64_ty, "").expect("fpext").into()
            }
            small => {
                let i32_ty = self.context.i32_type();
                let bits = self.builder.build_int_z_extend(value.into_int_value(), i32_ty, "").expect("zext");
                let code = i32_ty.const_int(small_float_code(small), false);
                self.call_runtime("paco_float_to_f64", &[bits.into(), code.into()], Some(f64_ty.into())).expect("f64")
            }
        }
    }

    fn f64_to_float(&self, value: BasicValueEnum<'ctx>, width: FloatWidth) -> BasicValueEnum<'ctx> {
        match width {
            FloatWidth::F64 => value,
            FloatWidth::F32 => self
                .builder
                .build_float_trunc(value.into_float_value(), self.context.f32_type(), "")
                .expect("fptrunc")
                .into(),
            small => {
                let i32_ty = self.context.i32_type();
                let code = i32_ty.const_int(small_float_code(small), false);
                let bits = self
                    .call_runtime("paco_float_from_f64", &[value, code.into()], Some(i32_ty.into()))
                    .expect("bits")
                    .into_int_value();
                let storage = self.float_storage(small).into_int_type();
                self.builder.build_int_truncate(bits, storage, "").expect("trunc").into()
            }
        }
    }

    /// Int narrowing truncates, widening extends by the source's sign;
    /// float-to-int saturates.
    fn cast(&self, value: BasicValueEnum<'ctx>, source: &Type, target: &Type) -> BasicValueEnum<'ctx> {
        let builder = &self.builder;
        let target_llvm = self.llvm_ty(target).expect("cast target is never unit-typed");
        let signed = |ty: &Type| matches!(ty, Type::Int(width) if width.is_signed());
        if let (Type::Float(from), Type::Float(to)) = (source, target) {
            if from == to {
                return value;
            }
            let wide = self.float_to_f64(value, *from);
            return self.f64_to_float(wide, *to);
        }
        if let Type::Float(from) = source {
            let wide = self.float_to_f64(value, *from);
            let name = if signed(target) { "llvm.fptosi.sat" } else { "llvm.fptoui.sat" };
            let intrinsic = Intrinsic::find(name)
                .expect("saturating cast")
                .get_declaration(self.module, &[target_llvm, self.context.f64_type().into()])
                .expect("saturating cast declaration");
            return self.call(intrinsic, &[wide]).expect("int");
        }
        if let Type::Float(to) = target {
            let int = value.into_int_value();
            // One rounding, straight to the target: through `f64` there are two.
            if !matches!(to, FloatWidth::F64 | FloatWidth::F32) {
                let i32_ty = self.context.i32_type();
                let wide =
                    builder.build_int_cast_sign_flag(int, self.i64(), signed(source), "").expect("int cast").into();
                let sign = i32_ty.const_int(u64::from(signed(source)), false).into();
                let code = i32_ty.const_int(small_float_code(*to), false).into();
                let bits = self
                    .call_runtime("paco_float_from_int", &[wide, sign, code], Some(i32_ty.into()))
                    .expect("bits")
                    .into_int_value();
                return builder.build_int_truncate(bits, target_llvm.into_int_type(), "").expect("trunc").into();
            }
            let float_ty = target_llvm.into_float_type();
            return if signed(source) {
                builder.build_signed_int_to_float(int, float_ty, "")
            } else {
                builder.build_unsigned_int_to_float(int, float_ty, "")
            }
            .expect("int to float")
            .into();
        }
        let is_ptr_like = |ty: &Type| matches!(ty, Type::RawPointer { .. } | Type::Borrow { .. } | Type::Fn(..));
        if is_ptr_like(source) && is_ptr_like(target) {
            // Every pointer-like type shares LLVM's one opaque `ptr` type,
            // so there is nothing to convert.
            return value;
        }
        if is_ptr_like(source) {
            let ptr = value.into_pointer_value();
            return builder.build_ptr_to_int(ptr, target_llvm.into_int_type(), "").expect("ptrtoint").into();
        }
        if is_ptr_like(target) {
            let int = value.into_int_value();
            return builder.build_int_to_ptr(int, target_llvm.into_pointer_type(), "").expect("inttoptr").into();
        }
        let int = value.into_int_value();
        let target_int = target_llvm.into_int_type();
        let (from_bits, to_bits) = (int.get_type().get_bit_width(), target_int.get_bit_width());
        if from_bits == to_bits {
            value
        } else if to_bits < from_bits {
            builder.build_int_truncate(int, target_int, "").expect("trunc").into()
        } else if signed(source) {
            builder.build_int_s_extend(int, target_int, "").expect("sext").into()
        } else {
            builder.build_int_z_extend(int, target_int, "").expect("zext").into()
        }
    }

    fn terminator(&self, frame: &Frame<'ctx, '_>, terminator: &Terminator) {
        let builder = &self.builder;
        match terminator {
            Terminator::Goto(target) => {
                builder.build_unconditional_branch(frame.blocks[block_index(*target)]).expect("br");
            }
            Terminator::SwitchInt { discriminant, targets, otherwise } => {
                let value = self.operand(frame, discriminant).into_int_value();
                let cases: Vec<_> = targets
                    .iter()
                    .map(|(case, target)| {
                        (value.get_type().const_int(*case as u64, true), frame.blocks[block_index(*target)])
                    })
                    .collect();
                builder.build_switch(value, frame.blocks[block_index(*otherwise)], &cases).expect("switch");
            }
            Terminator::Call { target, args, destination, resume } => {
                let name = target.0.as_str();
                if name == paco_mir::PANIC_SYMBOL {
                    let message = self.operand(frame, &args[0]);
                    self.panic_call(name, &[message]);
                    return;
                }
                if name == "print" {
                    self.print(frame, args);
                } else if self.builtin(frame, name, args, destination.as_ref()) {
                } else if name == "slice_of_zeros" || name == "slice_take" {
                    self.slice_builtin(frame, name, args, destination.as_ref().expect("returns a value"));
                } else if name == "value_replace" {
                    if let Some(place) = destination {
                        self.value_replace(frame, args, place);
                    }
                } else if name == "slice_as_ptr" || name == "slice_as_mut_ptr" {
                    let base = self.as_ptr(self.operand(frame, &args[0]));
                    let data = self.load(self.ptr().into(), base, i64::from(SLICE_DATA_OFFSET));
                    self.write_place(frame, destination.as_ref().expect("returns a value"), data);
                } else {
                    self.direct_call(frame, name, args, destination.as_ref());
                }
                builder.build_unconditional_branch(frame.blocks[block_index(*resume)]).expect("br");
            }
            Terminator::CallIndirect { callee, args, destination, resume, c_signature }
                if let Some((params, ret)) = c_signature.as_deref()
                    && let Some(abi) = self.c_abi(params, ret) =>
            {
                let callee =
                    Callee::Pointer(self.c_fn_type(&abi, params, ret), self.as_ptr(self.operand(frame, callee)));
                let values: Vec<_> = args.iter().map(|arg| self.operand(frame, arg)).collect();
                self.call_c(frame, callee, &abi, (params, &values), destination.as_ref());
                builder.build_unconditional_branch(frame.blocks[block_index(*resume)]).expect("br");
            }
            Terminator::CallIndirect { callee, args, destination, resume, .. } => {
                let callee = self.as_ptr(self.operand(frame, callee));
                let result_ty = destination.as_ref().map(|place| self.place_ty(frame, place));
                let mut values: Vec<BasicValueEnum<'ctx>> = Vec::with_capacity(args.len() + 1);
                if let (Some(place), Some(result_ty)) = (destination, &result_ty)
                    && self.is_real_aggregate(result_ty)
                {
                    values.push(self.result_slot(frame, place, result_ty).into());
                }
                for (index, arg) in self.passed(frame, args) {
                    values.push(if index == 0 { self.operand(frame, arg) } else { self.owned_operand(frame, arg) });
                }
                let param_tys: Vec<_> = values.iter().map(|value| value.get_type()).collect();
                let fn_type = self.fn_type(&param_tys, result_ty.as_ref().and_then(|ty| self.llvm_ty(ty)));
                let args: Vec<BasicMetadataValueEnum<'ctx>> = values.iter().map(|value| (*value).into()).collect();
                let call = builder.build_indirect_call(fn_type, callee, &args, "").expect("call");
                self.check_unwinding();
                if let Some(place) = destination {
                    let result = call.try_as_basic_value().basic().expect("indirect call returns a value");
                    self.write_result(frame, place, result);
                }
                builder.build_unconditional_branch(frame.blocks[block_index(*resume)]).expect("br");
            }
            Terminator::Return(operand) => {
                let return_ty = &frame.body.return_ty;
                match (self.llvm_ty(return_ty), operand) {
                    (Some(_), Operand::Constant(Constant::Unit)) => self.trap(),
                    (Some(_), operand) if self.is_real_aggregate(return_ty) => {
                        self.return_owned_aggregate(frame, operand);
                    }
                    (Some(ty), operand) => {
                        let value = self.coerce(self.owned_operand(frame, operand), ty);
                        self.drop_all_owned(frame);
                        builder.build_return(Some(&value)).expect("ret");
                    }
                    (None, _) => {
                        self.drop_all_owned(frame);
                        builder.build_return(None).expect("ret");
                    }
                }
            }
            Terminator::Yield { value, resume } => self.yield_item(frame, value, *resume),
            Terminator::Unreachable => self.trap(),
        }
    }

    fn return_owned_aggregate(&self, frame: &Frame<'ctx, '_>, operand: &Operand) {
        let value = self.as_ptr(self.owned_operand(frame, operand));
        let sret = frame.sret.expect("aggregate-returning function has an sret address");
        if value != sret {
            let (size, _) = self.size_align(&frame.body.return_ty);
            self.memcpy(sret, value, size);
        }
        self.drop_all_owned(frame);
        self.return_aggregate(frame, sret);
    }

    /// A call to a function this module declares, by name.
    /// The arguments a call passes: a `()` has no place in a signature.
    fn passed<'o>(&self, frame: &Frame<'ctx, '_>, args: &'o [Operand]) -> impl Iterator<Item = (usize, &'o Operand)> {
        args.iter().enumerate().filter(|(_, arg)| self.llvm_ty(&self.operand_ty(frame, arg)).is_some())
    }

    fn direct_call(&self, frame: &Frame<'ctx, '_>, name: &str, args: &[Operand], destination: Option<&Place>) {
        let function = self.module.get_function(name).unwrap_or_else(|| panic!("undeclared function `{name}`"));
        let mut values = Vec::with_capacity(args.len() + 1);
        let c_abi = self.c_abis.get(name);
        if let (Some(place), None) = (destination, c_abi) {
            let result_ty = self.place_ty(frame, place);
            if self.is_real_aggregate(&result_ty) {
                values.push(self.result_slot(frame, place, &result_ty).into());
            }
        }
        let params = self.params.get(name);
        for (index, arg) in self.passed(frame, args) {
            let param_ty = params.and_then(|params| params.get(index));
            let auto_ref = matches!(param_ty, Some(Type::Borrow { .. }))
                && !matches!(self.operand_ty(frame, arg), Type::Borrow { .. });
            values.push(if param_ty.is_some() && !auto_ref {
                self.owned_operand(frame, arg)
            } else {
                self.operand(frame, arg)
            });
        }
        if let Some(abi) = c_abi {
            let types: Vec<Type> = args.iter().map(|arg| self.operand_ty(frame, arg)).collect();
            self.call_c(frame, Callee::Function(function), abi, (&types, &values), destination);
            return;
        }
        let result = self.call(function, &values);
        self.check_unwinding();
        if let Some(place) = destination {
            self.write_result(frame, place, result.expect("call returns a value"));
        }
    }

    /// Where a call writes the aggregate it returns to `place`.
    fn result_slot(&self, frame: &Frame<'ctx, '_>, place: &Place, ty: &Type) -> PointerValue<'ctx> {
        self.in_place(frame, place).unwrap_or_else(|| {
            let (size, align) = self.size_align(ty);
            self.entry_alloca(frame.entry, size, align)
        })
    }

    fn write_result(&self, frame: &Frame<'ctx, '_>, place: &Place, result: BasicValueEnum<'ctx>) {
        match (self.in_place(frame, place), place) {
            (Some(_), Place::Local(local)) => self.set_flag(frame, *local, true),
            _ => self.write_place(frame, place, result),
        }
    }

    fn print(&self, frame: &Frame<'ctx, '_>, args: &[Operand]) {
        let ty = self.operand_ty(frame, &args[0]);
        let mut value = self.operand(frame, &args[0]);
        let inner = strip_borrow(&ty).clone();
        if matches!(ty, Type::Borrow { .. }) && !self.is_real_aggregate(&inner) {
            value = self.load(self.llvm_ty(&inner).expect("printed values are never unit"), self.as_ptr(value), 0);
        }
        let mut code = None;
        let name = match inner {
            Type::Float(width) => {
                value = self.float_to_f64(value, width);
                code = Some(self.context.i32_type().const_int(float_format_code(width), false).into());
                "paco_print_float"
            }
            Type::Bool => "paco_print_bool",
            Type::Char => "paco_print_char",
            Type::String => "paco_print_str",
            Type::Int(IntWidth::U64) => "paco_print_uint",
            Type::Int(width) => {
                if width.bytes() < 8 {
                    let int = value.into_int_value();
                    value = if width.is_signed() {
                        self.builder.build_int_s_extend(int, self.i64(), "")
                    } else {
                        self.builder.build_int_z_extend(int, self.i64(), "")
                    }
                    .expect("extend")
                    .into();
                }
                "paco_print_int"
            }
            other => panic!("`print` codegen is not implemented for {other:?}"),
        };
        let args: Vec<BasicValueEnum<'ctx>> = std::iter::once(value).chain(code).collect();
        self.call_runtime(name, &args, None);
    }

    fn string_binary(
        &self,
        frame: &Frame<'ctx, '_>,
        op: BinOp,
        left: BasicValueEnum<'ctx>,
        right: BasicValueEnum<'ctx>,
    ) -> BasicValueEnum<'ctx> {
        let (left, right) = (self.as_ptr(left).into(), self.as_ptr(right).into());
        match op {
            BinOp::Eq | BinOp::Ne => {
                let equal = self
                    .call_runtime("paco_string_eq", &[left, right], Some(self.i8().into()))
                    .expect("bool")
                    .into_int_value();
                if op == BinOp::Eq {
                    return equal.into();
                }
                let bit =
                    self.builder.build_int_compare(IntPredicate::EQ, equal, self.i8().const_zero(), "").expect("icmp");
                self.bool_value(bit)
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let order = self
                    .call_runtime("paco_string_cmp", &[left, right], Some(self.i8().into()))
                    .expect("i8")
                    .into_int_value();
                let predicate = match op {
                    BinOp::Lt => IntPredicate::SLT,
                    BinOp::Le => IntPredicate::SLE,
                    BinOp::Gt => IntPredicate::SGT,
                    _ => IntPredicate::SGE,
                };
                let bit = self.builder.build_int_compare(predicate, order, self.i8().const_zero(), "").expect("icmp");
                self.bool_value(bit)
            }
            BinOp::Add => {
                let out = self.entry_alloca(frame.entry, 16, 8);
                self.call_runtime("paco_string_concat", &[left, right, out.into()], None);
                out.into()
            }
            other => panic!("operator `{other:?}` is not supported over strings"),
        }
    }

    fn builtin(&self, frame: &Frame<'ctx, '_>, name: &str, args: &[Operand], destination: Option<&Place>) -> bool {
        if let Some(op) = name.strip_prefix("$cell::") {
            self.cell(frame, op, args, destination);
            return true;
        }
        if name == BOX_NEW {
            let ty = self.operand_ty(frame, &args[0]);
            let size = self.value_size(&ty).max(1) as i64;
            let align = self.layouts.align_of(&ty);
            let address = self.zeroed(self.int(1).into(), size, align, 0);
            if ty != Type::Unit {
                let value = self.owned_operand(frame, &args[0]);
                self.store_field(value, &ty, self.as_ptr(address), 0);
            }
            self.write_place(frame, destination.expect("`Box::new` returns a value"), address);
            return true;
        }
        if !RUNTIME_INTRINSICS.contains(&name) {
            return false;
        }
        let runtime_name = format!("paco_{name}");
        let mut values = Vec::with_capacity(args.len() + 1);
        for arg in args {
            let value = self.operand(frame, arg);
            if let Type::Float(width) = self.operand_ty(frame, arg) {
                values.push(self.float_to_f64(value, width));
                values.push(self.context.i32_type().const_int(float_format_code(width), false).into());
            } else {
                values.push(value);
            }
        }
        let destination = || destination.expect("returns a value");
        match name {
            "string_len_bytes" => {
                let len = self.load(self.i64().into(), self.as_ptr(values[0]), i64::from(SLICE_LEN_OFFSET));
                self.write_place(frame, destination(), len);
            }
            "string_next_char_boundary"
            | "arg_count"
            | "string_hash"
            | "rt_monotonic_ns"
            | "rt_wall_ns"
            | "rt_scope_open"
            | "rt_tcp_port"
            | "rt_os_error_kind"
            | "rt_process_replace" => {
                let next = self.call_runtime(&runtime_name, &values, Some(self.i64().into())).expect("i64");
                self.write_place(frame, destination(), next);
            }
            "bytes_write_string" | "rt_path_is_absolute" | "rt_cancelled" => {
                let written = self.call_runtime(&runtime_name, &values, Some(self.i8().into())).expect("i8");
                self.write_place(frame, destination(), written);
            }
            "rt_wait_fd"
            | "fs_read_to_string"
            | "fs_write_string"
            | "stdin_read_to_string"
            | "stdin_read_line"
            | "stdout_write_string"
            | "stdout_write_bytes"
            | "stdout_flush"
            | "stderr_write_string" => {
                let status =
                    self.call_runtime(&runtime_name, &values, Some(self.context.i32_type().into())).expect("i32");
                self.write_place(frame, destination(), status);
            }
            "string_char_at" | "string_byte_at" | "string_slice_utf8" | "string_from_bytes" | "string_parse_float"
            | "rt_tcp_listen" | "rt_tcp_connect" | "rt_tcp_accept" | "rt_tcp_read" | "rt_tcp_read_string"
            | "rt_tcp_write" | "rt_tls_start" | "rt_process_run" | "rt_env_var" | "rt_env_current_dir"
            | "rt_env_current_exe" | "rt_path_part" | "rt_scope_wait" => {
                self.enum_builtin(frame, &runtime_name, values, destination());
            }
            _ if name.starts_with("rt_fs_") => {
                self.enum_builtin(frame, &runtime_name, values, destination());
            }
            "stderr_write"
            | "slice_sort"
            | "rt_sleep_ns"
            | "rt_scope_select"
            | "rt_scope_limit"
            | "rt_scope_deadline"
            | "rt_scope_cancel"
            | "rt_scope_close"
            | "rt_exit"
            | "rt_tcp_stop_listening"
            | "rt_tcp_set_deadline"
            | "rt_tcp_close" => {
                self.call_runtime(&runtime_name, &values, None);
            }
            _ => {
                let out = self.entry_alloca(frame.entry, 16, 8);
                values.push(out.into());
                self.call_runtime(&runtime_name, &values, None);
                self.write_place(frame, destination(), out.into());
            }
        }
        true
    }

    /// Calls a runtime function that writes its value at the payload's
    /// address and returns a status choosing the variant: nonzero for
    /// `Some`/`Ok`. Every variant's one field sits at the same offset, so
    /// `Result`'s `Err` payload goes there too.
    fn enum_builtin(
        &self,
        frame: &Frame<'ctx, '_>,
        runtime_name: &str,
        mut values: Vec<BasicValueEnum<'ctx>>,
        destination: &Place,
    ) {
        let (name, args) = enum_name_of(&self.place_ty(frame, destination));
        let (found_variant, missing_variant) = if name == "Result" { ("Ok", "Err") } else { ("Some", "None") };
        let layout = self.layouts.enum_layout(&name, &args);
        let address = self.entry_alloca(frame.entry, layout.size, layout.align);
        let (_, payload) = self.layouts.enum_variant_field(&name, &args, found_variant, 0);
        values.push(self.offset(address, payload as i64).into());
        let found = self
            .call_runtime(runtime_name, &values, Some(self.context.i32_type().into()))
            .expect("status")
            .into_int_value();
        let found_tag = self.int(self.layouts.enum_variant_index(&name, &args, found_variant) as i64);
        let missing_tag = self.int(self.layouts.enum_variant_index(&name, &args, missing_variant) as i64);
        let is_found =
            self.builder.build_int_compare(IntPredicate::NE, found, found.get_type().const_zero(), "").expect("icmp");
        let tag = self.builder.build_select(is_found, found_tag, missing_tag, "").expect("select");
        self.store(address, 0, tag);
        self.write_place(frame, destination, address.into());
    }

    fn value_size(&self, ty: &Type) -> u64 {
        match ty {
            Type::Unit => 0,
            Type::Struct(name, _) if !self.layouts.has_struct(name) => 8,
            _ if self.is_real_aggregate(ty) => self.size_align(ty).0,
            _ => paco_mir::scalar_layout(ty).unwrap_or_else(|| panic!("no layout for {ty:?}")).size,
        }
    }

    fn cell_pointer(&self, frame: &Frame<'ctx, '_>, operand: &Operand) -> PointerValue<'ctx> {
        let value = self.as_ptr(self.operand(frame, operand));
        if matches!(self.operand_ty(frame, operand), Type::Borrow { .. }) {
            self.as_ptr(self.load(self.ptr().into(), value, 0))
        } else {
            value
        }
    }

    /// One compare-and-swap on the lock word at `lock`: whether it was `from`.
    fn exchange(&self, lock: PointerValue<'ctx>, from: IntValue<'ctx>, to: IntValue<'ctx>) -> IntValue<'ctx> {
        let ordering = AtomicOrdering::SequentiallyConsistent;
        let exchange = self.builder.build_cmpxchg(lock, from, to, ordering, ordering).expect("cmpxchg");
        self.builder.build_extract_value(exchange, 1, "").expect("success").into_int_value()
    }

    fn atomic_load(&self, address: PointerValue<'ctx>) -> IntValue<'ctx> {
        let load = self.builder.build_load(self.i64(), address, "").expect("load");
        let instruction = load.as_instruction_value().expect("load instruction");
        instruction.set_alignment(8).expect("alignment");
        instruction.set_atomic_ordering(AtomicOrdering::SequentiallyConsistent).expect("atomic");
        load.into_int_value()
    }

    /// Adds `delta` to the readers of the lock word at `lock`: whether it could.
    /// It goes to `contended` when the word has anything but readers.
    fn change_readers(
        &self,
        frame: &Frame<'ctx, '_>,
        lock: PointerValue<'ctx>,
        delta: i64,
        contended: BasicBlock<'ctx>,
    ) -> IntValue<'ctx> {
        let state = self.atomic_load(lock);
        let only_readers =
            self.builder.build_int_compare(IntPredicate::ULT, state, self.int(CELL_WRITER), "").expect("icmp");
        let exchange = self.block(frame.function);
        self.branch_if(only_readers, exchange, contended);
        self.builder.position_at_end(exchange);
        let next = self.builder.build_int_add(state, self.int(delta), "").expect("add");
        self.exchange(lock, state, next)
    }

    /// Takes the lock of a `Mutex` or an `RwLock`, in the runtime unless it is
    /// free. Returns whether the cell is poisoned.
    fn lock_cell(&self, frame: &Frame<'ctx, '_>, cell: PointerValue<'ctx>, exclusive: bool) -> BasicValueEnum<'ctx> {
        let lock = self.offset(cell, i64::from(CELL_LOCK_OFFSET));
        let contended = self.block(frame.function);
        let acquired = self.block(frame.function);
        let taken = if exclusive {
            self.exchange(lock, self.int(0), self.int(CELL_WRITER))
        } else {
            self.change_readers(frame, lock, 1, contended)
        };
        let uncontended = self.builder.get_insert_block().expect("a block");
        self.branch_if(taken, acquired, contended);
        self.builder.position_at_end(contended);
        let access = self.int(i64::from(exclusive));
        let answer =
            self.call_runtime(CELL_LOCK, &[lock.into(), access.into()], Some(self.i64().into())).expect("a result");
        self.builder.build_unconditional_branch(acquired).expect("br");
        self.builder.position_at_end(acquired);
        let poisoned = self.builder.build_phi(self.i64(), "").expect("phi");
        poisoned.add_incoming(&[(&self.int(0), uncontended), (&answer, contended)]);
        poisoned.as_basic_value()
    }

    /// Gives back the lock of a `Mutex` or an `RwLock`, in the runtime when
    /// tasks wait for it or it is poisoned.
    fn unlock_cell(&self, frame: &Frame<'ctx, '_>, cell: PointerValue<'ctx>, unlock: CellUnlock) {
        let lock = self.offset(cell, i64::from(CELL_LOCK_OFFSET));
        let contended = self.block(frame.function);
        let released = self.block(frame.function);
        let given_back = if unlock == CellUnlock::Shared {
            self.change_readers(frame, lock, -1, contended)
        } else {
            self.exchange(lock, self.int(CELL_WRITER), self.int(0))
        };
        self.branch_if(given_back, released, contended);
        self.builder.position_at_end(contended);
        self.call_unlock(cell, unlock);
        self.builder.build_unconditional_branch(released).expect("br");
        self.builder.position_at_end(released);
    }

    pub(crate) fn call_unlock(&self, cell: PointerValue<'ctx>, unlock: CellUnlock) {
        let lock = self.offset(cell, i64::from(CELL_LOCK_OFFSET));
        self.call_runtime(CELL_UNLOCK, &[lock.into(), self.int(unlock as i64).into()], None);
    }

    /// Adds `delta` to the count at `address` and returns what it was.
    pub(crate) fn add_to_count(&self, address: PointerValue<'ctx>, delta: i64, atomic: bool) -> IntValue<'ctx> {
        if atomic {
            return self.atomic_add(address, delta);
        }
        let count = self.load(self.i64().into(), address, 0).into_int_value();
        let next = self.builder.build_int_add(count, self.int(delta), "").expect("add");
        self.store(address, 0, next.into());
        count
    }

    fn atomic_add(&self, address: PointerValue<'ctx>, delta: i64) -> IntValue<'ctx> {
        self.builder
            .build_atomicrmw(AtomicRMWBinOp::Add, address, self.int(delta), AtomicOrdering::SequentiallyConsistent)
            .expect("atomicrmw")
    }

    fn cell(&self, frame: &Frame<'ctx, '_>, op: &str, args: &[Operand], destination: Option<&Place>) {
        if op == "new" {
            let ty = self.operand_ty(frame, &args[0]);
            let size = i64::from(CELL_VALUE_OFFSET) + self.value_size(&ty) as i64;
            let align = self.layouts.align_of(&ty);
            let cell = self.zeroed(self.int(1).into(), size, align, i64::from(CELL_VALUE_OFFSET));
            let cell = self.as_ptr(cell);
            self.store(cell, i64::from(CELL_COUNT_OFFSET), self.int(1).into());
            if ty != Type::Unit {
                let value = self.owned_operand(frame, &args[0]);
                self.store_field(value, &ty, cell, i64::from(CELL_VALUE_OFFSET));
            }
            self.write_place(frame, destination.expect("`new` returns a value"), cell.into());
            return;
        }
        if matches!(self.operand_ty(frame, &args[0]), Type::Int(_)) {
            self.access_cell(frame, op, args, destination);
            return;
        }
        let cell = self.cell_pointer(frame, &args[0]);
        match op {
            "address" => {
                let address = self.builder.build_ptr_to_int(cell, self.i64(), "").expect("ptrtoint");
                self.write_place(frame, destination.expect("`address` returns a value"), address.into());
            }
            "value" => {
                let value = self.offset(cell, i64::from(CELL_VALUE_OFFSET));
                self.write_place(frame, destination.expect("`value` returns the value's address"), value.into());
            }
            "get" => {
                let Some(place) = destination else { return };
                let ty = self.place_ty(frame, place);
                let value = self.copy_cell_value(frame, cell, &ty);
                self.write_place(frame, place, value);
            }
            "clone" => {
                let ty = self.operand_ty(frame, &args[0]);
                self.add_to_count(cell, 1, crosses_tasks(&ty));
                self.write_place(frame, destination.expect("`clone` returns a value"), cell.into());
            }
            "strong_count" => {
                let count = self.atomic_load(cell);
                self.write_place(frame, destination.expect("`strong_count` returns a value"), count.into());
            }
            "is_poisoned" => {
                let state = self.atomic_load(self.offset(cell, i64::from(CELL_LOCK_OFFSET)));
                let bit = self.int(1 << CELL_POISONED_BIT);
                let bit = self.builder.build_and(state, bit, "").expect("and");
                let poisoned = self.builder.build_int_compare(IntPredicate::NE, bit, self.int(0), "").expect("icmp");
                let poisoned = self.builder.build_int_z_extend(poisoned, self.i8(), "").expect("zext");
                self.write_place(frame, destination.expect("`is_poisoned` returns a value"), poisoned.into());
            }
            other => panic!("unknown shared-cell operation `{other}`"),
        }
    }

    /// The bytes of the value in `cell`, read out of it.
    fn copy_cell_value(&self, frame: &Frame<'ctx, '_>, cell: PointerValue<'ctx>, ty: &Type) -> BasicValueEnum<'ctx> {
        if !self.is_real_aggregate(ty) {
            return self.load(self.llvm_ty(ty).expect("non-unit"), cell, i64::from(CELL_VALUE_OFFSET));
        }
        let (size, align) = self.size_align(ty);
        let copy = self.entry_alloca(frame.entry, size, align);
        self.memcpy(copy, self.offset(cell, i64::from(CELL_VALUE_OFFSET)), size);
        copy.into()
    }

    /// The operations inside one method, on the address `address` gave.
    fn access_cell(&self, frame: &Frame<'ctx, '_>, op: &str, args: &[Operand], destination: Option<&Place>) {
        let cell = self.as_ptr(self.operand(frame, &args[0]));
        match op {
            "lock_shared" | "lock_exclusive" => {
                let poisoned = self.lock_cell(frame, cell, op == "lock_exclusive");
                if let Some(place) = destination {
                    self.write_place(frame, place, poisoned);
                }
            }
            "guard" => self.write_place(frame, destination.expect("`guard` returns a value"), cell.into()),
            "value" => {
                let value = self.offset(cell, i64::from(CELL_VALUE_OFFSET));
                self.write_place(frame, destination.expect("`value` returns the value's address"), value.into());
            }
            "replace" => {
                let Some(place) = destination else { return };
                let ty = self.place_ty(frame, place);
                let value = self.owned_operand(frame, &args[1]);
                let old = self.copy_cell_value(frame, cell, &ty);
                self.store_field(value, &ty, cell, i64::from(CELL_VALUE_OFFSET));
                self.write_place(frame, place, old);
            }
            other => match CellUnlock::named(other) {
                Some(unlock) => self.unlock_cell(frame, cell, unlock),
                None => panic!("unknown shared-cell operation `{other}`"),
            },
        }
    }

    fn slice_builtin(&self, frame: &Frame<'ctx, '_>, name: &str, args: &[Operand], destination: &Place) {
        if name == "slice_take" {
            self.slice_take(frame, args, destination);
        } else {
            self.slice_of_zeros(frame, args, destination);
        }
    }

    /// A zeroed heap block of `count * size` bytes whose byte `offset` is
    /// aligned for a value of alignment `align`.
    pub(crate) fn zeroed(
        &self,
        count: BasicValueEnum<'ctx>,
        size: i64,
        align: u64,
        offset: i64,
    ) -> BasicValueEnum<'ctx> {
        let size = self.int(size).into();
        let i64_ty = Some(self.i64().into());
        if align <= ALLOCATOR_ALIGN {
            return self.call_runtime("paco_calloc", &[count, size], i64_ty).expect("paco_calloc");
        }
        let args = [count, size, self.int(align as i64).into(), self.int(offset).into()];
        self.call_runtime("paco_calloc_aligned", &args, i64_ty).expect("paco_calloc_aligned")
    }

    fn slice_of_zeros(&self, frame: &Frame<'ctx, '_>, args: &[Operand], destination: &Place) {
        let elem_ty = slice_elem_of(&self.place_ty(frame, destination));
        let size = element_size(&elem_ty, self.layouts);
        let len = self.coerce(self.operand(frame, &args[0]), self.i64().into());
        // `paco_calloc` would read a negative length as a huge unsigned count.
        let negative =
            self.builder.build_int_compare(IntPredicate::SLT, len.into_int_value(), self.int(0), "").expect("icmp");
        self.panic_if(frame.function, negative, "negative slice length");
        let align = self.layouts.align_of(&elem_ty);
        let data = self.zeroed(len, size as i64, align, 0);
        let descriptor = self.entry_alloca(frame.entry, 16, 8);
        self.store(descriptor, i64::from(SLICE_DATA_OFFSET), self.as_ptr(data).into());
        self.store(descriptor, i64::from(SLICE_LEN_OFFSET), len);
        self.write_place(frame, destination, descriptor.into());
    }

    /// `value_replace(dest, value)`: takes the value at `dest` out and stores
    /// `value` over it, cloning and dropping neither.
    fn value_replace(&self, frame: &Frame<'ctx, '_>, args: &[Operand], destination: &Place) {
        let ty = self.place_ty(frame, destination);
        let address = self.as_ptr(self.operand(frame, &args[0]));
        let value = self.owned_operand(frame, &args[1]);
        if let Some(old) = self.take_at(frame, None, address, &ty) {
            self.store_field(value, &ty, address, 0);
            self.write_place(frame, destination, old);
        }
    }

    /// `slice_take(xs, i)`: copies `xs[i]`'s bytes out without cloning them,
    /// then zeroes the slot, so the element has exactly one owner afterwards.
    fn slice_take(&self, frame: &Frame<'ctx, '_>, args: &[Operand], destination: &Place) {
        let elem_ty = slice_elem_of(&self.operand_ty(frame, &args[0]));
        let base = self.as_ptr(self.operand(frame, &args[0]));
        let view = self.elements_at(base, &self.operand_ty(frame, &args[0]));
        let address = self.element_address(frame, view, &args[1], &elem_ty);
        if let Some(value) = self.take_at(frame, None, address, &elem_ty) {
            self.write_place(frame, destination, value);
        }
    }
}

fn float_format_code(width: FloatWidth) -> u64 {
    match width {
        FloatWidth::F32 => 4,
        FloatWidth::F64 => 5,
        small => small_float_code(small),
    }
}

fn small_float_code(width: FloatWidth) -> u64 {
    match width {
        FloatWidth::F16 => 0,
        FloatWidth::BF16 => 1,
        FloatWidth::F8E4M3 => 2,
        FloatWidth::F8E5M2 => 3,
        FloatWidth::F64 | FloatWidth::F32 => unreachable!("not a small float"),
    }
}

fn borrowed_locals(body: &Body) -> HashSet<u32> {
    body.blocks
        .iter()
        .flat_map(|block| &block.statements)
        .filter_map(|statement| match statement {
            Statement::Assign(_, Rvalue::Ref { place: Place::Local(local), .. }) => Some(local.0),
            _ => None,
        })
        .collect()
}

fn strip_borrow(ty: &Type) -> &Type {
    match ty {
        Type::Borrow { ty, .. } => strip_borrow(ty),
        other => other,
    }
}

fn slice_elem_of(ty: &Type) -> Type {
    match ty {
        Type::Slice(elem) => elem.as_ref().clone(),
        Type::Array(args) => args[0].clone(),
        Type::Borrow { ty, .. } => slice_elem_of(ty),
        other => panic!("expected a slice type, found {other:?}"),
    }
}

fn struct_name_of(ty: &Type) -> (String, Vec<Type>) {
    match ty {
        Type::Struct(name, args) => (name.clone(), args.clone()),
        Type::Borrow { ty, .. } => struct_name_of(ty),
        other => panic!("expected a struct type, found {other:?}"),
    }
}

fn enum_name_of(ty: &Type) -> (String, Vec<Type>) {
    match ty {
        Type::Enum(name, args) => (name.clone(), args.clone()),
        Type::Borrow { ty, .. } => enum_name_of(ty),
        other => panic!("expected an enum type, found {other:?}"),
    }
}

pub(crate) fn block_index(id: BasicBlockId) -> usize {
    id.0 as usize
}

fn body_strings(body: &Body) -> Vec<String> {
    let mut out = Vec::new();
    for block in &body.blocks {
        for statement in &block.statements {
            match statement {
                Statement::Assign(place, rvalue) => {
                    place_strings(place, &mut out);
                    rvalue_strings(rvalue, &mut out);
                }
                Statement::Store { address, value, .. } => {
                    operand_strings(address, &mut out);
                    operand_strings(value, &mut out);
                }
                Statement::FreeBox { address, .. } => operand_strings(address, &mut out),
                Statement::Drop(_) | Statement::Forget(_) | Statement::StorageDead(_) => {}
            }
        }
        match &block.terminator {
            Terminator::SwitchInt { discriminant: operand, .. }
            | Terminator::Return(operand)
            | Terminator::Yield { value: operand, .. } => operand_strings(operand, &mut out),
            Terminator::Call { args, destination, .. } => {
                args.iter().for_each(|arg| operand_strings(arg, &mut out));
                if let Some(place) = destination {
                    place_strings(place, &mut out);
                }
            }
            Terminator::CallIndirect { callee, args, destination, .. } => {
                operand_strings(callee, &mut out);
                args.iter().for_each(|arg| operand_strings(arg, &mut out));
                if let Some(place) = destination {
                    place_strings(place, &mut out);
                }
            }
            Terminator::Goto(_) | Terminator::Unreachable => {}
        }
    }
    out
}

fn operand_strings(operand: &Operand, out: &mut Vec<String>) {
    match operand {
        Operand::Constant(Constant::Str(text)) => out.push(text.clone()),
        Operand::Copy(place) | Operand::Move(place) => place_strings(place, out),
        Operand::Constant(_) => {}
    }
}

fn place_strings(place: &Place, out: &mut Vec<String>) {
    match place {
        Place::Local(_) => {}
        Place::Field { base, .. } | Place::VariantField { base, .. } => place_strings(base, out),
        Place::Index { base, index } => {
            place_strings(base, out);
            operand_strings(index, out);
        }
        Place::Deref { address, .. } => operand_strings(address, out),
    }
}

fn rvalue_strings(rvalue: &Rvalue, out: &mut Vec<String>) {
    match rvalue {
        Rvalue::Use(operand)
        | Rvalue::UnaryOp(_, operand)
        | Rvalue::Cast { operand, .. }
        | Rvalue::Load { address: operand, .. } => operand_strings(operand, out),
        Rvalue::BinaryOp(_, left, right) => {
            operand_strings(left, out);
            operand_strings(right, out);
        }
        Rvalue::Aggregate { fields, .. } | Rvalue::Math(_, fields) | Rvalue::Generator { args: fields, .. } => {
            fields.iter().for_each(|field| operand_strings(field, out))
        }
        Rvalue::Clone(place) | Rvalue::Ref { place, .. } | Rvalue::Discriminant(place) | Rvalue::SliceLen(place) => {
            place_strings(place, out)
        }
        Rvalue::Subslice { place, start, end } => {
            place_strings(place, out);
            operand_strings(start, out);
            operand_strings(end, out);
        }
        Rvalue::RawAlloc { .. }
        | Rvalue::FuncAddr(_)
        | Rvalue::Vtable { .. }
        | Rvalue::StaticEnv(_)
        | Rvalue::DropGlue(_)
        | Rvalue::Quote { .. } => {}
    }
}
