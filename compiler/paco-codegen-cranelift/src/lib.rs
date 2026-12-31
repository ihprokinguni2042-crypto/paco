//! Cranelift dev codegen backend: lowers `paco-mir::Body` to Cranelift IR.

mod c_struct;
mod debug;
mod drop;
mod generator;
mod memory;

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{
    AbiParam, AtomicRmwOp, FuncRef, GlobalValue, InstBuilder, MemFlagsData, Signature, SourceLoc, StackSlot,
    StackSlotData, StackSlotKind, TrapCode, UserFuncName, Value, types,
};
use cranelift_codegen::isa::{TargetFrontendConfig, TargetIsa};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch, Variable};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module};

use drop::Glue;
use generator::Suspended;
use paco_mir::generator::GeneratorFrame;
use paco_mir::glue::{
    CELL_COUNT_OFFSET, CELL_LOCK, CELL_LOCK_OFFSET, CELL_POISONED_BIT, CELL_UNLOCK, CELL_VALUE_OFFSET, CELL_WRITER,
    CLOSURE_HEADER, CellUnlock, MAX_REGISTER_OWNERS, SLICE_DATA_OFFSET, SLICE_LEN_OFFSET, STATIC_ENV_COUNT,
    VTABLE_HEADER, boxed, crosses_tasks,
};
use paco_mir::placement::Placement;
use paco_mir::{
    ALLOCATOR_ALIGN, BOX_NEW, BasicBlockId, BinOp, Body, MathOp, Operand, Place, Profile, Rvalue, SigAbi, Statement,
    Terminator, TypeLayouts, UnOp,
};
use paco_types::{FloatWidth, IntWidth, Type};

pub fn host_isa() -> Result<Arc<dyn TargetIsa>, String> {
    target_isa(None)
}

/// The ISA for `triple`, or for the host when `triple` is `None`.
pub fn target_isa(triple: Option<&str>) -> Result<Arc<dyn TargetIsa>, String> {
    target_isa_with(triple, false, "none")
}

fn target_isa_with(triple: Option<&str>, frame_pointers: bool, opt_level: &str) -> Result<Arc<dyn TargetIsa>, String> {
    let mut flag_builder = settings::builder();
    flag_builder.set("is_pic", "true").map_err(|error| error.to_string())?;
    flag_builder.set("opt_level", opt_level).map_err(|error| error.to_string())?;
    // A frame larger than the guard page below the stack must not step over it.
    flag_builder.set("enable_probestack", "true").map_err(|error| error.to_string())?;
    flag_builder.set("probestack_strategy", "inline").map_err(|error| error.to_string())?;
    if frame_pointers {
        flag_builder.set("preserve_frame_pointers", "true").map_err(|error| error.to_string())?;
    }
    let isa_builder = match triple {
        None => cranelift_native::builder().map_err(|error| format!("unsupported host: {error}"))?,
        Some(name) => {
            let triple: target_lexicon::Triple =
                name.parse().map_err(|error| format!("unsupported target triple `{name}`: {error}"))?;
            cranelift_codegen::isa::lookup(triple)
                .map_err(|error| format!("unsupported target triple `{name}`: {error}"))?
        }
    };
    isa_builder.finish(settings::Flags::new(flag_builder)).map_err(|error| error.to_string())
}

/// Buffers bodies, then declares and defines them all in one object file.
pub struct CraneliftBackend<'a> {
    bodies: Vec<(String, Body)>,
    imports: Vec<(String, Body)>,
    externs: Vec<(String, Vec<Type>, Type)>,
    layouts: &'a TypeLayouts<'a>,
    sources: Option<&'a paco_span::SourceMap>,
}

impl<'a> CraneliftBackend<'a> {
    pub fn new(externs: Vec<(String, Vec<Type>, Type)>, layouts: &'a TypeLayouts<'a>) -> Self {
        Self { bodies: Vec::new(), imports: Vec::new(), externs, layouts, sources: None }
    }

    /// Resolves panic locations against `sources`.
    pub fn with_sources(mut self, sources: &'a paco_span::SourceMap) -> Self {
        self.sources = Some(sources);
        self
    }
}

impl paco_mir::Backend for CraneliftBackend<'_> {
    fn lower_body(&mut self, name: &str, body: &Body) -> Result<(), String> {
        self.bodies.push((name.to_string(), body.clone()));
        Ok(())
    }

    fn declare_body(&mut self, name: &str, body: &Body) -> Result<(), String> {
        self.imports.push((name.to_string(), body.clone()));
        Ok(())
    }

    fn finish(self, target: &paco_mir::Target) -> Result<paco_mir::ObjectFile, String> {
        let debug = target.profile == Profile::Debug;
        let isa = target_isa_with(target.triple.as_deref(), debug, if debug { "none" } else { "speed" })?;
        // A section per function lets `--gc-sections` drop the ones nothing
        // calls, and the parts of the runtime only they use.
        let elf = isa.triple().binary_format == target_lexicon::BinaryFormat::Elf;
        let mut builder = cranelift_object::ObjectBuilder::new(isa, "paco", cranelift_module::default_libcall_names())
            .map_err(|error| error.to_string())?;
        builder.per_function_section(elf);
        let mut module = cranelift_object::ObjectModule::new(builder);
        let locator = self.sources.map(paco_mir::SourceLocator::new);
        let mut panic_data = PanicData { locator: locator.as_ref(), debug, ..PanicData::default() };
        define_all(&mut module, &self.bodies, &self.imports, &self.externs, self.layouts, &mut panic_data)?;
        let mut product = module.finish();
        debug::emit(&mut product, &panic_data.functions, &panic_data.locations)?;
        let macho = product.object.format() == cranelift_object::object::BinaryFormat::MachO;
        let mut bytes = product.emit().map_err(|error| error.to_string())?;
        if macho && !panic_data.functions.is_empty() {
            debug::place_macho_debug_addresses(&mut bytes)?;
        }
        Ok(bytes)
    }
}

/// Declares `runtime/paco-runtime-ffi`'s entry points as external
/// (`Linkage::Import`) functions — resolved at link time against
/// `libpaco_runtime_ffi.a` (`paco-link`'s job, not this crate's), not
/// defined here. Signatures must match `paco-runtime-ffi/src/lib.rs`'s
/// real `extern "C"` functions exactly: every pointer and `usize` param is
/// `I64` (pointer width on this dev backend's only target, x86_64 — the
/// same convention `clif_type`/`place_address` already use throughout this
/// file), matching the C ABI these functions were written against.
#[derive(Clone, Copy)]
enum FfiReturn {
    None,
    Status,
    Pointer,
}

fn declare_ffi_functions<M: Module>(module: &mut M) -> HashMap<String, FuncId> {
    let mut func_ids = HashMap::new();
    let mut declare = |module: &mut M, name: &str, params: usize, returns: FfiReturn| {
        let mut sig = module.make_signature();
        for _ in 0..params {
            sig.params.push(AbiParam::new(types::I64));
        }
        match returns {
            FfiReturn::None => {}
            FfiReturn::Status => sig.returns.push(AbiParam::new(types::I32)),
            FfiReturn::Pointer => sig.returns.push(AbiParam::new(types::I64)),
        }
        let func_id = module
            .declare_function(name, Linkage::Import, &sig)
            .unwrap_or_else(|error| panic!("failed to declare `{name}`: {error}"));
        func_ids.insert(name.to_string(), func_id);
    };
    // (capacity, element_size, element_align, drop_fn, sender_out, receiver_out) -> ()
    declare(module, "paco_rt_channel", 6, FfiReturn::None);
    // (sender, value) -> i32
    declare(module, "paco_rt_send", 2, FfiReturn::Status);
    // (receiver, value_out) -> i32
    declare(module, "paco_rt_recv", 2, FfiReturn::Status);
    // (sender) -> ()
    declare(module, "paco_rt_sender_close", 1, FfiReturn::None);
    // (receiver) -> ()
    declare(module, "paco_rt_receiver_close", 1, FfiReturn::None);
    // (handle, result_out, result_len, message_out) -> i32
    declare(module, "paco_rt_join", 4, FfiReturn::Status);
    // (thunk, captures, captures_len, result_len) -> *mut JoinHandleOpaque
    declare(module, "paco_rt_spawn", 4, FfiReturn::Pointer);
    declare(module, "paco_rt_spawn_blocking", 4, FfiReturn::Pointer);
    declare(module, "paco_rt_start_task", 0, FfiReturn::None);
    declare(module, "paco_calloc", 2, FfiReturn::Pointer);
    // (arms, count, timeout_ns) -> i64 (the arm's index, or count)
    declare(module, "paco_rt_select", 3, FfiReturn::Pointer);
    declare(module, "paco_calloc_aligned", 4, FfiReturn::Pointer);
    func_ids
}

fn declare_extern_functions<M: Module>(
    module: &mut M,
    externs: &[(String, Vec<Type>, Type)],
    c_abis: &HashMap<String, SigAbi>,
) -> HashMap<String, FuncId> {
    let mut func_ids = HashMap::new();
    for (name, params, return_ty) in externs {
        let mut sig = module.make_signature();
        if let Some(abi) = c_abis.get(name) {
            c_struct::declare(&mut sig, abi, params, return_ty);
        } else {
            sig.params.extend(params.iter().filter_map(clif_type).map(AbiParam::new));
            sig.returns.extend(clif_type(return_ty).map(AbiParam::new));
        }
        let func_id = module
            .declare_function(name, Linkage::Import, &sig)
            .unwrap_or_else(|error| panic!("failed to declare extern function `{name}`: {error}"));
        func_ids.insert(name.clone(), func_id);
    }
    func_ids
}

pub fn declare_and_define<M: Module>(
    module: &mut M,
    bodies: &[(String, Body)],
    externs: &[(String, Vec<Type>, Type)],
    layouts: &TypeLayouts<'_>,
) -> Result<HashMap<String, FuncId>, String> {
    declare_and_define_with_imports(module, bodies, &[], externs, layouts)
}

/// Like [`declare_and_define`], with `imports` declared but defined elsewhere.
pub fn declare_and_define_with_imports<M: Module>(
    module: &mut M,
    bodies: &[(String, Body)],
    imports: &[(String, Body)],
    externs: &[(String, Vec<Type>, Type)],
    layouts: &TypeLayouts<'_>,
) -> Result<HashMap<String, FuncId>, String> {
    define_all(module, bodies, imports, externs, layouts, &mut PanicData::default())
}

fn define_all<M: Module>(
    module: &mut M,
    bodies: &[(String, Body)],
    imports: &[(String, Body)],
    externs: &[(String, Vec<Type>, Type)],
    layouts: &TypeLayouts<'_>,
    panic_data: &mut PanicData<'_>,
) -> Result<HashMap<String, FuncId>, String> {
    let mut func_ids = declare_ffi_functions(module);
    let c_abis = c_struct::signatures(module, bodies.iter().chain(imports), externs, layouts);
    func_ids.extend(declare_extern_functions(module, externs, &c_abis));
    if let Some((_, entry)) = bodies.iter().find(|(name, _)| name == paco_mir::ENTRY_SYMBOL) {
        let data_id = module
            .declare_data(paco_mir::ENTRY_RETURNS_VALUE_SYMBOL, Linkage::Export, false, false)
            .map_err(|error| error.to_string())?;
        let mut description = DataDescription::new();
        description.define(Box::new([(entry.return_ty != Type::Unit) as u8]));
        module.define_data(data_id, &description).map_err(|error| error.to_string())?;
    }
    for (name, body) in imports {
        let sig = make_signature(module, body, layouts, c_abis.get(name));
        let func_id = module
            .declare_function(name, Linkage::Import, &sig)
            .map_err(|error| format!("failed to declare `{name}`: {error}"))?;
        func_ids.insert(name.clone(), func_id);
    }
    for (name, body) in bodies {
        let sig = make_signature(module, body, layouts, c_abis.get(name));
        let func_id = module
            .declare_function(name, Linkage::Export, &sig)
            .map_err(|error| format!("failed to declare `{name}`: {error}"))?;
        func_ids.insert(name.clone(), func_id);
    }

    let params = bodies
        .iter()
        .chain(imports)
        .map(|(name, body)| {
            (name.clone(), body.locals[..body.param_count].iter().map(|local| local.ty.clone()).collect())
        })
        .collect();
    let all_bodies: Vec<(String, Body)> = bodies.iter().chain(imports).cloned().collect();
    let user_drops: HashMap<Type, FuncId> = paco_mir::glue::user_drop_fns(&all_bodies, layouts)
        .into_iter()
        .map(|(ty, name)| (ty, func_ids[&name]))
        .collect();
    let glue = drop::build_glue(module, bodies, layouts, &user_drops)?;
    let frames = bodies
        .iter()
        .filter(|(_, body)| body.generator_params.is_some())
        .map(|(name, body)| (name.clone(), GeneratorFrame::of(body, layouts, |ty| glue.needs_drop(ty))))
        .collect();
    let callees = Callees { params, c_abis, frames };

    let mut ctx = module.make_context();
    let mut fb_ctx = FunctionBuilderContext::new();
    for (name, body) in bodies {
        let func_id = func_ids[name];
        ctx.func.signature = make_signature(module, body, layouts, callees.c_abis.get(name));
        ctx.func.name = UserFuncName::user(0, func_id.as_u32());
        compile_function_with(
            module,
            &mut ctx,
            &mut fb_ctx,
            body,
            &func_ids,
            layouts,
            &glue,
            &callees,
            callees.frames.get(name),
            panic_data,
            Some((name, func_id)),
        );
        module.define_function(func_id, &mut ctx).map_err(|error| format!("failed to define `{name}`: {error}"))?;
        if panic_data.debug
            && let Some(code) = ctx.compiled_code()
        {
            let rows = code
                .buffer
                .get_srclocs_sorted()
                .iter()
                .filter(|range| !range.loc.is_default())
                .map(|range| (range.start, range.loc.bits()))
                .collect();
            panic_data.functions.push(debug::DebugFunction { id: func_id, size: code.buffer.total_size(), rows });
        }
        module.clear_context(&mut ctx);
    }

    Ok(func_ids)
}

fn clif_type(ty: &Type) -> Option<types::Type> {
    match ty {
        Type::Int(IntWidth::I8 | IntWidth::U8) => Some(types::I8),
        Type::Int(IntWidth::I16 | IntWidth::U16) => Some(types::I16),
        Type::Int(IntWidth::I32 | IntWidth::U32) => Some(types::I32),
        Type::Int(IntWidth::I64 | IntWidth::U64) => Some(types::I64),
        Type::Char => Some(types::I32),
        Type::Float(width) => Some(float_storage_type(*width)),
        Type::Bool => Some(types::I8),
        Type::Unit | Type::Never => None,
        Type::Struct(_, _) | Type::Enum(_, _) | Type::Tuple(_) | Type::Array(_) => Some(types::I64),
        // A 16-byte [data_ptr, len] descriptor (see `SLICE_DATA_OFFSET`/
        // `SLICE_LEN_OFFSET`) can't fit in one Cranelift SSA value — like a
        // struct/enum, a `[]T`-typed local's `Variable` holds the
        // descriptor's own address, not the descriptor itself.
        Type::Slice(_) | Type::String => Some(types::I64),
        // A borrow is the address of what it points at. A view is an aggregate
        // like `[]T` (see `is_real_aggregate`): the address of its own
        // `[data_ptr, len]` pair.
        Type::Borrow { .. } | Type::RawPointer { .. } | Type::Fn(..) => Some(types::I64),
        other => panic!("codegen for this type is not implemented yet: {other:?}"),
    }
}

fn float_storage_type(width: FloatWidth) -> types::Type {
    match width {
        FloatWidth::F64 => types::F64,
        FloatWidth::F32 => types::F32,
        FloatWidth::F16 | FloatWidth::BF16 => types::I16,
        FloatWidth::F8E4M3 | FloatWidth::F8E5M2 => types::I8,
    }
}

fn small_float_code(width: FloatWidth) -> Option<i64> {
    match width {
        FloatWidth::F16 => Some(0),
        FloatWidth::BF16 => Some(1),
        FloatWidth::F8E4M3 => Some(2),
        FloatWidth::F8E5M2 => Some(3),
        FloatWidth::F64 | FloatWidth::F32 => None,
    }
}

fn float_format_code(width: FloatWidth) -> i64 {
    small_float_code(width).unwrap_or(if width == FloatWidth::F32 { 4 } else { 5 })
}

fn call_runtime<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    name: &str,
    params: &[types::Type],
    ret: types::Type,
    args: &[Value],
) -> Value {
    let mut sig = module.make_signature();
    sig.params.extend(params.iter().map(|ty| AbiParam::new(*ty)));
    sig.returns.push(AbiParam::new(ret));
    let func_id = module
        .declare_function(name, Linkage::Import, &sig)
        .unwrap_or_else(|error| panic!("failed to declare `{name}`: {error}"));
    let func_ref = module.declare_func_in_func(func_id, builder.func);
    let call = builder.ins().call(func_ref, args);
    builder.inst_results(call)[0]
}

fn float_to_f64<M: Module>(module: &mut M, builder: &mut FunctionBuilder, value: Value, width: FloatWidth) -> Value {
    match width {
        FloatWidth::F64 => value,
        FloatWidth::F32 => builder.ins().fpromote(types::F64, value),
        small => {
            let bits = builder.ins().uextend(types::I32, value);
            let code = builder.ins().iconst(types::I32, small_float_code(small).expect("small format"));
            call_runtime(module, builder, "paco_float_to_f64", &[types::I32, types::I32], types::F64, &[bits, code])
        }
    }
}

fn f64_to_float<M: Module>(module: &mut M, builder: &mut FunctionBuilder, value: Value, width: FloatWidth) -> Value {
    match width {
        FloatWidth::F64 => value,
        FloatWidth::F32 => builder.ins().fdemote(types::F32, value),
        small => {
            let code = builder.ins().iconst(types::I32, small_float_code(small).expect("small format"));
            let bits = call_runtime(
                module,
                builder,
                "paco_float_from_f64",
                &[types::F64, types::I32],
                types::I32,
                &[value, code],
            );
            builder.ins().ireduce(float_storage_type(small), bits)
        }
    }
}

fn compile_math<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    op: MathOp,
    values: &[Value],
    width: FloatWidth,
) -> Value {
    if small_float_code(width).is_some() {
        let wide: Vec<Value> = values.iter().map(|value| float_to_f64(module, builder, *value, width)).collect();
        let result = compile_math(module, builder, op, &wide, FloatWidth::F64);
        return f64_to_float(module, builder, result, width);
    }
    match op {
        MathOp::Sqrt => builder.ins().sqrt(values[0]),
        MathOp::Abs => builder.ins().fabs(values[0]),
        MathOp::Min => builder.ins().fmin(values[0], values[1]),
        MathOp::Max => builder.ins().fmax(values[0], values[1]),
        _ => {
            let symbol = op.runtime_symbol().expect("a runtime math function");
            let wide: Vec<Value> = values.iter().map(|value| float_to_f64(module, builder, *value, width)).collect();
            let params = vec![types::F64; wide.len()];
            let result = call_runtime(module, builder, symbol, &params, types::F64, &wide);
            f64_to_float(module, builder, result, width)
        }
    }
}

/// C `fmod`, which is exact, so computing `f16`/`bf16` in `f64` is too.
fn compile_float_rem<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    left: Value,
    right: Value,
    width: FloatWidth,
) -> Value {
    if width == FloatWidth::F32 {
        return call_runtime(module, builder, "paco_math_fmodf", &[types::F32, types::F32], types::F32, &[left, right]);
    }
    let wide = [float_to_f64(module, builder, left, width), float_to_f64(module, builder, right, width)];
    let result = call_runtime(module, builder, "paco_math_fmod", &[types::F64, types::F64], types::F64, &wide);
    f64_to_float(module, builder, result, width)
}

fn make_signature<M: Module>(module: &M, body: &Body, layouts: &TypeLayouts<'_>, c_abi: Option<&SigAbi>) -> Signature {
    let mut sig = module.make_signature();
    if let Some(abi) = c_abi {
        let params: Vec<Type> = body.locals[..body.param_count].iter().map(|local| local.ty.clone()).collect();
        c_struct::declare(&mut sig, abi, &params, &body.return_ty);
        return sig;
    }
    if is_real_aggregate(&body.return_ty, layouts) {
        sig.params.push(AbiParam::new(types::I64));
    }
    for local in &body.locals[..body.param_count] {
        if let Some(ty) = clif_type(&local.ty) {
            sig.params.push(AbiParam::new(ty));
        }
    }
    if let Some(ty) = clif_type(&body.return_ty) {
        sig.returns.push(AbiParam::new(ty));
    }
    sig
}

/// Where a local's value actually lives. Most locals are plain Cranelift
/// `Variable`s (SSA registers with no memory address at all) — cheap, and
/// correct for everything that is never borrowed. A local that `&`/`&mut`
/// is ever taken of (`Rvalue::Ref`) needs a real address instead, so it is
/// promoted to a stack slot up front, before any codegen for the function
/// body runs (never mixed mid-function — the storage kind is fixed for the
/// local's whole lifetime, avoiding any question of which one is the
/// current source of truth after the first borrow). A struct/enum-typed
/// local is never promoted even if borrowed: its `Variable` already holds
/// the *address* of its own (already stack-allocated) storage, established
/// when it was built via `Rvalue::Aggregate`, so taking its address is
/// already just reading that `Variable` — the same reason `place_address`'s
/// `Place::Local` arm below returns the raw value, not a load, for it.
#[derive(Clone, Copy)]
enum LocalStorage {
    Unit,
    Register(Variable),
    Stack(Memory, types::Type),
    /// A scalar that a generator keeps while it is suspended. Nothing borrows
    /// it, so a place that starts from it goes through its value, as for
    /// `Register`.
    Kept(Memory, types::Type),
    /// The storage, and the value's size.
    Aggregate(Memory, u64),
}

/// Where the storage of a local is.
#[derive(Clone, Copy)]
enum Memory {
    /// A stack slot, and the alignment of what is in it.
    Slot(StackSlot, u64),
    /// At an offset from an address: in a generator's block, or where the
    /// caller has it.
    At(Value, i32),
}

impl Memory {
    fn address(self, builder: &mut FunctionBuilder) -> Value {
        match self {
            Memory::Slot(slot, align) => stack_slot_address(builder, slot, align),
            Memory::At(base, offset) => builder.ins().iadd_imm_s(base, i64::from(offset)),
        }
    }

    fn load(self, builder: &mut FunctionBuilder, ty: types::Type) -> Value {
        let address = self.address(builder);
        builder.ins().load(ty, MEMORY, address, 0)
    }

    fn store(self, builder: &mut FunctionBuilder, value: Value) {
        let address = self.address(builder);
        builder.ins().store(MEMORY, value, address, 0);
    }
}

/// What a function needs to know of the others it names.
#[derive(Default)]
struct Callees {
    params: HashMap<String, Vec<Type>>,
    c_abis: HashMap<String, SigAbi>,
    /// The layout of each generator, by its resume function.
    frames: HashMap<String, GeneratorFrame>,
}

/// Bundles the read-only, per-function context every codegen helper needs,
/// so functions taking it don't each spell out `locals`/`body`/`layouts`.
struct Ctx<'a> {
    locals: &'a [LocalStorage],
    body: &'a Body,
    layouts: &'a TypeLayouts<'a>,
    strings: HashMap<String, GlobalValue>,
    /// The caller-supplied address to write this function's own return
    /// value into, when `body.return_ty` is a real aggregate — `None`
    /// otherwise. Set once at function entry from the leading hidden
    /// parameter `make_signature` adds in that case.
    sret_addr: Option<Value>,
    glue: &'a Glue,
    glue_refs: HashMap<Type, (FuncRef, FuncRef)>,
    /// Set while a local owns a value that still has to be dropped.
    flags: Vec<Option<Flag>>,
    callees: &'a Callees,
    /// In the resume function of a generator.
    generator: Option<Suspended<'a>>,
    /// The block and statement being compiled.
    position: std::cell::Cell<(usize, usize)>,
    /// How this function crosses the C boundary, if structs do so by value.
    c_abi: Option<&'a SigAbi>,
    panics: PanicSites,
    config: TargetFrontendConfig,
    placement: Placement,
}

impl Ctx<'_> {
    /// The slot of the local the current statement or call writes, if the
    /// value can be built right there.
    fn in_place(&self, builder: &mut FunctionBuilder, place: &Place) -> Option<Value> {
        let Place::Local(local) = place else { return None };
        let LocalStorage::Aggregate(memory, _) = self.locals[local.0 as usize] else { return None };
        self.placement.in_place.contains(&self.position.get()).then(|| memory.address(builder))
    }

    fn needs_drop(&self, ty: &Type) -> bool {
        self.glue.needs_drop(ty)
    }

    fn set_flag(&self, builder: &mut FunctionBuilder, local: paco_mir::Local, owned: bool) {
        if let Some(flag) = self.flags[local.0 as usize] {
            flag.set(builder, owned);
        }
    }
}

/// Whether a local owns a value that still has to be dropped.
#[derive(Clone, Copy)]
enum Flag {
    Variable(Variable),
    Memory(Memory),
}

impl Flag {
    fn set(self, builder: &mut FunctionBuilder, owned: bool) {
        let value = builder.ins().iconst(types::I8, i64::from(owned));
        match self {
            Flag::Variable(variable) => builder.def_var(variable, value),
            Flag::Memory(memory) => memory.store(builder, value),
        }
    }

    fn get(self, builder: &mut FunctionBuilder) -> Value {
        match self {
            Flag::Variable(variable) => builder.use_var(variable),
            Flag::Memory(memory) => memory.load(builder, types::I8),
        }
    }
}

/// Every local ever appearing as `&local`/`&mut local`'s direct target
/// (`Rvalue::Ref { place: Place::Local(_), .. }`) across the whole body —
/// see [`LocalStorage`] for why this determines its storage kind.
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

/// Whether `ty` is a struct/enum whose `Variable` already holds its own
/// address by construction (built via `Rvalue::Aggregate`, which
/// stack-allocates and returns that address) — `false` for a prelude
/// opaque handle type (`Sender`/`Receiver`/`JoinHandle`/`Generator`, RFC
/// 0013, the prelude), which has no `Item::Struct` declaration and is never built via
/// `Aggregate` at all, so it needs the same stack-slot promotion a scalar
/// does when borrowed. See [`LocalStorage`].
fn is_real_aggregate(ty: &Type, layouts: &TypeLayouts<'_>) -> bool {
    matches!(ty, Type::Struct(name, _) if layouts.has_struct(name))
        || matches!(ty, Type::Enum(..) | Type::Tuple(_) | Type::Array(_))
        // A `[]T`-typed local's `Variable` also already holds its own
        // address (whatever produced it — `Rvalue::RawAlloc`-and-store
        // today, eventually `slice_of_zeros`'s own codegen — returns an
        // address, matching `Rvalue::Aggregate`'s convention for structs).
        || matches!(ty, Type::Slice(_) | Type::String)
        || paco_mir::is_view(ty)
}

pub fn compile_function<M: Module>(
    module: &mut M,
    ctx: &mut cranelift_codegen::Context,
    fb_ctx: &mut FunctionBuilderContext,
    body: &Body,
    func_ids: &HashMap<String, FuncId>,
    layouts: &TypeLayouts<'_>,
) {
    compile_function_with(
        module,
        ctx,
        fb_ctx,
        body,
        func_ids,
        layouts,
        &Glue::default(),
        &Callees::default(),
        None,
        &mut PanicData::default(),
        None,
    );
}

/// The trap ending a block control never reaches. A `const`, so a code
/// `TrapCode::user` rejects fails the build instead of a compile.
const PACO_TRAP: TrapCode = TrapCode::unwrap_user(1);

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
const RUNTIME_INTRINSICS: [&str; 78] = [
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

/// Module-wide data behind panic reports: NUL-terminated file names and
/// messages, declared once.
#[derive(Default)]
struct PanicData<'a> {
    locator: Option<&'a paco_mir::SourceLocator<'a>>,
    /// Debug builds keep frame pointers, pass them to panic reports and
    /// emit line tables.
    debug: bool,
    files: HashMap<String, cranelift_module::DataId>,
    messages: HashMap<&'static str, cranelift_module::DataId>,
    locations: Vec<(String, u32, u32)>,
    location_ids: HashMap<(String, u32, u32), u32>,
    functions: Vec<debug::DebugFunction>,
}

impl PanicData<'_> {
    fn c_string<M: Module>(module: &mut M, text: &str) -> cranelift_module::DataId {
        let data_id = module
            .declare_anonymous_data(false, false)
            .unwrap_or_else(|error| panic!("failed to declare a string constant: {error}"));
        let mut description = DataDescription::new();
        description.define(text.bytes().chain([0]).collect());
        module
            .define_data(data_id, &description)
            .unwrap_or_else(|error| panic!("failed to define a string constant: {error}"));
        data_id
    }

    /// The per-function view: every location `body` can panic at, and the
    /// runtime entries it calls.
    fn sites<M: Module>(
        &mut self,
        module: &mut M,
        builder: &mut FunctionBuilder,
        body: &Body,
        own: Option<FuncId>,
    ) -> PanicSites {
        let sig = |params: &[types::Type]| {
            let mut sig = module.make_signature();
            sig.params.extend(params.iter().map(|ty| AbiParam::new(*ty)));
            sig
        };
        let i64_ = types::I64;
        let signatures = [
            ("paco_rt_panic", sig(&[i64_; 4])),
            ("paco_rt_panic_str", sig(&[i64_; 4])),
            ("paco_rt_panic_bounds", sig(&[i64_; 5])),
            ("paco_rt_panic_range", sig(&[i64_; 6])),
        ];
        let [panic, panic_str, panic_bounds, panic_range] = signatures.map(|(name, sig)| {
            let func_id = module
                .declare_function(name, Linkage::Import, &sig)
                .unwrap_or_else(|error| panic!("failed to declare `{name}`: {error}"));
            module.declare_func_in_func(func_id, builder.func)
        });
        let mut messages = HashMap::new();
        for message in PANIC_MESSAGES {
            let data_id = *self.messages.entry(message).or_insert_with(|| Self::c_string(module, message));
            messages.insert(message, module.declare_data_in_func(data_id, builder.func));
        }
        let debug = self.debug && body.profile == Profile::Debug;
        let mut locate = |span: paco_span::Span| -> Location {
            let Some((file, line, column)) = self.locator.and_then(|locator| locator.locate(span)) else {
                return (None, 0, 0, SourceLoc::default());
            };
            let name = *self.files.entry(file.to_string()).or_insert_with(|| Self::c_string(module, file));
            let srcloc = if debug {
                let key = (file.to_string(), line, column);
                let next = self.locations.len() as u32;
                let id = *self.location_ids.entry(key.clone()).or_insert(next);
                if id == next {
                    self.locations.push(key);
                }
                SourceLoc::new(id)
            } else {
                SourceLoc::default()
            };
            (Some(name), line, column, srcloc)
        };
        let start = locate(body.span);
        let blocks = body
            .blocks
            .iter()
            .enumerate()
            .map(|(block, data)| {
                let statements =
                    (0..data.statements.len()).map(|index| locate(body.statement_span(block, index))).collect();
                (statements, locate(body.terminator_span(block)))
            })
            .collect();
        PanicSites {
            panic,
            panic_str,
            panic_bounds,
            panic_range,
            messages,
            blocks,
            function: own.filter(|_| debug).map(|id| module.declare_func_in_func(id, builder.func)),
            frame_pointers: debug,
            here: std::cell::Cell::new(start),
            table: Default::default(),
            table_address: std::cell::Cell::new(None),
            unwinding: Unwinding::declare(module, builder.func),
            unwind: builder.create_block(),
            unwind_used: std::cell::Cell::new(false),
            cleaning: std::cell::Cell::new(false),
        }
    }
}

/// The runtime's unwinding state, as one function sees it (#144): a panic
/// returns to its caller with the task marked unwinding, and every frame
/// checks after each call whether to run its drops and return too.
pub(crate) struct Unwinding {
    /// `paco_rt_unwinding_count`: how many tasks unwind right now, so the
    /// common case costs a load.
    count: GlobalValue,
    unwinding: FuncRef,
    pub(crate) begin: FuncRef,
    pub(crate) end: FuncRef,
}

impl Unwinding {
    pub(crate) fn declare<M: Module>(module: &mut M, func: &mut cranelift_codegen::ir::Function) -> Self {
        let count = module
            .declare_data("paco_rt_unwinding_count", Linkage::Import, true, false)
            .unwrap_or_else(|error| panic!("failed to declare `paco_rt_unwinding_count`: {error}"));
        let count = module.declare_data_in_func(count, func);
        let mut declare = |name: &str, returns: &[types::Type]| {
            let mut sig = module.make_signature();
            sig.returns.extend(returns.iter().map(|ty| AbiParam::new(*ty)));
            let func_id = module
                .declare_function(name, Linkage::Import, &sig)
                .unwrap_or_else(|error| panic!("failed to declare `{name}`: {error}"));
            module.declare_func_in_func(func_id, func)
        };
        Unwinding {
            count,
            unwinding: declare("paco_rt_unwinding", &[types::I32]),
            begin: declare("paco_rt_cleanup_begin", &[]),
            end: declare("paco_rt_cleanup_end", &[]),
        }
    }

    /// Branches to `unwinding` when the running task unwinds a panic, else
    /// to `otherwise`.
    pub(crate) fn branch(
        &self,
        builder: &mut FunctionBuilder,
        unwinding: cranelift_codegen::ir::Block,
        otherwise: cranelift_codegen::ir::Block,
    ) {
        let ask = builder.create_block();
        builder.set_cold_block(ask);
        let address = builder.ins().symbol_value(types::I64, self.count);
        let count = builder.ins().load(types::I32, MEMORY, address, 0);
        builder.ins().brif(count, ask, &[], otherwise, &[]);
        builder.switch_to_block(ask);
        let call = builder.ins().call(self.unwinding, &[]);
        let answer = builder.inst_results(call)[0];
        builder.ins().brif(answer, unwinding, &[], otherwise, &[]);
    }
}

type Location = (Option<cranelift_module::DataId>, u32, u32, SourceLoc);

struct PanicSites {
    panic: FuncRef,
    panic_str: FuncRef,
    panic_bounds: FuncRef,
    panic_range: FuncRef,
    messages: HashMap<&'static str, GlobalValue>,
    blocks: Vec<(Vec<Location>, Location)>,
    function: Option<FuncRef>,
    frame_pointers: bool,
    here: std::cell::Cell<Location>,
    table: std::cell::RefCell<paco_mir::LocationTable<cranelift_module::DataId>>,
    /// Stands for `table` in the code until `define_table` writes it.
    table_address: std::cell::Cell<Option<GlobalValue>>,
    unwinding: Unwinding,
    /// Runs the drops the function owes and returns, for a task unwinding.
    unwind: cranelift_codegen::ir::Block,
    unwind_used: std::cell::Cell<bool>,
    /// Set while the unwind block is emitted: its drops check nothing.
    cleaning: std::cell::Cell<bool>,
}

impl PanicSites {
    /// Leaves for the unwind block if the task is unwinding.
    fn check_unwinding(&self, builder: &mut FunctionBuilder) {
        if self.cleaning.get() {
            return;
        }
        let resume = builder.create_block();
        self.unwinding.branch(builder, self.unwind, resume);
        builder.switch_to_block(resume);
        self.unwind_used.set(true);
    }

    /// Calls `entry` with `leading` and the current location, then unwinds.
    fn call(&self, builder: &mut FunctionBuilder, entry: FuncRef, leading: &[Value]) {
        let location = match self.here.get() {
            (Some(file), line, column, _) => {
                let index = self.table.borrow_mut().index(file, line, column);
                let table = self
                    .table_address
                    .get()
                    .unwrap_or_else(|| builder.create_global_value(cranelift_codegen::ir::GlobalValueData::VMContext));
                self.table_address.set(Some(table));
                let table = builder.ins().symbol_value(types::I64, table);
                builder.ins().iadd_imm_s(table, (index * paco_mir::LOCATION_SIZE) as i64)
            }
            (None, ..) => builder.ins().iconst(types::I64, 0),
        };
        let frame = if self.frame_pointers {
            builder.ins().get_frame_pointer(types::I64)
        } else {
            builder.ins().iconst(types::I64, 0)
        };
        let function = match self.function {
            Some(own) => builder.ins().func_addr(types::I64, own),
            None => builder.ins().iconst(types::I64, 0),
        };
        let args: Vec<Value> = leading.iter().copied().chain([location, frame, function]).collect();
        builder.ins().call(entry, &args);
        debug_assert!(!self.cleaning.get(), "the unwind block never panics");
        self.unwind_used.set(true);
        builder.ins().jump(self.unwind, &[]);
    }

    /// Writes the locations the function used as a data object of its own.
    fn define_table<M: Module>(&self, module: &mut M, builder: &mut FunctionBuilder) {
        let Some(address) = self.table_address.get() else { return };
        let table = self.table.borrow();
        let data_id = module
            .declare_anonymous_data(false, false)
            .unwrap_or_else(|error| panic!("failed to declare a location table: {error}"));
        let mut description = DataDescription::new();
        let mut bytes = Vec::with_capacity(table.entries().len() * paco_mir::LOCATION_SIZE);
        for (file, line, column) in table.entries() {
            let name = module.declare_data_in_data(*file, &mut description);
            description.write_data_addr(bytes.len() as u32, name, 0);
            bytes.extend([0; 8]);
            bytes.extend(line.to_le_bytes());
            bytes.extend(column.to_le_bytes());
        }
        description.define(bytes.into_boxed_slice());
        description.set_align(8);
        module
            .define_data(data_id, &description)
            .unwrap_or_else(|error| panic!("failed to define a location table: {error}"));
        let defined = module.declare_data_in_func(data_id, builder.func);
        builder.func.global_values[address] = builder.func.global_values[defined].clone();
    }

    /// Panics with `message` when `condition` is non-zero.
    fn check(&self, builder: &mut FunctionBuilder, condition: Value, message: &'static str) {
        self.check_with(builder, condition, |sites, builder| {
            let text = builder.ins().symbol_value(types::I64, sites.messages[message]);
            sites.call(builder, sites.panic_str, &[text]);
        });
    }

    fn check_with(
        &self,
        builder: &mut FunctionBuilder,
        condition: Value,
        fail: impl FnOnce(&Self, &mut FunctionBuilder),
    ) {
        let failed = builder.create_block();
        let passed = builder.create_block();
        builder.set_cold_block(failed);
        builder.ins().brif(condition, failed, &[], passed, &[]);
        builder.switch_to_block(failed);
        fail(self, builder);
        builder.switch_to_block(passed);
    }
}

#[allow(clippy::too_many_arguments)]
fn compile_function_with<M: Module>(
    module: &mut M,
    ctx: &mut cranelift_codegen::Context,
    fb_ctx: &mut FunctionBuilderContext,
    body: &Body,
    func_ids: &HashMap<String, FuncId>,
    layouts: &TypeLayouts<'_>,
    glue: &Glue,
    callees: &Callees,
    frame: Option<&GeneratorFrame>,
    panic_data: &mut PanicData<'_>,
    own: Option<(&str, FuncId)>,
) {
    let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
    let panics = panic_data.sites(module, &mut builder, body, own.map(|(_, id)| id));
    builder.set_srcloc(panics.here.get().3);

    let clif_blocks: Vec<_> = body.blocks.iter().map(|_| builder.create_block()).collect();

    let generator = frame.map(|frame| {
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        Suspended { frame, block: builder.block_params(entry)[0] }
    });
    let c_abi = own.and_then(|(name, _)| callees.c_abis.get(name));
    let placement = Placement::of(body, layouts, |ty| glue.needs_drop(ty));
    let mut params = Vec::new();
    let mut given = HashMap::new();
    let mut sret_addr = None;
    if generator.is_none() {
        builder.append_block_params_for_function_params(clif_blocks[0]);
        params = builder.block_params(clif_blocks[0]).to_vec();
        if c_abi.is_none() {
            if is_real_aggregate(&body.return_ty, layouts) {
                let address = params.remove(0);
                sret_addr = Some(address);
                given.extend(placement.returned.iter().map(|local| (*local, address)));
            }
            given.extend(taken_params(body, &params, layouts, glue));
        }
    }
    let locals = local_storage(&mut builder, body, layouts, generator, &given);
    let strings = declare_strings(module, &mut builder, body);
    let flags = ownership_flags(&mut builder, body, glue, generator);
    let glue_refs = glue
        .all()
        .map(|(ty, (drop_id, clone_id))| {
            let drop_ref = module.declare_func_in_func(*drop_id, builder.func);
            let clone_ref = module.declare_func_in_func(*clone_id, builder.func);
            (ty.clone(), (drop_ref, clone_ref))
        })
        .collect();
    let mut cx = Ctx {
        locals: &locals,
        body,
        layouts,
        strings,
        sret_addr,
        glue,
        glue_refs,
        flags,
        callees,
        generator,
        position: Default::default(),
        c_abi,
        panics,
        config: module.target_config(),
        placement,
    };
    if let Some(generator) = generator {
        generator::enter(&mut builder, generator, &clif_blocks, &cx);
    }

    for (index, clif_block) in clif_blocks.iter().enumerate() {
        builder.switch_to_block(*clif_block);
        if index == 0 && generator.is_none() {
            if let Some(abi) = cx.c_abi {
                (cx.sret_addr, params) = c_struct::receive(&mut builder, abi, &params, body);
            }
            for flag in cx.flags.iter().flatten() {
                flag.set(&mut builder, false);
            }
            store_params(&mut builder, &params, &given, &cx);
        }
        for (statement_index, statement) in body.blocks[index].statements.iter().enumerate() {
            let here = cx.panics.blocks[index].0[statement_index];
            cx.panics.here.set(here);
            cx.position.set((index, statement_index));
            builder.set_srcloc(here.3);
            compile_statement(module, &mut builder, statement, &cx, func_ids, body.profile);
        }
        let here = cx.panics.blocks[index].1;
        cx.panics.here.set(here);
        cx.position.set((index, body.blocks[index].statements.len()));
        builder.set_srcloc(here.3);
        compile_terminator(
            module,
            &mut builder,
            &body.blocks[index].terminator,
            &clif_blocks,
            &cx,
            func_ids,
            &body.return_ty,
        );
    }
    if cx.panics.unwind_used.get() {
        compile_unwind_block(&mut builder, &cx);
    }
    cx.panics.define_table(module, &mut builder);

    builder.seal_all_blocks();
    builder.finalize(module.target_config());
}

/// The parameters of `body` that a signature has: a `()` has no place in one.
fn passed_params(body: &Body) -> impl Iterator<Item = usize> {
    (0..body.param_count).filter(|index| clif_type(&body.locals[*index].ty).is_some())
}

/// Puts the parameters where the body has them, except those in `given`, which
/// are there already.
fn store_params(builder: &mut FunctionBuilder, params: &[Value], given: &HashMap<paco_mir::Local, Value>, cx: &Ctx) {
    for (i, &value) in passed_params(cx.body).zip(params) {
        match cx.locals[i] {
            LocalStorage::Aggregate(..) if given.contains_key(&paco_mir::Local(i as u32)) => {}
            LocalStorage::Register(var) => builder.def_var(var, value),
            LocalStorage::Stack(memory, _) | LocalStorage::Kept(memory, _) => memory.store(builder, value),
            LocalStorage::Aggregate(memory, size) => {
                let addr = memory.address(builder);
                memory::copy(builder, cx.config, value, addr, 0, size);
            }
            LocalStorage::Unit => {}
        }
        cx.set_flag(builder, paco_mir::Local(i as u32), true);
    }
}

/// The parameters that can stay where the caller has them, each with its
/// address: an aggregate that owns something is moved into the call, so
/// nothing reads the caller's copy again.
fn taken_params(
    body: &Body,
    params: &[Value],
    layouts: &TypeLayouts<'_>,
    glue: &Glue,
) -> Vec<(paco_mir::Local, Value)> {
    let taken = |index: &usize| {
        let ty = &body.locals[*index].ty;
        is_real_aggregate(ty, layouts) && glue.needs_drop(ty)
    };
    passed_params(body)
        .zip(params)
        .filter(|(index, _)| taken(index))
        .map(|(index, value)| (paco_mir::Local(index as u32), *value))
        .collect()
}

/// The block a frame leaves through while its task unwinds: it drops what
/// the frame still owns, as cleanup, and returns.
fn compile_unwind_block(builder: &mut FunctionBuilder, cx: &Ctx) {
    let unwinding = &cx.panics.unwinding;
    builder.switch_to_block(cx.panics.unwind);
    builder.set_cold_block(cx.panics.unwind);
    cx.panics.cleaning.set(true);
    builder.ins().call(unwinding.begin, &[]);
    drop_all_owned(builder, cx);
    builder.ins().call(unwinding.end, &[]);
    // The caller is unwinding too, and never reads what this returns.
    match (cx.sret_addr, clif_type(&cx.body.return_ty)) {
        (Some(sret_addr), _) => return_aggregate(builder, sret_addr, cx),
        (None, None) => {
            builder.ins().return_(&[]);
        }
        (None, Some(ty)) => {
            let placeholder = match ty {
                types::F32 => builder.ins().f32const(0.0),
                types::F64 => builder.ins().f64const(0.0),
                _ => builder.ins().iconst(ty, 0),
            };
            builder.ins().return_(&[placeholder]);
        }
    }
}

/// Returns the aggregate stored at `address`, where the caller expects it.
fn return_aggregate(builder: &mut FunctionBuilder, address: Value, cx: &Ctx) {
    let values = match cx.c_abi {
        Some(abi) => c_struct::returned(builder, &abi.ret, address),
        None => vec![address],
    };
    builder.ins().return_(&values);
}

/// The data of each string constant in `body`.
fn declare_strings<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    body: &Body,
) -> HashMap<String, GlobalValue> {
    let mut strings = HashMap::new();
    for text in body_strings(body) {
        if !strings.contains_key(text) {
            let descriptor = string_constant(module, text);
            strings.insert(text.to_string(), module.declare_data_in_func(descriptor, builder.func));
        }
    }
    strings
}

/// A flag for each of `body`'s locals whose type needs a drop.
fn ownership_flags(
    builder: &mut FunctionBuilder,
    body: &Body,
    glue: &Glue,
    generator: Option<Suspended<'_>>,
) -> Vec<Option<Flag>> {
    let flag_count = body.locals.iter().filter(|local| glue.needs_drop(&local.ty)).count();
    body.locals
        .iter()
        .enumerate()
        .map(|(index, local)| {
            glue.needs_drop(&local.ty).then(|| {
                if let Some(kept) = generator.and_then(|generator| generator.at(generator.frame.flags[index])) {
                    Flag::Memory(kept)
                } else if flag_count <= MAX_REGISTER_OWNERS {
                    Flag::Variable(builder.declare_var(types::I8))
                } else {
                    Flag::Memory(Memory::Slot(stack_slot(builder, 1, 1), 1))
                }
            })
        })
        .collect()
}

/// Where each of `body`'s locals lives: nowhere for a unit, in memory for an
/// aggregate, a borrowed scalar or what a generator keeps, and in a Cranelift
/// variable otherwise. `given` has the address of those the caller has a place
/// for.
fn local_storage(
    builder: &mut FunctionBuilder,
    body: &Body,
    layouts: &TypeLayouts<'_>,
    generator: Option<Suspended<'_>>,
    given: &HashMap<paco_mir::Local, Value>,
) -> Vec<LocalStorage> {
    let borrowed = borrowed_locals(body);
    body.locals
        .iter()
        .enumerate()
        .map(|(i, local)| {
            let Some(ty) = clif_type(&local.ty) else { return LocalStorage::Unit };
            let kept = generator
                .and_then(|generator| generator.at(generator.frame.locals[i]))
                .or_else(|| given.get(&paco_mir::Local(i as u32)).map(|address| Memory::At(*address, 0)));
            if is_real_aggregate(&local.ty, layouts) {
                let (size, align) = layout_size_align(&local.ty, layouts);
                let memory = kept.unwrap_or_else(|| Memory::Slot(stack_slot(builder, size.max(1), align), align));
                LocalStorage::Aggregate(memory, size)
            } else if borrowed.contains(&(i as u32)) {
                let size = u64::from(ty.bytes());
                LocalStorage::Stack(kept.unwrap_or_else(|| Memory::Slot(stack_slot(builder, size, size), size)), ty)
            } else if let Some(memory) = kept {
                LocalStorage::Kept(memory, ty)
            } else {
                LocalStorage::Register(builder.declare_var(ty))
            }
        })
        .collect()
}

fn compile_statement<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    statement: &Statement,
    cx: &Ctx,
    func_ids: &HashMap<String, FuncId>,
    profile: Profile,
) {
    match statement {
        Statement::Assign(place, rvalue) => {
            if place_is_unit(place, cx.body) {
                return;
            }
            if let Some(slot) = cx.in_place(builder, place)
                && build_at(builder, slot, rvalue, cx)
            {
                let Place::Local(local) = place else { unreachable!("only a local is filled in place") };
                cx.set_flag(builder, *local, true);
                return;
            }
            let value = match rvalue {
                Rvalue::Use(operand) => compile_owned_operand(builder, operand, cx),
                _ => compile_rvalue(module, builder, rvalue, cx, func_ids, profile),
            };
            if matches!(rvalue, Rvalue::Load { .. }) {
                write_place_unowned(builder, place, value, cx);
            } else {
                write_place(builder, place, value, cx);
            }
        }
        Statement::Store { address, value, ty } => {
            if matches!(ty, Type::Unit | Type::Never) {
                return;
            }
            let addr = compile_operand(builder, address, cx);
            let mut val = compile_owned_operand(builder, value, cx);
            if is_real_aggregate(ty, cx.layouts) {
                let (size, _) = layout_size_align(ty, cx.layouts);
                let size_value = builder.ins().iconst(types::I64, size.max(1) as i64);
                let boxed = call_returning(module, builder, "paco_alloc", types::I64, &[size_value]);
                memory::copy(builder, cx.config, val, boxed, 0, size);
                val = boxed;
            }
            builder.ins().store(MEMORY, val, addr, 0);
        }
        Statement::FreeBox { address, ty } => {
            if is_real_aggregate(ty, cx.layouts) {
                let addr = compile_operand(builder, address, cx);
                let boxed = builder.ins().load(types::I64, MEMORY, addr, 0);
                call_void(module, builder, "paco_free", &[boxed]);
            }
        }
        Statement::Drop(Place::Local(local)) => drop_local_if_owned(builder, *local, cx, true),
        Statement::Drop(place @ Place::Deref { .. }) => {
            let (addr, ty) = place_address(builder, place, cx);
            drop_at(builder, addr, &ty, cx);
        }
        Statement::Forget(Place::Local(local)) => cx.set_flag(builder, *local, false),
        Statement::Drop(_) | Statement::Forget(_) | Statement::StorageDead(_) => {}
    }
}

fn place_is_unit(place: &Place, body: &Body) -> bool {
    matches!(place, Place::Local(local) if matches!(body.locals[local.0 as usize].ty, Type::Unit | Type::Never))
}

/// The tag of the enum at `place`, widened to 64 bits.
fn compile_discriminant(builder: &mut FunctionBuilder, place: &Place, cx: &Ctx) -> Value {
    let (addr, ty) = held_address(builder, place, cx);
    let width = cx.layouts.enum_tag_width(strip_borrow(&ty));
    let tag_ty = clif_type(&Type::Int(width)).expect("an integer has a type");
    let tag = builder.ins().load(tag_ty, MEMORY, addr, 0);
    match (tag_ty, width.is_signed()) {
        (types::I64, _) => tag,
        (_, true) => builder.ins().sextend(types::I64, tag),
        (_, false) => builder.ins().uextend(types::I64, tag),
    }
}

fn compile_vtable<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    ty: &Type,
    methods: &[String],
    func_ids: &HashMap<String, FuncId>,
    cx: &Ctx,
) -> Value {
    // Writable only so a position-independent executable's loader can
    // relocate the addresses; nothing writes to it.
    let data_id = module
        .declare_anonymous_data(true, false)
        .unwrap_or_else(|error| panic!("failed to declare a vtable: {error}"));
    let mut description = DataDescription::new();
    // Explicit bytes, not `define_zeroinit`: zero-initialised data goes to
    // `.bss`, where the relocations below cannot land.
    let (size, align) = cx.layouts.size_align(ty);
    let mut bytes = vec![0; 8 * (VTABLE_HEADER + methods.len())];
    bytes[8..16].copy_from_slice(&size.to_ne_bytes());
    bytes[16..24].copy_from_slice(&align.to_ne_bytes());
    description.define(bytes.into_boxed_slice());
    let methods = methods.iter().enumerate().map(|(index, name)| {
        (VTABLE_HEADER + index, *func_ids.get(name).unwrap_or_else(|| panic!("undeclared function `{name}`")))
    });
    for (index, func_id) in cx.glue.drop_fn(ty).map(|drop| (0, drop)).into_iter().chain(methods) {
        let func_ref = module.declare_func_in_data(func_id, &mut description);
        description.write_function_addr(8 * index as u32, func_ref);
    }
    module.define_data(data_id, &description).unwrap_or_else(|error| panic!("failed to define a vtable: {error}"));
    let table = module.declare_data_in_func(data_id, builder.func);
    builder.ins().symbol_value(types::I64, table)
}

fn compile_rvalue<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    rvalue: &Rvalue,
    cx: &Ctx,
    func_ids: &HashMap<String, FuncId>,
    profile: Profile,
) -> Value {
    match rvalue {
        Rvalue::Use(operand) => compile_owned_operand(builder, operand, cx),
        Rvalue::Clone(place) => {
            let value = read_place(builder, place, cx);
            clone_value(builder, &place_ty(place, cx), value, cx)
        }
        Rvalue::UnaryOp(op, operand) => {
            let operand_ty = operand_ty(operand, cx);
            let value = compile_operand(builder, operand, cx);
            compile_unary(builder, *op, value, &operand_ty, cx, profile)
        }
        Rvalue::BinaryOp(op, left_operand, right_operand) => {
            let operand_ty = operand_ty(left_operand, cx);
            let left = compile_operand(builder, left_operand, cx);
            let right = compile_operand(builder, right_operand, cx);
            if matches!(strip_borrow(&operand_ty), Type::String) {
                return compile_string_binary(module, builder, *op, left, right);
            }
            if let (BinOp::Rem, Type::Float(width)) = (op, &operand_ty) {
                return compile_float_rem(module, builder, left, right, *width);
            }
            if let Type::Float(width) = operand_ty
                && small_float_code(width).is_some()
            {
                let wide_left = float_to_f64(module, builder, left, width);
                let wide_right = float_to_f64(module, builder, right, width);
                let wide_ty = Type::Float(FloatWidth::F64);
                let result = compile_binary(builder, *op, wide_left, wide_right, &wide_ty, profile, cx);
                return if builder.func.dfg.value_type(result) == types::F64 {
                    f64_to_float(module, builder, result, width)
                } else {
                    result
                };
            }
            compile_binary(builder, *op, left, right, &operand_ty, profile, cx)
        }
        Rvalue::Cast { operand, target } => {
            let source_ty = operand_ty(operand, cx);
            let value = compile_operand(builder, operand, cx);
            compile_cast(module, builder, value, &source_ty, target)
        }
        Rvalue::Math(op, args) => {
            let Type::Float(width) = operand_ty(&args[0], cx) else { panic!("`{}` needs a float receiver", op.name()) };
            let values: Vec<Value> = args.iter().map(|arg| compile_operand(builder, arg, cx)).collect();
            compile_math(module, builder, *op, &values, width)
        }
        Rvalue::Aggregate { ty, variant, fields } => {
            compile_aggregate(builder, ty, variant.as_deref(), fields, None, cx)
        }
        Rvalue::SliceLen(place) => {
            let descriptor = read_place(builder, place, cx);
            builder.ins().load(types::I64, MEMORY, descriptor, SLICE_LEN_OFFSET)
        }
        Rvalue::Subslice { place, start, end } => compile_subslice(builder, place, start, end, cx),
        Rvalue::Discriminant(place) => compile_discriminant(builder, place, cx),
        Rvalue::Load { address, ty } => {
            let addr = compile_operand(builder, address, cx);
            let clif_ty = clif_type(ty).unwrap_or_else(|| panic!("cannot load a unit-typed value"));
            builder.ins().load(clif_ty, MEMORY, addr, 0)
        }
        Rvalue::RawAlloc { size, align, offset } => {
            let kept = cx.generator.and_then(|kept| kept.at(kept.frame.buffers.get(&cx.position.get()).copied()));
            if let Some(memory) = kept {
                return memory.address(builder);
            }
            // The start of the slot is aligned; the block starts where its
            // byte `offset` is aligned too.
            let start = offset.next_multiple_of(*align) - offset;
            let slot = allocate_stack_slot(builder, size + start, *align);
            builder.ins().iadd_imm_s(slot, start as i64)
        }
        Rvalue::Ref { place, .. } => place_address(builder, place, cx).0,
        Rvalue::Quote { .. } => panic!("`quote` is evaluated at compile time"),
        Rvalue::DropGlue(ty) => match cx.glue.drop_fn(ty) {
            Some(func_id) => function_address(module, builder, func_id),
            None => builder.ins().iconst(types::I64, 0),
        },
        Rvalue::FuncAddr(name) => {
            let func_id = *func_ids.get(name).unwrap_or_else(|| panic!("undeclared function `{name}`"));
            function_address(module, builder, func_id)
        }
        Rvalue::Generator { resume, args } => {
            let address = function_address(module, builder, func_ids[resume]);
            generator::compile_new(module, builder, address, &cx.callees.frames[resume], args, cx)
        }
        Rvalue::StaticEnv(thunk) => compile_static_env(module, builder, thunk, func_ids),
        Rvalue::Vtable { ty, methods } => compile_vtable(module, builder, ty, methods, func_ids, cx),
    }
}

fn function_address<M: Module>(module: &mut M, builder: &mut FunctionBuilder, func_id: FuncId) -> Value {
    let func_ref = module.declare_func_in_func(func_id, builder.func);
    builder.ins().func_addr(types::I64, func_ref)
}

/// The environment of a function item: a constant that is never counted.
fn compile_static_env<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    thunk: &str,
    func_ids: &HashMap<String, FuncId>,
) -> Value {
    // Writable for the loader's relocation, as a vtable is.
    let data_id = module
        .declare_anonymous_data(true, false)
        .unwrap_or_else(|error| panic!("failed to declare a function item's environment: {error}"));
    let mut description = DataDescription::new();
    let mut contents = vec![0; 24];
    contents[..8].copy_from_slice(&STATIC_ENV_COUNT.to_le_bytes());
    description.define(contents.into_boxed_slice());
    description.set_align(8);
    let func_id = *func_ids.get(thunk).unwrap_or_else(|| panic!("undeclared function `{thunk}`"));
    let func_ref = module.declare_func_in_data(func_id, &mut description);
    description.write_function_addr(8, func_ref);
    module
        .define_data(data_id, &description)
        .unwrap_or_else(|error| panic!("failed to define a function item's environment: {error}"));
    let block = module.declare_data_in_func(data_id, builder.func);
    let header = builder.ins().symbol_value(types::I64, block);
    builder.ins().iadd_imm_s(header, CLOSURE_HEADER)
}

/// Computes `rvalue` into `slot`, or returns `false` if it has to be computed
/// elsewhere first.
fn build_at(builder: &mut FunctionBuilder, slot: Value, rvalue: &Rvalue, cx: &Ctx) -> bool {
    match rvalue {
        Rvalue::Aggregate { ty, variant, fields } if !matches!(ty, Type::Array(_)) => {
            compile_aggregate(builder, ty, variant.as_deref(), fields, Some(slot), cx);
            true
        }
        Rvalue::Use(Operand::Move(place)) => take_to(builder, place, slot, 0, cx),
        _ => false,
    }
}

/// Moves what `operand` holds, a `ty`, to `offset` bytes after `dest`.
fn move_into(builder: &mut FunctionBuilder, operand: &Operand, ty: &Type, dest: Value, offset: i32, cx: &Ctx) {
    if let Operand::Move(place) = operand
        && take_to(builder, place, dest, offset, cx)
    {
        return;
    }
    let value = compile_owned_operand(builder, operand, cx);
    store_field(builder, value, ty, dest, offset, cx);
}

/// Moves what `place`, a part of a local this frame owns, holds to `offset`
/// bytes after `dest`, or returns `false` if `place` is not such a part.
fn take_to(builder: &mut FunctionBuilder, place: &Place, dest: Value, offset: i32, cx: &Ctx) -> bool {
    let ty = place_ty(place, cx);
    if !is_real_aggregate(&ty, cx.layouts) || !cx.needs_drop(&ty) || !owned_projection(place, cx) {
        return false;
    }
    let (addr, _) = place_address(builder, place, cx);
    let (size, _) = layout_size_align(&ty, cx.layouts);
    memory::copy(builder, cx.config, addr, dest, offset, size);
    leave_hole(builder, Some(place), addr, size, cx);
    true
}

/// Makes the frame drop nothing for `place`, whose `size` bytes at `addr` were
/// moved out: every type drops zeroes as nothing.
fn leave_hole(builder: &mut FunctionBuilder, place: Option<&Place>, addr: Value, size: u64, cx: &Ctx) {
    let emptied = place.and_then(|place| cx.placement.emptied(cx.body, place, cx.layouts, |ty| cx.needs_drop(ty)));
    match emptied {
        Some(local) => cx.set_flag(builder, local, false),
        None => memory::zero(builder, cx.config, addr, size),
    }
}

fn compile_aggregate(
    builder: &mut FunctionBuilder,
    ty: &Type,
    variant: Option<&str>,
    fields: &[Operand],
    slot: Option<Value>,
    cx: &Ctx,
) -> Value {
    // Field values are compiled lazily, per field, rather than eagerly up
    // front: a `Unit`-typed field (e.g. `Result::Ok(())`, `paco-mir`'s
    // FFI-result lowering for `Sender::send`) has no runtime representation
    // at all — `compile_operand` panics on `Constant::Unit` — and must be
    // skipped entirely, the same "elided, never materialized" convention
    // `place_is_unit`/`Statement::Assign` already apply to Unit locals.
    //
    // Each field's *type* for this skip check (and for `store_field`'s
    // width/kind) comes from `operand_ty(field, cx)` — the operand's own
    // actual type — not from `cx.layouts`' declaration lookup. These
    // normally agree, but can genuinely differ when `Result`/`Option` are
    // declared as a single non-generic, concretely-typed source enum (a
    // `concurrency-codegen`-era workaround still used by some tests, e.g.
    // `enum Result { Ok(i64), Err(SendError) }`): one shared declaration is
    // then reused at every call site, even though `Sender::send`'s
    // `Result<(), SendError>` and `Receiver::recv`'s `Result<T, RecvError>`
    // instantiate `Ok`'s payload differently. Only the *offset* still comes
    // from `cx.layouts` (positional, correct regardless of instantiation for
    // `Result`/`Option`'s single-field variants).
    match (ty, variant) {
        (Type::Struct(name, args), None) => {
            let layout = cx.layouts.struct_layout(name, args);
            let addr = slot.unwrap_or_else(|| allocate_stack_slot(builder, layout.size, layout.align));
            if fields.is_empty() {
                memory::zero(builder, cx.config, addr, layout.size);
            }
            for ((declared, offset), field) in cx.layouts.struct_fields(name, args).into_iter().zip(fields) {
                let mut field_ty = operand_ty(field, cx);
                if matches!(field_ty, Type::Unit) {
                    continue;
                }
                if matches!(&field_ty, Type::Borrow { ty, .. } if **ty == declared) {
                    field_ty = declared.clone();
                }
                move_into(builder, field, &field_ty, addr, offset as i32, cx);
            }
            mark_live(builder, ty, addr, cx);
            addr
        }
        (Type::Enum(name, args), Some(variant_name)) => {
            let layout = cx.layouts.enum_layout(name, args);
            let addr = slot.unwrap_or_else(|| allocate_stack_slot(builder, layout.size, layout.align));
            let discriminant = cx.layouts.enum_variant_index(name, args, variant_name);
            let tag_ty = clif_type(&Type::Int(cx.layouts.enum_tag_width(ty))).expect("an integer has a type");
            let tag = builder.ins().iconst(types::I64, discriminant as i64);
            let tag = if tag_ty == types::I64 { tag } else { builder.ins().ireduce(tag_ty, tag) };
            builder.ins().store(MEMORY, tag, addr, 0);
            for (index, field) in fields.iter().enumerate() {
                let (_, offset) = cx.layouts.enum_variant_field(name, args, variant_name, index);
                let field_ty = operand_ty(field, cx);
                if matches!(field_ty, Type::Unit) {
                    continue;
                }
                move_into(builder, field, &field_ty, addr, offset as i32, cx);
            }
            mark_live(builder, ty, addr, cx);
            addr
        }
        (Type::Tuple(items), None) => {
            let layout = cx.layouts.tuple_layout(items);
            let addr = slot.unwrap_or_else(|| allocate_stack_slot(builder, layout.size, layout.align));
            for (index, field) in fields.iter().enumerate() {
                let field_ty = operand_ty(field, cx);
                if matches!(field_ty, Type::Unit) {
                    continue;
                }
                let (_, offset) = cx.layouts.tuple_field(items, index);
                move_into(builder, field, &field_ty, addr, offset as i32, cx);
            }
            addr
        }
        (Type::Array(args), None) => compile_array(builder, ty, &args[0], fields, cx),
        _ => panic!("aggregate codegen is not implemented yet: {ty:?} / {variant:?}"),
    }
}

/// An array of `ty` whose first elements are `fields` and whose others are
/// zero bytes.
fn compile_array(builder: &mut FunctionBuilder, ty: &Type, elem: &Type, fields: &[Operand], cx: &Ctx) -> Value {
    let (size, align) = cx.layouts.size_align(ty);
    let addr = allocate_stack_slot(builder, size.max(1), align);
    if (fields.len() as u64) < paco_mir::arrays::elements(ty) {
        memory::zero(builder, cx.config, addr, size);
    }
    let stride = element_size(elem, cx);
    for (index, field) in fields.iter().enumerate() {
        let field_ty = operand_ty(field, cx);
        if matches!(field_ty, Type::Unit) {
            continue;
        }
        move_into(builder, field, &field_ty, addr, (index as u64 * stride) as i32, cx);
    }
    addr
}

fn mark_live(builder: &mut FunctionBuilder, ty: &Type, addr: Value, cx: &Ctx) {
    if let Some(offset) = cx.layouts.live_offset(ty) {
        let live = builder.ins().iconst(types::I8, 1);
        builder.ins().store(MEMORY, live, addr, offset as i32);
    }
}

fn store_field(builder: &mut FunctionBuilder, value: Value, field_ty: &Type, dest_addr: Value, offset: i32, cx: &Ctx) {
    // An aggregate's `Value` is the address of its storage: a `[]T`'s, for
    // one, is that of its 16-byte `[data_ptr, len]` descriptor.
    if is_real_aggregate(field_ty, cx.layouts) {
        let (size, _) = layout_size_align(field_ty, cx.layouts);
        memory::copy(builder, cx.config, value, dest_addr, offset, size);
    } else {
        builder.ins().store(MEMORY, value, dest_addr, offset);
    }
}

fn layout_size_align(ty: &Type, layouts: &TypeLayouts<'_>) -> (u64, u64) {
    match ty {
        Type::Struct(name, args) => {
            let layout = layouts.struct_layout(name, args);
            (layout.size, layout.align)
        }
        Type::Enum(name, args) => {
            let layout = layouts.enum_layout(name, args);
            (layout.size, layout.align)
        }
        Type::Tuple(items) => {
            let layout = layouts.tuple_layout(items);
            (layout.size, layout.align)
        }
        Type::Array(_) => layouts.size_align(ty),
        Type::Slice(_) | Type::String | Type::Borrow { .. } => (16, 8),
        other => panic!("not a real aggregate: {other:?}"),
    }
}

/// `value` is an aggregate's address, or the scalar itself (a shared-cell
/// pointer); glue always takes an address, so scalars go through a spill.
fn value_address(builder: &mut FunctionBuilder, ty: &Type, value: Value, cx: &Ctx) -> Value {
    if is_real_aggregate(ty, cx.layouts) {
        return value;
    }
    let slot = allocate_stack_slot(builder, 8, 8);
    builder.ins().store(MEMORY, value, slot, 0);
    slot
}

fn drop_value(builder: &mut FunctionBuilder, ty: &Type, value: Value, cx: &Ctx) {
    if let Some(&(drop_ref, _)) = cx.glue_refs.get(ty) {
        let addr = value_address(builder, ty, value, cx);
        builder.ins().call(drop_ref, &[addr]);
    }
}

/// A fresh, independently owned copy of the value `value` holds.
fn clone_value(builder: &mut FunctionBuilder, ty: &Type, value: Value, cx: &Ctx) -> Value {
    let Some(&(_, clone_ref)) = cx.glue_refs.get(ty) else {
        return value;
    };
    if is_real_aggregate(ty, cx.layouts) {
        let (size, align) = layout_size_align(ty, cx.layouts);
        let copy = allocate_stack_slot(builder, size, align);
        memory::copy(builder, cx.config, value, copy, 0, size);
        builder.ins().call(clone_ref, &[copy]);
        copy
    } else {
        let addr = value_address(builder, ty, value, cx);
        builder.ins().call(clone_ref, &[addr]);
        value
    }
}

/// Evaluates `operand` where its value is consumed into a new owner: a
/// moved local gives up ownership, a moved field or payload of one is taken
/// out of it. The borrow checker rejects a move out of anything else.
fn compile_owned_operand(builder: &mut FunctionBuilder, operand: &Operand, cx: &Ctx) -> Value {
    let ty = operand_ty(operand, cx);
    if let Operand::Move(place) = operand
        && cx.needs_drop(&ty)
        && owned_projection(place, cx)
    {
        let (addr, _) = place_address(builder, place, cx);
        return take_at(builder, Some(place), addr, &ty, cx).expect("a type that needs drop is never unit");
    }
    let value = compile_operand(builder, operand, cx);
    if !cx.needs_drop(&ty) {
        return value;
    }
    match operand {
        Operand::Move(Place::Local(local)) => {
            cx.set_flag(builder, *local, false);
            value
        }
        // An owned string made from a literal.
        Operand::Constant(_) => clone_value(builder, &ty, value, cx),
        _ => unreachable!("`{operand:?}` moves a `{}` out of a place its reader does not own", ty.name()),
    }
}

/// Whether `place` is a field or payload of a local this frame owns, or what a
/// `Box` in one holds, reached through aggregates without a `Drop` of their own: moving it out may take
/// its bytes, since the local then drops the zeroed hole as nothing.
fn owned_projection(place: &Place, cx: &Ctx) -> bool {
    let owned = |place: &Place| match place {
        Place::Local(local) => !cx.body.is_load_alias(*local),
        place => owned_projection(place, cx),
    };
    if let Place::Deref { address, .. } = place
        && let Operand::Copy(pointer) = address.as_ref()
    {
        return boxed(&place_ty(pointer, cx), cx.layouts).is_some() && owned(pointer);
    }
    let (Place::Field { base, .. } | Place::VariantField { base, .. }) = place else { return false };
    let base_ty = place_ty(base, cx);
    let aggregate = match &base_ty {
        Type::Struct(name, _) => cx.layouts.has_struct(name),
        Type::Enum(..) | Type::Tuple(_) => true,
        _ => false,
    };
    aggregate && cx.layouts.live_offset(&base_ty).is_none() && owned(base)
}

/// Moves the `ty` value at `addr` out: copies its bytes, then zeroes them,
/// which every type drops as nothing. `None` for a unit value.
fn take_at(builder: &mut FunctionBuilder, place: Option<&Place>, addr: Value, ty: &Type, cx: &Ctx) -> Option<Value> {
    let size = element_size(ty, cx);
    let value = if is_real_aggregate(ty, cx.layouts) {
        let (_, align) = layout_size_align(ty, cx.layouts);
        let copy = allocate_stack_slot(builder, size, align);
        memory::copy(builder, cx.config, addr, copy, 0, size);
        copy
    } else {
        builder.ins().load(clif_type(ty)?, MEMORY, addr, 0)
    };
    leave_hole(builder, place, addr, size, cx);
    Some(value)
}

/// Drops `local` if it owns a value. A drop that panics unwinds right after
/// unless `then_unwind` is false, for a caller that checks later itself.
fn drop_local_if_owned(builder: &mut FunctionBuilder, local: paco_mir::Local, cx: &Ctx, then_unwind: bool) {
    let Some(flag) = cx.flags[local.0 as usize] else { return };
    let owned = flag.get(builder);
    let drop_block = builder.create_block();
    let done = builder.create_block();
    builder.ins().brif(owned, drop_block, &[], done, &[]);
    builder.switch_to_block(drop_block);
    let ty = cx.body.locals[local.0 as usize].ty.clone();
    let value = read_place(builder, &Place::Local(local), cx);
    drop_value(builder, &ty, value, cx);
    cx.set_flag(builder, local, false);
    if then_unwind {
        cx.panics.check_unwinding(builder);
    }
    builder.ins().jump(done, &[]);
    builder.switch_to_block(done);
}

fn allocate_stack_slot(builder: &mut FunctionBuilder, size: u64, align: u64) -> Value {
    let slot = stack_slot(builder, size, align);
    stack_slot_address(builder, slot, align)
}

/// The flags of every load and store of a Paco value. They don't promise an
/// alignment, because a field of a packed struct has none.
pub(crate) const MEMORY: MemFlagsData = MemFlagsData::new().with_notrap();

/// The alignment Cranelift gives a frame, and so the highest one a stack slot
/// can ask for.
const FRAME_ALIGN: u64 = 16;

/// Storage for a value of `size` bytes at a multiple of `align`, which
/// `stack_slot_address` finds inside it.
fn stack_slot(builder: &mut FunctionBuilder, size: u64, align: u64) -> StackSlot {
    let padding = align.saturating_sub(FRAME_ALIGN);
    builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        (size + padding) as u32,
        align.min(FRAME_ALIGN).trailing_zeros() as u8,
    ))
}

fn stack_slot_address(builder: &mut FunctionBuilder, slot: StackSlot, align: u64) -> Value {
    let address = builder.ins().stack_addr(types::I64, slot, 0);
    if align <= FRAME_ALIGN {
        return address;
    }
    let past = builder.ins().iadd_imm_s(address, align as i64 - 1);
    builder.ins().band_imm_s(past, -(align as i64))
}

/// A zeroed heap block of `count * size` bytes whose byte `offset` is aligned
/// for a value of alignment `align`.
pub(crate) fn zeroed_block<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    count: Value,
    size: u64,
    align: u64,
    offset: u64,
) -> Value {
    let size = builder.ins().iconst(types::I64, size as i64);
    if align <= ALLOCATOR_ALIGN {
        return call_runtime(module, builder, "paco_calloc", &[types::I64; 2], types::I64, &[count, size]);
    }
    let align = builder.ins().iconst(types::I64, align as i64);
    let offset = builder.ins().iconst(types::I64, offset as i64);
    let args = [count, size, align, offset];
    call_runtime(module, builder, "paco_calloc_aligned", &[types::I64; 4], types::I64, &args)
}

/// The address of what `place` holds, for reaching a part of it: a local that
/// is a borrow stands for what it points at, wherever the borrow itself is.
fn held_address(builder: &mut FunctionBuilder, place: &Place, cx: &Ctx) -> (Value, Type) {
    match place {
        Place::Local(_) => (read_place(builder, place, cx), place_ty(place, cx)),
        _ => place_address(builder, place, cx),
    }
}

fn place_address(builder: &mut FunctionBuilder, place: &Place, cx: &Ctx) -> (Value, Type) {
    match place {
        Place::Local(local) => {
            let ty = cx.body.locals[local.0 as usize].ty.clone();
            let addr = match cx.locals[local.0 as usize] {
                // A struct/enum's `Variable` already holds its own address.
                LocalStorage::Register(var) => builder.use_var(var),
                LocalStorage::Kept(memory, ty) => memory.load(builder, ty),
                LocalStorage::Stack(memory, _) | LocalStorage::Aggregate(memory, _) => memory.address(builder),
                // No bytes are read or written through it; it is only not null.
                LocalStorage::Unit => builder.ins().iconst(types::I64, 1),
            };
            (addr, ty)
        }
        Place::Field { base, field } => {
            let (base_addr, base_ty) = held_address(builder, base, cx);
            let (field_ty, offset) = field_of(&base_ty, field, cx);
            (builder.ins().iadd_imm_s(base_addr, offset as i64), field_ty)
        }
        Place::VariantField { base, variant, index } => {
            let (base_addr, base_ty) = held_address(builder, base, cx);
            let (enum_name, args) = enum_name_of(&base_ty);
            let (field_ty, offset) = cx.layouts.enum_variant_field(&enum_name, &args, variant, *index);
            (builder.ins().iadd_imm_s(base_addr, offset as i64), field_ty)
        }
        Place::Index { base, index } => {
            let (base_addr, base_ty) = held_address(builder, base, cx);
            let elem_ty = slice_elem_of(&base_ty);
            let view = elements_at(builder, base_addr, &base_ty);
            let addr = compile_element_address(builder, view, index, &elem_ty, cx);
            (addr, elem_ty)
        }
        Place::Deref { address, ty } => {
            let addr = compile_operand(builder, address, cx);
            (addr, ty.clone())
        }
    }
}

/// Where the elements of the value at `base_addr` start, and how many there
/// are: an array is its elements, and a slice a 16-byte `[data_ptr, len]`
/// descriptor (`SLICE_DATA_OFFSET`/`SLICE_LEN_OFFSET`).
fn elements_at(builder: &mut FunctionBuilder, base_addr: Value, base_ty: &Type) -> (Value, Value) {
    let base_ty = strip_borrow(base_ty);
    if matches!(base_ty, Type::Array(_)) {
        let len = builder.ins().iconst(types::I64, paco_mir::arrays::elements(base_ty) as i64);
        return (base_addr, len);
    }
    let data_ptr = builder.ins().load(types::I64, MEMORY, base_addr, SLICE_DATA_OFFSET);
    (data_ptr, builder.ins().load(types::I64, MEMORY, base_addr, SLICE_LEN_OFFSET))
}

/// The address of element `index` of the `len` elements at `data_ptr`. Panics
/// on an out-of-range index in every profile; the unsigned comparison also
/// catches a negative index.
fn compile_element_address(
    builder: &mut FunctionBuilder,
    (data_ptr, len): (Value, Value),
    index: &Operand,
    elem_ty: &Type,
    cx: &Ctx,
) -> Value {
    let elem_size = element_size(elem_ty, cx);
    let index_value = compile_operand(builder, index, cx);
    let out_of_bounds = builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, index_value, len);
    cx.panics.check_with(builder, out_of_bounds, |sites, builder| {
        sites.call(builder, sites.panic_bounds, &[index_value, len])
    });
    let byte_offset = builder.ins().imul_imm_s(index_value, elem_size as i64);
    builder.ins().iadd(data_ptr, byte_offset)
}

/// `&place[start..end]`, bounds-checked in every profile.
fn compile_subslice(builder: &mut FunctionBuilder, place: &Place, start: &Operand, end: &Operand, cx: &Ctx) -> Value {
    let descriptor = read_place(builder, place, cx);
    let ty = place_ty(place, cx);
    let elem_size = element_size(&slice_elem_of(&ty), cx);
    let (data_ptr, len) = elements_at(builder, descriptor, &ty);
    let start = compile_operand(builder, start, cx);
    let end = compile_operand(builder, end, cx);
    // Unsigned, so that a negative bound is out of range too.
    let past_end = builder.ins().icmp(IntCC::UnsignedGreaterThan, end, len);
    let reversed = builder.ins().icmp(IntCC::UnsignedGreaterThan, start, end);
    let out_of_bounds = builder.ins().bor(past_end, reversed);
    cx.panics.check_with(builder, out_of_bounds, |sites, builder| {
        sites.call(builder, sites.panic_range, &[start, end, len])
    });
    let byte_offset = builder.ins().imul_imm_s(start, elem_size as i64);
    let view_data = builder.ins().iadd(data_ptr, byte_offset);
    let view_len = builder.ins().isub(end, start);
    let view = allocate_stack_slot(builder, 16, 8);
    builder.ins().store(MEMORY, view_data, view, SLICE_DATA_OFFSET);
    builder.ins().store(MEMORY, view_len, view, SLICE_LEN_OFFSET);
    view
}

fn element_size(elem_ty: &Type, cx: &Ctx) -> u64 {
    match elem_ty {
        Type::Struct(name, args) if cx.layouts.has_struct(name) => cx.layouts.struct_layout(name, args).size,
        Type::Struct(..) => 8,
        Type::Enum(name, args) => cx.layouts.enum_layout(name, args).size,
        Type::Tuple(items) => cx.layouts.tuple_layout(items).size,
        Type::Array(_) => cx.layouts.size_of(elem_ty),
        _ => {
            paco_mir::scalar_layout(elem_ty)
                .unwrap_or_else(|| panic!("cannot compute a slice element's size: {elem_ty:?}"))
                .size
        }
    }
}

fn aggregate_layout_size_align(ty: &Type, cx: &Ctx) -> (u64, u64) {
    match ty {
        Type::Struct(name, args) => {
            let layout = cx.layouts.struct_layout(name, args);
            (layout.size, layout.align)
        }
        Type::Enum(name, args) => {
            let layout = cx.layouts.enum_layout(name, args);
            (layout.size, layout.align)
        }
        Type::Tuple(items) => {
            let layout = cx.layouts.tuple_layout(items);
            (layout.size, layout.align)
        }
        Type::Array(_) => cx.layouts.size_align(ty),
        Type::Slice(_) | Type::String | Type::Borrow { .. } => (16, 8),
        other => panic!("not a real aggregate: {other:?}"),
    }
}

fn place_ty(place: &Place, cx: &Ctx) -> Type {
    match place {
        Place::Local(local) => cx.body.locals[local.0 as usize].ty.clone(),
        Place::Field { base, field } => field_of(&place_ty(base, cx), field, cx).0,
        Place::VariantField { base, variant, index } => {
            let base_ty = place_ty(base, cx);
            let (enum_name, args) = enum_name_of(&base_ty);
            cx.layouts.enum_variant_field(&enum_name, &args, variant, *index).0
        }
        Place::Index { base, .. } => slice_elem_of(&place_ty(base, cx)),
        Place::Deref { ty, .. } => ty.clone(),
    }
}

fn operand_ty(operand: &Operand, cx: &Ctx) -> Type {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => place_ty(place, cx),
        Operand::Constant(constant) => match constant {
            paco_mir::Constant::Int(_, width) => Type::Int(*width),
            paco_mir::Constant::Float(_, width) => Type::Float(*width),
            paco_mir::Constant::Bool(_) => Type::Bool,
            paco_mir::Constant::Char(_) => Type::Char,
            paco_mir::Constant::Str(_) => Type::String,
            paco_mir::Constant::Unit => Type::Unit,
            paco_mir::Constant::Type(_) => Type::TypeValue(Box::new(Type::Unknown)),
        },
    }
}

fn read_place(builder: &mut FunctionBuilder, place: &Place, cx: &Ctx) -> Value {
    match place {
        Place::Local(local) => match cx.locals[local.0 as usize] {
            LocalStorage::Register(var) => builder.use_var(var),
            LocalStorage::Stack(memory, clif_ty) | LocalStorage::Kept(memory, clif_ty) => memory.load(builder, clif_ty),
            LocalStorage::Aggregate(memory, _) => memory.address(builder),
            LocalStorage::Unit => panic!("operand has no value (unit-typed local {local:?})"),
        },
        Place::Field { .. } | Place::VariantField { .. } | Place::Index { .. } | Place::Deref { .. } => {
            let (addr, ty) = place_address(builder, place, cx);
            match ty {
                // A `[]T` field's own storage *is* its 16-byte descriptor
                // (inline, per `store_field`'s `Type::Slice` arm), matching
                // struct/enum fields — so reading it, like them, yields the
                // field's own address, not a scalar load through it.
                Type::Struct(ref name, _) if cx.layouts.has_struct(name) => addr,
                Type::Enum(_, _) | Type::Tuple(_) | Type::Array(_) | Type::Slice(_) | Type::String => addr,
                ref ty if paco_mir::is_view(ty) => addr,
                _ => {
                    let clif_ty = clif_type(&ty).unwrap_or_else(|| panic!("cannot load a unit-typed field: {ty:?}"));
                    builder.ins().load(clif_ty, MEMORY, addr, 0)
                }
            }
        }
    }
}

/// Stores an owned `value` into `place`, dropping whatever it held before.
fn write_place(builder: &mut FunctionBuilder, place: &Place, value: Value, cx: &Ctx) {
    match place {
        Place::Local(local) => {
            drop_local_if_owned(builder, *local, cx, false);
            write_place_unowned(builder, place, value, cx);
            cx.set_flag(builder, *local, true);
            // After the write, so a drop that panicked doesn't lose `value`.
            if cx.flags[local.0 as usize].is_some() {
                cx.panics.check_unwinding(builder);
            }
        }
        Place::Field { .. } | Place::VariantField { .. } | Place::Index { .. } | Place::Deref { .. } => {
            let (addr, ty) = place_address(builder, place, cx);
            if cx.needs_drop(&ty) {
                drop_at(builder, addr, &ty, cx);
                store_field(builder, value, &ty, addr, 0, cx);
                cx.panics.check_unwinding(builder);
            } else {
                store_field(builder, value, &ty, addr, 0, cx);
            }
        }
    }
}

/// Drops the `ty` value stored at `addr`.
fn drop_at(builder: &mut FunctionBuilder, addr: Value, ty: &Type, cx: &Ctx) {
    if !cx.needs_drop(ty) {
        return;
    }
    let value = if is_real_aggregate(ty, cx.layouts) {
        addr
    } else {
        let clif_ty = clif_type(ty).expect("owning types are never unit");
        builder.ins().load(clif_ty, MEMORY, addr, 0)
    };
    drop_value(builder, ty, value, cx);
}

/// Stores the bits of `value` into `place` without taking ownership.
fn write_place_unowned(builder: &mut FunctionBuilder, place: &Place, value: Value, cx: &Ctx) {
    match place {
        Place::Local(local) => match cx.locals[local.0 as usize] {
            LocalStorage::Register(var) => builder.def_var(var, value),
            LocalStorage::Stack(memory, _) | LocalStorage::Kept(memory, _) => memory.store(builder, value),
            LocalStorage::Aggregate(memory, size) => {
                let addr = memory.address(builder);
                memory::copy(builder, cx.config, value, addr, 0, size);
            }
            LocalStorage::Unit => {}
        },
        Place::Field { .. } | Place::VariantField { .. } | Place::Index { .. } | Place::Deref { .. } => {
            let (addr, ty) = place_address(builder, place, cx);
            store_field(builder, value, &ty, addr, 0, cx);
        }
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

fn field_of(base_ty: &Type, field: &str, cx: &Ctx) -> (Type, u64) {
    match base_ty {
        Type::Borrow { ty, .. } => field_of(ty, field, cx),
        Type::Tuple(items) => cx
            .layouts
            .tuple_field(items, field.parse().unwrap_or_else(|_| panic!("tuple field `{field}` is not an index"))),
        _ => {
            let (struct_name, args) = struct_name_of(base_ty);
            cx.layouts.struct_field(&struct_name, &args, field)
        }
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

fn compile_operand(builder: &mut FunctionBuilder, operand: &Operand, cx: &Ctx) -> Value {
    match operand {
        Operand::Constant(constant) => match constant {
            paco_mir::Constant::Int(value, width) => {
                let clif_ty = clif_type(&Type::Int(*width)).expect("integer types are never unit");
                builder.ins().iconst(clif_ty, *value)
            }
            paco_mir::Constant::Float(bits, width) => match width {
                FloatWidth::F64 => builder.ins().f64const(f64::from_bits(*bits)),
                FloatWidth::F32 => builder.ins().f32const(f64::from_bits(*bits) as f32),
                small => builder.ins().iconst(float_storage_type(*small), small.encode(f64::from_bits(*bits)) as i64),
            },
            paco_mir::Constant::Bool(value) => builder.ins().iconst(types::I8, i64::from(*value)),
            paco_mir::Constant::Char(value) => builder.ins().iconst(types::I32, i64::from(u32::from(*value))),
            paco_mir::Constant::Str(text) => builder.ins().symbol_value(types::I64, cx.strings[text]),
            paco_mir::Constant::Unit => panic!("a unit value has no runtime representation"),
            paco_mir::Constant::Type(_) => panic!("a `type` value has no runtime representation"),
        },
        Operand::Copy(place) | Operand::Move(place) => read_place(builder, place, cx),
    }
}

fn compile_unary(
    builder: &mut FunctionBuilder,
    op: UnOp,
    value: Value,
    operand_ty: &Type,
    cx: &Ctx,
    profile: Profile,
) -> Value {
    if let (UnOp::Neg, Type::Int(width), Profile::Debug) = (op, operand_ty, profile)
        && width.is_signed()
    {
        let ty = builder.func.dfg.value_type(value);
        let min = builder.ins().iconst(ty, width.range().0 as i64);
        let overflow = builder.ins().icmp(IntCC::Equal, value, min);
        cx.panics.check(builder, overflow, "attempt to negate with overflow");
    }
    match (op, operand_ty) {
        (UnOp::Not, _) => builder.ins().icmp_imm_s(IntCC::Equal, value, 0),
        (UnOp::Neg, Type::Float(FloatWidth::F64 | FloatWidth::F32)) => builder.ins().fneg(value),
        (UnOp::Neg, Type::Float(width)) => {
            let sign = 1i64 << (width.bytes() * 8 - 1);
            builder.ins().bxor_imm_u(value, sign)
        }
        (UnOp::Neg, _) => builder.ins().ineg(value),
        (UnOp::BitNot, _) => builder.ins().bnot(value),
    }
}

enum CheckedOp {
    Add,
    Sub,
    Mul,
}

fn compile_binary(
    builder: &mut FunctionBuilder,
    op: BinOp,
    left: Value,
    right: Value,
    operand_ty: &Type,
    profile: Profile,
    cx: &Ctx,
) -> Value {
    match operand_ty {
        Type::Float(_) => match op {
            BinOp::Add => builder.ins().fadd(left, right),
            BinOp::Sub => builder.ins().fsub(left, right),
            BinOp::Mul => builder.ins().fmul(left, right),
            BinOp::Div => builder.ins().fdiv(left, right),
            BinOp::Rem => unreachable!("a float remainder is a runtime call"),
            BinOp::Eq => builder.ins().fcmp(FloatCC::Equal, left, right),
            BinOp::Ne => builder.ins().fcmp(FloatCC::NotEqual, left, right),
            BinOp::Lt => builder.ins().fcmp(FloatCC::LessThan, left, right),
            BinOp::Le => builder.ins().fcmp(FloatCC::LessThanOrEqual, left, right),
            BinOp::Gt => builder.ins().fcmp(FloatCC::GreaterThan, left, right),
            BinOp::Ge => builder.ins().fcmp(FloatCC::GreaterThanOrEqual, left, right),
            _ => panic!("operator `{op:?}` is not valid over float operands"),
        },
        // `false` orders before `true`: ordering compares the 0/1
        // representation numerically, unsigned.
        Type::Bool => match op {
            BinOp::And => builder.ins().band(left, right),
            BinOp::Or => builder.ins().bor(left, right),
            BinOp::Eq => builder.ins().icmp(IntCC::Equal, left, right),
            BinOp::Ne => builder.ins().icmp(IntCC::NotEqual, left, right),
            BinOp::Lt => builder.ins().icmp(IntCC::UnsignedLessThan, left, right),
            BinOp::Le => builder.ins().icmp(IntCC::UnsignedLessThanOrEqual, left, right),
            BinOp::Gt => builder.ins().icmp(IntCC::UnsignedGreaterThan, left, right),
            BinOp::Ge => builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, left, right),
            _ => panic!("operator `{op:?}` is not valid over bool operands"),
        },
        // A `char` is an unsigned 4-byte Unicode scalar value: ordering
        // compares codepoints numerically, unsigned (never negative).
        Type::Char => match op {
            BinOp::Eq => builder.ins().icmp(IntCC::Equal, left, right),
            BinOp::Ne => builder.ins().icmp(IntCC::NotEqual, left, right),
            BinOp::Lt => builder.ins().icmp(IntCC::UnsignedLessThan, left, right),
            BinOp::Le => builder.ins().icmp(IntCC::UnsignedLessThanOrEqual, left, right),
            BinOp::Gt => builder.ins().icmp(IntCC::UnsignedGreaterThan, left, right),
            BinOp::Ge => builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, left, right),
            _ => panic!("operator `{op:?}` is not valid over char operands"),
        },
        Type::Int(width) => compile_int_binary(builder, op, left, right, *width, profile, cx),
        other => panic!("codegen for binary operands of type {other:?} is not implemented yet"),
    }
}

/// `left op right` over integers of `width`, with its runtime checks for
/// overflow, a zero divisor and oversized shifts (some only in debug builds).
fn compile_int_binary(
    builder: &mut FunctionBuilder,
    op: BinOp,
    left: Value,
    right: Value,
    width: IntWidth,
    profile: Profile,
    cx: &Ctx,
) -> Value {
    let signed = width.is_signed();
    match op {
        BinOp::Add => checked_int_op(builder, profile, CheckedOp::Add, left, right, signed, cx),
        BinOp::Sub => checked_int_op(builder, profile, CheckedOp::Sub, left, right, signed, cx),
        BinOp::Mul => checked_int_op(builder, profile, CheckedOp::Mul, left, right, signed, cx),
        BinOp::Div => {
            check_divisor(builder, right, "division by zero", cx);
            if signed {
                let ty = builder.func.dfg.value_type(left);
                let minus_one = builder.ins().icmp_imm_s(IntCC::Equal, right, -1);
                let min = builder.ins().iconst(ty, i64::MIN >> (64 - ty.bits()));
                let is_min = builder.ins().icmp(IntCC::Equal, left, min);
                let overflow = builder.ins().band(minus_one, is_min);
                if profile == Profile::Debug {
                    cx.panics.check(builder, overflow, "attempt to divide with overflow");
                    return builder.ins().sdiv(left, right);
                }
                // `MIN / 1` is the wrapped result, and does not trap.
                let one = builder.ins().iconst(ty, 1);
                let divisor = builder.ins().select(overflow, one, right);
                builder.ins().sdiv(left, divisor)
            } else {
                builder.ins().udiv(left, right)
            }
        }
        BinOp::Rem => {
            check_divisor(builder, right, "remainder by zero", cx);
            if signed {
                // `x % -1` and `x % 1` are both 0, and `MIN % 1` cannot trap.
                let ty = builder.func.dfg.value_type(left);
                let minus_one = builder.ins().icmp_imm_s(IntCC::Equal, right, -1);
                let one = builder.ins().iconst(ty, 1);
                let divisor = builder.ins().select(minus_one, one, right);
                builder.ins().srem(left, divisor)
            } else {
                builder.ins().urem(left, right)
            }
        }
        BinOp::Eq => builder.ins().icmp(IntCC::Equal, left, right),
        BinOp::Ne => builder.ins().icmp(IntCC::NotEqual, left, right),
        BinOp::Lt => builder.ins().icmp(signed_cc(IntCC::SignedLessThan, signed), left, right),
        BinOp::Le => builder.ins().icmp(signed_cc(IntCC::SignedLessThanOrEqual, signed), left, right),
        BinOp::Gt => builder.ins().icmp(signed_cc(IntCC::SignedGreaterThan, signed), left, right),
        BinOp::Ge => builder.ins().icmp(signed_cc(IntCC::SignedGreaterThanOrEqual, signed), left, right),
        BinOp::BitAnd => builder.ins().band(left, right),
        BinOp::BitOr => builder.ins().bor(left, right),
        BinOp::BitXor => builder.ins().bxor(left, right),
        BinOp::Shl | BinOp::Shr => {
            let bits = i64::from(builder.func.dfg.value_type(left).bits());
            if profile == Profile::Debug {
                let overflow = builder.ins().icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, right, bits);
                let message = if op == BinOp::Shl {
                    "attempt to shift left with overflow"
                } else {
                    "attempt to shift right with overflow"
                };
                cx.panics.check(builder, overflow, message);
            }
            match (op, signed) {
                (BinOp::Shl, _) => builder.ins().ishl(left, right),
                (_, true) => builder.ins().sshr(left, right),
                (_, false) => builder.ins().ushr(left, right),
            }
        }
        BinOp::WrappingAdd => builder.ins().iadd(left, right),
        BinOp::WrappingSub => builder.ins().isub(left, right),
        BinOp::WrappingMul => builder.ins().imul(left, right),
        BinOp::AddOverflows | BinOp::SubOverflows | BinOp::MulOverflows => {
            let (_, overflow) = match (op, signed) {
                (BinOp::AddOverflows, true) => builder.ins().sadd_overflow(left, right),
                (BinOp::AddOverflows, false) => builder.ins().uadd_overflow(left, right),
                (BinOp::SubOverflows, true) => builder.ins().ssub_overflow(left, right),
                (BinOp::SubOverflows, false) => builder.ins().usub_overflow(left, right),
                (_, true) => builder.ins().smul_overflow(left, right),
                (_, false) => builder.ins().umul_overflow(left, right),
            };
            overflow
        }
        BinOp::And | BinOp::Or => panic!("logical operator over int operands is not valid"),
    }
}

/// Maps a signed `IntCC` comparison to its unsigned counterpart when the
/// operand width is unsigned; `IntCC::unsigned` performs exactly that swap.
fn signed_cc(cc: IntCC, signed: bool) -> IntCC {
    if signed { cc } else { cc.unsigned() }
}

/// Whether an `as`-castable numeric `Type` reads as signed for extension
/// and float-conversion purposes; `char` is an unsigned codepoint.
fn int_signedness(ty: &Type) -> bool {
    matches!(ty, Type::Int(width) if width.is_signed())
}

/// Implements an `as` cast's runtime conversion between numeric primitives.
/// Int-to-int narrows by truncation (`ireduce`) or widens by sign/zero
/// extension per the *source*'s signedness. Float-to-int saturates, with NaN
/// becoming 0. Never panics (spec §9, "Numeric conversions").
fn compile_cast<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    value: Value,
    source_ty: &Type,
    target_ty: &Type,
) -> Value {
    let source_clif = clif_type(source_ty).expect("cast source is never unit-typed");
    let target_clif = clif_type(target_ty).expect("cast target is never unit-typed");

    if let (Type::Float(source), Type::Float(target)) = (source_ty, target_ty) {
        if source == target {
            return value;
        }
        let wide = float_to_f64(module, builder, value, *source);
        return f64_to_float(module, builder, wide, *target);
    }
    if let Type::Float(source) = source_ty {
        let wide = float_to_f64(module, builder, value, *source);
        let signed = int_signedness(target_ty);
        // x64 has no 8- or 16-bit conversion: clamp an `i32` one.
        let converted = if target_clif.bits() < 32 { types::I32 } else { target_clif };
        let value = if signed {
            builder.ins().fcvt_to_sint_sat(converted, wide)
        } else {
            builder.ins().fcvt_to_uint_sat(converted, wide)
        };
        let Type::Int(width) = target_ty else { return value };
        if converted == target_clif {
            return value;
        }
        let (min, max) = width.range();
        let max = builder.ins().iconst(types::I32, max as i64);
        let clamped = if signed {
            let min = builder.ins().iconst(types::I32, min as i64);
            let capped = builder.ins().smin(value, max);
            builder.ins().smax(capped, min)
        } else {
            builder.ins().umin(value, max)
        };
        return builder.ins().ireduce(target_clif, clamped);
    }
    if let Type::Float(target) = target_ty {
        let signed = int_signedness(source_ty);
        // One rounding, straight to the target: through `f64` there are two.
        if let Some(code) = small_float_code(*target) {
            let wide = match (source_clif == types::I64, signed) {
                (true, _) => value,
                (false, true) => builder.ins().sextend(types::I64, value),
                (false, false) => builder.ins().uextend(types::I64, value),
            };
            let signed = builder.ins().iconst(types::I32, i64::from(signed));
            let code = builder.ins().iconst(types::I32, code);
            let params = [types::I64, types::I32, types::I32];
            let bits = call_runtime(module, builder, "paco_float_from_int", &params, types::I32, &[wide, signed, code]);
            return builder.ins().ireduce(float_storage_type(*target), bits);
        }
        return if signed {
            builder.ins().fcvt_from_sint(target_clif, value)
        } else {
            builder.ins().fcvt_from_uint(target_clif, value)
        };
    }
    if source_clif == target_clif {
        return value;
    }
    if target_clif.bits() < source_clif.bits() {
        builder.ins().ireduce(target_clif, value)
    } else if int_signedness(source_ty) {
        builder.ins().sextend(target_clif, value)
    } else {
        builder.ins().uextend(target_clif, value)
    }
}

fn check_divisor(builder: &mut FunctionBuilder, divisor: Value, message: &'static str, cx: &Ctx) {
    let is_zero = builder.ins().icmp_imm_s(IntCC::Equal, divisor, 0);
    cx.panics.check(builder, is_zero, message);
}

fn checked_int_op(
    builder: &mut FunctionBuilder,
    profile: Profile,
    op: CheckedOp,
    left: Value,
    right: Value,
    signed: bool,
    cx: &Ctx,
) -> Value {
    match profile {
        Profile::Release => match op {
            CheckedOp::Add => builder.ins().iadd(left, right),
            CheckedOp::Sub => builder.ins().isub(left, right),
            CheckedOp::Mul => builder.ins().imul(left, right),
        },
        Profile::Debug => {
            let message = match op {
                CheckedOp::Add => "attempt to add with overflow",
                CheckedOp::Sub => "attempt to subtract with overflow",
                CheckedOp::Mul => "attempt to multiply with overflow",
            };
            let (result, overflow) = match (op, signed) {
                (CheckedOp::Add, true) => builder.ins().sadd_overflow(left, right),
                (CheckedOp::Add, false) => builder.ins().uadd_overflow(left, right),
                (CheckedOp::Sub, true) => builder.ins().ssub_overflow(left, right),
                (CheckedOp::Sub, false) => builder.ins().usub_overflow(left, right),
                (CheckedOp::Mul, true) => builder.ins().smul_overflow(left, right),
                (CheckedOp::Mul, false) => builder.ins().umul_overflow(left, right),
            };
            cx.panics.check(builder, overflow, message);
            result
        }
    }
}

/// A call to a Paco or foreign function by name, then the unwinding check.
/// The arguments a call passes: a `()` has no place in a signature.
fn passed<'o>(args: &'o [Operand], cx: &Ctx) -> impl Iterator<Item = (usize, &'o Operand)> {
    args.iter().enumerate().filter(|(_, arg)| clif_type(&operand_ty(arg, cx)).is_some())
}

fn compile_direct_call<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    name: &str,
    args: &[Operand],
    destination: Option<&Place>,
    cx: &Ctx,
    func_ids: &HashMap<String, FuncId>,
) {
    let func_id = *func_ids.get(name).unwrap_or_else(|| panic!("undeclared function `{name}`"));
    let func_ref = module.declare_func_in_func(func_id, builder.func);
    let c_abi = cx.callees.c_abis.get(name);
    let mut arg_values: Vec<Value> = Vec::with_capacity(args.len() + 1);
    if let (Some(place), None) = (destination, c_abi) {
        let result_ty = place_ty(place, cx);
        if is_real_aggregate(&result_ty, cx.layouts) {
            arg_values.push(result_slot(builder, place, &result_ty, cx));
        }
    }
    let callee_params = cx.callees.params.get(name);
    for (index, arg) in passed(args, cx) {
        let param_ty = callee_params.and_then(|params| params.get(index));
        let auto_ref =
            matches!(param_ty, Some(Type::Borrow { .. })) && !matches!(operand_ty(arg, cx), Type::Borrow { .. });
        let value = if param_ty.is_some() && !auto_ref {
            compile_owned_operand(builder, arg, cx)
        } else {
            compile_operand(builder, arg, cx)
        };
        arg_values.push(value);
    }
    if let Some(abi) = c_abi {
        let types = args.iter().map(|arg| operand_ty(arg, cx)).collect::<Vec<_>>();
        c_struct::call(builder, c_struct::Callee::Function(func_ref), abi, (&types, &arg_values), destination, cx);
        return;
    }
    let call = builder.ins().call(func_ref, &arg_values);
    cx.panics.check_unwinding(builder);
    if let Some(place) = destination {
        let result = builder.inst_results(call)[0];
        write_result(builder, place, result, cx);
    }
}

/// Where a call writes the aggregate it returns to `place`.
fn result_slot(builder: &mut FunctionBuilder, place: &Place, ty: &Type, cx: &Ctx) -> Value {
    cx.in_place(builder, place).unwrap_or_else(|| {
        let (size, align) = aggregate_layout_size_align(ty, cx);
        allocate_stack_slot(builder, size, align)
    })
}

fn write_result(builder: &mut FunctionBuilder, place: &Place, result: Value, cx: &Ctx) {
    match place {
        Place::Local(local) if cx.placement.in_place.contains(&cx.position.get()) => {
            cx.set_flag(builder, *local, true);
        }
        _ => write_place(builder, place, result, cx),
    }
}

fn compile_terminator<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    terminator: &Terminator,
    clif_blocks: &[cranelift_codegen::ir::Block],
    cx: &Ctx,
    func_ids: &HashMap<String, FuncId>,
    return_ty: &Type,
) {
    match terminator {
        Terminator::Goto(target) => {
            builder.ins().jump(clif_blocks[block_index(*target)], &[]);
        }
        Terminator::SwitchInt { discriminant, targets, otherwise } => {
            let value = compile_operand(builder, discriminant, cx);
            // A case is compared as unsigned bits of the discriminant's width.
            let mask = u128::MAX >> (128 - builder.func.dfg.value_type(value).bits());
            let mut switch = Switch::new();
            for (case, target) in targets {
                switch.set_entry(*case as u128 & mask, clif_blocks[block_index(*target)]);
            }
            switch.emit(builder, value, clif_blocks[block_index(*otherwise)]);
        }
        Terminator::Call { target, args, destination, resume } => {
            if target.0 == paco_mir::PANIC_SYMBOL {
                let message = compile_operand(builder, &args[0], cx);
                cx.panics.call(builder, cx.panics.panic, &[message]);
                return;
            }
            if target.0 == "print" {
                compile_print_call(module, builder, args, cx);
            } else if compile_builtin_call(module, builder, &target.0, args, destination.as_ref(), cx) {
            } else if target.0 == "slice_of_zeros" {
                let place = destination.as_ref().expect("`slice_of_zeros` always returns a value");
                compile_slice_of_zeros_call(module, builder, args, place, cx);
            } else if target.0 == "slice_take" {
                let place = destination.as_ref().expect("`slice_take` always returns a value");
                compile_slice_take_call(builder, args, place, cx);
            } else if target.0 == "value_replace" {
                if let Some(place) = destination {
                    compile_value_replace_call(builder, args, place, cx);
                }
            } else if target.0 == "slice_as_ptr" || target.0 == "slice_as_mut_ptr" {
                let place = destination.as_ref().expect("`slice_as_ptr`/`slice_as_mut_ptr` always return a value");
                compile_slice_as_ptr_call(builder, args, place, cx);
            } else {
                compile_direct_call(module, builder, &target.0, args, destination.as_ref(), cx, func_ids);
            }
            builder.ins().jump(clif_blocks[block_index(*resume)], &[]);
        }
        Terminator::CallIndirect { callee, args, destination, resume, c_signature } => {
            let c_abi = c_signature.as_deref().and_then(|(params, ret)| {
                let abi = paco_mir::struct_signature(params, ret, cx.layouts, c_struct::convention(module))?;
                Some((params, ret, abi))
            });
            if let Some((params, ret, abi)) = c_abi {
                let mut sig = module.make_signature();
                c_struct::declare(&mut sig, &abi, params, ret);
                let callee = compile_operand(builder, callee, cx);
                let values: Vec<Value> = args.iter().map(|arg| compile_operand(builder, arg, cx)).collect();
                let callee = c_struct::Callee::Pointer(builder.import_signature(sig), callee);
                c_struct::call(builder, callee, &abi, (params, &values), destination.as_ref(), cx);
            } else {
                compile_call_indirect(module, builder, callee, args, destination, cx);
            }
            builder.ins().jump(clif_blocks[block_index(*resume)], &[]);
        }
        Terminator::Return(operand) => match (clif_type(return_ty), operand) {
            // Unreachable dead block after an early exit; MIR still stamps it with
            // a Unit-constant Return even when the real return type isn't Unit.
            (Some(_), Operand::Constant(paco_mir::Constant::Unit)) => {
                builder.ins().trap(PACO_TRAP);
            }
            (Some(_), operand) if is_real_aggregate(return_ty, cx.layouts) => {
                let value = compile_owned_operand(builder, operand, cx);
                let sret_addr = cx.sret_addr.expect("aggregate-returning function must have an sret address");
                let there = matches!(
                    operand,
                    Operand::Move(Place::Local(local)) | Operand::Copy(Place::Local(local))
                        if cx.c_abi.is_none() && cx.placement.returned.contains(local)
                );
                if !there {
                    let (size, _) = aggregate_layout_size_align(return_ty, cx);
                    memory::copy(builder, cx.config, value, sret_addr, 0, size);
                }
                drop_all_owned(builder, cx);
                return_aggregate(builder, sret_addr, cx);
            }
            (Some(_), operand) => {
                let value = compile_owned_operand(builder, operand, cx);
                drop_all_owned(builder, cx);
                builder.ins().return_(&[value]);
            }
            (None, _) => {
                drop_all_owned(builder, cx);
                builder.ins().return_(&[]);
            }
        },
        Terminator::Yield { value, resume } => generator::compile_yield(builder, value, *resume, cx),
        Terminator::Unreachable => {
            builder.ins().trap(PACO_TRAP);
        }
    }
}

/// A call through the function value `callee`, with a signature built
/// from the argument values it is passed (an sret slot first for an
/// aggregate result) and the type of `destination`.
fn compile_call_indirect<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    callee: &Operand,
    args: &[Operand],
    destination: &Option<Place>,
    cx: &Ctx,
) {
    let callee = compile_operand(builder, callee, cx);
    let mut sig = module.make_signature();
    let mut arg_values: Vec<Value> = Vec::with_capacity(args.len() + 1);
    let result_ty = destination.as_ref().map(|place| place_ty(place, cx));
    if let (Some(place), Some(result_ty)) = (destination, &result_ty)
        && is_real_aggregate(result_ty, cx.layouts)
    {
        arg_values.push(result_slot(builder, place, result_ty, cx));
    }
    for (index, arg) in passed(args, cx) {
        let value =
            if index == 0 { compile_operand(builder, arg, cx) } else { compile_owned_operand(builder, arg, cx) };
        arg_values.push(value);
    }
    for value in &arg_values {
        sig.params.push(AbiParam::new(builder.func.dfg.value_type(*value)));
    }
    if let Some(ty) = result_ty.as_ref().and_then(clif_type) {
        sig.returns.push(AbiParam::new(ty));
    }
    let sig_ref = builder.import_signature(sig);
    let call = builder.ins().call_indirect(sig_ref, callee, &arg_values);
    cx.panics.check_unwinding(builder);
    if let Some(place) = destination {
        let result = builder.inst_results(call)[0];
        write_result(builder, place, result, cx);
    }
}

fn drop_all_owned(builder: &mut FunctionBuilder, cx: &Ctx) {
    for index in (0..cx.body.locals.len()).rev() {
        drop_local_if_owned(builder, paco_mir::Local(index as u32), cx, true);
    }
}

fn strip_borrow(ty: &Type) -> &Type {
    match ty {
        Type::Borrow { ty, .. } => strip_borrow(ty),
        other => other,
    }
}

fn call_void<M: Module>(module: &mut M, builder: &mut FunctionBuilder, name: &str, args: &[Value]) {
    let mut sig = module.make_signature();
    for value in args {
        sig.params.push(AbiParam::new(builder.func.dfg.value_type(*value)));
    }
    let func_id = module
        .declare_function(name, Linkage::Import, &sig)
        .unwrap_or_else(|error| panic!("failed to declare `{name}`: {error}"));
    let func_ref = module.declare_func_in_func(func_id, builder.func);
    builder.ins().call(func_ref, args);
}

fn call_returning<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    name: &str,
    ret: types::Type,
    args: &[Value],
) -> Value {
    let params: Vec<types::Type> = args.iter().map(|value| builder.func.dfg.value_type(*value)).collect();
    call_runtime(module, builder, name, &params, ret, args)
}

fn compile_print_call<M: Module>(module: &mut M, builder: &mut FunctionBuilder, args: &[Operand], cx: &Ctx) {
    let ty = operand_ty(&args[0], cx);
    let mut value = compile_operand(builder, &args[0], cx);
    let inner = strip_borrow(&ty).clone();
    if matches!(ty, Type::Borrow { .. }) && !is_real_aggregate(&inner, cx.layouts) {
        let clif_ty = clif_type(&inner).expect("printed values are never unit-typed");
        value = builder.ins().load(clif_ty, MEMORY, value, 0);
    }
    let mut code = None;
    let name = match inner {
        Type::Float(width) => {
            value = float_to_f64(module, builder, value, width);
            code = Some(builder.ins().iconst(types::I32, float_format_code(width)));
            "paco_print_float"
        }
        Type::Bool => "paco_print_bool",
        Type::Char => "paco_print_char",
        Type::String => "paco_print_str",
        Type::Int(IntWidth::U64) => "paco_print_uint",
        Type::Int(width) => {
            if width.bytes() < 8 {
                value = if width.is_signed() {
                    builder.ins().sextend(types::I64, value)
                } else {
                    builder.ins().uextend(types::I64, value)
                };
            }
            "paco_print_int"
        }
        other => panic!("`print` codegen is not implemented for {other:?}"),
    };
    let args: Vec<Value> = std::iter::once(value).chain(code).collect();
    call_void(module, builder, name, &args);
}

fn compile_string_binary<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    op: BinOp,
    left: Value,
    right: Value,
) -> Value {
    match op {
        BinOp::Eq => call_returning(module, builder, "paco_string_eq", types::I8, &[left, right]),
        BinOp::Ne => {
            let equal = call_returning(module, builder, "paco_string_eq", types::I8, &[left, right]);
            builder.ins().icmp_imm_s(IntCC::Equal, equal, 0)
        }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let order = call_returning(module, builder, "paco_string_cmp", types::I8, &[left, right]);
            let condition = match op {
                BinOp::Lt => IntCC::SignedLessThan,
                BinOp::Le => IntCC::SignedLessThanOrEqual,
                BinOp::Gt => IntCC::SignedGreaterThan,
                _ => IntCC::SignedGreaterThanOrEqual,
            };
            builder.ins().icmp_imm_s(condition, order, 0)
        }
        BinOp::Add => {
            let out = allocate_stack_slot(builder, 16, 8);
            call_void(module, builder, "paco_string_concat", &[left, right, out]);
            out
        }
        other => panic!("operator `{other:?}` is not supported over strings"),
    }
}

fn compile_builtin_call<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    name: &str,
    args: &[Operand],
    destination: Option<&Place>,
    cx: &Ctx,
) -> bool {
    if let Some(op) = name.strip_prefix("$cell::") {
        compile_cell_call(module, builder, op, args, destination, cx);
        return true;
    }
    if name == BOX_NEW {
        let ty = operand_ty(&args[0], cx);
        let count = builder.ins().iconst(types::I64, 1);
        let align = cx.layouts.align_of(&ty);
        let address = zeroed_block(module, builder, count, value_size(&ty, cx).max(1), align, 0);
        if ty != Type::Unit {
            let value = compile_owned_operand(builder, &args[0], cx);
            store_field(builder, value, &ty, address, 0, cx);
        }
        write_place(builder, destination.expect("`Box::new` returns a value"), address, cx);
        return true;
    }
    if !RUNTIME_INTRINSICS.contains(&name) {
        return false;
    }
    let runtime_name = format!("paco_{name}");
    let mut values: Vec<Value> = Vec::with_capacity(args.len() + 1);
    for arg in args {
        let value = compile_operand(builder, arg, cx);
        if let Type::Float(width) = operand_ty(arg, cx) {
            values.push(float_to_f64(module, builder, value, width));
            values.push(builder.ins().iconst(types::I32, float_format_code(width)));
        } else {
            values.push(value);
        }
    }
    match name {
        "string_len_bytes" => {
            let len = builder.ins().load(types::I64, MEMORY, values[0], SLICE_LEN_OFFSET);
            write_place(builder, destination.expect("returns a value"), len, cx);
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
            let next = call_returning(module, builder, &runtime_name, types::I64, &values);
            write_place(builder, destination.expect("returns a value"), next, cx);
        }
        "bytes_write_string" | "rt_path_is_absolute" | "rt_cancelled" => {
            let written = call_returning(module, builder, &runtime_name, types::I8, &values);
            write_place(builder, destination.expect("returns a value"), written, cx);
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
            let status = call_returning(module, builder, &runtime_name, types::I32, &values);
            write_place(builder, destination.expect("returns a value"), status, cx);
        }
        "string_char_at" | "string_byte_at" | "string_slice_utf8" | "string_from_bytes" | "string_parse_float"
        | "rt_tcp_listen" | "rt_tcp_connect" | "rt_tcp_accept" | "rt_tcp_read" | "rt_tcp_read_string"
        | "rt_tcp_write" | "rt_tls_start" | "rt_process_run" | "rt_env_var" | "rt_env_current_dir"
        | "rt_env_current_exe" | "rt_path_part" | "rt_scope_wait" => {
            compile_enum_builtin(module, builder, &runtime_name, values, destination.expect("returns a value"), cx);
        }
        _ if name.starts_with("rt_fs_") => {
            compile_enum_builtin(module, builder, &runtime_name, values, destination.expect("returns a value"), cx);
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
        | "rt_tcp_close" => call_void(module, builder, &runtime_name, &values),
        _ => {
            let out = allocate_stack_slot(builder, 16, 8);
            values.push(out);
            call_void(module, builder, &runtime_name, &values);
            write_place(builder, destination.expect("returns a value"), out, cx);
        }
    }
    true
}

/// Calls a runtime function that writes its value at the payload's address
/// and returns a status choosing the variant: nonzero for `Some`/`Ok`.
/// Every variant's one field sits at the same offset, so `Result`'s `Err`
/// payload goes there too.
fn compile_enum_builtin<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    runtime_name: &str,
    mut values: Vec<Value>,
    destination: &Place,
    cx: &Ctx,
) {
    let (enum_name, type_args) = enum_name_of(&place_ty(destination, cx));
    let (found, missing) = if enum_name == "Result" { ("Ok", "Err") } else { ("Some", "None") };
    let layout = cx.layouts.enum_layout(&enum_name, &type_args);
    let addr = allocate_stack_slot(builder, layout.size, layout.align);
    let (_, payload_offset) = cx.layouts.enum_variant_field(&enum_name, &type_args, found, 0);
    values.push(builder.ins().iadd_imm_s(addr, payload_offset as i64));
    let status = call_returning(module, builder, runtime_name, types::I32, &values);
    let found_tag =
        builder.ins().iconst(types::I64, cx.layouts.enum_variant_index(&enum_name, &type_args, found) as i64);
    let missing_tag =
        builder.ins().iconst(types::I64, cx.layouts.enum_variant_index(&enum_name, &type_args, missing) as i64);
    let tag = builder.ins().select(status, found_tag, missing_tag);
    builder.ins().store(MEMORY, tag, addr, 0);
    write_place(builder, destination, addr, cx);
}

fn value_size(ty: &Type, cx: &Ctx) -> u64 {
    match ty {
        Type::Unit => 0,
        Type::Struct(name, _) if !cx.layouts.has_struct(name) => 8,
        _ if is_real_aggregate(ty, cx.layouts) => aggregate_layout_size_align(ty, cx).0,
        _ => paco_mir::scalar_layout(ty).unwrap_or_else(|| panic!("no layout for {ty:?}")).size,
    }
}

fn cell_pointer(builder: &mut FunctionBuilder, operand: &Operand, cx: &Ctx) -> Value {
    let value = compile_operand(builder, operand, cx);
    if matches!(operand_ty(operand, cx), Type::Borrow { .. }) {
        builder.ins().load(types::I64, MEMORY, value, 0)
    } else {
        value
    }
}

/// Takes the lock of a `Mutex` or an `RwLock`, in the runtime unless it is
/// free. Returns whether the cell is poisoned.
fn lock_cell<M: Module>(module: &mut M, builder: &mut FunctionBuilder, cell: Value, exclusive: bool) -> Value {
    let lock = builder.ins().iadd_imm_s(cell, i64::from(CELL_LOCK_OFFSET));
    let contended = builder.create_block();
    let acquired = builder.create_block();
    let poisoned = builder.append_block_param(acquired, types::I64);
    let no = builder.ins().iconst(types::I64, 0);
    if exclusive {
        let held = builder.ins().iconst(types::I64, CELL_WRITER);
        let previous = builder.ins().atomic_cas(MEMORY, lock, no, held);
        builder.ins().brif(previous, contended, &[], acquired, &[no.into()]);
    } else {
        change_readers(builder, lock, 1, contended, (acquired, &[no.into()]));
    }
    builder.switch_to_block(contended);
    let access = builder.ins().iconst(types::I64, i64::from(exclusive));
    let answer = call_runtime(module, builder, CELL_LOCK, &[types::I64; 2], types::I64, &[lock, access]);
    builder.ins().jump(acquired, &[answer.into()]);
    builder.switch_to_block(acquired);
    poisoned
}

/// Adds `delta` to the readers of the lock word at `lock` and goes to `done`, or
/// to `contended` when the word has anything but readers or just changed.
fn change_readers(
    builder: &mut FunctionBuilder,
    lock: Value,
    delta: i64,
    contended: cranelift_codegen::ir::Block,
    (done, arguments): (cranelift_codegen::ir::Block, &[cranelift_codegen::ir::BlockArg]),
) {
    let state = builder.ins().atomic_load(types::I64, MEMORY, lock);
    let limit = builder.ins().iconst(types::I64, CELL_WRITER);
    let only_readers = builder.ins().icmp(IntCC::UnsignedLessThan, state, limit);
    let exchange = builder.create_block();
    builder.ins().brif(only_readers, exchange, &[], contended, &[]);
    builder.switch_to_block(exchange);
    let next = builder.ins().iadd_imm_s(state, delta);
    let previous = builder.ins().atomic_cas(MEMORY, lock, state, next);
    let changed = builder.ins().icmp(IntCC::Equal, previous, state);
    builder.ins().brif(changed, done, arguments, contended, &[]);
}

/// Gives back the lock of a `Mutex` or an `RwLock`, in the runtime when tasks
/// wait for it or it is poisoned.
fn unlock_cell<M: Module>(module: &mut M, builder: &mut FunctionBuilder, cell: Value, unlock: CellUnlock) {
    let lock = builder.ins().iadd_imm_s(cell, i64::from(CELL_LOCK_OFFSET));
    let contended = builder.create_block();
    let released = builder.create_block();
    if unlock == CellUnlock::Shared {
        change_readers(builder, lock, -1, contended, (released, &[]));
    } else {
        let held = builder.ins().iconst(types::I64, CELL_WRITER);
        let free = builder.ins().iconst(types::I64, 0);
        let previous = builder.ins().atomic_cas(MEMORY, lock, held, free);
        let changed = builder.ins().icmp(IntCC::Equal, previous, held);
        builder.ins().brif(changed, released, &[], contended, &[]);
    }
    builder.switch_to_block(contended);
    call_unlock(module, builder, cell, unlock);
    builder.ins().jump(released, &[]);
    builder.switch_to_block(released);
}

fn call_unlock<M: Module>(module: &mut M, builder: &mut FunctionBuilder, cell: Value, unlock: CellUnlock) {
    let mut sig = module.make_signature();
    sig.params.extend([AbiParam::new(types::I64); 2]);
    let func_id = module
        .declare_function(CELL_UNLOCK, Linkage::Import, &sig)
        .unwrap_or_else(|error| panic!("failed to declare `{CELL_UNLOCK}`: {error}"));
    let func_ref = module.declare_func_in_func(func_id, builder.func);
    let lock = builder.ins().iadd_imm_s(cell, i64::from(CELL_LOCK_OFFSET));
    let unlock = builder.ins().iconst(types::I64, unlock as i64);
    builder.ins().call(func_ref, &[lock, unlock]);
}

/// Adds `delta` to the count at `address` and returns what it was.
fn add_to_count(builder: &mut FunctionBuilder, address: Value, delta: i64, atomic: bool) -> Value {
    if atomic {
        let delta = builder.ins().iconst(types::I64, delta);
        return builder.ins().atomic_rmw(types::I64, MEMORY, AtomicRmwOp::Add, address, delta);
    }
    let count = builder.ins().load(types::I64, MEMORY, address, 0);
    let next = builder.ins().iadd_imm_s(count, delta);
    builder.ins().store(MEMORY, next, address, 0);
    count
}

fn compile_cell_call<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    op: &str,
    args: &[Operand],
    destination: Option<&Place>,
    cx: &Ctx,
) {
    if op == "new" {
        let ty = operand_ty(&args[0], cx);
        let count = builder.ins().iconst(types::I64, 1);
        let header = CELL_VALUE_OFFSET as u64;
        let align = cx.layouts.align_of(&ty);
        let cell = zeroed_block(module, builder, count, header + value_size(&ty, cx), align, header);
        builder.ins().store(MEMORY, count, cell, CELL_COUNT_OFFSET);
        if ty != Type::Unit {
            let value = compile_owned_operand(builder, &args[0], cx);
            store_field(builder, value, &ty, cell, CELL_VALUE_OFFSET, cx);
        }
        write_place(builder, destination.expect("`new` returns a value"), cell, cx);
        return;
    }
    if matches!(operand_ty(&args[0], cx), Type::Int(_)) {
        compile_cell_access(module, builder, op, args, destination, cx);
        return;
    }
    let cell = cell_pointer(builder, &args[0], cx);
    match op {
        "address" => write_place(builder, destination.expect("`address` returns a value"), cell, cx),
        "value" => {
            let value = builder.ins().iadd_imm_s(cell, i64::from(CELL_VALUE_OFFSET));
            write_place(builder, destination.expect("`value` returns the value's address"), value, cx);
        }
        "get" => {
            let Some(place) = destination else { return };
            let ty = place_ty(place, cx);
            let value = copy_cell_value(builder, cell, &ty, cx);
            write_place(builder, place, value, cx);
        }
        "clone" => {
            let ty = operand_ty(&args[0], cx);
            add_to_count(builder, cell, 1, crosses_tasks(&ty));
            write_place(builder, destination.expect("`clone` returns a value"), cell, cx);
        }
        "is_poisoned" => {
            let lock = builder.ins().iadd_imm_s(cell, i64::from(CELL_LOCK_OFFSET));
            let state = builder.ins().atomic_load(types::I64, MEMORY, lock);
            let bit = builder.ins().ushr_imm_u(state, CELL_POISONED_BIT);
            let bit = builder.ins().band_imm_u(bit, 1);
            let poisoned = builder.ins().ireduce(types::I8, bit);
            write_place(builder, destination.expect("`is_poisoned` returns a value"), poisoned, cx);
        }
        "strong_count" => {
            let count = builder.ins().atomic_load(types::I64, MEMORY, cell);
            write_place(builder, destination.expect("`strong_count` returns a value"), count, cx);
        }
        other => panic!("unknown shared-cell operation `{other}`"),
    }
}

/// The bytes of the value in `cell`, read out of it.
fn copy_cell_value(builder: &mut FunctionBuilder, cell: Value, ty: &Type, cx: &Ctx) -> Value {
    if !is_real_aggregate(ty, cx.layouts) {
        let clif_ty = clif_type(ty).expect("non-unit values have a clif type");
        return builder.ins().load(clif_ty, MEMORY, cell, CELL_VALUE_OFFSET);
    }
    let (size, align) = aggregate_layout_size_align(ty, cx);
    let copy = allocate_stack_slot(builder, size, align);
    let source = builder.ins().iadd_imm_s(cell, i64::from(CELL_VALUE_OFFSET));
    memory::copy(builder, cx.config, source, copy, 0, size);
    copy
}

/// The operations inside one method, on the address `address` gave.
fn compile_cell_access<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    op: &str,
    args: &[Operand],
    destination: Option<&Place>,
    cx: &Ctx,
) {
    let cell = compile_operand(builder, &args[0], cx);
    match op {
        "lock_shared" | "lock_exclusive" => {
            let poisoned = lock_cell(module, builder, cell, op == "lock_exclusive");
            if let Some(place) = destination {
                write_place(builder, place, poisoned, cx);
            }
        }
        "guard" => write_place(builder, destination.expect("`guard` returns a value"), cell, cx),
        "value" => {
            let value = builder.ins().iadd_imm_s(cell, i64::from(CELL_VALUE_OFFSET));
            write_place(builder, destination.expect("`value` returns the value's address"), value, cx);
        }
        "replace" => {
            let Some(place) = destination else { return };
            let ty = place_ty(place, cx);
            let value = compile_owned_operand(builder, &args[1], cx);
            let old = copy_cell_value(builder, cell, &ty, cx);
            store_field(builder, value, &ty, cell, CELL_VALUE_OFFSET, cx);
            write_place(builder, place, old, cx);
        }
        other => match CellUnlock::named(other) {
            Some(unlock) => unlock_cell(module, builder, cell, unlock),
            None => panic!("unknown shared-cell operation `{other}`"),
        },
    }
}

/// The descriptor of the string literal `text`. It outlives every frame, as
/// a borrow of a literal may.
fn string_constant<M: Module>(module: &mut M, text: &str) -> DataId {
    let define = |module: &mut M, description: &DataDescription| {
        let id = module
            .declare_anonymous_data(false, false)
            .unwrap_or_else(|error| panic!("failed to declare a string constant: {error}"));
        module
            .define_data(id, description)
            .unwrap_or_else(|error| panic!("failed to define a string constant: {error}"));
        id
    };
    let mut bytes = DataDescription::new();
    bytes.define(text.as_bytes().to_vec().into_boxed_slice());
    let bytes = define(module, &bytes);
    let mut descriptor = DataDescription::new();
    let mut words = [0; 16];
    words[SLICE_LEN_OFFSET as usize..].copy_from_slice(&(text.len() as u64).to_le_bytes());
    descriptor.define(Box::new(words));
    descriptor.set_align(8);
    let data = module.declare_data_in_data(bytes, &mut descriptor);
    descriptor.write_data_addr(SLICE_DATA_OFFSET as u32, data, 0);
    define(module, &descriptor)
}

fn body_strings(body: &Body) -> Vec<&str> {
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
            Terminator::SwitchInt { discriminant: value, .. }
            | Terminator::Return(value)
            | Terminator::Yield { value, .. } => operand_strings(value, &mut out),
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

fn operand_strings<'a>(operand: &'a Operand, out: &mut Vec<&'a str>) {
    match operand {
        Operand::Constant(paco_mir::Constant::Str(text)) => out.push(text),
        Operand::Copy(place) | Operand::Move(place) => place_strings(place, out),
        Operand::Constant(_) => {}
    }
}

fn place_strings<'a>(place: &'a Place, out: &mut Vec<&'a str>) {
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

fn rvalue_strings<'a>(rvalue: &'a Rvalue, out: &mut Vec<&'a str>) {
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

/// `slice_of_zeros<T>(len)` (design.md's explicitly-placeholder `[]T`-
/// construction builtin — not a considered general construction API, see
/// its own doc comment in `paco-types`). `len` is a runtime value, so the
/// backing data buffer cannot be a stack slot (`create_sized_stack_slot`
/// needs a compile-time-known size) — `paco_calloc` is the simplest available
/// allocator (libc is already linked into every `paco build` output via
/// `paco-link`'s existing C toolchain dependency; "zeros" in the name maps
/// directly to `paco_calloc`'s zero-initialization, no separate memset needed).
/// The 16-byte `[data_ptr, len]` descriptor itself, unlike the data, *is*
/// a fixed size, so it's an ordinary stack slot — the same treatment any
/// owned aggregate's own storage already gets. Freeing the data buffer on
/// drop is not implemented, consistent with `Statement::Drop` being a
/// no-op for every type in this backend today, not a new leak specific to
/// slices.
fn compile_slice_of_zeros_call<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    args: &[Operand],
    destination: &Place,
    cx: &Ctx,
) {
    let elem_ty = slice_elem_of(&place_ty(destination, cx));
    let elem_size = element_size(&elem_ty, cx);
    let len = compile_operand(builder, &args[0], cx);
    // `paco_calloc` would read a negative length as a huge unsigned count.
    let negative = builder.ins().icmp_imm_s(IntCC::SignedLessThan, len, 0);
    cx.panics.check(builder, negative, "negative slice length");
    let data_ptr = zeroed_block(module, builder, len, elem_size, cx.layouts.align_of(&elem_ty), 0);

    let descriptor_addr = allocate_stack_slot(builder, 16, 8);
    builder.ins().store(MEMORY, data_ptr, descriptor_addr, SLICE_DATA_OFFSET);
    builder.ins().store(MEMORY, len, descriptor_addr, SLICE_LEN_OFFSET);

    write_place(builder, destination, descriptor_addr, cx);
}

fn compile_slice_as_ptr_call(builder: &mut FunctionBuilder, args: &[Operand], destination: &Place, cx: &Ctx) {
    let base_addr = compile_operand(builder, &args[0], cx);
    let data_ptr = builder.ins().load(types::I64, MEMORY, base_addr, SLICE_DATA_OFFSET);
    write_place(builder, destination, data_ptr, cx);
}

/// `slice_take(xs, i)`: copies `xs[i]`'s bytes out without cloning them,
/// then zeroes the slot, so the element has exactly one owner afterwards.
fn compile_slice_take_call(builder: &mut FunctionBuilder, args: &[Operand], destination: &Place, cx: &Ctx) {
    let elem_ty = slice_elem_of(&operand_ty(&args[0], cx));
    let base_addr = compile_operand(builder, &args[0], cx);
    let view = elements_at(builder, base_addr, &operand_ty(&args[0], cx));
    let addr = compile_element_address(builder, view, &args[1], &elem_ty, cx);
    if let Some(value) = take_at(builder, None, addr, &elem_ty, cx) {
        write_place(builder, destination, value, cx);
    }
}

/// `value_replace(dest, value)`: takes the value at `dest` out and stores
/// `value` over it, cloning and dropping neither.
fn compile_value_replace_call(builder: &mut FunctionBuilder, args: &[Operand], destination: &Place, cx: &Ctx) {
    let ty = place_ty(destination, cx);
    let addr = compile_operand(builder, &args[0], cx);
    let value = compile_owned_operand(builder, &args[1], cx);
    if let Some(old) = take_at(builder, None, addr, &ty, cx) {
        store_field(builder, value, &ty, addr, 0, cx);
        write_place(builder, destination, old, cx);
    }
}

fn block_index(id: BasicBlockId) -> usize {
    id.0 as usize
}

#[cfg(test)]
mod tests {
    use paco_diag::Reporter;
    use paco_span::SourceMap;
    use paco_syntax::ast::Item;
    use paco_syntax::{lex::lex, parse::parse_module};
    use paco_types::infer_module;

    use super::*;

    fn lower_main(source: &str) -> (Body, paco_syntax::ast::Module) {
        let mut sources = SourceMap::new();
        let file = sources.add_file("main.paco", source);
        let mut reporter = Reporter::new();
        let tokens = lex(sources.source(file).unwrap(), file, &mut reporter);
        let module = parse_module(&tokens, &mut reporter).unwrap();
        assert!(!reporter.has_errors(), "{}", reporter.emit_to_string(&sources));

        let typed = infer_module(&module, &mut reporter).expect("module should type-check");
        let drops = paco_borrow::analyze_module(&module, &mut reporter).expect("module should borrow-check");
        let registry = paco_mir::TypeRegistry::from_module(&module);
        let layouts = paco_mir::TypeLayouts::from_module(&module);
        let main = module
            .items
            .iter()
            .find_map(|item| match item {
                Item::Fn(function) if function.name == "main" => Some(function),
                _ => None,
            })
            .unwrap();

        (paco_mir::lower_function(main, &typed, &registry, &drops, &layouts, paco_mir::Profile::Debug).0, module)
    }

    fn host_module() -> cranelift_object::ObjectModule {
        let isa = host_isa().unwrap();
        let builder =
            cranelift_object::ObjectBuilder::new(isa, "test", cranelift_module::default_libcall_names()).unwrap();
        cranelift_object::ObjectModule::new(builder)
    }

    #[test]
    fn an_aggregate_returning_function_gets_a_leading_sret_param() {
        let (body, module_ast) =
            lower_main("struct Point { x: i64, y: i64 } fn main() -> Point { Point { x: 1, y: 2 } }");
        let layouts = TypeLayouts::from_module(&module_ast);
        let sig = make_signature(&host_module(), &body, &layouts, None);
        assert_eq!(sig.params.len(), 1, "expected exactly one leading sret param: {sig:?}");
        assert_eq!(sig.params[0].value_type, types::I64);
        assert_eq!(sig.returns.len(), 1);
    }

    #[test]
    fn a_scalar_returning_function_gets_no_sret_param() {
        let (body, module_ast) = lower_main("fn main() -> i64 { 1 }");
        let layouts = TypeLayouts::from_module(&module_ast);
        let sig = make_signature(&host_module(), &body, &layouts, None);
        assert_eq!(sig.params.len(), 0, "expected no leading sret param: {sig:?}");
    }
}
