use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use paco_mir::arrays::elements;
use paco_mir::generator::RESUME_PARAMS;
use paco_mir::glue::{
    CELL_COUNT_OFFSET, CELL_LOCK_OFFSET, CELL_VALUE_OFFSET, CLOSURE_DROP_FN, CLOSURE_HEADER, CellGuard, CellRelease,
    OBJECT_VTABLE_OFFSET, SLICE_DATA_OFFSET, SLICE_LEN_OFFSET, STATIC_ENV_COUNT, VTABLE_HEADER, boxed, children,
    dyn_owner, element_size, glue_fields, handle_fns, is_cell, is_generator, unresolved,
};
use paco_mir::{
    BOX_NEW, BinOp, Body, ComptimeValue, Constant, Local, Operand, Place, Profile, Rvalue, Statement, Terminator,
    TypeLayouts, UnOp,
};
use paco_span::Span;
use paco_syntax::ast::QuoteBody;
use paco_types::{FloatWidth, IntWidth, Type};

use crate::{Bodies, Error, Limits, Program};

const FUNCTION_TAG: u64 = 1 << 62;

struct Allocation {
    bytes: Vec<u8>,
    freed: bool,
    fixed: bool,
}

/// Byte-addressed memory: an address is `(allocation index + 1) << 32 |
/// offset`, so pointer arithmetic in MIR works unchanged.
#[derive(Default)]
struct Memory {
    allocations: Vec<Allocation>,
}

impl Memory {
    fn alloc(&mut self, size: usize, fixed: bool) -> u64 {
        self.allocations.push(Allocation { bytes: vec![0; size], freed: false, fixed });
        (self.allocations.len() as u64) << 32
    }

    fn locate(&self, address: u64, len: usize) -> Result<(usize, usize), Error> {
        let index = (address >> 32) as usize;
        let offset = (address & 0xFFFF_FFFF) as usize;
        let allocation = index
            .checked_sub(1)
            .and_then(|index| self.allocations.get(index))
            .filter(|allocation| !allocation.freed)
            .ok_or_else(|| Error::new(format!("invalid memory access at {address:#x}")))?;
        if offset + len > allocation.bytes.len() {
            return Err(Error::new(format!("out-of-bounds memory access at {address:#x} ({len} bytes)")));
        }
        Ok((index - 1, offset))
    }

    fn read(&self, address: u64, len: usize) -> Result<Vec<u8>, Error> {
        if len == 0 {
            return Ok(Vec::new());
        }
        let (index, offset) = self.locate(address, len)?;
        Ok(self.allocations[index].bytes[offset..offset + len].to_vec())
    }

    fn write(&mut self, address: u64, bytes: &[u8]) -> Result<(), Error> {
        if bytes.is_empty() {
            return Ok(());
        }
        let (index, offset) = self.locate(address, bytes.len())?;
        self.allocations[index].bytes[offset..offset + bytes.len()].copy_from_slice(bytes);
        Ok(())
    }

    fn read_u64(&self, address: u64) -> Result<u64, Error> {
        Ok(u64::from_le_bytes(self.read(address, 8)?.try_into().expect("eight bytes")))
    }

    fn write_u64(&mut self, address: u64, value: u64) -> Result<(), Error> {
        self.write(address, &value.to_le_bytes())
    }

    fn free(&mut self, address: u64) -> Result<(), Error> {
        if address == 0 {
            return Ok(());
        }
        let (index, offset) = self.locate(address, 0)?;
        let allocation = &mut self.allocations[index];
        if offset != 0 || allocation.fixed {
            return Err(Error::new(format!("freeing memory that was not allocated at {address:#x}")));
        }
        allocation.freed = true;
        allocation.bytes = Vec::new();
        Ok(())
    }
}

struct Frame {
    body: Rc<Body>,
    locals: Vec<u64>,
    flags: Vec<bool>,
    borrowed: Rc<HashSet<u32>>,
    scratch: Vec<u64>,
    span: Span,
}

pub struct Machine<'p, 'b> {
    program: &'p Program<'p>,
    bodies: &'b mut dyn Bodies,
    layouts: &'p TypeLayouts<'p>,
    limits: Limits,
    memory: Memory,
    types: Vec<Type>,
    pub(crate) codes: Vec<QuoteBody>,
    functions: Vec<String>,
    /// The concrete type behind each vtable built so far, by its address.
    vtable_types: HashMap<u64, Type>,
    function_ids: HashMap<String, u64>,
    statics: HashMap<String, u64>,
    pub output: String,
    pub stderr: String,
    executed: usize,
    depth: usize,
    drops: HashMap<Type, bool>,
    borrowed: HashMap<String, Rc<HashSet<u32>>>,
    frames: Vec<Frame>,
    /// The generators that can go on, by their blocks, with the MIR block
    /// each goes on at.
    suspended: HashMap<u64, (Frame, usize)>,
}

fn int_value(bytes: &[u8], width: IntWidth) -> i128 {
    let mut raw = [0u8; 8];
    raw[..bytes.len()].copy_from_slice(bytes);
    let bits = u64::from_le_bytes(raw);
    let size = width.bytes() * 8;
    if width.is_signed() {
        let shift = 64 - size;
        i128::from(((bits << shift) as i64) >> shift)
    } else {
        i128::from(if size == 64 { bits } else { bits & ((1 << size) - 1) })
    }
}

fn int_bytes(value: i128, bytes: u64) -> Vec<u8> {
    (value as u64).to_le_bytes()[..bytes as usize].to_vec()
}

fn small_code(width: FloatWidth) -> Option<i32> {
    match width {
        FloatWidth::F16 => Some(0),
        FloatWidth::BF16 => Some(1),
        FloatWidth::F8E4M3 => Some(2),
        FloatWidth::F8E5M2 => Some(3),
        FloatWidth::F32 | FloatWidth::F64 => None,
    }
}

fn format_code(width: FloatWidth) -> i32 {
    small_code(width).unwrap_or(if width == FloatWidth::F32 {
        paco_runtime::FLOAT_CODE_F32
    } else {
        paco_runtime::FLOAT_CODE_F64
    })
}

fn float_value(bytes: &[u8], width: FloatWidth) -> f64 {
    match width {
        FloatWidth::F64 => f64::from_le_bytes(bytes.try_into().expect("eight bytes")),
        FloatWidth::F32 => f64::from(f32::from_le_bytes(bytes.try_into().expect("four bytes"))),
        small => {
            let mut raw = [0u8; 4];
            raw[..bytes.len()].copy_from_slice(bytes);
            paco_runtime::float_to_f64(u32::from_le_bytes(raw), small_code(small).expect("small float"))
        }
    }
}

fn float_bytes(value: f64, width: FloatWidth) -> Vec<u8> {
    match width {
        FloatWidth::F64 => value.to_le_bytes().to_vec(),
        FloatWidth::F32 => (value as f32).to_le_bytes().to_vec(),
        small => {
            let bits = paco_runtime::float_from_f64(value, small_code(small).expect("small float"));
            bits.to_le_bytes()[..small.bytes() as usize].to_vec()
        }
    }
}

fn strip_borrow(ty: &Type) -> &Type {
    match ty {
        Type::Borrow { ty, .. } => strip_borrow(ty),
        other => other,
    }
}

fn slice_elem(ty: &Type) -> Type {
    match strip_borrow(ty) {
        Type::Slice(elem) => elem.as_ref().clone(),
        Type::Array(args) => args[0].clone(),
        other => panic!("expected a slice type, found {other:?}"),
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

fn not_allowed(operation: &str) -> Error {
    Error::new(format!("{operation} is not allowed inside `comptime`"))
}

impl<'p, 'b> Machine<'p, 'b> {
    pub fn new(program: &'p Program<'p>, bodies: &'b mut dyn Bodies, limits: Limits) -> Self {
        Self {
            program,
            bodies,
            layouts: program.layouts,
            limits,
            memory: Memory::default(),
            types: Vec::new(),
            codes: Vec::new(),
            functions: Vec::new(),
            vtable_types: HashMap::new(),
            function_ids: HashMap::new(),
            statics: HashMap::new(),
            output: String::new(),
            stderr: String::new(),
            executed: 0,
            depth: 0,
            drops: HashMap::new(),
            borrowed: HashMap::new(),
            frames: Vec::new(),
            suspended: HashMap::new(),
        }
    }

    /// Calls `entry` and reads its result back as a value.
    pub fn run(&mut self, entry: &str, args: &[(Type, ComptimeValue)]) -> Result<ComptimeValue, Error> {
        let body = self.body(entry)?;
        let mut values = Vec::with_capacity(args.len());
        for (ty, value) in args {
            values.push(self.encode(ty, value)?);
        }
        let result = self.call(entry, values)?;
        self.decode(&body.return_ty, &result)
    }

    fn body(&mut self, name: &str) -> Result<Rc<Body>, Error> {
        self.bodies.body(name).ok_or_else(|| Error::new(format!("`{name}` has no body to evaluate at compile time")))
    }

    fn frame(&self) -> &Frame {
        self.frames.last().expect("a frame is running")
    }

    fn frame_mut(&mut self) -> &mut Frame {
        self.frames.last_mut().expect("a frame is running")
    }

    fn fail<T>(&self, message: impl Into<String>) -> Result<T, Error> {
        Err(Error { message: message.into(), span: self.frames.last().map(|frame| frame.span) })
    }

    fn located(&self, mut error: Error) -> Error {
        if error.span.is_none() {
            error.span = self.frames.last().map(|frame| frame.span);
        }
        error
    }

    fn tick(&mut self) -> Result<(), Error> {
        self.executed += 1;
        if self.executed > self.limits.instructions {
            return self
                .fail(format!("exceeded the comptime instruction budget ({} instructions)", self.limits.instructions));
        }
        Ok(())
    }

    // ---------------------------------------------------------------
    // types and layouts
    // ---------------------------------------------------------------

    fn is_real_aggregate(&self, ty: &Type) -> bool {
        matches!(ty, Type::Struct(name, _) if self.layouts.has_struct(name))
            || matches!(ty, Type::Enum(..) | Type::Tuple(_) | Type::Array(_) | Type::Slice(_) | Type::String)
    }

    fn size_of(&self, ty: &Type) -> usize {
        match ty {
            Type::Unit | Type::Never => 0,
            Type::Struct(name, args) if self.layouts.has_struct(name) => {
                self.layouts.struct_layout(name, args).size as usize
            }
            Type::Enum(name, args) => self.layouts.enum_layout(name, args).size as usize,
            Type::Tuple(items) => self.layouts.tuple_layout(items).size as usize,
            Type::Array(_) => self.layouts.size_of(ty) as usize,
            Type::Slice(_) | Type::String => 16,
            Type::Int(width) => width.bytes() as usize,
            Type::Float(width) => width.bytes() as usize,
            Type::Bool => 1,
            Type::Char => 4,
            _ => 8,
        }
    }

    fn field_of(&self, base: &Type, field: &str) -> (Type, u64) {
        match base {
            Type::Borrow { ty, .. } => self.field_of(ty, field),
            Type::Tuple(items) => self.layouts.tuple_field(items, field.parse().expect("tuple field index")),
            Type::Struct(name, args) => self.layouts.struct_field(name, args, field),
            other => panic!("expected a struct type, found {other:?}"),
        }
    }

    fn variant_field(&self, base: &Type, variant: &str, index: usize) -> (Type, u64) {
        match strip_borrow(base) {
            Type::Enum(name, args) => self.layouts.enum_variant_field(name, args, variant, index),
            other => panic!("expected an enum type, found {other:?}"),
        }
    }

    fn place_ty(&self, place: &Place) -> Type {
        match place {
            Place::Local(local) => self.frame().body.locals[local.0 as usize].ty.clone(),
            Place::Field { base, field } => self.field_of(&self.place_ty(base), field).0,
            Place::VariantField { base, variant, index } => self.variant_field(&self.place_ty(base), variant, *index).0,
            Place::Index { base, .. } => slice_elem(&self.place_ty(base)),
            Place::Deref { ty, .. } => ty.clone(),
        }
    }

    fn operand_ty(&self, operand: &Operand) -> Type {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.place_ty(place),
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

    fn user_drop(&mut self, ty: &Type) -> Option<String> {
        let (Type::Struct(owner, args) | Type::Enum(owner, args)) = ty else { return None };
        let name = paco_mir::mangled_name(&format!("{owner}::drop"), args);
        let body = self.bodies.body(&name)?;
        let takes_self = matches!(&body.locals[..body.param_count], [local] if matches!(&local.ty, Type::Borrow { mutable: true, ty: inner } if **inner == *ty));
        (takes_self && body.return_ty == Type::Unit).then_some(name)
    }

    fn needs_drop(&mut self, ty: &Type) -> bool {
        if let Some(known) = self.drops.get(ty) {
            return *known;
        }
        self.drops.insert(ty.clone(), false);
        let result = match ty {
            Type::String | Type::Slice(_) | Type::Fn(..) => true,
            _ if is_cell(ty, self.layouts) || handle_fns(ty, self.layouts).is_some() => true,
            _ if is_generator(ty, self.layouts) => true,
            _ if CellGuard::of(ty).is_some() || boxed(ty, self.layouts).is_some() || dyn_owner(ty).is_some() => true,
            _ if unresolved(ty) => false,
            Type::Struct(name, _) if !self.layouts.has_struct(name) => false,
            Type::Array(_) if elements(ty) == 0 => false,
            Type::Struct(..) | Type::Enum(..) | Type::Tuple(_) | Type::Array(_) => {
                self.user_drop(ty).is_some() || children(ty, self.layouts).iter().any(|child| self.needs_drop(child))
            }
            _ => false,
        };
        self.drops.insert(ty.clone(), result);
        result
    }

    // ---------------------------------------------------------------
    // calls and frames
    // ---------------------------------------------------------------

    fn call(&mut self, name: &str, mut args: Vec<Vec<u8>>) -> Result<Vec<u8>, Error> {
        let body = self.body(name)?;
        if body.generator_params.is_some() {
            return self.resume_generator(&args);
        }
        args.truncate(body.param_count);
        let frame = self.new_frame(name, body);
        let (result, frame) = self.in_frame(frame, |machine| {
            machine.write_params(0, args)?;
            machine.run_frame(0)
        })?;
        self.free_frame(frame)?;
        match result {
            Flow::Return(value) => Ok(value),
            Flow::Goto(_) | Flow::Yield(_) => unreachable!("only a resume function yields"),
        }
    }

    fn new_frame(&mut self, name: &str, body: Rc<Body>) -> Frame {
        let borrowed = self.borrowed.entry(name.to_string()).or_insert_with(|| Rc::new(borrowed_locals(&body))).clone();
        let locals = body.locals.iter().map(|local| self.memory.alloc(self.size_of(&local.ty), false)).collect();
        let flags = vec![false; body.locals.len()];
        let span = body.span;
        Frame { body, locals, flags, borrowed, scratch: Vec::new(), span }
    }

    /// Runs `run` with `frame` as the running one, and gives it back.
    fn in_frame<T>(
        &mut self,
        frame: Frame,
        run: impl FnOnce(&mut Self) -> Result<T, Error>,
    ) -> Result<(T, Frame), Error> {
        if self.depth >= self.limits.call_depth {
            return self.fail(format!(
                "exceeded the comptime call-depth limit ({} nested calls) — this usually means unbounded recursion",
                self.limits.call_depth
            ));
        }
        self.frames.push(frame);
        self.depth += 1;
        let result = run(self);
        self.depth -= 1;
        let frame = self.frames.pop().expect("the frame just run");
        Ok((result?, frame))
    }

    fn free_frame(&mut self, frame: Frame) -> Result<(), Error> {
        frame.locals.into_iter().chain(frame.scratch).try_for_each(|address| self.memory.free(address))
    }

    /// Gives the running frame `args` as its locals from `first` on.
    fn write_params(&mut self, first: usize, args: Vec<Vec<u8>>) -> Result<(), Error> {
        let body = self.frame().body.clone();
        for (index, value) in args.into_iter().enumerate() {
            let index = first + index;
            let address = self.frame().locals[index];
            self.memory.write(address, &value).map_err(|error| self.located(error))?;
            if self.needs_drop(&body.locals[index].ty) {
                self.frame_mut().flags[index] = true;
            }
        }
        Ok(())
    }

    /// Runs the current frame from `block` until it returns or yields.
    fn run_frame(&mut self, mut block: usize) -> Result<Flow, Error> {
        let body = self.frame().body.clone();
        loop {
            let data = &body.blocks[block];
            for (index, statement) in data.statements.iter().enumerate() {
                self.frame_mut().span = body.statement_span(block, index);
                self.tick()?;
                self.statement(statement).map_err(|error| self.located(error))?;
            }
            self.frame_mut().span = body.terminator_span(block);
            self.tick()?;
            match self.terminator(&data.terminator).map_err(|error| self.located(error))? {
                Flow::Goto(next) => block = next,
                end => return Ok(end),
            }
        }
    }

    /// A generator that owns `args`: the address of a block that holds only
    /// the resume function. Its frame waits in `suspended`.
    fn new_generator(&mut self, resume: &str, args: Vec<Vec<u8>>) -> Result<u64, Error> {
        let body = self.body(resume)?;
        let frame = self.new_frame(resume, body);
        let ((), frame) = self.in_frame(frame, |machine| machine.write_params(RESUME_PARAMS, args))?;
        let block = self.memory.alloc(8, false);
        let resume = self.function_pointer(resume);
        self.memory.write_u64(block, resume)?;
        self.suspended.insert(block, (frame, 0));
        Ok(block)
    }

    /// Calls a resume function: `args` are the generator's block and where
    /// the next item goes, null to drop what the generator holds.
    fn resume_generator(&mut self, args: &[Vec<u8>]) -> Result<Vec<u8>, Error> {
        let [block, item] = [0, 1].map(|index| u64::from_le_bytes(args[index][..].try_into().expect("an address")));
        let Some((frame, next)) = self.suspended.remove(&block) else { return Ok(vec![0]) };
        if item == 0 {
            let ((), frame) = self.in_frame(frame, Self::drop_all_owned)?;
            self.free_frame(frame)?;
            return Ok(vec![0]);
        }
        let (end, frame) = self.in_frame(frame, |machine| {
            machine.write_params(0, args.to_vec())?;
            machine.run_frame(next)
        })?;
        if let Flow::Yield(next) = end {
            self.suspended.insert(block, (frame, next));
            return Ok(vec![1]);
        }
        self.free_frame(frame)?;
        Ok(vec![0])
    }

    fn scratch(&mut self, size: usize) -> u64 {
        let address = self.memory.alloc(size, false);
        self.frame_mut().scratch.push(address);
        address
    }

    // ---------------------------------------------------------------
    // places and operands
    // ---------------------------------------------------------------

    fn local_address(&self, local: Local) -> u64 {
        self.frame().locals[local.0 as usize]
    }

    /// The address of what `place` holds, for reaching a part of it: a local that
    /// is a borrow stands for what it points at, wherever the borrow itself is.
    fn held_address(&mut self, place: &Place) -> Result<(u64, Type), Error> {
        let (address, ty) = self.place_address(place)?;
        if let Place::Local(local) = place
            && !self.is_real_aggregate(&ty)
            && self.frame().borrowed.contains(&local.0)
        {
            return Ok((self.memory.read_u64(address)?, ty));
        }
        Ok((address, ty))
    }

    fn place_address(&mut self, place: &Place) -> Result<(u64, Type), Error> {
        match place {
            Place::Local(local) => {
                let ty = self.frame().body.locals[local.0 as usize].ty.clone();
                let storage = self.local_address(*local);
                let address = if self.is_real_aggregate(&ty) || self.frame().borrowed.contains(&local.0) {
                    storage
                } else {
                    self.memory.read_u64(storage)?
                };
                Ok((address, ty))
            }
            Place::Field { base, field } => {
                let (base_address, base_ty) = self.held_address(base)?;
                let (ty, offset) = self.field_of(&base_ty, field);
                Ok((base_address + offset, ty))
            }
            Place::VariantField { base, variant, index } => {
                let (base_address, base_ty) = self.held_address(base)?;
                let (ty, offset) = self.variant_field(&base_ty, variant, *index);
                Ok((base_address + offset, ty))
            }
            Place::Index { base, index } => {
                let (base_address, base_ty) = self.held_address(base)?;
                let elem = slice_elem(&base_ty);
                let (data, len) = self.elements_at(base_address, &base_ty)?;
                let index_ty = self.operand_ty(index);
                let index = self.int_operand(index, &index_ty)? as u64;
                if index >= len {
                    return self.fail(format!("index {} out of bounds for length {}", index as i64, len as i64));
                }
                Ok((data + index * element_size(&elem, self.layouts), elem))
            }
            Place::Deref { address, ty } => {
                let address = match address.as_ref() {
                    literal @ Operand::Constant(Constant::Str(_)) => self.operand_address(literal)?,
                    address => self.pointer(address)?,
                };
                Ok((address, ty.clone()))
            }
        }
    }

    /// Where the elements of the array or slice at `address` start, and how
    /// many there are.
    fn elements_at(&self, address: u64, ty: &Type) -> Result<(u64, u64), Error> {
        let ty = strip_borrow(ty);
        if matches!(ty, Type::Array(_)) {
            return Ok((address, elements(ty)));
        }
        let data = self.memory.read_u64(address + SLICE_DATA_OFFSET as u64)?;
        Ok((data, self.memory.read_u64(address + SLICE_LEN_OFFSET as u64)?))
    }

    fn read_place(&mut self, place: &Place) -> Result<Vec<u8>, Error> {
        match place {
            Place::Local(local) => {
                let ty = self.frame().body.locals[local.0 as usize].ty.clone();
                self.memory.read(self.local_address(*local), self.size_of(&ty))
            }
            _ => {
                let (address, ty) = self.place_address(place)?;
                self.memory.read(address, self.size_of(&ty))
            }
        }
    }

    fn constant(&mut self, constant: &Constant) -> Result<Vec<u8>, Error> {
        Ok(match constant {
            Constant::Int(value, width) => int_bytes(i128::from(*value), width.bytes()),
            Constant::Float(bits, width) => {
                let value = f64::from_bits(*bits);
                match width {
                    FloatWidth::F64 => value.to_le_bytes().to_vec(),
                    FloatWidth::F32 => (value as f32).to_le_bytes().to_vec(),
                    small => small.encode(value).to_le_bytes()[..small.bytes() as usize].to_vec(),
                }
            }
            Constant::Bool(value) => vec![u8::from(*value)],
            Constant::Char(value) => u32::from(*value).to_le_bytes().to_vec(),
            Constant::Str(text) => {
                let data = match self.statics.get(text) {
                    Some(address) => *address,
                    None => {
                        let address = self.memory.alloc(text.len(), true);
                        self.memory.write(address, text.as_bytes())?;
                        self.statics.insert(text.clone(), address);
                        address
                    }
                };
                let mut descriptor = data.to_le_bytes().to_vec();
                descriptor.extend((text.len() as u64).to_le_bytes());
                descriptor
            }
            Constant::Unit => Vec::new(),
            Constant::Type(ty) => self.type_handle(ty).to_le_bytes().to_vec(),
        })
    }

    fn type_handle(&mut self, ty: &Type) -> u64 {
        match self.types.iter().position(|known| known == ty) {
            Some(index) => index as u64,
            None => {
                self.types.push(ty.clone());
                self.types.len() as u64 - 1
            }
        }
    }

    pub(crate) fn type_of_handle(&self, handle: u64) -> Result<Type, Error> {
        self.types.get(handle as usize).cloned().ok_or_else(|| Error::new("invalid `type` value"))
    }

    pub(crate) fn code_handle(&mut self, code: QuoteBody) -> u64 {
        self.codes.push(code);
        self.codes.len() as u64 - 1
    }

    fn operand(&mut self, operand: &Operand) -> Result<Vec<u8>, Error> {
        match operand {
            Operand::Constant(constant) => self.constant(constant),
            Operand::Copy(place) | Operand::Move(place) => self.read_place(place),
        }
    }

    fn int_operand(&mut self, operand: &Operand, ty: &Type) -> Result<i128, Error> {
        let bytes = self.operand(operand)?;
        Ok(match ty {
            Type::Int(width) => int_value(&bytes, *width),
            _ => int_value(&bytes, IntWidth::U64.min_bytes(bytes.len())),
        })
    }

    fn pointer(&mut self, operand: &Operand) -> Result<u64, Error> {
        let bytes = self.operand(operand)?;
        let mut raw = [0u8; 8];
        raw[..bytes.len().min(8)].copy_from_slice(&bytes[..bytes.len().min(8)]);
        Ok(u64::from_le_bytes(raw))
    }

    /// The address of `operand`'s value: its place, or a scratch copy.
    fn operand_address(&mut self, operand: &Operand) -> Result<u64, Error> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => Ok(self.place_address(place)?.0),
            Operand::Constant(constant) => {
                let bytes = self.constant(constant)?;
                // A borrow of a literal string may outlive the frame.
                let address = match constant {
                    Constant::Str(_) => self.memory.alloc(bytes.len(), true),
                    _ => self.scratch(bytes.len()),
                };
                self.memory.write(address, &bytes)?;
                Ok(address)
            }
        }
    }

    /// A moved local gives up ownership, a moved field or payload of one is
    /// taken out of it (as in codegen). The borrow checker rejects a move out
    /// of anything else.
    fn owned_operand(&mut self, operand: &Operand) -> Result<Vec<u8>, Error> {
        let ty = self.operand_ty(operand);
        let value = self.operand(operand)?;
        if !self.needs_drop(&ty) {
            return Ok(value);
        }
        match operand {
            Operand::Move(Place::Local(local)) => {
                self.frame_mut().flags[local.0 as usize] = false;
                Ok(value)
            }
            Operand::Move(place) if self.owned_projection(place) => {
                let (address, _) = self.place_address(place)?;
                self.memory.write(address, &vec![0; value.len()])?;
                Ok(value)
            }
            // An owned string made from a literal.
            Operand::Constant(_) => self.clone_value(&ty, value),
            _ => unreachable!("`{operand:?}` moves a `{}` out of a place its reader does not own", ty.name()),
        }
    }

    /// Whether `place` is a field or payload of a local this frame owns, or
    /// what a `Box` in one holds, reached through aggregates without a `Drop` of their own.
    fn owned_projection(&self, place: &Place) -> bool {
        let owned = |place: &Place| match place {
            Place::Local(local) => !self.frame().body.is_load_alias(*local),
            place => self.owned_projection(place),
        };
        if let Place::Deref { address, .. } = place
            && let Operand::Copy(pointer) = address.as_ref()
        {
            return boxed(&self.place_ty(pointer), self.layouts).is_some() && owned(pointer);
        }
        let (Place::Field { base, .. } | Place::VariantField { base, .. }) = place else { return false };
        let base_ty = self.place_ty(base);
        let aggregate = match &base_ty {
            Type::Struct(name, _) => self.layouts.has_struct(name),
            Type::Enum(..) | Type::Tuple(_) => true,
            _ => false,
        };
        aggregate && self.layouts.live_offset(&base_ty).is_none() && owned(base)
    }

    fn write_place(&mut self, place: &Place, value: &[u8]) -> Result<(), Error> {
        match place {
            Place::Local(local) => {
                self.drop_local(*local)?;
                self.memory.write(self.local_address(*local), value)?;
                let ty = self.frame().body.locals[local.0 as usize].ty.clone();
                if self.needs_drop(&ty) {
                    self.frame_mut().flags[local.0 as usize] = true;
                }
                Ok(())
            }
            _ => {
                let (address, ty) = self.place_address(place)?;
                if self.needs_drop(&ty) {
                    self.drop_at(&ty, address)?;
                }
                self.memory.write(address, value)
            }
        }
    }

    fn write_unowned(&mut self, place: &Place, value: &[u8]) -> Result<(), Error> {
        match place {
            Place::Local(local) => self.memory.write(self.local_address(*local), value),
            _ => {
                let (address, _) = self.place_address(place)?;
                self.memory.write(address, value)
            }
        }
    }

    // ---------------------------------------------------------------
    // drop and clone glue
    // ---------------------------------------------------------------

    fn drop_local(&mut self, local: Local) -> Result<(), Error> {
        if !self.frame().flags[local.0 as usize] {
            return Ok(());
        }
        let ty = self.frame().body.locals[local.0 as usize].ty.clone();
        let address = self.local_address(local);
        self.drop_at(&ty, address)?;
        self.frame_mut().flags[local.0 as usize] = false;
        Ok(())
    }

    fn drop_all_owned(&mut self) -> Result<(), Error> {
        for index in (0..self.frame().flags.len()).rev() {
            self.drop_local(Local(index as u32))?;
        }
        Ok(())
    }

    /// Releases what the `ty` value at `address` owns.
    /// Gives back the access that the guard at `address` holds.
    fn release_cell(&mut self, guard: CellGuard, address: u64) -> Result<(), Error> {
        let state = self.memory.read_u64(address)? + CELL_LOCK_OFFSET as u64;
        let left = match guard.release() {
            CellRelease::Reader => self.memory.read_u64(state)? - 1,
            CellRelease::Writer => 0,
            CellRelease::Unlock(_) => return Ok(()),
        };
        self.memory.write_u64(state, left)
    }

    /// Gives back the count that the closure at `address` holds on its
    /// environment.
    fn drop_closure(&mut self, address: u64) -> Result<(), Error> {
        let env = self.memory.read_u64(address)?;
        if env == 0 {
            return Ok(());
        }
        let header = env - CLOSURE_HEADER as u64;
        let count = self.memory.read_u64(header)?;
        if count == STATIC_ENV_COUNT as u64 {
            return Ok(());
        }
        self.memory.write_u64(header, count.wrapping_sub(1))?;
        if count == 1 {
            let drop_fn = self.memory.read_u64(env + CLOSURE_DROP_FN as u64)?;
            if drop_fn != 0 {
                let name = self.function_name(drop_fn)?;
                self.call(&name, vec![env.to_le_bytes().to_vec()])?;
            }
            self.memory.free(header)?;
        }
        Ok(())
    }

    fn drop_at(&mut self, ty: &Type, address: u64) -> Result<(), Error> {
        if !self.needs_drop(ty) {
            return Ok(());
        }
        if let Some(user) = self.user_drop(ty) {
            let live = match self.layouts.live_offset(ty) {
                Some(offset) => self.memory.read(address + offset, 1)?[0] != 0,
                None => true,
            };
            if live {
                self.call(&user, vec![address.to_le_bytes().to_vec()])?;
            }
        }
        if handle_fns(ty, self.layouts).is_some() {
            return Ok(());
        }
        if let Some(guard) = CellGuard::of(ty) {
            return self.release_cell(guard, address);
        }
        match ty {
            Type::Fn(..) => self.drop_closure(address)?,
            Type::String | Type::Slice(_) => {
                let data = self.memory.read_u64(address + SLICE_DATA_OFFSET as u64)?;
                if let Type::Slice(elem) = ty
                    && self.needs_drop(elem)
                {
                    let len = self.memory.read_u64(address + SLICE_LEN_OFFSET as u64)?;
                    let size = element_size(elem, self.layouts);
                    for index in 0..len {
                        self.drop_at(elem, data + index * size)?;
                    }
                }
                self.memory.free(data)?;
            }
            _ if boxed(ty, self.layouts).is_some() || dyn_owner(ty) == Some(paco_types::BOX) => {
                let pointer = self.memory.read_u64(address)?;
                if pointer != 0 {
                    match boxed(ty, self.layouts) {
                        Some(inner) => self.drop_at(inner, pointer)?,
                        None => self.drop_object_value(address, pointer)?,
                    }
                    self.memory.free(pointer)?;
                }
            }
            _ if is_generator(ty, self.layouts) => {
                let block = self.memory.read_u64(address)?;
                if block != 0 {
                    self.resume_generator(&[block.to_le_bytes().to_vec(), vec![0; 8]])?;
                    self.memory.free(block)?;
                }
            }
            _ if is_cell(ty, self.layouts) || dyn_owner(ty).is_some() => self.release_count(ty, address)?,
            Type::Array(args) => {
                let size = element_size(&args[0], self.layouts);
                for index in 0..elements(ty) {
                    self.drop_at(&args[0], address + index * size)?;
                }
            }
            Type::Enum(name, args) => {
                let tag = self.memory.read_u64(address)?;
                for (index, fields) in self.layouts.enum_variants(name, args) {
                    if index == tag {
                        for (field_ty, offset) in fields {
                            self.drop_at(&field_ty, address + offset)?;
                        }
                    }
                }
            }
            _ => {
                for (field_ty, offset) in glue_fields(ty, self.layouts) {
                    self.drop_at(&field_ty, address + offset)?;
                }
            }
        }
        Ok(())
    }

    /// Gives up one reference to the `Rc`, `Arc` or the like at `address`.
    fn release_count(&mut self, ty: &Type, address: u64) -> Result<(), Error> {
        let cell = self.memory.read_u64(address)?;
        if cell == 0 {
            return Ok(());
        }
        let count = self.memory.read_u64(cell + CELL_COUNT_OFFSET as u64)?;
        self.memory.write_u64(cell + CELL_COUNT_OFFSET as u64, count.wrapping_sub(1))?;
        if count == 1 {
            if dyn_owner(ty).is_some() {
                self.drop_object_value(address, cell + CELL_VALUE_OFFSET as u64)?;
            } else if let Type::Struct(_, args) = ty
                && let Some(inner) = args.first()
            {
                self.drop_at(inner, cell + CELL_VALUE_OFFSET as u64)?;
            }
            self.memory.free(cell)?;
        }
        Ok(())
    }

    /// Drops the value at `value` as the type whose vtable the trait object
    /// at `address` carries.
    fn drop_object_value(&mut self, address: u64, value: u64) -> Result<(), Error> {
        let vtable = self.memory.read_u64(address + OBJECT_VTABLE_OFFSET as u64)?;
        match self.vtable_types.get(&vtable).cloned() {
            Some(ty) => self.drop_at(&ty, value),
            None => self.fail("a trait object has no vtable".to_string()),
        }
    }

    /// Makes the fresh bitwise copy of a `ty` value at `address` own its own
    /// heap storage.
    fn clone_at(&mut self, ty: &Type, address: u64) -> Result<(), Error> {
        if !self.needs_drop(ty) || handle_fns(ty, self.layouts).is_some() {
            return Ok(());
        }
        match ty {
            Type::Fn(..) => {
                let env = self.memory.read_u64(address)?;
                if env != 0 {
                    let header = env - CLOSURE_HEADER as u64;
                    let count = self.memory.read_u64(header)?;
                    if count != STATIC_ENV_COUNT as u64 {
                        self.memory.write_u64(header, count + 1)?;
                    }
                }
            }
            Type::String | Type::Slice(_) => {
                let data = self.memory.read_u64(address + SLICE_DATA_OFFSET as u64)?;
                let len = self.memory.read_u64(address + SLICE_LEN_OFFSET as u64)?;
                let size = match ty {
                    Type::Slice(elem) => element_size(elem, self.layouts),
                    _ => 1,
                };
                let bytes = self.memory.read(data, (len * size) as usize)?;
                let copy = self.memory.alloc(bytes.len(), false);
                self.memory.write(copy, &bytes)?;
                self.memory.write_u64(address + SLICE_DATA_OFFSET as u64, copy)?;
                if let Type::Slice(elem) = ty {
                    for index in 0..len {
                        self.clone_at(elem, copy + index * size)?;
                    }
                }
            }
            _ if let Some(inner) = boxed(ty, self.layouts) => {
                let pointer = self.memory.read_u64(address)?;
                if pointer != 0 {
                    let bytes = self.memory.read(pointer, element_size(inner, self.layouts) as usize)?;
                    let copy = self.memory.alloc(bytes.len(), false);
                    self.memory.write(copy, &bytes)?;
                    self.memory.write_u64(address, copy)?;
                    self.clone_at(inner, copy)?;
                }
            }
            // The type checker rejects the clone; a null pointer owns nothing.
            _ if is_generator(ty, self.layouts) => self.memory.write_u64(address, 0)?,
            _ if is_cell(ty, self.layouts) || dyn_owner(ty).is_some() => {
                let cell = self.memory.read_u64(address)?;
                if cell != 0 {
                    let count = self.memory.read_u64(cell + CELL_COUNT_OFFSET as u64)?;
                    self.memory.write_u64(cell + CELL_COUNT_OFFSET as u64, count + 1)?;
                }
            }
            Type::Array(args) => {
                let size = element_size(&args[0], self.layouts);
                for index in 0..elements(ty) {
                    self.clone_at(&args[0], address + index * size)?;
                }
            }
            Type::Enum(name, args) => {
                let tag = self.memory.read_u64(address)?;
                for (index, fields) in self.layouts.enum_variants(name, args) {
                    if index == tag {
                        for (field_ty, offset) in fields {
                            self.clone_at(&field_ty, address + offset)?;
                        }
                    }
                }
            }
            _ => {
                for (field_ty, offset) in glue_fields(ty, self.layouts) {
                    self.clone_at(&field_ty, address + offset)?;
                }
            }
        }
        Ok(())
    }

    fn clone_value(&mut self, ty: &Type, value: Vec<u8>) -> Result<Vec<u8>, Error> {
        if !self.needs_drop(ty) {
            return Ok(value);
        }
        let address = self.memory.alloc(value.len(), false);
        self.memory.write(address, &value)?;
        self.clone_at(ty, address)?;
        let copy = self.memory.read(address, value.len())?;
        self.memory.free(address)?;
        Ok(copy)
    }

    fn function_pointer(&mut self, name: &str) -> u64 {
        if let Some(id) = self.function_ids.get(name) {
            return *id;
        }
        let id = FUNCTION_TAG | self.functions.len() as u64;
        self.functions.push(name.to_string());
        self.function_ids.insert(name.to_string(), id);
        id
    }

    fn function_name(&self, pointer: u64) -> Result<String, Error> {
        (pointer & FUNCTION_TAG != 0)
            .then(|| self.functions.get((pointer & !FUNCTION_TAG) as usize).cloned())
            .flatten()
            .ok_or_else(|| Error::new(format!("calling an invalid function pointer {pointer:#x}")))
    }

    // ---------------------------------------------------------------
    // statements
    // ---------------------------------------------------------------

    fn statement(&mut self, statement: &Statement) -> Result<(), Error> {
        match statement {
            Statement::Assign(place, rvalue) => {
                if matches!(place, Place::Local(local) if matches!(self.frame().body.locals[local.0 as usize].ty, Type::Unit | Type::Never))
                {
                    return Ok(());
                }
                let value = match rvalue {
                    Rvalue::Use(operand) => self.owned_operand(operand)?,
                    _ => self.rvalue(rvalue)?,
                };
                if matches!(rvalue, Rvalue::Load { .. }) {
                    self.write_unowned(place, &value)
                } else {
                    self.write_place(place, &value)
                }
            }
            Statement::Store { address, value, ty } => {
                if *ty == Type::Unit {
                    return Ok(());
                }
                let address = self.pointer(address)?;
                let mut value = self.owned_operand(value)?;
                if self.is_real_aggregate(ty) {
                    let boxed = self.memory.alloc(self.size_of(ty).max(1), false);
                    self.memory.write(boxed, &value)?;
                    value = boxed.to_le_bytes().to_vec();
                }
                self.memory.write(address, &value)
            }
            Statement::FreeBox { address, ty } => {
                if self.is_real_aggregate(ty) {
                    let address = self.pointer(address)?;
                    let boxed = self.memory.read_u64(address)?;
                    self.memory.free(boxed)?;
                }
                Ok(())
            }
            Statement::Drop(Place::Local(local)) => self.drop_local(*local),
            Statement::Drop(place @ Place::Deref { .. }) => {
                let (address, ty) = self.place_address(place)?;
                self.drop_at(&ty, address)
            }
            Statement::Forget(Place::Local(local)) => {
                self.frame_mut().flags[local.0 as usize] = false;
                Ok(())
            }
            Statement::Drop(_) | Statement::Forget(_) | Statement::StorageDead(_) => Ok(()),
        }
    }

    fn vtable(&mut self, ty: &Type, methods: &[String]) -> Result<Vec<u8>, Error> {
        // Read-only and never freed, like the table compiled code gets.
        // `vtable_types` stands in for the drop glue's address.
        let table = self.memory.alloc(8 * (VTABLE_HEADER + methods.len()), true);
        let (size, align) = self.layouts.size_align(ty);
        self.memory.write(table + 8, &size.to_le_bytes())?;
        self.memory.write(table + 16, &align.to_le_bytes())?;
        for (index, name) in methods.iter().enumerate() {
            let pointer = self.function_pointer(name);
            self.memory.write(table + 8 * (VTABLE_HEADER + index) as u64, &pointer.to_le_bytes())?;
        }
        self.vtable_types.insert(table, ty.clone());
        Ok(table.to_le_bytes().to_vec())
    }

    fn box_new(&mut self, value: &Operand) -> Result<Vec<u8>, Error> {
        let ty = self.operand_ty(value);
        let address = self.memory.alloc(self.size_of(&ty), false);
        if ty != Type::Unit {
            let bytes = self.owned_operand(value)?;
            self.memory.write(address, &bytes)?;
        }
        Ok(address.to_le_bytes().to_vec())
    }

    fn rvalue(&mut self, rvalue: &Rvalue) -> Result<Vec<u8>, Error> {
        match rvalue {
            Rvalue::Use(operand) => self.owned_operand(operand),
            Rvalue::Clone(place) => {
                let ty = self.place_ty(place);
                let value = self.operand(&Operand::Copy(place.clone()))?;
                self.clone_value(&ty, value)
            }
            Rvalue::UnaryOp(op, operand) => {
                let ty = self.operand_ty(operand);
                let value = self.operand(operand)?;
                self.unary(*op, &value, &ty)
            }
            Rvalue::BinaryOp(op, left, right) => {
                let ty = self.operand_ty(left);
                if matches!(strip_borrow(&ty), Type::String) {
                    let left = self.string(left)?;
                    let right = self.string(right)?;
                    return match op {
                        BinOp::Eq => Ok(vec![u8::from(left == right)]),
                        BinOp::Ne => Ok(vec![u8::from(left != right)]),
                        BinOp::Lt => Ok(vec![u8::from(left < right)]),
                        BinOp::Le => Ok(vec![u8::from(left <= right)]),
                        BinOp::Gt => Ok(vec![u8::from(left > right)]),
                        BinOp::Ge => Ok(vec![u8::from(left >= right)]),
                        BinOp::Add => self.new_string(&[left, right].concat()),
                        other => self.fail(format!("operator `{other:?}` is not supported over strings")),
                    };
                }
                let amount_ty = self.operand_ty(right);
                let left = self.operand(left)?;
                let right = self.operand(right)?;
                if let (BinOp::Shl | BinOp::Shr, Type::Int(width), Type::Int(amount_width)) = (op, &ty, &amount_ty) {
                    return self.shift(*op, int_value(&left, *width), int_value(&right, *amount_width), *width);
                }
                self.binary(*op, &left, &right, &ty)
            }
            Rvalue::Cast { operand, target } => {
                let source = self.operand_ty(operand);
                let value = self.operand(operand)?;
                Ok(cast(&value, &source, target))
            }
            Rvalue::Math(op, args) => {
                let Type::Float(width) = self.operand_ty(&args[0]) else {
                    return self.fail(format!("`{}` needs a float receiver", op.name()));
                };
                let x = float_value(&self.operand(&args[0])?, width);
                let y = match args.get(1) {
                    Some(operand) => float_value(&self.operand(operand)?, width),
                    None => 0.0,
                };
                Ok(float_bytes(op.eval(x, y), width))
            }
            Rvalue::Aggregate { ty, variant, fields } => self.aggregate(ty, variant.as_deref(), fields),
            Rvalue::SliceLen(place) => {
                let descriptor = self.descriptor(place)?;
                Ok(descriptor[8..16].to_vec())
            }
            Rvalue::Subslice { place, start, end } => self.subslice(place, start, end),
            Rvalue::Discriminant(place) => {
                let (address, ty) = self.held_address(place)?;
                let width = self.layouts.enum_tag_width(strip_borrow(&ty));
                let tag = self.memory.read(address, width.bytes() as usize)?;
                Ok(cast(&tag, &Type::Int(width), &Type::Int(IntWidth::I64)))
            }
            Rvalue::Load { address, ty } => {
                let address = self.pointer(address)?;
                self.memory.read(address, self.size_of(ty))
            }
            Rvalue::RawAlloc { size, .. } => Ok(self.scratch(*size as usize).to_le_bytes().to_vec()),
            Rvalue::Ref { place, .. } => Ok(self.place_address(place)?.0.to_le_bytes().to_vec()),
            Rvalue::FuncAddr(name) => Ok(self.function_pointer(name).to_le_bytes().to_vec()),
            Rvalue::DropGlue(_) => Ok(0u64.to_le_bytes().to_vec()),
            Rvalue::Generator { resume, args } => {
                let args = args.iter().map(|arg| self.owned_operand(arg)).collect::<Result<_, _>>()?;
                Ok(self.new_generator(resume, args)?.to_le_bytes().to_vec())
            }
            Rvalue::StaticEnv(thunk) => {
                let header = self.memory.alloc(24, true);
                let thunk = self.function_pointer(thunk);
                self.memory.write_u64(header, STATIC_ENV_COUNT as u64)?;
                self.memory.write_u64(header + CLOSURE_HEADER as u64, thunk)?;
                Ok((header + CLOSURE_HEADER as u64).to_le_bytes().to_vec())
            }
            Rvalue::Vtable { ty, methods } => self.vtable(ty, methods),
            Rvalue::Quote { template, splices } => {
                let mut values = HashMap::new();
                for (span, operand) in splices {
                    let ty = self.operand_ty(operand);
                    let value = self.operand(operand)?;
                    values.insert(*span, self.splice_value(&ty, &value)?);
                }
                let code = crate::quote::substitute(&template.0, &values).map_err(Error::new)?;
                Ok(self.code_handle(code).to_le_bytes().to_vec())
            }
        }
    }

    /// The 16-byte `[data, len]` descriptor of the string or slice `place`
    /// holds, through a borrow if it is one.
    fn descriptor(&mut self, place: &Place) -> Result<Vec<u8>, Error> {
        let ty = self.place_ty(place);
        let value = self.read_place(place)?;
        if matches!(ty, Type::Borrow { .. }) {
            let pointer = u64::from_le_bytes(value[..8].try_into().expect("a pointer"));
            return self.memory.read(pointer, 16);
        }
        Ok(value)
    }

    /// `&place[start..end]`. Here `&[]T` is the address of its pair, as every
    /// borrow is, so the pair gets memory that lasts as long as the machine.
    fn subslice(&mut self, place: &Place, start: &Operand, end: &Operand) -> Result<Vec<u8>, Error> {
        let ty = self.place_ty(place);
        let elem = slice_elem(&ty);
        let (data, len) = if let Type::Array(_) = strip_borrow(&ty) {
            let (address, _) = self.place_address(place)?;
            self.elements_at(address, &ty)?
        } else {
            let descriptor = self.descriptor(place)?;
            let word = |at: usize| u64::from_le_bytes(descriptor[at..at + 8].try_into().expect("a word"));
            (word(0), word(8))
        };
        let start = self.int_operand(start, &Type::Int(IntWidth::I64))? as u64;
        let end = self.int_operand(end, &Type::Int(IntWidth::I64))? as u64;
        if end > len || start > end {
            return self.fail(format!("range {}..{} out of bounds for length {len}", start as i64, end as i64));
        }
        let data = data + start * element_size(&elem, self.layouts);
        self.view(&[data.to_le_bytes(), (end - start).to_le_bytes()].concat())
    }

    /// Puts the second argument where the first points and gives what was there.
    fn value_replace(&mut self, args: &[Operand]) -> Result<Vec<u8>, Error> {
        let address = u64::from_le_bytes(self.operand(&args[0])?[..8].try_into().expect("a pointer"));
        let value = self.owned_operand(&args[1])?;
        let old = self.memory.read(address, value.len())?;
        self.memory.write(address, &value)?;
        Ok(old)
    }

    /// The borrow of a `[data, len]` pair that no place holds.
    fn view(&mut self, descriptor: &[u8]) -> Result<Vec<u8>, Error> {
        let view = self.memory.alloc(16, false);
        self.memory.write(view, descriptor)?;
        Ok(view.to_le_bytes().to_vec())
    }

    fn operand_descriptor(&mut self, operand: &Operand) -> Result<Vec<u8>, Error> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.descriptor(place),
            Operand::Constant(constant) => self.constant(constant),
        }
    }

    /// The bytes of the string `operand` holds or points to.
    pub(crate) fn string(&mut self, operand: &Operand) -> Result<Vec<u8>, Error> {
        let descriptor = self.operand_descriptor(operand)?;
        self.descriptor_bytes(&descriptor)
    }

    fn descriptor_bytes(&self, descriptor: &[u8]) -> Result<Vec<u8>, Error> {
        let data = u64::from_le_bytes(descriptor[..8].try_into().expect("a pointer"));
        let len = u64::from_le_bytes(descriptor[8..16].try_into().expect("a length"));
        self.memory.read(data, len as usize)
    }

    pub(crate) fn new_string(&mut self, bytes: &[u8]) -> Result<Vec<u8>, Error> {
        let data = self.memory.alloc(bytes.len(), false);
        self.memory.write(data, bytes)?;
        let mut descriptor = data.to_le_bytes().to_vec();
        descriptor.extend((bytes.len() as u64).to_le_bytes());
        Ok(descriptor)
    }

    fn aggregate(&mut self, ty: &Type, variant: Option<&str>, fields: &[Operand]) -> Result<Vec<u8>, Error> {
        let mut bytes = vec![0u8; self.size_of(ty)];
        match (ty, variant) {
            (Type::Struct(name, args), None) => {
                for ((_, offset), field) in self.layouts.struct_fields(name, args).into_iter().zip(fields) {
                    if self.operand_ty(field) == Type::Unit {
                        continue;
                    }
                    let value = self.owned_operand(field)?;
                    bytes[offset as usize..offset as usize + value.len()].copy_from_slice(&value);
                }
            }
            (Type::Enum(name, args), Some(variant)) => {
                let tag = self.layouts.enum_variant_index(name, args, variant).to_le_bytes();
                let size = self.layouts.enum_tag_width(ty).bytes() as usize;
                bytes[..size].copy_from_slice(&tag[..size]);
                for (index, field) in fields.iter().enumerate() {
                    if self.operand_ty(field) == Type::Unit {
                        continue;
                    }
                    let (_, offset) = self.layouts.enum_variant_field(name, args, variant, index);
                    let value = self.owned_operand(field)?;
                    bytes[offset as usize..offset as usize + value.len()].copy_from_slice(&value);
                }
            }
            (Type::Tuple(items), None) => {
                for (index, field) in fields.iter().enumerate() {
                    if self.operand_ty(field) == Type::Unit {
                        continue;
                    }
                    let (_, offset) = self.layouts.tuple_field(items, index);
                    let value = self.owned_operand(field)?;
                    bytes[offset as usize..offset as usize + value.len()].copy_from_slice(&value);
                }
            }
            (Type::Array(args), None) => {
                let stride = element_size(&args[0], self.layouts) as usize;
                for (index, field) in fields.iter().enumerate() {
                    if self.operand_ty(field) == Type::Unit {
                        continue;
                    }
                    let value = self.owned_operand(field)?;
                    bytes[index * stride..index * stride + value.len()].copy_from_slice(&value);
                }
            }
            _ => return self.fail(format!("cannot build a value of {ty:?}")),
        }
        if let Some(offset) = self.layouts.live_offset(ty) {
            bytes[offset as usize] = 1;
        }
        Ok(bytes)
    }

    fn unary(&mut self, op: UnOp, value: &[u8], ty: &Type) -> Result<Vec<u8>, Error> {
        match (op, ty) {
            (UnOp::Not, _) => Ok(vec![u8::from(value.iter().all(|byte| *byte == 0))]),
            (UnOp::Neg, Type::Float(FloatWidth::F64 | FloatWidth::F32)) => {
                let Type::Float(width) = ty else { unreachable!() };
                Ok(float_bytes(-float_value(value, *width), *width))
            }
            (UnOp::Neg, Type::Float(width)) => {
                let mut bytes = value.to_vec();
                let last = width.bytes() as usize - 1;
                bytes[last] ^= 0x80;
                Ok(bytes)
            }
            (UnOp::Neg, Type::Int(width)) => {
                let operand = int_value(value, *width);
                if self.frame().body.profile == Profile::Debug && width.is_signed() && operand == width.range().0 {
                    return self.fail("attempt to negate with overflow");
                }
                Ok(int_bytes(-operand, width.bytes()))
            }
            (UnOp::BitNot, Type::Int(width)) => Ok(int_bytes(!int_value(value, *width), width.bytes())),
            (UnOp::BitNot, _) => Ok(value.iter().map(|byte| !byte).collect()),
            (UnOp::Neg, _) => {
                let operand = i128::from(i64::from_le_bytes(value.try_into().unwrap_or([0; 8])));
                Ok(int_bytes(-operand, value.len() as u64))
            }
        }
    }

    fn binary(&mut self, op: BinOp, left: &[u8], right: &[u8], ty: &Type) -> Result<Vec<u8>, Error> {
        let flag = |value: bool| Ok(vec![u8::from(value)]);
        match ty {
            Type::Float(width) => {
                let (left, right) = (float_value(left, *width), float_value(right, *width));
                let arithmetic = |value: f64| Ok(float_bytes(value, *width));
                match (op, width) {
                    (BinOp::Add, FloatWidth::F32) => arithmetic(f64::from(left as f32 + right as f32)),
                    (BinOp::Sub, FloatWidth::F32) => arithmetic(f64::from(left as f32 - right as f32)),
                    (BinOp::Mul, FloatWidth::F32) => arithmetic(f64::from(left as f32 * right as f32)),
                    (BinOp::Div, FloatWidth::F32) => arithmetic(f64::from(left as f32 / right as f32)),
                    (BinOp::Add, _) => arithmetic(left + right),
                    (BinOp::Sub, _) => arithmetic(left - right),
                    (BinOp::Mul, _) => arithmetic(left * right),
                    (BinOp::Div, _) => arithmetic(left / right),
                    (BinOp::Rem, _) => arithmetic(left % right),
                    (BinOp::Eq, _) => flag(left == right),
                    (BinOp::Ne, _) => flag(left != right),
                    (BinOp::Lt, _) => flag(left < right),
                    (BinOp::Le, _) => flag(left <= right),
                    (BinOp::Gt, _) => flag(left > right),
                    (BinOp::Ge, _) => flag(left >= right),
                    (other, _) => self.fail(format!("operator `{other:?}` is not valid over float operands")),
                }
            }
            Type::Bool => {
                let (left, right) = (left[0] != 0, right[0] != 0);
                match op {
                    BinOp::And => flag(left && right),
                    BinOp::Or => flag(left || right),
                    BinOp::Eq => flag(left == right),
                    BinOp::Ne => flag(left != right),
                    BinOp::Lt => flag(!left & right),
                    BinOp::Le => flag(left <= right),
                    BinOp::Gt => flag(left & !right),
                    BinOp::Ge => flag(left >= right),
                    other => self.fail(format!("operator `{other:?}` is not valid over bool operands")),
                }
            }
            Type::Char => {
                let (left, right) = (int_value(left, IntWidth::U32), int_value(right, IntWidth::U32));
                match op {
                    BinOp::Eq => flag(left == right),
                    BinOp::Ne => flag(left != right),
                    BinOp::Lt => flag(left < right),
                    BinOp::Le => flag(left <= right),
                    BinOp::Gt => flag(left > right),
                    BinOp::Ge => flag(left >= right),
                    other => self.fail(format!("operator `{other:?}` is not valid over char operands")),
                }
            }
            Type::Int(width) => self.int_binary(op, int_value(left, *width), int_value(right, *width), *width),
            _ => {
                let width = IntWidth::U64.min_bytes(left.len());
                self.int_binary(op, int_value(left, width), int_value(right, width), width)
            }
        }
    }

    fn int_binary(&mut self, op: BinOp, left: i128, right: i128, width: IntWidth) -> Result<Vec<u8>, Error> {
        let (min, max) = width.range();
        let debug = self.frame().body.profile == Profile::Debug;
        let checked = |result: i128, message: &str| -> Result<Vec<u8>, Error> {
            if debug && (result < min || result > max) {
                return Err(Error::new(message));
            }
            Ok(int_bytes(result, width.bytes()))
        };
        let flag = |value: bool| Ok(vec![u8::from(value)]);
        match op {
            BinOp::Add => checked(left + right, "attempt to add with overflow"),
            BinOp::Sub => checked(left - right, "attempt to subtract with overflow"),
            BinOp::Mul => checked(left.wrapping_mul(right), "attempt to multiply with overflow"),
            BinOp::Div => {
                if right == 0 {
                    return self.fail("division by zero");
                }
                if debug && width.is_signed() && left == min && right == -1 {
                    return self.fail("attempt to divide with overflow");
                }
                Ok(int_bytes(left / right, width.bytes()))
            }
            BinOp::Rem => {
                if right == 0 {
                    return self.fail("remainder by zero");
                }
                if width.is_signed() && right == -1 {
                    return Ok(int_bytes(0, width.bytes()));
                }
                Ok(int_bytes(left % right, width.bytes()))
            }
            BinOp::Eq => flag(left == right),
            BinOp::Ne => flag(left != right),
            BinOp::Lt => flag(left < right),
            BinOp::Le => flag(left <= right),
            BinOp::Gt => flag(left > right),
            BinOp::Ge => flag(left >= right),
            BinOp::BitAnd => Ok(int_bytes(left & right, width.bytes())),
            BinOp::BitOr => Ok(int_bytes(left | right, width.bytes())),
            BinOp::BitXor => Ok(int_bytes(left ^ right, width.bytes())),
            BinOp::Shl | BinOp::Shr => return self.shift(op, left, right, width),
            BinOp::WrappingAdd => Ok(int_bytes(left + right, width.bytes())),
            BinOp::WrappingSub => Ok(int_bytes(left - right, width.bytes())),
            BinOp::WrappingMul => Ok(int_bytes(left.wrapping_mul(right), width.bytes())),
            BinOp::AddOverflows => flag(!(min..=max).contains(&(left + right))),
            BinOp::SubOverflows => flag(!(min..=max).contains(&(left - right))),
            BinOp::MulOverflows => flag(left.checked_mul(right).is_none_or(|product| !(min..=max).contains(&product))),
            BinOp::And | BinOp::Or => self.fail("logical operator over int operands is not valid"),
        }
        .map_err(|error: Error| self.located(error))
    }

    /// Panics in debug on an amount outside `0..bits`; masks it in release.
    fn shift(&mut self, op: BinOp, value: i128, amount: i128, width: IntWidth) -> Result<Vec<u8>, Error> {
        let bits = (width.bytes() * 8) as i128;
        if self.frame().body.profile == Profile::Debug && !(0..bits).contains(&amount) {
            let message = if op == BinOp::Shl {
                "attempt to shift left with overflow"
            } else {
                "attempt to shift right with overflow"
            };
            return Err(self.located(Error::new(message)));
        }
        let amount = amount & (bits - 1);
        let shifted = if op == BinOp::Shl { value.wrapping_shl(amount as u32) } else { value >> amount };
        Ok(int_bytes(shifted, width.bytes()))
    }

    // ---------------------------------------------------------------
    // terminators
    // ---------------------------------------------------------------

    fn terminator(&mut self, terminator: &Terminator) -> Result<Flow, Error> {
        match terminator {
            Terminator::Goto(target) => Ok(Flow::Goto(target.0 as usize)),
            Terminator::SwitchInt { discriminant, targets, otherwise } => {
                let bytes = self.operand(discriminant)?;
                let mut raw = [0u8; 16];
                raw[..bytes.len()].copy_from_slice(&bytes);
                let value = u128::from_le_bytes(raw);
                let mask = if bytes.len() >= 16 { u128::MAX } else { (1u128 << (bytes.len() * 8)) - 1 };
                let target = targets
                    .iter()
                    .find(|(case, _)| (*case as u128) & mask == value)
                    .map_or(*otherwise, |(_, target)| *target);
                Ok(Flow::Goto(target.0 as usize))
            }
            Terminator::Call { target, args, destination, resume } => {
                self.call_terminator(&target.0, args, destination.as_ref())?;
                Ok(Flow::Goto(resume.0 as usize))
            }
            Terminator::CallIndirect { callee, args, destination, resume, .. } => {
                let pointer = self.pointer(callee)?;
                let name = self.function_name(pointer)?;
                let mut values = Vec::with_capacity(args.len());
                for (index, arg) in args.iter().enumerate() {
                    values.push(if index == 0 { self.operand(arg)? } else { self.owned_operand(arg)? });
                }
                let result = self.call(&name, values)?;
                if let Some(place) = destination {
                    self.write_place(place, &result)?;
                }
                Ok(Flow::Goto(resume.0 as usize))
            }
            Terminator::Return(operand) => {
                let return_ty = self.frame().body.return_ty.clone();
                if self.size_of(&return_ty) == 0 && return_ty == Type::Unit {
                    self.drop_all_owned()?;
                    return Ok(Flow::Return(Vec::new()));
                }
                if matches!(operand, Operand::Constant(Constant::Unit)) {
                    return self.fail("reached code with no value to return");
                }
                let value = self.owned_operand(operand)?;
                self.drop_all_owned()?;
                Ok(Flow::Return(value))
            }
            Terminator::Yield { value, resume } => {
                let value = self.owned_operand(value)?;
                let item = self.memory.read_u64(self.local_address(Local(1)))?;
                self.memory.write(item, &value)?;
                Ok(Flow::Yield(resume.0 as usize))
            }
            Terminator::Unreachable => self.fail("entered unreachable code"),
        }
    }

    fn call_terminator(&mut self, name: &str, args: &[Operand], destination: Option<&Place>) -> Result<(), Error> {
        if let Some(result) = self.builtin(name, args, destination)? {
            if let (Some(place), Some(value)) = (destination, result) {
                self.write_place(place, &value)?;
            }
            return Ok(());
        }
        if self.program.externs.contains(name) {
            return Err(not_allowed("calling an `extern` (FFI) function"));
        }
        let body = self.body(name)?;
        let mut values = Vec::with_capacity(args.len());
        for (index, arg) in args.iter().enumerate() {
            let param = body.locals.get(index).filter(|_| index < body.param_count).map(|local| local.ty.clone());
            let auto_ref =
                matches!(param, Some(Type::Borrow { .. })) && !matches!(self.operand_ty(arg), Type::Borrow { .. });
            values.push(match param {
                Some(_) if !auto_ref => self.owned_operand(arg)?,
                Some(_) => self.operand_address(arg)?.to_le_bytes().to_vec(),
                None => self.operand(arg)?,
            });
        }
        let result = self.call(name, values)?;
        if let Some(place) = destination {
            self.write_place(place, &result)?;
        }
        Ok(())
    }

    /// Runs `name` when it is a built-in or runtime entry point; the inner
    /// `Option` is the value for the destination, if any.
    fn builtin(
        &mut self,
        name: &str,
        args: &[Operand],
        destination: Option<&Place>,
    ) -> Result<Option<Option<Vec<u8>>>, Error> {
        let dest_ty = destination.map(|place| self.place_ty(place));
        let value = match name {
            _ if name == paco_mir::PANIC_SYMBOL => {
                let message = self.string(&args[0])?;
                return self.fail(format!("panicked: {}", String::from_utf8_lossy(&message)));
            }
            "print" => self.print(args)?,
            "stderr_write" => self.stderr_write(args)?,
            _ if name.starts_with("stdout_") || name == "stderr_write_string" => self.write_text(name, args)?,
            _ if name.starts_with("rt_env_") => return Err(not_allowed("reading the environment")),
            _ if name.starts_with("rt_path_") => return Err(not_allowed("taking a path of the target apart")),
            _ if name.starts_with("rt_process_") => return Err(not_allowed("running a program")),
            _ if name.starts_with("fs_") || name.starts_with("rt_fs_") => return Err(not_allowed("file I/O")),
            "stdin_read_to_string" | "stdin_read_line" => return Err(not_allowed("reading stdin")),
            "arg_count" | "arg_at" => return Err(not_allowed("reading the process arguments")),
            "rt_sleep_ns" | "rt_monotonic_ns" | "rt_wall_ns" => {
                return Err(not_allowed("reading the clock or sleeping"));
            }
            "rt_wait_fd" => return Err(not_allowed("waiting on a file descriptor")),
            "rt_exit" => return Err(not_allowed("ending the process")),
            _ if name.starts_with("rt_tcp_") || name.starts_with("rt_net_") => return Err(not_allowed("network I/O")),
            _ if name.starts_with("rt_scope_") => return Err(not_allowed("opening a task scope")),
            "rt_cancelled" => return Err(not_allowed("asking whether the task is cancelled")),
            "rt_next_stack" => return Err(not_allowed("spawning a task")),
            "paco_rt_spawn" | "paco_rt_spawn_blocking" | "paco_rt_join" => return Err(not_allowed("spawning a task")),
            "paco_rt_channel"
            | "paco_rt_send"
            | "paco_rt_recv"
            | "paco_rt_sender_close"
            | "paco_rt_receiver_close"
            | "paco_rt_select" => return Err(not_allowed("using a channel")),
            "paco_calloc" | "paco_calloc_aligned" | "paco_alloc" => self.paco_alloc(name, args)?,
            "paco_free" => {
                let pointer = self.pointer(&args[0])?;
                self.memory.free(pointer)?;
                None
            }
            "string_len_bytes" => {
                let descriptor = self.operand_descriptor(&args[0])?;
                Some(descriptor[8..16].to_vec())
            }
            "string_concat" => {
                let (left, right) = (self.string(&args[0])?, self.string(&args[1])?);
                Some(self.new_string(&[left, right].concat())?)
            }
            "string_join" | "string_join_borrowed" => Some(self.string_join(args)?),
            "string_next_char_boundary" => {
                let text = self.string(&args[0])?;
                let pos = self.int_operand(&args[1], &Type::Int(IntWidth::I64))? as i64;
                Some(paco_runtime::text::next_char_boundary(&text, pos).to_le_bytes().to_vec())
            }
            "string_char_at" | "string_byte_at" | "string_slice_utf8" => {
                self.string_lookup(name, args, dest_ty.as_ref())?
            }
            "string_as_bytes" => {
                let descriptor = self.operand_descriptor(&args[0])?;
                Some(self.view(&descriptor)?)
            }
            "string_to_bytes" => {
                let text = self.string(&args[0])?;
                Some(self.new_string(&text)?)
            }
            "string_from_bytes" => self.string_from_bytes(args, dest_ty.as_ref())?,
            "string_parse_float" => self.string_parse_float(args, dest_ty.as_ref())?,
            "bytes_write_string" => self.bytes_write_string(args)?,
            "slice_sort" => self.slice_sort(args)?,
            "slice_take" => self.slice_take(args)?,
            "value_replace" => Some(self.value_replace(args)?),
            "string_hash" => self.string_hash(args)?,
            // Not the one of this process: a build gives the same result each time.
            "rt_hash_seed" => Some(0u64.to_le_bytes().to_vec()),
            "uint_to_string" => {
                let value = self.int_operand(&args[0], &Type::Int(IntWidth::U64))? as u64;
                Some(self.new_string(paco_runtime::text::uint_to_string(value).as_bytes())?)
            }
            "int_to_string" => {
                let value = self.int_operand(&args[0], &Type::Int(IntWidth::I64))? as i64;
                Some(self.new_string(paco_runtime::text::int_to_string(value).as_bytes())?)
            }
            "bool_to_string" => {
                let value = self.operand(&args[0])?[0] != 0;
                Some(self.new_string(paco_runtime::text::bool_to_string(value).as_bytes())?)
            }
            "float_to_string" => self.float_to_string(args)?,
            "float_to_fixed" => self.float_to_fixed(args)?,
            "char_to_string" => self.char_to_string(args)?,
            "slice_of_zeros" => self.slice_of_zeros(args, dest_ty.as_ref())?,
            "slice_as_ptr" | "slice_as_mut_ptr" => {
                let descriptor = self.operand_descriptor(&args[0])?;
                Some(descriptor[..8].to_vec())
            }
            "fields_of" | "variants_of" | "is_enum" | "type_name" | "code_to_string" | "Code::join" | "Code::ident" => {
                Some(self.reflection(name, args, dest_ty.as_ref())?)
            }
            BOX_NEW => Some(self.box_new(&args[0])?),
            _ if name.starts_with("$cell::") => {
                return self.cell(&name["$cell::".len()..], args, dest_ty.as_ref()).map(Some);
            }
            _ => return Ok(None),
        };
        Ok(Some(value))
    }

    /// The comptime-only builtins that read types and build `Code`.
    fn reflection(&mut self, name: &str, args: &[Operand], dest_ty: Option<&Type>) -> Result<Vec<u8>, Error> {
        Ok(match name {
            "fields_of" => self.fields_of(&args[0], dest_ty.expect("returns a FieldIter"))?,
            "variants_of" => self.variants_of(&args[0], dest_ty.expect("returns a VariantIter"))?,
            "is_enum" => {
                let handle = self.pointer(&args[0])?;
                vec![u8::from(matches!(self.type_of_handle(handle)?, Type::Enum(..)))]
            }
            "type_name" => {
                let handle = self.pointer(&args[0])?;
                let ty = self.type_of_handle(handle)?;
                // A derive sees a generic type before it has arguments.
                let name = match &ty {
                    Type::Struct(name, args) | Type::Enum(name, args)
                        if args.iter().any(|arg| matches!(arg, Type::Generic(_))) =>
                    {
                        name.clone()
                    }
                    ty => ty.name(),
                };
                self.new_string(paco_syntax::ast::written_name(&name).as_bytes())?
            }
            "code_to_string" => {
                let handle = self.pointer(&args[0])?;
                let text = crate::quote::render(self.code(handle)?);
                self.new_string(text.as_bytes())?
            }
            "Code::join" => self.code_join(&args[0], &args[1])?,
            _ => {
                let name = String::from_utf8_lossy(&self.string(&args[0])?).into_owned();
                let code = crate::quote::ident(&name).map_err(Error::new)?;
                self.code_handle(code).to_le_bytes().to_vec()
            }
        })
    }

    fn print(&mut self, args: &[Operand]) -> Result<Option<Vec<u8>>, Error> {
        let line = self.display(&args[0])?;
        self.output.push_str(&line);
        self.output.push('\n');
        Ok(None)
    }

    fn stderr_write(&mut self, args: &[Operand]) -> Result<Option<Vec<u8>>, Error> {
        let text = self.string(&args[0])?;
        self.stderr.push_str(&String::from_utf8_lossy(&text));
        self.stderr.push('\n');
        Ok(None)
    }

    /// The builtins of `io::write` and its siblings, which return 0.
    fn write_text(&mut self, name: &str, args: &[Operand]) -> Result<Option<Vec<u8>>, Error> {
        if name == "stdout_write_bytes" {
            return Err(not_allowed("writing bytes to stdout"));
        }
        if name != "stdout_flush" {
            let text = self.string(&args[0])?;
            let out = if name == "stdout_write_string" { &mut self.output } else { &mut self.stderr };
            out.push_str(&String::from_utf8_lossy(&text));
        }
        Ok(Some(0i32.to_le_bytes().to_vec()))
    }

    fn paco_alloc(&mut self, name: &str, args: &[Operand]) -> Result<Option<Vec<u8>>, Error> {
        let size = match args {
            // Every allocation starts at an address aligned for any type.
            [count, size] | [count, size, _, _] => {
                (self.int_operand(count, &Type::Int(IntWidth::I64))?
                    * self.int_operand(size, &Type::Int(IntWidth::I64))?) as usize
            }
            [size] => self.int_operand(size, &Type::Int(IntWidth::I64))? as usize,
            _ => return self.fail(format!("`{name}` expects a size")),
        };
        Ok(Some(self.memory.alloc(size, false).to_le_bytes().to_vec()))
    }

    fn string_lookup(
        &mut self,
        name: &str,
        args: &[Operand],
        dest_ty: Option<&Type>,
    ) -> Result<Option<Vec<u8>>, Error> {
        let text = self.string(&args[0])?;
        let pos = self.int_operand(&args[1], &Type::Int(IntWidth::I64))? as i64;
        let payload = match name {
            "string_char_at" => paco_runtime::text::char_at(&text, pos).map(|c| c.to_le_bytes().to_vec()),
            "string_byte_at" => paco_runtime::text::byte_at(&text, pos).map(|b| b.to_le_bytes().to_vec()),
            _ => {
                let end = self.int_operand(&args[2], &Type::Int(IntWidth::I64))? as i64;
                match paco_runtime::text::slice_utf8(&text, pos, end).map(<[u8]>::to_vec) {
                    Some(slice) => {
                        let bytes = self.new_string(&slice)?;
                        Some(self.view(&bytes)?)
                    }
                    None => None,
                }
            }
        };
        Ok(Some(self.option(dest_ty.expect("returns an Option"), payload)?))
    }

    fn string_from_bytes(&mut self, args: &[Operand], dest_ty: Option<&Type>) -> Result<Option<Vec<u8>>, Error> {
        let bytes = self.string(&args[0])?;
        let start = self.int_operand(&args[1], &Type::Int(IntWidth::I64))? as i64;
        let end = self.int_operand(&args[2], &Type::Int(IntWidth::I64))? as i64;
        let payload = match paco_runtime::text::from_utf8_range(&bytes, start, end) {
            Some(text) => Some(self.new_string(text)?),
            None => None,
        };
        Ok(Some(self.option(dest_ty.expect("returns an Option"), payload)?))
    }

    fn string_parse_float(&mut self, args: &[Operand], dest_ty: Option<&Type>) -> Result<Option<Vec<u8>>, Error> {
        let payload = paco_runtime::text::parse_float(&self.string(&args[0])?).map(|v| v.to_le_bytes().to_vec());
        Ok(Some(self.option(dest_ty.expect("returns an Option"), payload)?))
    }

    fn bytes_write_string(&mut self, args: &[Operand]) -> Result<Option<Vec<u8>>, Error> {
        let descriptor = self.operand_descriptor(&args[0])?;
        let at = self.int_operand(&args[1], &Type::Int(IntWidth::I64))? as i64;
        let text = self.string(&args[2])?;
        let data = u64::from_le_bytes(descriptor[..8].try_into().expect("a pointer"));
        let len = i64::from_le_bytes(descriptor[8..16].try_into().expect("a length"));
        let fits = at >= 0 && at.checked_add(text.len() as i64).is_some_and(|end| end <= len);
        if fits {
            self.memory.write(data + at as u64, &text)?;
        }
        Ok(Some(vec![u8::from(fits)]))
    }

    fn slice_sort(&mut self, args: &[Operand]) -> Result<Option<Vec<u8>>, Error> {
        let descriptor = self.operand_descriptor(&args[0])?;
        let len = self.int_operand(&args[1], &Type::Int(IntWidth::I64))?.max(0) as u64;
        let kind = self.int_operand(&args[2], &Type::Int(IntWidth::I32))? as i32;
        let data = u64::from_le_bytes(descriptor[..8].try_into().expect("a pointer"));
        let available = u64::from_le_bytes(descriptor[8..16].try_into().expect("a length"));
        let size = paco_runtime::sort::sort_element_size(kind) as u64;
        let mut bytes = self.memory.read(data, (len.min(available) * size) as usize)?;
        paco_runtime::sort::sort_bytes(&mut bytes, kind);
        self.memory.write(data, &bytes)?;
        Ok(None)
    }

    fn string_join(&mut self, args: &[Operand]) -> Result<Vec<u8>, Error> {
        let parts = self.operand_descriptor(&args[0])?;
        let sep = self.string(&args[1])?;
        let data = u64::from_le_bytes(parts[..8].try_into().expect("a pointer"));
        let len = u64::from_le_bytes(parts[8..16].try_into().expect("a length"));
        let elem = slice_elem(&self.operand_ty(&args[0]));
        let size = self.size_of(&Type::String);
        let stride = element_size(&elem, self.layouts);
        let mut pieces = Vec::new();
        for i in 0..len {
            let mut at = data + i * stride;
            // Unlike in the backends, a `&string` is the address of the string here.
            if matches!(elem, Type::Borrow { .. }) {
                at = u64::from_le_bytes(self.memory.read(at, 8)?.try_into().expect("an address"));
            }
            let piece = self.memory.read(at, size)?;
            pieces.push(self.descriptor_bytes(&piece)?);
        }
        self.new_string(&pieces.join(&sep[..]))
    }

    fn string_hash(&mut self, args: &[Operand]) -> Result<Option<Vec<u8>>, Error> {
        let text = self.string(&args[0])?;
        let seed = self.int_operand(&args[1], &Type::Int(IntWidth::U64))? as u64;
        Ok(Some(paco_runtime::text::hash_string(&text, seed).to_le_bytes().to_vec()))
    }

    /// Moves `xs[i]` out and zeroes its slot, as the backends do.
    fn slice_take(&mut self, args: &[Operand]) -> Result<Option<Vec<u8>>, Error> {
        let elem = slice_elem(&self.operand_ty(&args[0]));
        let descriptor = self.operand_descriptor(&args[0])?;
        let data = u64::from_le_bytes(descriptor[..8].try_into().expect("a pointer"));
        let len = u64::from_le_bytes(descriptor[8..16].try_into().expect("a length"));
        let index = self.int_operand(&args[1], &Type::Int(IntWidth::I64))? as u64;
        if index >= len {
            return self.fail(format!("index {} out of bounds for length {}", index as i64, len as i64));
        }
        let size = element_size(&elem, self.layouts);
        let address = data + index * size;
        let value = self.memory.read(address, size as usize)?;
        self.memory.write(address, &vec![0; size as usize])?;
        Ok(Some(value))
    }

    fn float_to_string(&mut self, args: &[Operand]) -> Result<Option<Vec<u8>>, Error> {
        let ty = self.operand_ty(&args[0]);
        let Type::Float(width) = strip_borrow(&ty).clone() else {
            return self.fail("float_to_string expects a float");
        };
        let value = float_value(&self.operand(&args[0])?, width);
        Ok(Some(self.new_string(paco_runtime::format_float_code(value, format_code(width)).as_bytes())?))
    }

    fn float_to_fixed(&mut self, args: &[Operand]) -> Result<Option<Vec<u8>>, Error> {
        let value = float_value(&self.operand(&args[0])?, FloatWidth::F64);
        let digits = self.int_operand(&args[1], &Type::Int(IntWidth::I64))? as i64;
        Ok(Some(self.new_string(paco_runtime::text::float_to_fixed(value, digits).as_bytes())?))
    }

    fn char_to_string(&mut self, args: &[Operand]) -> Result<Option<Vec<u8>>, Error> {
        let value = int_value(&self.operand(&args[0])?, IntWidth::U32) as u32;
        let (buf, len) = paco_runtime::text::encode_char(value);
        Ok(Some(self.new_string(&buf[..len])?))
    }

    fn slice_of_zeros(&mut self, args: &[Operand], dest_ty: Option<&Type>) -> Result<Option<Vec<u8>>, Error> {
        let elem = slice_elem(dest_ty.expect("returns a slice"));
        let len = self.int_operand(&args[0], &Type::Int(IntWidth::I64))? as u64;
        let data = self.memory.alloc((len * element_size(&elem, self.layouts)) as usize, false);
        let mut descriptor = data.to_le_bytes().to_vec();
        descriptor.extend(len.to_le_bytes());
        Ok(Some(descriptor))
    }

    fn option(&mut self, ty: &Type, payload: Option<Vec<u8>>) -> Result<Vec<u8>, Error> {
        let Type::Enum(name, args) = ty else { return self.fail("expected an Option") };
        let mut bytes = vec![0u8; self.size_of(ty)];
        let variant = if payload.is_some() { "Some" } else { "None" };
        let tag = self.layouts.enum_variant_index(name, args, variant);
        bytes[..8].copy_from_slice(&tag.to_le_bytes());
        if let Some(payload) = payload {
            let (_, offset) = self.layouts.enum_variant_field(name, args, "Some", 0);
            bytes[offset as usize..offset as usize + payload.len()].copy_from_slice(&payload);
        }
        Ok(bytes)
    }

    fn cell(&mut self, op: &str, args: &[Operand], dest_ty: Option<&Type>) -> Result<Option<Vec<u8>>, Error> {
        if op == "new" {
            let ty = self.operand_ty(&args[0]);
            let size = CELL_VALUE_OFFSET as usize + self.size_of(&ty);
            let cell = self.memory.alloc(size, false);
            self.memory.write_u64(cell + CELL_COUNT_OFFSET as u64, 1)?;
            if ty != Type::Unit {
                let value = self.owned_operand(&args[0])?;
                self.memory.write(cell + CELL_VALUE_OFFSET as u64, &value)?;
            }
            return Ok(Some(cell.to_le_bytes().to_vec()));
        }
        let mut cell = self.pointer(&args[0])?;
        if matches!(self.operand_ty(&args[0]), Type::Borrow { .. }) {
            cell = self.memory.read_u64(cell)?;
        }
        match op {
            // Comptime runs on one thread and ends at a panic: a lock is always
            // free and never poisoned.
            "lock_shared" | "lock_exclusive" => Ok(Some(0i64.to_le_bytes().to_vec())),
            "unlock_shared" | "unlock_exclusive" | "unlock_clear" => Ok(None),
            "is_poisoned" => Ok(Some(vec![0])),
            "address" | "guard" => Ok(Some(cell.to_le_bytes().to_vec())),
            "value" => Ok(Some((cell + CELL_VALUE_OFFSET as u64).to_le_bytes().to_vec())),
            "get" => {
                let Some(ty) = dest_ty else { return Ok(None) };
                Ok(Some(self.memory.read(cell + CELL_VALUE_OFFSET as u64, self.size_of(ty))?))
            }
            "replace" => {
                let Some(_) = dest_ty else { return Ok(None) };
                let value = self.owned_operand(&args[1])?;
                let address = cell + CELL_VALUE_OFFSET as u64;
                let old = self.memory.read(address, value.len())?;
                self.memory.write(address, &value)?;
                Ok(Some(old))
            }
            "clone" => {
                let count = self.memory.read_u64(cell + CELL_COUNT_OFFSET as u64)?;
                self.memory.write_u64(cell + CELL_COUNT_OFFSET as u64, count + 1)?;
                Ok(Some(cell.to_le_bytes().to_vec()))
            }
            "strong_count" => Ok(Some(self.memory.read(cell + CELL_COUNT_OFFSET as u64, 8)?)),
            other => self.fail(format!("unknown shared-cell operation `{other}`")),
        }
    }

    /// What `print` writes for `operand`, without the newline.
    fn display(&mut self, operand: &Operand) -> Result<String, Error> {
        let ty = self.operand_ty(operand);
        let inner = strip_borrow(&ty).clone();
        let mut value = self.operand(operand)?;
        if matches!(ty, Type::Borrow { .. }) && !self.is_real_aggregate(&inner) {
            let pointer = u64::from_le_bytes(value[..8].try_into().expect("a pointer"));
            value = self.memory.read(pointer, self.size_of(&inner))?;
        }
        Ok(match &inner {
            Type::Float(width) => paco_runtime::format_float_code(float_value(&value, *width), format_code(*width)),
            Type::Bool => paco_runtime::text::bool_to_string(value[0] != 0).to_string(),
            Type::Char => {
                let (buf, len) = paco_runtime::text::encode_char(int_value(&value, IntWidth::U32) as u32);
                String::from_utf8_lossy(&buf[..len]).into_owned()
            }
            Type::String => {
                let descriptor = if matches!(ty, Type::Borrow { .. }) {
                    let pointer = u64::from_le_bytes(value[..8].try_into().expect("a pointer"));
                    self.memory.read(pointer, 16)?
                } else {
                    value
                };
                String::from_utf8_lossy(&self.descriptor_bytes(&descriptor)?).into_owned()
            }
            Type::Int(IntWidth::U64) => paco_runtime::text::uint_to_string(int_value(&value, IntWidth::U64) as u64),
            Type::Int(width) => paco_runtime::text::int_to_string(int_value(&value, *width) as i64),
            Type::TypeValue(_) => {
                let ty = self.type_of_handle(u64::from_le_bytes(value[..8].try_into().expect("a handle")))?;
                paco_syntax::ast::written_name(&ty.name())
            }
            Type::Code => {
                crate::quote::render(self.code(u64::from_le_bytes(value[..8].try_into().expect("a handle")))?)
            }
            other => return self.fail(format!("`print` is not supported for {}", other.name())),
        })
    }

    pub(crate) fn code(&self, handle: u64) -> Result<&QuoteBody, Error> {
        self.codes.get(handle as usize).ok_or_else(|| Error::new("invalid `Code` value"))
    }

    fn splice_value(&mut self, ty: &Type, value: &[u8]) -> Result<crate::quote::Splice, Error> {
        use crate::quote::Splice;
        if let Type::Borrow { ty, .. } = ty {
            let pointer = u64::from_le_bytes(value[..8].try_into().expect("a pointer"));
            let value = self.memory.read(pointer, self.size_of(ty))?;
            return self.splice_value(ty, &value);
        }
        let handle = || u64::from_le_bytes(value[..8].try_into().expect("a handle"));
        Ok(match ty {
            Type::TypeValue(_) => Splice::Type(self.type_of_handle(handle())?),
            Type::Code => Splice::Code(Box::new(self.code(handle())?.clone())),
            Type::String => Splice::String(String::from_utf8_lossy(&self.descriptor_bytes(value)?).into_owned()),
            Type::Int(width) => Splice::Int(int_value(value, *width)),
            Type::Float(width) => Splice::Float(float_value(value, *width)),
            Type::Bool => Splice::Bool(value[0] != 0),
            Type::Char => Splice::Char(char::from_u32(int_value(value, IntWidth::U32) as u32).unwrap_or('\u{FFFD}')),
            vec_ty @ Type::Struct(name, args) if name == "Vec" && matches!(args.as_slice(), [Type::Code]) => {
                Splice::List(self.codes_in(vec_ty, value)?)
            }
            other => return self.fail(format!("a {} value cannot be spliced into code", other.name())),
        })
    }

    fn fields_of(&mut self, operand: &Operand, iter_ty: &Type) -> Result<Vec<u8>, Error> {
        let handle = self.pointer(operand)?;
        let ty = self.type_of_handle(handle)?;
        let Type::Struct(struct_name, _) = &ty else {
            return self.fail(format!("fields_of expects a struct type, found `{}`", ty.name()));
        };
        let declared = self.program.structs.get(struct_name).cloned().unwrap_or_default();
        let fields: Vec<(String, Type)> = declared
            .iter()
            .map(|(name, ty)| (name.clone(), crate::quote::resolve_ty(ty, &self.program.enums)))
            .collect();
        let (items_ty, _) = self.field_of(iter_ty, "items");
        let items = self.field_infos(&items_ty, &fields)?;
        Ok(self.record(iter_ty, &[("items", &items), ("pos", &0u64.to_le_bytes())]))
    }

    /// `variants_of`: each variant's name and payload, a tuple variant's
    /// fields named `0`, `1`, ...
    fn variants_of(&mut self, operand: &Operand, iter_ty: &Type) -> Result<Vec<u8>, Error> {
        let handle = self.pointer(operand)?;
        let ty = self.type_of_handle(handle)?;
        let Type::Enum(enum_name, _) = &ty else {
            return self.fail(format!("variants_of expects an enum type, found `{}`", ty.name()));
        };
        let declared = self.program.enums.get(enum_name).cloned().unwrap_or_default();
        let (items_ty, _) = self.field_of(iter_ty, "items");
        let (data_ty, _) = self.field_of(&items_ty, "data");
        let info_ty = slice_elem(&data_ty);
        let (fields_ty, _) = self.field_of(&info_ty, "fields");
        let mut infos = Vec::with_capacity(declared.len());
        for (variant, payload) in &declared {
            let names = payload.names();
            let fields: Vec<(String, Type)> = payload
                .types()
                .into_iter()
                .enumerate()
                .map(|(index, ty)| {
                    let name = names.get(index).map_or_else(|| index.to_string(), ToString::to_string);
                    (name, crate::quote::resolve_ty(ty, &self.program.enums))
                })
                .collect();
            let named = [u8::from(!names.is_empty())];
            let name = self.new_string(variant.as_bytes())?;
            let fields = self.field_infos(&fields_ty, &fields)?;
            infos.push(self.record(&info_ty, &[("name", &name), ("fields", &fields), ("named", &named)]));
        }
        let items = self.new_vec(&items_ty, &infos)?;
        Ok(self.record(iter_ty, &[("items", &items), ("pos", &0u64.to_le_bytes())]))
    }

    /// The bytes of a `ty` struct with `fields` set and the rest zero.
    fn record(&self, ty: &Type, fields: &[(&str, &[u8])]) -> Vec<u8> {
        let mut bytes = vec![0u8; self.size_of(ty)];
        for (name, value) in fields {
            let (_, offset) = self.field_of(ty, name);
            bytes[offset as usize..offset as usize + value.len()].copy_from_slice(value);
        }
        bytes
    }

    /// A `vec_ty` holding `elements`, each already in its bytes.
    fn new_vec(&mut self, vec_ty: &Type, elements: &[Vec<u8>]) -> Result<Vec<u8>, Error> {
        let (data_ty, _) = self.field_of(vec_ty, "data");
        let size = element_size(&slice_elem(&data_ty), self.layouts);
        let data = self.memory.alloc(size as usize * elements.len(), false);
        for (index, element) in elements.iter().enumerate() {
            self.memory.write(data + index as u64 * size, element)?;
        }
        let len = (elements.len() as u64).to_le_bytes();
        let mut descriptor = data.to_le_bytes().to_vec();
        descriptor.extend_from_slice(&len);
        Ok(self.record(vec_ty, &[("data", &descriptor), ("len", &len), ("cap", &len)]))
    }

    /// A `Vec<FieldInfo>` (of type `vec_ty`) describing `fields`.
    fn field_infos(&mut self, vec_ty: &Type, fields: &[(String, Type)]) -> Result<Vec<u8>, Error> {
        let (data_ty, _) = self.field_of(vec_ty, "data");
        let info_ty = slice_elem(&data_ty);
        let mut infos = Vec::with_capacity(fields.len());
        for (name, ty) in fields {
            let name = self.new_string(name.as_bytes())?;
            let handle = self.type_handle(ty).to_le_bytes();
            infos.push(self.record(&info_ty, &[("name", &name), ("ty", &handle)]));
        }
        self.new_vec(vec_ty, &infos)
    }

    /// The `Code` values in a `Vec<Code>`'s bytes.
    fn codes_in(&self, vec_ty: &Type, bytes: &[u8]) -> Result<Vec<QuoteBody>, Error> {
        let (_, data_offset) = self.field_of(vec_ty, "data");
        let (_, len_offset) = self.field_of(vec_ty, "len");
        let word =
            |offset: u64| u64::from_le_bytes(bytes[offset as usize..offset as usize + 8].try_into().expect("a word"));
        let (data, len) = (word(data_offset), word(len_offset));
        let mut codes = Vec::with_capacity(len as usize);
        for index in 0..len {
            let handle = self.memory.read_u64(data + index * 8)?;
            codes.push(self.code(handle)?.clone());
        }
        Ok(codes)
    }

    fn code_join(&mut self, pieces: &Operand, separator: &Operand) -> Result<Vec<u8>, Error> {
        let (data_address, vec_ty) = match pieces {
            Operand::Copy(place) | Operand::Move(place) => self.place_address(place)?,
            Operand::Constant(_) => return self.fail("Code::join expects a `Vec<Code>`"),
        };
        let bytes = self.memory.read(data_address, self.size_of(&vec_ty))?;
        let codes = self.codes_in(&vec_ty, &bytes)?;
        let separator = String::from_utf8_lossy(&self.string(separator)?).into_owned();
        let joined = crate::quote::join(codes, &separator).map_err(Error::new)?;
        Ok(self.code_handle(joined).to_le_bytes().to_vec())
    }

    // ---------------------------------------------------------------
    // values in and out
    // ---------------------------------------------------------------

    fn encode(&mut self, ty: &Type, value: &ComptimeValue) -> Result<Vec<u8>, Error> {
        Ok(match value {
            ComptimeValue::Scalar(constant) => self.constant(constant)?,
            ComptimeValue::Type(inner) => self.type_handle(inner).to_le_bytes().to_vec(),
            ComptimeValue::Code(code) => self.code_handle(code.as_ref().clone()).to_le_bytes().to_vec(),
            _ => return Err(Error::new(format!("cannot pass a {} argument to compile-time code", ty.name()))),
        })
    }

    fn decode(&mut self, ty: &Type, bytes: &[u8]) -> Result<ComptimeValue, Error> {
        let embed =
            |what: &str| Error::new(format!("a compile-time value of type `{what}` cannot be embedded in the program"));
        Ok(match ty {
            Type::Unit => ComptimeValue::Scalar(Constant::Unit),
            Type::Int(width) => {
                let value = int_value(bytes, *width);
                ComptimeValue::Scalar(Constant::Int(value as i64, *width))
            }
            Type::Float(width) => ComptimeValue::Scalar(Constant::Float(float_value(bytes, *width).to_bits(), *width)),
            Type::Bool => ComptimeValue::Scalar(Constant::Bool(bytes[0] != 0)),
            Type::Char => ComptimeValue::Scalar(Constant::Char(
                char::from_u32(int_value(bytes, IntWidth::U32) as u32).ok_or_else(|| embed("char"))?,
            )),
            Type::String => ComptimeValue::Scalar(Constant::Str(
                String::from_utf8_lossy(&self.descriptor_bytes(bytes)?).into_owned(),
            )),
            Type::TypeValue(_) => {
                ComptimeValue::Type(self.type_of_handle(u64::from_le_bytes(bytes[..8].try_into().expect("a handle")))?)
            }
            Type::Code => ComptimeValue::Code(Box::new(
                self.code(u64::from_le_bytes(bytes[..8].try_into().expect("a handle")))?.clone(),
            )),
            Type::Slice(elem) => {
                let data = u64::from_le_bytes(bytes[..8].try_into().expect("a pointer"));
                let len = u64::from_le_bytes(bytes[8..16].try_into().expect("a length"));
                let size = element_size(elem, self.layouts);
                let mut items = Vec::with_capacity(len as usize);
                for index in 0..len {
                    let item = self.memory.read(data + index * size, self.size_of(elem))?;
                    items.push(self.decode(elem, &item)?);
                }
                ComptimeValue::Slice(ty.clone(), items)
            }
            Type::Tuple(items) => {
                let mut fields = Vec::with_capacity(items.len());
                for index in 0..items.len() {
                    let (field_ty, offset) = self.layouts.tuple_field(items, index);
                    let size = self.size_of(&field_ty);
                    fields.push(self.decode(&field_ty, &bytes[offset as usize..offset as usize + size])?);
                }
                ComptimeValue::Record(ty.clone(), fields)
            }
            Type::Array(args) => {
                let size = self.size_of(&args[0]);
                let mut items = Vec::new();
                for index in 0..elements(ty) as usize {
                    items.push(self.decode(&args[0], &bytes[index * size..(index + 1) * size])?);
                }
                ComptimeValue::Record(ty.clone(), items)
            }
            Type::Struct(name, _) if self.layouts.is_union(name) => {
                return self.fail(format!("the value of a `comptime` expression cannot hold the union `{name}`"));
            }
            Type::Struct(name, args) if self.layouts.has_struct(name) => {
                let mut fields = Vec::new();
                for (field_ty, offset) in self.layouts.struct_fields(name, args) {
                    let size = self.size_of(&field_ty);
                    fields.push(self.decode(&field_ty, &bytes[offset as usize..offset as usize + size])?);
                }
                ComptimeValue::Record(ty.clone(), fields)
            }
            Type::Enum(name, args) => {
                let width = self.layouts.enum_tag_width(ty);
                let tag = cast(&bytes[..width.bytes() as usize], &Type::Int(width), &Type::Int(IntWidth::I64));
                let tag = u64::from_le_bytes(tag.try_into().expect("a tag"));
                let names = self.layouts.enum_variant_names(name);
                let (_, layout) = self
                    .layouts
                    .enum_variants(name, args)
                    .into_iter()
                    .enumerate()
                    .find(|(_, (index, _))| *index == tag)
                    .ok_or_else(|| Error::new(format!("invalid `{name}` tag {tag}")))?;
                let variant = names
                    .into_iter()
                    .find(|variant| self.layouts.enum_variant_index(name, args, variant) == tag)
                    .ok_or_else(|| Error::new(format!("invalid `{name}` tag {tag}")))?;
                let mut fields = Vec::new();
                for (field_ty, offset) in layout.1 {
                    let size = self.size_of(&field_ty);
                    fields.push(self.decode(&field_ty, &bytes[offset as usize..offset as usize + size])?);
                }
                ComptimeValue::Variant(ty.clone(), variant, fields)
            }
            other => return Err(embed(&other.name())),
        })
    }
}

enum Flow {
    Goto(usize),
    /// The item is written; the block to go on at.
    Yield(usize),
    Return(Vec<u8>),
}

trait MinBytes {
    fn min_bytes(self, len: usize) -> IntWidth;
}

impl MinBytes for IntWidth {
    fn min_bytes(self, len: usize) -> IntWidth {
        match len {
            1 => IntWidth::U8,
            2 => IntWidth::U16,
            4 => IntWidth::U32,
            _ => IntWidth::U64,
        }
    }
}

fn cast(value: &[u8], source: &Type, target: &Type) -> Vec<u8> {
    let signed = |ty: &Type| matches!(ty, Type::Int(width) if width.is_signed());
    let width_of = |ty: &Type, len: usize| match ty {
        Type::Int(width) => *width,
        Type::Char => IntWidth::U32,
        Type::Bool => IntWidth::U8,
        _ => IntWidth::U64.min_bytes(len),
    };
    let target_bytes = |ty: &Type| match ty {
        Type::Int(width) => width.bytes(),
        Type::Char => 4,
        Type::Bool => 1,
        Type::Float(width) => width.bytes(),
        _ => 8,
    };
    match (source, target) {
        (Type::Float(from), Type::Float(to)) => {
            if from == to {
                value.to_vec()
            } else {
                float_bytes(float_value(value, *from), *to)
            }
        }
        (Type::Float(from), _) => {
            let wide = float_value(value, *from);
            let to = width_of(target, target_bytes(target) as usize);
            let (min, max) = to.range();
            let result = if wide.is_nan() {
                0
            } else if signed(target) {
                (wide.trunc() as i128).clamp(min, max)
            } else {
                (wide.trunc().max(0.0) as i128).clamp(min, max)
            };
            int_bytes(result, target_bytes(target))
        }
        (_, Type::Float(to)) => {
            let from = width_of(source, value.len());
            let int = int_value(value, from);
            match to {
                FloatWidth::F64 => (int as f64).to_le_bytes().to_vec(),
                FloatWidth::F32 => (int as f32).to_le_bytes().to_vec(),
                small => {
                    let bits = paco_runtime::float_from_int(int, small_code(*small).expect("small float"));
                    bits.to_le_bytes()[..small.bytes() as usize].to_vec()
                }
            }
        }
        _ => {
            let from = width_of(source, value.len());
            let int = if signed(source) {
                int_value(value, from)
            } else {
                int_value(value, IntWidth::U64.min_bytes(value.len()))
            };
            int_bytes(int, target_bytes(target))
        }
    }
}
