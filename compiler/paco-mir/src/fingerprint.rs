//! What the code of a body depends on, for a cache of that code (#645).
//!
//! A [`Fingerprint`] hashes everything a backend reads from a body, and
//! collects the types and the functions the body names, whose own hashes a
//! key needs too. Each match here is exhaustive, so that a new kind of MIR
//! doesn't compile until its content is hashed.
//!
//! Nothing here uses `#[derive(Hash)]`: a [`Type`] can hold the number of an
//! interned expression, which means something else in another process.

use std::collections::{BTreeSet, HashMap};

use paco_span::{Definition, Span};
use paco_types::{Dim, Type};
use twox_hash::xxhash3_128::Hasher;

use crate::{
    BasicBlock, Body, CallTarget, Constant, Local, LocalDecl, Operand, Place, Profile, Rvalue, Statement, Terminator,
};

/// The places a body refers to, each once, in the order they appear. The code
/// of a body has the number of a place and never the place, so it stays the
/// same when the body moves or is formatted.
#[derive(Default)]
pub struct Positions {
    spans: Vec<Span>,
    numbers: HashMap<(Definition, usize), u32>,
}

impl Positions {
    pub fn of(body: &Body) -> Self {
        let mut positions = Self::default();
        positions.number(body.span);
        for (block, data) in body.blocks.iter().enumerate() {
            for statement in 0..data.statements.len() {
                positions.number(body.statement_span(block, statement));
            }
            positions.number(body.terminator_span(block));
        }
        positions
    }

    /// The number of the place where `span` starts, a new one the first time.
    pub fn number(&mut self, span: Span) -> u32 {
        let next = self.spans.len() as u32;
        let number = *self.numbers.entry((span.anchor(), span.start())).or_insert(next);
        if number == next {
            self.spans.push(span);
        }
        number
    }

    pub fn spans(&self) -> &[Span] {
        &self.spans
    }
}

/// A 128-bit hash of content, and the types and functions seen on the way.
#[derive(Default)]
pub struct Fingerprint {
    hasher: Hasher,
    seen: HashMap<Type, u64>,
    types: Vec<Type>,
    functions: BTreeSet<String>,
}

impl Fingerprint {
    pub fn new() -> Self {
        Self::default()
    }

    /// Each type the hashed content names, in the order of appearance.
    pub fn types(&self) -> &[Type] {
        &self.types
    }

    /// Each function the hashed bodies name: called, or whose address is taken.
    pub fn functions(&self) -> &BTreeSet<String> {
        &self.functions
    }

    pub fn finish(&self) -> u128 {
        self.hasher.finish_128()
    }

    pub fn number(&mut self, value: u64) {
        self.hasher.write(&value.to_le_bytes());
    }

    pub fn text(&mut self, text: &str) {
        self.number(text.len() as u64);
        self.hasher.write(text.as_bytes());
    }

    fn list<T>(&mut self, items: &[T], mut each: impl FnMut(&mut Self, &T)) {
        self.number(items.len() as u64);
        for item in items {
            each(self, item);
        }
    }

    /// Hashes `ty`, in full the first time and by its number afterwards.
    pub fn ty(&mut self, ty: &Type) {
        if let Some(number) = self.seen.get(ty) {
            return self.number(*number);
        }
        let number = self.types.len() as u64;
        self.number(number);
        self.content(ty);
        self.seen.insert(ty.clone(), number);
        self.types.push(ty.clone());
    }

    fn content(&mut self, ty: &Type) {
        let nested = |this: &mut Self, items: &[Type]| this.list(items, Self::content);
        match ty {
            Type::Int(width) => {
                self.number(0);
                self.text(width.name());
            }
            Type::Float(width) => {
                self.number(1);
                self.text(width.name());
            }
            Type::Bool => self.number(2),
            Type::String => self.number(3),
            Type::Char => self.number(4),
            Type::Unit => self.number(5),
            Type::Never => self.number(6),
            Type::Struct(name, args) => {
                self.number(7);
                self.text(name);
                nested(self, args);
            }
            Type::Enum(name, args) => {
                self.number(8);
                self.text(name);
                nested(self, args);
            }
            Type::Borrow { mutable, ty } => {
                self.number(9);
                self.number(u64::from(*mutable));
                self.content(ty);
            }
            Type::RawPointer { mutable, ty } => {
                self.number(10);
                self.number(u64::from(*mutable));
                self.content(ty);
            }
            Type::Dyn(name) => {
                self.number(11);
                self.text(name);
            }
            Type::Slice(ty) => {
                self.number(12);
                self.content(ty);
            }
            Type::Tuple(items) => {
                self.number(13);
                nested(self, items);
            }
            Type::Array(args) => {
                self.number(14);
                nested(self, args);
            }
            Type::Fn(params, ret, abi, is_unsafe, is_move) => {
                self.number(15);
                nested(self, params);
                self.content(ret);
                self.number(u64::from(abi.is_some()));
                self.text(abi.as_deref().unwrap_or_default());
                self.number(u64::from(*is_unsafe));
                self.number(u64::from(*is_move));
            }
            Type::Generic(name) => {
                self.number(16);
                self.text(name);
            }
            Type::TypeValue(ty) => {
                self.number(17);
                self.content(ty);
            }
            Type::Code => self.number(18),
            Type::Dim(Dim::Dyn) => self.number(19),
            Type::Dim(Dim::Const(expr)) => {
                self.number(20);
                self.text(&expr.normal_form());
            }
            Type::Pack(items) => {
                self.number(21);
                nested(self, items);
            }
            Type::Spread(name) => {
                self.number(22);
                self.text(name);
            }
            Type::Unknown => self.number(23),
            Type::Error => self.number(24),
        }
    }

    /// What a caller of `body` depends on.
    pub fn signature(&mut self, body: &Body) {
        self.list(&body.locals[..body.param_count], |this, local| this.ty(&local.ty));
        self.ty(&body.return_ty);
        self.number(u64::from(body.extern_c));
    }

    /// Everything of `body` that its code depends on. `located` says whether
    /// a place is known, for code to refer to it.
    pub fn body(&mut self, body: &Body, located: impl Fn(Span) -> bool) {
        let mut positions = Positions::of(body);
        self.list(positions.spans(), |this, span| this.number(u64::from(located(*span))));
        let Body {
            locals,
            blocks,
            profile,
            param_count,
            return_ty,
            extern_c,
            span: _,
            generator_params,
            // Only the gradient reads it, and what it makes is code.
            signature: _,
            // Through `statement_span` and `terminator_span`.
            spans: _,
        } = body;
        self.list(locals, |this, LocalDecl { name: _, ty, mutable }| {
            this.ty(ty);
            this.number(u64::from(*mutable));
        });
        self.number(match profile {
            Profile::Debug => 0,
            Profile::Release => 1,
        });
        self.number(*param_count as u64);
        self.ty(return_ty);
        self.number(u64::from(*extern_c));
        self.number(generator_params.map_or(0, |params| params as u64 + 1));
        self.number(blocks.len() as u64);
        for (block, BasicBlock { statements, terminator }) in blocks.iter().enumerate() {
            self.number(statements.len() as u64);
            for (index, statement) in statements.iter().enumerate() {
                self.number(u64::from(positions.number(body.statement_span(block, index))));
                self.statement(statement);
            }
            self.number(u64::from(positions.number(body.terminator_span(block))));
            self.terminator(terminator);
        }
    }

    fn function(&mut self, name: &str) {
        self.text(name);
        if !self.functions.contains(name) {
            self.functions.insert(name.to_string());
        }
    }

    fn local(&mut self, Local(local): Local) {
        self.number(u64::from(local));
    }

    fn statement(&mut self, statement: &Statement) {
        match statement {
            Statement::Assign(place, rvalue) => {
                self.number(0);
                self.place(place);
                self.rvalue(rvalue);
            }
            Statement::Store { address, value, ty } => {
                self.number(1);
                self.operand(address);
                self.operand(value);
                self.ty(ty);
            }
            Statement::FreeBox { address, ty } => {
                self.number(2);
                self.operand(address);
                self.ty(ty);
            }
            Statement::Drop(place) => {
                self.number(3);
                self.place(place);
            }
            Statement::Forget(place) => {
                self.number(4);
                self.place(place);
            }
            Statement::StorageDead(local) => {
                self.number(5);
                self.local(*local);
            }
        }
    }

    fn terminator(&mut self, terminator: &Terminator) {
        match terminator {
            Terminator::Goto(target) => {
                self.number(0);
                self.number(u64::from(target.0));
            }
            Terminator::SwitchInt { discriminant, targets, otherwise } => {
                self.number(1);
                self.operand(discriminant);
                self.list(targets, |this, (value, target)| {
                    this.hasher.write(&value.to_le_bytes());
                    this.number(u64::from(target.0));
                });
                self.number(u64::from(otherwise.0));
            }
            Terminator::Call { target: CallTarget(name), args, destination, resume } => {
                self.number(2);
                self.function(name);
                self.list(args, Self::operand);
                self.list(destination.as_slice(), Self::place);
                self.number(u64::from(resume.0));
            }
            Terminator::CallIndirect { callee, args, destination, resume, c_signature } => {
                self.number(3);
                self.operand(callee);
                self.list(args, Self::operand);
                self.list(destination.as_slice(), Self::place);
                self.number(u64::from(resume.0));
                self.list(c_signature.as_slice(), |this, signature| {
                    let (params, ret) = signature.as_ref();
                    this.list(params, Self::ty);
                    this.ty(ret);
                });
            }
            Terminator::Return(value) => {
                self.number(4);
                self.operand(value);
            }
            Terminator::Yield { value, resume } => {
                self.number(5);
                self.operand(value);
                self.number(u64::from(resume.0));
            }
            Terminator::Unreachable => self.number(6),
        }
    }

    fn rvalue(&mut self, rvalue: &Rvalue) {
        match rvalue {
            Rvalue::Use(operand) => {
                self.number(0);
                self.operand(operand);
            }
            Rvalue::Clone(place) => {
                self.number(1);
                self.place(place);
            }
            Rvalue::Math(op, args) => {
                self.number(2);
                self.number(*op as u64);
                self.list(args, Self::operand);
            }
            Rvalue::BinaryOp(op, left, right) => {
                self.number(3);
                self.number(*op as u64);
                self.operand(left);
                self.operand(right);
            }
            Rvalue::UnaryOp(op, operand) => {
                self.number(4);
                self.number(*op as u64);
                self.operand(operand);
            }
            Rvalue::Ref { mutable, place } => {
                self.number(5);
                self.number(u64::from(*mutable));
                self.place(place);
            }
            Rvalue::Aggregate { ty, variant, fields } => {
                self.number(6);
                self.ty(ty);
                self.list(variant.as_slice(), |this, name| this.text(name));
                self.list(fields, Self::operand);
            }
            Rvalue::Discriminant(place) => {
                self.number(7);
                self.place(place);
            }
            Rvalue::SliceLen(place) => {
                self.number(8);
                self.place(place);
            }
            Rvalue::Subslice { place, start, end } => {
                self.number(9);
                self.place(place);
                self.operand(start);
                self.operand(end);
            }
            Rvalue::Cast { operand, target } => {
                self.number(10);
                self.operand(operand);
                self.ty(target);
            }
            Rvalue::Load { address, ty } => {
                self.number(11);
                self.operand(address);
                self.ty(ty);
            }
            Rvalue::RawAlloc { size, align, offset } => {
                self.number(12);
                self.number(*size);
                self.number(*align);
                self.number(*offset);
            }
            Rvalue::FuncAddr(name) => {
                self.number(13);
                self.function(name);
            }
            Rvalue::Vtable { ty, methods } => {
                self.number(14);
                self.ty(ty);
                self.list(methods, |this, name| this.function(name));
            }
            Rvalue::StaticEnv(name) => {
                self.number(15);
                self.function(name);
            }
            Rvalue::Generator { resume, args } => {
                self.number(16);
                self.function(resume);
                self.list(args, Self::operand);
            }
            Rvalue::DropGlue(ty) => {
                self.number(17);
                self.ty(ty);
            }
            // Only compile-time code has one, and no backend reads it.
            Rvalue::Quote { template: _, splices } => {
                self.number(18);
                self.list(splices, |this, (_, operand)| this.operand(operand));
            }
        }
    }

    fn operand(&mut self, operand: &Operand) {
        match operand {
            Operand::Copy(place) => {
                self.number(0);
                self.place(place);
            }
            Operand::Move(place) => {
                self.number(1);
                self.place(place);
            }
            Operand::Constant(constant) => {
                self.number(2);
                self.constant(constant);
            }
        }
    }

    fn constant(&mut self, constant: &Constant) {
        match constant {
            Constant::Int(value, width) => {
                self.number(0);
                self.number(*value as u64);
                self.text(width.name());
            }
            Constant::Float(bits, width) => {
                self.number(1);
                self.number(*bits);
                self.text(width.name());
            }
            Constant::Bool(value) => {
                self.number(2);
                self.number(u64::from(*value));
            }
            Constant::Char(value) => {
                self.number(3);
                self.number(u64::from(u32::from(*value)));
            }
            Constant::Str(text) => {
                self.number(4);
                self.text(text);
            }
            Constant::Unit => self.number(5),
            Constant::Type(ty) => {
                self.number(6);
                self.ty(ty);
            }
        }
    }

    fn place(&mut self, place: &Place) {
        match place {
            Place::Local(local) => {
                self.number(0);
                self.local(*local);
            }
            Place::Field { base, field } => {
                self.number(1);
                self.place(base);
                self.text(field);
            }
            Place::VariantField { base, variant, index } => {
                self.number(2);
                self.place(base);
                self.text(variant);
                self.number(*index as u64);
            }
            Place::Index { base, index } => {
                self.number(3);
                self.place(base);
                self.operand(index);
            }
            Place::Deref { address, ty } => {
                self.number(4);
                self.operand(address);
                self.ty(ty);
            }
        }
    }
}

/// Names each outlined function after the function it was outlined from and
/// its order there, instead of after how many the whole program outlined
/// before it, so an edit renames none of the other functions'.
///
/// `bodies` has each function before the ones outlined from it.
pub fn name_outlined(bodies: &mut [(String, Body)]) {
    let mut names = HashMap::new();
    let mut owner = "";
    let mut order = 0u64;
    for (name, _) in bodies.iter() {
        let Some((kind, id, rest)) = outlined_name(name) else {
            (owner, order) = (name, 0);
            continue;
        };
        let mut hash = Fingerprint::new();
        hash.text(owner);
        hash.number(order);
        order += 1;
        debug_assert!(id.bytes().all(|byte| byte.is_ascii_digit()));
        names.insert(name.clone(), format!("__paco_{kind}_thunk_{:016x}{rest}", hash.finish() as u64));
    }
    if names.is_empty() {
        return;
    }
    let rename = |name: &mut String| {
        if let Some(new) = names.get(name) {
            new.clone_into(name);
        }
    };
    for (name, body) in bodies {
        rename(name);
        for block in &mut body.blocks {
            for statement in &mut block.statements {
                match statement {
                    Statement::Assign(_, Rvalue::FuncAddr(name) | Rvalue::StaticEnv(name)) => rename(name),
                    Statement::Assign(_, Rvalue::Generator { resume, .. }) => rename(resume),
                    Statement::Assign(_, Rvalue::Vtable { methods, .. }) => methods.iter_mut().for_each(rename),
                    _ => {}
                }
            }
            if let Terminator::Call { target, .. } = &mut block.terminator {
                rename(&mut target.0);
            }
        }
    }
}

/// The parts of the name `lower` gives an outlined function: its kind, its
/// number, and what follows.
fn outlined_name(name: &str) -> Option<(&str, &str, &str)> {
    let (kind, rest) = name.strip_prefix("__paco_")?.split_once("_thunk_")?;
    let end = rest.find(|character: char| !character.is_ascii_digit()).unwrap_or(rest.len());
    (!kind.contains('_') && end > 0).then(|| (kind, &rest[..end], &rest[end..]))
}
