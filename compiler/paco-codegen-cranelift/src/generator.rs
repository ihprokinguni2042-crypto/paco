//! Code for a suspended `iter fn` ([`paco_mir::generator`]).

use cranelift_codegen::ir::{Block, InstBuilder, Value, types};
use cranelift_frontend::{FunctionBuilder, Switch};
use cranelift_module::Module;

use paco_mir::generator::{FINISHED, GeneratorFrame, RESUME_OFFSET, RESUME_PARAMS, STATE_OFFSET};
use paco_mir::{BasicBlockId, Local, Operand, Place};

use crate::{
    Ctx, LocalStorage, MEMORY, Memory, block_index, clif_type, compile_owned_operand, drop_local_if_owned, operand_ty,
    read_place, store_field, zeroed_block,
};

/// The block of the generator whose resume function is being compiled.
#[derive(Clone, Copy)]
pub(crate) struct Suspended<'a> {
    pub(crate) frame: &'a GeneratorFrame,
    pub(crate) block: Value,
}

impl Suspended<'_> {
    pub(crate) fn at(self, offset: Option<u64>) -> Option<Memory> {
        offset.map(|offset| Memory::At(self.block, offset as i32))
    }

    fn set_state(self, builder: &mut FunctionBuilder, state: i64) {
        let state = builder.ins().iconst(types::I64, state);
        builder.ins().store(MEMORY, state, self.block, STATE_OFFSET);
    }
}

/// The start of a resume function, in its entry block: goes on from where the
/// body stopped, or drops what it holds when there is no place for an item.
pub(crate) fn enter(builder: &mut FunctionBuilder, generator: Suspended<'_>, blocks: &[Block], cx: &Ctx) {
    let params = builder.block_params(builder.current_block().expect("the entry block")).to_vec();
    for (local, value) in params.iter().enumerate() {
        let LocalStorage::Register(variable) = cx.locals[local] else { unreachable!("nothing borrows `$item`") };
        builder.def_var(variable, *value);
    }
    let frame = generator.frame;
    for (flag, kept) in cx.flags.iter().zip(&frame.flags) {
        if let (Some(flag), None) = (flag, kept) {
            flag.set(builder, false);
        }
    }
    let state = builder.ins().load(types::I64, MEMORY, generator.block, STATE_OFFSET);
    generator.set_state(builder, FINISHED);
    let [resume, cancel, finished] = [(); 3].map(|()| builder.create_block());
    builder.ins().brif(params[1], resume, &[], cancel, &[]);

    builder.switch_to_block(cancel);
    for local in (0..frame.flags.len()).rev().filter(|local| frame.flags[*local].is_some()) {
        drop_local_if_owned(builder, Local(local as u32), cx, true);
    }
    builder.ins().jump(finished, &[]);

    builder.switch_to_block(resume);
    let mut switch = Switch::new();
    switch.set_entry(0, blocks[0]);
    for point in &frame.resume_points {
        switch.set_entry(frame.state_of(*point) as u128, blocks[block_index(*point)]);
    }
    switch.emit(builder, state, finished);

    builder.switch_to_block(finished);
    let no_item = builder.ins().iconst(types::I8, 0);
    builder.ins().return_(&[no_item]);
}

pub(crate) fn compile_yield(builder: &mut FunctionBuilder, value: &Operand, resume: BasicBlockId, cx: &Ctx) {
    let generator = cx.generator.expect("`yield` is only in a resume function");
    let ty = operand_ty(value, cx);
    if clif_type(&ty).is_some() {
        let value = compile_owned_operand(builder, value, cx);
        let item = read_place(builder, &Place::Local(Local(1)), cx);
        store_field(builder, value, &ty, item, 0, cx);
    }
    generator.set_state(builder, generator.frame.state_of(resume));
    let has_item = builder.ins().iconst(types::I8, 1);
    builder.ins().return_(&[has_item]);
}

/// Allocates a generator that owns `args`, and gives its address.
pub(crate) fn compile_new<M: Module>(
    module: &mut M,
    builder: &mut FunctionBuilder,
    resume: Value,
    frame: &GeneratorFrame,
    args: &[Operand],
    cx: &Ctx,
) -> Value {
    let one = builder.ins().iconst(types::I64, 1);
    let block = zeroed_block(module, builder, one, frame.size, frame.align, 0);
    builder.ins().store(MEMORY, resume, block, RESUME_OFFSET);
    for (index, arg) in args.iter().enumerate() {
        let local = RESUME_PARAMS + index;
        let Some(offset) = frame.locals[local] else { continue };
        let ty = operand_ty(arg, cx);
        let value = compile_owned_operand(builder, arg, cx);
        store_field(builder, value, &ty, block, offset as i32, cx);
        if let Some(flag) = frame.flags[local] {
            let owned = builder.ins().iconst(types::I8, 1);
            builder.ins().store(MEMORY, owned, block, flag as i32);
        }
    }
    block
}
