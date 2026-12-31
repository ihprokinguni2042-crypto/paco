//! Structs crossing the C boundary by value, as `paco_mir::classify_signature`
//! says each one travels. Everywhere else in this crate a struct is the
//! address of its storage.

use std::collections::HashMap;

use cranelift_codegen::ir::{AbiParam, ArgumentPurpose, FuncRef, InstBuilder, SigRef, Signature, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use paco_mir::{AbiReg, Body, CAbi, PassMode, Place, SigAbi, TypeLayouts};
use paco_types::Type;

use crate::{Ctx, MEMORY, allocate_stack_slot, clif_type, memory, place_ty, write_place};

/// The convention C uses on the target `module` is for.
pub(crate) fn convention<M: Module>(module: &M) -> CAbi {
    CAbi::of(&module.isa().triple().to_string())
}

/// The functions of `bodies` and `externs` that pass a struct to C, or take
/// one from it, by value.
pub(crate) fn signatures<'b, M: Module>(
    module: &M,
    bodies: impl Iterator<Item = (&'b str, &'b Body)>,
    externs: &[&crate::Extern],
    layouts: &TypeLayouts<'_>,
) -> HashMap<String, SigAbi> {
    let abi = convention(module);
    let exported = bodies.filter(|(_, body)| body.extern_c).filter_map(|(name, body)| {
        let params: Vec<Type> = body.locals[..body.param_count].iter().map(|local| local.ty.clone()).collect();
        Some((name.to_string(), paco_mir::struct_signature(&params, &body.return_ty, layouts, abi)?))
    });
    let imported = externs
        .iter()
        .filter_map(|(name, params, ret)| Some((name.clone(), paco_mir::struct_signature(params, ret, layouts, abi)?)));
    imported.chain(exported).collect()
}

fn clif_reg(reg: AbiReg) -> types::Type {
    match reg {
        AbiReg::Int => types::I64,
        AbiReg::F32 => types::F32,
        AbiReg::F64 => types::F64,
    }
}

fn is_struct(ty: &Type) -> bool {
    matches!(ty, Type::Struct(..))
}

/// Fills `sig` with the parameters and results `abi` asks for.
pub(crate) fn declare(sig: &mut Signature, abi: &SigAbi, params: &[Type], ret: &Type) {
    match &abi.ret {
        PassMode::Indirect { .. } => {
            sig.params.push(AbiParam::special(types::I64, ArgumentPurpose::StructReturn));
        }
        PassMode::Direct(pieces) if is_struct(ret) => {
            sig.returns.extend(pieces.iter().map(|piece| AbiParam::new(clif_reg(*piece))));
        }
        _ => sig.returns.extend(clif_type(ret).map(AbiParam::new)),
    }
    for (mode, ty) in abi.params.iter().zip(params) {
        if !is_struct(ty) {
            sig.params.extend(clif_type(ty).map(AbiParam::new));
        } else if let Some((skipped, pieces)) = mode.pieces() {
            let regs = std::iter::repeat_n(pieces[0], skipped).chain(pieces.iter().copied());
            sig.params.extend(regs.map(|piece| AbiParam::new(clif_reg(piece))));
        } else if let PassMode::Stack { size, .. } = mode {
            sig.params.push(AbiParam::special(types::I64, ArgumentPurpose::StructArgument(*size as u32)));
        } else {
            sig.params.push(AbiParam::new(types::I64));
        }
    }
}

/// The pieces stored one after the other at `address`.
fn load_pieces(builder: &mut FunctionBuilder, pieces: &[AbiReg], address: Value) -> Vec<Value> {
    let mut offset = 0;
    pieces
        .iter()
        .map(|piece| {
            let value = builder.ins().load(clif_reg(*piece), MEMORY, address, offset);
            offset += piece.size() as i32;
            value
        })
        .collect()
}

/// Storage holding `values`, the pieces a struct arrived in.
fn store_pieces(builder: &mut FunctionBuilder, mode: &PassMode, values: &[Value]) -> Value {
    let address = allocate_stack_slot(builder, mode.pieces_size(), 8);
    let mut offset = 0;
    for value in values {
        builder.ins().store(MEMORY, *value, address, offset);
        offset += builder.func.dfg.value_type(*value).bytes() as i32;
    }
    address
}

/// Turns the values a function was entered with into one value per
/// parameter. The first result is where the function builds the struct it
/// returns, if it returns one.
pub(crate) fn receive(
    builder: &mut FunctionBuilder,
    abi: &SigAbi,
    values: &[Value],
    body: &Body,
) -> (Option<Value>, Vec<Value>) {
    let mut values = values.iter().copied();
    let returned = match &abi.ret {
        PassMode::Indirect { .. } => values.next(),
        mode if is_struct(&body.return_ty) => Some(allocate_stack_slot(builder, mode.pieces_size(), 8)),
        _ => None,
    };
    let mut params = Vec::with_capacity(abi.params.len());
    for (mode, local) in abi.params.iter().zip(&body.locals) {
        let value = match mode.pieces() {
            _ if clif_type(&local.ty).is_none() => None,
            Some((skipped, pieces)) if is_struct(&local.ty) => {
                let received: Vec<Value> = values.by_ref().skip(skipped).take(pieces.len()).collect();
                Some(store_pieces(builder, mode, &received))
            }
            _ => values.next(),
        };
        params.extend(value);
    }
    (returned, params)
}

/// The values that return the struct stored at `address`.
pub(crate) fn returned(builder: &mut FunctionBuilder, mode: &PassMode, address: Value) -> Vec<Value> {
    mode.pieces().map_or_else(Vec::new, |(_, pieces)| load_pieces(builder, pieces, address))
}

pub(crate) enum Callee {
    Function(FuncRef),
    Pointer(SigRef, Value),
}

/// Calls `callee`, whose arguments have the given types and values, and
/// writes what it returns to `destination`.
pub(crate) fn call(
    builder: &mut FunctionBuilder,
    callee: Callee,
    abi: &SigAbi,
    (types, values): (&[Type], &[Value]),
    destination: Option<&Place>,
    cx: &Ctx,
) {
    let result_ty = destination.map(|place| place_ty(place, cx));
    let result_struct = result_ty.as_ref().filter(|ty| is_struct(ty));
    let mut passed = Vec::new();
    let mut result_address = None;
    if let PassMode::Indirect { .. } = &abi.ret {
        let ty = result_struct.expect("only a struct is returned through a pointer");
        let (size, align) = cx.layouts.size_align(ty);
        let address = allocate_stack_slot(builder, size, align);
        result_address = Some(address);
        passed.push(address);
    }
    for ((ty, value), mode) in types.iter().zip(values).zip(&abi.params) {
        if !is_struct(ty) {
            passed.push(*value);
            continue;
        }
        let size = cx.layouts.size_of(ty);
        let room = match mode {
            PassMode::Stack { size: room, .. } => *room,
            _ => mode.pieces_size(),
        };
        let copy = allocate_stack_slot(builder, size.max(room), 8);
        memory::copy(builder, cx.config, *value, copy, 0, size);
        match mode.pieces() {
            Some((skipped, pieces)) => {
                for _ in 0..skipped {
                    passed.push(match pieces[0] {
                        AbiReg::Int => builder.ins().iconst(types::I64, 0),
                        AbiReg::F32 => builder.ins().f32const(0.0),
                        AbiReg::F64 => builder.ins().f64const(0.0),
                    });
                }
                passed.extend(load_pieces(builder, pieces, copy));
            }
            None => passed.push(copy),
        }
    }
    let call = match callee {
        Callee::Function(function) => builder.ins().call(function, &passed),
        Callee::Pointer(signature, pointer) => builder.ins().call_indirect(signature, pointer, &passed),
    };
    let results = builder.inst_results(call).to_vec();
    cx.panics.check_unwinding(builder);
    let Some(place) = destination else { return };
    let value = match result_address {
        Some(address) => address,
        None if result_struct.is_some() => store_pieces(builder, &abi.ret, &results),
        None => results[0],
    };
    write_place(builder, place, value, cx);
}
