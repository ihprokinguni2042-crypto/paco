//! Takes out the checks for a panic that can't find one.
//!
//! After a call, the code asks whether the running task unwinds
//! ([`Generator::check_unwinding`](crate::codegen::Generator)). Only a call that
//! the task itself makes can start that, so the question is needed after a call
//! that can, and after no other. This looks at the code of the whole program
//! before LLVM optimizes it, where every call is there to be seen: the ones of
//! the source, and the ones of drops, of operators and of what the backend adds.

use std::collections::{HashMap, HashSet};

use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::module::Module;
use inkwell::values::{CallSiteValue, FunctionValue, InstructionOpcode, Operand};

/// The functions of the runtime that neither panic, nor let the task wait, nor
/// run code of the program. Any other function without a body can unwind.
const QUIET: [&str; 22] = [
    "paco_alloc",
    "paco_calloc",
    "paco_calloc_aligned",
    "paco_float_from_f64",
    "paco_float_from_int",
    "paco_float_to_f64",
    "paco_free",
    "paco_math_cos",
    "paco_math_exp",
    "paco_math_fmod",
    "paco_math_fmodf",
    "paco_math_ln",
    "paco_math_powf",
    "paco_math_sin",
    "paco_math_tanh",
    "paco_realloc",
    "paco_rt_cleanup_begin",
    "paco_rt_cleanup_end",
    "paco_rt_unwinding",
    "paco_string_cmp",
    "paco_string_concat",
    "paco_string_eq",
];

/// The blocks that end with a check, and where each goes on when nothing unwinds.
pub(crate) type Checks<'ctx> = HashMap<BasicBlock<'ctx>, BasicBlock<'ctx>>;

/// A block that runs while nothing unwinds.
struct Block<'ctx> {
    block: BasicBlock<'ctx>,
    /// What it calls, with `None` for a function that is only known when it runs.
    calls: Vec<Option<FunctionValue<'ctx>>>,
    next: Vec<usize>,
}

/// The blocks of `function` that run while nothing unwinds, the first one first.
fn blocks<'ctx>(function: FunctionValue<'ctx>, checks: &Checks<'ctx>) -> Vec<Block<'ctx>> {
    let mut found: Vec<_> = function.get_first_basic_block().into_iter().collect();
    let mut places: HashMap<_, _> = found.iter().map(|block| (*block, 0)).collect();
    let mut blocks = Vec::new();
    while let Some(&block) = found.get(blocks.len()) {
        let calls = block
            .get_instructions()
            .filter(|instruction| instruction.get_opcode() == InstructionOpcode::Call)
            .map(|call| CallSiteValue::try_from(call).ok().and_then(CallSiteValue::get_called_fn_value))
            .collect();
        let next = match checks.get(&block) {
            Some(resume) => vec![*resume],
            None => block
                .get_terminator()
                .into_iter()
                .flat_map(|last| last.get_operands())
                .filter_map(|operand| operand.and_then(Operand::block))
                .collect(),
        };
        let next = next.into_iter().map(|next| {
            *places.entry(next).or_insert_with(|| {
                found.push(next);
                found.len() - 1
            })
        });
        blocks.push(Block { block, calls, next: next.collect() });
    }
    blocks
}

/// Takes out of `module` each of `checks` that no call before it can need.
pub(crate) fn remove_checks<'ctx>(module: &Module<'ctx>, builder: &Builder<'ctx>, checks: &Checks<'ctx>) {
    let mut bodies = Vec::new();
    let mut unwinds = HashSet::new();
    let mut pending = Vec::new();
    let mut callers: HashMap<_, Vec<_>> = HashMap::new();
    for function in module.get_functions() {
        let name = function.get_name().to_string_lossy();
        let blocks = blocks(function, checks);
        let starts = if blocks.is_empty() {
            !name.starts_with("llvm.") && !QUIET.contains(&name.as_ref())
        } else {
            blocks.iter().any(|block| block.calls.contains(&None))
        };
        if starts && unwinds.insert(function) {
            pending.push(function);
        }
        for callee in blocks.iter().flat_map(|block| &block.calls).flatten() {
            callers.entry(*callee).or_default().push(function);
        }
        bodies.push(blocks);
    }
    while let Some(function) = pending.pop() {
        for caller in callers.remove(&function).into_iter().flatten() {
            if unwinds.insert(caller) {
                pending.push(caller);
            }
        }
    }

    builder.unset_current_debug_location();
    for blocks in bodies {
        let calls_one: Vec<_> = blocks
            .iter()
            .map(|block| block.calls.iter().any(|callee| callee.is_none_or(|callee| unwinds.contains(&callee))))
            .collect();
        // Whether such a call can be between the last check and the end of each block.
        let mut needed = vec![false; blocks.len()];
        let mut pending: Vec<_> = (0..blocks.len()).filter(|index| calls_one[*index]).collect();
        while let Some(index) = pending.pop() {
            if std::mem::replace(&mut needed[index], true) || checks.contains_key(&blocks[index].block) {
                continue;
            }
            pending.extend(blocks[index].next.iter().filter(|next| !needed[**next]));
        }
        for (Block { block, .. }, _) in blocks.iter().zip(needed).filter(|(_, needed)| !needed) {
            let Some(resume) = checks.get(block) else { continue };
            // The branch, the comparison and the read of the count.
            for _ in 0..3 {
                block.get_last_instruction().expect("a check has three instructions").erase_from_basic_block();
            }
            builder.position_at_end(*block);
            builder.build_unconditional_branch(*resume).expect("br");
        }
    }
}
