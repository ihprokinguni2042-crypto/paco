//! Paco's backend-independent mid-level IR (MIR).

pub mod arrays;
pub mod autodiff;
pub mod backend;
pub mod body;
mod c_abi;
pub mod comptime;
pub mod dims;
mod exits;
pub mod fingerprint;
mod forward;
pub mod generator;
pub mod glue;
pub mod impls;
pub mod layout;
pub mod lower;
pub mod packed;
pub mod placement;
pub mod type_layout;
mod uses;
pub mod views;

pub use backend::{
    Backend, ENTRY_RETURNS_VALUE_SYMBOL, ENTRY_SYMBOL, LOCATION_SIZE, LocationTable, ObjectFile, PANIC_MESSAGES,
    RUNTIME_INTRINSICS, SourceLocator, Target,
};
pub use body::{
    BasicBlock, BasicBlockId, BinOp, BlockSpans, Body, CallTarget, Constant, Local, LocalDecl, MathOp, Operand, Place,
    Profile, QuoteTemplate, Rvalue, Signature, Statement, Terminator, UnOp,
};
pub use c_abi::{AbiReg, CAbi, PassMode, SigAbi, classify_signature, lower_c_abi, struct_signature};
pub use comptime::{ComptimeKey, ComptimeValue, splice_sites};
pub use exits::share_exits;
pub use fingerprint::{Fingerprint, Positions, name_outlined};
pub use forward::forward_moves;
pub use impls::ImplTable;
pub use layout::{ALLOCATOR_ALIGN, FieldLayout, Layout, is_view, scalar_layout, struct_layout};
pub use lower::{
    BOX_NEW, ComptimeSite, DEFAULT_MAX_INSTANTIATIONS_PER_METHOD, GRAD_PREFIX, InstantiationRegistry, PANIC_SYMBOL,
    TypeRegistry, const_symbol, is_comptime_only, is_primitive_type_name, lower_const_body, lower_function,
    lower_function_with_substitutions, lower_instance, mangled_name, module_constants, program_symbols,
};
pub use type_layout::TypeLayouts;
