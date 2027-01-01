//! LLVM optimizing codegen backend: lowers `paco-mir::Body` to LLVM IR,
//! optimizes it with LLVM's standard pipeline and emits an object file.

#[cfg(feature = "llvm")]
mod c_struct;
#[cfg(feature = "llvm")]
mod codegen;
#[cfg(feature = "llvm")]
mod generator;
#[cfg(feature = "llvm")]
mod glue;
#[cfg(feature = "llvm")]
mod unwind;

#[cfg(feature = "llvm")]
pub use codegen::LlvmBackend;

pub const CRATE_NAME: &str = "paco-codegen-llvm";
