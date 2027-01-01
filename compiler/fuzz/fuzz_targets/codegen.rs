#![no_main]
//! A program, through everything `lower` does and then the generation of its
//! machine code, with the verifier of Cranelift on. Nothing is linked or run.

use libfuzzer_sys::{fuzz_crossover, fuzz_mutator, fuzz_target};
use paco_fuzz::mutate;

fuzz_target!(|data: &[u8]| {
    let source = String::from_utf8_lossy(data);
    let _ = paco_driver::with_deep_stack(|| paco_driver::codegen_source(&source)).expect("a deep stack");
});

fuzz_mutator!(|data: &mut [u8], size: usize, max_size: usize, seed: u32| {
    mutate::mutate(data, size, max_size, seed)
});

fuzz_crossover!(|first: &[u8], second: &[u8], out: &mut [u8], seed: u32| {
    mutate::crossover(first, second, out, seed)
});
