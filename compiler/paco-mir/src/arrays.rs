//! The lengths of `[T; N]` that only an instance knows: a length over const
//! parameters is checked once each has its value.

use std::collections::HashSet;

use paco_diag::Diagnostic;
use paco_types::{Dim, Type};

use crate::glue::reachable_types;
use crate::{Body, TypeLayouts};

/// The largest value a frame or a copy handles, in bytes.
const MAX_SIZE: u64 = i32::MAX as u64;

/// How many elements a value of the array type `ty` holds. [`check`] reports a
/// length that is not a constant before any code uses it.
pub fn elements(ty: &Type) -> u64 {
    ty.array_len().and_then(|len| u64::try_from(len).ok()).unwrap_or(0)
}

/// A `PACO-E0338` for each array type of `bodies` whose length is no constant
/// in its instance, is negative, or makes the array too large.
pub fn check(bodies: &[(String, Body)], layouts: &TypeLayouts<'_>) -> Vec<Diagnostic> {
    let mut seen = HashSet::new();
    let mut found = Vec::new();
    for body in bodies {
        for ty in reachable_types([&body.1], layouts, &mut seen) {
            let Some((_, len)) = ty.as_array() else { continue };
            let problem = match (len, ty.array_len()) {
                (Type::Dim(Dim::Dyn), _) => "an array's length must be known at compile time, and it is `Dyn` here",
                (_, None) => "the length of this array has no value",
                (_, Some(..0)) => "an array's length cannot be negative",
                _ if layouts.size_of(&ty) > MAX_SIZE => "an array cannot be larger than 2 GiB",
                _ => continue,
            };
            let message = format!("{problem}: `{}`", ty.name());
            found.push(
                Diagnostic::error("PACO-E0338", body.1.span, message)
                    .with_note("a buffer whose length is known only at run time is a `[]T` or a `Vec`"),
            );
        }
    }
    found
}
