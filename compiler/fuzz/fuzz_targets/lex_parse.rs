#![no_main]
//! Any bytes, through the lexer, the parser and `paco fmt`, whose output has
//! to parse and to come out the same when it is formatted again.

use libfuzzer_sys::fuzz_target;
use paco_syntax::fmt::format_module_with_comments;

fn format(source: &str) -> Option<String> {
    let (module, comments) = paco_fuzz::parse(source)?;
    Some(format_module_with_comments(&module, source, &comments))
}

fuzz_target!(|data: &[u8]| {
    let source = String::from_utf8_lossy(data);
    paco_driver::with_deep_stack(|| {
        if let Some(once) = format(&source) {
            let twice = format(&once).expect("formatted code parses");
            assert_eq!(once, twice, "formatting again changes nothing");
        }
    })
    .expect("a deep stack");
});
