use object::{Object, ObjectSection, ObjectSymbol};
use paco_codegen_cranelift::{Code, FunctionCode, Groups, Placed};
use paco_diag::Reporter;
use paco_mir::{Positions, Profile, Target, TypeLayouts};
use paco_span::SourceMap;
use paco_syntax::ast::Item;
use paco_syntax::{lex::lex, parse::parse_module};

const SOURCE: &str = "struct Pair {\n    left: i64,\n    right: i64,\n}\n\nfn right(pair: &Pair) -> i64 {\n    pair.right / pair.left\n}\n\nfn main() {\n    let pair = Pair { left: 2, right: 6 };\n    print(right(&pair));\n}\n";

/// The key of the only group of `source`, its code, and the object of its
/// positions.
fn generate(source: &str, triple: &str) -> (u128, Code, Vec<u8>) {
    let mut sources = SourceMap::new();
    let file = sources.add_file("main.paco", source);
    let mut reporter = Reporter::new();
    let tokens = lex(sources.source(file).expect("the file was added"), file, &mut reporter);
    let mut module = parse_module(&tokens, &mut reporter).expect("the program parses");
    sources.place(paco_syntax::place::place_module(&mut module));
    let typed = paco_types::infer_module(&module, &mut reporter).expect("the program has the right types");
    let drops = paco_borrow::analyze_module(&module, &mut reporter).expect("the program borrows right");
    let registry = paco_mir::TypeRegistry::from_module(&module);
    let layouts = TypeLayouts::from_module(&module);
    let mut bodies = Vec::new();
    for item in &module.items {
        if let Item::Fn(function) = item {
            let (body, outlined) =
                paco_mir::lower_function(function, &typed, &registry, &drops, &layouts, Profile::Debug);
            bodies.push((function.name.clone(), body));
            bodies.extend(outlined);
        }
    }
    let target = Target { triple: Some(triple.to_string()), profile: Profile::Debug };
    let groups = Groups::new(&bodies, &[], &layouts, &sources, &target, "test", None).expect("the target is known");
    assert_eq!(groups.len(), 1);
    assert_eq!(groups.functions(0).map(|(name, _)| name.as_str()).collect::<Vec<_>>(), ["main", "right"]);
    let code = groups.generate(0).expect("the group has code");
    let spans: Vec<_> = groups.functions(0).map(|(_, body)| Positions::of(body).spans().to_vec()).collect();
    let placed: Vec<Placed<'_>> = groups
        .functions(0)
        .zip(&spans)
        .zip(&code.functions)
        .map(|(((name, _), spans), code)| (name.as_str(), spans.as_slice(), code))
        .collect();
    let positions = groups.positions(&placed).expect("the positions have an object");
    (groups.key(0), code, positions)
}

#[test]
fn code_that_moves_changes_only_the_positions() {
    let moved =
        format!("// one more line\n{SOURCE}").replace("pair.right / pair.left", "pair.right\n        / pair.left");
    for triple in ["x86_64-unknown-linux-musl", "aarch64-unknown-linux-gnu", "x86_64-pc-windows-msvc"] {
        let (key, code, positions) = generate(SOURCE, triple);
        let (moved_key, moved_code, moved_positions) = generate(&moved, triple);
        assert_eq!(key, moved_key, "{triple}");
        assert_eq!(code, moved_code, "{triple}");
        assert_ne!(positions, moved_positions, "{triple}");
        let positions = object::File::parse(&*positions).unwrap();
        assert!(positions.section_by_name(".debug_line").is_some(), "{triple}");
        assert!(
            positions.symbols().any(|symbol| symbol.name() == Ok("__paco_positions.right") && symbol.is_definition())
        );
    }
}

#[test]
fn a_mach_o_group_has_its_own_lines() {
    let (key, code, positions) = generate(SOURCE, "aarch64-apple-darwin");
    let (moved_key, ..) = generate(&format!("\n{SOURCE}"), "aarch64-apple-darwin");
    assert_ne!(key, moved_key);
    let object = object::File::parse(&*code.object).unwrap();
    assert!(object.sections().any(|section| section.name() == Ok("__debug_line")));
    let positions = object::File::parse(&*positions).unwrap();
    assert!(!positions.sections().any(|section| section.name() == Ok("__debug_line")));
}

#[test]
fn a_layout_is_part_of_the_key() {
    let wider = SOURCE.replace("left: i64,\n    right", "left: i64,\n    middle: i64,\n    right");
    let wider = wider.replace("left: 2, right", "left: 2, middle: 1, right");
    // The body of `right` is the same, and reads another offset.
    assert_ne!(generate(SOURCE, "x86_64-unknown-linux-musl").0, generate(&wider, "x86_64-unknown-linux-musl").0);
}

#[test]
fn what_the_cache_keeps_about_functions_reads_back() {
    let functions = vec![
        FunctionCode { size: 9, rows: vec![(0, 1), (4, 0)], panics: vec![1] },
        FunctionCode { size: 3, rows: Vec::new(), panics: Vec::new() },
    ];
    let bytes = FunctionCode::encode(&functions);
    assert_eq!(FunctionCode::decode(&bytes), Some(functions));
    for end in 0..bytes.len() {
        assert_eq!(FunctionCode::decode(&bytes[..end]), None);
    }
}
