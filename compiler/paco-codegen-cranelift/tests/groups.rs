use object::{Object, ObjectSection, ObjectSymbol};
use paco_codegen_cranelift::{Code, FunctionCode, Groups, Placed};
use paco_diag::Reporter;
use paco_mir::{Positions, Profile, Target, TypeLayouts};
use paco_span::SourceMap;
use paco_syntax::ast::Item;
use paco_syntax::{lex::lex, parse::parse_into};

const SOURCE: &str = "struct Pair {\n    left: i64,\n    right: i64,\n}\n\nfn right(pair: &Pair) -> i64 {\n    pair.right / pair.left\n}\n\nfn main() {\n    let pair = Pair { left: 2, right: 6 };\n    print(right(&pair));\n}\n";

/// What is made of the only group of `source`.
struct Generated {
    key: u128,
    code: Code,
    /// The object of its positions.
    positions: Vec<u8>,
    /// The file with its lines, when the object of its code is the binary.
    lines: Option<Vec<u8>>,
}

fn generate(source: &str, triple: &str) -> Generated {
    let mut sources = SourceMap::new();
    let file = sources.add_file("main.paco", source);
    let mut reporter = Reporter::new();
    let tokens = lex(source, file, &mut reporter);
    let module = parse_into(&mut sources, &tokens, &mut reporter).expect("the program parses");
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
    let code = groups.generate(0, &layouts, &paco_mir::SourceLocator::new(&sources)).expect("the group has code");
    let spans: Vec<_> = groups.functions(0).map(|(_, body)| Positions::of(body).spans().to_vec()).collect();
    let placed: Vec<Placed<'_>> = groups
        .functions(0)
        .zip(&spans)
        .zip(&code.functions)
        .map(|(((name, _), spans), code)| (name.as_str(), spans.as_slice(), code))
        .collect();
    let positions = groups.positions(&placed).expect("the positions have an object");
    let lines = groups.lines(&placed).map(|lines| lines.write(&code.object).expect("the lines have a file"));
    Generated { key: groups.key(0), code, positions, lines }
}

#[test]
fn code_that_moves_changes_only_the_positions() {
    let moved =
        format!("// one more line\n{SOURCE}").replace("pair.right / pair.left", "pair.right\n        / pair.left");
    for triple in
        ["x86_64-unknown-linux-musl", "aarch64-unknown-linux-gnu", "x86_64-pc-windows-msvc", "aarch64-apple-darwin"]
    {
        let generated = generate(SOURCE, triple);
        let moved = generate(&moved, triple);
        assert_eq!(generated.key, moved.key, "{triple}");
        assert_eq!(generated.code, moved.code, "{triple}");
        assert_ne!(generated.positions, moved.positions, "{triple}");
        let positions = object::File::parse(&*generated.positions).unwrap();
        assert_eq!(positions.section_by_name(".debug_line").is_some(), generated.lines.is_none(), "{triple}");
        assert!(positions.symbols().any(|symbol| {
            let name = symbol.name().unwrap_or_default();
            name.trim_start_matches('_') == "paco_positions.right" && symbol.is_definition()
        }));
    }
}

/// The linker of a Mach-O program leaves its debug information behind.
#[test]
fn the_lines_of_a_mach_o_program_have_the_addresses_of_the_binary() {
    for triple in ["aarch64-apple-darwin", "x86_64-apple-darwin"] {
        let Generated { code, lines, .. } = generate(SOURCE, triple);
        let binary = object::File::parse(&*code.object).unwrap();
        assert!(!binary.sections().any(|section| section.name() == Ok("__debug_line")));
        let address = |file: &object::File<'_>, name: &str| {
            file.symbols().find(|symbol| symbol.name() == Ok(name)).map(|symbol| (symbol.address(), symbol.kind()))
        };
        let lines = lines.expect("no object has the lines");
        let file = object::File::parse(&*lines).unwrap();
        let right = address(&binary, "_right").unwrap();
        assert_ne!(right.0, 0, "`main` is before it");
        assert_eq!(address(&file, "_right"), Some(right), "{triple}");
        assert_eq!(address(&file, "_main"), address(&binary, "_main"), "{triple}");

        let section = |id: gimli::SectionId| {
            let data = file.section_by_name(id.name()).and_then(|section| section.data().ok()).unwrap_or(&[]);
            Ok::<_, gimli::Error>(gimli::EndianSlice::new(data, gimli::LittleEndian))
        };
        let dwarf = gimli::Dwarf::load(section).unwrap();
        let header = dwarf.units().next().unwrap().expect("there is a unit");
        let mut rows = dwarf.unit(header).unwrap().line_program.expect("it has lines").rows();
        let mut found = Vec::new();
        while let Some((_, row)) = rows.next_row().unwrap() {
            found.push((row.address(), row.line().map_or(0, |line| line.get())));
        }
        // `pair.right / pair.left` is on line 7.
        assert!(found.iter().any(|(at, line)| *at >= right.0 && *line == 7), "{triple}: {found:?}");
        assert!(found.iter().any(|(at, line)| *at < right.0 && *line == 11), "{triple}: {found:?}");
    }
}

#[test]
fn a_layout_is_part_of_the_key() {
    let wider = SOURCE.replace("left: i64,\n    right", "left: i64,\n    middle: i64,\n    right");
    let wider = wider.replace("left: 2, right", "left: 2, middle: 1, right");
    // The body of `right` is the same, and reads another offset.
    assert_ne!(generate(SOURCE, "x86_64-unknown-linux-musl").key, generate(&wider, "x86_64-unknown-linux-musl").key);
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
