//! Skips in `paco check` the bodies that didn't change (architecture.md §18.3).
//!
//! A check says nothing about a body it has nothing against, so the build
//! cache keeps the hash of each of those. While everything around the bodies
//! is the same, one with a kept hash is replaced by `{ loop {} }`, which every
//! signature accepts, and no phase of the check sees the one that was there.
//!
//! What a body says about another must not go missing with it. Such a body has
//! no hash kept: see [`can_skip`] and [`paco_borrow::TaskLinks`].

use std::cell::RefCell;
use std::collections::HashSet;
use std::path::{Path, PathBuf};

use paco_diag::Reporter;
use paco_span::{Definition, FileId, Node, NodeId, Span};
use paco_syntax::ast::{Attribute, Block, Expr, FnDecl, Item, Module, Pat, Ty};
use paco_syntax::lex::Token;
use twox_hash::xxhash3_128::Hasher;

use crate::DriverOutput;
use crate::cache::{Cache, Input, Key};

/// The first bytes of a file with the hashes.
const HEADER: &[u8; 16] = b"paco-bodies 1\n\0\0";

/// The hash of a body that has to be checked each time.
const NONE: u128 = 0;

/// A file as the parser saw it.
struct Outline {
    file: FileId,
    /// The hash of the tokens that aren't in one of `bodies`.
    around: u128,
    /// The functions of the file in source order: a hash of the tokens for one
    /// that [`can_skip`] accepts, and [`NONE`] for any other.
    bodies: Vec<u128>,
}

/// The bodies of a program that the last check had nothing against.
#[derive(Clone, Default)]
struct Kept {
    around: u128,
    /// The hash of [`paco_borrow::TaskLinks::items`].
    needs: u128,
    /// As in each [`Outline`], one after another.
    bodies: Vec<u128>,
}

impl Kept {
    fn read(bytes: &[u8]) -> Option<Self> {
        let hash = |bytes: &[u8]| Some(u128::from_le_bytes(bytes.try_into().ok()?));
        let mut hashes = bytes.strip_prefix(HEADER)?.chunks(16).map(hash);
        Some(Self { around: hashes.next()??, needs: hashes.next()??, bodies: hashes.collect::<Option<_>>()? })
    }

    fn render(&self) -> Vec<u8> {
        let hashes = [self.around, self.needs].into_iter().chain(self.bodies.iter().copied());
        HEADER.iter().copied().chain(hashes.flat_map(u128::to_le_bytes)).collect()
    }
}

/// The check of one program.
struct Run {
    path: PathBuf,
    settings: u128,
    /// Whether to use what is there, and not only to keep it.
    skips: bool,
    outlines: Vec<Outline>,
    kept: Kept,
    /// The definition of each function of `kept.bodies`.
    functions: Vec<Option<Definition>>,
    skipped: bool,
    /// Something needed a body that was skipped.
    again: bool,
    done: bool,
}

/// What a check gives.
type Said = Result<DriverOutput, String>;

thread_local! {
    static RUN: RefCell<Option<Run>> = const { RefCell::new(None) };
}

/// Runs `check` on the program of `entry`, which skips what `cache` says it can.
pub fn skipping(cache: &Cache, entry: &Path, key: &Key, check: impl Fn() -> Said) -> Said {
    let path = cache.bodies_path(entry, key);
    let mut settings = Hasher::new();
    key.settings.iter().chain([&key.compiler]).for_each(|part| write(&mut settings, part.as_bytes()));
    let settings = settings.finish_128();
    let before = crate::json::mark();
    let mut skipped = None;
    for skips in [true, false] {
        RUN.set(Some(Run {
            path: path.clone(),
            settings,
            skips,
            outlines: Vec::new(),
            kept: Kept::default(),
            functions: Vec::new(),
            skipped: false,
            again: false,
            done: false,
        }));
        let result = check();
        let run = RUN.take().expect("a check leaves its run");
        if run.again {
            crate::json::rewind(before);
            continue;
        }
        if run.skipped && crate::verifies_cache() {
            skipped = Some(crate::report_of(&result));
            crate::json::rewind(before);
            continue;
        }
        if skipped.is_some_and(|skipped| skipped != crate::report_of(&result)) {
            return Err(crate::wrong_cache(entry));
        }
        if result.is_ok() && run.done {
            // The next check does more work without it, and that is all.
            let _ = cache.store_bodies(&path, &run.kept.render());
        }
        return result;
    }
    unreachable!("a check that skips nothing has nothing to do again")
}

fn write(hasher: &mut Hasher, bytes: &[u8]) {
    hasher.write(&(bytes.len() as u64).to_le_bytes());
    hasher.write(bytes);
}

/// Whether nothing but its own check looks into the body of `function`, a
/// function or method that isn't a trait's.
fn can_skip(function: &FnDecl) -> bool {
    // The needless `self` of PACO-L0008 is on the signature.
    let takes_self = matches!(
        function.params.first(),
        Some(param) if matches!(&param.pattern, Pat::Ident(name, _) if name == "self") && !matches!(param.ty, Ty::Borrow { .. })
    );
    let is_empty = function.body.stmts.is_empty() && function.body.tail.is_none();
    // Whether the items of an iterator borrow it is decided from its `next`,
    // and those of a generator from its body.
    !(is_empty || takes_self || function.is_iter || function.name.ends_with("next"))
        // `#[allow]`, `#[test]`, `#[builtin]`, `#[derivable]`...
        && function.attrs.is_empty()
        && !function.is_comptime
        && function.name_splice.is_none()
        && function.extern_abi.is_none()
}

/// Whether an `#[allow]` hides warnings, which then can't be counted.
fn allows(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| attr.name == "allow")
}

/// The functions of `item`, and whether [`can_skip`] decides on them.
fn functions(item: &Item) -> (&[FnDecl], bool) {
    match item {
        Item::Fn(function) => (std::slice::from_ref(function), true),
        Item::Struct(decl) => (&decl.methods, !allows(&decl.attrs)),
        Item::Enum(decl) => (&decl.methods, !allows(&decl.attrs)),
        Item::Methods(block) => (&block.methods, !allows(&block.attrs)),
        _ => (&[], false),
    }
}

fn functions_mut(item: &mut Item) -> &mut [FnDecl] {
    match item {
        Item::Fn(function) => std::slice::from_mut(function),
        Item::Struct(decl) => &mut decl.methods,
        Item::Enum(decl) => &mut decl.methods,
        Item::Methods(block) => &mut block.methods,
        _ => &mut [],
    }
}

/// Notes a file that was parsed, before its definitions have a place.
pub fn note(name: &Path, source: &str, tokens: &[Token], module: &Module) {
    RUN.with_borrow_mut(|run| {
        let Some(run) = run else { return };
        let mut around = Hasher::new();
        write(&mut around, name.as_os_str().as_encoded_bytes());
        let mut bodies = Vec::new();
        let is_std = name.starts_with(crate::stdlib_root());
        if is_std {
            write(&mut around, source.as_bytes());
        } else {
            let mut rest = tokens.iter().peekable();
            let mut take = |hasher: &mut Hasher, end: usize| {
                while let Some(token) = rest.next_if(|token| token.span.start() < end) {
                    write(hasher, &source.as_bytes()[token.span.start()..token.span.end()]);
                }
            };
            for (function, plain) in module.items.iter().flat_map(|item| {
                let (functions, plain) = functions(item);
                functions.iter().map(move |function| (function, plain))
            }) {
                if !plain || !can_skip(function) {
                    bodies.push(NONE);
                    continue;
                }
                take(&mut around, function.body.span.start());
                let mut body = Hasher::new();
                take(&mut body, function.body.span.end());
                around.write(b"body");
                bodies.push(body.finish_128().max(1));
            }
            take(&mut around, usize::MAX);
        }
        run.outlines.push(Outline { file: module.span.file_id(), around: around.finish_128(), bodies });
    });
}

/// Whether the check on this thread may skip bodies.
pub fn is_active() -> bool {
    RUN.with_borrow(Option::is_some)
}

/// Takes the bodies that the last check had nothing against out of `modules`,
/// the ones of the program. `inputs` are the files that decide what it is.
pub fn skip<'m>(modules: impl Iterator<Item = &'m mut Module>, inputs: &[Input]) {
    RUN.with_borrow_mut(|run| {
        let Some(run) = run else { return };
        let mut around = Hasher::new();
        around.write(&run.settings.to_le_bytes());
        inputs.iter().for_each(|input| {
            write(&mut around, input.path.as_os_str().as_encoded_bytes());
            around.write(&input.hash.to_le_bytes());
        });
        run.outlines.iter().for_each(|outline| around.write(&outline.around.to_le_bytes()));
        run.kept.around = around.finish_128();
        run.kept.bodies = run.outlines.iter().flat_map(|outline| outline.bodies.iter().copied()).collect();
        let known = Some(&run.path).filter(|_| run.skips).and_then(|path| Kept::read(&std::fs::read(path).ok()?));
        let known =
            known.filter(|known| known.around == run.kept.around && known.bodies.len() == run.kept.bodies.len());
        run.kept.needs = known.as_ref().map_or(NONE, |known| known.needs);
        run.functions = vec![None; run.kept.bodies.len()];

        let mut next = vec![None; run.outlines.iter().map(|outline| outline.file.index() + 1).max().unwrap_or(0)];
        let mut first = 0;
        for outline in &run.outlines {
            next[outline.file.index()] = Some(first..first + outline.bodies.len());
            first += outline.bodies.len();
        }
        for function in modules.flat_map(|module| &mut module.items).flat_map(functions_mut) {
            let file = function.span.file_id().index();
            let Some(index) = next.get_mut(file).and_then(|indexes| indexes.as_mut()?.next()) else { continue };
            let hash = run.kept.bodies[index];
            run.functions[index] = Some(function.body.span.anchor());
            if hash != NONE && known.as_ref().is_some_and(|known| known.bodies[index] == hash) {
                empty(&mut function.body);
                run.skipped = true;
            }
        }
    });
}

/// Makes `body` `{ loop {} }`.
fn empty(body: &mut Block) {
    let Some(node) = body.node() else { return };
    let span = |offset: u32| -> Span { body.span.numbered(NodeId { index: node.index + offset, ..node }) };
    let inner = Block { stmts: Vec::new(), tail: None, span: span(2) };
    let forever = Expr::Loop { body: inner, span: span(1) };
    body.stmts.clear();
    body.tail = Some(Box::new(forever));
}

/// For a program whose bodies more than the check reads: does the check again
/// with every body, if it skipped one, and keeps nothing.
pub fn needs_every_body() -> bool {
    RUN.with_borrow_mut(|run| {
        let Some(run) = run else { return false };
        run.done = false;
        run.again = run.skipped;
        run.again
    })
}

/// Notes the end of the check with what `links` says goes from one function to
/// another. It has to start again when that isn't what the last one found,
/// because a body that was skipped may be on the other side.
pub fn checked(links: &paco_borrow::TaskLinks, reporter: &Reporter) -> bool {
    RUN.with_borrow_mut(|run| {
        let Some(run) = run else { return true };
        let mut needs = Hasher::new();
        for (module, item) in links.items() {
            needs.write(&(*module as u64).to_le_bytes());
            write(&mut needs, item.as_bytes());
        }
        let needs = needs.finish_128();
        if run.skipped && needs != run.kept.needs {
            run.again = true;
            return false;
        }
        run.kept.needs = needs;
        let mut said: HashSet<Definition> = HashSet::new();
        let mut once_per_program = false;
        for diagnostic in reporter.diagnostics() {
            said.extend(diagnostic.spans().map(Span::anchor));
            // Only the first of these in a module is said.
            once_per_program |= diagnostic.code() == "PACO-L0012";
        }
        for (hash, definition) in run.kept.bodies.iter_mut().zip(&run.functions) {
            let is_alone = definition
                .is_some_and(|definition| !said.contains(&definition) && !links.functions().contains(&definition));
            if !is_alone {
                *hash = NONE;
            }
        }
        run.done = !once_per_program && !reporter.has_errors();
        true
    })
}
