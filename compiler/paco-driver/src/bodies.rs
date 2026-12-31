//! Skips in `paco check` the bodies that didn't change (architecture.md §18.3).
//!
//! A check says nothing about a body it has nothing against, so the build
//! cache keeps the hash of each of those. The lexer goes past a body with a kept
//! hash and the parser makes it `{ loop {} }`, which every signature accepts,
//! so no phase of the check sees the one that is there. When something around
//! the bodies isn't the same, the check starts again with all of them.
//!
//! What a body says about another must not go missing with it. Such a body has
//! no hash kept: see [`can_skip`] and [`paco_borrow::TaskLinks`].

use std::cell::RefCell;
use std::collections::HashSet;
use std::path::{Path, PathBuf};

use paco_diag::Reporter;
use paco_span::{Definition, FileId, Span};
use paco_syntax::ast::{Attribute, AttributeArg, EnumDecl, FnDecl, Item, Module, Pat, StructDecl, Ty};
use paco_syntax::defaults::is_default_block;
use paco_syntax::lex::{Comment, Token, lex_around};
use twox_hash::xxhash3_128::Hasher;

use crate::DriverOutput;
use crate::cache::{Cache, Input, Key};

/// The first bytes of a file with the hashes.
const HEADER: &[u8; 16] = b"paco-bodies 2\n\0\0";

/// The hash of a body that has to be checked each time.
const NONE: u128 = 0;

/// The text of a body.
#[derive(Clone, Copy)]
struct Body {
    hash: u128,
    len: u64,
}

impl Body {
    fn of(text: &[u8]) -> Self {
        Self { hash: Hasher::oneshot(text).max(1), len: text.len() as u64 }
    }

    /// Where this body ends if it is the one at `start`.
    fn end_in(self, source: &str, start: usize) -> Option<usize> {
        let end = start.checked_add(usize::try_from(self.len).ok()?)?;
        let text = source.as_bytes().get(start..end)?;
        (self.hash != NONE && Self::of(text).hash == self.hash).then_some(end)
    }
}

/// A file as the parser saw it.
struct Outline {
    file: FileId,
    /// The hash of its name.
    name: u128,
    is_std: bool,
    /// The hash of the tokens that aren't in one of `bodies`.
    around: u128,
    /// The bodies that the lexer counts. One that [`can_skip`] doesn't accept
    /// has the hash [`NONE`].
    bodies: Vec<Body>,
    /// The place in `bodies` of each function of the file, in source order.
    functions: Vec<Option<usize>>,
}

/// The bodies of a program that the last check had nothing against.
struct Kept {
    around: u128,
    /// The hash of [`paco_borrow::TaskLinks::items`].
    needs: u128,
    /// The name and the bodies of each [`Outline`], in the order they are read.
    files: Vec<(u128, Vec<Body>)>,
}

impl Kept {
    fn read(bytes: &[u8]) -> Option<Self> {
        let mut rest = bytes.strip_prefix(HEADER)?;
        let mut number = || {
            let (bytes, after) = rest.split_first_chunk()?;
            rest = after;
            Some(u128::from_le_bytes(*bytes))
        };
        let (around, needs) = (number()?, number()?);
        let mut files = Vec::new();
        while let Some(name) = number() {
            let bodies = (0..number()?).map(|_| Some(Body { hash: number()?, len: u64::try_from(number()?).ok()? }));
            files.push((name, bodies.collect::<Option<_>>()?));
        }
        Some(Self { around, needs, files })
    }

    fn render(around: u128, needs: u128, files: &[Outline]) -> Vec<u8> {
        let mut bytes = HEADER.to_vec();
        let mut number = |number: u128| bytes.extend(number.to_le_bytes());
        number(around);
        number(needs);
        for file in files {
            number(file.name);
            number(file.bodies.len() as u128);
            for body in &file.bodies {
                number(body.hash);
                number(body.len.into());
            }
        }
        bytes
    }
}

/// The check of one program.
struct Run {
    settings: u128,
    std: PathBuf,
    /// From the last check, unless this one looks at every body.
    known: Option<Kept>,
    outlines: Vec<Outline>,
    around: u128,
    needs: u128,
    /// The outline, the place in its `bodies` and the definition of each function.
    functions: Vec<(usize, usize, Definition)>,
    skipped: bool,
    /// What is around the bodies that were skipped is what it was.
    is_same: bool,
    /// Something needed a body that was skipped.
    again: bool,
    end: End,
}

/// What to do with the hashes after a check.
#[derive(PartialEq)]
enum End {
    /// Leave the ones that are there.
    Leave,
    Store,
    /// This program always needs every body.
    Remove,
}

/// What a check gives.
type Said = Result<DriverOutput, String>;

thread_local! {
    static RUN: RefCell<Option<Run>> = const { RefCell::new(None) };
}

/// Runs `check` on the program of `entry`, which skips what `cache` says it can.
pub fn skipping(cache: &Cache, entry: &Path, key: &Key, check: impl Fn() -> Said) -> Said {
    let path = cache.bodies_path(entry, key);
    let mut settings = Vec::new();
    key.settings.iter().chain([&key.compiler]).for_each(|part| write(&mut settings, part.as_bytes()));
    let settings = Hasher::oneshot(&settings);
    let before = crate::json::mark();
    let mut skipped = None;
    let mut known = std::fs::read(&path).ok().and_then(|bytes| Kept::read(&bytes));
    for _ in 0..2 {
        RUN.set(Some(Run {
            settings,
            std: crate::stdlib_root(),
            known: known.take(),
            outlines: Vec::new(),
            around: NONE,
            needs: NONE,
            functions: Vec::new(),
            skipped: false,
            is_same: false,
            again: false,
            end: End::Leave,
        }));
        let result = check();
        let run = RUN.take().expect("a check leaves its run");
        // An error in the syntax or about a file can be there because of what
        // was skipped.
        if run.again || run.skipped && !run.is_same {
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
        // The next check does more work without them, and that is all.
        let _ = match run.end {
            End::Leave => Ok(()),
            End::Store => cache.store_bodies(&path, &Kept::render(run.around, run.needs, &run.outlines)),
            End::Remove => std::fs::remove_file(&path),
        };
        return result;
    }
    unreachable!("a check that skips nothing has nothing to do again")
}

fn write(buffer: &mut Vec<u8>, bytes: &[u8]) {
    buffer.extend((bytes.len() as u64).to_le_bytes());
    buffer.extend(bytes);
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

/// Whether functions of the program run when `item` is checked, or it is one
/// that others may run then.
pub fn runs_functions(item: &Item) -> bool {
    is_derived(item) || matches!(item, Item::Fn(function) if function.attrs.iter().any(|attr| attr.name == "derivable"))
}

/// Marks as unread the bodies that `is_other` picks and [`can_skip`] accepts.
pub fn skip(module: &mut Module, is_other: &impl Fn(&FnDecl) -> bool) {
    for item in &mut module.items {
        let is_allowed = functions(item).1;
        let functions = match item {
            Item::Fn(function) => std::slice::from_mut(function),
            Item::Struct(decl) => &mut decl.methods[..],
            Item::Enum(decl) => &mut decl.methods[..],
            Item::Methods(block) => &mut block.methods[..],
            _ => continue,
        };
        for function in functions.iter_mut().filter(|function| is_allowed && can_skip(function) && is_other(function)) {
            function.is_unread = true;
        }
    }
}

/// Does `work`, which reads files that are no part of the check on this thread.
pub fn aside<T>(work: impl FnOnce() -> T) -> T {
    let run = RUN.take();
    let done = work();
    RUN.set(run);
    done
}

/// Whether an `#[allow]` hides warnings, which then can't be counted.
fn allows(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| attr.name == "allow")
}

/// Whether functions of the program write methods for `item`. `Copy` has none.
fn is_derived(item: &Item) -> bool {
    let (Item::Struct(StructDecl { attrs, .. }) | Item::Enum(EnumDecl { attrs, .. })) = item else { return false };
    let is_copy = |arg: &AttributeArg| matches!(arg, AttributeArg::Path(path, _) if path == &["Copy"]);
    attrs.iter().any(|attr| attr.name == "derive" && !attr.args.iter().all(is_copy))
}

/// The functions of `item`, and whether [`can_skip`] decides on them.
fn functions(item: &Item) -> (&[FnDecl], bool) {
    match item {
        Item::Fn(function) => (std::slice::from_ref(function), true),
        Item::Struct(decl) => (&decl.methods, !allows(&decl.attrs)),
        Item::Enum(decl) => (&decl.methods, !allows(&decl.attrs)),
        // A trait's defaults are read twice, once in the trait.
        Item::Methods(block) => (&block.methods, !allows(&block.attrs) && !is_default_block(block)),
        _ => (&[], false),
    }
}

/// Lexes a file, without what is in the bodies to skip. Also returns where its
/// bodies start, for [`note`].
pub fn lex(name: &Path, source: &str, file: FileId, reporter: &mut Reporter) -> (Vec<Token>, Vec<Comment>, Vec<usize>) {
    RUN.with_borrow_mut(|run| {
        let mut skipped = false;
        let known = run.as_ref().and_then(|run| {
            let (known_name, bodies) = run.known.as_ref()?.files.get(run.outlines.len())?;
            (*known_name == hash_of(name)).then_some(bodies)
        });
        let lexed = lex_around(source, file, reporter, &mut |index, start| {
            let end = known?.get(index)?.end_in(source, start);
            skipped |= end.is_some();
            end
        });
        if let Some(run) = run {
            run.skipped |= skipped;
        }
        lexed
    })
}

fn hash_of(name: &Path) -> u128 {
    Hasher::oneshot(name.as_os_str().as_encoded_bytes())
}

/// Notes a file that was parsed, before its definitions have a place. `starts`
/// is where the lexer found its bodies.
pub fn note(name: &Path, source: &str, tokens: &[Token], starts: &[usize], module: &Module) {
    RUN.with_borrow_mut(|run| {
        let Some(run) = run else { return };
        let source = source.as_bytes();
        let mut around = Vec::new();
        let mut bodies = vec![Body { hash: NONE, len: 0 }; starts.len()];
        let mut places = Vec::new();
        let mut rest = tokens;
        for (function, plain) in module.items.iter().flat_map(|item| {
            let (functions, plain) = functions(item);
            functions.iter().map(move |function| (function, plain))
        }) {
            let span = function.body.span;
            let place = starts.binary_search(&span.start()).ok();
            places.push(place);
            let Some(place) = place.filter(|_| plain && can_skip(function)) else { continue };
            let (before, after) = rest.split_at(rest.partition_point(|token| token.span.start() < span.start()));
            before.iter().for_each(|token| write(&mut around, &source[token.span.start()..token.span.end()]));
            around.extend(b"body");
            rest = &after[after.partition_point(|token| token.span.start() < span.end())..];
            bodies[place] = Body::of(&source[span.start()..span.end()]);
        }
        rest.iter().for_each(|token| write(&mut around, &source[token.span.start()..token.span.end()]));
        run.outlines.push(Outline {
            file: module.span.file_id(),
            name: hash_of(name),
            is_std: name.starts_with(&run.std),
            around: Hasher::oneshot(&around),
            bodies,
            functions: places,
        });
    });
}

/// Whether the check on this thread may skip bodies.
pub fn is_active() -> bool {
    RUN.with_borrow(Option::is_some)
}

/// Whether the check can go on with `modules`, the ones of the program: not when
/// a body was skipped and something around the bodies isn't what it was.
/// `inputs` are the files that decide what the program is.
pub fn is_same<'m>(modules: impl Iterator<Item = &'m Module>, inputs: &[Input]) -> bool {
    RUN.with_borrow_mut(|run| {
        let Some(run) = run else { return true };
        let mut around = run.settings.to_le_bytes().to_vec();
        inputs.iter().for_each(|input| {
            write(&mut around, input.path.as_os_str().as_encoded_bytes());
            around.extend(input.hash.to_le_bytes());
        });
        run.outlines.iter().for_each(|outline| {
            around.extend(outline.name.to_le_bytes());
            around.extend(outline.around.to_le_bytes());
        });
        run.around = Hasher::oneshot(&around);
        run.is_same = run.known.as_ref().is_some_and(|known| known.around == run.around);
        if run.skipped && !run.is_same {
            return false;
        }

        let mut next = vec![None; run.outlines.iter().map(|outline| outline.file.index() + 1).max().unwrap_or(0)];
        for (index, outline) in run.outlines.iter().enumerate() {
            next[outline.file.index()] = Some((index, outline.functions.iter()));
        }
        let mut has_derives = false;
        for item in modules.flat_map(|module| &module.items) {
            has_derives |= is_derived(item);
            for function in functions(item).0 {
                let file = function.span.file_id().index();
                let Some((outline, places)) = next.get_mut(file).and_then(Option::as_mut) else { continue };
                if let Some(Some(place)) = places.next() {
                    run.functions.push((*outline, *place, function.body.span.anchor()));
                }
            }
        }
        // The check runs the functions of the standard library that derive.
        if has_derives {
            run.functions.retain(|(outline, ..)| !run.outlines[*outline].is_std);
        }
        true
    })
}

/// For a program whose bodies more than the check reads: whether one was
/// skipped, and the check starts again. No hash is kept for the next one.
pub fn needs_every_body() -> bool {
    RUN.with_borrow_mut(|run| {
        let Some(run) = run else { return false };
        run.end = End::Remove;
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
        let mut needs = Vec::new();
        for (module, item) in links.items() {
            needs.extend((*module as u64).to_le_bytes());
            write(&mut needs, item.as_bytes());
        }
        run.needs = Hasher::oneshot(&needs);
        if run.skipped && run.known.as_ref().is_none_or(|known| known.needs != run.needs) {
            run.again = true;
            return false;
        }
        let mut said: HashSet<Definition> = HashSet::new();
        let mut once_per_program = false;
        for diagnostic in reporter.diagnostics() {
            said.extend(diagnostic.spans().map(Span::anchor));
            // Only the first of these in a module is said.
            once_per_program |= diagnostic.code() == "PACO-L0012";
        }
        let mut alone = vec![Vec::new(); run.outlines.len()];
        for (outline, place, definition) in &run.functions {
            if !said.contains(definition) && !links.functions().contains(definition) {
                alone[*outline].push(*place);
            }
        }
        for (outline, alone) in run.outlines.iter_mut().zip(alone) {
            let mut kept = vec![Body { hash: NONE, len: 0 }; outline.bodies.len()];
            alone.into_iter().for_each(|place| kept[place] = outline.bodies[place]);
            outline.bodies = kept;
        }
        if run.end == End::Leave && !once_per_program && !reporter.has_errors() {
            run.end = End::Store;
        }
        true
    })
}
