//! A program as groups of functions, one object file each, that a build
//! doesn't generate again when nothing their code depends on changed (#645).
//!
//! What an edit elsewhere in a file moves, the lines and columns of panics
//! and of the debug information, is in one more object, written every time.
//! The code refers to it by symbol.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

use cranelift_codegen::isa::TargetIsa;
use cranelift_module::{DataDescription, Linkage, Module};
use cranelift_object::ObjectModule;
use paco_mir::glue::{next_types, unresolved, user_drop_fns};
use paco_mir::{Body, Fingerprint, LOCATION_SIZE, Positions, Profile, SourceLocator, Target, TypeLayouts};
use paco_span::Span;
use paco_types::Type;

use crate::{Extern, PanicData, debug, define_all, target_isa_with};

/// A program has at most this many groups.
const MAX_GROUPS: usize = 64;
/// How many functions a group has before the program is given more groups.
const GROUP_SIZE: usize = 32;

/// The code of one group.
#[derive(Debug, Eq, PartialEq)]
pub struct Code {
    pub object: Vec<u8>,
    /// In the order of [`Groups::functions`].
    pub functions: Vec<FunctionCode>,
}

/// What the object of positions needs to know about a function's code.
/// A position is its number in the function's [`Positions`].
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct FunctionCode {
    pub size: u32,
    /// The position of the code from each offset on, for the line table.
    pub rows: Vec<(u32, u32)>,
    /// The positions the function can panic at, in the order of its table.
    pub panics: Vec<u32>,
}

impl FunctionCode {
    pub fn encode(functions: &[Self]) -> Vec<u8> {
        let mut words = vec![functions.len() as u32];
        for FunctionCode { size, rows, panics } in functions {
            words.extend([*size, rows.len() as u32, panics.len() as u32]);
            words.extend(rows.iter().flat_map(|(offset, position)| [*offset, *position]));
            words.extend(panics);
        }
        words.into_iter().flat_map(u32::to_le_bytes).collect()
    }

    /// What [`FunctionCode::encode`] wrote, or `None` for anything else.
    pub fn decode(bytes: &[u8]) -> Option<Vec<Self>> {
        let (words, []) = bytes.as_chunks::<4>() else { return None };
        let mut words = words.iter().map(|word| u32::from_le_bytes(*word));
        let mut functions = Vec::new();
        for _ in 0..words.next()? {
            let (size, rows, panics) = (words.next()?, words.next()?, words.next()?);
            functions.push(FunctionCode {
                size,
                rows: (0..rows).map(|_| Some((words.next()?, words.next()?))).collect::<Option<_>>()?,
                panics: (0..panics).map(|_| words.next()).collect::<Option<_>>()?,
            });
        }
        words.next().is_none().then_some(functions)
    }
}

/// The symbol of a function's table of the places it can panic at.
pub(crate) fn table_symbol(function: &str) -> String {
    format!("__paco_positions.{function}")
}

/// How many groups a program of `functions` functions has.
pub fn group_count(functions: usize) -> u32 {
    (functions / GROUP_SIZE).next_power_of_two().min(MAX_GROUPS) as u32
}

/// The group, of `count`, of the function `name`. It depends on nothing else,
/// so an edit moves no other function.
pub fn group_of(name: &str, count: u32) -> u32 {
    let mut hash = Fingerprint::new();
    hash.text(name);
    (hash.finish() % u128::from(count)) as u32
}

/// Some of the groups of a program.
#[derive(Clone, Copy)]
pub struct Part<'p> {
    /// How many groups the program has.
    pub count: u32,
    /// The groups whose functions are all there.
    pub groups: &'p BTreeSet<u32>,
}

/// The functions of a group, by their index in the program, in the order of
/// their names.
type Members = Vec<usize>;

/// What a group's code depends on outside of its own bodies.
struct Needs<'a> {
    key: u128,
    /// The functions of other groups that this one calls or refers to.
    imports: Vec<(&'a str, &'a Body)>,
    externs: Vec<&'a Extern>,
    user_drops: HashMap<Type, &'a str>,
}

/// A function in the object of positions: its symbol, its [`Positions`] and
/// its code.
pub type Placed<'p> = (&'p str, &'p [Span], &'p FunctionCode);

/// A program, ready to generate group by group.
pub struct Groups<'a> {
    bodies: &'a [(String, Body)],
    layouts: &'a TypeLayouts<'a>,
    locator: SourceLocator<'a>,
    isa: Arc<dyn TargetIsa>,
    debug: bool,
    groups: Vec<(u32, Members, Needs<'a>)>,
}

impl<'a> Groups<'a> {
    /// `compiler` identifies the compiler that generates the code. With `part`,
    /// `bodies` has the functions of its groups and those that they refer to.
    pub fn new(
        bodies: &'a [(String, Body)],
        externs: &'a [Extern],
        layouts: &'a TypeLayouts<'a>,
        sources: &'a paco_span::SourceMap,
        target: &Target,
        compiler: &str,
        part: Option<Part<'_>>,
    ) -> Result<Self, String> {
        let debug = target.profile == Profile::Debug;
        let isa = target_isa_with(target.triple.as_deref(), debug, if debug { "none" } else { "speed" })?;
        let mut program =
            Self { bodies, layouts, locator: SourceLocator::new(sources), isa, debug, groups: Vec::new() };
        let settings = format!(
            "{compiler}\n{}\n{}\n{:?}\n{debug}",
            program.isa.triple(),
            program.isa.flags(),
            program.isa.isa_flags().iter().map(ToString::to_string).collect::<Vec<_>>(),
        );
        let functions: HashMap<&str, usize> =
            bodies.iter().enumerate().map(|(index, (name, _))| (name.as_str(), index)).collect();
        let externs: HashMap<&str, &Extern> = externs.iter().map(|item| (item.0.as_str(), item)).collect();
        let user_drops: HashMap<Type, &str> =
            user_drop_fns(bodies.iter().map(|(name, body)| (name.as_str(), body)), layouts)
                .into_iter()
                .map(|(ty, name)| (ty, bodies[functions[name.as_str()]].0.as_str()))
                .collect();
        for (number, members) in members(bodies, part) {
            let needs = program.needs(&settings, &members, &functions, &externs, &user_drops);
            program.groups.push((number, members, needs));
        }
        Ok(program)
    }

    pub fn len(&self) -> usize {
        self.groups.len()
    }

    pub fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }

    /// The hash of everything the code of `group` depends on.
    pub fn key(&self, group: usize) -> u128 {
        self.groups[group].2.key
    }

    /// What [`group_of`] gives for the functions in `group`.
    pub fn number(&self, group: usize) -> u32 {
        self.groups[group].0
    }

    /// The functions in `group`.
    pub fn functions(&self, group: usize) -> impl ExactSizeIterator<Item = &'a (String, Body)> {
        self.groups[group].1.iter().map(|index| &self.bodies[*index])
    }

    /// Mach-O's line tables are collected from the object with the code, so
    /// there a group has its positions, and its key too.
    pub fn holds_lines(&self) -> bool {
        self.debug && self.isa.triple().binary_format == target_lexicon::BinaryFormat::Macho
    }

    fn needs(
        &self,
        settings: &str,
        members: &Members,
        functions: &HashMap<&'a str, usize>,
        externs: &HashMap<&'a str, &'a Extern>,
        user_drops: &HashMap<Type, &'a str>,
    ) -> Needs<'a> {
        let mut key = Fingerprint::new();
        key.text(settings);
        for index in members {
            let (name, body) = &self.bodies[*index];
            key.text(name);
            key.body(body, |span| self.locator.locate(span).is_some());
            if self.holds_lines() {
                self.hash_lines(&mut key, body);
            }
        }
        let mut imports = BTreeMap::new();
        let mut used_externs = Vec::new();
        for name in key.functions().clone() {
            if let Some(index) = functions.get(name.as_str()) {
                if !members.contains(index) {
                    let (name, body) = &self.bodies[*index];
                    imports.insert(name.as_str(), body);
                }
            } else if let Some(item) = externs.get(name.as_str()) {
                used_externs.push(*item);
            }
        }
        for (name, body) in &imports {
            key.text(name);
            // Whoever makes a generator lays out its block, which depends on
            // all of the resume function.
            if body.generator_params.is_some() {
                key.number(1);
                key.body(body, |_| false);
            } else {
                key.number(0);
                key.signature(body);
            }
        }
        for (name, params, return_ty) in &used_externs {
            key.text(name);
            key.number(params.len() as u64);
            params.iter().for_each(|param| key.ty(param));
            key.ty(return_ty);
        }
        key.ty(&Type::String);
        let mut drops = HashMap::new();
        let mut next = 0;
        while let Some(ty) = key.types().get(next).cloned() {
            next += 1;
            if unresolved(&ty) {
                continue;
            }
            self.layouts.fingerprint(&ty, &mut key);
            next_types(&ty, self.layouts).iter().for_each(|ty| key.ty(ty));
            let canonical = self.layouts.canonical(&ty);
            let Some(&name) = user_drops.get(&canonical) else { continue };
            key.text(name);
            let (name, body) = &self.bodies[functions[name]];
            if !members.iter().any(|index| self.bodies[*index].0 == *name) {
                imports.insert(name, body);
            }
            drops.insert(canonical, name.as_str());
        }
        Needs { key: key.finish(), imports: imports.into_iter().collect(), externs: used_externs, user_drops: drops }
    }

    fn hash_lines(&self, key: &mut Fingerprint, body: &Body) {
        for span in Positions::of(body).spans() {
            let (file, line, column) = self.locator.locate(*span).unwrap_or_default();
            key.text(file);
            key.number(u64::from(line));
            key.number(u64::from(column));
        }
    }

    fn module(&self) -> Result<ObjectModule, String> {
        let mut builder =
            cranelift_object::ObjectBuilder::new(self.isa.clone(), "paco", cranelift_module::default_libcall_names())
                .map_err(|error| error.to_string())?;
        // A section per function lets `--gc-sections` drop the ones nothing
        // calls, and the parts of the runtime only they use.
        let elf = self.isa.triple().binary_format == target_lexicon::BinaryFormat::Elf;
        builder.per_function_section(elf).per_data_object_section(elf);
        Ok(ObjectModule::new(builder))
    }

    /// Generates the code of `group`.
    pub fn generate(&self, group: usize) -> Result<Code, String> {
        let (_, members, needs) = &self.groups[group];
        let mut module = self.module()?;
        let bodies: Vec<_> =
            members.iter().map(|index| (self.bodies[*index].0.as_str(), &self.bodies[*index].1)).collect();
        let mut panics = PanicData { locator: Some(&self.locator), debug: self.debug, ..PanicData::default() };
        define_all(
            &mut module,
            &bodies,
            &needs.imports,
            &needs.externs,
            self.layouts,
            Some(&needs.user_drops),
            &mut panics,
        )?;
        let mut product = module.finish();
        let (ids, functions): (Vec<_>, Vec<_>) = panics.functions.into_iter().unzip();
        let holds_lines = self.holds_lines();
        if holds_lines {
            let positions: Vec<_> = bodies.iter().map(|(_, body)| Positions::of(body)).collect();
            let lines = self.lines(positions.iter().map(Positions::spans).zip(&functions));
            debug::emit(&mut product, &ids.into_iter().zip(lines).collect::<Vec<_>>())?;
        }
        let mut object = product.emit().map_err(|error| error.to_string())?;
        if holds_lines {
            debug::place_macho_debug_addresses(&mut object)?;
        }
        Ok(Code { object, functions })
    }

    /// The lines of each function, for its line table.
    fn lines<'f>(
        &self,
        functions: impl Iterator<Item = (&'f [Span], &'f FunctionCode)>,
    ) -> Vec<debug::FunctionLines<'_>> {
        functions
            .map(|(spans, code)| {
                let place = |(offset, position): &(u32, u32)| {
                    Some((*offset, self.locator.locate(*spans.get(*position as usize)?)?))
                };
                debug::FunctionLines { size: code.size, rows: code.rows.iter().filter_map(place).collect() }
            })
            .collect()
    }

    /// The object with the positions of the whole program: the tables that
    /// panics read, and the debug information. `functions` has them all, group
    /// by group and each in the order of [`Groups::functions`].
    pub fn positions(&self, functions: &[Placed<'_>]) -> Result<Vec<u8>, String> {
        let failed = |error: cranelift_module::ModuleError| format!("failed to write the positions: {error}");
        let mut module = self.module()?;
        let mut files = HashMap::new();
        for (name, spans, code) in functions {
            if code.panics.is_empty() {
                continue;
            }
            let mut table = DataDescription::new();
            let mut bytes = Vec::with_capacity(code.panics.len() * LOCATION_SIZE);
            for position in &code.panics {
                let span = spans.get(*position as usize).or(spans.first());
                let place = span.and_then(|span| self.locator.locate(*span));
                let (file, line, column) = place.ok_or_else(|| format!("`{name}` panics at an unknown place"))?;
                let file = match files.get(file) {
                    Some(id) => *id,
                    None => *files.entry(file).or_insert(PanicData::c_string(&mut module, file)),
                };
                let file = module.declare_data_in_data(file, &mut table);
                table.write_data_addr(bytes.len() as u32, file, 0);
                bytes.extend([0; 8]);
                bytes.extend(line.to_le_bytes());
                bytes.extend(column.to_le_bytes());
            }
            table.define(bytes.into_boxed_slice());
            table.set_align(8);
            let id = module.declare_data(&table_symbol(name), Linkage::Hidden, false, false).map_err(failed)?;
            module.define_data(id, &table).map_err(failed)?;
        }
        let mut ids = Vec::new();
        if self.debug && !self.holds_lines() {
            let signature = module.make_signature();
            for (name, ..) in functions {
                ids.push(module.declare_function(name, Linkage::Import, &signature).map_err(failed)?);
            }
        }
        let mut product = module.finish();
        if !ids.is_empty() {
            let lines = self.lines(functions.iter().map(|(_, spans, code)| (*spans, *code)));
            debug::emit(&mut product, &ids.into_iter().zip(lines).collect::<Vec<_>>())?;
        }
        product.emit().map_err(|error| error.to_string())
    }
}

/// Which functions are in each group, without the groups that have none.
fn members(bodies: &[(String, Body)], part: Option<Part<'_>>) -> Vec<(u32, Members)> {
    let count = part.map_or_else(|| group_count(bodies.len()), |part| part.count);
    let mut groups = vec![Members::new(); count as usize];
    for (index, (name, _)) in bodies.iter().enumerate() {
        let group = group_of(name, count);
        if part.is_none_or(|part| part.groups.contains(&group)) {
            groups[group as usize].push(index);
        }
    }
    let mut seen = HashSet::new();
    for group in &mut groups {
        group.retain(|index| seen.insert(bodies[*index].0.as_str()));
        group.sort_by_key(|index| bodies[*index].0.as_str());
    }
    (0..).zip(groups).filter(|(_, group)| !group.is_empty()).collect()
}
