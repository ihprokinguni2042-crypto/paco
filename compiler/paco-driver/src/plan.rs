//! What a build keeps for the next one to go past the bodies that didn't
//! change (architecture.md §18.4): which functions the program has, what each
//! asks for, where its code refers to, and the key of each group of functions.
//!
//! An edit inside of bodies changes the groups of the functions they are of,
//! and of the instances the program starts or stops using. Only the functions
//! of those groups are read, checked and lowered. The rest of the program is
//! what is written here.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::Range;

use paco_mir::{Body, Positions};
use paco_span::{Definition, FileId, SourceMap, Span};
use paco_types::{ConstExpr, Dim, FloatWidth, IntWidth, Type};
use twox_hash::xxhash3_128::Hasher;

/// A generic function with its arguments, or another function with none.
pub type Instance = (String, Vec<Type>);

/// A function of the program.
#[derive(Clone, Debug, PartialEq)]
pub struct Origin {
    pub instance: Instance,
    /// The definition that its body is in.
    pub definition: Definition,
    /// The program has its code whatever calls it.
    pub is_root: bool,
    /// The function, then what was outlined from it. Empty when no root reaches
    /// it: it was lowered only for the errors in it.
    pub symbols: Vec<Symbol>,
    /// The instances it needs, by their place in [`Plan::origins`].
    pub requests: Vec<usize>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Symbol {
    pub name: String,
    /// See [`Positions`].
    pub spans: Vec<Span>,
}

/// The text from the start of a definition to the last place that code refers
/// to. While it is the same, so are the places.
#[derive(Clone, Debug, PartialEq)]
struct Text {
    definition: Definition,
    len: u32,
    hash: u128,
    /// The code of another function refers to it.
    is_shared: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Plan {
    /// How many groups the program has, and the key of each that isn't empty.
    pub count: u32,
    pub keys: BTreeMap<u32, u128>,
    pub origins: Vec<Origin>,
    texts: Vec<Text>,
}

/// Where the symbols of a function are.
#[derive(Clone, Debug)]
pub enum Source {
    /// These of the bodies.
    Lowered(Range<usize>),
    /// This origin of the last plan.
    Kept(usize),
}

/// A function of an [`Outline`]: an [`Origin`] with the place of its symbols.
pub struct Traced {
    pub instance: Instance,
    pub definition: Definition,
    pub is_root: bool,
    pub requests: Vec<usize>,
    pub source: Source,
}

/// The functions of a program that was lowered, or some of them.
pub struct Outline {
    pub origins: Vec<Traced>,
    /// The groups to generate, unless it is all of them.
    pub affected: Option<BTreeSet<u32>>,
}

impl Outline {
    /// Takes the code from the functions that no root reaches. Says which of
    /// the `count` bodies are left.
    pub fn leave_out(&mut self, count: usize) -> Vec<bool> {
        let roots = (0..self.origins.len()).filter(|place| self.origins[*place].is_root);
        let is_reached = reached(self.origins.len(), roots, |place| &self.origins[place].requests);
        let mut is_left = vec![true; count];
        for (origin, _) in self.origins.iter_mut().zip(is_reached).filter(|(_, is_reached)| !is_reached) {
            if let Source::Lowered(range) = std::mem::replace(&mut origin.source, Source::Lowered(0..0)) {
                is_left[range].fill(false);
            }
        }
        let mut places = vec![0];
        for is_left in &is_left {
            places.push(places[places.len() - 1] + usize::from(*is_left));
        }
        for origin in &mut self.origins {
            if let Source::Lowered(range) = &mut origin.source {
                *range = places[range.start]..places[range.end];
            }
        }
        is_left
    }
}

/// Which of `count` functions `roots` reach, by what each requests.
pub fn reached<'r>(
    count: usize,
    roots: impl Iterator<Item = usize>,
    requests: impl Fn(usize) -> &'r [usize],
) -> Vec<bool> {
    let mut is_reached = vec![false; count];
    let mut pending: Vec<usize> = roots.collect();
    while let Some(place) = pending.pop() {
        if !std::mem::replace(&mut is_reached[place], true) {
            pending.extend(requests(place));
        }
    }
    is_reached
}

impl Plan {
    /// The plan of `outline`, whose keys aren't there yet. `None` when two
    /// functions have the same symbol.
    pub fn new(outline: Outline, bodies: &[(String, Body)], last: Option<&Self>, sources: &SourceMap) -> Option<Self> {
        let symbols = |source: &Source| match source {
            Source::Kept(origin) => last.map(|last| last.origins[*origin].symbols.clone()).unwrap_or_default(),
            Source::Lowered(range) => bodies[range.clone()]
                .iter()
                .map(|(name, body)| Symbol { name: name.clone(), spans: Positions::of(body).spans().to_vec() })
                .collect(),
        };
        let origins: Vec<Origin> = outline
            .origins
            .into_iter()
            .map(|Traced { instance, definition, is_root, requests, source }| {
                let symbols = symbols(&source);
                Origin { instance, definition, is_root, symbols, requests }
            })
            .collect();
        let mut names = HashSet::new();
        if !origins.iter().flat_map(|origin| &origin.symbols).all(|symbol| names.insert(symbol.name.as_str())) {
            return None;
        }
        let count = paco_codegen_cranelift::group_count(names.len());
        let texts = texts(&origins, sources);
        Some(Self { count, keys: BTreeMap::new(), origins, texts })
    }

    /// The symbols of each group, in the order its object has them.
    pub fn groups(&self) -> BTreeMap<u32, Vec<&Symbol>> {
        let mut groups: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for symbol in self.origins.iter().flat_map(|origin| &origin.symbols) {
            groups.entry(paco_codegen_cranelift::group_of(&symbol.name, self.count)).or_default().push(symbol);
        }
        groups.values_mut().for_each(|group| group.sort_by_key(|symbol| symbol.name.as_str()));
        groups
    }

    /// The functions with code in the groups of `changed`.
    pub fn beside(&self, changed: &HashSet<Definition>) -> HashSet<Definition> {
        if changed.is_empty() {
            return HashSet::new();
        }
        let groups = |origin: &Origin| -> Vec<u32> {
            let group = |symbol: &Symbol| paco_codegen_cranelift::group_of(&symbol.name, self.count);
            origin.symbols.iter().map(group).collect()
        };
        let origins: Vec<_> = self.origins.iter().map(|origin| (origin.definition, groups(origin))).collect();
        let is_changed = |(definition, _): &&(Definition, Vec<u32>)| changed.contains(definition);
        let affected: HashSet<u32> =
            origins.iter().filter(is_changed).flat_map(|(_, groups)| groups).copied().collect();
        let is_beside = |(_, groups): &&(Definition, Vec<u32>)| groups.iter().any(|group| affected.contains(group));
        origins.iter().filter(is_beside).map(|(definition, _)| *definition).collect()
    }

    /// Whether what this says is right for a program where only the bodies of
    /// `changed` are other ones.
    pub fn holds(&self, changed: &HashSet<Definition>, sources: &SourceMap) -> bool {
        self.texts.iter().all(|text| {
            if changed.contains(&text.definition) {
                return !text.is_shared;
            }
            text_of(text.definition, text.len, sources).is_some_and(|found| Hasher::oneshot(found) == text.hash)
        })
    }

    pub fn encode(&self, out: &mut Vec<u8>) {
        let mut out = Writer(out);
        out.number(self.count);
        out.list(self.keys.iter(), |out, (group, key)| {
            out.number(*group);
            out.0.extend(key.to_le_bytes());
        });
        out.list(self.origins.iter(), |out, origin| {
            out.text(&origin.instance.0);
            out.list(origin.instance.1.iter(), Writer::ty);
            out.definition(origin.definition);
            out.number(u32::from(origin.is_root));
            out.list(origin.symbols.iter(), |out, symbol| {
                out.text(&symbol.name);
                out.list(symbol.spans.iter(), |out, span| {
                    out.definition(span.anchor());
                    out.number(span.start() as u32);
                });
            });
            out.list(origin.requests.iter(), |out, origin| out.number(*origin as u32));
        });
        out.list(self.texts.iter(), |out, text| {
            out.definition(text.definition);
            out.number(text.len);
            out.0.extend(text.hash.to_le_bytes());
            out.number(u32::from(text.is_shared));
        });
    }

    /// What [`Plan::encode`] wrote, or `None` for anything else.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut read = Reader(bytes);
        let count = read.number()?;
        let keys = read.list(|read| Some((read.number()?, read.wide()?)))?;
        let origins: Vec<_> = read.list(|read| {
            Some(Origin {
                instance: (read.text()?, read.list(Reader::ty)?),
                definition: read.definition()?,
                is_root: read.number()? != 0,
                symbols: read.list(|read| {
                    let name = read.text()?;
                    let spans = read.list(|read| Some(Span::at(read.definition()?, read.number()? as usize)))?;
                    Some(Symbol { name, spans })
                })?,
                requests: read.list(|read| Some(read.number()? as usize))?,
            })
        })?;
        let texts = read.list(|read| {
            let (definition, len) = (read.definition()?, read.number()?);
            Some(Text { definition, len, hash: read.wide()?, is_shared: read.number()? != 0 })
        })?;
        let known = origins.len();
        let is_whole = read.0.is_empty()
            && count.is_power_of_two()
            && origins.iter().all(|origin| origin.requests.iter().all(|at| *at < known));
        is_whole.then(|| Self { count, keys: keys.into_iter().collect(), origins, texts })
    }
}

/// The first `len` bytes of `definition`.
fn text_of(definition: Definition, len: u32, sources: &SourceMap) -> Option<&[u8]> {
    let start = sources.in_file(Span::at(definition, 0))?.start();
    sources.source(definition.file())?.as_bytes().get(start..start + len as usize)
}

fn texts(origins: &[Origin], sources: &SourceMap) -> Vec<Text> {
    let mut lengths: HashMap<Definition, (u32, bool)> = HashMap::new();
    for origin in origins {
        for span in origin.symbols.iter().flat_map(|symbol| &symbol.spans) {
            let (len, is_shared) = lengths.entry(span.anchor()).or_default();
            *len = (*len).max(span.start() as u32);
            *is_shared |= span.anchor() != origin.definition;
        }
    }
    let text = |(definition, (len, is_shared))| {
        let hash = Hasher::oneshot(text_of(definition, len, sources)?);
        Some(Text { definition, len, hash, is_shared })
    };
    lengths.into_iter().filter_map(text).collect()
}

/// Whether `ty` means the same in another process, which the number of an
/// interned dimension doesn't.
pub fn can_encode(ty: &Type) -> bool {
    let all = |items: &[Type]| items.iter().all(can_encode);
    match ty {
        Type::Struct(_, items) | Type::Enum(_, items) | Type::Tuple(items) | Type::Array(items) | Type::Pack(items) => {
            all(items)
        }
        Type::Borrow { ty, .. } | Type::RawPointer { ty, .. } | Type::Slice(ty) => can_encode(ty),
        Type::Fn(params, ret, ..) => all(params) && can_encode(ret),
        Type::Dim(Dim::Const(expr)) => expr.as_lit().is_some(),
        Type::Generic(_) | Type::TypeValue(_) | Type::Code | Type::Spread(_) | Type::Unknown | Type::Error => false,
        Type::Int(_)
        | Type::Float(_)
        | Type::Bool
        | Type::String
        | Type::Char
        | Type::Unit
        | Type::Never
        | Type::Dyn(_)
        | Type::Dim(Dim::Dyn) => true,
    }
}

struct Writer<'o>(&'o mut Vec<u8>);

impl Writer<'_> {
    fn number(&mut self, number: u32) {
        self.0.extend(number.to_le_bytes());
    }

    fn text(&mut self, text: &str) {
        self.number(text.len() as u32);
        self.0.extend(text.as_bytes());
    }

    fn definition(&mut self, definition: Definition) {
        self.number(definition.file().index() as u32);
        self.number(definition.index());
    }

    fn list<T>(&mut self, items: impl ExactSizeIterator<Item = T>, mut each: impl FnMut(&mut Self, T)) {
        self.number(items.len() as u32);
        items.for_each(|item| each(self, item));
    }

    /// A type that [`can_encode`] accepts.
    fn ty(&mut self, ty: &Type) {
        match ty {
            Type::Bool => self.number(0),
            Type::String => self.number(1),
            Type::Char => self.number(2),
            Type::Unit => self.number(3),
            Type::Never => self.number(4),
            Type::Int(width) => {
                self.number(5);
                self.text(width.name());
            }
            Type::Float(width) => {
                self.number(6);
                self.text(width.name());
            }
            Type::Struct(name, args) => {
                self.number(7);
                self.text(name);
                self.list(args.iter(), Self::ty);
            }
            Type::Enum(name, args) => {
                self.number(8);
                self.text(name);
                self.list(args.iter(), Self::ty);
            }
            Type::Borrow { mutable, ty } => {
                self.number(9 + u32::from(*mutable));
                self.ty(ty);
            }
            Type::RawPointer { mutable, ty } => {
                self.number(11 + u32::from(*mutable));
                self.ty(ty);
            }
            Type::Dyn(name) => {
                self.number(13);
                self.text(name);
            }
            Type::Slice(ty) => {
                self.number(14);
                self.ty(ty);
            }
            Type::Tuple(items) => {
                self.number(15);
                self.list(items.iter(), Self::ty);
            }
            Type::Array(items) => {
                self.number(16);
                self.list(items.iter(), Self::ty);
            }
            Type::Pack(items) => {
                self.number(17);
                self.list(items.iter(), Self::ty);
            }
            Type::Fn(params, ret, abi, is_unsafe, is_move) => {
                self.number(18);
                self.list(params.iter(), Self::ty);
                self.ty(ret);
                self.list(abi.as_slice().iter(), |out, abi| out.text(abi));
                self.number(u32::from(*is_unsafe) | u32::from(*is_move) << 1);
            }
            Type::Dim(Dim::Dyn) => self.number(19),
            Type::Dim(Dim::Const(expr)) => {
                self.number(20);
                self.0.extend(expr.as_lit().unwrap_or_default().to_le_bytes());
            }
            Type::Generic(_) | Type::TypeValue(_) | Type::Code | Type::Spread(_) | Type::Unknown | Type::Error => {
                unreachable!("`can_encode` refuses `{}`", ty.name())
            }
        }
    }
}

struct Reader<'b>(&'b [u8]);

impl Reader<'_> {
    fn array<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (bytes, rest) = self.0.split_first_chunk()?;
        self.0 = rest;
        Some(*bytes)
    }

    fn number(&mut self) -> Option<u32> {
        self.array().map(u32::from_le_bytes)
    }

    fn wide(&mut self) -> Option<u128> {
        self.array().map(u128::from_le_bytes)
    }

    fn text(&mut self) -> Option<String> {
        let len = self.number()? as usize;
        let (text, rest) = self.0.split_at_checked(len)?;
        self.0 = rest;
        String::from_utf8(text.to_vec()).ok()
    }

    fn definition(&mut self) -> Option<Definition> {
        Some(Definition::new(FileId::new(self.number()?), self.number()?))
    }

    fn list<T>(&mut self, mut each: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        (0..self.number()?).map(|_| each(self)).collect()
    }

    fn ty(&mut self) -> Option<Type> {
        let boxed = |this: &mut Self| this.ty().map(Box::new);
        Some(match self.number()? {
            0 => Type::Bool,
            1 => Type::String,
            2 => Type::Char,
            3 => Type::Unit,
            4 => Type::Never,
            5 => Type::Int(IntWidth::from_name(&self.text()?)?),
            6 => Type::Float(FloatWidth::from_name(&self.text()?)?),
            7 => Type::Struct(self.text()?, self.list(Self::ty)?),
            8 => Type::Enum(self.text()?, self.list(Self::ty)?),
            kind @ (9 | 10) => Type::Borrow { mutable: kind == 10, ty: boxed(self)? },
            kind @ (11 | 12) => Type::RawPointer { mutable: kind == 12, ty: boxed(self)? },
            13 => Type::Dyn(self.text()?),
            14 => Type::Slice(boxed(self)?),
            15 => Type::Tuple(self.list(Self::ty)?),
            16 => Type::Array(self.list(Self::ty)?),
            17 => Type::Pack(self.list(Self::ty)?),
            18 => {
                let (params, ret, abi) = (self.list(Self::ty)?, boxed(self)?, self.list(Self::text)?);
                let flags = self.number()?;
                Type::Fn(params, ret, abi.into_iter().next(), flags & 1 != 0, flags & 2 != 0)
            }
            19 => Type::Dim(Dim::Dyn),
            20 => Type::Dim(Dim::Const(ConstExpr::lit(self.array().map(i64::from_le_bytes)?))),
            _ => return None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_a_build_keeps_reads_back() {
        let boxed = |ty: Type| Box::new(ty);
        let types = vec![
            Type::Bool,
            Type::String,
            Type::Char,
            Type::Unit,
            Type::Never,
            Type::Int(IntWidth::I32),
            Type::Float(FloatWidth::F64),
            Type::Struct("Vec".to_string(), vec![Type::Enum("Option".to_string(), vec![Type::Bool])]),
            Type::Borrow { mutable: false, ty: boxed(Type::Bool) },
            Type::Borrow { mutable: true, ty: boxed(Type::Bool) },
            Type::RawPointer { mutable: false, ty: boxed(Type::Bool) },
            Type::RawPointer { mutable: true, ty: boxed(Type::Bool) },
            Type::Dyn("Named".to_string()),
            Type::Slice(boxed(Type::Char)),
            Type::Tuple(vec![Type::Bool, Type::Unit]),
            Type::Array(vec![Type::Bool]),
            Type::Pack(vec![Type::Char]),
            Type::Fn(vec![Type::Bool], boxed(Type::Unit), Some("C".to_string()), true, false),
            Type::Fn(Vec::new(), boxed(Type::Unit), None, false, true),
            Type::Dim(Dim::Dyn),
            Type::Dim(Dim::Const(ConstExpr::lit(-7))),
        ];
        assert!(types.iter().all(can_encode));
        let definition = Definition::new(FileId::new(3), 9);
        let symbols = vec![Symbol { name: "é".to_string(), spans: vec![Span::at(definition, 70)] }];
        let instance = ("keep".to_string(), types);
        let origin = Origin { instance, definition, is_root: true, symbols, requests: vec![0] };
        let plan = Plan {
            count: 4,
            keys: BTreeMap::from([(0, 1), (3, u128::MAX)]),
            origins: vec![origin],
            texts: vec![Text { definition, len: 70, hash: 5, is_shared: true }],
        };
        let mut bytes = Vec::new();
        plan.encode(&mut bytes);
        assert_eq!(Plan::decode(&bytes), Some(plan));
        for end in 0..bytes.len() {
            assert_eq!(Plan::decode(&bytes[..end]), None);
        }
    }
}
