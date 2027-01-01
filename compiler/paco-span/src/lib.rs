//! Source identity and byte-span utilities shared by compiler crates.

mod node;

use std::collections::HashMap;
use std::fmt;

pub use node::{Node, NodeMap, NodeSet};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct FileId(u32);

impl FileId {
    pub const ROOT: Self = Self(0);

    pub fn new(index: u32) -> Self {
        Self(index)
    }

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// A definition of a file: a function, a method, a type, a trait, the header
/// of a `methods` block or a constant. Zero is the file itself, for what is
/// outside of every definition.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Definition {
    file: FileId,
    index: u32,
}

impl Definition {
    /// What a derive generates is numbered from here, after everything that
    /// can be in a file.
    pub const FIRST_GENERATED: u32 = 1 << 31;

    pub fn new(file: FileId, index: u32) -> Self {
        Self { file, index }
    }

    pub fn file(self) -> FileId {
        self.file
    }

    pub fn index(self) -> u32 {
        self.index
    }
}

/// A node of a definition's syntax tree. The nodes of a definition are
/// numbered from zero in source order, whatever else its file has.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct NodeId {
    pub definition: Definition,
    pub index: u32,
}

/// A range of bytes, counted from the first byte of the definition it is in,
/// so it stays the same when the definition moves in its file. A
/// [`SourceMap`] turns it into a position of the file.
///
/// The span of a syntax node also has the node's number. It isn't part of
/// the position: two spans are equal when they cover the same bytes.
#[derive(Clone, Copy)]
pub struct Span {
    anchor: Definition,
    start: u32,
    end: u32,
    /// Two fields rather than an `Option<NodeId>`, which would make every
    /// syntax node larger. `UNNUMBERED` when it isn't a node's.
    node_definition: Definition,
    node: u32,
}

const UNNUMBERED: u32 = u32::MAX;

impl fmt::Debug for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Span {{ {}.{}:{}..{} }}", self.anchor.file.0, self.anchor.index, self.start, self.end)
    }
}

impl PartialEq for Span {
    fn eq(&self, other: &Self) -> bool {
        (self.anchor, self.start, self.end) == (other.anchor, other.start, other.end)
    }
}

impl Eq for Span {}

impl std::hash::Hash for Span {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (self.anchor, self.start, self.end).hash(state);
    }
}

fn offset(value: usize) -> u32 {
    u32::try_from(value).unwrap_or(u32::MAX)
}

impl Span {
    /// The bytes `start..end` of a file.
    pub fn new(file_id: FileId, start: usize, end: usize) -> Self {
        let anchor = Definition::new(file_id, 0);
        Self { anchor, start: offset(start), end: offset(end), node_definition: anchor, node: UNNUMBERED }
    }

    /// The place `start` bytes after the start of `definition`.
    pub fn at(definition: Definition, start: usize) -> Self {
        Self { anchor: definition, ..Self::new(definition.file, start, start) }
    }

    pub fn new_root(start: usize, end: usize) -> Self {
        Self::new(FileId::ROOT, start, end)
    }

    /// Other bytes, counted from the same place.
    pub fn with_range(self, start: usize, end: usize) -> Self {
        Self { start: offset(start), end: offset(end), node: UNNUMBERED, ..self }
    }

    /// The same bytes of the file, counted from the byte `base`, where
    /// `definition` starts.
    pub fn placed_in(self, definition: Definition, base: usize) -> Self {
        Self { anchor: definition, start: self.start - offset(base), end: self.end - offset(base), ..self }
    }

    pub fn numbered(self, node: NodeId) -> Self {
        Self { node_definition: node.definition, node: node.index, ..self }
    }

    pub fn file_id(self) -> FileId {
        self.anchor.file
    }

    /// The definition the bytes are counted from.
    pub fn anchor(self) -> Definition {
        self.anchor
    }

    pub fn start(self) -> usize {
        self.start as usize
    }

    pub fn end(self) -> usize {
        self.end as usize
    }

    pub fn is_empty(self) -> bool {
        self.start == self.end
    }
}

/// A 1-based position; the column counts bytes, like every other offset.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LineColumn {
    pub line: usize,
    pub column: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Location {
    pub file_id: FileId,
    pub file_name: String,
    pub start: LineColumn,
    pub end: LineColumn,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SourceMapError {
    UnknownFile(FileId),
    UnknownDefinition(Definition),
    InvalidSpan { start: usize, end: usize, len: usize },
}

impl fmt::Display for SourceMapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownFile(file_id) => write!(f, "unknown file id {}", file_id.index()),
            Self::UnknownDefinition(definition) => {
                write!(f, "unknown definition {} of file id {}", definition.index, definition.file.index())
            }
            Self::InvalidSpan { start, end, len } => {
                write!(f, "invalid span {start}..{end} for source length {len}")
            }
        }
    }
}

impl std::error::Error for SourceMapError {}

#[derive(Clone, Debug, Eq, PartialEq)]
struct SourceFile {
    name: String,
    text: String,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SourceMap {
    files: Vec<SourceFile>,
    /// The byte of its file where each definition starts.
    definitions: HashMap<Definition, usize>,
}

impl SourceMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_file(&mut self, name: impl Into<String>, text: impl Into<String>) -> FileId {
        let id = FileId::new(self.files.len() as u32);
        self.files.push(SourceFile { name: name.into(), text: text.into() });
        id
    }

    pub fn source(&self, file_id: FileId) -> Option<&str> {
        self.files.get(file_id.index()).map(|file| file.text.as_str())
    }

    pub fn file_name(&self, file_id: FileId) -> Option<&str> {
        self.files.get(file_id.index()).map(|file| file.name.as_str())
    }

    /// Remembers where definitions start, for the spans that are counted from
    /// them.
    pub fn place(&mut self, starts: impl IntoIterator<Item = (Definition, usize)>) {
        self.definitions.extend(starts);
    }

    /// `span` counted from the start of its file, or `None` when the place of
    /// its definition is unknown.
    pub fn in_file(&self, span: Span) -> Option<Span> {
        let base = if span.anchor.index == 0 { 0 } else { *self.definitions.get(&span.anchor)? };
        Some(Span::new(span.file_id(), base + span.start(), base + span.end()))
    }

    /// The text of `span`.
    pub fn text(&self, span: Span) -> Option<&str> {
        let span = self.in_file(span)?;
        self.source(span.file_id())?.get(span.start()..span.end())
    }

    pub fn location(&self, span: Span) -> Result<Location, SourceMapError> {
        let file_id = span.file_id();
        let file = self.files.get(file_id.index()).ok_or(SourceMapError::UnknownFile(file_id))?;
        let span = self.in_file(span).ok_or(SourceMapError::UnknownDefinition(span.anchor))?;
        let (start, end, len) = (span.start(), span.end(), file.text.len());
        if start > end || end > len {
            return Err(SourceMapError::InvalidSpan { start, end, len });
        }

        Ok(Location {
            file_id,
            file_name: file.name.clone(),
            start: line_column(&file.text, start),
            end: line_column(&file.text, end),
        })
    }
}

/// The bytes of the byte order mark that `source` starts with, if it has one.
/// Lines and columns count as if the mark weren't there.
pub fn mark_len(source: &str) -> usize {
    if source.starts_with('\u{feff}') { '\u{feff}'.len_utf8() } else { 0 }
}

fn line_column(source: &str, offset: usize) -> LineColumn {
    let mut line = 1;
    let mut column = 1;

    for (index, ch) in source.char_indices().skip(usize::from(mark_len(source) > 0)) {
        if index >= offset {
            break;
        }

        if ch == '\n' {
            line += 1;
            column = 1;
        } else {
            column += ch.len_utf8();
        }
    }

    LineColumn { line, column }
}
