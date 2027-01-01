//! The interface both codegen backends implement.

use crate::{Body, Profile};

/// What to generate code for: a target triple (`None` for the host) and the
/// build profile, which picks the optimization level.
#[derive(Clone, Debug)]
pub struct Target {
    pub triple: Option<String>,
    pub profile: Profile,
}

/// The bytes of a relocatable object file for [`Target`].
pub type ObjectFile = Vec<u8>;

/// The symbol a compiled program's `main` is exported as; the runtime's
/// own `main` calls it.
pub const ENTRY_SYMBOL: &str = "__paco_entry";

/// An `i8` the code generators emit next to [`ENTRY_SYMBOL`]: 1 when it
/// returns an exit code, 0 when it returns `()`.
pub const ENTRY_RETURNS_VALUE_SYMBOL: &str = "__paco_entry_returns_value";

/// The texts of the panics that generated code raises by itself.
pub const PANIC_MESSAGES: [&str; 10] = [
    "negative slice length",
    "division by zero",
    "remainder by zero",
    "attempt to divide with overflow",
    "attempt to add with overflow",
    "attempt to subtract with overflow",
    "attempt to multiply with overflow",
    "attempt to negate with overflow",
    "attempt to shift left with overflow",
    "attempt to shift right with overflow",
];

/// The builtins a call to which becomes a call to the runtime's `paco_<name>`.
pub const RUNTIME_INTRINSICS: [&str; 82] = [
    "string_len_bytes",
    "string_next_char_boundary",
    "string_char_at",
    "string_byte_at",
    "string_slice_utf8",
    "fs_read_to_string",
    "fs_write_string",
    "stdin_read_to_string",
    "stdin_read_line",
    "stderr_write",
    "stdout_write_string",
    "stdout_write_bytes",
    "stdout_flush",
    "stderr_write_string",
    "string_concat",
    "string_join",
    "string_join_borrowed",
    "int_to_string",
    "uint_to_string",
    "bool_to_string",
    "float_to_string",
    "float_to_fixed",
    "char_to_string",
    "arg_count",
    "arg_at",
    "string_as_bytes",
    "string_to_bytes",
    "string_from_bytes",
    "bytes_write_string",
    "string_hash",
    "rt_hash_seed",
    "string_parse_float",
    "slice_sort",
    "rt_sleep_ns",
    "rt_monotonic_ns",
    "rt_wall_ns",
    "rt_scope_open",
    "rt_scope_select",
    "rt_scope_limit",
    "rt_scope_deadline",
    "rt_scope_cancel",
    "rt_scope_wait",
    "rt_scope_close",
    "rt_cancelled",
    "rt_next_stack",
    "rt_wait_fd",
    "rt_exit",
    "rt_tcp_listen",
    "rt_tcp_port",
    "rt_tcp_stop_listening",
    "rt_tcp_connect",
    "rt_tcp_accept",
    "rt_tcp_read",
    "rt_tcp_read_string",
    "rt_tcp_write",
    "rt_tcp_set_deadline",
    "rt_tcp_close",
    "rt_tls_start",
    "rt_fs_read",
    "rt_fs_write",
    "rt_fs_list",
    "rt_fs_create_dir",
    "rt_fs_create_new_dir",
    "rt_fs_remove_file",
    "rt_fs_remove_dir_all",
    "rt_fs_rename",
    "rt_fs_metadata",
    "rt_fs_canonical",
    "rt_fs_set_executable",
    "rt_process_run",
    "rt_process_replace",
    "rt_env_var",
    "rt_env_current_dir",
    "rt_env_current_exe",
    "rt_env_os",
    "rt_env_arch",
    "rt_path_join",
    "rt_path_is_absolute",
    "rt_path_part",
    "rt_path_split_list",
    "rt_os_error_kind",
    "rt_os_error_message",
];

pub trait Backend {
    fn lower_body(&mut self, name: &str, body: &Body) -> Result<(), String>;
    /// Declares a body another object file defines, so calls to it link.
    fn declare_body(&mut self, name: &str, body: &Body) -> Result<(), String>;
    fn finish(self, target: &Target) -> Result<ObjectFile, String>;
}

/// Resolves spans to `(file, line, column)`, 1-based, with a line index per
/// file.
pub struct SourceLocator<'a> {
    sources: &'a paco_span::SourceMap,
    lines: std::cell::RefCell<std::collections::HashMap<paco_span::FileId, std::rc::Rc<Vec<usize>>>>,
}

impl<'a> SourceLocator<'a> {
    pub fn new(sources: &'a paco_span::SourceMap) -> Self {
        Self { sources, lines: Default::default() }
    }

    pub fn locate(&self, span: paco_span::Span) -> Option<(&'a str, u32, u32)> {
        let span = self.sources.in_file(span)?;
        let file = span.file_id();
        let text = self.sources.source(file)?;
        let name = self.sources.file_name(file)?;
        let starts = self
            .lines
            .borrow_mut()
            .entry(file)
            .or_insert_with(|| {
                std::rc::Rc::new(
                    std::iter::once(paco_span::mark_len(text))
                        .chain(text.match_indices('\n').map(|(index, _)| index + 1))
                        .collect(),
                )
            })
            .clone();
        // A span of the compiler's own can start before the first line does.
        let offset = span.start().min(text.len()).max(starts[0]);
        let line = starts.partition_point(|start| *start <= offset);
        let column = text.get(starts[line - 1]..offset)?.chars().count() + 1;
        Some((name, line as u32, column as u32))
    }
}

/// The size of a location table's entry: the address of a NUL-terminated
/// file name, a line and a column. `PacoLocation` in `paco-runtime-ffi` has
/// the same layout.
pub const LOCATION_SIZE: usize = 16;

/// The places one function can panic at, in the order its code uses them.
/// Code refers to one by its index, so moving a function to other lines
/// changes its table and not its code (#440). `F` is how a backend refers to
/// a file name.
pub struct LocationTable<F> {
    entries: Vec<(F, u32, u32)>,
    indices: std::collections::HashMap<(F, u32, u32), usize>,
}

impl<F> Default for LocationTable<F> {
    fn default() -> Self {
        Self { entries: Vec::new(), indices: Default::default() }
    }
}

impl<F: Copy + Eq + std::hash::Hash> LocationTable<F> {
    /// The index of an entry, which is added if it is new.
    pub fn index(&mut self, file: F, line: u32, column: u32) -> usize {
        let entry = (file, line, column);
        *self.indices.entry(entry).or_insert_with(|| {
            self.entries.push(entry);
            self.entries.len() - 1
        })
    }

    pub fn entries(&self) -> &[(F, u32, u32)] {
        &self.entries
    }
}
