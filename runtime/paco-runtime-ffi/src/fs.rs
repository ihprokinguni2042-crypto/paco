//! The file system intrinsics behind `stdlib::fs`. Each returns 1 and writes
//! its value where the caller's `Result<T, i64>` keeps its payload, or
//! returns 0 and writes an error code there, as the ones in `net.rs` do.

use std::ffi::c_void;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::time::UNIX_EPOCH;

use crate::helpers::{PacoStr, into_paco_bytes, paco_alloc, path_of};
use crate::net::{finish, paco_bytes};
use crate::os_error::{INVALID_UTF8, code_of};

/// Runs `operation` on `path` and writes its result to `out`.
///
/// # Safety
/// `path` must point to a valid `PacoStr`, and `out` to the payload of a
/// writable `Result<T, i64>`.
unsafe fn on_path<T>(path: *const PacoStr, out: *mut c_void, operation: impl FnOnce(&Path) -> Result<T, i64>) -> i32 {
    // SAFETY: the caller guarantees `path` points to a valid `PacoStr`.
    let path = path_of(unsafe { (*path).bytes() });
    // SAFETY: the caller guarantees `out` is the payload of a writable result.
    unsafe { finish(path.and_then(operation), out) }
}

fn coded<T>(result: io::Result<T>) -> Result<T, i64> {
    result.map_err(|error| code_of(&error))
}

/// The bytes of the file at `path`, as an owned `[]u8`.
///
/// # Safety
/// `path` must point to a valid `PacoStr`, and `out` to the payload of a
/// writable `Result<[]u8, i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_fs_read(path: *const PacoStr, out: *mut c_void) -> i32 {
    // SAFETY: the caller upholds `on_path`'s contract.
    unsafe { on_path(path, out, |path| coded(fs::read(path)).map(into_paco_bytes)) }
}

/// Writes `data` to the file at `path`, creating it or replacing what it held.
///
/// # Safety
/// `path` must point to a valid `PacoStr`, `data` to a valid `[]u8`, and
/// `out` to the payload of a writable `Result<(), i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_fs_write(path: *const PacoStr, data: *const PacoStr, out: *mut c_void) -> i32 {
    // SAFETY: the caller guarantees `data` points to a valid `[]u8`.
    let data = unsafe { (*data).bytes() };
    // SAFETY: the caller upholds `on_path`'s contract.
    unsafe { on_path(path, out, |path| coded(fs::write(path, data))) }
}

fn names(path: &Path) -> Result<Vec<String>, i64> {
    let mut names = Vec::new();
    for entry in coded(fs::read_dir(path))? {
        names.push(coded(entry)?.file_name().into_string().map_err(|_| INVALID_UTF8)?);
    }
    names.sort_unstable();
    Ok(names)
}

/// An owned `[]string` holding a copy of each of `items`.
pub(crate) fn paco_strings(items: &[String]) -> PacoStr {
    let data = paco_alloc((items.len() * size_of::<PacoStr>()).max(1)).cast::<PacoStr>();
    for (index, item) in items.iter().enumerate() {
        // SAFETY: `data` has room for `items.len()` descriptors, and the
        // allocator aligns a block for any scalar.
        unsafe { data.add(index).write(paco_bytes(item.as_bytes())) };
    }
    PacoStr { ptr: data.cast(), len: items.len() as i64 }
}

/// The names in the directory at `path`, sorted, as an owned `[]string`.
///
/// # Safety
/// `path` must point to a valid `PacoStr`, and `out` to the payload of a
/// writable `Result<[]string, i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_fs_list(path: *const PacoStr, out: *mut c_void) -> i32 {
    // SAFETY: the caller upholds `on_path`'s contract.
    unsafe { on_path(path, out, |path| names(path).map(|names| paco_strings(&names))) }
}

/// Creates the directory at `path` and the parents it lacks.
///
/// # Safety
/// `path` must point to a valid `PacoStr`, and `out` to the payload of a
/// writable `Result<(), i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_fs_create_dir(path: *const PacoStr, out: *mut c_void) -> i32 {
    let create = |path: &Path| {
        // `create_dir_all` accepts an empty path and creates nothing.
        if path.as_os_str().is_empty() { fs::create_dir(path) } else { fs::create_dir_all(path) }
    };
    // SAFETY: the caller upholds `on_path`'s contract.
    unsafe { on_path(path, out, |path| coded(create(path))) }
}

/// Creates the directory at `path`, which must not exist.
///
/// # Safety
/// `path` must point to a valid `PacoStr`, and `out` to the payload of a
/// writable `Result<(), i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_fs_create_new_dir(path: *const PacoStr, out: *mut c_void) -> i32 {
    // SAFETY: the caller upholds `on_path`'s contract.
    unsafe { on_path(path, out, |path| coded(fs::create_dir(path))) }
}

/// # Safety
/// `path` must point to a valid `PacoStr`, and `out` to the payload of a
/// writable `Result<(), i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_fs_remove_file(path: *const PacoStr, out: *mut c_void) -> i32 {
    // SAFETY: the caller upholds `on_path`'s contract.
    unsafe { on_path(path, out, |path| coded(fs::remove_file(path))) }
}

/// Removes the directory at `path` and all it holds, without following
/// symbolic links.
///
/// # Safety
/// `path` must point to a valid `PacoStr`, and `out` to the payload of a
/// writable `Result<(), i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_fs_remove_dir_all(path: *const PacoStr, out: *mut c_void) -> i32 {
    // SAFETY: the caller upholds `on_path`'s contract.
    unsafe { on_path(path, out, |path| coded(fs::remove_dir_all(path))) }
}

/// # Safety
/// `from` and `to` must point to valid `PacoStr`s, and `out` to the payload
/// of a writable `Result<(), i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_fs_rename(from: *const PacoStr, to: *const PacoStr, out: *mut c_void) -> i32 {
    // SAFETY: the caller guarantees `to` points to a valid `PacoStr`.
    let to = path_of(unsafe { (*to).bytes() });
    // SAFETY: the caller upholds `on_path`'s contract.
    unsafe { on_path(from, out, |from| coded(fs::rename(from, to?))) }
}

/// What `stdlib::fs` reads as `(i64, i64, u64)`.
#[repr(C)]
pub struct FileInfo {
    /// 1 for a file, 2 for a directory, 0 for anything else.
    kind: i64,
    len: i64,
    /// Nanoseconds since the Unix epoch, 0 for an earlier time.
    modified: u64,
}

fn info(path: &Path) -> io::Result<FileInfo> {
    let metadata = fs::metadata(path)?;
    let kind = if metadata.is_file() {
        1
    } else if metadata.is_dir() {
        2
    } else {
        0
    };
    let modified = metadata.modified()?.duration_since(UNIX_EPOCH).unwrap_or_default();
    Ok(FileInfo {
        kind,
        len: i64::try_from(metadata.len()).unwrap_or(i64::MAX),
        modified: u64::try_from(modified.as_nanos()).unwrap_or(u64::MAX),
    })
}

/// # Safety
/// `path` must point to a valid `PacoStr`, and `out` to the payload of a
/// writable `Result<(i64, i64, u64), i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_fs_metadata(path: *const PacoStr, out: *mut c_void) -> i32 {
    // SAFETY: the caller upholds `on_path`'s contract.
    unsafe { on_path(path, out, |path| coded(info(path))) }
}

/// `path` without the `\\?\` that Windows puts before a resolved path, when
/// the rest names the same file: a drive path under the 260-character limit
/// that applies without the prefix.
#[cfg(windows)]
pub(crate) fn without_verbatim_prefix(path: PathBuf) -> PathBuf {
    let Some(rest) = path.to_str().and_then(|path| path.strip_prefix(r"\\?\")) else { return path };
    let on_drive = matches!(rest.as_bytes(), [drive, b':', b'\\', ..] if drive.is_ascii_alphabetic());
    // Windows drops a trailing dot or space from a part of a plain path.
    let plain = !rest.split('\\').any(|part| part.ends_with(['.', ' ']));
    if on_drive && plain && rest.encode_utf16().count() < 260 { PathBuf::from(rest) } else { path }
}

#[cfg(not(windows))]
pub(crate) fn without_verbatim_prefix(path: PathBuf) -> PathBuf {
    path
}

/// The absolute path of `path` with symbolic links resolved.
///
/// # Safety
/// `path` must point to a valid `PacoStr`, and `out` to the payload of a
/// writable `Result<string, i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_fs_canonical(path: *const PacoStr, out: *mut c_void) -> i32 {
    let canonical = |path: &Path| {
        let path = without_verbatim_prefix(coded(fs::canonicalize(path))?);
        path.to_str().map(|path| paco_bytes(path.as_bytes())).ok_or(INVALID_UTF8)
    };
    // SAFETY: the caller upholds `on_path`'s contract.
    unsafe { on_path(path, out, canonical) }
}

#[cfg(unix)]
fn set_executable(path: &Path) -> io::Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let mode = fs::metadata(path)?.permissions().mode();
    fs::set_permissions(path, fs::Permissions::from_mode(mode | (mode & 0o444) >> 2))
}

#[cfg(not(unix))]
fn set_executable(path: &Path) -> io::Result<()> {
    fs::metadata(path).map(|_| ())
}

/// Lets everyone who can read the file at `path` run it.
///
/// # Safety
/// `path` must point to a valid `PacoStr`, and `out` to the payload of a
/// writable `Result<(), i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_fs_set_executable(path: *const PacoStr, out: *mut c_void) -> i32 {
    // SAFETY: the caller upholds `on_path`'s contract.
    unsafe { on_path(path, out, |path| coded(set_executable(path))) }
}
