use std::ffi::c_void;

use paco_runtime::text;
use std::io::Write;

use crate::os_error::{INVALID_PATH, INVALID_UTF8, code_of};

/// A Paco `string` or `[]byte` descriptor. A *valid* one has `len <= 0`, or
/// `ptr` pointing to `len` initialized bytes that nothing writes during the
/// call it is passed to.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct PacoStr {
    pub ptr: *const u8,
    pub len: i64,
}

impl PacoStr {
    /// # Safety
    /// `self` must be valid (see [`PacoStr`]) for as long as the slice lives.
    pub(crate) unsafe fn bytes(&self) -> &[u8] {
        // SAFETY: `len > 0` in this branch, so the caller guarantees `ptr`
        // points to `len` initialized bytes left unwritten while the slice lives.
        if self.len <= 0 { &[] } else { unsafe { std::slice::from_raw_parts(self.ptr, self.len as usize) } }
    }
}

/// `ptr`, an allocation of `size` bytes, after aborting the way a failed
/// Rust allocation does if the allocator returned null.
fn or_abort(ptr: *mut c_void, size: usize) -> *mut c_void {
    if ptr.is_null() {
        // A request past `isize::MAX` bytes has no `Layout`: report the largest one.
        let size = size.min(isize::MAX.unsigned_abs());
        std::alloc::handle_alloc_error(
            std::alloc::Layout::from_size_align(size, 1).unwrap_or(std::alloc::Layout::new::<u8>()),
        );
    }
    ptr
}

#[cfg(not(feature = "system-alloc"))]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[cfg(not(feature = "system-alloc"))]
unsafe extern "C" {
    #[link_name = "mi_malloc"]
    fn raw_malloc(size: usize) -> *mut c_void;
    #[link_name = "mi_calloc"]
    fn raw_calloc(count: usize, size: usize) -> *mut c_void;
    #[link_name = "mi_realloc"]
    fn raw_realloc(ptr: *mut c_void, size: usize) -> *mut c_void;
    #[link_name = "mi_free"]
    fn raw_free(ptr: *mut c_void);
    fn mi_zalloc_aligned_at(size: usize, align: usize, offset: usize) -> *mut c_void;
}

/// A zeroed block of `size` bytes whose byte `offset` is at a multiple of
/// `align`, or null.
#[cfg(not(feature = "system-alloc"))]
fn raw_calloc_aligned(size: usize, align: usize, offset: usize) -> *mut c_void {
    // SAFETY: `mi_zalloc_aligned_at` takes any arguments and returns null or
    // a fresh, zeroed block that `mi_free` releases.
    unsafe { mi_zalloc_aligned_at(size, align, offset) }
}

#[cfg(feature = "system-alloc")]
unsafe extern "C" {
    #[link_name = "malloc"]
    fn raw_malloc(size: usize) -> *mut c_void;
    #[link_name = "calloc"]
    fn raw_calloc(count: usize, size: usize) -> *mut c_void;
    #[link_name = "realloc"]
    fn raw_realloc(ptr: *mut c_void, size: usize) -> *mut c_void;
    #[link_name = "free"]
    fn libc_free(ptr: *mut c_void);
}

/// The start of the `calloc` block behind each live address that
/// `raw_calloc_aligned` returned. The start is kept inverted, so that a leak
/// checker doesn't take this table for a reference to the block.
#[cfg(feature = "system-alloc")]
static ALIGNED_BLOCKS: std::sync::Mutex<std::collections::BTreeMap<usize, usize>> =
    std::sync::Mutex::new(std::collections::BTreeMap::new());

/// A zeroed block of `size` bytes whose byte `offset` is at a multiple of
/// `align`, or null.
#[cfg(feature = "system-alloc")]
fn raw_calloc_aligned(size: usize, align: usize, offset: usize) -> *mut c_void {
    let Some(padded) = size.checked_add(align) else { return std::ptr::null_mut() };
    // SAFETY: `calloc` takes any sizes and returns null or a fresh block.
    let start = unsafe { raw_calloc(1, padded) };
    if start.is_null() {
        return start;
    }
    let padding = (start as usize + offset).wrapping_neg() & (align - 1);
    // SAFETY: `padding < align`, so the address is inside the `size + align`
    // bytes just allocated.
    let block = unsafe { start.byte_add(padding) };
    ALIGNED_BLOCKS.lock().unwrap_or_else(std::sync::PoisonError::into_inner).insert(block as usize, !(start as usize));
    block
}

/// # Safety
/// `ptr` must be null or a live block from this module's allocator.
#[cfg(feature = "system-alloc")]
unsafe fn raw_free(ptr: *mut c_void) {
    let start = ALIGNED_BLOCKS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .remove(&(ptr as usize))
        .map_or(ptr, |inverted| !inverted as *mut c_void);
    // SAFETY: `start` is `ptr` itself, or the `calloc` block it lies in,
    // which nothing else frees.
    unsafe { libc_free(start) }
}

/// A fresh block of `size` bytes, never null: the process aborts when the
/// allocator has no memory to give.
#[unsafe(no_mangle)]
pub extern "C" fn paco_alloc(size: usize) -> *mut c_void {
    // SAFETY: `malloc` takes any size and returns null or a fresh block.
    or_abort(unsafe { raw_malloc(size) }, size)
}

/// A fresh, zeroed block of `count * size` bytes, never null: the process
/// aborts when the allocator has no memory to give or `count * size`
/// overflows.
#[unsafe(no_mangle)]
pub extern "C" fn paco_calloc(count: usize, size: usize) -> *mut c_void {
    // SAFETY: `calloc` takes any sizes and returns null or a fresh, zeroed
    // block (null when `count * size` overflows).
    or_abort(unsafe { raw_calloc(count, size) }, count.saturating_mul(size))
}

/// A fresh, zeroed block of `count * size` bytes whose byte `offset` is at a
/// multiple of `align`, a power of two; `paco_free` releases it. Aborts as
/// `paco_calloc` does.
#[unsafe(no_mangle)]
pub extern "C" fn paco_calloc_aligned(count: usize, size: usize, align: usize, offset: usize) -> *mut c_void {
    let block = count.checked_mul(size).map_or(std::ptr::null_mut(), |bytes| raw_calloc_aligned(bytes, align, offset));
    or_abort(block, count.saturating_mul(size))
}

/// `ptr`'s block resized to `size` bytes, never null: the process aborts
/// when the allocator has no memory to give.
///
/// # Safety
/// `ptr` must be null or come from a `paco_*` allocation function and not
/// have been freed yet.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_realloc(ptr: *mut c_void, size: usize) -> *mut c_void {
    // At least one byte: glibc's `realloc` frees the block and returns null
    // for size 0.
    // SAFETY: the caller guarantees `ptr` is null or a live block from a
    // `paco_*` function, and those all use the allocator `raw_realloc` is from.
    or_abort(unsafe { raw_realloc(ptr, size.max(1)) }, size)
}

/// # Safety
/// `ptr` must be null or come from a `paco_*` allocation function and not
/// have been freed yet.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_free(ptr: *mut c_void) {
    if !crate::autodiff::defer_free(ptr) {
        // SAFETY: the caller guarantees `ptr` is null or a live block from a
        // `paco_*` function, and those all use the allocator `raw_free` is from.
        unsafe { raw_free(ptr) }
    }
}

/// # Safety
/// `ptr` must be null or come from a `paco_*` allocation function and not
/// have been freed yet.
pub(crate) unsafe fn raw_free_now(ptr: *mut c_void) {
    // SAFETY: as in `paco_free`, by the same guarantee from the caller.
    unsafe { raw_free(ptr) }
}

// paco-runtime owns the stdout buffer so its scheduler can flush it before waiting.
pub use paco_runtime::flush_stdout;
use paco_runtime::write_line as print_line;

/// Copies `src` to `dst`, inlining copies of up to 32 bytes: musl's
/// `memcpy` pays a `rep movs` start-up cost that dominates short strings.
///
/// # Safety
/// `dst` must be valid for `src.len()` bytes of writes and must not overlap
/// `src`.
unsafe fn copy_bytes(src: &[u8], dst: *mut u8) {
    let (len, from) = (src.len(), src.as_ptr());
    // SAFETY: every arm touches only offsets below `len`: the unaligned
    // `n`-byte accesses at `0` and `len - n` fit because `len >= n` in their
    // arm. Those offsets are inside `src` and, by the caller's guarantee,
    // inside `dst`, and the two don't overlap.
    unsafe {
        match len {
            0 => {}
            1..4 => {
                for (index, &byte) in src.iter().enumerate() {
                    dst.add(index).write(byte);
                }
            }
            4..8 => {
                dst.cast::<u32>().write_unaligned(from.cast::<u32>().read_unaligned());
                dst.add(len - 4).cast::<u32>().write_unaligned(from.add(len - 4).cast::<u32>().read_unaligned());
            }
            8..=16 => {
                dst.cast::<u64>().write_unaligned(from.cast::<u64>().read_unaligned());
                dst.add(len - 8).cast::<u64>().write_unaligned(from.add(len - 8).cast::<u64>().read_unaligned());
            }
            17..=32 => {
                dst.cast::<u128>().write_unaligned(from.cast::<u128>().read_unaligned());
                dst.add(len - 16).cast::<u128>().write_unaligned(from.add(len - 16).cast::<u128>().read_unaligned());
            }
            _ => std::ptr::copy_nonoverlapping(from, dst, len),
        }
    }
}

pub(crate) fn write_str(out: &mut PacoStr, bytes: &[u8]) {
    let size = bytes.len().max(1);
    let copy = paco_alloc(size).cast::<u8>();
    // SAFETY: `copy` is a fresh allocation of at least `bytes.len()` bytes,
    // so it is writable and doesn't overlap `bytes`.
    unsafe { copy_bytes(bytes, copy) };
    out.ptr = copy;
    out.len = bytes.len() as i64;
}

/// `bytes` as an owned `[]u8` or `string`, in the block they are in already: a
/// copy would need the memory twice.
pub(crate) fn into_paco_bytes(mut bytes: Vec<u8>) -> PacoStr {
    // Rust's allocator on Windows is not the C library's, which `system-alloc` uses.
    if bytes.is_empty() || cfg!(all(windows, feature = "system-alloc")) {
        return crate::net::paco_bytes(&bytes);
    }
    bytes.shrink_to_fit();
    let len = bytes.len() as i64;
    // `paco_free` can release this block: with either feature, Rust's global
    // allocator takes a block without alignment from the functions it uses.
    PacoStr { ptr: std::mem::ManuallyDrop::new(bytes).as_ptr(), len }
}

/// Writes into a `&mut string` the caller owns: the old value is dropped, as
/// an assignment would, before the new one is stored. The runtime's other
/// `out` parameters are uninitialized, so they keep using [`write_str`].
pub(crate) fn write_owned_str(out: &mut PacoStr, bytes: Vec<u8>) {
    if !out.ptr.is_null() {
        // SAFETY: a `&mut string` out parameter holds a live runtime string;
        // this call replaces it exactly once.
        unsafe { paco_free(out.ptr.cast_mut().cast()) };
    }
    *out = into_paco_bytes(bytes);
}

#[unsafe(no_mangle)]
pub extern "C" fn paco_print_int(value: i64) {
    print_line(text::int_to_string(value).as_bytes());
}

#[unsafe(no_mangle)]
pub extern "C" fn paco_print_uint(value: u64) {
    print_line(text::uint_to_string(value).as_bytes());
}

#[unsafe(no_mangle)]
pub extern "C" fn paco_print_bool(value: i8) {
    print_line(text::bool_to_string(value != 0).as_bytes());
}

#[unsafe(no_mangle)]
pub extern "C" fn paco_print_float(value: f64, code: i32) {
    print_line(paco_runtime::format_float_code(value, code).as_bytes());
}

#[unsafe(no_mangle)]
pub extern "C" fn paco_print_char(c: u32) {
    let (buf, len) = text::encode_char(c);
    print_line(&buf[..len]);
}

/// # Safety
/// `s` must point to a valid `PacoStr`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_print_str(s: *const PacoStr) {
    // SAFETY: the caller guarantees `s` points to a valid `PacoStr`.
    print_line(unsafe { (*s).bytes() });
}

/// # Safety
/// `s` must point to a valid `PacoStr`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_stderr_write(s: *const PacoStr) {
    flush_stdout();
    let mut err = std::io::stderr().lock();
    // SAFETY: the caller guarantees `s` points to a valid `PacoStr`.
    let _ = err.write_all(unsafe { (*s).bytes() });
    let _ = err.write_all(b"\n");
}

/// 0, or the error code of a failed write.
fn status_of(result: std::io::Result<()>) -> i32 {
    result.map_or_else(|error| code_of(&error) as i32, |()| 0)
}

/// Adds the string's bytes to the buffer `print` writes to. Returns 0 or an
/// error code.
///
/// # Safety
/// `s` must point to a valid `PacoStr`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_stdout_write_string(s: *const PacoStr) -> i32 {
    // SAFETY: the caller guarantees `s` points to a valid `PacoStr`.
    status_of(paco_runtime::write_stdout(unsafe { (*s).bytes() }))
}

/// `paco_stdout_write_string` for a `[]u8`, whose bytes need not be UTF-8.
///
/// # Safety
/// `bytes` must point to a valid `[]u8` descriptor.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_stdout_write_bytes(bytes: *const PacoStr) -> i32 {
    // SAFETY: the caller guarantees `bytes` points to a valid descriptor.
    status_of(paco_runtime::write_stdout(unsafe { (*bytes).bytes() }))
}

/// Writes out buffered stdout. Returns 0 or an error code.
#[unsafe(no_mangle)]
pub extern "C" fn paco_stdout_flush() -> i32 {
    status_of(paco_runtime::try_flush_stdout())
}

/// Writes the string's bytes to stderr, after buffered stdout. Returns 0 or an
/// error code.
///
/// # Safety
/// `s` must point to a valid `PacoStr`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_stderr_write_string(s: *const PacoStr) -> i32 {
    flush_stdout();
    // SAFETY: the caller guarantees `s` points to a valid `PacoStr`.
    let bytes = unsafe { (*s).bytes() };
    let mut err = std::io::stderr().lock();
    let stderr_fd = 2;
    status_of(paco_runtime::without_sigpipe(stderr_fd, || err.write_all(bytes)))
}

/// # Safety
/// Both arguments must point to valid `PacoStr`s.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_string_eq(a: *const PacoStr, b: *const PacoStr) -> i8 {
    // SAFETY: the caller guarantees both point to valid `PacoStr`s.
    unsafe { ((*a).bytes() == (*b).bytes()) as i8 }
}

/// `-1`, `0` or `1` as `a` orders before, equal to or after `b`, comparing
/// their bytes lexicographically.
///
/// # Safety
/// Both arguments must point to valid `PacoStr`s.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_string_cmp(a: *const PacoStr, b: *const PacoStr) -> i8 {
    // SAFETY: the caller guarantees both point to valid `PacoStr`s.
    unsafe { (*a).bytes().cmp((*b).bytes()) as i8 }
}

/// # Safety
/// `a` and `b` must point to valid `PacoStr`s and `out` to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_string_concat(a: *const PacoStr, b: *const PacoStr, out: *mut PacoStr) {
    // SAFETY: the caller guarantees `a` and `b` point to valid `PacoStr`s.
    let (a, b) = unsafe { ((*a).bytes(), (*b).bytes()) };
    let size = a.len() + b.len() + 1;
    let copy = paco_alloc(size).cast::<u8>();
    // SAFETY: `copy` is a fresh allocation of `a.len() + b.len() + 1` bytes,
    // so both copies land inside it and can't overlap their sources; the
    // caller guarantees `out` is writable.
    unsafe {
        copy_bytes(a, copy);
        copy_bytes(b, copy.add(a.len()));
        *out = PacoStr { ptr: copy, len: (a.len() + b.len()) as i64 };
    }
}

/// The strings of `parts` in order with `sep` between them, in one allocation.
///
/// # Safety
/// `parts` must point to a valid slice descriptor of valid `PacoStr`s, `sep`
/// to a valid `PacoStr` and `out` to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_string_join(parts: *const PacoStr, sep: *const PacoStr, out: *mut PacoStr) {
    // SAFETY: the caller guarantees `parts` points to a valid descriptor and
    // `sep` to a valid `PacoStr`.
    let (parts, sep) = unsafe { (&*parts, (*sep).bytes()) };
    let parts: &[PacoStr] = if parts.len <= 0 {
        &[]
    } else {
        // SAFETY: the caller guarantees the descriptor describes `len`
        // initialized `PacoStr`s that nothing writes during the call.
        unsafe { std::slice::from_raw_parts(parts.ptr.cast(), parts.len as usize) }
    };
    // SAFETY: the caller guarantees every element is a valid `PacoStr`.
    let pieces = || parts.iter().map(|part| unsafe { part.bytes() });
    let len = pieces().map(<[u8]>::len).sum::<usize>() + sep.len() * parts.len().saturating_sub(1);
    let copy = paco_alloc(len.max(1)).cast::<u8>();
    let mut at = 0;
    for (i, piece) in pieces().enumerate() {
        for bytes in [if i == 0 { &[] } else { sep }, piece] {
            // SAFETY: `len` is the sum of every length copied here, so the
            // write stays inside the fresh allocation, which overlaps nothing.
            unsafe { copy_bytes(bytes, copy.add(at)) };
            at += bytes.len();
        }
    }
    // SAFETY: the caller guarantees `out` is writable.
    unsafe { *out = PacoStr { ptr: copy, len: len as i64 } };
}

/// `paco_string_join` of borrowed strings: a `&string` has the layout of a
/// `string`.
///
/// # Safety
/// As for `paco_string_join`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_string_join_borrowed(parts: *const PacoStr, sep: *const PacoStr, out: *mut PacoStr) {
    // SAFETY: the caller guarantees what `paco_string_join` needs.
    unsafe { paco_string_join(parts, sep, out) }
}

/// # Safety
/// `s` must point to a valid `PacoStr`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_string_next_char_boundary(s: *const PacoStr, pos: i64) -> i64 {
    // SAFETY: the caller guarantees `s` points to a valid `PacoStr`.
    text::next_char_boundary(unsafe { (*s).bytes() }, pos)
}

/// # Safety
/// `s` must point to a valid `PacoStr` and `out` to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_string_char_at(s: *const PacoStr, pos: i64, out: *mut u32) -> i32 {
    // SAFETY: the caller guarantees `s` points to a valid `PacoStr`.
    let Some(c) = text::char_at(unsafe { (*s).bytes() }, pos) else { return 0 };
    // SAFETY: the caller guarantees `out` is writable.
    unsafe { *out = c };
    1
}

/// # Safety
/// `s` must point to a valid `PacoStr` and `out` to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_string_byte_at(s: *const PacoStr, pos: i64, out: *mut i64) -> i32 {
    // SAFETY: the caller guarantees `s` points to a valid `PacoStr`.
    let Some(byte) = text::byte_at(unsafe { (*s).bytes() }, pos) else { return 0 };
    // SAFETY: the caller guarantees `out` is writable.
    unsafe { *out = byte };
    1
}

/// # Safety
/// `s` must point to a valid `PacoStr` and `out` to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_string_parse_float(s: *const PacoStr, out: *mut f64) -> i32 {
    // SAFETY: the caller guarantees `s` points to a valid `PacoStr`.
    let Some(value) = text::parse_float(unsafe { (*s).bytes() }) else { return 0 };
    // SAFETY: the caller guarantees `out` is writable.
    unsafe { *out = value };
    1
}

/// Writes the view of the bytes `start..end` of `s`, which points into `s`.
///
/// # Safety
/// `s` must point to a valid `PacoStr` and `out` to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_string_slice_utf8(s: *const PacoStr, start: i64, end: i64, out: *mut PacoStr) -> i32 {
    // SAFETY: the caller guarantees `s` points to a valid `PacoStr`.
    let Some(slice) = text::slice_utf8(unsafe { (*s).bytes() }, start, end) else { return 0 };
    // SAFETY: the caller guarantees `out` is writable.
    unsafe { *out = PacoStr { ptr: slice.as_ptr(), len: slice.len() as i64 } };
    1
}

/// Writes the view of the bytes of `s`, which are its own.
///
/// # Safety
/// `s` must point to a valid `PacoStr` and `out` to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_string_as_bytes(s: *const PacoStr, out: *mut PacoStr) {
    // SAFETY: the caller guarantees `s` points to a valid `PacoStr` and `out`
    // is writable.
    unsafe { *out = PacoStr { ptr: (*s).ptr, len: (*s).len } };
}

/// Copies the string's bytes into a new `[]byte`.
///
/// # Safety
/// `s` must point to a valid `PacoStr` and `out` to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_string_to_bytes(s: *const PacoStr, out: *mut PacoStr) {
    // SAFETY: the caller guarantees `s` points to a valid `PacoStr`.
    let bytes = unsafe { (*s).bytes() };
    let size = bytes.len().max(1);
    let copy = paco_alloc(size).cast::<u8>();
    // SAFETY: `copy` is a fresh allocation of at least `bytes.len()` bytes,
    // so it is writable and doesn't overlap `bytes`; the caller guarantees
    // `out` is writable.
    unsafe {
        copy_bytes(bytes, copy);
        *out = PacoStr { ptr: copy, len: bytes.len() as i64 };
    }
}

/// # Safety
/// `bytes` must point to a valid `[]byte` descriptor and `out` to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_string_from_bytes(bytes: *const PacoStr, start: i64, end: i64, out: *mut PacoStr) -> i32 {
    // SAFETY: the caller guarantees `bytes` points to a valid descriptor.
    let Some(range) = text::from_utf8_range(unsafe { (*bytes).bytes() }, start, end) else { return 0 };
    // SAFETY: the caller guarantees `out` points to writable `PacoStr`
    // storage, which nothing else refers to during this call.
    write_str(unsafe { &mut *out }, range);
    1
}

/// Writes the string's bytes into `dst` at `at`; writes nothing and
/// returns 0 when they do not fit.
///
/// # Safety
/// `dst` must point to a valid, writable `[]byte` descriptor and `s` to a valid `PacoStr`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_bytes_write_string(dst: *const PacoStr, at: i64, s: *const PacoStr) -> u8 {
    // SAFETY: the caller guarantees `dst` points to a valid `[]byte`
    // descriptor and `s` to a valid `PacoStr`.
    let (dst, bytes) = unsafe { (&*dst, (*s).bytes()) };
    if at < 0 || at.checked_add(bytes.len() as i64).is_none_or(|end| end > dst.len) {
        return 0;
    }
    // SAFETY: `at + bytes.len() <= dst.len` was just checked, so the write
    // stays inside the buffer the caller guarantees is writable. A string
    // never shares storage with a `[]byte` (each conversion between them
    // copies), so `bytes` doesn't overlap it.
    unsafe { copy_bytes(bytes, dst.ptr.cast_mut().add(at as usize)) };
    1
}

/// Sorts the first `len` elements of a primitive slice (see
/// `paco_runtime::sort::sort_raw` for `kind`).
///
/// # Safety
/// `slice` must point to a valid, writable slice descriptor of `kind`
/// elements, which nothing else accesses during the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_slice_sort(slice: *const PacoStr, len: i64, kind: i32) {
    // SAFETY: the caller guarantees `slice` points to a valid descriptor.
    let slice = unsafe { &*slice };
    let len = len.clamp(0, slice.len.max(0)) as usize;
    // SAFETY: `len` is at most the descriptor's own length, and the caller
    // guarantees it describes aligned, writable `kind` elements that nothing
    // else accesses during the call.
    unsafe { paco_runtime::sort::sort_raw(slice.ptr.cast_mut(), len, kind) };
}

/// # Safety
/// `s` must point to a valid `PacoStr`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_string_hash(s: *const PacoStr, seed: u64) -> u64 {
    // SAFETY: the caller guarantees `s` points to a valid `PacoStr`.
    text::hash_string(unsafe { (*s).bytes() }, seed)
}

#[unsafe(no_mangle)]
pub extern "C" fn paco_rt_hash_seed() -> u64 {
    text::hash_seed()
}

/// The path in `bytes`, or `INVALID_PATH` when no file can have that name.
pub(crate) fn path_of(bytes: &[u8]) -> Result<&std::path::Path, i64> {
    match std::str::from_utf8(bytes) {
        Ok(path) if !path.contains('\0') => Ok(path.as_ref()),
        _ => Err(INVALID_PATH),
    }
}

/// Reads the file at `path` into `out` as UTF-8. Returns 0, or an error code
/// (`INVALID_PATH`, `INVALID_UTF8` or the OS error) when it fails.
///
/// # Safety
/// `path` must point to a valid `PacoStr` and `out` to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_fs_read_to_string(path: *const PacoStr, out: *mut PacoStr) -> i32 {
    // SAFETY: the caller guarantees `path` points to a valid `PacoStr`.
    let Ok(path) = path_of(unsafe { (*path).bytes() }) else { return INVALID_PATH as i32 };
    match std::fs::read(path) {
        Ok(bytes) if std::str::from_utf8(&bytes).is_ok() => {
            // SAFETY: the caller guarantees `out` points to writable `PacoStr`
            // storage, which nothing else refers to during this call.
            write_owned_str(unsafe { &mut *out }, bytes);
            0
        }
        Ok(_) => INVALID_UTF8 as i32,
        Err(error) => code_of(&error) as i32,
    }
}

/// Writes `contents` to the file at `path`, creating it or replacing what it
/// held. Returns 0, or an error code (`INVALID_PATH` or the OS error).
///
/// # Safety
/// `path` and `contents` must point to valid `PacoStr`s.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_fs_write_string(path: *const PacoStr, contents: *const PacoStr) -> i32 {
    // SAFETY: the caller guarantees both point to valid `PacoStr`s.
    let (path, contents) = unsafe { ((*path).bytes(), (*contents).bytes()) };
    let Ok(path) = path_of(path) else { return INVALID_PATH as i32 };
    std::fs::write(path, contents).map_or_else(|error| code_of(&error) as i32, |()| 0)
}

/// # Safety
/// `out` must point to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_int_to_string(value: i64, out: *mut PacoStr) {
    // SAFETY: the caller guarantees `out` points to writable `PacoStr`
    // storage, which nothing else refers to during this call.
    write_str(unsafe { &mut *out }, text::int_to_string(value).as_bytes());
}

/// # Safety
/// `out` must point to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_uint_to_string(value: u64, out: *mut PacoStr) {
    // SAFETY: the caller guarantees `out` points to writable `PacoStr`
    // storage, which nothing else refers to during this call.
    write_str(unsafe { &mut *out }, text::uint_to_string(value).as_bytes());
}

/// # Safety
/// `out` must point to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_bool_to_string(value: i8, out: *mut PacoStr) {
    // SAFETY: the caller guarantees `out` points to writable `PacoStr`
    // storage, which nothing else refers to during this call.
    write_str(unsafe { &mut *out }, text::bool_to_string(value != 0).as_bytes());
}

/// # Safety
/// `out` must point to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_float_to_string(value: f64, code: i32, out: *mut PacoStr) {
    // SAFETY: the caller guarantees `out` points to writable `PacoStr`
    // storage, which nothing else refers to during this call.
    write_str(unsafe { &mut *out }, paco_runtime::format_float_code(value, code).as_bytes());
}

/// `_code` is the float's format, which generated code passes with every float.
///
/// # Safety
/// `out` must point to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_float_to_fixed(value: f64, _code: i32, digits: i64, out: *mut PacoStr) {
    // SAFETY: the caller guarantees `out` points to writable `PacoStr`
    // storage, which nothing else refers to during this call.
    write_str(unsafe { &mut *out }, text::float_to_fixed(value, digits).as_bytes());
}

/// # Safety
/// `out` must point to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_char_to_string(value: u32, out: *mut PacoStr) {
    let (buf, len) = text::encode_char(value);
    // SAFETY: the caller guarantees `out` points to writable `PacoStr`
    // storage, which nothing else refers to during this call.
    write_str(unsafe { &mut *out }, &buf[..len]);
}

pub use paco_runtime::{FLOAT_CODE_F32, FLOAT_CODE_F64};

#[unsafe(no_mangle)]
pub extern "C" fn paco_float_to_f64(bits: u32, code: i32) -> f64 {
    paco_runtime::float_to_f64(bits, code)
}

#[unsafe(no_mangle)]
pub extern "C" fn paco_float_from_f64(value: f64, code: i32) -> u32 {
    paco_runtime::float_from_f64(value, code)
}

/// `value` is a `u64` bit pattern unless `signed` is nonzero.
#[unsafe(no_mangle)]
pub extern "C" fn paco_float_from_int(value: i64, signed: i32, code: i32) -> u32 {
    let value = if signed != 0 { i128::from(value) } else { i128::from(value as u64) };
    paco_runtime::float_from_int(value, code)
}

unsafe extern "C" {
    static __paco_entry_returns_value: i8;
    fn __paco_entry() -> i64;
}

/// A real Paco program's own compiled object always defines
/// `__paco_entry`/`__paco_entry_returns_value` (paco-codegen-cranelift/llvm
/// emit them), so `paco-link` never needs these. `cargo test`/`cargo build`
/// of this crate on its own does need them, since it pulls in `paco_rt_main`
/// without a program behind it; `runtime/.cargo/config.toml` supplies
/// `/alternatename:` linker flags on the msvc target pointing at these.
#[cfg(windows)]
#[unsafe(no_mangle)]
extern "C" fn paco_rt_no_program() -> i64 {
    0
}

#[cfg(windows)]
#[unsafe(no_mangle)]
static paco_rt_no_program_value: i8 = 0;

static ARGS: std::sync::OnceLock<Vec<Vec<u8>>> = std::sync::OnceLock::new();

#[unsafe(no_mangle)]
pub extern "C" fn paco_arg_count() -> i64 {
    ARGS.get().map_or(0, Vec::len) as i64
}

/// # Safety
/// `out` must point to writable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_arg_at(index: i64, out: *mut PacoStr) {
    let arg = usize::try_from(index).ok().and_then(|index| ARGS.get()?.get(index));
    // SAFETY: the caller guarantees `out` points to writable `PacoStr`
    // storage, which nothing else refers to during this call.
    write_str(unsafe { &mut *out }, arg.map_or(&[][..], Vec::as_slice));
}

/// # Safety
/// `argv` must hold `argc` NUL-terminated strings, as the C runtime passes.
#[cfg(not(windows))]
unsafe fn program_args(argc: i32, argv: *const *const u8) -> Vec<Vec<u8>> {
    (0..argc.max(0) as usize)
        // SAFETY: `index < argc`, and the caller guarantees `argv` holds `argc`
        // pointers to NUL-terminated strings.
        .map(|index| unsafe { std::ffi::CStr::from_ptr((*argv.add(index)).cast()) }.to_bytes().to_vec())
        .collect()
}

/// The C runtime's `argv` is in the system's code page, and a Paco string is
/// UTF-8, so the arguments come from the command line itself.
///
/// # Safety
/// Always safe to call; `unsafe` only matches the other targets' version.
#[cfg(windows)]
unsafe fn program_args(_argc: i32, _argv: *const *const u8) -> Vec<Vec<u8>> {
    std::env::args_os().map(|arg| arg.to_string_lossy().into_owned().into_bytes()).collect()
}

/// The process entry the linker routes `main` to: sets up the runtime, runs
/// the compiled program, waits for the tasks it left running and turns its
/// result into the exit code.
///
/// # Safety
/// `argv` must hold `argc` NUL-terminated strings, as the C runtime passes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_main(argc: i32, argv: *const *const u8, _envp: *const *const u8) -> i32 {
    // SAFETY: the caller upholds `program_args`' contract.
    let args = unsafe { program_args(argc, argv) };
    let _ = ARGS.set(args);
    crate::paco_rt_init();
    paco_runtime::watch_main_thread();
    // SAFETY: the program linked with this runtime defines `__paco_entry` as
    // its compiled entry point, taking nothing and returning `i64` (a test
    // build on Windows routes it to `paco_rt_no_program`, the same shape).
    let result = unsafe { __paco_entry() };
    let panicked = paco_runtime::take_unwinding().is_some();
    if let Some(runtime) = crate::started_runtime() {
        let tasks = runtime.root_scope();
        if panicked {
            tasks.cancel();
        }
        tasks.wait();
    }
    flush_stdout();
    if panicked {
        std::process::exit(101);
    }
    // SAFETY: the same program defines `__paco_entry_returns_value` as an
    // initialized, never-written `i8` (or the test build routes it to
    // `paco_rt_no_program_value`), so the read is in bounds and races nothing.
    if unsafe { std::ptr::read_volatile(&raw const __paco_entry_returns_value) } != 0 { result as i32 } else { 0 }
}

/// Flushes buffered stdout and ends the process with `code`, without
/// running any pending Paco destructor (`std::process::exit`'s own
/// documented behavior).
#[unsafe(no_mangle)]
pub extern "C" fn paco_rt_exit(code: i32) -> ! {
    flush_stdout();
    std::process::exit(code)
}

#[cfg(all(target_env = "gnu", target_arch = "x86_64"))]
#[unsafe(naked)]
#[unsafe(no_mangle)]
pub extern "C" fn paco_rt_start() -> ! {
    core::arch::naked_asm!(
        "xor ebp, ebp",
        "mov r9, rdx",
        "pop rsi",
        "mov rdx, rsp",
        "and rsp, -16",
        "push rax",
        "push rsp",
        "xor r8d, r8d",
        "xor ecx, ecx",
        "lea rdi, [rip + {main}]",
        "call qword ptr [rip + __libc_start_main@GOTPCREL]",
        "hlt",
        main = sym paco_rt_main,
    )
}

#[cfg(all(target_env = "gnu", target_arch = "aarch64"))]
#[unsafe(naked)]
#[unsafe(no_mangle)]
pub extern "C" fn paco_rt_start() -> ! {
    core::arch::naked_asm!(
        "mov x29, #0",
        "mov x30, #0",
        "mov x5, x0",
        "ldr x1, [sp]",
        "add x2, sp, #8",
        "mov x6, sp",
        "mov x3, #0",
        "mov x4, #0",
        "adrp x0, {main}",
        "add x0, x0, :lo12:{main}",
        "bl __libc_start_main",
        "brk #0",
        main = sym paco_rt_main,
    )
}
