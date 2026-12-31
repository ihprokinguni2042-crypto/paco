//! `memcpy` and `memmove` for x86-64 programs linked with musl, whose own start
//! a `rep movsq` for any length. That costs tens of cycles before the first
//! byte moves, and compiled code calls `memcpy` for every move of a struct too
//! large to copy inline (#538).
//!
//! Both are defined here because musl's `memmove` jumps into its `memcpy`: with
//! only one of them, the link would have two copies of the other.
//!
//! They are written in assembly because rustc may turn a copying loop into a
//! call of `memcpy`, which would then call itself.

// Up to 32 bytes everything is loaded before anything is stored, and so is the
// end that a longer copy stores last, so the two may overlap. The forward loop
// loads each block before it stores it, so it is right whenever `dst` is not
// inside `src`, which is all that `memmove` jumps to it for.
std::arch::global_asm!(
    ".text",
    ".globl memcpy",
    ".globl memmove",
    ".type memcpy, @function",
    ".type memmove, @function",
    ".p2align 5",
    "memmove:",
    "mov rax, rdi",
    "sub rax, rsi",
    "cmp rax, rdx",
    "jb 30f",
    ".p2align 4",
    "memcpy:",
    "mov rax, rdi",
    "cmp rdx, 16",
    "jb 20f",
    "cmp rdx, 32",
    "jbe 12f",
    "cmp rdx, {string_from}",
    "jae 10f",
    // The last 32 bytes go in at the end, over whatever the loop left of them.
    "movups xmm2, [rsi + rdx - 32]",
    "movups xmm3, [rsi + rdx - 16]",
    "lea r8, [rdi + rdx - 32]",
    ".p2align 4",
    "2:",
    "movups xmm0, [rsi]",
    "movups xmm1, [rsi + 16]",
    "movups [rdi], xmm0",
    "movups [rdi + 16], xmm1",
    "add rsi, 32",
    "add rdi, 32",
    "cmp rdi, r8",
    "jb 2b",
    "movups [r8], xmm2",
    "movups [r8 + 16], xmm3",
    "ret",
    "12:",
    "movups xmm0, [rsi]",
    "movups xmm1, [rsi + rdx - 16]",
    "movups [rdi], xmm0",
    "movups [rdi + rdx - 16], xmm1",
    "ret",
    "10:",
    "mov rcx, rdx",
    "rep movsb",
    "ret",
    "20:",
    "cmp edx, 8",
    "jb 21f",
    "mov rcx, [rsi]",
    "mov r8, [rsi + rdx - 8]",
    "mov [rdi], rcx",
    "mov [rdi + rdx - 8], r8",
    "ret",
    "21:",
    "cmp edx, 4",
    "jb 22f",
    "mov ecx, [rsi]",
    "mov r8d, [rsi + rdx - 4]",
    "mov [rdi], ecx",
    "mov [rdi + rdx - 4], r8d",
    "ret",
    "22:",
    "test edx, edx",
    "je 23f",
    // One to three bytes: the first, the last and the one in the middle.
    "mov r9d, edx",
    "shr r9d, 1",
    "movzx ecx, byte ptr [rsi]",
    "movzx r8d, byte ptr [rsi + rdx - 1]",
    "movzx r10d, byte ptr [rsi + r9]",
    "mov [rdi], cl",
    "mov [rdi + r9], r10b",
    "mov [rdi + rdx - 1], r8b",
    "23:",
    "ret",
    // `dst` is inside `src`: from the end down, then the first 16 bytes.
    "30:",
    "mov rax, rdi",
    "cmp rdx, 16",
    "jb 20b",
    "movups xmm1, [rsi]",
    ".p2align 4",
    "31:",
    "movups xmm0, [rsi + rdx - 16]",
    "movups [rdi + rdx - 16], xmm0",
    "sub rdx, 16",
    "cmp rdx, 16",
    "ja 31b",
    "movups [rdi], xmm1",
    "ret",
    ".size memmove, . - memmove",
    ".size memcpy, . - memcpy",
    string_from = const STRING_FROM,
);

/// The length from which `rep movsb` is faster than the loop, measured on a Xeon
/// with `erms` and without `fsrm`.
const STRING_FROM: usize = 1536;

#[cfg(test)]
mod tests {
    use std::ffi::c_void;

    // The test binary links the ones above in place of the system's.
    unsafe extern "C" {
        fn memcpy(dst: *mut c_void, src: *const c_void, len: usize) -> *mut c_void;
        fn memmove(dst: *mut c_void, src: *const c_void, len: usize) -> *mut c_void;
    }

    const ROOM: usize = 6000;

    fn pattern() -> Vec<u8> {
        (0..ROOM).map(|index| (index * 7 + index / 256) as u8).collect()
    }

    fn lengths() -> impl Iterator<Item = usize> {
        (0..140).chain([255, 256, 257, 1535, 1536, 1537, 2500])
    }

    /// Checks that `buffer` is `pattern` with `len` bytes from `src` at `dst`.
    /// Byte by byte, so that nothing under test does the checking.
    fn check(buffer: &[u8], src: usize, dst: usize, len: usize) {
        let before = pattern();
        for (index, &byte) in buffer.iter().enumerate() {
            let from = if (dst..dst + len).contains(&index) { index - dst + src } else { index };
            assert!(byte == before[from], "byte {index} of a copy of {len} from {src} to {dst}");
        }
    }

    #[test]
    fn memcpy_copies_every_length_and_nothing_else() {
        for len in lengths() {
            for (src, dst) in [(0, 3000), (1, 3003), (2999, 7)] {
                let mut buffer = pattern();
                let start = buffer.as_mut_ptr();
                // SAFETY: both ranges are inside `buffer` and at least 2500 apart.
                let returned = unsafe { memcpy(start.add(dst).cast(), start.add(src).cast(), len) };
                assert_eq!(returned, start.wrapping_add(dst).cast());
                check(&buffer, src, dst, len);
            }
        }
    }

    #[test]
    fn memmove_copies_ranges_that_overlap_either_way() {
        for len in lengths() {
            for apart in [0, 1, 3, 8, 15, 16, 17, 100, 2047] {
                for (src, dst) in [(500, 500 + apart), (500 + apart, 500)] {
                    let mut buffer = pattern();
                    let start = buffer.as_mut_ptr();
                    // SAFETY: both ranges are inside `buffer`.
                    let returned = unsafe { memmove(start.add(dst).cast(), start.add(src).cast(), len) };
                    assert_eq!(returned, start.wrapping_add(dst).cast());
                    check(&buffer, src, dst, len);
                }
            }
        }
    }
}
