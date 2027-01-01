//! String and scalar-to-text helpers shared by the runtime's C entry points
//! and the compiler's compile-time evaluator.

use std::hash::{BuildHasher, RandomState};
use std::sync::OnceLock;

pub fn encode_char(c: u32) -> ([u8; 4], usize) {
    let mut buf = [0u8; 4];
    let len = match c {
        0..0x80 => {
            buf[0] = c as u8;
            1
        }
        0x80..0x800 => {
            buf[0] = (0xC0 | (c >> 6)) as u8;
            buf[1] = (0x80 | (c & 0x3F)) as u8;
            2
        }
        0x800..0x10000 => {
            buf[0] = (0xE0 | (c >> 12)) as u8;
            buf[1] = (0x80 | ((c >> 6) & 0x3F)) as u8;
            buf[2] = (0x80 | (c & 0x3F)) as u8;
            3
        }
        _ => {
            buf[0] = (0xF0 | (c >> 18)) as u8;
            buf[1] = (0x80 | ((c >> 12) & 0x3F)) as u8;
            buf[2] = (0x80 | ((c >> 6) & 0x3F)) as u8;
            buf[3] = (0x80 | (c & 0x3F)) as u8;
            4
        }
    };
    (buf, len)
}

fn is_boundary(s: &[u8], pos: i64) -> bool {
    pos == 0 || pos == s.len() as i64 || (pos > 0 && pos < s.len() as i64 && s[pos as usize] & 0xC0 != 0x80)
}

fn char_width(lead: u8) -> i64 {
    match lead {
        0..0x80 => 1,
        0xF0.. => 4,
        0xE0.. => 3,
        _ => 2,
    }
}

pub fn next_char_boundary(s: &[u8], pos: i64) -> i64 {
    if pos < 0 || pos >= s.len() as i64 { pos } else { pos + char_width(s[pos as usize]) }
}

pub fn char_at(s: &[u8], pos: i64) -> Option<u32> {
    if pos < 0 || pos >= s.len() as i64 || !is_boundary(s, pos) {
        return None;
    }
    let p = &s[pos as usize..];
    let width = char_width(p[0]) as usize;
    let mut c = if width == 1 { p[0] as u32 } else { (p[0] & (0x7F >> width)) as u32 };
    for &byte in &p[1..width.min(p.len())] {
        c = (c << 6) | (byte & 0x3F) as u32;
    }
    Some(c)
}

pub fn byte_at(s: &[u8], pos: i64) -> Option<i64> {
    (pos >= 0 && pos < s.len() as i64).then(|| s[pos as usize] as i64)
}

pub fn slice_utf8(s: &[u8], start: i64, end: i64) -> Option<&[u8]> {
    if start < 0 || end < start || end > s.len() as i64 || !is_boundary(s, start) || !is_boundary(s, end) {
        return None;
    }
    Some(&s[start as usize..end as usize])
}

/// `bytes[start..end]` when the range is in bounds and valid UTF-8.
pub fn from_utf8_range(bytes: &[u8], start: i64, end: i64) -> Option<&[u8]> {
    if start < 0 || end < start || end > bytes.len() as i64 {
        return None;
    }
    let range = &bytes[start as usize..end as usize];
    std::str::from_utf8(range).is_ok().then_some(range)
}

/// The correctly rounded `f64` the whole of `bytes` spells, in Rust's
/// `f64::from_str` syntax (`-1.5e3`, `.5`, `inf`, `NaN`).
pub fn parse_float(bytes: &[u8]) -> Option<f64> {
    std::str::from_utf8(bytes).ok()?.parse().ok()
}

/// The hash of a `string`: SipHash-1-3 with a key made from `seed`, so which
/// strings collide can't be worked out without it.
pub fn hash_string(bytes: &[u8], seed: u64) -> u64 {
    sip_hash_1_3([seed, seed.rotate_left(32)], bytes)
}

fn sip_hash_1_3(key: [u64; 2], bytes: &[u8]) -> u64 {
    let mut v = [
        key[0] ^ 0x736f_6d65_7073_6575,
        key[1] ^ 0x646f_7261_6e64_6f6d,
        key[0] ^ 0x6c79_6765_6e65_7261,
        key[1] ^ 0x7465_6462_7974_6573,
    ];
    let (words, rest) = bytes.as_chunks::<8>();
    for word in words {
        v = absorb(v, u64::from_le_bytes(*word));
    }
    let rest = rest.iter().rev().fold(0, |last, &byte| last << 8 | u64::from(byte));
    v = absorb(v, (bytes.len() as u64) << 56 | rest);
    v[2] ^= 0xff;
    v = sip_round(sip_round(sip_round(v)));
    v[0] ^ v[1] ^ v[2] ^ v[3]
}

fn absorb(mut v: [u64; 4], word: u64) -> [u64; 4] {
    v[3] ^= word;
    v = sip_round(v);
    v[0] ^= word;
    v
}

fn sip_round([mut a, mut b, mut c, mut d]: [u64; 4]) -> [u64; 4] {
    a = a.wrapping_add(b);
    c = c.wrapping_add(d);
    b = b.rotate_left(13) ^ a;
    d = d.rotate_left(16) ^ c;
    a = a.rotate_left(32);
    c = c.wrapping_add(b);
    a = a.wrapping_add(d);
    b = b.rotate_left(17) ^ c;
    d = d.rotate_left(21) ^ a;
    c = c.rotate_left(32);
    [a, b, c, d]
}

/// The seed `Map` and `Set` hash with, which the system's random source gives
/// once for the process.
pub fn hash_seed() -> u64 {
    static SEED: OnceLock<u64> = OnceLock::new();
    *SEED.get_or_init(|| RandomState::new().hash_one(0))
}

pub fn int_to_string(value: i64) -> String {
    value.to_string()
}

pub fn uint_to_string(value: u64) -> String {
    value.to_string()
}

/// `value` with `digits` decimals, rounded from its exact value. The standard
/// library checks that `digits` is 0 to 100.
pub fn float_to_fixed(value: f64, digits: i64) -> String {
    format!("{value:.*}", digits.clamp(0, 100) as usize)
}

pub fn bool_to_string(value: bool) -> &'static str {
    if value { "true" } else { "false" }
}

#[cfg(test)]
mod tests {
    use std::hash::{DefaultHasher, Hasher};

    use super::*;

    #[test]
    fn utf8_helpers_respect_char_boundaries() {
        let text = "aé€😀".as_bytes();
        assert_eq!(next_char_boundary(text, 1), 3);
        assert_eq!(char_at(text, 1), Some('é' as u32));
        assert_eq!(char_at(text, 2), None);
        assert_eq!(char_at(text, 6), Some('😀' as u32));
        assert_eq!(byte_at(text, 0), Some(97));
        assert_eq!(byte_at(text, 99), None);
        assert_eq!(slice_utf8(text, 1, 6), Some("é€".as_bytes()));
        assert_eq!(slice_utf8(text, 2, 6), None);
        let (buf, len) = encode_char('€' as u32);
        assert_eq!(&buf[..len], "€".as_bytes());
    }

    #[test]
    fn to_fixed_rounds_the_exact_value() {
        assert_eq!(float_to_fixed(1.5, 2), "1.50");
        assert_eq!(float_to_fixed(2.675, 2), "2.67");
        assert_eq!(float_to_fixed(-0.5, 0), "-0");
        assert_eq!(float_to_fixed(1e21, 1), "1000000000000000000000.0");
        assert_eq!(float_to_fixed(f64::NAN, 2), "NaN");
    }

    #[test]
    fn byte_ranges_convert_only_when_valid_utf8() {
        let text = "héllo".as_bytes();
        assert_eq!(from_utf8_range(text, 0, 6), Some(text));
        assert_eq!(from_utf8_range(text, 0, 2), None);
        assert_eq!(from_utf8_range(text, 3, 6), Some("llo".as_bytes()));
        assert_eq!(from_utf8_range(text, 4, 3), None);
        assert_eq!(from_utf8_range(text, 0, 7), None);
    }

    #[test]
    fn strings_hash_with_sip_hash_1_3() {
        // The first vector of the reference implementation, and then the
        // standard library's own, whose key is 0.
        let key = [0x0706_0504_0302_0100, 0x0f0e_0d0c_0b0a_0908];
        assert_eq!(sip_hash_1_3(key, b""), u64::from_le_bytes([0xdc, 0xc4, 0x0f, 0x05, 0x58, 0x01, 0xac, 0xab]));
        let bytes: Vec<u8> = (0..=255).cycle().take(300).collect();
        for len in 0..bytes.len() {
            let mut std = DefaultHasher::new();
            std.write(&bytes[..len]);
            assert_eq!(hash_string(&bytes[..len], 0), std.finish(), "{len} bytes");
        }
        assert_ne!(hash_string(b"a", 1), hash_string(b"a", 2));
        assert_eq!(hash_seed(), hash_seed());
    }

    #[test]
    fn scalars_render_like_the_language_prints_them() {
        assert_eq!(int_to_string(-42), "-42");
        assert_eq!(uint_to_string(u64::MAX), "18446744073709551615");
        assert_eq!(bool_to_string(true), "true");
        assert_eq!(crate::format_float_code(0.1 + 0.2, crate::FLOAT_CODE_F64), "0.30000000000000004");
        assert_eq!(crate::format_float_code(65504.0, 0), "65500");
        assert_eq!(crate::float_to_f64(crate::float_from_f64(1.0 / 3.0, 1), 1), 0.333984375);
    }
}
