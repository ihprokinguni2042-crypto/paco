//! Positions of the protocol: a line and a column from zero, in the units the
//! client and the server agreed on. Paco counts bytes from the file's start.

use serde_json::{Value, json};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Encoding {
    Utf8,
    Utf16,
}

impl Encoding {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Utf8 => "utf-8",
            Self::Utf16 => "utf-16",
        }
    }

    /// The byte of `text` at `position`. A column past the end of its line is
    /// the end of the line, as the protocol says.
    pub(super) fn offset(self, text: &str, position: &Value) -> Option<usize> {
        let line = usize::try_from(position["line"].as_u64()?).ok()?;
        let column = usize::try_from(position["character"].as_u64()?).ok()?;
        let start = match line {
            0 => 0,
            _ => match text.match_indices('\n').nth(line - 1) {
                Some((end, _)) => end + 1,
                None => return Some(text.len()),
            },
        };
        let line = text[start..].split('\n').next().unwrap_or("");
        let line = line.strip_suffix('\r').unwrap_or(line);
        let mut units = 0;
        for (at, c) in line.char_indices() {
            if units >= column {
                return Some(start + at);
            }
            units += self.units(c);
        }
        Some(start + line.len())
    }

    fn units(self, c: char) -> usize {
        match self {
            Self::Utf8 => c.len_utf8(),
            Self::Utf16 => c.len_utf16(),
        }
    }

    fn position(self, text: &str, offset: usize) -> Value {
        let mut offset = offset.min(text.len());
        while !text.is_char_boundary(offset) {
            offset -= 1;
        }
        let before = text.get(..offset).unwrap_or("");
        let start = before.rfind('\n').map_or(0, |end| end + 1);
        let line = before.bytes().filter(|byte| *byte == b'\n').count();
        let character: usize = before[start..].chars().map(|c| self.units(c)).sum();
        json!({"line": line, "character": character})
    }

    pub(super) fn range(self, text: &str, start: usize, end: usize) -> Value {
        json!({"start": self.position(text, start), "end": self.position(text, end)})
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "a\r\n\"é😀\" x\n";

    #[test]
    fn a_column_counts_the_units_of_the_encoding() {
        let x = TEXT.find('x').unwrap();
        assert_eq!(Encoding::Utf16.position(TEXT, x), json!({"line": 1, "character": 6}));
        assert_eq!(Encoding::Utf8.position(TEXT, x), json!({"line": 1, "character": 9}));
        for encoding in [Encoding::Utf8, Encoding::Utf16] {
            assert_eq!(encoding.offset(TEXT, &encoding.position(TEXT, x)), Some(x));
        }
    }

    #[test]
    fn a_position_past_the_end_is_the_end() {
        let offset = |line, character| Encoding::Utf16.offset(TEXT, &json!({"line": line, "character": character}));
        assert_eq!(offset(0, 9), Some(1));
        assert_eq!(offset(9, 0), Some(TEXT.len()));
    }
}
