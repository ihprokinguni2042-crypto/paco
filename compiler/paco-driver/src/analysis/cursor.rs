//! What surrounds an editor's cursor in text that isn't a program yet.
//!
//! It reads tokens only: where the cursor is decides what may be written
//! there, and which words make the text around it one the parser accepts.

use paco_diag::Reporter;
use paco_span::FileId;
use paco_syntax::lex::{CommentKind, Token, TokenKind, lex_with_comments};
use paco_types::offered::CURSOR;

/// What may be written at the cursor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Wanted {
    /// After `value.`.
    Member,
    /// After `path::`: where its last word is, and the words.
    Path {
        last: (usize, usize),
        words: Vec<String>,
    },
    /// The path of a `use`, whose first words are written.
    Import(Vec<String>),
    /// A pattern of a `match`: where the matched value ends, and the variants
    /// other arms cover.
    Pattern {
        value_end: usize,
        covered: Vec<String>,
    },
    /// The name of a field in `Type { .. }`: where the type's name is, and the
    /// fields already there.
    Field {
        ty: (usize, usize),
        given: Vec<String>,
    },
    Type,
    Expression {
        starts_statement: bool,
    },
    /// `fn`, `struct` and the like, inside a type or outside of everything.
    Declaration {
        in_type: bool,
    },
}

pub(crate) struct Cursor {
    pub(crate) wanted: Wanted,
    /// The word the cursor is on, which the chosen name replaces.
    pub(crate) word: (usize, usize),
    /// The source with [`CURSOR`] for that word, and what it takes to parse.
    pub(crate) text: String,
}

/// An open `(`, `[` or `{` before the cursor.
struct Frame {
    open: TokenKind,
    /// Which token opens it.
    at: usize,
    /// The body of a `match`.
    is_match: bool,
    /// The fields of `Type { .. }`.
    is_literal: bool,
    /// The parameters of a function or the body of a type.
    is_declaration: bool,
    /// Whether the statement being written still needs its block, as `if x`.
    needs_block: bool,
    needs_arms: bool,
    /// The first token of the statement, item or arm being written.
    head: Option<TokenKind>,
    declares: Option<TokenKind>,
    /// Whether the pattern of the arm being written is complete.
    has_arrow: bool,
}

impl Frame {
    fn new(open: TokenKind, at: usize) -> Self {
        Self {
            open,
            at,
            is_match: false,
            is_literal: false,
            is_declaration: false,
            needs_block: false,
            needs_arms: false,
            head: None,
            declares: None,
            has_arrow: false,
        }
    }

    fn next_statement(&mut self) {
        (self.needs_block, self.needs_arms, self.head) = (false, false, None);
        (self.declares, self.has_arrow) = (None, false);
    }
}

/// `None` where nothing is offered: in a comment or a string, after a number,
/// and where a new name is being given.
pub(crate) fn at(source: &str, offset: usize) -> Option<Cursor> {
    let (tokens, comments) = lex_with_comments(source, FileId::ROOT, &mut Reporter::new());
    let in_comment = comments.iter().any(|comment| {
        let (start, end) = (comment.span.start(), comment.span.end());
        start < offset && (offset < end || comment.kind != CommentKind::Block && offset == end)
    });
    let touched = tokens.iter().find(|token| token.span.start() < offset && offset <= token.span.end());
    let is_word = |token: &Token| token.lexeme.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
    let word = match touched {
        _ if in_comment => return None,
        Some(token) if is_word(token) && !matches!(token.kind, TokenKind::String | TokenKind::Char) => {
            (token.span.start(), token.span.end())
        }
        Some(token) if matches!(token.kind, TokenKind::Integer | TokenKind::Float | TokenKind::Lifetime) => {
            return None;
        }
        Some(token) if token.span.end() > offset && token.span.end() - token.span.start() > 3 => return None,
        _ => match tokens.iter().find(|token| token.span.start() == offset && is_word(token)) {
            // Right before a word: it is replaced only when it is glued to the
            // `.` or the `::` the cursor is after.
            Some(token)
                if touched.is_some_and(|before| matches!(before.kind, TokenKind::Dot | TokenKind::ColonColon)) =>
            {
                (token.span.start(), token.span.end())
            }
            _ => (offset, offset),
        },
    };
    let before = &tokens[..tokens.partition_point(|token| token.span.end() <= word.0 && token.kind != TokenKind::Eof)];
    let after = &tokens[tokens.partition_point(|token| token.span.start() < word.1 || token.span.end() <= word.1)..];
    let after = &after[..after.iter().position(|token| token.kind == TokenKind::Eof).unwrap_or(after.len())];
    let frames = frames(before);
    let wanted = wanted(before, after, &frames)?;
    let text = repaired(source, word, after, &frames, &wanted);
    Some(Cursor { wanted, word, text })
}

fn frames(before: &[Token]) -> Vec<Frame> {
    use TokenKind as T;
    let mut frames = vec![Frame::new(T::Eof, 0)];
    for (at, token) in before.iter().enumerate() {
        let previous = at.checked_sub(1).map(|at| &before[at]);
        let depth = frames.len();
        let top = &mut frames[depth - 1];
        match token.kind {
            T::LeftParen | T::LeftBracket | T::LeftBrace => {
                let mut frame = Frame::new(token.kind, at);
                top.head.get_or_insert(token.kind);
                let is_type = matches!(top.declares, Some(T::Struct | T::Enum | T::Trait | T::Methods | T::Extern));
                if token.kind == T::LeftBrace {
                    frame.is_match = top.needs_arms;
                    frame.is_declaration = is_type;
                    let follows_type = previous.is_some_and(|token| matches!(token.kind, T::Identifier | T::Greater));
                    frame.is_literal =
                        follows_type && top.declares.is_none() && !top.needs_block && top.head != Some(T::Use);
                    (top.needs_block, top.needs_arms) = (false, false);
                } else {
                    frame.is_declaration = top.declares == Some(T::Fn) || is_type;
                }
                frames.push(frame);
            }
            T::RightParen | T::RightBracket | T::RightBrace => {
                if frames.len() > 1 {
                    frames.pop();
                }
                let depth = frames.len();
                let top = &mut frames[depth - 1];
                if token.kind == T::RightBrace && !matches!(top.head, Some(T::Let | T::Return)) {
                    top.next_statement();
                }
            }
            T::Semicolon => top.next_statement(),
            T::Comma if top.open == T::LeftBrace => top.next_statement(),
            T::FatArrow => {
                top.next_statement();
                top.has_arrow = true;
            }
            _ => {
                top.head.get_or_insert(token.kind);
                match token.kind {
                    T::Match => (top.needs_block, top.needs_arms) = (true, true),
                    T::If | T::While | T::For | T::Loop | T::Select => {
                        // `if` after a pattern is a guard.
                        top.needs_block = !top.is_match || top.has_arrow;
                    }
                    T::Struct | T::Enum | T::Trait | T::Methods | T::Extern | T::Fn => {
                        top.declares = Some(token.kind);
                    }
                    _ => {}
                }
            }
        }
    }
    frames
}

fn wanted(before: &[Token], after: &[Token], frames: &[Frame]) -> Option<Wanted> {
    use TokenKind as T;
    let top = frames.last()?;
    let previous = before.last();
    let kind = previous.map_or(&T::Semicolon, |token| &token.kind);
    if top.head == Some(T::Use) {
        let from = before.iter().rposition(|token| token.kind == T::Use)? + 1;
        let words = before[from..].iter().filter(|token| !matches!(token.kind, T::ColonColon | T::Slash));
        let ends_open = matches!(kind, T::Use | T::ColonColon | T::Slash);
        return ends_open.then(|| Wanted::Import(words.map(|token| token.lexeme.clone()).collect()));
    }
    match kind {
        T::Dot => return Some(Wanted::Member),
        T::ColonColon => return path(&before[..before.len() - 1]),
        // The name of something new.
        T::Fn | T::Struct | T::Enum | T::Trait | T::Let | T::Module | T::Type | T::Const | T::At => return None,
        T::Mut if before.iter().rev().nth(1).is_some_and(|token| token.kind != T::Ampersand) => return None,
        T::For if !top.is_declaration && top.open == T::LeftBrace => return None,
        _ => {}
    }
    if top.open == T::LeftBracket && top.at > 0 && before[top.at - 1].kind == T::Hash {
        return None;
    }
    if top.is_match && !top.has_arrow && top.head != Some(T::If) {
        let value_end = before[..top.at].last()?.span.end();
        let is_guard =
            before[top.at..].iter().rev().take_while(|token| token.kind != T::Comma).any(|token| token.kind == T::If);
        if !is_guard {
            return Some(Wanted::Pattern { value_end, covered: covered(before, after, top.at) });
        }
    }
    if top.is_literal && matches!(kind, T::LeftBrace | T::Comma) {
        let last = before[..top.at].iter().rev().find(|token| token.kind == T::Identifier)?;
        let ty = type_name(&before[..top.at]).unwrap_or((last.span.start(), last.span.end()));
        return Some(Wanted::Field { ty, given: given_fields(before, after, top.at) });
    }
    if matches!(kind, T::Arrow | T::As | T::Dyn)
        || kind == &T::Colon && (top.is_declaration || matches!(top.head, Some(T::Let | T::Const | T::Pipe)))
        || top.declares.is_some() && matches!(kind, T::Less | T::Comma | T::Plus | T::Ampersand | T::LeftBracket)
        || top.is_declaration && matches!(kind, T::Ampersand | T::Less)
        || matches!(top.head, Some(T::Let)) && !since_statement(before, top).any(|token| token.kind == T::Equal)
        || top.declares == Some(T::Methods)
    {
        return Some(Wanted::Type);
    }
    if top.is_declaration && top.open != T::LeftBrace {
        // The name of a parameter.
        return None;
    }
    if top.is_declaration || frames.len() == 1 {
        let starts = top.head.is_none() || matches!(kind, T::Pub | T::Comptime | T::Unsafe | T::Iter | T::RightBracket);
        return starts.then_some(Wanted::Declaration { in_type: top.is_declaration });
    }
    let starts_statement =
        matches!(kind, T::LeftBrace | T::RightBrace | T::Semicolon | T::FatArrow) && top.open == T::LeftBrace;
    Some(Wanted::Expression { starts_statement })
}

fn since_statement<'t>(before: &'t [Token], top: &Frame) -> impl Iterator<Item = &'t Token> {
    before[top.at..].iter().rev().take_while(|token| token.kind != TokenKind::Semicolon)
}

/// The words of the path that ends `before`, which `::` follows. The
/// arguments of a type don't count: `Vec<i64>`.
fn path(before: &[Token]) -> Option<Wanted> {
    let last = type_name(before)?;
    let mut end = before.iter().position(|token| token.span.start() == last.0)?;
    let mut words = vec![before[end].lexeme.clone()];
    while end >= 2 && before[end - 1].kind == TokenKind::ColonColon && before[end - 2].kind == TokenKind::Identifier {
        end -= 2;
        words.insert(0, before[end].lexeme.clone());
    }
    Some(Wanted::Path { last, words })
}

/// Where the name of the type that ends `before` is.
fn type_name(before: &[Token]) -> Option<(usize, usize)> {
    let mut depth = 0;
    for token in before.iter().rev() {
        match token.kind {
            TokenKind::Greater => depth += 1,
            TokenKind::Less => depth -= 1,
            TokenKind::Semicolon | TokenKind::LeftBrace => return None,
            _ if depth == 0 => {
                let is_name = token.lexeme.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
                return is_name.then(|| (token.span.start(), token.span.end()));
            }
            _ => {}
        }
    }
    None
}

/// The tokens directly in the brace that token number `open` is, before the
/// cursor and after it, each with whether it follows a `,` or the brace.
fn in_brace<'t>(before: &'t [Token], after: &'t [Token], open: usize) -> Vec<(&'t Token, usize)> {
    let mut depth = 0usize;
    let mut found = Vec::new();
    for token in before[open + 1..].iter().chain(after) {
        match token.kind {
            TokenKind::LeftParen | TokenKind::LeftBracket | TokenKind::LeftBrace => {
                found.push((token, depth));
                depth += 1;
            }
            TokenKind::RightParen | TokenKind::RightBracket | TokenKind::RightBrace => {
                if depth == 0 {
                    break;
                }
                depth -= 1;
                found.push((token, depth));
            }
            _ => found.push((token, depth)),
        }
    }
    found
}

fn given_fields(before: &[Token], after: &[Token], open: usize) -> Vec<String> {
    let tokens = in_brace(before, after, open);
    let mut starts = true;
    let mut given = Vec::new();
    for (token, depth) in tokens {
        if starts && token.kind == TokenKind::Identifier {
            given.push(token.lexeme.clone());
        }
        starts = depth == 0 && token.kind == TokenKind::Comma;
    }
    given
}

/// The variants an arm of the `match` covers whatever they hold.
fn covered(before: &[Token], after: &[Token], open: usize) -> Vec<String> {
    let tokens = in_brace(before, after, open);
    let mut covered = Vec::new();
    let mut pattern: Vec<(&Token, usize)> = Vec::new();
    let mut in_pattern = true;
    for (token, depth) in tokens {
        match token.kind {
            TokenKind::FatArrow if depth == 0 => {
                if !pattern.iter().any(|(token, _)| token.kind == TokenKind::If) {
                    let alternatives = pattern.split(|(token, depth)| *depth == 0 && token.kind == TokenKind::Pipe);
                    covered.extend(alternatives.filter_map(covered_variant));
                }
                pattern.clear();
                in_pattern = false;
            }
            TokenKind::Comma | TokenKind::RightBrace if depth == 0 => {
                pattern.clear();
                in_pattern = true;
            }
            _ if in_pattern => pattern.push((token, depth)),
            _ => {}
        }
    }
    covered
}

fn covered_variant(pattern: &[(&Token, usize)]) -> Option<String> {
    let held = pattern.iter().position(|(_, depth)| *depth > 0).unwrap_or(pattern.len());
    let name = pattern[..held].iter().rev().find(|(token, _)| token.kind == TokenKind::Identifier)?;
    let takes_all = pattern[held..].iter().all(|(token, _)| match token.kind {
        TokenKind::Identifier => token.lexeme.starts_with(|c: char| c.is_ascii_lowercase() || c == '_'),
        TokenKind::Underscore | TokenKind::Comma | TokenKind::DotDot | TokenKind::Mut => true,
        TokenKind::RightParen | TokenKind::RightBrace => true,
        _ => false,
    });
    takes_all.then(|| name.0.lexeme.clone())
}

/// `source` with the cursor's name in it, and after what follows it in its
/// line the closing brackets and the `;` that aren't written yet.
fn repaired(source: &str, word: (usize, usize), after: &[Token], frames: &[Frame], wanted: &Wanted) -> String {
    use TokenKind as T;
    let line_end = source[word.1..].find('\n').map_or(source.len(), |at| word.1 + at);
    let rest = &after[..after.partition_point(|token| token.span.start() < line_end)];
    let insert = |at: usize, added: &str| {
        format!("{}{CURSOR}{}{added}{}", &source[..word.0], &source[word.1..at], &source[at..])
    };
    if matches!(wanted, Wanted::Import(_) | Wanted::Type | Wanted::Declaration { .. }) {
        // The file as it is, without the unfinished word.
        return format!("{}{}", &source[..word.0], &source[word.1..]);
    }
    if matches!(wanted, Wanted::Pattern { .. }) {
        let continues = rest.first().is_some_and(|next| !matches!(next.kind, T::RightBrace | T::Comma));
        return insert(word.1, if continues { "" } else { " => {}," });
    }

    // The brackets that are open where the line ends, up to the last brace.
    let brace = frames.iter().rposition(|frame| matches!(frame.open, T::LeftBrace | T::Eof)).unwrap_or(0);
    let mut open: Vec<TokenKind> = frames[brace + 1..].iter().map(|frame| frame.open).collect();
    let mut end = word.1;
    let mut needs_block = frames[brace].needs_block;
    let mut taken = 0;
    for token in rest {
        match token.kind {
            T::LeftBrace if open.is_empty() && needs_block => return insert(end, ""),
            T::LeftParen | T::LeftBracket | T::LeftBrace => open.push(token.kind),
            T::RightParen | T::RightBracket | T::RightBrace if open.is_empty() => break,
            T::RightParen | T::RightBracket | T::RightBrace => drop(open.pop()),
            _ => {}
        }
        end = token.span.end();
        taken += 1;
    }
    let next = &after[taken..];
    let mut added = String::new();
    if !open.is_empty() && !closes_later(next) {
        for bracket in open.drain(..).rev() {
            added.push(match bracket {
                T::LeftParen => ')',
                T::LeftBracket => ']',
                _ => '}',
            });
        }
    }
    let next = next.first().map(|token| &token.kind);
    let continues = matches!(next, Some(T::Dot | T::Comma | T::Semicolon | T::Question | T::FatArrow));
    if !open.is_empty() {
        // Inside a list that goes on in the next lines.
        if !continues && !matches!(next, Some(T::RightParen | T::RightBracket)) && end == word.1 {
            added.push(',');
        }
    } else if needs_block {
        needs_block = next != Some(&T::LeftBrace);
        added.push_str(if needs_block { " {}" } else { "" });
    } else if frames[brace].is_literal || frames[brace].is_match {
        added.push_str(if continues { "" } else { "," });
        if frames[brace].is_literal
            && matches!(wanted, Wanted::Field { .. })
            && rest.first().is_none_or(|next| next.kind != T::Colon)
        {
            // `P { name, .. }` is a field and a variable.
            added = added.replacen(',', ": 0,", 1);
        }
    } else if !continues && !rest.last().is_some_and(|last| matches!(last.kind, T::Semicolon | T::RightBrace)) {
        added.push_str(if next == Some(&T::RightBrace) && frames[brace].head.is_none() { "" } else { ";" });
    }
    insert(end, &added)
}

/// Whether the bracket open before `tokens` is closed among them.
fn closes_later(tokens: &[Token]) -> bool {
    let mut open = 0usize;
    for token in tokens {
        match token.kind {
            TokenKind::LeftParen | TokenKind::LeftBracket | TokenKind::LeftBrace => open += 1,
            TokenKind::RightParen | TokenKind::RightBracket if open == 0 => return true,
            TokenKind::RightBrace | TokenKind::Semicolon if open == 0 => return false,
            TokenKind::RightParen | TokenKind::RightBracket | TokenKind::RightBrace => open -= 1,
            _ => {}
        }
    }
    false
}
