//! Pure, zero-I/O multi-language frontends.
//!
//! Rust goes through `syn` ([`crate::normalize`]); Nix, Nickel, Python, TypeScript, and
//! Lean go through small hand-written lexers and structure-aware unit extractors that
//! never fail: arbitrary (malformed, unterminated, BOM-prefixed, non-ASCII) input always
//! yields a deterministic [`FileExtraction`].
//!
//! Every frontend produces the same two token streams per unit as the Rust extractor:
//! *strict* (literals kept as `LIT:<text>`) and *literal-abstracted* (typed holes such as
//! `$STR`, `$INT`, `$FLOAT`, `$BOOL`). Parameters become `$pN` and locals `$lN` in binding
//! order through a lexical scope stack; keywords, member names after `.`/`?.`, record and
//! attribute keys, and free names (calls, globals, imports) are kept verbatim, and
//! references to the unit's own name become `$SELF_FN`.

pub mod c;
pub mod go;
pub mod lean;
pub mod lean_elab;
pub mod nix_nickel;
pub mod nssa;
/// Alias for the Noble SSA (`.nssa`) frontend (`--lang noble`).
pub use nssa as noble;
pub mod python;
pub mod typescript;
pub mod verus;

use std::collections::BTreeMap;
use std::ops::Range;

use crate::normalize::{
    ExtractedUnit, FileExtraction, UnitKind, Visibility, extract_syn_file, hash_tokens,
};

/// Source language of one ingested file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum SourceLanguage {
    Rust,
    Nix,
    Nickel,
    Python,
    #[serde(rename = "typescript")]
    TypeScript,
    Lean,
    Nssa,
    C,
    Go,
}

impl SourceLanguage {
    /// Every supported language, in declaration order.
    pub const ALL: [SourceLanguage; 9] = [
        SourceLanguage::Rust,
        SourceLanguage::Nix,
        SourceLanguage::Nickel,
        SourceLanguage::Python,
        SourceLanguage::TypeScript,
        SourceLanguage::Lean,
        SourceLanguage::Nssa,
        SourceLanguage::C,
        SourceLanguage::Go,
    ];

    /// Language of `rel_path` by (ASCII case-insensitive) file extension.
    pub fn from_path(rel_path: &str) -> Option<Self> {
        let name = file_name(rel_path);
        let (stem, ext) = name.rsplit_once('.')?;
        if stem.is_empty() {
            return None;
        }
        Self::ALL
            .into_iter()
            .find(|lang| lang.extensions().iter().any(|e| e.eq_ignore_ascii_case(ext)))
    }

    /// Parse a user-facing language name (`rust`/`rs`, `nix`, `nickel`/`ncl`,
    /// `python`/`py`, `typescript`/`ts`/`tsx`, `lean`/`lean4`, `nssa`/`noble`/`noble-ssa`,
    /// `c`/`c99`/`c89`, `go`/`golang`), ASCII case-insensitively.
    pub fn parse_name(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "rust" | "rs" => Some(Self::Rust),
            "nix" => Some(Self::Nix),
            "nickel" | "ncl" => Some(Self::Nickel),
            "python" | "py" => Some(Self::Python),
            "typescript" | "ts" | "tsx" => Some(Self::TypeScript),
            "lean" | "lean4" => Some(Self::Lean),
            "nssa" | "noble" | "noble-ssa" => Some(Self::Nssa),
            "c" | "c99" | "c89" => Some(Self::C),
            "go" | "golang" => Some(Self::Go),
            _ => None,
        }
    }

    /// File extensions (without the dot) owned by this language.
    pub fn extensions(self) -> &'static [&'static str] {
        match self {
            Self::Rust => &["rs"],
            Self::Nix => &["nix"],
            Self::Nickel => &["ncl"],
            Self::Python => &["py"],
            Self::TypeScript => &["ts", "tsx", "mts", "cts"],
            Self::Lean => &["lean"],
            Self::Nssa => &["nssa"],
            Self::C => &["c", "h"],
            Self::Go => &["go"],
        }
    }

    /// Canonical kebab-case name (matches the serde representation).
    pub fn name(self) -> &'static str {
        match self {
            Self::Rust => "rust",
            Self::Nix => "nix",
            Self::Nickel => "nickel",
            Self::Python => "python",
            Self::TypeScript => "typescript",
            Self::Lean => "lean",
            Self::Nssa => "nssa",
            Self::C => "c",
            Self::Go => "go",
        }
    }

    /// Whether `rel_path` is test code by path convention alone: a `tests`/`test`/
    /// `__tests__` directory component, Python `test_*.py`/`*_test.py`/`conftest.py`,
    /// TypeScript `*.test.*`/`*.spec.*`, Lean `Test`/`Tests` directories and
    /// `Test.lean`/`*Test.lean`/`*Tests.lean`/`test_*.lean`/`*_test.lean` files,
    /// Go `*_test.go`, or C/NSSA `test_*`/`*_test` files.
    ///
    /// Rust test code is detected from `#[test]`/`#[cfg(test)]` during extraction, so
    /// [`crate::Analyzer::ingest_source_for_language`] applies this only to other languages.
    pub fn is_test_path(self, rel_path: &str) -> bool {
        let normalized = rel_path.replace('\\', "/");
        let mut parts: Vec<&str> = normalized.split('/').filter(|p| !p.is_empty()).collect();
        let name = parts.pop().unwrap_or_default();
        if parts.iter().any(|p| matches!(*p, "tests" | "test" | "__tests__")) {
            return true;
        }
        let stem = name.rsplit_once('.').map_or(name, |(s, _)| s);
        match self {
            Self::Python => stem.starts_with("test_") || stem.ends_with("_test") || stem == "conftest",
            Self::TypeScript => stem.ends_with(".test") || stem.ends_with(".spec"),
            Self::Lean => {
                parts.iter().any(|p| matches!(*p, "Test" | "Tests"))
                    || matches!(stem, "Test" | "Tests")
                    || stem.ends_with("Test")
                    || stem.ends_with("Tests")
                    || stem.starts_with("test_")
                    || stem.ends_with("_test")
            }
            Self::Go => stem.ends_with("_test"),
            Self::C | Self::Nssa => stem.starts_with("test_") || stem.ends_with("_test"),
            Self::Rust | Self::Nix | Self::Nickel => false,
        }
    }
}

impl std::fmt::Display for SourceLanguage {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

fn file_name(rel_path: &str) -> &str {
    rel_path.rsplit(['/', '\\']).next().unwrap_or(rel_path)
}

/// Extract units from `source` written in `lang`.
///
/// `Rust` parses with `syn` and returns `None` on a parse error; every other language
/// always returns `Some` (its frontend is total over arbitrary input).
pub fn extract_source_for_language(
    lang: SourceLanguage,
    source: &str,
    min_fn_tokens: usize,
    min_file_tokens: usize,
) -> Option<FileExtraction> {
    match lang {
        SourceLanguage::Rust => {
            let file = syn::parse_file(source).ok()?;
            Some(extract_syn_file(&file, source.lines().count(), min_fn_tokens, min_file_tokens))
        }
        SourceLanguage::Nix => Some(nix_nickel::extract_nix(source, min_fn_tokens, min_file_tokens)),
        SourceLanguage::Nickel => Some(nix_nickel::extract_nickel(source, min_fn_tokens, min_file_tokens)),
        SourceLanguage::Python => Some(python::extract_python(source, min_fn_tokens, min_file_tokens)),
        SourceLanguage::TypeScript => {
            Some(typescript::extract_typescript(source, min_fn_tokens, min_file_tokens))
        }
        SourceLanguage::Lean => Some(lean::extract_lean(source, min_fn_tokens, min_file_tokens)),
        SourceLanguage::Nssa => Some(nssa::extract_nssa(source, min_fn_tokens, min_file_tokens)),
        SourceLanguage::C => Some(c::extract_c(source, min_fn_tokens, min_file_tokens)),
        SourceLanguage::Go => Some(go::extract_go(source, min_fn_tokens, min_file_tokens)),
    }
}

/// Mark every unit and type shape of `extracted` as test code.
pub fn mark_all_test(extracted: &mut FileExtraction) {
    for unit in &mut extracted.units {
        unit.is_test = true;
    }
    for shape in &mut extracted.type_shapes {
        shape.is_test = true;
    }
}

// ---------------------------------------------------------------------------
// Tokens and lexing support
// ---------------------------------------------------------------------------

/// Lexical class of one frontend token.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum TokKind {
    Ident,
    Punct,
    Str,
    Int,
    Float,
    Bool,
    Path,
    Regex,
}

/// One frontend token with its 1-based source line span.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Tok {
    pub kind: TokKind,
    pub text: String,
    pub line: usize,
    pub end_line: usize,
}

impl Tok {
    pub(crate) fn new(kind: TokKind, text: impl Into<String>, line: usize, end_line: usize) -> Self {
        Self {
            kind,
            text: text.into(),
            line,
            end_line: end_line.max(line),
        }
    }

    pub(crate) fn is(&self, punct: &str) -> bool {
        self.kind == TokKind::Punct && self.text == punct
    }

    pub(crate) fn is_word(&self, word: &str) -> bool {
        self.kind == TokKind::Ident && self.text == word
    }

    pub(crate) fn is_ident(&self) -> bool {
        self.kind == TokKind::Ident
    }
}

/// Typed hole for a literal token kind; `None` for identifiers and punctuation.
fn literal_hole(kind: TokKind) -> Option<&'static str> {
    match kind {
        TokKind::Str => Some("$STR"),
        TokKind::Int => Some("$INT"),
        TokKind::Float => Some("$FLOAT"),
        TokKind::Bool => Some("$BOOL"),
        TokKind::Path => Some("$PATH"),
        TokKind::Regex => Some("$REGEX"),
        TokKind::Ident | TokKind::Punct => None,
    }
}

/// Character cursor over a source with 1-based line tracking. Indexing by `char`
/// keeps every slice on a UTF-8 boundary; a leading BOM is dropped.
pub(crate) struct Cursor {
    chars: Vec<char>,
    pos: usize,
    line: usize,
}

impl Cursor {
    pub(crate) fn new(source: &str) -> Self {
        let source = source.strip_prefix('\u{feff}').unwrap_or(source);
        Self {
            chars: source.chars().collect(),
            pos: 0,
            line: 1,
        }
    }

    pub(crate) fn pos(&self) -> usize {
        self.pos
    }

    pub(crate) fn line(&self) -> usize {
        self.line
    }

    pub(crate) fn at_end(&self) -> bool {
        self.pos >= self.chars.len()
    }

    pub(crate) fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    pub(crate) fn peek_at(&self, k: usize) -> Option<char> {
        self.chars.get(self.pos + k).copied()
    }

    pub(crate) fn bump(&mut self) -> Option<char> {
        let c = self.chars.get(self.pos).copied()?;
        self.pos += 1;
        if c == '\n' {
            self.line += 1;
        }
        Some(c)
    }

    pub(crate) fn bump_n(&mut self, n: usize) {
        for _ in 0..n {
            if self.bump().is_none() {
                break;
            }
        }
    }

    pub(crate) fn starts_with(&self, s: &str) -> bool {
        s.chars().enumerate().all(|(k, c)| self.peek_at(k) == Some(c))
    }

    /// Text between char offsets `start..end` (clamped).
    pub(crate) fn slice(&self, start: usize, end: usize) -> String {
        let end = end.min(self.chars.len());
        self.chars.get(start.min(end)..end).map(|s| s.iter().collect()).unwrap_or_default()
    }

    /// Consume the longest operator of `ops` (longest first) at the cursor.
    pub(crate) fn eat_op(&mut self, ops: &[&'static str]) -> Option<&'static str> {
        let op = ops.iter().copied().find(|op| self.starts_with(op))?;
        self.bump_n(op.chars().count());
        Some(op)
    }

    /// Consume characters while `pred` holds and return them.
    pub(crate) fn take_while(&mut self, pred: impl Fn(char) -> bool) -> String {
        let start = self.pos;
        while self.peek().is_some_and(&pred) {
            self.bump();
        }
        self.slice(start, self.pos)
    }
}

pub(crate) fn is_ident_start(c: char) -> bool {
    c == '_' || c.is_alphabetic()
}

pub(crate) fn is_ident_continue(c: char) -> bool {
    c == '_' || c.is_alphanumeric()
}

/// Lex a numeric literal starting at the cursor (a digit, or `.` before a digit).
/// Returns `Float` for a fraction, a decimal exponent, or a float suffix.
pub(crate) fn lex_number(cur: &mut Cursor) -> (TokKind, String) {
    let start = cur.pos();
    let radix_prefixed = cur.peek() == Some('0')
        && matches!(cur.peek_at(1), Some('x' | 'X' | 'o' | 'O' | 'b' | 'B'));
    let mut float = false;
    while let Some(c) = cur.peek() {
        let fraction = cur.peek_at(1).is_some_and(|d| d.is_ascii_digit());
        let trailing_dot = !float && cur.pos() > start && !cur.peek_at(1).is_some_and(|d| d == '.' || is_ident_start(d));
        if c == '.' && !radix_prefixed && (fraction || trailing_dot) {
            float = true;
            cur.bump();
        } else if matches!(c, 'e' | 'E') && !radix_prefixed {
            let signed = matches!(cur.peek_at(1), Some('+' | '-'));
            let digit_at = if signed { 2 } else { 1 };
            if cur.peek_at(digit_at).is_some_and(|d| d.is_ascii_digit()) {
                float = true;
                cur.bump_n(digit_at);
            } else {
                cur.bump();
            }
        } else if c.is_ascii_alphanumeric() || c == '_' {
            cur.bump();
        } else {
            break;
        }
    }
    let text = cur.slice(start, cur.pos());
    if text.ends_with('j') || text.ends_with('J') {
        float = true;
    }
    (if float { TokKind::Float } else { TokKind::Int }, text)
}

/// Matching bracket index for every opener (`(`, `[`, `{`, `${`, `%{`) and closer.
/// Mismatched or unterminated brackets stay `None`.
pub(crate) fn match_brackets(toks: &[Tok]) -> Vec<Option<usize>> {
    let mut out = vec![None; toks.len()];
    let mut stack: Vec<(usize, &'static str)> = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        if t.kind != TokKind::Punct {
            continue;
        }
        match t.text.as_str() {
            "(" => stack.push((i, ")")),
            "[" => stack.push((i, "]")),
            "{" | "${" | "%{" => stack.push((i, "}")),
            "⟨" => stack.push((i, "⟩")),
            ")" | "]" | "}" | "⟩" => {
                if stack.last().is_some_and(|(_, close)| *close == t.text) {
                    if let Some((open, _)) = stack.pop() {
                        out[open] = Some(i);
                        out[i] = Some(open);
                    }
                } else if let Some(pos) = stack.iter().rposition(|(_, close)| *close == t.text) {
                    // Recover from unclosed inner brackets: close the nearest match.
                    let (open, _) = stack[pos];
                    stack.truncate(pos);
                    out[open] = Some(i);
                    out[i] = Some(open);
                }
            }
            _ => {}
        }
    }
    out
}

pub(crate) fn is_opener(t: &Tok) -> bool {
    t.kind == TokKind::Punct && matches!(t.text.as_str(), "(" | "[" | "{" | "${" | "%{" | "⟨")
}

pub(crate) fn is_closer(t: &Tok) -> bool {
    t.kind == TokKind::Punct && matches!(t.text.as_str(), ")" | "]" | "}" | "⟩")
}

/// Index just past the group opened at `i`, or `limit` when it is unterminated or
/// closes beyond `limit`.
pub(crate) fn skip_group(m: &[Option<usize>], i: usize, limit: usize) -> usize {
    match m.get(i).copied().flatten() {
        Some(close) if close > i && close < limit => close + 1,
        _ => limit,
    }
}

/// Split `[start, end)` at top-level (bracket depth 0) separators `sep`.
pub(crate) fn split_top_level(toks: &[Tok], m: &[Option<usize>], start: usize, end: usize, sep: &str) -> Vec<Range<usize>> {
    let mut out = Vec::new();
    let mut seg = start;
    let mut j = start;
    while j < end {
        if is_opener(&toks[j]) {
            j = skip_group(m, j, end);
            continue;
        }
        if toks[j].is(sep) {
            out.push(seg..j);
            seg = j + 1;
        }
        j += 1;
    }
    if seg < end {
        out.push(seg..end);
    }
    out
}

// ---------------------------------------------------------------------------
// Scope-aware emission
// ---------------------------------------------------------------------------

/// A lexical scope over token indices `[start, end)` binding names to replacements.
#[derive(Debug, Clone)]
pub(crate) struct Scope {
    pub start: usize,
    pub end: usize,
    pub names: BTreeMap<String, String>,
}

/// Per-token emission override.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Role {
    /// Emit the token text unchanged (keys, member names, declared item names).
    Verbatim,
    /// Emit this word instead of the token.
    Replace(String),
    /// Emit nothing (docstrings, imports).
    Skip,
    /// A name that is both a key and a use (`{ a }`, `inherit a;`): emit the text,
    /// then, when it resolves to a binding, the optional separator and the replacement.
    Shorthand(Option<&'static str>),
}

/// Scope and role analysis of one token range.
#[derive(Debug, Default)]
pub(crate) struct Analysis {
    pub scopes: Vec<Scope>,
    pub roles: BTreeMap<usize, Role>,
}

impl Analysis {
    /// Set a role unless one is already assigned.
    pub(crate) fn role(&mut self, i: usize, role: Role) {
        self.roles.entry(i).or_insert(role);
    }

    pub(crate) fn push_scope(&mut self, start: usize, end: usize, names: BTreeMap<String, String>) {
        if !names.is_empty() && end > start {
            self.scopes.push(Scope { start, end, names });
        }
    }
}

/// Fresh `$pN`/`$lN` numbering, in binding order, for one unit.
#[derive(Debug, Default)]
pub(crate) struct Counters {
    params: usize,
    locals: usize,
}

impl Counters {
    pub(crate) fn param(&mut self) -> String {
        let name = format!("$p{}", self.params);
        self.params += 1;
        name
    }

    pub(crate) fn local(&mut self) -> String {
        let name = format!("$l{}", self.locals);
        self.locals += 1;
        name
    }
}

/// Both normalized streams of one unit.
#[derive(Debug, Default, Clone)]
pub(crate) struct NormStream {
    pub strict: Vec<String>,
    pub literal: Vec<String>,
}

impl NormStream {
    fn word(&mut self, w: &str) {
        self.strict.push(w.to_owned());
        self.literal.push(w.to_owned());
    }

    fn literal_tok(&mut self, t: &Tok, hole: &str) {
        self.strict.push(format!("LIT:{}", t.text));
        self.literal.push(hole.to_owned());
    }
}

/// Language hooks for [`emit_range`].
pub(crate) struct EmitCtx<'a> {
    pub toks: &'a [Tok],
    pub is_keyword: fn(&str) -> bool,
    /// Unit's own name: unresolved references become `$SELF_FN`.
    pub self_name: Option<&'a str>,
}

/// Emit the normalized streams of `toks[range]` under `analysis`.
pub(crate) fn emit_range(ctx: &EmitCtx<'_>, range: Range<usize>, analysis: &Analysis) -> NormStream {
    let mut order: Vec<&Scope> = analysis.scopes.iter().collect();
    order.sort_by(|a, b| a.start.cmp(&b.start).then(b.end.cmp(&a.end)));
    let mut next = 0;
    let mut active: Vec<&Scope> = Vec::new();
    let mut out = NormStream::default();
    let end = range.end.min(ctx.toks.len());
    for i in range.start..end {
        while next < order.len() && order[next].start <= i {
            if order[next].end > i {
                active.push(order[next]);
            }
            next += 1;
        }
        active.retain(|s| s.end > i);
        let resolve = |name: &str| active.iter().rev().find_map(|s| s.names.get(name));
        let tok = &ctx.toks[i];
        match analysis.roles.get(&i) {
            Some(Role::Skip) => continue,
            Some(Role::Verbatim) => {
                out.word(&tok.text);
                continue;
            }
            Some(Role::Replace(w)) => {
                out.word(w);
                continue;
            }
            Some(Role::Shorthand(sep)) => {
                out.word(&tok.text);
                if let Some(r) = resolve(&tok.text).filter(|r| **r != tok.text) {
                    if let Some(sep) = sep {
                        out.word(sep);
                    }
                    out.word(r);
                }
                continue;
            }
            None => {}
        }
        if let Some(hole) = literal_hole(tok.kind) {
            out.literal_tok(tok, hole);
            continue;
        }
        if tok.kind == TokKind::Punct {
            out.word(&tok.text);
            continue;
        }
        let after_member = i > 0 && (ctx.toks[i - 1].is(".") || ctx.toks[i - 1].is("?."));
        if after_member || (ctx.is_keyword)(&tok.text) {
            out.word(&tok.text);
        } else if let Some(r) = resolve(&tok.text) {
            out.word(r);
        } else if ctx.self_name == Some(tok.text.as_str()) {
            out.word(SELF_FN);
        } else {
            out.word(&tok.text);
        }
    }
    out
}

pub(crate) const SELF_FN: &str = "$SELF_FN";

/// Identity and span of one extracted unit.
pub(crate) struct UnitSpec {
    pub kind: UnitKind,
    pub name: String,
    pub start_line: usize,
    pub end_line: usize,
    pub is_test: bool,
}

/// Hash both streams into an [`ExtractedUnit`].
pub(crate) fn build_unit(spec: UnitSpec, stream: NormStream) -> ExtractedUnit {
    let strict_blake3 = hash_tokens(&stream.strict);
    let literal_blake3 = hash_tokens(&stream.literal);
    let start_line = spec.start_line.max(1);
    let end_line = spec.end_line.max(start_line);
    ExtractedUnit {
        kind: spec.kind,
        symbol_name: spec.name,
        start_line,
        end_line,
        line_count: end_line - start_line + 1,
        normalized_tokens: stream.literal,
        blake3_hex: literal_blake3.clone(),
        strict_tokens: stream.strict,
        strict_blake3,
        literal_blake3,
        is_test: spec.is_test,
        visibility: Visibility::Public,
    }
}

/// Last line touched by `toks[range]` (or `fallback` when empty).
pub(crate) fn last_line(toks: &[Tok], range: Range<usize>, fallback: usize) -> usize {
    toks.get(range).map_or(fallback, |ts| ts.iter().map(|t| t.end_line).max().unwrap_or(fallback))
}

/// Number of lines of `source` after dropping a BOM (at least 1).
pub(crate) fn total_lines(source: &str) -> usize {
    source.strip_prefix('\u{feff}').unwrap_or(source).lines().count().max(1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AnalysisConfig, Analyzer, CrossRepoPolicy, ExactMatchKind};

    #[test]
    fn languages_resolve_from_paths_and_names() {
        assert_eq!(SourceLanguage::from_path("src/lib.rs"), Some(SourceLanguage::Rust));
        assert_eq!(SourceLanguage::from_path("nix/default.nix"), Some(SourceLanguage::Nix));
        assert_eq!(SourceLanguage::from_path("cfg/policy.ncl"), Some(SourceLanguage::Nickel));
        assert_eq!(SourceLanguage::from_path("pkg/mod.PY"), Some(SourceLanguage::Python));
        assert_eq!(SourceLanguage::from_path("Lean/Foo.lean"), Some(SourceLanguage::Lean));
        assert_eq!(SourceLanguage::from_path("kernels/blake3.nssa"), Some(SourceLanguage::Nssa));
        assert_eq!(SourceLanguage::from_path("include/npkg.h"), Some(SourceLanguage::C));
        assert_eq!(SourceLanguage::from_path("src/loader.c"), Some(SourceLanguage::C));
        assert_eq!(SourceLanguage::from_path("sdk/npkg.go"), Some(SourceLanguage::Go));
        for ext in ["ts", "tsx", "mts", "cts"] {
            assert_eq!(SourceLanguage::from_path(&format!("web/app.{ext}")), Some(SourceLanguage::TypeScript));
        }
        assert_eq!(SourceLanguage::from_path("README.md"), None);
        assert_eq!(SourceLanguage::from_path("Makefile"), None);
        assert_eq!(SourceLanguage::from_path("dir/.rs"), None);
        assert_eq!(SourceLanguage::from_path("a.rs/b"), None);
        for (name, lang) in [
            ("rust", SourceLanguage::Rust),
            ("RS", SourceLanguage::Rust),
            ("nix", SourceLanguage::Nix),
            ("ncl", SourceLanguage::Nickel),
            ("Nickel", SourceLanguage::Nickel),
            ("py", SourceLanguage::Python),
            ("python", SourceLanguage::Python),
            ("tsx", SourceLanguage::TypeScript),
            (" typescript ", SourceLanguage::TypeScript),
            ("lean", SourceLanguage::Lean),
            ("LEAN4", SourceLanguage::Lean),
            ("nssa", SourceLanguage::Nssa),
            ("noble", SourceLanguage::Nssa),
            ("NOBLE", SourceLanguage::Nssa),
            ("noble-ssa", SourceLanguage::Nssa),
            ("c", SourceLanguage::C),
            ("c99", SourceLanguage::C),
            ("go", SourceLanguage::Go),
            ("golang", SourceLanguage::Go),
        ] {
            assert_eq!(SourceLanguage::parse_name(name), Some(lang), "{name}");
        }
        assert_eq!(SourceLanguage::parse_name("cobol"), None);
        for lang in SourceLanguage::ALL {
            assert_eq!(SourceLanguage::parse_name(lang.name()), Some(lang));
            let json = serde_json::to_string(&lang).unwrap_or_default();
            assert_eq!(json, format!("\"{}\"", lang.name()));
        }
    }

    #[test]
    fn test_paths_follow_language_conventions() {
        assert!(SourceLanguage::Python.is_test_path("pkg/test_io.py"));
        assert!(SourceLanguage::Python.is_test_path("pkg/io_test.py"));
        assert!(SourceLanguage::Python.is_test_path("tests/helpers.py"));
        assert!(!SourceLanguage::Python.is_test_path("pkg/testing.py"));
        assert!(SourceLanguage::TypeScript.is_test_path("src/a.test.ts"));
        assert!(SourceLanguage::TypeScript.is_test_path("src/a.spec.tsx"));
        assert!(SourceLanguage::TypeScript.is_test_path("src/__tests__/a.ts"));
        assert!(!SourceLanguage::TypeScript.is_test_path("src/attest.ts"));
        assert!(SourceLanguage::Nix.is_test_path("tests\\vm.nix"));
        assert!(!SourceLanguage::Nix.is_test_path("pkgs/tests.nix"));
        assert!(SourceLanguage::Lean.is_test_path("tests/Basic.lean"));
        assert!(SourceLanguage::Lean.is_test_path("Test/Basic.lean"));
        assert!(SourceLanguage::Lean.is_test_path("Lean/SeqTest.lean"));
        assert!(SourceLanguage::Lean.is_test_path("Lean/test_seq.lean"));
        assert!(!SourceLanguage::Lean.is_test_path("Lean/Vermilion/Types.lean"));
        assert!(SourceLanguage::Go.is_test_path("sdk/npkg_test.go"));
        assert!(!SourceLanguage::Go.is_test_path("sdk/npkg.go"));
        assert!(SourceLanguage::C.is_test_path("src/test_loader.c"));
        assert!(!SourceLanguage::C.is_test_path("include/noble_npkg_core.h"));
        assert!(SourceLanguage::Nssa.is_test_path("kernels/foo_test.nssa"));
        assert!(!SourceLanguage::Nssa.is_test_path("kernels/blake3.nssa"));
    }

    #[test]
    fn rust_dispatch_matches_existing_extractor() {
        let src = "pub fn f(x: u32) -> u32 { let y = x + 1; y * 2 }";
        let via_lang = extract_source_for_language(SourceLanguage::Rust, src, 0, usize::MAX);
        let via_analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 0,
            min_file_tokens: usize::MAX,
            ..Default::default()
        })
        .extract_source(src);
        let (Some(a), Some(b)) = (via_lang, via_analyzer) else {
            panic!("rust source must parse");
        };
        assert_eq!(a.units.len(), 1);
        assert_eq!(a.units[0].strict_tokens, b.units[0].strict_tokens);
        assert_eq!(a.units[0].strict_blake3, b.units[0].strict_blake3);
        assert!(extract_source_for_language(SourceLanguage::Rust, "fn (", 0, 0).is_none());
    }

    #[test]
    fn non_rust_frontends_are_total_and_deterministic() {
        let nasty = [
            "",
            "\u{feff}",
            "\u{feff}x = 1",
            "\"unterminated",
            "'''",
            "''",
            "${${${",
            "%{%{",
            "m%\"open",
            "/* open",
            "`${`${`",
            "(((([[[[{{{{",
            "))))]]]]}}}}",
            "def f(:\n  return \"é🦀\n\tclass",
            "fun => => let in in",
            "{ a ? , }: @ @ :",
            "λ → ∀ x. 中文 \u{0} \r\n\r\n",
            "\\\\\\",
            "/re[/]gex/gi /",
            "x => { y = <div>it's</div> }",
            "/- outer /- nested unclosed",
            "s!\"unterminated {a + {b",
            "«unterminated guillemet",
            "r###\"unterminated raw",
            "def f (x : ⦃y : Type⦄) := ⟨x, '",
        ];
        for lang in [
            SourceLanguage::Nix,
            SourceLanguage::Nickel,
            SourceLanguage::Python,
            SourceLanguage::TypeScript,
            SourceLanguage::Lean,
            SourceLanguage::Nssa,
            SourceLanguage::C,
            SourceLanguage::Go,
        ] {
            for src in nasty {
                let a = extract_source_for_language(lang, src, 0, 0);
                let b = extract_source_for_language(lang, src, 0, 0);
                let (Some(a), Some(b)) = (a, b) else {
                    panic!("{lang} frontend must be total on {src:?}");
                };
                let ja = serde_json::to_string(&a).unwrap_or_default();
                let jb = serde_json::to_string(&b).unwrap_or_default();
                assert_eq!(ja, jb, "{lang} nondeterministic on {src:?}");
                for u in &a.units {
                    assert!(u.start_line >= 1 && u.end_line >= u.start_line, "{lang} {src:?}");
                    assert_eq!(u.line_count, u.end_line - u.start_line + 1);
                    assert_eq!(u.blake3_hex, u.literal_blake3);
                    assert_eq!(u.strict_tokens.len(), u.normalized_tokens.len());
                }
            }
        }
    }

    #[test]
    fn analyzer_ingests_non_rust_with_path_test_marking() {
        let src = "def compute(values, factor):\n    total = 0\n    for v in values:\n        total += v * factor\n    return total\n";
        let cfg = AnalysisConfig {
            min_fn_tokens: 5,
            min_file_tokens: usize::MAX,
            min_shared_shingles: 2,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..Default::default()
        };
        let analyzer = Analyzer::new(cfg.clone());
        let plain = analyzer.extract_source_for_language(SourceLanguage::Python, src);
        assert!(plain.is_some_and(|e| e.units.iter().all(|u| !u.is_test)));

        let mut analyzer = Analyzer::new(cfg);
        analyzer.ingest_source_for_language(SourceLanguage::Python, "r", "pkg/a.py", src);
        analyzer.ingest_source_for_language(SourceLanguage::Python, "r", "tests/test_a.py", src);
        let report = analyzer.finish();
        assert_eq!(report.files_indexed, 2);
        // ExcludeTests drops the test-path copy, so nothing pairs up.
        assert!(report.matches.is_empty());
        assert_eq!(report.files_skipped_parse_error, 0);
    }

    #[test]
    fn exact_kind_survives_cross_language_dispatch() {
        let a = "def f(a, b):\n    c = a + b\n    return c * 2\n";
        let b = "def g(x, y):\n    z = x + y\n    return z * 2\n";
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 5,
            min_file_tokens: usize::MAX,
            min_shared_shingles: 2,
            ..Default::default()
        });
        analyzer.ingest_source_for_language(SourceLanguage::Python, "ra", "a.py", a);
        analyzer.ingest_source_for_language(SourceLanguage::Python, "rb", "b.py", b);
        let report = analyzer.finish();
        assert_eq!(report.matches.len(), 1);
        assert_eq!(report.matches[0].exact_ast_match, ExactMatchKind::ExactNormalizedAst);
    }
}
