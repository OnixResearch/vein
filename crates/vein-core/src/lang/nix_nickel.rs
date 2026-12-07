//! Pure, zero-I/O Nix and Nickel frontend.
//!
//! One mode-stack lexer serves both dialects: `#` comments, Nix `/* */` comments, `"..."`
//! strings, Nix `''...''` indented strings, Nickel `m%"..."%` multiline strings, Nix path
//! and URI literals, and Nickel `'Tag` enum tags. String interpolations (`${...}` in Nix,
//! `%{...}` in Nickel) are split out of the string, so the code inside them is normalized
//! like any other code: `"a ${x} b"` lexes as `Str("a `, `${`, `x`, `}`, `Str( b")`.
//!
//! Units are bindings at any depth (Nix attribute-set and `let` bindings, Nickel record
//! fields and `let` bindings) with a value, named by their enclosing bindings joined with
//! `::` (`mkService::cfg`); the binding's own key becomes `$SELF_FN`. A binding under a
//! `test`/`tests`/`checks` (or `test_*`/`test-*`) key is test code. Nickel records whose
//! fields all carry contracts, and `[| 'A, 'B |]` enum contracts, also become
//! [`TypeShape`]s.
//!
//! Scope model: lambda parameters (`x:`, `{ a, b ? d, ... }@args:`, `fun x { a, b = c } =>`,
//! Nickel `let f x y = ...`) become `$pN`; `let` bindings and `match` arm binders become
//! `$lN`, in binding order. Attribute/field keys, names after `.`, names after Nix `?`
//! (has-attr), `inherit (src) ...` names, keywords, enum tags, and free names (builtins,
//! `with`-scoped names, outer bindings) stay verbatim. `inherit x;` keeps the key and adds
//! the resolved binding. Nickel `| doc "..."` metadata is dropped like a doc comment.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use super::{
    Analysis, Counters, Cursor, EmitCtx, Role, SELF_FN, Tok, TokKind, UnitSpec, build_unit,
    emit_range, is_closer, is_ident_continue, is_ident_start, is_opener, last_line, lex_number,
    match_brackets, skip_group, split_top_level, total_lines,
};
use crate::normalize::{FileExtraction, TypeDecl, TypeDeclKind, UnitKind};
use crate::types::TypeShape;

/// Extract binding units, Nickel-style shapes (none for Nix), and an optional whole-file
/// unit from Nix `source`.
pub fn extract_nix(source: &str, min_fn_tokens: usize, min_file_tokens: usize) -> FileExtraction {
    extract(source, Dialect::Nix, min_fn_tokens, min_file_tokens)
}

/// Extract binding units, contract shapes, and an optional whole-file unit from Nickel
/// `source`.
pub fn extract_nickel(source: &str, min_fn_tokens: usize, min_file_tokens: usize) -> FileExtraction {
    extract(source, Dialect::Nickel, min_fn_tokens, min_file_tokens)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Dialect {
    Nix,
    Nickel,
}

const NIX_KEYWORDS: &[&str] = &[
    "abort", "assert", "builtins", "else", "if", "import", "in", "inherit", "let", "null", "or",
    "rec", "then", "throw", "with",
];

const NICKEL_KEYWORDS: &[&str] = &[
    "Array", "Bool", "Dyn", "Number", "String", "default", "doc", "else", "force", "forall", "fun",
    "if", "import", "in", "include", "let", "match", "not_exported", "null", "optional", "priority",
    "rec", "std", "then",
];

fn is_nix_keyword(s: &str) -> bool {
    NIX_KEYWORDS.contains(&s)
}

fn is_nickel_keyword(s: &str) -> bool {
    NICKEL_KEYWORDS.contains(&s)
}

/// Longest operators first.
const NIX_OPS: &[&str] = &["...", "${", "++", "//", "==", "!=", "<=", ">=", "&&", "||", "->", "|>", "<|"];
const NICKEL_OPS: &[&str] = &["...", "=>", "->", "==", "!=", "<=", ">=", "&&", "||", "++", "|>", ".."];

/// Nickel annotation metadata that is not a contract.
const NICKEL_METADATA: &[&str] = &["default", "doc", "force", "not_exported", "optional", "priority"];

fn extract(source: &str, d: Dialect, min_fn_tokens: usize, min_file_tokens: usize) -> FileExtraction {
    let toks = lex(source, d);
    let m = match_brackets(&toks);
    let src = Src { d, toks: &toks, m: &m };
    let mut file = Builder::new(&src);
    file.run(0..toks.len());
    let is_keyword = src.keyword_fn();

    let named = src.named(&file.bindings);
    let mut units = Vec::new();
    for nb in &named {
        let b = nb.binding;
        let range = b.key.start..b.value.end;
        let mut builder = Builder::new(&src);
        builder.binding_params(b);
        builder.anno_roles(b);
        builder.run(range.clone());
        builder.analysis.roles.insert(b.key.start, Role::Replace(SELF_FN.to_owned()));
        for k in b.key.start + 1..b.key.end {
            builder.analysis.roles.insert(k, Role::Skip);
        }
        let self_name = src.single_name(b);
        let ctx = EmitCtx { toks: &toks, is_keyword, self_name };
        let stream = emit_range(&ctx, range.clone(), &builder.analysis);
        if stream.literal.len() < min_fn_tokens {
            continue;
        }
        let start_line = toks[b.key.start].line;
        let spec = UnitSpec {
            kind: UnitKind::Function,
            name: nb.symbol.clone(),
            start_line,
            end_line: last_line(&toks, range, start_line),
            is_test: nb.is_test,
        };
        units.push(build_unit(spec, stream));
    }

    if !toks.is_empty() {
        let ctx = EmitCtx { toks: &toks, is_keyword, self_name: None };
        let stream = emit_range(&ctx, 0..toks.len(), &file.analysis);
        if stream.literal.len() >= min_file_tokens {
            let spec = UnitSpec {
                kind: UnitKind::File,
                name: "<file>".to_owned(),
                start_line: 1,
                end_line: total_lines(source),
                is_test: false,
            };
            units.push(build_unit(spec, stream));
        }
    }

    let mut type_decls = Vec::new();
    let mut type_shapes = Vec::new();
    if d == Dialect::Nickel {
        for nb in &named {
            if let Some(shape) = src.contract_shape(nb) {
                type_decls.push(TypeDecl { kind: shape.kind, name: shape.name.clone(), line: shape.line });
                type_shapes.push(shape);
            }
        }
    }
    FileExtraction { units, type_decls, type_shapes }
}

// ---------------------------------------------------------------------------
// Lexer
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StrKind {
    /// Nix `"..."` (`${` interpolation, `\` escapes).
    NixDouble,
    /// Nickel `"..."` (`%{` interpolation, `\` escapes).
    NickelDouble,
    /// Nix `''...''` (`${` interpolation, `'''`/`''$`/`''\x` escapes).
    Indented,
    /// Nickel `m%"..."%` with this many `%` (interpolation `%{` with as many `%`).
    Multi(usize),
}

#[derive(Debug, Clone, Copy)]
enum Mode {
    /// Code; `depth` counts open braces so the `}` closing an interpolation is found.
    Code { depth: usize },
    /// Inside a string whose current segment started at char `seg_start` on `seg_line`.
    Str { kind: StrKind, seg_start: usize, seg_line: usize },
}

/// What one code-mode step produced.
enum Event {
    Token,
    Open,
    Close,
    Str(StrKind, usize, usize),
    Eof,
}

/// Where a string segment stopped.
enum StrStop {
    /// At an interpolation marker of this many chars (not yet consumed).
    Interp(usize),
    /// Past the closing delimiter, or at end of input.
    End,
}

fn lex(source: &str, d: Dialect) -> Vec<Tok> {
    let mut cur = Cursor::new(source);
    let mut toks = Vec::new();
    let mut modes = vec![Mode::Code { depth: 0 }];
    while let Some(&mode) = modes.last() {
        match mode {
            Mode::Str { kind, seg_start, seg_line } => {
                let stop = scan_string(&mut cur, kind);
                let text = cur.slice(seg_start, cur.pos());
                if !text.is_empty() {
                    toks.push(Tok::new(TokKind::Str, text, seg_line, cur.line()));
                }
                match stop {
                    StrStop::Interp(len) => {
                        let line = cur.line();
                        cur.bump_n(len);
                        let marker = if d == Dialect::Nix { "${" } else { "%{" };
                        toks.push(Tok::new(TokKind::Punct, marker, line, line));
                        modes.push(Mode::Code { depth: 0 });
                    }
                    StrStop::End => {
                        modes.pop();
                    }
                }
            }
            Mode::Code { depth } => match lex_code(&mut cur, d, &mut toks) {
                Event::Token => {}
                Event::Open => set_depth(&mut modes, depth + 1),
                Event::Close if depth == 0 && modes.len() > 1 => {
                    // The `}` ending an interpolation: resume the enclosing string.
                    modes.pop();
                    if let Some(Mode::Str { seg_start, seg_line, .. }) = modes.last_mut() {
                        *seg_start = cur.pos();
                        *seg_line = cur.line();
                    }
                }
                Event::Close => set_depth(&mut modes, depth.saturating_sub(1)),
                Event::Str(kind, seg_start, seg_line) => modes.push(Mode::Str { kind, seg_start, seg_line }),
                Event::Eof if modes.len() == 1 => break,
                Event::Eof => {
                    modes.pop();
                }
            },
        }
    }
    toks
}

fn set_depth(modes: &mut [Mode], value: usize) {
    if let Some(Mode::Code { depth }) = modes.last_mut() {
        *depth = value;
    }
}

/// Lex one code token (after skipping trivia).
fn lex_code(cur: &mut Cursor, d: Dialect, toks: &mut Vec<Tok>) -> Event {
    loop {
        match cur.peek() {
            None => return Event::Eof,
            Some(' ' | '\t' | '\r' | '\n' | '\x0c') => {
                cur.bump();
            }
            Some('#') => {
                while cur.peek().is_some_and(|c| c != '\n') {
                    cur.bump();
                }
            }
            Some('/') if d == Dialect::Nix && cur.peek_at(1) == Some('*') => {
                cur.bump_n(2);
                while !cur.at_end() && !cur.starts_with("*/") {
                    cur.bump();
                }
                cur.bump_n(2);
            }
            Some(_) => break,
        }
    }
    let (start, line) = (cur.pos(), cur.line());
    let Some(c) = cur.peek() else { return Event::Eof };
    if d == Dialect::Nix {
        if let Some(len) = nix_path_len(cur) {
            cur.bump_n(len);
            toks.push(Tok::new(TokKind::Path, cur.slice(start, cur.pos()), line, line));
            return Event::Token;
        }
        if let Some(len) = nix_uri_len(cur) {
            cur.bump_n(len);
            toks.push(Tok::new(TokKind::Str, cur.slice(start, cur.pos()), line, line));
            return Event::Token;
        }
        if cur.starts_with("''") {
            cur.bump_n(2);
            return Event::Str(StrKind::Indented, start, line);
        }
    }
    if c == '"' {
        cur.bump();
        let kind = if d == Dialect::Nix { StrKind::NixDouble } else { StrKind::NickelDouble };
        return Event::Str(kind, start, line);
    }
    if c.is_ascii_digit() {
        let (kind, text) = lex_number(cur);
        toks.push(Tok::new(kind, text, line, line));
        return Event::Token;
    }
    if d == Dialect::Nickel && c == '\'' && cur.peek_at(1).is_some_and(is_ident_start) {
        cur.bump();
        cur.take_while(is_name_continue);
        toks.push(Tok::new(TokKind::Ident, cur.slice(start, cur.pos()), line, line));
        return Event::Token;
    }
    if is_ident_start(c) {
        let word = cur.take_while(is_name_continue);
        if d == Dialect::Nickel && (word == "m" || word.ends_with("-s")) && cur.peek() == Some('%') {
            let n = (0..).take_while(|&k| cur.peek_at(k) == Some('%')).count();
            if cur.peek_at(n) == Some('"') {
                cur.bump_n(n + 1);
                return Event::Str(StrKind::Multi(n), start, line);
            }
        }
        let kind = if word == "true" || word == "false" { TokKind::Bool } else { TokKind::Ident };
        toks.push(Tok::new(kind, word, line, line));
        return Event::Token;
    }
    let ops = if d == Dialect::Nix { NIX_OPS } else { NICKEL_OPS };
    let text = match cur.eat_op(ops) {
        Some(op) => op.to_owned(),
        None => {
            cur.bump();
            c.to_string()
        }
    };
    let event = match text.as_str() {
        "{" | "${" => Event::Open,
        "}" => Event::Close,
        _ => Event::Token,
    };
    toks.push(Tok::new(TokKind::Punct, text, line, line));
    event
}

/// Identifier continuation shared by Nix and Nickel (`'` and `-` are name characters).
fn is_name_continue(c: char) -> bool {
    is_ident_continue(c) || c == '\'' || c == '-'
}

fn is_path_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-' | '+')
}

/// Length of a Nix path literal at the cursor: `<nixpkgs/lib>`, `./a`, `../a/b`, `/abs`,
/// `~/x`, or `a/b` (path characters with at least one `/segment`).
fn nix_path_len(cur: &Cursor) -> Option<usize> {
    let c = cur.peek()?;
    if c == '<' {
        let k = 1 + (1..).take_while(|&k| cur.peek_at(k).is_some_and(|c| is_path_char(c) || c == '/')).count();
        return (k > 1 && cur.peek_at(k) == Some('>')).then_some(k + 1);
    }
    let mut k = if c == '~' { 1 } else { (0..).take_while(|&k| cur.peek_at(k).is_some_and(is_path_char)).count() };
    let mut segments = 0;
    while cur.peek_at(k) == Some('/') && cur.peek_at(k + 1).is_some_and(is_path_char) {
        k += 1;
        while cur.peek_at(k).is_some_and(is_path_char) {
            k += 1;
        }
        segments += 1;
    }
    (segments > 0).then_some(k)
}

fn is_uri_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || "%/?:@&=+$,-_.!~*'".contains(c)
}

/// Length of a Nix URI literal (`https://example.org/x`) at the cursor.
fn nix_uri_len(cur: &Cursor) -> Option<usize> {
    if !cur.peek()?.is_ascii_alphabetic() {
        return None;
    }
    let scheme = 1 + (1..)
        .take_while(|&k| cur.peek_at(k).is_some_and(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.')))
        .count();
    if cur.peek_at(scheme) != Some(':') {
        return None;
    }
    let rest = (scheme + 1..).take_while(|&k| cur.peek_at(k).is_some_and(is_uri_char)).count();
    (rest > 0).then_some(scheme + 1 + rest)
}

/// Whether `n` `%` characters followed by `then` start at the cursor.
fn percents_then(cur: &Cursor, n: usize, then: char) -> bool {
    (0..n).all(|k| cur.peek_at(k) == Some('%')) && cur.peek_at(n) == Some(then)
}

/// Consume one string segment up to (not including) an interpolation marker, or through
/// the closing delimiter. Ends at end of input when unterminated.
fn scan_string(cur: &mut Cursor, kind: StrKind) -> StrStop {
    while let Some(c) = cur.peek() {
        match kind {
            StrKind::NixDouble | StrKind::NickelDouble => match c {
                '\\' => cur.bump_n(2),
                '"' => {
                    cur.bump();
                    return StrStop::End;
                }
                '$' if kind == StrKind::NixDouble && cur.peek_at(1) == Some('$') => cur.bump_n(2),
                '$' if kind == StrKind::NixDouble && cur.peek_at(1) == Some('{') => return StrStop::Interp(2),
                '%' if kind == StrKind::NickelDouble && cur.peek_at(1) == Some('{') => return StrStop::Interp(2),
                _ => {
                    cur.bump();
                }
            },
            StrKind::Indented => {
                if cur.starts_with("'''") || cur.starts_with("''$") {
                    cur.bump_n(3);
                } else if cur.starts_with("''\\") {
                    cur.bump_n(4);
                } else if cur.starts_with("''") {
                    cur.bump_n(2);
                    return StrStop::End;
                } else if cur.starts_with("$$") {
                    cur.bump_n(2);
                } else if cur.starts_with("${") {
                    return StrStop::Interp(2);
                } else {
                    cur.bump();
                }
            }
            StrKind::Multi(n) => {
                if c == '"' && (1..=n).all(|k| cur.peek_at(k) == Some('%')) {
                    cur.bump_n(n + 1);
                    return StrStop::End;
                }
                if percents_then(cur, n, '{') {
                    return StrStop::Interp(n + 1);
                }
                cur.bump();
            }
        }
    }
    StrStop::End
}

// ---------------------------------------------------------------------------
// Structure
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BindKind {
    /// Nix attribute-set binding `path = value;`.
    Attr,
    /// Nix or Nickel `let` binding.
    Let,
    /// Nix `inherit a b;`.
    Inherit,
    /// Nix `inherit (src) a b;` (`value` is the parenthesized source).
    InheritFrom,
    /// Nickel record field `path | annotations = value`.
    Field,
}

/// One binding: key tokens, Nickel `let f x y` parameters, annotations, and value.
#[derive(Debug, Clone)]
struct Binding {
    kind: BindKind,
    key: Range<usize>,
    params: Vec<usize>,
    anno: Range<usize>,
    value: Range<usize>,
}

/// Result of parsing one Nickel `let`.
struct NickelLet {
    bindings: Vec<Binding>,
    rec: bool,
    in_at: Option<usize>,
    body_end: usize,
}

/// A unit-worthy binding with its qualified name.
struct Named<'b> {
    binding: &'b Binding,
    symbol: String,
    is_test: bool,
}

struct Src<'a> {
    d: Dialect,
    toks: &'a [Tok],
    m: &'a [Option<usize>],
}

impl<'a> Src<'a> {
    fn keyword_fn(&self) -> fn(&str) -> bool {
        match self.d {
            Dialect::Nix => is_nix_keyword,
            Dialect::Nickel => is_nickel_keyword,
        }
    }

    fn keyword(&self, s: &str) -> bool {
        (self.keyword_fn())(s)
    }

    fn is(&self, i: usize, punct: &str) -> bool {
        self.toks.get(i).is_some_and(|t| t.is(punct))
    }

    fn is_word(&self, i: usize, word: &str) -> bool {
        self.toks.get(i).is_some_and(|t| t.is_word(word))
    }

    fn after_dot(&self, i: usize) -> bool {
        i > 0 && self.is(i - 1, ".")
    }

    /// Whether `t` can be bound as a parameter or local (`_` is a wildcard).
    fn bindable(&self, t: &Tok) -> bool {
        t.is_ident() && t.text != "_" && !self.keyword(&t.text) && !t.text.starts_with('\'')
    }

    /// Matching closer of the opener at `i` when it lies before `limit`.
    fn close(&self, i: usize, limit: usize) -> Option<usize> {
        self.m.get(i).copied().flatten().filter(|&c| c > i && c < limit)
    }

    /// Index of the first top-level token in `[s, e)` matching `pred`, or of an unmatched
    /// closer, or `e`.
    fn scan_to(&self, s: usize, e: usize, pred: impl Fn(&Tok) -> bool) -> usize {
        let mut j = s;
        while j < e {
            let t = &self.toks[j];
            if pred(t) || is_closer(t) {
                return j;
            }
            if is_opener(t) {
                j = skip_group(self.m, j, e);
                continue;
            }
            j += 1;
        }
        e
    }

    /// First top-level token in `[s, e)` matching `pred`.
    fn find_top(&self, s: usize, e: usize, pred: impl Fn(&Tok) -> bool) -> Option<usize> {
        let j = self.scan_to(s, e, &pred);
        self.toks.get(j).filter(|t| j < e && pred(t)).map(|_| j)
    }

    /// End of the expression starting at `s`: the first top-level `;` or `,`, unmatched
    /// closer, or `in`/`then`/`else` not opened inside it. Nix `with e;`/`assert e;`
    /// prefixes and `let` bindings do not end it.
    fn expr_end(&self, s: usize, e: usize) -> usize {
        let (mut lets, mut ifs, mut pending) = (0usize, 0usize, 0usize);
        let mut j = s;
        while j < e {
            let t = &self.toks[j];
            if is_opener(t) {
                j = skip_group(self.m, j, e);
                continue;
            }
            if is_closer(t) {
                return j;
            }
            if t.kind == TokKind::Ident {
                match t.text.as_str() {
                    "let" => lets += 1,
                    "in" if lets == 0 => return j,
                    "in" => lets -= 1,
                    "if" => ifs += 1,
                    "then" | "else" if ifs == 0 => return j,
                    "else" => ifs -= 1,
                    "with" | "assert" if self.d == Dialect::Nix && lets == 0 => pending += 1,
                    _ => {}
                }
            } else if lets == 0 && t.is(";") {
                if pending == 0 {
                    return j;
                }
                pending -= 1;
            } else if lets == 0 && t.is(",") {
                return j;
            }
            j += 1;
        }
        e
    }

    /// Nix bindings in `[s, e)` (an attribute set or `let` body). Returns them and the
    /// index where parsing stopped (`in`, an unmatched closer, or `e`).
    fn nix_binds(&self, s: usize, e: usize) -> (Vec<Binding>, usize) {
        let mut out = Vec::new();
        let mut j = s;
        while j < e {
            let t = &self.toks[j];
            if t.is_word("in") || is_closer(t) {
                return (out, j);
            }
            if t.is(";") {
                j += 1;
                continue;
            }
            if t.is_word("inherit") {
                let semi = self.scan_to(j + 1, e, |t| t.is(";") || t.is_word("in"));
                let (kind, names) = if self.is(j + 1, "(") {
                    (BindKind::InheritFrom, skip_group(self.m, j + 1, semi))
                } else {
                    (BindKind::Inherit, j + 1)
                };
                out.push(Binding { kind, key: names..semi, params: Vec::new(), anno: names..names, value: j + 1..names });
                j = if self.is(semi, ";") { semi + 1 } else { semi };
                continue;
            }
            let eq = self.scan_to(j, e, |t| t.is("=") || t.is(";") || t.is_word("in"));
            if eq < e && self.is(eq, ";") {
                // A binding without `=` (malformed): skip it.
                j = eq + 1;
                continue;
            }
            if eq >= e || !self.is(eq, "=") {
                return (out, eq.min(e));
            }
            let value_end = self.expr_end(eq + 1, e);
            out.push(Binding { kind: BindKind::Attr, key: j..eq, params: Vec::new(), anno: eq..eq, value: eq + 1..value_end });
            j = value_end;
        }
        (out, e)
    }

    /// Nickel record fields in `[s, e)`.
    fn nickel_fields(&self, s: usize, e: usize) -> Vec<Binding> {
        split_top_level(self.toks, self.m, s, e, ",")
            .into_iter()
            .filter(|seg| seg.start < seg.end && !self.is(seg.start, "..") && !self.is(seg.start, "..."))
            .map(|seg| {
                let key_end = self.scan_to(seg.start, seg.end, |t| t.is("|") || t.is(":") || t.is("="));
                let eq = self.find_top(key_end, seg.end, |t| t.is("="));
                Binding {
                    kind: BindKind::Field,
                    key: seg.start..key_end,
                    params: Vec::new(),
                    anno: key_end..eq.unwrap_or(seg.end),
                    value: eq.map_or(seg.end..seg.end, |q| q + 1..seg.end),
                }
            })
            .collect()
    }

    /// Parse the Nickel `let` at `i` (`let [rec] pat [params] [annots] = value [, ...] in body`).
    fn nickel_let(&self, i: usize, end: usize) -> NickelLet {
        let rec = self.is_word(i + 1, "rec");
        let mut k = if rec { i + 2 } else { i + 1 };
        let mut bindings = Vec::new();
        let stop = loop {
            let head_end = self.scan_to(k, end, |t| t.is("=") || t.is("|") || t.is(":") || t.is_word("in"));
            let eq = self.scan_to(head_end, end, |t| t.is("=") || t.is_word("in"));
            if !self.is(eq, "=") {
                break eq;
            }
            let named = head_end > k && self.toks[k].is_ident();
            let params = if named {
                (k + 1..head_end).filter(|&p| self.bindable(&self.toks[p])).collect()
            } else {
                Vec::new()
            };
            let key = if named { k..k + 1 } else { k..head_end };
            let value_end = self.expr_end(eq + 1, end);
            bindings.push(Binding { kind: BindKind::Let, key, params, anno: head_end..eq, value: eq + 1..value_end });
            if self.is(value_end, ",") {
                k = value_end + 1;
                continue;
            }
            break value_end;
        };
        let in_at = self.is_word(stop, "in").then_some(stop);
        let body_end = in_at.map_or(stop, |x| self.expr_end(x + 1, end));
        NickelLet { bindings, rec, in_at, body_end }
    }

    /// Whether the `{ ... }` closing at `c` is a Nix lambda pattern (`{ ... }:` or
    /// `{ ... }@alias:`).
    fn is_nix_pattern(&self, c: usize) -> bool {
        let alias_after = self.is(c + 1, "@") && self.toks.get(c + 2).is_some_and(Tok::is_ident) && self.is(c + 3, ":");
        alias_after || self.is(c + 1, ":")
    }

    /// Key text of a binding (token texts concatenated: `services.nginx`).
    fn key_text(&self, key: &Range<usize>) -> String {
        self.toks.get(key.clone()).map(|ts| ts.iter().map(|t| t.text.as_str()).collect()).unwrap_or_default()
    }

    /// The binding's name when its key is one identifier.
    fn single_name(&self, b: &Binding) -> Option<&'a str> {
        let toks: &'a [Tok] = self.toks;
        (b.key.len() == 1).then(|| &toks[b.key.start]).filter(|t| t.is_ident()).map(|t| t.text.as_str())
    }

    /// Unit-worthy bindings in source order, named by their enclosing bindings.
    fn named<'b>(&self, bindings: &'b [Binding]) -> Vec<Named<'b>> {
        let mut cands: Vec<&Binding> = bindings
            .iter()
            .filter(|b| matches!(b.kind, BindKind::Attr | BindKind::Let | BindKind::Field))
            .filter(|b| !b.key.is_empty() && !b.value.is_empty())
            .collect();
        cands.sort_by(|a, b| a.key.start.cmp(&b.key.start).then(b.value.end.cmp(&a.value.end)));
        cands.dedup_by(|a, b| a.key.start == b.key.start);
        // (value range, key text, is_test) of enclosing bindings.
        let mut stack: Vec<(Range<usize>, String, bool)> = Vec::new();
        let mut out = Vec::new();
        for b in cands {
            while stack.last().is_some_and(|(v, ..)| v.end <= b.key.start) {
                stack.pop();
            }
            let key = self.key_text(&b.key);
            let parents: Vec<&(Range<usize>, String, bool)> = stack.iter().filter(|(v, ..)| v.contains(&b.key.start)).collect();
            let is_test = parents.iter().any(|(.., t)| *t) || is_test_key(&key);
            let mut path: Vec<&str> = parents.iter().map(|(_, k, _)| k.as_str()).collect();
            path.push(&key);
            out.push(Named { binding: b, symbol: path.join("::"), is_test });
            stack.push((b.value.clone(), key, is_test));
        }
        out
    }

    /// Structural shape of a Nickel contract record (every field has a contract) or a
    /// `[| 'A, 'B |]` enum contract bound by `nb`.
    fn contract_shape(&self, nb: &Named<'_>) -> Option<TypeShape> {
        let b = nb.binding;
        if !matches!(b.kind, BindKind::Let | BindKind::Field) {
            return None;
        }
        let name = self.single_name(b)?;
        let v = b.value.clone();
        let close = self.close(v.start, v.end + 1).filter(|&c| c + 1 == v.end)?;
        let (kind, mut members) = if self.is(v.start, "{") {
            let mut members = Vec::new();
            for f in self.nickel_fields(v.start + 1, close) {
                let (optional, contracts) = self.contracts(&f.anno, name);
                if contracts.is_empty() || f.key.is_empty() {
                    return None;
                }
                let q = if optional { "?" } else { "" };
                members.push(format!("{}{q}:{}", self.key_text(&f.key), contracts.join("|")));
            }
            (TypeDeclKind::Struct, members)
        } else if self.is(v.start, "[") && self.is(v.start + 1, "|") && close >= v.start + 3 && self.is(close - 1, "|") {
            let members = split_top_level(self.toks, self.m, v.start + 2, close - 1, ",")
                .into_iter()
                .filter(|seg| seg.start < seg.end)
                .map(|seg| self.joined(seg, name).trim_start_matches('\'').to_owned())
                .collect();
            (TypeDeclKind::Enum, members)
        } else {
            return None;
        };
        if members.is_empty() {
            return None;
        }
        members.sort();
        let prefix = if kind == TypeDeclKind::Struct { "struct" } else { "enum" };
        let signature = format!("{prefix}{{{}}}", members.join(","));
        Some(TypeShape {
            kind,
            name: name.to_owned(),
            line: self.toks[b.key.start].line,
            is_test: nb.is_test,
            member_count: members.len(),
            serde_attrs: Vec::new(),
            shape_blake3: blake3::hash(signature.as_bytes()).to_hex().to_string(),
            canonical_signature: signature,
        })
    }

    /// Token texts of `range` joined by spaces, with `self_name` as `$SELF`.
    fn joined(&self, range: Range<usize>, self_name: &str) -> String {
        self.toks
            .get(range)
            .unwrap_or_default()
            .iter()
            .map(|t| if t.is_ident() && t.text == self_name { "$SELF" } else { t.text.as_str() })
            .collect::<Vec<_>>()
            .join(" ")
    }

    /// Contracts of a Nickel annotation `| C | doc "..." : T | optional`, plus whether
    /// it is `optional`. Metadata (`doc`, `default`, `priority`, ...) is dropped.
    fn contracts(&self, anno: &Range<usize>, self_name: &str) -> (bool, Vec<String>) {
        let mut seps = Vec::new();
        let mut j = anno.start;
        while j < anno.end {
            let t = &self.toks[j];
            if is_opener(t) {
                j = skip_group(self.m, j, anno.end);
                continue;
            }
            if t.is("|") || t.is(":") {
                seps.push(j);
            }
            j += 1;
        }
        let mut optional = false;
        let mut out = Vec::new();
        for (n, &sep) in seps.iter().enumerate() {
            let seg = sep + 1..seps.get(n + 1).copied().unwrap_or(anno.end);
            let Some(first) = self.toks.get(seg.start).filter(|_| seg.start < seg.end) else { continue };
            if first.is_word("optional") {
                optional = true;
            } else if !(first.is_ident() && NICKEL_METADATA.contains(&first.text.as_str())) {
                out.push(self.joined(seg, self_name));
            }
        }
        (optional, out)
    }
}

fn is_test_key(key: &str) -> bool {
    key.split('.').any(|part| {
        let part = part.trim_matches('"');
        matches!(part, "test" | "tests" | "checks") || part.starts_with("test_") || part.starts_with("test-")
    })
}

// ---------------------------------------------------------------------------
// Scope analysis
// ---------------------------------------------------------------------------

/// Linear scope/role analysis of one token range with fresh `$pN`/`$lN` numbering.
struct Builder<'a> {
    src: &'a Src<'a>,
    analysis: Analysis,
    counters: Counters,
    /// `{` tokens opening patterns or `match` arms rather than records/attribute sets.
    not_records: BTreeSet<usize>,
    /// Nix formal `?` tokens (default markers, not has-attr operators).
    formal_defaults: BTreeSet<usize>,
    /// Every binding found, for unit extraction.
    bindings: Vec<Binding>,
}

impl<'a> Builder<'a> {
    fn new(src: &'a Src<'a>) -> Self {
        Self {
            src,
            analysis: Analysis::default(),
            counters: Counters::default(),
            not_records: BTreeSet::new(),
            formal_defaults: BTreeSet::new(),
            bindings: Vec::new(),
        }
    }

    fn run(&mut self, range: Range<usize>) {
        let end = range.end.min(self.src.toks.len());
        for i in range.start..end {
            match self.src.d {
                Dialect::Nix => self.visit_nix(i, end),
                Dialect::Nickel => self.visit_nickel(i, end),
            }
        }
    }

    /// Bind token `tok` in `names` (reusing an existing replacement) and replace it.
    fn bind(&mut self, names: &mut BTreeMap<String, String>, tok: usize, param: bool) {
        let Some(t) = self.src.toks.get(tok).filter(|t| self.src.bindable(t)) else { return };
        let counters = &mut self.counters;
        let r = names
            .entry(t.text.clone())
            .or_insert_with(|| if param { counters.param() } else { counters.local() })
            .clone();
        self.analysis.roles.insert(tok, Role::Replace(r));
    }

    /// Give every top-level identifier of `key[from..]` `role`.
    fn key_roles_from(&mut self, key: &Range<usize>, from: usize, role: &Role) {
        let mut j = from;
        while j < key.end {
            let t = &self.src.toks[j];
            if is_opener(t) {
                j = skip_group(self.src.m, j, key.end);
                continue;
            }
            if t.is_ident() {
                self.analysis.role(j, role.clone());
            }
            j += 1;
        }
    }

    /// Roles for the key of an attribute, field, or inherit binding.
    fn key_roles(&mut self, b: &Binding) {
        let role = if b.kind == BindKind::Inherit { Role::Shorthand(None) } else { Role::Verbatim };
        self.key_roles_from(&b.key, b.key.start, &role);
    }

    /// Bind Nickel `let f x y = ...` parameters over the binding's value.
    fn binding_params(&mut self, b: &Binding) {
        if b.params.is_empty() {
            return;
        }
        let mut names = BTreeMap::new();
        for &p in &b.params {
            self.bind(&mut names, p, true);
        }
        self.analysis.push_scope(b.key.end, b.value.end, names);
    }

    /// Drop Nickel `| doc "..."` annotation segments.
    fn anno_roles(&mut self, b: &Binding) {
        let mut j = b.anno.start;
        while j < b.anno.end {
            let t = &self.src.toks[j];
            if is_opener(t) {
                j = skip_group(self.src.m, j, b.anno.end);
                continue;
            }
            if t.is("|") && self.src.is_word(j + 1, "doc") {
                let seg_end = self.src.scan_to(j + 1, b.anno.end, |t| t.is("|"));
                for k in j..seg_end {
                    self.analysis.roles.insert(k, Role::Skip);
                }
                j = seg_end;
                continue;
            }
            j += 1;
        }
    }

    // --- Nix ---------------------------------------------------------------

    fn visit_nix(&mut self, i: usize, end: usize) {
        let src = self.src;
        let t = &src.toks[i];
        if t.is("{") {
            match src.close(i, end) {
                Some(c) if src.is_nix_pattern(c) => self.nix_pattern(i, c, end),
                close => self.nix_attrset(i, close.unwrap_or(end)),
            }
        } else if t.is_word("let") && !src.is(i + 1, "{") {
            self.nix_let(i, end);
        } else if src.bindable(t) && src.is(i + 1, ":") && !src.after_dot(i) && !(i > 0 && src.is(i - 1, "@")) {
            let mut names = BTreeMap::new();
            self.bind(&mut names, i, true);
            let body_end = src.expr_end(i + 2, end);
            self.analysis.push_scope(i + 2, body_end, names);
        } else if t.is("?") && !self.formal_defaults.contains(&i) && src.toks.get(i + 1).is_some_and(Tok::is_ident) {
            self.analysis.role(i + 1, Role::Verbatim);
        }
    }

    /// `[alias@]{ a, b ? d, ... }[@alias]: body`.
    fn nix_pattern(&mut self, i: usize, c: usize, end: usize) {
        let src = self.src;
        let mut names = BTreeMap::new();
        self.not_records.insert(i);
        if i >= 2 && src.is(i - 1, "@") {
            self.bind(&mut names, i - 2, true);
        }
        for seg in split_top_level(src.toks, src.m, i + 1, c, ",") {
            if seg.start < seg.end && src.toks[seg.start].is_ident() {
                self.bind(&mut names, seg.start, true);
                if src.is(seg.start + 1, "?") {
                    self.formal_defaults.insert(seg.start + 1);
                }
            }
        }
        let colon = if src.is(c + 1, "@") {
            self.bind(&mut names, c + 2, true);
            c + 3
        } else {
            c + 1
        };
        let body_end = src.expr_end(colon + 1, end);
        self.analysis.push_scope(i, body_end, names);
    }

    fn nix_attrset(&mut self, i: usize, c: usize) {
        let (binds, _) = self.src.nix_binds(i + 1, c);
        for b in binds {
            self.key_roles(&b);
            self.bindings.push(b);
        }
    }

    fn nix_let(&mut self, i: usize, end: usize) {
        let src = self.src;
        let (binds, stop) = src.nix_binds(i + 1, end);
        let mut names = BTreeMap::new();
        for mut b in binds {
            if b.kind == BindKind::Attr {
                b.kind = BindKind::Let;
                self.bind(&mut names, b.key.start, false);
                self.key_roles_from(&b.key, b.key.start + 1, &Role::Verbatim);
            } else {
                self.key_roles(&b);
            }
            self.bindings.push(b);
        }
        let body_end = if src.is_word(stop, "in") { src.expr_end(stop + 1, end) } else { stop };
        self.analysis.push_scope(i + 1, body_end, names);
    }

    // --- Nickel ------------------------------------------------------------

    fn visit_nickel(&mut self, i: usize, end: usize) {
        let src = self.src;
        let t = &src.toks[i];
        if t.is_word("fun") && !src.after_dot(i) {
            self.nickel_fun(i, end);
        } else if t.is_word("let") && !src.after_dot(i) {
            self.nickel_let(i, end);
        } else if t.is_word("match") && src.is(i + 1, "{") {
            self.nickel_match(i + 1, end);
        } else if t.is("{") && !self.not_records.contains(&i) {
            let c = src.close(i, end).unwrap_or(end);
            for b in src.nickel_fields(i + 1, c) {
                self.key_roles(&b);
                self.anno_roles(&b);
                self.bindings.push(b);
            }
        }
    }

    /// Token indices bound by the Nickel pattern `r`, in source order. Record-pattern keys
    /// with a sub-pattern (`{ key = pat }`) become verbatim.
    fn pattern_binders(&mut self, r: Range<usize>) -> Vec<usize> {
        let src = self.src;
        let mut out = Vec::new();
        let mut work = vec![r];
        while let Some(r) = work.pop() {
            let mut j = r.start;
            while j < r.end {
                let t = &src.toks[j];
                if t.is("{") {
                    let c = src.close(j, r.end).unwrap_or(r.end);
                    self.not_records.insert(j);
                    for seg in split_top_level(src.toks, src.m, j + 1, c, ",") {
                        if seg.start >= seg.end || !src.toks[seg.start].is_ident() {
                            continue;
                        }
                        let k = seg.start;
                        let stop = src.scan_to(k + 1, seg.end, |t| t.is("?") || t.is("|"));
                        match src.find_top(k + 1, stop, |t| t.is("=")) {
                            Some(eq) => {
                                self.analysis.roles.insert(k, Role::Verbatim);
                                work.push(eq + 1..stop);
                            }
                            None => out.push(k),
                        }
                    }
                    j = c + 1;
                } else if t.is("[") || t.is("(") {
                    let c = src.close(j, r.end).unwrap_or(r.end);
                    work.push(j + 1..c);
                    j = c + 1;
                } else {
                    if src.bindable(t) && !src.after_dot(j) {
                        out.push(j);
                    }
                    j += 1;
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    fn nickel_fun(&mut self, i: usize, end: usize) {
        let src = self.src;
        let Some(arrow) = src.find_top(i + 1, end, |t| t.is("=>")) else { return };
        let mut names = BTreeMap::new();
        for p in self.pattern_binders(i + 1..arrow) {
            self.bind(&mut names, p, true);
        }
        let body_end = src.expr_end(arrow + 1, end);
        self.analysis.push_scope(arrow + 1, body_end, names);
    }

    fn nickel_let(&mut self, i: usize, end: usize) {
        let src = self.src;
        let parsed = src.nickel_let(i, end);
        let mut names = BTreeMap::new();
        for b in &parsed.bindings {
            if src.single_name(b).is_some() {
                self.bind(&mut names, b.key.start, false);
            } else {
                for p in self.pattern_binders(b.key.clone()) {
                    self.bind(&mut names, p, false);
                }
            }
            self.binding_params(b);
            self.anno_roles(b);
        }
        let scope_start = match (parsed.rec, parsed.bindings.first(), parsed.in_at) {
            (true, Some(first), _) => first.value.start,
            (_, _, Some(in_at)) => in_at + 1,
            _ => parsed.body_end,
        };
        self.analysis.push_scope(scope_start, parsed.body_end, names);
        self.bindings.extend(parsed.bindings);
    }

    fn nickel_match(&mut self, open: usize, end: usize) {
        let src = self.src;
        let c = src.close(open, end).unwrap_or(end);
        self.not_records.insert(open);
        for arm in split_top_level(src.toks, src.m, open + 1, c, ",") {
            let Some(arrow) = src.find_top(arm.start, arm.end, |t| t.is("=>")) else { continue };
            let mut names = BTreeMap::new();
            for p in self.pattern_binders(arm.start..arrow) {
                self.bind(&mut names, p, false);
            }
            self.analysis.push_scope(arrow + 1, arm.end, names);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::SourceLanguage;
    use crate::normalize::ExtractedUnit;
    use crate::{AnalysisConfig, Analyzer, ExactMatchKind};

    fn nix(src: &str) -> Vec<ExtractedUnit> {
        extract_nix(src, 0, usize::MAX).units
    }

    fn ncl(src: &str) -> Vec<ExtractedUnit> {
        extract_nickel(src, 0, usize::MAX).units
    }

    fn unit<'a>(us: &'a [ExtractedUnit], name: &str) -> &'a ExtractedUnit {
        let names: Vec<&str> = us.iter().map(|u| u.symbol_name.as_str()).collect();
        us.iter().find(|u| u.symbol_name == name).unwrap_or_else(|| panic!("no {name} in {names:?}"))
    }

    fn joined(u: &ExtractedUnit) -> String {
        u.strict_tokens.join(" ")
    }

    fn texts(src: &str, d: Dialect) -> Vec<String> {
        lex(src, d).into_iter().map(|t| t.text).collect()
    }

    fn analyzer(min_fn_tokens: usize) -> Analyzer {
        Analyzer::new(AnalysisConfig {
            min_fn_tokens,
            min_file_tokens: usize::MAX,
            min_shared_shingles: 5,
            ..Default::default()
        })
    }

    const NIX_A: &str = r#"
{
  mkService = { pkgs, lib }: name:
    let
      cfg = pkgs.config.${name};
      port = cfg.port or 8080;
    in
    lib.mkIf cfg.enable {
      description = "service ${name}";
      after = [ "network.target" ];
      serviceConfig.ExecStart = "${pkgs.hello}/bin/hello --port ${toString port}";
    };
}
"#;

    const NIX_B: &str = r#"
{
  mkService = { p, l }: n:
    let
      c = p.config.${n};
      pt = c.port or 8080;
    in
    l.mkIf c.enable {
      description = "service ${n}";
      after = [ "network.target" ];
      serviceConfig.ExecStart = "${p.hello}/bin/hello --port ${toString pt}";
    };
}
"#;

    #[test]
    fn nix_lexer_splits_interpolation_paths_and_strings() {
        let toks = texts("x = \"a ${b} c\" + ''d ${e} ''${f} ''' g'' + ./src/x.c + <nixpkgs> + https://x.org/a;", Dialect::Nix);
        assert_eq!(
            toks,
            [
                "x", "=", "\"a ", "${", "b", "}", " c\"", "+", "''d ", "${", "e", "}", " ''${f} ''' g''", "+",
                "./src/x.c", "+", "<nixpkgs>", "+", "https://x.org/a", ";"
            ]
        );
        let kinds: Vec<TokKind> = lex("./a 1.5 2 true /* c */ # d\nfoo-bar' a // b", Dialect::Nix).iter().map(|t| t.kind).collect();
        assert_eq!(
            kinds,
            [TokKind::Path, TokKind::Float, TokKind::Int, TokKind::Bool, TokKind::Ident, TokKind::Ident, TokKind::Punct, TokKind::Ident]
        );
        // Nested braces inside an interpolation stay in code mode.
        assert_eq!(texts("\"${ { a = 1; }.a }!\"", Dialect::Nix), ["\"", "${", "{", "a", "=", "1", ";", "}", ".", "a", "}", "!\""]);
    }

    #[test]
    fn nickel_lexer_handles_multiline_strings_and_tags() {
        let toks = texts("m%\"a %{x} \"b\" \"% 'Tag \"q %{z}\" nix-s%%\"%%{w} %{lit}\"%%", Dialect::Nickel);
        assert_eq!(
            toks,
            ["m%\"a ", "%{", "x", "}", " \"b\" \"%", "'Tag", "\"q ", "%{", "z", "}", "\"", "nix-s%%\"", "%{", "w", "}", " %{lit}\"%%"]
        );
        assert_eq!(texts("[| 'A, 'B |] a => b .. c", Dialect::Nickel), ["[", "|", "'A", ",", "'B", "|", "]", "a", "=>", "b", "..", "c"]);
    }

    #[test]
    fn nix_renamed_functions_normalize_identically() {
        let (a, b) = (nix(NIX_A), nix(NIX_B));
        let (ua, ub) = (unit(&a, "mkService"), unit(&b, "mkService"));
        assert_eq!(ua.kind, UnitKind::Function);
        assert_eq!(ua.strict_tokens, ub.strict_tokens);
        assert_eq!(ua.strict_blake3, ub.strict_blake3);
        let toks = joined(ua);
        assert!(toks.starts_with("$SELF_FN = { $p0 , $p1 } : $p2 : let $l0 = $p0 . config . ${ $p2 } ;"), "{toks}");
        assert!(toks.contains("$l1 = $l0 . port or LIT:8080 ; in $p1 . mkIf $l0 . enable {"), "{toks}");
        assert!(toks.contains("description = LIT:\"service  ${ $p2 } LIT:\""), "{toks}");
        assert!(toks.contains("serviceConfig . ExecStart = LIT:\" ${ $p0 . hello } LIT:/bin/hello --port  ${ toString $l1 }"), "{toks}");
        assert_eq!((ua.start_line, ua.end_line), (3, 12));
        assert_eq!(unit(&a, "mkService::cfg").start_line, 5);
        assert!(unit(&a, "mkService::serviceConfig.ExecStart").strict_tokens.starts_with(&["$SELF_FN".to_owned(), "=".to_owned()]));
    }

    #[test]
    fn nix_analyzer_matches_renames_but_not_call_swaps() {
        let mut an = analyzer(25);
        an.ingest_source_for_language(SourceLanguage::Nix, "ra", "a.nix", NIX_A);
        an.ingest_source_for_language(SourceLanguage::Nix, "rb", "b.nix", NIX_B);
        let report = an.finish();
        assert_eq!(report.matches.len(), 1, "{:?}", report.matches);
        assert_eq!(report.matches[0].exact_ast_match, ExactMatchKind::ExactNormalizedAst);
        assert_eq!(report.matches[0].left.symbol, "mkService");

        for (from, to) in [("l.mkIf", "l.mkMerge"), ("toString pt", "toJSON pt")] {
            let swapped = NIX_B.replace(from, to);
            let (a, b) = (nix(NIX_A), nix(&swapped));
            let (ua, ub) = (unit(&a, "mkService"), unit(&b, "mkService"));
            assert_ne!(ua.strict_blake3, ub.strict_blake3, "{to}");
            assert_ne!(ua.literal_blake3, ub.literal_blake3, "{to}");
            let mut an = analyzer(25);
            an.ingest_source_for_language(SourceLanguage::Nix, "ra", "a.nix", NIX_A);
            an.ingest_source_for_language(SourceLanguage::Nix, "rb", "b.nix", &swapped);
            let report = an.finish();
            assert!(report.matches.iter().all(|m| m.exact_ast_match == ExactMatchKind::NearClone), "{to}: {:?}", report.matches);
        }
    }

    #[test]
    fn nix_scoping_rules() {
        let src = r#"/* header */ { lib, ... }@args:
let
  # helpers
  inherit (lib) mkOption types;
  helper = x: y: x + y;
  src = ./src/main.c;
  text = ''
    v ${lib.version}
  '';
in rec {
  inherit helper src;
  value = with lib; helper 1 2;
  has = args ? foo.bar;
  fact = n: if n < 2 then 1 else n * fact (n - 1);
  opt = { default ? args.x, lib }: default + lib;
}
"#;
        let ex = extract_nix(src, 0, 0);
        let file = joined(unit(&ex.units, "<file>"));
        assert!(file.starts_with("{ $p0 , ... } @ $p1 : let inherit ( $p0 ) mkOption types ;"), "{file}");
        assert!(file.contains("$l0 = $p2 : $p3 : $p2 + $p3 ;"), "{file}");
        assert!(file.contains("$l1 = LIT:./src/main.c ;"), "{file}");
        assert!(file.contains("$l2 = LIT:''\n    v  ${ $p0 . version } LIT:\n  '' ;"), "{file}");
        assert!(file.contains("in rec { inherit helper $l0 src $l1 ;"), "{file}");
        assert!(file.contains("value = with $p0 ; $l0 LIT:1 LIT:2 ;"), "{file}");
        assert!(file.contains("has = $p1 ? foo . bar ;"), "{file}");
        assert!(!file.contains("header") && !file.contains("helpers"), "{file}");

        let fact = unit(&ex.units, "fact");
        assert_eq!(joined(fact), "$SELF_FN = $p0 : if $p0 < LIT:2 then LIT:1 else $p0 * $SELF_FN ( $p0 - LIT:1 )");
        assert_eq!((fact.start_line, fact.end_line), (14, 14));
        let helper = unit(&ex.units, "helper");
        assert_eq!(joined(helper), "$SELF_FN = $p0 : $p1 : $p0 + $p1");
        // Formals shadow the outer `lib`; defaults see sibling formals and outer names.
        let opt = unit(&ex.units, "opt");
        assert_eq!(joined(opt), "$SELF_FN = { $p0 ? args . x , $p1 } : $p0 + $p1");
        assert_eq!(ex.units.last().map(|u| u.kind), Some(UnitKind::File));
        assert!(ex.type_shapes.is_empty());
    }

    #[test]
    fn nix_test_bindings_and_literals() {
        let src = "{\n  checks.x86_64-linux.smoke = run \"a\" 1;\n  tests = { vm = run \"b\" 2; };\n  pkg = run \"c\" 3;\n}\n";
        let us = nix(src);
        assert!(unit(&us, "checks.x86_64-linux.smoke").is_test);
        assert!(unit(&us, "tests").is_test);
        assert!(unit(&us, "tests::vm").is_test);
        let pkg = unit(&us, "pkg");
        assert!(!pkg.is_test);
        let vm = unit(&us, "tests::vm");
        assert_ne!(pkg.strict_blake3, vm.strict_blake3);
        assert_eq!(pkg.literal_blake3, vm.literal_blake3);
        assert_eq!(pkg.normalized_tokens, ["$SELF_FN", "=", "run", "$STR", "$INT"]);
    }

    const NCL_A: &str = r#"
let make_greeting = fun name punct =>
  let base = "Hello, %{name}" in
  std.string.join "" [base, punct, std.string.uppercase name]
in
{ greet = make_greeting }
"#;

    const NCL_B: &str = r#"
let make_greeting = fun who mark =>
  let b = "Hello, %{who}" in
  std.string.join "" [b, mark, std.string.uppercase who]
in
{ greet = make_greeting }
"#;

    #[test]
    fn nickel_renamed_functions_normalize_identically() {
        let (a, b) = (ncl(NCL_A), ncl(NCL_B));
        let (ua, ub) = (unit(&a, "make_greeting"), unit(&b, "make_greeting"));
        assert_eq!(ua.strict_blake3, ub.strict_blake3);
        let toks = joined(ua);
        assert_eq!(
            toks,
            "$SELF_FN = fun $p0 $p1 => let $l0 = LIT:\"Hello,  %{ $p0 } LIT:\" in std . string . join LIT:\"\" [ $l0 , $p1 , std . string . uppercase $p0 ]"
        );
        assert_eq!((ua.start_line, ua.end_line), (2, 4));
        let file = extract_nickel(NCL_A, 0, 0);
        let file = joined(unit(&file.units, "<file>"));
        assert!(file.starts_with("let $l0 = fun $p0 $p1 => let $l1 ="), "{file}");
        assert!(file.ends_with("in { greet = $l0 }"), "{file}");
    }

    #[test]
    fn nickel_analyzer_classifies_renames_and_literals() {
        let mut an = analyzer(15);
        an.ingest_source_for_language(SourceLanguage::Nickel, "ra", "a.ncl", NCL_A);
        an.ingest_source_for_language(SourceLanguage::Nickel, "rb", "b.ncl", NCL_B);
        let report = an.finish();
        assert_eq!(report.matches.len(), 1, "{:?}", report.matches);
        assert_eq!(report.matches[0].exact_ast_match, ExactMatchKind::ExactNormalizedAst);

        let howdy = NCL_B.replace("Hello, ", "Howdy, ");
        let mut an = analyzer(15);
        an.ingest_source_for_language(SourceLanguage::Nickel, "ra", "a.ncl", NCL_A);
        an.ingest_source_for_language(SourceLanguage::Nickel, "rb", "b.ncl", &howdy);
        let report = an.finish();
        assert_eq!(report.matches.len(), 1, "{:?}", report.matches);
        assert_eq!(report.matches[0].exact_ast_match, ExactMatchKind::LiteralParameterized);

        let swapped = NCL_B.replace("uppercase", "lowercase");
        let (a, b) = (ncl(NCL_A), ncl(&swapped));
        assert_ne!(unit(&a, "make_greeting").literal_blake3, unit(&b, "make_greeting").literal_blake3);
    }

    const NCL_CONTRACTS: &str = r#"
let Port = std.contract.from_predicate (fun p => p > 0) in
let Server = {
  host | String | doc "Host name",
  port | Port | default = 8080,
  tags | Array String | optional,
} in
let Color = [| 'Red, 'Green |] in
let describe = fun c => c |> match {
  'Red => "warm",
  'Wrap inner => inner,
  _ => m%"
    cool %{std.to_string c}
  "%,
} in
let add x y = x + y in
let rec count = fun n => if n == 0 then 0 else count (n - 1) in
{
  server | Server = { host = "localhost", port = 80 },
  total = add 1 2,
  pick = fun { a, b = renamed, .. } => a + renamed,
}
"#;

    #[test]
    fn nickel_contracts_become_type_shapes() {
        let ex = extract_nickel(NCL_CONTRACTS, 0, usize::MAX);
        let shapes: Vec<(&str, TypeDeclKind, &str, usize)> = ex
            .type_shapes
            .iter()
            .map(|s| (s.name.as_str(), s.kind, s.canonical_signature.as_str(), s.member_count))
            .collect();
        assert_eq!(
            shapes,
            [
                ("Server", TypeDeclKind::Struct, "struct{host:String,port:Port,tags?:Array String}", 3),
                ("Color", TypeDeclKind::Enum, "enum{Green,Red}", 2),
            ]
        );
        assert_eq!(ex.type_decls.len(), 2);
        assert_eq!(ex.type_shapes[0].line, 3);
        // Field order does not matter; contracts do.
        let reordered = NCL_CONTRACTS.replace(
            "host | String | doc \"Host name\",\n  port | Port | default = 8080,",
            "port | Port,\n  host | String,",
        );
        let other = extract_nickel(&reordered, 0, usize::MAX);
        assert_eq!(other.type_shapes[0].shape_blake3, ex.type_shapes[0].shape_blake3);
        let retyped = extract_nickel(&NCL_CONTRACTS.replace("host | String", "host | Number"), 0, usize::MAX);
        assert_ne!(retyped.type_shapes[0].shape_blake3, ex.type_shapes[0].shape_blake3);
        // A record with an unannotated field is data, not a contract.
        assert!(extract_nickel("let A = { a | Number, b = 1 } in A", 0, 0).type_shapes.is_empty());
    }

    #[test]
    fn nickel_scoping_rules() {
        let us = ncl(NCL_CONTRACTS);
        let server = joined(unit(&us, "Server"));
        assert_eq!(server, "$SELF_FN = { host | String , port | Port | default = LIT:8080 , tags | Array String | optional , }");
        let describe = joined(unit(&us, "describe"));
        assert!(describe.starts_with("$SELF_FN = fun $p0 => $p0 |> match { 'Red => LIT:\"warm\" , 'Wrap $l0 => $l0 , _ =>"), "{describe}");
        assert!(describe.contains("%{ std . to_string $p0 }"), "{describe}");
        assert_eq!(joined(unit(&us, "add")), "$SELF_FN $p0 $p1 = $p0 + $p1");
        assert_eq!(
            joined(unit(&us, "count")),
            "$SELF_FN = fun $p0 => if $p0 == LIT:0 then LIT:0 else $SELF_FN ( $p0 - LIT:1 )"
        );
        assert_eq!(joined(unit(&us, "pick")), "$SELF_FN = fun { $p0 , b = $p1 , .. } => $p0 + $p1");
        assert_eq!(joined(unit(&us, "server")), "$SELF_FN | Server = { host = LIT:\"localhost\" , port = LIT:80 }");
        assert_eq!(joined(unit(&us, "server::port")), "$SELF_FN = LIT:80");
        let file = joined(&extract_nickel(NCL_CONTRACTS, 0, 0).units.pop().unwrap_or_else(|| panic!("file unit")));
        assert!(!file.contains("Host name"), "{file}");
        assert!(file.contains("total = $l5 LIT:1 LIT:2"), "{file}");
    }

    #[test]
    fn malformed_input_never_panics() {
        for src in [
            "",
            "\u{feff}",
            "\u{feff}{ a = 1; }",
            "\"${",
            "\"${ \"${ \"${",
            "''${''${",
            "m%\"%{m%\"%{",
            "m%%%",
            "/* open",
            "{ a ? , }: @ @ :",
            "{ a, b }@",
            "@{ }:",
            "let in in let",
            "let a = in",
            "let rec = fun => in ,",
            "fun {a = {b = [c, (d}] => a",
            "match { => , 'A => }",
            "inherit ( ; inherit",
            "x: y: z:",
            "a.b.c = ; = ; ;",
            "{ ${x} = 1; \"y\".${z} = 2; }",
            "[| 'A, |] { | } { a | }",
            "λ: 中文 → 🦀 \u{0} \r\n\\",
            "<nix <> ~/ ./ ../ a/ /",
            "x = 'a",
            "))) }}} ]]] ((( {{{",
        ] {
            for d in [Dialect::Nix, Dialect::Nickel] {
                let a = extract(src, d, 0, 0);
                let b = extract(src, d, 0, 0);
                assert_eq!(a.units.len(), b.units.len(), "{d:?} {src:?}");
                for u in &a.units {
                    assert!(u.start_line >= 1 && u.end_line >= u.start_line, "{d:?} {src:?}");
                    assert_eq!(u.strict_tokens.len(), u.normalized_tokens.len());
                }
            }
        }
        let deep = "{".repeat(5000) + &"fun {a = ".repeat(300) + &"\"${".repeat(2000);
        for d in [Dialect::Nix, Dialect::Nickel] {
            let _ = extract(&deep, d, 0, 0);
        }
    }

    #[test]
    fn bom_and_crlf_do_not_shift_lines() {
        let plain = nix("{\n  f = x: x + 1;\n}\n");
        let bom = nix("\u{feff}{\r\n  f = x: x + 1;\r\n}\r\n");
        let (a, b) = (unit(&plain, "f"), unit(&bom, "f"));
        assert_eq!((a.start_line, a.end_line), (2, 2));
        assert_eq!((b.start_line, b.end_line), (2, 2));
        assert_eq!(a.strict_blake3, b.strict_blake3);
    }
}
#[cfg(test)]
mod perf_tmp {
    use super::*;
    #[test]
    fn perf_parts() {
        for (label, s) in [("b+f", "{".repeat(5000) + &"fun {a = ".repeat(300)), ("f+i", "fun {a = ".repeat(300) + &"\"${".repeat(2000)), ("b+i", "{".repeat(5000) + &"\"${".repeat(2000)), ("f600+i", "fun {a = ".repeat(600) + &"\"${".repeat(2000))] {
            for d in [Dialect::Nix, Dialect::Nickel] {
                let t = std::time::Instant::now();
                let toks = lex(&s, d);
                let lexed = t.elapsed();
                let ex = extract(&s, d, 0, 0);
                eprintln!("{label} {d:?} toks={} lex={lexed:?} total={:?} units={}", toks.len(), t.elapsed(), ex.units.len());
            }
        }
    }
}
