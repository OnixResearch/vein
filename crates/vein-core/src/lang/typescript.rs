//! Pure, zero-I/O TypeScript (and TSX) frontend.
//!
//! The lexer handles `//`/`/* */` comments, `'`/`"` strings (ending at an unescaped
//! newline), template literals with nested `${ ... }` expressions, regex literals (by the
//! previous token), numbers, and operators; JSX text is lexed as ordinary tokens, so it
//! never derails the extractor.
//!
//! Units: `function name(...) {}` (with `export`/`default` dropped and `async` kept),
//! `const|let|var name = [async] (...) => ...` / `= function ...`, and class methods and
//! arrow-function properties (`Class::method`). Units inside `describe`/`it`/`test`/hook
//! callbacks are test code.
//!
//! Scope model: every function-like (declaration, expression, arrow, method) binds its
//! parameters as `$pN` and its `const`/`let`/`var` declarations (destructuring included,
//! nested functions excluded) as `$lN` in binding order; `catch (e)` binds `e` as a local.
//! Member names after `.`/`?.`, object keys, class member names, keywords, and free names
//! stay verbatim; shorthand properties expand to `key : $lN`.

use std::collections::BTreeMap;

use super::{
    Analysis, Counters, Cursor, EmitCtx, Role, Tok, TokKind, UnitSpec, build_unit, emit_range,
    is_closer, is_ident_continue, is_ident_start, is_opener, last_line, lex_number, match_brackets,
    skip_group, split_top_level,
};
use crate::normalize::{FileExtraction, UnitKind};

const KEYWORDS: &[&str] = &[
    "abstract", "any", "as", "asserts", "async", "await", "bigint", "boolean", "break", "case",
    "catch", "class", "const", "constructor", "continue", "debugger", "declare", "default",
    "delete", "do", "else", "enum", "export", "extends", "finally", "for", "from", "function",
    "get", "if", "implements", "import", "in", "infer", "instanceof", "interface", "is", "keyof",
    "let", "module", "namespace", "never", "new", "null", "number", "object", "of", "override",
    "private", "protected", "public", "readonly", "return", "satisfies", "set", "static",
    "string", "super", "switch", "symbol", "this", "throw", "try", "type", "typeof", "undefined",
    "unique", "unknown", "var", "void", "while", "with", "yield",
];

fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

/// Keywords that can precede a regex literal.
const REGEX_AFTER: &[&str] = &[
    "return", "typeof", "instanceof", "in", "of", "new", "delete", "void", "throw", "case", "do",
    "else", "yield", "await",
];

/// Keywords that start a statement on a fresh line (end of an expression-bodied arrow).
const STMT_START: &[&str] = &[
    "const", "let", "var", "function", "class", "export", "import", "return", "if", "for",
    "while", "do", "switch", "try", "throw", "type", "interface", "enum",
];

/// Calls whose callback arguments are test code.
const TEST_CALLS: &[&str] = &[
    "describe", "it", "test", "suite", "beforeEach", "afterEach", "beforeAll", "afterAll",
];

/// Class-member modifiers preceding a member name.
const MODIFIERS: &[&str] = &[
    "static", "public", "private", "protected", "readonly", "async", "get", "set", "abstract",
    "override", "declare", "accessor",
];

const OPS: &[&str] = &[
    ">>>=", "...", "===", "!==", "**=", "<<=", ">>=", ">>>", "&&=", "||=", "??=", "=>", "==", "!=",
    "<=", ">=", "&&", "||", "??", "?.", "++", "--", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=",
    "**", "<<", ">>", "${",
];

/// Maximum destructuring-pattern nesting that is analyzed (deeper patterns stay verbatim).
const MAX_PATTERN_DEPTH: usize = 64;

/// Extract function, arrow, and method units plus an optional whole-file unit.
pub fn extract_typescript(source: &str, min_fn_tokens: usize, min_file_tokens: usize) -> FileExtraction {
    let toks = lex(source);
    let m = match_brackets(&toks);
    let ts = Ts { toks: &toks, m: &m };
    let mut units = Vec::new();

    for unit in ts.find_units() {
        let mut analysis = ts.analyze(unit.range.clone());
        analysis.roles.insert(unit.name_tok, Role::Replace(super::SELF_FN.to_owned()));
        let ctx = EmitCtx { toks: &toks, is_keyword, self_name: Some(&toks[unit.name_tok].text) };
        let stream = emit_range(&ctx, unit.range.clone(), &analysis);
        if stream.literal.len() < min_fn_tokens {
            continue;
        }
        let start_line = toks[unit.range.start].line;
        let spec = UnitSpec {
            kind: unit.kind,
            name: unit.symbol,
            start_line,
            end_line: last_line(&toks, unit.range, start_line),
            is_test: unit.is_test,
        };
        units.push(build_unit(spec, stream));
    }

    if !toks.is_empty() {
        let mut analysis = ts.analyze(0..toks.len());
        ts.skip_imports(&mut analysis);
        let ctx = EmitCtx { toks: &toks, is_keyword, self_name: None };
        let stream = emit_range(&ctx, 0..toks.len(), &analysis);
        if stream.literal.len() >= min_file_tokens {
            let spec = UnitSpec {
                kind: UnitKind::File,
                name: "<file>".to_owned(),
                start_line: 1,
                end_line: super::total_lines(source),
                is_test: false,
            };
            units.push(build_unit(spec, stream));
        }
    }

    FileExtraction {
        units,
        type_decls: Vec::new(),
        type_shapes: Vec::new(),
    }
}

// ---------------------------------------------------------------------------
// Lexer
// ---------------------------------------------------------------------------

/// An open template literal: its opening token, source start, and `${` brace depth
/// while inside an interpolation.
struct Template {
    open_tok: usize,
    start_pos: usize,
    start_line: usize,
    interpolated: bool,
    depth: usize,
}

fn lex(source: &str) -> Vec<Tok> {
    let mut cur = Cursor::new(source);
    let mut toks: Vec<Tok> = Vec::new();
    let mut templates: Vec<Template> = Vec::new();
    while let Some(c) = cur.peek() {
        let line = cur.line();
        match c {
            c if c.is_whitespace() => {
                cur.bump();
            }
            '/' if cur.peek_at(1) == Some('/') => {
                while cur.peek().is_some_and(|c| c != '\n') {
                    cur.bump();
                }
            }
            '/' if cur.peek_at(1) == Some('*') => {
                cur.bump_n(2);
                while !cur.starts_with("*/") && cur.bump().is_some() {}
                cur.bump_n(2);
            }
            '/' if regex_allowed(toks.last()) && regex_len(&cur).is_some() => {
                let start = cur.pos();
                cur.bump_n(regex_len(&cur).unwrap_or(1));
                cur.take_while(is_ident_continue);
                toks.push(Tok::new(TokKind::Regex, cur.slice(start, cur.pos()), line, line));
            }
            '"' | '\'' => {
                let start = cur.pos();
                cur.bump();
                while let Some(d) = cur.peek() {
                    if d == '\\' {
                        cur.bump_n(2);
                    } else if d == c {
                        cur.bump();
                        break;
                    } else if d == '\n' {
                        break;
                    } else {
                        cur.bump();
                    }
                }
                toks.push(Tok::new(TokKind::Str, cur.slice(start, cur.pos()), line, cur.line()));
            }
            '`' => {
                templates.push(Template {
                    open_tok: toks.len(),
                    start_pos: cur.pos(),
                    start_line: line,
                    interpolated: false,
                    depth: 0,
                });
                cur.bump();
                toks.push(Tok::new(TokKind::Punct, "`", line, line));
                scan_template(&mut cur, &mut toks, &mut templates);
            }
            c if c.is_ascii_digit() || (c == '.' && cur.peek_at(1).is_some_and(|d| d.is_ascii_digit())) => {
                let (kind, text) = lex_number(&mut cur);
                toks.push(Tok::new(kind, text, line, line));
            }
            c if is_ident_start(c) || c == '$' || (c == '#' && cur.peek_at(1).is_some_and(is_ident_start)) => {
                let start = cur.pos();
                cur.bump();
                cur.take_while(|c| is_ident_continue(c) || c == '$');
                let word = cur.slice(start, cur.pos());
                let kind = if word == "true" || word == "false" { TokKind::Bool } else { TokKind::Ident };
                toks.push(Tok::new(kind, word, line, line));
            }
            '{' => {
                cur.bump();
                if let Some(t) = templates.last_mut() {
                    t.depth += 1;
                }
                toks.push(Tok::new(TokKind::Punct, "{", line, line));
            }
            '}' => {
                cur.bump();
                toks.push(Tok::new(TokKind::Punct, "}", line, line));
                match templates.last_mut() {
                    Some(t) if t.depth == 0 => scan_template(&mut cur, &mut toks, &mut templates),
                    Some(t) => t.depth -= 1,
                    None => {}
                }
            }
            _ => {
                let text = match cur.eat_op(OPS) {
                    Some(op) => op.to_owned(),
                    None => {
                        cur.bump();
                        c.to_string()
                    }
                };
                toks.push(Tok::new(TokKind::Punct, text, line, line));
            }
        }
    }
    toks
}

/// Continue the innermost template literal's string part after its opening backtick or
/// an interpolation's closing `}`.
fn scan_template(cur: &mut Cursor, toks: &mut Vec<Tok>, templates: &mut Vec<Template>) {
    let chunk_start = cur.pos();
    let chunk_line = cur.line();
    let chunk = |cur: &Cursor, toks: &mut Vec<Tok>, end: usize| {
        if end > chunk_start {
            let text = format!("`{}`", cur.slice(chunk_start, end));
            toks.push(Tok::new(TokKind::Str, text, chunk_line, cur.line()));
        }
    };
    loop {
        match cur.peek() {
            Some('\\') => cur.bump_n(2),
            Some('`') => {
                let end = cur.pos();
                cur.bump();
                let Some(t) = templates.pop() else { return };
                if t.interpolated {
                    chunk(cur, toks, end);
                    let line = cur.line();
                    toks.push(Tok::new(TokKind::Punct, "`", line, line));
                } else {
                    toks.truncate(t.open_tok);
                    toks.push(Tok::new(TokKind::Str, cur.slice(t.start_pos, cur.pos()), t.start_line, cur.line()));
                }
                return;
            }
            Some('$') if cur.peek_at(1) == Some('{') => {
                chunk(cur, toks, cur.pos());
                let line = cur.line();
                cur.bump_n(2);
                toks.push(Tok::new(TokKind::Punct, "${", line, line));
                if let Some(t) = templates.last_mut() {
                    t.interpolated = true;
                    t.depth = 0;
                }
                return;
            }
            Some(_) => {
                cur.bump();
            }
            None => {
                chunk(cur, toks, cur.pos());
                templates.pop();
                return;
            }
        }
    }
}

fn regex_allowed(prev: Option<&Tok>) -> bool {
    match prev {
        None => true,
        Some(t) => match t.kind {
            TokKind::Punct => !matches!(t.text.as_str(), ")" | "]" | "}" | "`"),
            TokKind::Ident => REGEX_AFTER.contains(&t.text.as_str()),
            _ => false,
        },
    }
}

/// Length (in chars, flags excluded) of a regex literal at the cursor, if one closes
/// on this line.
fn regex_len(cur: &Cursor) -> Option<usize> {
    let mut k = 1;
    let mut class = false;
    loop {
        match cur.peek_at(k)? {
            '\n' => return None,
            '\\' => k += 2,
            '[' => {
                class = true;
                k += 1;
            }
            ']' => {
                class = false;
                k += 1;
            }
            '/' if !class => return (k > 1).then_some(k + 1),
            _ => k += 1,
        }
    }
}

// ---------------------------------------------------------------------------
// Structure
// ---------------------------------------------------------------------------

struct Ts<'a> {
    toks: &'a [Tok],
    m: &'a [Option<usize>],
}

/// Parameter list of a function-like.
#[derive(Debug, Clone, Copy)]
enum Params {
    /// `(` ... `)` token indices.
    List(usize, usize),
    /// A single bare identifier (`x => ...`).
    Single(usize),
}

/// One function-like: `[start, end)` covers parameters and body.
#[derive(Debug, Clone, Copy)]
struct FnLike {
    start: usize,
    end: usize,
    params: Params,
    /// First body token (`{` of a block body or the expression start).
    body: usize,
    /// Declared name (function declaration or method), kept verbatim.
    name_tok: Option<usize>,
    /// `catch (e) { ... }`: the "parameter" is a local.
    catch_clause: bool,
}

struct TsUnit {
    range: std::ops::Range<usize>,
    name_tok: usize,
    symbol: String,
    kind: UnitKind,
    is_test: bool,
}

/// Pending range to scan for units.
struct Work {
    start: usize,
    end: usize,
    quals: Vec<String>,
    in_test: bool,
    class: Option<String>,
}

impl Ts<'_> {
    fn tok(&self, i: usize) -> Option<&Tok> {
        self.toks.get(i)
    }

    fn is(&self, i: usize, punct: &str) -> bool {
        self.tok(i).is_some_and(|t| t.is(punct))
    }

    fn after_member(&self, i: usize) -> bool {
        i > 0 && (self.toks[i - 1].is(".") || self.toks[i - 1].is("?."))
    }

    /// Index past a `<...>` type-argument list starting at `i`.
    fn skip_angle(&self, i: usize, limit: usize) -> Option<usize> {
        let mut depth: isize = 0;
        let mut j = i;
        while j < limit {
            let t = &self.toks[j];
            if t.is("(") || t.is("[") || t.is("{") {
                j = skip_group(self.m, j, limit);
                continue;
            }
            depth += match t.text.as_str() {
                "<" if t.kind == TokKind::Punct => 1,
                ">" if t.kind == TokKind::Punct => -1,
                ">>" if t.kind == TokKind::Punct => -2,
                ">>>" if t.kind == TokKind::Punct => -3,
                ";" if t.kind == TokKind::Punct => return None,
                _ => 0,
            };
            j += 1;
            if depth <= 0 {
                return Some(j);
            }
        }
        None
    }

    /// Body `{` after a parameter list ending before `from`, skipping a return type.
    fn body_brace(&self, from: usize, limit: usize) -> Option<usize> {
        if self.is(from, "{") {
            return Some(from).filter(|&b| b < limit);
        }
        if !self.is(from, ":") {
            return None;
        }
        let mut j = from + 1;
        while j < limit {
            let t = &self.toks[j];
            if t.is("{") {
                let after = skip_group(self.m, j, limit);
                match self.tok(after) {
                    Some(n) if after < limit && (n.is("{") || n.is("|") || n.is("&") || n.is("[")) => j = after,
                    _ => return Some(j),
                }
                continue;
            }
            if t.is("(") || t.is("[") {
                j = skip_group(self.m, j, limit);
                continue;
            }
            if t.is("<") {
                j = self.skip_angle(j, limit)?;
                continue;
            }
            if t.is(";") || t.is(",") || t.is("=") || t.is("=>") || is_closer(t) {
                return None;
            }
            j += 1;
        }
        None
    }

    /// Index of the `=>` after an arrow's `)` at `close`, skipping a return type.
    fn arrow_after(&self, close: usize, limit: usize) -> Option<usize> {
        let j = close + 1;
        if self.is(j, "=>") {
            return Some(j);
        }
        if !self.is(j, ":") {
            return None;
        }
        let mut j = j + 1;
        while j < limit {
            let t = &self.toks[j];
            if is_opener(t) {
                j = skip_group(self.m, j, limit);
                continue;
            }
            if t.is("<") {
                j = self.skip_angle(j, limit)?;
                continue;
            }
            if t.is("=>") {
                return Some(j);
            }
            if t.is(";") || t.is(",") || t.is("=") || t.is("?") || t.is(":") || is_closer(t) {
                return None;
            }
            j += 1;
        }
        None
    }

    /// End of an expression starting at `start` (expression-bodied arrows).
    fn expr_end(&self, start: usize, limit: usize) -> usize {
        let mut j = start;
        while j < limit {
            let t = &self.toks[j];
            if is_opener(t) {
                j = skip_group(self.m, j, limit);
                continue;
            }
            if is_closer(t) || t.is(";") || t.is(",") {
                return j;
            }
            if j > start
                && t.line > self.toks[j - 1].end_line
                && t.is_ident()
                && STMT_START.contains(&t.text.as_str())
            {
                return j;
            }
            j += 1;
        }
        limit
    }

    /// Arrow body `[body, end)` after `=>` at `arrow`.
    fn arrow_body(&self, arrow: usize, limit: usize) -> (usize, usize) {
        let body = arrow + 1;
        if self.is(body, "{") {
            (body, skip_group(self.m, body, limit))
        } else {
            (body, self.expr_end(body, limit))
        }
    }

    /// The function-like starting at token `i`, if any.
    fn fn_at(&self, i: usize, limit: usize) -> Option<FnLike> {
        let t = self.tok(i).filter(|_| i < limit)?;
        if t.is_word("function") && !self.after_member(i) {
            let mut j = i + 1;
            if self.is(j, "*") {
                j += 1;
            }
            let mut name_tok = None;
            if self.tok(j).is_some_and(|n| n.is_ident() && !n.is_word("function")) && !self.is(j, "(") {
                name_tok = Some(j);
                j += 1;
            }
            if self.is(j, "<") {
                j = self.skip_angle(j, limit)?;
            }
            if !self.is(j, "(") {
                return None;
            }
            let close = self.m[j].filter(|&c| c > j && c < limit)?;
            let body = self.body_brace(close + 1, limit)?;
            let end = skip_group(self.m, body, limit);
            return Some(FnLike { start: i, end, params: Params::List(j, close), body, name_tok, catch_clause: false });
        }
        if t.is("(") {
            let close = self.m[i].filter(|&c| c > i && c < limit)?;
            if i > 0 && self.toks[i - 1].is_word("catch") {
                let body = self.body_brace(close + 1, limit)?;
                let end = skip_group(self.m, body, limit);
                return Some(FnLike { start: i, end, params: Params::List(i, close), body, name_tok: None, catch_clause: true });
            }
            let arrow = self.arrow_after(close, limit)?;
            let (body, end) = self.arrow_body(arrow, limit);
            return Some(FnLike { start: i, end, params: Params::List(i, close), body, name_tok: None, catch_clause: false });
        }
        if !t.is_ident() || self.after_member(i) {
            return None;
        }
        if self.is(i + 1, "=>") && !is_keyword(&t.text) {
            let (body, end) = self.arrow_body(i + 1, limit);
            return Some(FnLike { start: i, end, params: Params::Single(i), body, name_tok: None, catch_clause: false });
        }
        // Method definition: `name[?|!][<T>](...)[: R] { ... }`.
        let method_name_ok = !is_keyword(&t.text) || matches!(t.text.as_str(), "constructor" | "get" | "set" | "delete" | "default");
        if !method_name_ok || (i > 0 && self.toks[i - 1].is_word("function")) {
            return None;
        }
        let mut j = i + 1;
        if self.is(j, "?") || self.is(j, "!") {
            j += 1;
        }
        if self.is(j, "<") {
            j = self.skip_angle(j, limit)?;
        }
        if !self.is(j, "(") {
            return None;
        }
        let close = self.m[j].filter(|&c| c > j && c < limit)?;
        let body = self.body_brace(close + 1, limit)?;
        let end = skip_group(self.m, body, limit);
        Some(FnLike { start: i, end, params: Params::List(j, close), body, name_tok: Some(i), catch_clause: false })
    }

    /// Names bound by the binding pattern at `j` (identifier, `{...}`, or `[...]`);
    /// returns the index after the pattern.
    fn pattern(&self, j: usize, limit: usize, names: &mut Vec<String>, analysis: &mut Analysis, depth: usize) -> usize {
        let Some(t) = self.tok(j).filter(|_| j < limit) else { return j };
        if t.is_ident() && !is_keyword(&t.text) {
            names.push(t.text.clone());
            return j + 1;
        }
        if !(t.is("{") || t.is("[")) {
            return j;
        }
        let close = match self.m[j] {
            Some(c) if c > j && c < limit => c,
            _ => return limit,
        };
        if depth >= MAX_PATTERN_DEPTH {
            return close + 1;
        }
        let object = t.is("{");
        for seg in split_top_level(self.toks, self.m, j + 1, close, ",") {
            let mut s = seg.start;
            if self.is(s, "...") {
                s += 1;
            }
            if !object {
                self.pattern(s, seg.end, names, analysis, depth + 1);
                continue;
            }
            let colon = (s..seg.end).find(|&k| self.toks[k].is(":"));
            match colon {
                Some(c) => {
                    if self.toks[s].is_ident() {
                        analysis.role(s, Role::Verbatim);
                    }
                    self.pattern(c + 1, seg.end, names, analysis, depth + 1);
                }
                None if self.toks[s].is_ident() && !is_keyword(&self.toks[s].text) => {
                    names.push(self.toks[s].text.clone());
                    if s == seg.start {
                        analysis.role(s, Role::Shorthand(Some(":")));
                    }
                }
                None => {}
            }
        }
        close + 1
    }

    fn param_names(&self, params: Params, names: &mut Vec<String>, analysis: &mut Analysis) {
        match params {
            Params::Single(i) => names.push(self.toks[i].text.clone()),
            Params::List(open, close) => {
                for seg in split_top_level(self.toks, self.m, open + 1, close, ",") {
                    let mut s = seg.start;
                    while s < seg.end
                        && (self.toks[s].is("...")
                            || self.toks[s].is("@")
                            || (self.toks[s].is_ident()
                                && matches!(self.toks[s].text.as_str(), "public" | "private" | "protected" | "readonly" | "override")))
                    {
                        if self.toks[s].is("@") {
                            // Parameter decorator `@Inject(x)`.
                            s += 2;
                            if self.is(s, "(") {
                                s = skip_group(self.m, s, seg.end);
                            }
                            continue;
                        }
                        s += 1;
                    }
                    self.pattern(s, seg.end, names, analysis, 0);
                }
            }
        }
    }

    /// `const`/`let`/`var` names declared in `[start, end)`, skipping nested function-likes.
    fn declarations(&self, start: usize, end: usize, nested: &BTreeMap<usize, usize>, analysis: &mut Analysis) -> Vec<String> {
        let mut names = Vec::new();
        let mut j = start;
        while j < end {
            if let Some(&skip) = nested.get(&j).filter(|&&e| e > j) {
                j = skip;
                continue;
            }
            let t = &self.toks[j];
            let decl = (t.is_word("const") || t.is_word("let") || t.is_word("var")) && !self.after_member(j);
            if !decl {
                j += 1;
                continue;
            }
            let mut k = j + 1;
            'declarators: loop {
                k = self.pattern(k, end, &mut names, analysis, 0);
                while k < end {
                    if let Some(&skip) = nested.get(&k).filter(|&&e| e > k) {
                        k = skip;
                        continue;
                    }
                    let t = &self.toks[k];
                    if is_opener(t) {
                        k = skip_group(self.m, k, end);
                        continue;
                    }
                    if t.is(",") {
                        k += 1;
                        continue 'declarators;
                    }
                    if t.is(";") || is_closer(t) || t.is_word("of") || t.is_word("in") {
                        break;
                    }
                    if t.line > self.toks[k - 1].end_line && t.is_ident() && STMT_START.contains(&t.text.as_str()) {
                        break;
                    }
                    k += 1;
                }
                break;
            }
            j = k.max(j + 1);
        }
        names
    }

    /// Scope and role analysis of `range`.
    fn analyze(&self, range: std::ops::Range<usize>) -> Analysis {
        let mut analysis = Analysis::default();
        let mut counters = Counters::default();
        let fns: Vec<FnLike> = range.clone().filter_map(|i| self.fn_at(i, range.end)).collect();
        let nested: BTreeMap<usize, usize> = fns.iter().map(|f| (f.start, f.end)).collect();
        for f in &fns {
            if let Some(n) = f.name_tok {
                analysis.role(n, Role::Verbatim);
            }
            let mut params = Vec::new();
            self.param_names(f.params, &mut params, &mut analysis);
            let mut names: BTreeMap<String, String> = BTreeMap::new();
            for p in params {
                names.entry(p).or_insert_with(|| if f.catch_clause { counters.local() } else { counters.param() });
            }
            // Nested function-likes start after `f.body`, so `nested` never skips `f`.
            for local in self.declarations(f.body, f.end, &nested, &mut analysis) {
                names.entry(local).or_insert_with(|| counters.local());
            }
            analysis.push_scope(f.start, f.end, names);
        }
        self.object_and_class_roles(range, &mut analysis);
        analysis
    }

    /// Object-literal keys stay verbatim and shorthand properties expand; class member
    /// names stay verbatim.
    fn object_and_class_roles(&self, range: std::ops::Range<usize>, analysis: &mut Analysis) {
        for i in range.clone() {
            let t = &self.toks[i];
            if t.is_word("class") && !self.after_member(i) {
                if let Some(body) = self.class_body(i, range.end) {
                    self.class_member_roles(body, range.end, analysis);
                }
                continue;
            }
            if !t.is_ident() || i == 0 || !(self.toks[i - 1].is("{") || self.toks[i - 1].is(",")) {
                continue;
            }
            if !self.enclosing_is_brace(i, range.start) {
                continue;
            }
            match self.tok(i + 1) {
                Some(n) if n.is(":") => analysis.role(i, Role::Verbatim),
                Some(n) if (n.is(",") || n.is("}")) && !is_keyword(&t.text) => {
                    analysis.role(i, Role::Shorthand(Some(":")));
                }
                _ => {}
            }
        }
    }

    fn enclosing_is_brace(&self, i: usize, floor: usize) -> bool {
        let mut j = i;
        while j > floor {
            j -= 1;
            let t = &self.toks[j];
            if is_closer(t) {
                match self.m[j] {
                    Some(open) if open >= floor => j = open,
                    _ => return false,
                }
            } else if is_opener(t) {
                return t.is("{");
            }
        }
        false
    }

    /// The `{` opening the body of the class declared at `i`.
    fn class_body(&self, i: usize, limit: usize) -> Option<usize> {
        let mut j = i + 1;
        while j < limit {
            let t = &self.toks[j];
            if t.is("{") {
                return Some(j);
            }
            if t.is("(") || t.is("[") {
                j = skip_group(self.m, j, limit);
                continue;
            }
            if t.is(";") || is_closer(t) {
                return None;
            }
            j += 1;
        }
        None
    }

    fn class_member_roles(&self, body: usize, limit: usize, analysis: &mut Analysis) {
        let close = skip_group(self.m, body, limit).saturating_sub(1);
        let mut j = body + 1;
        let mut at_start = true;
        while j < close {
            let t = &self.toks[j];
            if t.is("{") || t.is("(") || t.is("[") {
                let was_brace = t.is("{");
                j = skip_group(self.m, j, close);
                at_start = was_brace;
                continue;
            }
            if t.is(";") {
                at_start = true;
            } else if t.is("@") {
                // Decorator: `@name(.name)*(args)?`.
                j += 2;
                while self.is(j, ".") {
                    j += 2;
                }
                if self.is(j, "(") {
                    j = skip_group(self.m, j, close);
                }
                at_start = true;
                continue;
            } else if t.is_ident() {
                let fresh_line = t.line > self.toks[j - 1].end_line;
                let modifier = MODIFIERS.contains(&t.text.as_str())
                    && self.tok(j + 1).is_some_and(|n| n.is_ident() || n.is("*") || n.is("["));
                if !modifier && (at_start || fresh_line) && !self.toks[j - 1].is("=") {
                    analysis.role(j, Role::Verbatim);
                }
                at_start = modifier;
            } else if !t.is("*") {
                at_start = false;
            }
            j += 1;
        }
    }

    /// Drop top-level `import ...` statements from the whole-file unit.
    fn skip_imports(&self, analysis: &mut Analysis) {
        let mut i = 0;
        while i < self.toks.len() {
            let t = &self.toks[i];
            if is_opener(t) {
                i = skip_group(self.m, i, self.toks.len());
                continue;
            }
            let starts_import = t.is_word("import")
                && !self.after_member(i)
                && self.tok(i + 1).is_some_and(|n| n.is_ident() || n.is("{") || n.is("*") || n.kind == TokKind::Str);
            if !starts_import {
                i += 1;
                continue;
            }
            let mut j = i + 1;
            while j < self.toks.len() {
                let tj = &self.toks[j];
                if tj.is("{") || tj.is("(") {
                    j = skip_group(self.m, j, self.toks.len());
                    continue;
                }
                if tj.kind == TokKind::Str {
                    j += 1;
                    break;
                }
                if tj.is(";") || (tj.line > self.toks[j - 1].end_line && tj.is_ident() && STMT_START.contains(&tj.text.as_str())) {
                    break;
                }
                j += 1;
            }
            if self.is(j, ";") {
                j += 1;
            }
            for k in i..j {
                analysis.roles.insert(k, Role::Skip);
            }
            i = j.max(i + 1);
        }
    }

    // -- unit discovery ------------------------------------------------------

    fn find_units(&self) -> Vec<TsUnit> {
        let mut out = Vec::new();
        let mut work = vec![Work { start: 0, end: self.toks.len(), quals: Vec::new(), in_test: false, class: None }];
        while let Some(w) = work.pop() {
            match &w.class {
                Some(class) => self.scan_class(&w, class, &mut out, &mut work),
                None => self.scan_code(&w, &mut out, &mut work),
            }
        }
        out.sort_by_key(|u| (u.range.start, u.range.end));
        out
    }

    fn qualified(quals: &[String], name: &str) -> String {
        let mut parts = quals.to_vec();
        parts.push(name.to_owned());
        parts.join("::")
    }

    /// Unit for function-like `f` named by `name_tok`; queues its body on `work`.
    fn push_unit(&self, w: &Work, start: usize, f: &FnLike, name_tok: usize, kind: UnitKind, work: &mut Vec<Work>) -> TsUnit {
        let name = self.toks[name_tok].text.clone();
        let mut quals = w.quals.clone();
        if let Some(class) = &w.class {
            quals.push(class.clone());
        }
        let start = if start > 0 && self.toks[start - 1].is_word("async") { start - 1 } else { start };
        let unit = TsUnit {
            range: start..f.end.max(start + 1),
            name_tok,
            symbol: Self::qualified(&quals, &name),
            kind,
            is_test: w.in_test,
        };
        quals.push(name);
        work.push(Work { start: f.body, end: f.end, quals, in_test: w.in_test, class: None });
        unit
    }

    fn scan_code(&self, w: &Work, out: &mut Vec<TsUnit>, work: &mut Vec<Work>) {
        let mut i = w.start;
        while i < w.end {
            let t = &self.toks[i];
            if t.is_word("class")
                && !self.after_member(i)
                && let Some(body) = self.class_body(i, w.end)
            {
                let name = self.tok(i + 1).filter(|n| n.is_ident() && !is_keyword(&n.text)).map_or("<class>", |n| n.text.as_str());
                let close = skip_group(self.m, body, w.end);
                work.push(Work { start: body + 1, end: close.saturating_sub(1).max(body + 1), quals: w.quals.clone(), in_test: w.in_test, class: Some(name.to_owned()) });
                i = close;
                continue;
            }
            if t.is_word("function")
                && let Some(f) = self.fn_at(i, w.end)
            {
                match f.name_tok {
                    Some(n) => {
                        out.push(self.push_unit(w, i, &f, n, UnitKind::Function, work));
                        i = f.end;
                    }
                    None => i += 1,
                }
                continue;
            }
            if (t.is_word("const") || t.is_word("let") || t.is_word("var"))
                && !self.after_member(i)
                && let Some((f, name_tok)) = self.bound_function(i + 1, w.end)
            {
                out.push(self.push_unit(w, i, &f, name_tok, UnitKind::Function, work));
                i = f.end;
                continue;
            }
            if t.is_ident() && TEST_CALLS.contains(&t.text.as_str()) && !self.after_member(i) {
                let mut j = i + 1;
                while self.is(j, ".") && self.tok(j + 1).is_some_and(|n| n.is_ident()) {
                    j += 2;
                }
                if self.is(j, "(") {
                    let close = skip_group(self.m, j, w.end);
                    work.push(Work { start: j + 1, end: close.saturating_sub(1).max(j + 1), quals: w.quals.clone(), in_test: true, class: None });
                    i = close;
                    continue;
                }
            }
            i += 1;
        }
    }

    /// `name [: Type] = [async] <arrow | function>` starting at `i`.
    fn bound_function(&self, i: usize, limit: usize) -> Option<(FnLike, usize)> {
        self.tok(i).filter(|t| t.is_ident() && !is_keyword(&t.text))?;
        let mut j = i + 1;
        if self.is(j, ":") {
            j += 1;
            while j < limit && !self.is(j, "=") {
                let t = &self.toks[j];
                if t.is(";") || t.is(",") || is_closer(t) {
                    return None;
                }
                if is_opener(t) {
                    j = skip_group(self.m, j, limit);
                    continue;
                }
                if t.is("<") {
                    j = self.skip_angle(j, limit)?;
                    continue;
                }
                j += 1;
            }
        }
        if !self.is(j, "=") {
            return None;
        }
        j += 1;
        if self.tok(j).is_some_and(|t| t.is_word("async")) {
            j += 1;
        }
        if self.is(j, "<") {
            j = self.skip_angle(j, limit)?;
        }
        let f = self.fn_at(j, limit)?;
        let is_fn = self.toks[j].is_word("function") || (f.name_tok.is_none() && !f.catch_clause);
        is_fn.then_some((f, i))
    }

    fn scan_class(&self, w: &Work, class: &str, out: &mut Vec<TsUnit>, work: &mut Vec<Work>) {
        let mut i = w.start;
        let class_work = Work { start: w.start, end: w.end, quals: w.quals.clone(), in_test: w.in_test, class: Some(class.to_owned()) };
        while i < w.end {
            let t = &self.toks[i];
            if t.is_ident() && !self.after_member(i) {
                if let Some(f) = self.fn_at(i, w.end).filter(|f| f.name_tok == Some(i)) {
                    out.push(self.push_unit(&class_work, i, &f, i, UnitKind::Method, work));
                    i = f.end;
                    continue;
                }
                if let Some((f, name_tok)) = self.bound_function(i, w.end) {
                    out.push(self.push_unit(&class_work, i, &f, name_tok, UnitKind::Method, work));
                    i = f.end;
                    continue;
                }
            }
            if is_opener(t) {
                i = skip_group(self.m, i, w.end);
                continue;
            }
            i += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::SourceLanguage;
    use crate::normalize::ExtractedUnit;
    use crate::{AnalysisConfig, Analyzer, ExactMatchKind};

    fn units(src: &str) -> Vec<ExtractedUnit> {
        extract_typescript(src, 0, usize::MAX).units
    }

    fn unit<'a>(us: &'a [ExtractedUnit], name: &str) -> &'a ExtractedUnit {
        let names: Vec<&str> = us.iter().map(|u| u.symbol_name.as_str()).collect();
        us.iter().find(|u| u.symbol_name == name).unwrap_or_else(|| panic!("no {name} in {names:?}"))
    }

    fn joined(u: &ExtractedUnit) -> String {
        u.strict_tokens.join(" ")
    }

    const A: &str = r#"
import { fetchJson } from "./http";

export async function loadUsers(baseUrl: string, limit = 10): Promise<User[]> {
  const resp = await fetchJson(`${baseUrl}/users?limit=${limit}`);
  const { items, total } = resp;
  return items.map((u) => u.name).slice(0, total);
}

export const scale = (values: number[], factor: number) => {
  let acc = 0;
  for (const v of values) {
    acc += v * factor;
  }
  return acc;
};
"#;

    const B: &str = r#"
export async function fetchPeople(root: string, max = 10): Promise<User[]> {
  // comment
  const r = await fetchJson(`${root}/users?limit=${max}`);
  const { items, total } = r;
  return items.map((p) => p.name).slice(0, total);
}

export const scale = (xs: number[], k: number) => {
  let s = 0;
  for (const x of xs) {
    s += x * k;
  }
  return s;
};
"#;

    #[test]
    fn async_functions_and_arrows_alpha_normalize() {
        let (a, b) = (units(A), units(B));
        let (fa, fb) = (unit(&a, "loadUsers"), unit(&b, "fetchPeople"));
        assert_eq!(fa.kind, UnitKind::Function);
        assert_eq!(fa.strict_tokens, fb.strict_tokens);
        let toks = joined(fa);
        assert!(toks.starts_with("async function $SELF_FN ( $p0 : string , $p1 = LIT:10 ) : Promise < User [ ] > {"), "{toks}");
        assert!(toks.contains("const $l0 = await fetchJson ( ` ${ $p0 } LIT:`/users?limit=` ${ $p1 } ` )"), "{toks}");
        assert!(toks.contains("const { items : $l1 , total : $l2 } = $l0"), "{toks}");
        assert!(toks.contains("$l1 . map ( ( $p2 ) => $p2 . name ) . slice ( LIT:0 , $l2 )"), "{toks}");
        assert_eq!((fa.start_line, fa.end_line), (4, 8));

        let (sa, sb) = (unit(&a, "scale"), unit(&b, "scale"));
        assert_eq!(sa.strict_blake3, sb.strict_blake3);
        let toks = joined(sa);
        assert!(toks.starts_with("const $SELF_FN = ( $p0 : number [ ] , $p1 : number ) => {"), "{toks}");
        assert!(toks.contains("for ( const $l1 of $p0 )"), "{toks}");
        assert!(toks.ends_with("return $l0 ; }"), "{toks}");
    }

    #[test]
    fn map_versus_filter_does_not_collide() {
        let other = B.replace("items.map(", "items.filter(");
        let (a, b) = (units(A), units(&other));
        let (fa, fb) = (unit(&a, "loadUsers"), unit(&b, "fetchPeople"));
        assert_ne!(fa.strict_blake3, fb.strict_blake3);
        assert_ne!(fa.literal_blake3, fb.literal_blake3);

        let cfg = AnalysisConfig {
            min_fn_tokens: 20,
            min_file_tokens: usize::MAX,
            min_shared_shingles: 5,
            ..Default::default()
        };
        let mut an = Analyzer::new(cfg.clone());
        an.ingest_source_for_language(SourceLanguage::TypeScript, "ra", "a.ts", A);
        an.ingest_source_for_language(SourceLanguage::TypeScript, "rb", "b.ts", B);
        let report = an.finish();
        assert_eq!(report.matches.len(), 2, "{:?}", report.matches);
        assert!(report.matches.iter().all(|m| m.exact_ast_match == ExactMatchKind::ExactNormalizedAst));

        let mut an = Analyzer::new(cfg);
        an.ingest_source_for_language(SourceLanguage::TypeScript, "ra", "a.ts", A);
        an.ingest_source_for_language(SourceLanguage::TypeScript, "rb", "b.ts", &other);
        let report = an.finish();
        let load = report.matches.iter().find(|m| m.left.symbol == "loadUsers" || m.right.symbol == "loadUsers");
        assert!(load.is_none_or(|m| m.exact_ast_match == ExactMatchKind::NearClone), "{load:?}");
    }

    #[test]
    fn class_methods_and_tests() {
        let src = r#"
class Cache<K> {
  private store = new Map<string, number>();
  static create(): Cache<string> { return new Cache(); }
  async get(key: string, fallback?: number): Promise<number> {
    const hit = this.store.get(key);
    return hit ?? fallback ?? this.get(key, 0);
  }
  onEvent = (evt: Event) => { this.store.clear(); };
}

describe("cache", () => {
  it("works", () => {
    function helper(x) { return x + 1; }
    const check = (y) => expect(helper(y)).toBe(2);
  });
});
"#;
        let us = units(src);
        let get = unit(&us, "Cache::get");
        assert_eq!(get.kind, UnitKind::Method);
        assert!(!get.is_test);
        let toks = joined(get);
        assert!(toks.starts_with("async $SELF_FN ( $p0 : string , $p1 ? : number ) : Promise < number > {"), "{toks}");
        assert!(toks.contains("const $l0 = this . store . get ( $p0 )"), "{toks}");
        assert!(toks.contains("this . get ( $p0 , LIT:0 )"), "{toks}");
        assert_eq!(unit(&us, "Cache::create").kind, UnitKind::Method);
        assert_eq!(unit(&us, "Cache::onEvent").kind, UnitKind::Method);
        assert!(unit(&us, "helper").is_test);
        assert!(unit(&us, "check").is_test);
        assert!(joined(unit(&us, "check")).contains("expect ( helper ( $p0 ) ) . toBe ( LIT:2 )"));
    }

    #[test]
    fn scopes_patterns_and_shorthand() {
        let src = r#"
function outer(a, { b, c: [d, ...rest] }, ...more) {
  var obj = { a, key: b, d };
  try { risky(); } catch (err) { log(err, obj); }
  const inner = function named(q) { return q + a; };
  let [x, , y = 2] = rest, z = more;
  return obj.key + x + y + z + inner(1) + outer(a);
}
"#;
        let us = units(src);
        let toks = joined(unit(&us, "outer"));
        assert!(toks.starts_with("function $SELF_FN ( $p0 , { b : $p1 , c : [ $p2 , ... $p3 ] } , ... $p4 ) {"), "{toks}");
        assert!(toks.contains("var $l0 = { a : $p0 , key : $p1 , d : $p2 }"), "{toks}");
        assert!(toks.contains("catch ( $l5 ) { log ( $l5 , $l0 ) ; }"), "{toks}");
        assert!(toks.contains("const $l1 = function named ( $p5 ) { return $p5 + $p0 ; }"), "{toks}");
        assert!(toks.contains("let [ $l2 , , $l3 = LIT:2 ] = $p3 , $l4 = $p4"), "{toks}");
        assert!(toks.contains("return $l0 . key + $l2 + $l3 + $l4 + $l1 ( LIT:1 ) + $SELF_FN ( $p0 )"), "{toks}");
    }

    #[test]
    fn regex_templates_comments_and_imports() {
        let src = "import x from 'y';\nimport { a,\n b } from \"z\"\n/* block */\nconst re = /[/]\\d+/gi; // trailing\nconst ratio = a / b / 2;\nconst t = `plain`;\nconst n = `${`${a}`}`;\n";
        let toks = lex(src);
        assert!(toks.iter().any(|t| t.kind == TokKind::Regex && t.text == "/[/]\\d+/gi"));
        assert_eq!(toks.iter().filter(|t| t.is("/")).count(), 2);
        assert!(toks.iter().any(|t| t.kind == TokKind::Str && t.text == "`plain`"));
        let ex = extract_typescript(src, 0, 0);
        let file = unit(&ex.units, "<file>");
        let joined = joined(file);
        assert!(joined.starts_with("const re = LIT:/[/]\\d+/gi ;"), "{joined}");
        assert!(file.normalized_tokens.contains(&"$REGEX".to_owned()));
        assert_eq!(file.end_line, 8);
    }

    #[test]
    fn malformed_input_never_panics() {
        for src in [
            "function",
            "function f(",
            "function f() {",
            "const f = (a =>",
            "class { m() { } ",
            "`${",
            "`${ { `",
            "'unterminated\nconst x = 1",
            "/unterminated regex\n",
            "x = y / z / w",
            "<div>don't {x}</div>",
            "\u{feff}const é = (ü) => ü + '🦀';",
            ")))}}}]]]",
            "catch ( { } ) { }",
            "const { a: { b: { c } } } = d;",
            "a?.b?.(c)?.[d] ?? e",
        ] {
            let a = extract_typescript(src, 0, 0);
            let b = extract_typescript(src, 0, 0);
            assert_eq!(a.units.len(), b.units.len(), "{src:?}");
        }
        let deep = format!("{}{}", "function f(){".repeat(300), "}".repeat(300));
        let ex = extract_typescript(&deep, 0, usize::MAX);
        assert_eq!(ex.units.len(), 300);
    }
}
