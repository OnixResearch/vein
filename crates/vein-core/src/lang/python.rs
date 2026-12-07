//! Pure, zero-I/O Python frontend.
//!
//! An indentation-aware lexer turns the source into logical lines (bracket and
//! backslash continuations joined, comments and blank lines dropped) and flattens them
//! into one token stream with synthetic `<INDENT>`/`<DEDENT>`/`<NL>` markers, so block
//! structure is part of every hash. `def`/`async def` bodies are the logical lines
//! indented deeper than their header; methods are qualified `Class::method`, and
//! `test*` functions or `Test*` classes are test code.
//!
//! Scope model (function scoped, like Python): `def`/`lambda` parameters become `$pN`
//! (`self`/`cls` stay verbatim) and every other name bound in a function body
//! (assignment and augmented-assignment targets, `for`/comprehension targets,
//! `with`/`except ... as` names, walrus targets, `lambda` parameters) becomes `$lN` in
//! binding order, minus `global`/`nonlocal` names. Nested functions see enclosing
//! bindings. Attributes after `.`, keyword-argument names, decorators, imports, and free
//! names are kept verbatim; docstrings are dropped like Rust doc comments.

use std::collections::{BTreeMap, BTreeSet};

use super::{
    Analysis, Counters, Cursor, EmitCtx, Role, Tok, TokKind, UnitSpec, build_unit, emit_range,
    is_closer, is_ident_continue, is_ident_start, is_opener, last_line, lex_number, match_brackets,
    skip_group, split_top_level,
};
use crate::normalize::{FileExtraction, UnitKind};

const KEYWORDS: &[&str] = &[
    "False", "None", "True", "and", "as", "assert", "async", "await", "break", "case", "class",
    "cls", "continue", "def", "del", "elif", "else", "except", "finally", "for", "from", "global",
    "if", "import", "in", "is", "lambda", "match", "nonlocal", "not", "or", "pass", "raise",
    "return", "self", "try", "type", "while", "with", "yield",
];

fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

/// Statement keywords whose header ends at a top-level `:` (possibly with an inline body).
const COMPOUND: &[&str] = &[
    "if", "elif", "else", "while", "for", "with", "try", "except", "finally", "async", "def",
    "class", "match", "case",
];

const OPS: &[&str] = &[
    "**=", "//=", ">>=", "<<=", "...", "->", ":=", "==", "!=", "<=", ">=", "**", "//", "<<", ">>",
    "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "@=",
];

const AUG_ASSIGN: &[&str] = &[
    "=", "+=", "-=", "*=", "/=", "//=", "%=", "**=", ">>=", "<<=", "&=", "|=", "^=", "@=",
];

const INDENT: &str = "<INDENT>";
const DEDENT: &str = "<DEDENT>";
const NEWLINE: &str = "<NL>";

/// One logical line: content tokens `[start, end)`, followed by its `<NL>` at `end`.
#[derive(Debug, Clone, Copy)]
struct Line {
    indent: usize,
    start: usize,
    end: usize,
}

struct Lexed {
    toks: Vec<Tok>,
    lines: Vec<Line>,
}

/// Extract `def` units, an optional whole-file unit, from Python `source`.
pub fn extract_python(source: &str, min_fn_tokens: usize, min_file_tokens: usize) -> FileExtraction {
    let lexed = lex(source);
    let m = match_brackets(&lexed.toks);
    let py = Py { toks: &lexed.toks, lines: &lexed.lines, m: &m };
    let mut units = Vec::new();

    for def in py.find_defs() {
        let range = py.lines[def.line].start..py.lines[def.body_end - 1].end + 1;
        let mut analysis = py.analyze(def.line, def.body_end);
        analysis.roles.insert(def.name_tok, Role::Replace(super::SELF_FN.to_owned()));
        let ctx = EmitCtx { toks: py.toks, is_keyword, self_name: Some(&py.toks[def.name_tok].text) };
        let stream = emit_range(&ctx, range.clone(), &analysis);
        if stream.literal.len() < min_fn_tokens {
            continue;
        }
        let start_line = py.toks[py.lines[def.line].start].line;
        let spec = UnitSpec {
            kind: def.kind,
            name: def.symbol,
            start_line,
            end_line: last_line(py.toks, range, start_line),
            is_test: def.is_test,
        };
        units.push(build_unit(spec, stream));
    }

    if !py.lines.is_empty() {
        let mut analysis = py.analyze(0, py.lines.len());
        py.skip_module_header(&mut analysis);
        let ctx = EmitCtx { toks: py.toks, is_keyword, self_name: None };
        let stream = emit_range(&ctx, 0..py.toks.len(), &analysis);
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

fn lex(source: &str) -> Lexed {
    let mut cur = Cursor::new(source);
    let mut toks: Vec<Tok> = Vec::new();
    let mut lines: Vec<Line> = Vec::new();
    let mut indents: Vec<usize> = vec![0];
    let mut pending: Vec<Tok> = Vec::new();
    let mut pending_indent = 0;
    let mut depth = 0usize;
    let mut at_line_start = true;

    loop {
        if at_line_start && depth == 0 {
            let mut width = 0;
            while let Some(c) = cur.peek() {
                match c {
                    ' ' => width += 1,
                    '\t' => width = (width / 8 + 1) * 8,
                    '\x0c' => width = 0,
                    _ => break,
                }
                cur.bump();
            }
            pending_indent = width;
            at_line_start = false;
        }
        let Some(c) = cur.peek() else { break };
        let line = cur.line();
        match c {
            '\n' => {
                cur.bump();
                if depth == 0 {
                    flush_line(&mut pending, pending_indent, &mut indents, &mut toks, &mut lines);
                    at_line_start = true;
                }
            }
            ' ' | '\t' | '\r' | '\x0c' => {
                cur.bump();
            }
            '#' => {
                while cur.peek().is_some_and(|c| c != '\n') {
                    cur.bump();
                }
            }
            '\\' if matches!(cur.peek_at(1), Some('\n')) || (cur.peek_at(1) == Some('\r') && cur.peek_at(2) == Some('\n')) => {
                cur.bump();
                while cur.peek().is_some_and(|c| c != '\n') {
                    cur.bump();
                }
                cur.bump();
            }
            '"' | '\'' => {
                let start = cur.pos();
                lex_string(&mut cur);
                pending.push(Tok::new(TokKind::Str, cur.slice(start, cur.pos()), line, cur.line()));
            }
            c if c.is_ascii_digit() || (c == '.' && cur.peek_at(1).is_some_and(|d| d.is_ascii_digit())) => {
                let (kind, text) = lex_number(&mut cur);
                pending.push(Tok::new(kind, text, line, line));
            }
            c if is_ident_start(c) => {
                let start = cur.pos();
                let word = cur.take_while(is_ident_continue);
                if is_string_prefix(&word) && matches!(cur.peek(), Some('"' | '\'')) {
                    lex_string(&mut cur);
                    pending.push(Tok::new(TokKind::Str, cur.slice(start, cur.pos()), line, cur.line()));
                } else {
                    let kind = if word == "True" || word == "False" { TokKind::Bool } else { TokKind::Ident };
                    pending.push(Tok::new(kind, word, line, line));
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
                match text.as_str() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth = depth.saturating_sub(1),
                    _ => {}
                }
                pending.push(Tok::new(TokKind::Punct, text, line, line));
            }
        }
    }
    flush_line(&mut pending, pending_indent, &mut indents, &mut toks, &mut lines);
    let last = toks.last().map_or(1, |t| t.end_line);
    while indents.len() > 1 {
        indents.pop();
        toks.push(Tok::new(TokKind::Punct, DEDENT, last, last));
    }
    Lexed { toks, lines }
}

fn is_string_prefix(word: &str) -> bool {
    word.len() <= 2 && word.chars().all(|c| matches!(c.to_ascii_lowercase(), 'r' | 'b' | 'u' | 'f'))
}

/// Consume one (possibly triple-quoted) string body starting at its opening quote.
/// Single-quoted strings end at an unescaped newline; anything ends at end of input.
fn lex_string(cur: &mut Cursor) {
    let Some(q) = cur.bump() else { return };
    let triple = cur.peek() == Some(q) && cur.peek_at(1) == Some(q);
    if triple {
        cur.bump_n(2);
    }
    while let Some(c) = cur.peek() {
        if c == '\\' {
            cur.bump_n(2);
        } else if triple && c == q && cur.peek_at(1) == Some(q) && cur.peek_at(2) == Some(q) {
            cur.bump_n(3);
            return;
        } else if !triple && c == q {
            cur.bump();
            return;
        } else if !triple && c == '\n' {
            return;
        } else {
            cur.bump();
        }
    }
}

fn flush_line(pending: &mut Vec<Tok>, indent: usize, indents: &mut Vec<usize>, toks: &mut Vec<Tok>, lines: &mut Vec<Line>) {
    let Some(first) = pending.first() else { return };
    let line = first.line;
    while indents.len() > 1 && indent < indents.last().copied().unwrap_or(0) {
        indents.pop();
        toks.push(Tok::new(TokKind::Punct, DEDENT, line, line));
    }
    if indent > indents.last().copied().unwrap_or(0) {
        indents.push(indent);
        toks.push(Tok::new(TokKind::Punct, INDENT, line, line));
    }
    let start = toks.len();
    let end_line = pending.iter().map(|t| t.end_line).max().unwrap_or(line);
    toks.append(pending);
    let end = toks.len();
    toks.push(Tok::new(TokKind::Punct, NEWLINE, end_line, end_line));
    lines.push(Line { indent, start, end });
}

// ---------------------------------------------------------------------------
// Structure
// ---------------------------------------------------------------------------

struct Py<'a> {
    toks: &'a [Tok],
    lines: &'a [Line],
    m: &'a [Option<usize>],
}

/// One `def` with its body lines `(line, body_end)`.
struct Def {
    line: usize,
    body_end: usize,
    name_tok: usize,
    symbol: String,
    kind: UnitKind,
    is_test: bool,
}

/// Header of a `def` or `class` line.
enum Header {
    Def { name_tok: usize },
    Class { name_tok: usize },
}

impl<'a> Py<'a> {
    fn content(&self, line: usize) -> &'a [Tok] {
        let l = self.lines[line];
        &self.toks[l.start..l.end]
    }

    fn header(&self, line: usize) -> Option<Header> {
        let l = self.lines[line];
        let toks = self.content(line);
        let (kw, at) = match toks {
            [a, d, ..] if a.is_word("async") && d.is_word("def") => ("def", 1),
            [k, ..] if k.is_word("def") => ("def", 0),
            [k, ..] if k.is_word("class") => ("class", 0),
            _ => return None,
        };
        toks.get(at + 1).filter(|t| t.is_ident())?;
        let name_tok = l.start + at + 1;
        Some(if kw == "def" { Header::Def { name_tok } } else { Header::Class { name_tok } })
    }

    /// First line after `line` whose indent is not deeper than `line`'s.
    fn body_end(&self, line: usize, limit: usize) -> usize {
        let indent = self.lines[line].indent;
        (line + 1..limit).find(|&j| self.lines[j].indent <= indent).unwrap_or(limit)
    }

    fn find_defs(&self) -> Vec<Def> {
        // (indent, name, is_class, is_test)
        let mut stack: Vec<(usize, String, bool, bool)> = Vec::new();
        let mut defs = Vec::new();
        for line in 0..self.lines.len() {
            let indent = self.lines[line].indent;
            while stack.last().is_some_and(|(i, ..)| *i >= indent) {
                stack.pop();
            }
            let in_test = stack.last().is_some_and(|(.., t)| *t);
            match self.header(line) {
                Some(Header::Def { name_tok }) => {
                    let name = self.toks[name_tok].text.clone();
                    let mut path: Vec<&str> = stack.iter().map(|(_, n, ..)| n.as_str()).collect();
                    path.push(&name);
                    let is_test = in_test || name == "test" || name.starts_with("test_");
                    let kind = if stack.last().is_some_and(|(_, _, c, _)| *c) { UnitKind::Method } else { UnitKind::Function };
                    defs.push(Def {
                        line,
                        body_end: self.body_end(line, self.lines.len()),
                        name_tok,
                        symbol: path.join("::"),
                        kind,
                        is_test,
                    });
                    stack.push((indent, name, false, is_test));
                }
                Some(Header::Class { name_tok }) => {
                    let name = self.toks[name_tok].text.clone();
                    let is_test = in_test || name.starts_with("Test");
                    stack.push((indent, name, true, is_test));
                }
                None => {}
            }
        }
        defs
    }

    /// Index of the top-level `:` ending a compound header within `[start, end)`.
    fn header_colon(&self, start: usize, end: usize) -> Option<usize> {
        let mut j = start;
        let mut lambdas = 0usize;
        while j < end {
            let t = &self.toks[j];
            if is_opener(t) {
                j = skip_group(self.m, j, end);
                continue;
            }
            if t.is_word("lambda") {
                lambdas += 1;
            } else if t.is(":") {
                if lambdas == 0 {
                    return Some(j);
                }
                lambdas -= 1;
            }
            j += 1;
        }
        None
    }

    fn is_docstring_line(&self, line: usize) -> bool {
        let toks = self.content(line);
        !toks.is_empty() && toks.iter().all(|t| t.kind == TokKind::Str)
    }

    fn skip_line(&self, line: usize, analysis: &mut Analysis) {
        let l = self.lines[line];
        for i in l.start..=l.end {
            analysis.roles.insert(i, Role::Skip);
        }
    }

    /// Drop the module docstring and top-level imports from the whole-file unit.
    fn skip_module_header(&self, analysis: &mut Analysis) {
        if self.is_docstring_line(0) {
            self.skip_line(0, analysis);
        }
        for line in 0..self.lines.len() {
            let toks = self.content(line);
            if self.lines[line].indent == 0 && toks.first().is_some_and(|t| t.is_word("import") || t.is_word("from")) {
                self.skip_line(line, analysis);
            }
        }
    }

    /// Scope and role analysis for lines `[l0, l1)`.
    fn analyze(&self, l0: usize, l1: usize) -> Analysis {
        let mut analysis = Analysis::default();
        let mut counters = Counters::default();
        let range_end = if l1 < self.lines.len() { self.lines[l1].start } else { self.toks.len() };
        for line in l0..l1 {
            match self.header(line) {
                Some(Header::Def { name_tok }) => {
                    analysis.role(name_tok, Role::Verbatim);
                    let body_end = self.body_end(line, l1);
                    let scope_end = if body_end < l1 { self.lines[body_end].start } else { range_end };
                    self.def_scope(line, name_tok, body_end, scope_end, &mut counters, &mut analysis);
                    self.skip_docstring(line, body_end, &mut analysis);
                }
                Some(Header::Class { name_tok }) => {
                    analysis.role(name_tok, Role::Verbatim);
                    self.skip_docstring(line, self.body_end(line, l1), &mut analysis);
                }
                None => {}
            }
        }
        // Keyword-argument names in calls: `f(key=value)`.
        let range_start = self.lines.get(l0).map_or(range_end, |l| l.start);
        for i in range_start..range_end {
            if self.toks[i].is_ident()
                && i > 0
                && (self.toks[i - 1].is("(") || self.toks[i - 1].is(","))
                && self.toks.get(i + 1).is_some_and(|t| t.is("="))
                && self.enclosing_paren(i, range_start)
            {
                analysis.role(i, Role::Verbatim);
            }
        }
        analysis
    }

    /// Whether the innermost bracket enclosing `i` (searching back to `floor`) is `(`.
    fn enclosing_paren(&self, i: usize, floor: usize) -> bool {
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
                return t.is("(");
            } else if t.is(NEWLINE) {
                return false;
            }
        }
        false
    }

    fn skip_docstring(&self, header: usize, body_end: usize, analysis: &mut Analysis) {
        let first = header + 1;
        if first < body_end && self.lines[first].indent > self.lines[header].indent && self.is_docstring_line(first) {
            self.skip_line(first, analysis);
        }
    }

    fn def_scope(&self, line: usize, name_tok: usize, body_end: usize, scope_end: usize, counters: &mut Counters, analysis: &mut Analysis) {
        let l = self.lines[line];
        let mut names: BTreeMap<String, String> = BTreeMap::new();
        // Parameters.
        if let Some(open) = (name_tok + 1..l.end).find(|&j| self.toks[j].is("(")) {
            let close = self.m[open].filter(|&c| c < l.end).unwrap_or(l.end);
            for seg in split_top_level(self.toks, self.m, open + 1, close, ",") {
                let Some(p) = seg
                    .clone()
                    .find(|&j| !matches!(self.toks[j].text.as_str(), "*" | "**" | "/"))
                    .filter(|&j| self.toks[j].is_ident() && !is_keyword(&self.toks[j].text))
                else {
                    continue;
                };
                let name = self.toks[p].text.clone();
                if let std::collections::btree_map::Entry::Vacant(slot) = names.entry(name) {
                    let r = counters.param();
                    slot.insert(r.clone());
                    analysis.roles.insert(p, Role::Replace(r));
                }
            }
        }
        let header_colon = self.header_colon(name_tok, l.end);
        let scope_start = header_colon.map_or(l.end, |c| c + 1);

        // Locals, in binding order, skipping nested def/class bodies.
        let mut bound: Vec<String> = Vec::new();
        let mut globals: BTreeSet<String> = BTreeSet::new();
        if let Some(colon) = header_colon {
            self.stmt_bindings(colon + 1, l.end, &mut bound, &mut globals);
        }
        let mut j = line + 1;
        while j < body_end {
            let lj = self.lines[j];
            if self.header(j).is_some() {
                j = self.body_end(j, body_end);
                continue;
            }
            for stmt in split_top_level(self.toks, self.m, lj.start, lj.end, ";") {
                self.stmt_bindings(stmt.start, stmt.end, &mut bound, &mut globals);
            }
            j += 1;
        }
        for name in bound {
            if !names.contains_key(&name) && !globals.contains(&name) && !is_keyword(&name) {
                let r = counters.local();
                names.insert(name, r);
            }
        }
        analysis.push_scope(scope_start, scope_end, names);
    }

    /// When `[s, e)` starts with a compound header that has a top-level `:`, record the
    /// header's bindings and return that colon.
    fn compound_header(&self, s: usize, e: usize, bound: &mut Vec<String>) -> Option<usize> {
        let first = self.toks.get(s).filter(|t| s < e && t.kind == TokKind::Ident)?;
        if !COMPOUND.contains(&first.text.as_str()) {
            return None;
        }
        let colon = self.header_colon(s, e)?;
        self.scan_bindings(s, colon, bound);
        Some(colon)
    }

    /// Collect names bound by the statement `[s, e)`.
    fn stmt_bindings(&self, s: usize, e: usize, bound: &mut Vec<String>, globals: &mut BTreeSet<String>) {
        // Inline compound bodies (`if a: if b: x = 1`) are walked iteratively.
        let mut s = s;
        while let Some(colon) = self.compound_header(s, e, bound) {
            s = colon + 1;
        }
        let Some(first) = self.toks.get(s).filter(|_| s < e) else { return };
        if first.is_word("import") || first.is_word("from") {
            return;
        }
        if first.is_word("global") || first.is_word("nonlocal") {
            for t in &self.toks[s + 1..e] {
                if t.is_ident() {
                    globals.insert(t.text.clone());
                }
            }
            return;
        }
        if first.kind == TokKind::Ident && COMPOUND.contains(&first.text.as_str()) {
            // A compound header without a top-level `:` (malformed).
            self.scan_bindings(s, e, bound);
            return;
        }
        // Assignment targets: every top-level `=`-separated segment but the last.
        let mut segs: Vec<(usize, usize)> = Vec::new();
        let mut seg = s;
        let mut j = s;
        while j < e {
            let t = &self.toks[j];
            if is_opener(t) {
                j = skip_group(self.m, j, e);
                continue;
            }
            if t.is_word("lambda") {
                break;
            }
            if t.kind == TokKind::Punct && AUG_ASSIGN.contains(&t.text.as_str()) {
                segs.push((seg, j));
                seg = j + 1;
            }
            j += 1;
        }
        if segs.is_empty() {
            // Bare annotation `x: int`.
            if first.is_ident() && self.toks.get(s + 1).is_some_and(|t| t.is(":")) {
                bound.push(first.text.clone());
            }
        }
        for (a, b) in segs {
            let b = (a..b).find(|&k| self.toks[k].is(":")).unwrap_or(b);
            self.target_names(a, b, bound);
        }
        self.scan_bindings(s, e, bound);
    }

    /// `for` targets (statements and comprehensions), `as` names, walrus targets, and
    /// `lambda` parameters anywhere in `[s, e)`.
    fn scan_bindings(&self, s: usize, e: usize, bound: &mut Vec<String>) {
        for j in s..e {
            let t = &self.toks[j];
            if t.is_word("for") {
                if let Some(in_at) = (j + 1..e).find(|&k| self.toks[k].is_word("in")) {
                    self.target_names(j + 1, in_at, bound);
                }
            } else if t.is_word("as") && j + 1 < e {
                let n = &self.toks[j + 1];
                if n.is_ident() && !is_keyword(&n.text) {
                    bound.push(n.text.clone());
                } else if is_opener(n) {
                    self.target_names(j + 1, skip_group(self.m, j + 1, e), bound);
                }
            } else if t.is(":=") {
                if let Some(p) = j.checked_sub(1).and_then(|p| self.toks.get(p)).filter(|p| p.is_ident()) {
                    bound.push(p.text.clone());
                }
            } else if t.is_word("lambda") {
                let mut k = j + 1;
                let mut expect_name = true;
                while k < e && !self.toks[k].is(":") {
                    let tk = &self.toks[k];
                    if is_opener(tk) {
                        k = skip_group(self.m, k, e);
                        continue;
                    }
                    if tk.is(",") {
                        expect_name = true;
                    } else if expect_name && tk.is_ident() && !is_keyword(&tk.text) {
                        bound.push(tk.text.clone());
                        expect_name = false;
                    } else if !tk.is("*") && !tk.is("**") {
                        expect_name = false;
                    }
                    k += 1;
                }
            }
        }
    }

    /// Names bound by the assignment-target pattern `[a, b)` (`x`, `a, b`, `(a, [b, *c])`),
    /// excluding attribute and subscript targets.
    fn target_names(&self, a: usize, b: usize, bound: &mut Vec<String>) {
        // Stack of "is pattern bracket" flags for currently open brackets.
        let mut stack: Vec<bool> = Vec::new();
        for j in a..b {
            let t = &self.toks[j];
            let prev = if j > a { Some(&self.toks[j - 1]) } else { None };
            if is_opener(t) {
                let pattern = prev.is_none_or(|p| p.is(",") || p.is("(") || p.is("[") || p.is("*"));
                stack.push(pattern && stack.iter().all(|p| *p));
                continue;
            }
            if is_closer(t) {
                stack.pop();
                continue;
            }
            if !t.is_ident() || is_keyword(&t.text) || !stack.iter().all(|p| *p) {
                continue;
            }
            let after_dot = prev.is_some_and(|p| p.is("."));
            let before_access = self.toks.get(j + 1).is_some_and(|n| j + 1 < b && (n.is(".") || n.is("[") || n.is("(")));
            if !after_dot && !before_access {
                bound.push(t.text.clone());
            }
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
        extract_python(src, 0, usize::MAX).units
    }

    fn unit<'a>(us: &'a [ExtractedUnit], name: &str) -> &'a ExtractedUnit {
        let names: Vec<&str> = us.iter().map(|u| u.symbol_name.as_str()).collect();
        us.iter().find(|u| u.symbol_name == name).unwrap_or_else(|| panic!("no {name} in {names:?}"))
    }

    fn joined(u: &ExtractedUnit) -> String {
        u.strict_tokens.join(" ")
    }

    const A: &str = r#"
import os

class Store:
    """Persist records."""

    def add_all(self, records, limit=10):
        """Append every record up to `limit`."""
        out = []
        for rec in records:
            if len(out) >= limit:
                break
            out.append(rec.key)
        self.items = out
        return out


def total(values, factor):
    acc = 0
    for v in values:
        acc += v * factor
    return [x for x in values if x]
"#;

    const B: &str = r#"
class Repo:
    '''Different docstring.'''
    def add_all(self, entries, cap=10):
        res = []
        for e in entries:
            if len(res) >= cap:
                break
            res.append(e.key)
        self.items = res
        return res


def total(nums, mult):
    s = 0
    for n in nums:
        s += n * mult
    return [y for y in nums if y]
"#;

    #[test]
    fn methods_and_functions_alpha_normalize_with_docstrings_dropped() {
        let (a, b) = (units(A), units(B));
        let (ma, mb) = (unit(&a, "Store::add_all"), unit(&b, "Repo::add_all"));
        assert_eq!(ma.kind, UnitKind::Method);
        assert_eq!(ma.strict_tokens, mb.strict_tokens);
        assert_eq!(ma.strict_blake3, mb.strict_blake3);
        let toks = joined(ma);
        assert!(toks.starts_with("def $SELF_FN ( self , $p0 , $p1 = LIT:10 ) : <NL> <INDENT> $l0 = [ ] <NL>"), "{toks}");
        assert!(toks.contains("for $l1 in $p0 :"), "{toks}");
        assert!(toks.contains("$l0 . append ( $l1 . key )"), "{toks}");
        assert!(toks.contains("self . items = $l0"), "{toks}");
        assert!(!toks.contains("Append"), "docstring must be dropped: {toks}");
        assert_eq!((ma.start_line, ma.end_line), (7, 15));

        let (fa, fb) = (unit(&a, "total"), unit(&b, "total"));
        assert_eq!(fa.kind, UnitKind::Function);
        assert_eq!(fa.strict_blake3, fb.strict_blake3);
        let toks = joined(fa);
        assert!(toks.contains("$l0 += $l1 * $p1"), "{toks}");
        assert!(toks.contains("[ $l2 for $l2 in $p0 if $l2 ]"), "{toks}");
    }

    #[test]
    fn append_versus_extend_does_not_collide() {
        let ext = A.replace("out.append(rec.key)", "out.extend(rec.key)");
        let (a, b) = (units(A), units(&ext));
        let (ma, mb) = (unit(&a, "Store::add_all"), unit(&b, "Store::add_all"));
        assert_ne!(ma.strict_blake3, mb.strict_blake3);
        assert_ne!(ma.literal_blake3, mb.literal_blake3);
    }

    #[test]
    fn analyzer_reports_exact_python_clones_but_not_method_swaps() {
        let cfg = AnalysisConfig {
            min_fn_tokens: 20,
            min_file_tokens: usize::MAX,
            min_shared_shingles: 5,
            ..Default::default()
        };
        let mut an = Analyzer::new(cfg.clone());
        an.ingest_source_for_language(SourceLanguage::Python, "ra", "a.py", A);
        an.ingest_source_for_language(SourceLanguage::Python, "rb", "b.py", B);
        let report = an.finish();
        assert_eq!(report.matches.len(), 2, "{:?}", report.matches);
        assert!(report.matches.iter().all(|m| m.exact_ast_match == ExactMatchKind::ExactNormalizedAst));

        let ext = B.replace("res.append(e.key)", "res.extend(e.key)");
        let mut an = Analyzer::new(cfg);
        an.ingest_source_for_language(SourceLanguage::Python, "ra", "a.py", A);
        an.ingest_source_for_language(SourceLanguage::Python, "rb", "b.py", &ext);
        let report = an.finish();
        let method = report.matches.iter().find(|m| m.left.symbol.ends_with("add_all"));
        assert!(method.is_none_or(|m| m.exact_ast_match == ExactMatchKind::NearClone), "{method:?}");
    }

    #[test]
    fn literals_split_strict_but_not_literal_hash() {
        let a = units("def f(x):\n    return x + 1 if x else 'a'\n");
        let b = units("def g(y):\n    return y + 2 if y else 'b'\n");
        assert_ne!(a[0].strict_blake3, b[0].strict_blake3);
        assert_eq!(a[0].literal_blake3, b[0].literal_blake3);
        assert!(a[0].normalized_tokens.contains(&"$INT".to_owned()));
        assert!(a[0].normalized_tokens.contains(&"$STR".to_owned()));
    }

    #[test]
    fn scoping_rules() {
        let src = r#"
def outer(a):
    global counter
    counter = a
    with open(a) as fh, lock as (x, y):
        data = fh.read()
    try:
        pass
    except ValueError as err:
        raise err
    if (n := len(data)) > 0: k = n
    obj.attr = 1
    arr[0] = 2
    def inner(b, *rest, **kw):
        return a + b + data
    f = lambda q, r=1: q + r
    print(sep=data, end=k)
    return inner(f, key=data)
"#;
        let us = units(src);
        let toks = joined(unit(&us, "outer"));
        assert!(toks.contains("counter = $p0"), "{toks}");
        assert!(toks.contains("with open ( $p0 ) as $l0 , lock as ( $l1 , $l2 ) :"), "{toks}");
        assert!(toks.contains("$l3 = $l0 . read ( )"), "{toks}");
        assert!(toks.contains("except ValueError as $l4"), "{toks}");
        assert!(toks.contains("if ( $l5 := len ( $l3 ) ) > LIT:0 : $l6 = $l5"), "{toks}");
        assert!(toks.contains("obj . attr = LIT:1"), "{toks}");
        assert!(toks.contains("arr [ LIT:0 ] = LIT:2"), "{toks}");
        assert!(toks.contains("def inner ( $p1 , * $p2 , ** $p3 ) :"), "{toks}");
        assert!(toks.contains("return $p0 + $p1 + $l3"), "{toks}");
        assert!(toks.contains("$l7 = lambda $l8 , $l9 = LIT:1 : $l8 + $l9"), "{toks}");
        assert!(toks.contains("print ( sep = $l3 , end = $l6 )"), "{toks}");
        assert!(toks.contains("return inner ( $l7 , key = $l3 )"), "{toks}");
        let inner = unit(&us, "outer::inner");
        assert_eq!(inner.kind, UnitKind::Function);
        assert!(joined(inner).starts_with("def $SELF_FN ( $p0 , * $p1 , ** $p2 ) :"));
    }

    #[test]
    fn spans_tests_decorators_and_async() {
        let src = "@decorator\nasync def fetch(url):\n    r = await get(url)\n    return r\n\nclass TestThing:\n    def helper(self):\n        return fetch(1)\n\ndef test_it():\n    fetch(\n        2,\n    )\n";
        let us = units(src);
        let fetch = unit(&us, "fetch");
        assert_eq!((fetch.start_line, fetch.end_line, fetch.line_count), (2, 4, 3));
        assert!(!fetch.is_test);
        assert!(joined(fetch).starts_with("async def $SELF_FN ( $p0 ) :"));
        assert!(!joined(fetch).contains("decorator"));
        assert!(unit(&us, "TestThing::helper").is_test);
        let t = unit(&us, "test_it");
        assert!(t.is_test);
        assert_eq!((t.start_line, t.end_line), (10, 13));
    }

    #[test]
    fn recursion_and_file_unit() {
        let src = "\"\"\"Module doc.\"\"\"\nimport sys\nfrom os import path\n\ndef fact(n):\n    return 1 if n < 2 else n * fact(n - 1)\n";
        let ex = extract_python(src, 0, 0);
        let fact = unit(&ex.units, "fact");
        assert!(joined(fact).contains("$p0 * $SELF_FN ( $p0 - LIT:1 )"));
        let file = unit(&ex.units, "<file>");
        assert_eq!(file.kind, UnitKind::File);
        assert_eq!((file.start_line, file.end_line), (1, 6));
        let toks = joined(file);
        assert!(!toks.contains("sys") && !toks.contains("Module"), "{toks}");
        assert!(toks.starts_with("def fact ( $p0 ) :"), "{toks}");
    }

    #[test]
    fn strings_and_continuations() {
        let src = "def f(a):\n    s = f\"{a}\" + r'\\d' + b\"x\" + '''multi\nline'''\n    t = (a +\n         1)\n    u = a \\\n        + 2\n    return s, t, u\n";
        let us = units(src);
        let toks = joined(unit(&us, "f"));
        assert!(toks.contains("LIT:'''multi\nline'''"), "{toks}");
        assert!(toks.contains("$l1 = ( $p0 + LIT:1 ) <NL>"), "{toks}");
        assert!(toks.contains("$l2 = $p0 + LIT:2 <NL>"), "{toks}");
        assert_eq!(unit(&us, "f").end_line, 8);
    }

    #[test]
    fn malformed_input_never_panics() {
        for src in [
            "def",
            "def (",
            "def f(:",
            "def f(a, b\n  x = '''",
            "class\n  def g(self):\n\treturn \"\\",
            "\u{feff}def é(ü):\n    return ü 🦀",
            "  \n\t\n    x = 1\n  y = 2\nz = 3",
            ")))\n(((\n",
            "lambda: lambda: (",
            "for in as := =",
            "x = [i for i in]\n",
        ] {
            let a = extract_python(src, 0, 0);
            let b = extract_python(src, 0, 0);
            assert_eq!(a.units.len(), b.units.len(), "{src:?}");
        }
    }
}
