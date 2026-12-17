//! Pure, zero-I/O Go (`.go`) frontend.
//!
//! Total over arbitrary input (never panics or returns `None`), supporting:
//! - Go comments (`//`, `/* ... */`, including cgo preamble comments), double-quoted
//!   strings, raw backtick strings (including struct tags), rune literals, and numbers,
//! - Top-level `func name(...) ... { ... }` and receiver methods
//!   `func (recv *Type) name(...) ... { ... }` (`Type::name`), with Go export visibility
//!   (uppercase initial = `Public`, lowercase = `Private`),
//! - Alpha-normalization of parameters (including grouped `a, b uint32` lists), short
//!   variable declarations (`:=`), `var` declarations, `for ... range` bindings, and
//!   recursive self-calls (`$SELF_FN`), while keeping struct-literal keys and `.member`
//!   accesses verbatim,
//! - `type Name struct { ... }` (standalone and grouped `type ( ... )`) structural type
//!   shapes and cross-language schemas with `json:"name,omitempty"` struct-tag handling,
//! - `--blocks` sub-block extraction for `for`, `switch`, `select`, and `if` blocks.

use std::collections::BTreeMap;
use std::ops::Range;

use super::{
    Analysis, Counters, Cursor, EmitCtx, Role, SELF_FN, Tok, TokKind, UnitSpec, build_unit,
    emit_range, is_ident_continue, is_ident_start, is_opener, last_line, lex_number,
    match_brackets, skip_group, split_top_level, total_lines,
};
use crate::normalize::{ExtractedUnit, FileExtraction, TypeDecl, TypeDeclKind, UnitKind, Visibility};
use crate::types::TypeShape;

const KEYWORDS: &[&str] = &[
    "break", "case", "chan", "const", "continue", "default", "defer", "else", "fallthrough",
    "for", "func", "go", "goto", "if", "import", "interface", "map", "package", "range",
    "return", "select", "struct", "switch", "type", "var", "true", "false", "nil", "iota",
    "any", "bool", "byte", "comparable", "complex64", "complex128", "error", "float32",
    "float64", "int", "int8", "int16", "int32", "int64", "rune", "string", "uint", "uint8",
    "uint16", "uint32", "uint64", "uintptr", "append", "cap", "clear", "close", "complex",
    "copy", "delete", "imag", "len", "make", "max", "min", "new", "panic", "print", "println",
    "real", "recover",
];

const OPS: &[&str] = &[
    "&^=", "<<=", ">>=", "...", ":=", "<-", "&^", "==", "!=", "<=", ">=", "&&", "||", "++", "--",
    "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<", ">>",
];

fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

fn go_visibility(name: &str) -> Visibility {
    if name.chars().next().is_some_and(char::is_uppercase) {
        Visibility::Public
    } else {
        Visibility::Private
    }
}

/// Raw Go struct field extracted for cross-language schema drift.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct GoFieldRaw {
    pub raw_name: String,
    pub json_name: Option<String>,
    pub json_omitempty: bool,
    pub json_skip: bool,
    pub type_tokens: Vec<String>,
}

/// Raw Go `type Name struct { ... }` schema extracted for cross-language schema drift.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct GoStructSchema {
    pub name: String,
    pub line: usize,
    pub fields: Vec<GoFieldRaw>,
}

/// Extract Go functions, receiver methods, struct/interface type shapes, and optional whole-file unit.
pub fn extract_go(
    source: &str,
    min_fn_tokens: usize,
    min_file_tokens: usize,
) -> FileExtraction {
    let toks = lex(source);
    let m = match_brackets(&toks);
    let go = GoParser { toks: &toks, m: &m };
    let mut units = Vec::new();
    let (type_decls, type_shapes, _) = go.extract_types_and_schemas();

    for f in go.find_functions() {
        let mut analysis = go.analyze_fn(&f);
        analysis.roles.insert(f.name_tok, Role::Replace(SELF_FN.to_owned()));
        let ctx = EmitCtx {
            toks: &toks,
            is_keyword,
            self_name: Some(&toks[f.name_tok].text),
        };
        let stream = emit_range(&ctx, f.range.clone(), &analysis);
        if stream.literal.len() < min_fn_tokens {
            continue;
        }
        let start_line = toks[f.range.start].line;
        let mut unit = build_unit(
            UnitSpec {
                kind: f.kind,
                name: f.symbol,
                start_line,
                end_line: last_line(&toks, f.range, start_line),
                is_test: f.is_test,
            },
            stream,
        );
        unit.visibility = go_visibility(&toks[f.name_tok].text);
        units.push(unit);
    }

    if !toks.is_empty() {
        let analysis = go.analyze_file();
        let ctx = EmitCtx {
            toks: &toks,
            is_keyword,
            self_name: None,
        };
        let stream = emit_range(&ctx, 0..toks.len(), &analysis);
        if stream.literal.len() >= min_file_tokens {
            units.push(build_unit(
                UnitSpec {
                    kind: UnitKind::File,
                    name: "<file>".to_owned(),
                    start_line: 1,
                    end_line: total_lines(source),
                    is_test: false,
                },
                stream,
            ));
        }
    }

    FileExtraction {
        units,
        type_decls,
        type_shapes,
    }
}

/// Extract inner `for`, `switch`, `select`, and `if` blocks inside Go functions/methods for `--blocks`.
pub fn extract_go_sub_blocks(source: &str, min_block_tokens: usize) -> Vec<ExtractedUnit> {
    let toks = lex(source);
    let m = match_brackets(&toks);
    let go = GoParser { toks: &toks, m: &m };
    let mut out = Vec::new();

    for f in go.find_functions() {
        let analysis = go.analyze_fn(&f);
        let ctx = EmitCtx {
            toks: &toks,
            is_keyword,
            self_name: Some(&toks[f.name_tok].text),
        };
        let body_start = f.body_open + 1;
        let body_end = f.range.end.saturating_sub(1);
        let mut i = body_start;
        while i < body_end {
            let tok = &toks[i];
            if tok.is_word("for")
                || tok.is_word("switch")
                || tok.is_word("select")
                || tok.is_word("if")
            {
                let mut h = i + 1;
                while h < body_end && !toks[h].is("{") {
                    if toks[h].is("(") || toks[h].is("[") {
                        h = skip_group(&m, h, body_end);
                    } else {
                        h += 1;
                    }
                }
                if h < body_end && toks[h].is("{") {
                    let mut blk_end = skip_group(&m, h, body_end);
                    if tok.is_word("if")
                        && blk_end < body_end
                        && toks[blk_end].is_word("else")
                        && toks.get(blk_end + 1).is_some_and(|t| t.is("{"))
                    {
                        blk_end = skip_group(&m, blk_end + 1, body_end);
                    }
                    let stream = emit_range(&ctx, i..blk_end, &analysis);
                    if stream.literal.len() >= min_block_tokens {
                        let sl = tok.line;
                        let el = last_line(&toks, i..blk_end, sl);
                        out.push(build_unit(
                            UnitSpec {
                                kind: UnitKind::Block,
                                name: format!("{}#{}@L{sl}-L{el}", f.symbol, tok.text),
                                start_line: sl,
                                end_line: el,
                                is_test: f.is_test,
                            },
                            stream,
                        ));
                    }
                }
            }
            i += 1;
        }
    }
    out
}

/// Extract raw Go struct schemas for `schema_drift.rs`.
pub(crate) fn extract_go_raw_schemas(source: &str) -> Vec<GoStructSchema> {
    let toks = lex(source);
    let m = match_brackets(&toks);
    let go = GoParser { toks: &toks, m: &m };
    let (_, _, schemas) = go.extract_types_and_schemas();
    schemas
}

// ---------------------------------------------------------------------------
// Lexer
// ---------------------------------------------------------------------------

fn lex(source: &str) -> Vec<Tok> {
    let mut cur = Cursor::new(source);
    let mut toks = Vec::new();
    while let Some(c) = cur.peek() {
        let line = cur.line();
        match c {
            c if c.is_whitespace() => {
                cur.bump();
            }
            '/' if cur.peek_at(1) == Some('/') => {
                while cur.peek().is_some_and(|ch| ch != '\n') {
                    cur.bump();
                }
            }
            '/' if cur.peek_at(1) == Some('*') => {
                cur.bump_n(2);
                while !cur.starts_with("*/") && cur.bump().is_some() {}
                cur.bump_n(2);
            }
            '`' => {
                let start = cur.pos();
                cur.bump();
                while let Some(ch) = cur.peek() {
                    cur.bump();
                    if ch == '`' {
                        break;
                    }
                }
                toks.push(Tok::new(TokKind::Str, cur.slice(start, cur.pos()), line, cur.line()));
            }
            '"' | '\'' => {
                let start = cur.pos();
                cur.bump();
                while let Some(ch) = cur.peek() {
                    if ch == '\\' {
                        cur.bump_n(2);
                    } else if ch == c {
                        cur.bump();
                        break;
                    } else if ch == '\n' {
                        break;
                    } else {
                        cur.bump();
                    }
                }
                toks.push(Tok::new(TokKind::Str, cur.slice(start, cur.pos()), line, cur.line()));
            }
            c if c.is_ascii_digit() || (c == '.' && cur.peek_at(1).is_some_and(|d| d.is_ascii_digit())) => {
                let (kind, text) = lex_number(&mut cur);
                toks.push(Tok::new(kind, text, line, line));
            }
            c if is_ident_start(c) => {
                let start = cur.pos();
                cur.bump();
                cur.take_while(is_ident_continue);
                let word = cur.slice(start, cur.pos());
                let kind = if word == "true" || word == "false" {
                    TokKind::Bool
                } else {
                    TokKind::Ident
                };
                toks.push(Tok::new(kind, word, line, line));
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

// ---------------------------------------------------------------------------
// Structure & Schema Extraction
// ---------------------------------------------------------------------------

struct GoParser<'a> {
    toks: &'a [Tok],
    m: &'a [Option<usize>],
}

struct GoFn {
    symbol: String,
    kind: UnitKind,
    name_tok: usize,
    recv_range: Option<Range<usize>>,
    params_open: usize,
    params_close: usize,
    body_open: usize,
    range: Range<usize>,
    is_test: bool,
}

impl GoParser<'_> {
    fn find_functions(&self) -> Vec<GoFn> {
        let mut out = Vec::new();
        let mut i = 0usize;
        while i < self.toks.len() {
            if !self.toks[i].is_word("func") {
                if is_opener(&self.toks[i]) {
                    i = skip_group(self.m, i, self.toks.len());
                } else {
                    i += 1;
                }
                continue;
            }
            let mut k = i + 1;
            let mut recv_range = None;
            let mut recv_type: Option<String> = None;
            // Optional method receiver `(r *MyType)`
            if self.toks.get(k).is_some_and(|t| t.is("("))
                && let Some(recv_close) = self.m[k]
            {
                recv_range = Some(k + 1..recv_close);
                recv_type = self.extract_receiver_type(k + 1, recv_close);
                k = recv_close + 1;
            }
            let Some(name_tok) = self.toks.get(k).filter(|t| t.is_ident()) else {
                i += 1;
                continue;
            };
            let name_idx = k;
            k += 1;
            // Optional generic type parameter list `[T any]`
            if self.toks.get(k).is_some_and(|t| t.is("[")) {
                k = skip_group(self.m, k, self.toks.len());
            }
            if !self.toks.get(k).is_some_and(|t| t.is("(")) {
                i += 1;
                continue;
            }
            let Some(params_close) = self.m[k] else {
                i += 1;
                continue;
            };
            let params_open = k;
            let mut b = params_close + 1;
            while b < self.toks.len() && !self.toks[b].is("{") {
                if self.toks[b].is("(") || self.toks[b].is("[") {
                    b = skip_group(self.m, b, self.toks.len());
                } else {
                    b += 1;
                }
            }
            if b < self.toks.len() && self.toks[b].is("{") {
                let body_end = skip_group(self.m, b, self.toks.len());
                let (kind, symbol) = match recv_type {
                    Some(rt) => (UnitKind::Method, format!("{rt}::{}", name_tok.text)),
                    None => (UnitKind::Function, name_tok.text.clone()),
                };
                let is_test = (name_tok.text.starts_with("Test")
                    || name_tok.text.starts_with("Benchmark")
                    || name_tok.text.starts_with("Fuzz"))
                    && recv_range.is_none();
                out.push(GoFn {
                    symbol,
                    kind,
                    name_tok: name_idx,
                    recv_range,
                    params_open,
                    params_close,
                    body_open: b,
                    range: i..body_end,
                    is_test,
                });
                i = body_end;
                continue;
            }
            i += 1;
        }
        out
    }

    fn extract_receiver_type(&self, start: usize, end: usize) -> Option<String> {
        // In `(r *Type[T])` or `(*Type)`, take the type identifier (skipping `*` and `[...]`).
        let mut limit = end;
        for idx in start..end {
            if self.toks[idx].is("[") {
                limit = idx;
                break;
            }
        }
        (start..limit)
            .rev()
            .find(|&idx| self.toks[idx].is_ident())
            .map(|idx| self.toks[idx].text.clone())
    }

    fn analyze_fn(&self, f: &GoFn) -> Analysis {
        let mut analysis = Analysis::default();
        let mut counters = Counters::default();
        let mut names: BTreeMap<String, String> = BTreeMap::new();

        // Receiver binding name (if named, e.g. `(r *T)`).
        if let Some(rr) = &f.recv_range
            && rr.len() >= 2
            && self.toks[rr.start].is_ident()
            && !is_keyword(&self.toks[rr.start].text)
        {
            names
                .entry(self.toks[rr.start].text.clone())
                .or_insert_with(|| counters.param());
        }

        // Go parameters support grouped names (`a, b uint32, c string`).
        self.collect_go_param_names(f.params_open + 1, f.params_close, &mut names, &mut counters);

        // Local variables: `x := ...`, `x, y := ...`, `var x ...`
        let body_start = f.body_open + 1;
        let body_end = f.range.end.saturating_sub(1);
        let mut i = body_start;
        while i < body_end {
            let tok = &self.toks[i];
            if tok.is(":=") {
                // Walk backwards across comma-separated identifiers on the same line.
                let mut k = i;
                let mut lhs = Vec::new();
                while k > body_start {
                    k -= 1;
                    let prev = &self.toks[k];
                    if prev.line != tok.line {
                        break;
                    }
                    if prev.is(",") {
                        continue;
                    }
                    if prev.is_ident() && !is_keyword(&prev.text) {
                        lhs.push(prev.text.clone());
                    } else {
                        break;
                    }
                }
                lhs.reverse();
                for name in lhs {
                    if name != "_" {
                        names.entry(name).or_insert_with(|| counters.local());
                    }
                }
            } else if tok.is_word("var")
                && let Some(id) = self.toks.get(i + 1).filter(|t| t.is_ident() && !is_keyword(&t.text))
            {
                if id.text != "_" {
                    names
                        .entry(id.text.clone())
                        .or_insert_with(|| counters.local());
                }
            } else if tok.is_ident()
                && self.toks.get(i + 1).is_some_and(|n| n.is(":"))
                && i > body_start
                && (self.toks[i - 1].is("{") || self.toks[i - 1].is(",") || self.toks[i - 1].line < tok.line)
            {
                // Struct/map literal key `Field: val` stays verbatim.
                analysis.role(i, Role::Verbatim);
            }
            i += 1;
        }

        analysis.push_scope(f.range.start, f.range.end, names);
        analysis
    }

    fn collect_go_param_names(
        &self,
        start: usize,
        end: usize,
        names: &mut BTreeMap<String, String>,
        counters: &mut Counters,
    ) {
        let segs = split_top_level(self.toks, self.m, start, end, ",");
        let mut pending: Vec<String> = Vec::new();
        for seg in segs {
            if seg.is_empty() {
                continue;
            }
            if seg.len() == 1 && self.toks[seg.start].is_ident() && !is_keyword(&self.toks[seg.start].text) {
                // Grouped param name whose type follows in a later segment (`a, b uint32`).
                pending.push(self.toks[seg.start].text.clone());
            } else if seg.len() >= 2 && self.toks[seg.start].is_ident() && !is_keyword(&self.toks[seg.start].text) {
                for p in pending.drain(..) {
                    if p != "_" {
                        names.entry(p).or_insert_with(|| counters.param());
                    }
                }
                let p = self.toks[seg.start].text.clone();
                if p != "_" {
                    names.entry(p).or_insert_with(|| counters.param());
                }
            } else {
                pending.clear();
            }
        }
    }

    fn analyze_file(&self) -> Analysis {
        let mut combined = Analysis::default();
        for f in self.find_functions() {
            let a = self.analyze_fn(&f);
            combined.scopes.extend(a.scopes);
            combined.roles.extend(a.roles);
        }
        combined
    }

    fn extract_types_and_schemas(&self) -> (Vec<TypeDecl>, Vec<TypeShape>, Vec<GoStructSchema>) {
        let mut decls = Vec::new();
        let mut shapes = Vec::new();
        let mut schemas = Vec::new();
        let mut i = 0usize;

        while i < self.toks.len() {
            let tok = &self.toks[i];
            if tok.is_word("type") {
                if self.toks.get(i + 1).is_some_and(|t| t.is("("))
                    && let Some(close) = self.m[i + 1]
                {
                    let mut k = i + 2;
                    while k < close {
                        k = self.parse_single_type_spec(k, close, &mut decls, &mut shapes, &mut schemas);
                    }
                    i = close + 1;
                    continue;
                }
                i = self.parse_single_type_spec(
                    i + 1,
                    self.toks.len(),
                    &mut decls,
                    &mut shapes,
                    &mut schemas,
                );
                continue;
            }
            if is_opener(tok) {
                i = skip_group(self.m, i, self.toks.len());
                continue;
            }
            i += 1;
        }
        (decls, shapes, schemas)
    }

    fn parse_single_type_spec(
        &self,
        start: usize,
        limit: usize,
        decls: &mut Vec<TypeDecl>,
        shapes: &mut Vec<TypeShape>,
        schemas: &mut Vec<GoStructSchema>,
    ) -> usize {
        let Some(name_tok) = self.toks.get(start).filter(|t| start < limit && t.is_ident()) else {
            return (start + 1).min(limit);
        };
        let mut k = start + 1;
        // Skip optional generic type parameters `[T any]`
        if k < limit && self.toks[k].is("[") {
            k = skip_group(self.m, k, limit);
        }
        if k < limit && self.toks[k].is_word("struct") && self.toks.get(k + 1).is_some_and(|t| t.is("{"))
            && let Some(close) = self.m[k + 1].filter(|&c| c < limit)
        {
            let fields = self.parse_struct_fields(k + 2, close);
            decls.push(TypeDecl {
                name: name_tok.text.clone(),
                kind: TypeDeclKind::Struct,
                line: name_tok.line,
            });
            if !fields.is_empty() {
                let mut sorted: Vec<String> = fields
                    .iter()
                    .map(|f| format!("{}:{}", f.raw_name, f.type_tokens.join("")))
                    .collect();
                sorted.sort();
                let sig = format!("struct{{{}}}", sorted.join(","));
                shapes.push(TypeShape {
                    kind: TypeDeclKind::Struct,
                    name: name_tok.text.clone(),
                    line: name_tok.line,
                    is_test: false,
                    member_count: fields.len(),
                    serde_attrs: Vec::new(),
                    shape_blake3: blake3::hash(sig.as_bytes()).to_hex().to_string(),
                    canonical_signature: sig,
                });
                schemas.push(GoStructSchema {
                    name: name_tok.text.clone(),
                    line: name_tok.line,
                    fields,
                });
            }
            return close + 1;
        }
        if k < limit && self.toks[k].is_word("interface") && self.toks.get(k + 1).is_some_and(|t| t.is("{"))
            && let Some(close) = self.m[k + 1].filter(|&c| c < limit)
        {
            decls.push(TypeDecl {
                name: name_tok.text.clone(),
                kind: TypeDeclKind::Trait,
                line: name_tok.line,
            });
            return close + 1;
        }
        (k + 1).min(limit)
    }

    fn parse_struct_fields(&self, start: usize, end: usize) -> Vec<GoFieldRaw> {
        // Group tokens by source line (respecting nested brackets for inline struct/func types).
        let mut lines: Vec<Range<usize>> = Vec::new();
        let mut i = start;
        while i < end {
            let line_start = i;
            let base_line = self.toks[i].line;
            while i < end {
                if self.toks[i].is(";") {
                    break;
                }
                if i > line_start && self.toks[i].line > base_line {
                    break;
                }
                if is_opener(&self.toks[i]) {
                    i = skip_group(self.m, i, end);
                } else {
                    i += 1;
                }
            }
            if i > line_start {
                lines.push(line_start..i);
            }
            if i < end && self.toks[i].is(";") {
                i += 1;
            }
        }

        let mut fields = Vec::new();
        for range in lines {
            if range.len() < 2 || !self.toks[range.start].is_ident() {
                continue;
            }
            // Optional trailing struct tag (backtick/quoted string)
            let mut ty_end = range.end;
            let mut json_name = None;
            let mut json_omitempty = false;
            let mut json_skip = false;
            if self.toks[ty_end - 1].kind == TokKind::Str {
                let tag = &self.toks[ty_end - 1].text;
                let (jn, om, sk) = parse_go_json_tag(tag);
                json_name = jn;
                json_omitempty = om;
                json_skip = sk;
                ty_end -= 1;
            }
            if ty_end <= range.start + 1 {
                continue;
            }
            // Handle comma-separated field names sharing one type: `A, B uint32`
            let mut field_names = vec![self.toks[range.start].text.clone()];
            let mut ty_start = range.start + 1;
            while ty_start + 1 < ty_end
                && self.toks[ty_start].is(",")
                && self.toks[ty_start + 1].is_ident()
            {
                field_names.push(self.toks[ty_start + 1].text.clone());
                ty_start += 2;
            }
            if ty_start >= ty_end {
                continue;
            }
            let type_tokens: Vec<String> = self.toks[ty_start..ty_end]
                .iter()
                .map(|t| t.text.clone())
                .collect();
            for fname in field_names {
                fields.push(GoFieldRaw {
                    raw_name: fname,
                    json_name: json_name.clone(),
                    json_omitempty,
                    json_skip,
                    type_tokens: type_tokens.clone(),
                });
            }
        }
        fields
    }
}

/// Extract `json:"name,omitempty"` metadata from a Go struct tag literal.
fn parse_go_json_tag(tag_lit: &str) -> (Option<String>, bool, bool) {
    let inner = tag_lit
        .strip_prefix('`')
        .and_then(|s| s.strip_suffix('`'))
        .or_else(|| tag_lit.strip_prefix('"').and_then(|s| s.strip_suffix('"')))
        .unwrap_or(tag_lit);
    let Some(pos) = inner.find("json:\"") else {
        return (None, false, false);
    };
    let after = &inner[pos + 6..];
    let Some(end_q) = after.find('"') else {
        return (None, false, false);
    };
    let spec = &after[..end_q];
    if spec == "-" {
        return (None, false, true);
    }
    let mut parts = spec.split(',');
    let name = parts
        .next()
        .filter(|s| !s.is_empty())
        .map(str::to_owned);
    let omitempty = parts.any(|p| p.trim() == "omitempty");
    (name, omitempty, false)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn go_extracts_funcs_methods_structs_and_blocks() {
        let src = r#"
package demo

/*
#cgo linux LDFLAGS: -ldl
#include <stdint.h>
*/
import "C"

type VerifiedSummary struct {
	Version    uint32   `json:"version"`
	SpecID     [32]byte `json:"spec_id"`
	ExtraNotes *string  `json:"extra_notes,omitempty"`
	Internal   int      `json:"-"`
}

func SumA(vals []uint32, scale uint32) uint32 {
	total := uint32(0)
	for _, v := range vals {
		total += v * scale
	}
	return total
}

func SumB(items []uint32, factor uint32) uint32 {
	acc := uint32(0)
	for _, x := range items {
		acc += x * factor
	}
	return acc
}

func (s *VerifiedSummary) Check(minVer uint32) bool {
	if s.Version < minVer {
		return false
	}
	return true
}
"#;
        let ext = extract_go(src, 1, usize::MAX);
        assert_eq!(ext.units.len(), 3);
        assert_eq!(ext.units[0].strict_blake3, ext.units[1].strict_blake3);
        assert_eq!(ext.units[2].kind, UnitKind::Method);
        assert_eq!(ext.units[2].symbol_name, "VerifiedSummary::Check");

        let schemas = extract_go_raw_schemas(src);
        assert_eq!(schemas.len(), 1);
        assert_eq!(schemas[0].name, "VerifiedSummary");
        assert_eq!(schemas[0].fields.len(), 4);
        assert!(schemas[0].fields[2].json_omitempty);
        assert!(schemas[0].fields[3].json_skip);

        let blocks = extract_go_sub_blocks(src, 4);
        assert!(blocks.iter().any(|b| b.symbol_name.starts_with("SumA#for@")));
        assert!(blocks.iter().any(|b| b.symbol_name.starts_with("VerifiedSummary::Check#if@")));
    }
}
