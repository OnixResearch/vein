//! Pure, zero-I/O C89/C99 (`.c` / `.h`) frontend.
//!
//! Total over arbitrary input (never panics or returns `None`), supporting:
//! - C89/C99 comments (`//`, `/* ... */`), strings, char literals, numbers, and
//!   preprocessor directives (`#...` with `\` line continuations skipped cleanly),
//! - `extern "C" { ... }` transparent linkage blocks,
//! - Function definitions (`[static] [inline] [extern] [__attribute__((...))] Ret name(params) { ... }`)
//!   with alpha-normalized parameters (`$pN`), locals (`$lN`), recursive self-calls (`$SELF_FN`),
//!   and verbatim `.`/`->` member access,
//! - `typedef struct [Tag] { ... } Name;`, `struct Name { ... };`,
//!   `typedef enum [Tag] { ... } Name;`, and `enum Name { ... };` type shapes and schemas,
//! - `--blocks` sub-block extraction for `for`, `while`, `switch`, and `if` blocks.

use std::collections::BTreeMap;
use std::ops::Range;

use super::{
    Analysis, Counters, Cursor, EmitCtx, Role, SELF_FN, Tok, TokKind, UnitSpec, build_unit,
    emit_range, is_closer, is_ident_continue, is_ident_start, is_opener, last_line, lex_number,
    match_brackets, skip_group, split_top_level, total_lines,
};
use crate::normalize::{ExtractedUnit, FileExtraction, TypeDecl, TypeDeclKind, UnitKind};
use crate::types::TypeShape;

const KEYWORDS: &[&str] = &[
    "auto", "bool", "_Bool", "break", "case", "char", "const", "continue", "default", "do",
    "double", "else", "enum", "extern", "false", "float", "for", "goto", "if", "inline", "int",
    "long", "register", "restrict", "return", "short", "signed", "sizeof", "static", "struct",
    "switch", "true", "typedef", "union", "unsigned", "void", "volatile", "while", "NULL",
    "size_t", "ssize_t", "ptrdiff_t", "intptr_t", "uintptr_t", "int8_t", "int16_t", "int32_t",
    "int64_t", "uint8_t", "uint16_t", "uint32_t", "uint64_t", "__attribute__",
];

const CONTROL_WORDS: &[&str] = &["if", "for", "while", "switch", "do", "else", "return", "sizeof"];

const OPS: &[&str] = &[
    "<<=", ">>=", "...", "->", "++", "--", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=", "*=",
    "/=", "%=", "&=", "|=", "^=", "<<", ">>",
];

fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

/// Raw C `struct` field extracted for cross-language schema drift.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CFieldRaw {
    pub name: String,
    pub type_tokens: Vec<String>,
    pub is_pointer: bool,
    pub is_array: bool,
    pub is_fn_ptr: bool,
}

/// Raw C `struct` schema extracted for cross-language schema drift.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CStructSchema {
    pub name: String,
    pub line: usize,
    pub fields: Vec<CFieldRaw>,
}

/// Raw C `enum` schema extracted for cross-language schema drift.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CEnumSchema {
    pub name: String,
    pub line: usize,
    pub variants: Vec<String>,
}

/// Extract C function units, struct/enum type shapes, and optional whole-file unit.
pub fn extract_c(
    source: &str,
    min_fn_tokens: usize,
    min_file_tokens: usize,
) -> FileExtraction {
    let toks = lex(source);
    let m = match_brackets(&toks);
    let c = CParser { toks: &toks, m: &m };
    let mut units = Vec::new();
    let (type_decls, type_shapes, _, _) = c.extract_types_and_schemas();

    for f in c.find_functions() {
        let mut analysis = c.analyze_fn(&f);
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
        units.push(build_unit(
            UnitSpec {
                kind: UnitKind::Function,
                name: f.name,
                start_line,
                end_line: last_line(&toks, f.range, start_line),
                is_test: false,
            },
            stream,
        ));
    }

    if !toks.is_empty() {
        let analysis = c.analyze_file();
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

/// Extract inner `for`/`while`/`switch`/`if` blocks inside C functions for `--blocks`.
pub fn extract_c_sub_blocks(source: &str, min_block_tokens: usize) -> Vec<ExtractedUnit> {
    let toks = lex(source);
    let m = match_brackets(&toks);
    let c = CParser { toks: &toks, m: &m };
    let mut out = Vec::new();

    for f in c.find_functions() {
        let analysis = c.analyze_fn(&f);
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
            if (tok.is_word("for")
                || tok.is_word("while")
                || tok.is_word("switch")
                || tok.is_word("if"))
                && toks.get(i + 1).is_some_and(|t| t.is("("))
                && let Some(cond_close) = m[i + 1].filter(|&c_idx| c_idx < body_end)
                && toks.get(cond_close + 1).is_some_and(|t| t.is("{"))
            {
                let mut blk_end = skip_group(&m, cond_close + 1, body_end);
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
                            name: format!("{}#{}@L{sl}-L{el}", f.name, tok.text),
                            start_line: sl,
                            end_line: el,
                            is_test: false,
                        },
                        stream,
                    ));
                }
            }
            i += 1;
        }
    }
    out
}

/// Extract raw C struct and enum schemas for `schema_drift.rs`.
pub(crate) fn extract_c_raw_schemas(source: &str) -> (Vec<CStructSchema>, Vec<CEnumSchema>) {
    let toks = lex(source);
    let m = match_brackets(&toks);
    let c = CParser { toks: &toks, m: &m };
    let (_, _, structs, enums) = c.extract_types_and_schemas();
    (structs, enums)
}

// ---------------------------------------------------------------------------
// Lexer
// ---------------------------------------------------------------------------

fn lex(source: &str) -> Vec<Tok> {
    let mut cur = Cursor::new(source);
    let mut toks = Vec::new();
    let mut at_line_start = true;

    while let Some(c) = cur.peek() {
        let line = cur.line();
        match c {
            '\n' => {
                cur.bump();
                at_line_start = true;
            }
            c if c.is_whitespace() => {
                cur.bump();
            }
            // Preprocessor directive at start of line (`#include`, `#define`, `#if`, ...).
            '#' if at_line_start => {
                while let Some(ch) = cur.peek() {
                    if ch == '\\' && cur.peek_at(1) == Some('\n') {
                        cur.bump_n(2);
                    } else if ch == '\\' && cur.peek_at(1) == Some('\r') && cur.peek_at(2) == Some('\n') {
                        cur.bump_n(3);
                    } else if ch == '\n' {
                        cur.bump();
                        break;
                    } else {
                        cur.bump();
                    }
                }
                at_line_start = true;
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
            '"' | '\'' => {
                at_line_start = false;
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
                at_line_start = false;
                let (kind, text) = lex_number(&mut cur);
                toks.push(Tok::new(kind, text, line, line));
            }
            c if is_ident_start(c) => {
                at_line_start = false;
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
                at_line_start = false;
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

struct CParser<'a> {
    toks: &'a [Tok],
    m: &'a [Option<usize>],
}

struct CFn {
    name: String,
    name_tok: usize,
    params_open: usize,
    params_close: usize,
    body_open: usize,
    range: Range<usize>,
}

impl CParser<'_> {
    fn find_functions(&self) -> Vec<CFn> {
        let mut out = Vec::new();
        self.scan_fns_in(0, self.toks.len(), &mut out);
        out
    }

    fn scan_fns_in(&self, start: usize, end: usize, out: &mut Vec<CFn>) {
        let mut i = start;
        let mut stmt_start = start;

        while i < end {
            let tok = &self.toks[i];
            // Descend transparently into `extern "C" { ... }`
            if tok.is_word("extern")
                && self.toks.get(i + 1).is_some_and(|t| t.kind == TokKind::Str)
                && self.toks.get(i + 2).is_some_and(|t| t.is("{"))
                && let Some(close) = self.m[i + 2].filter(|&c| c < end)
            {
                self.scan_fns_in(i + 3, close, out);
                i = close + 1;
                stmt_start = i;
                continue;
            }
            // Skip `struct`/`enum`/`union`/`typedef` bodies at top level.
            if tok.is_word("typedef") || tok.is_word("struct") || tok.is_word("enum") || tok.is_word("union") {
                let mut k = i + 1;
                while k < end && !self.toks[k].is(";") {
                    if is_opener(&self.toks[k]) {
                        k = skip_group(self.m, k, end);
                    } else {
                        k += 1;
                    }
                }
                i = (k + 1).min(end);
                stmt_start = i;
                continue;
            }
            if tok.is(";") {
                i += 1;
                stmt_start = i;
                continue;
            }
            // Function definition pattern: `<ret_type...> <name>(<params>) { <body> }`
            if tok.is("(")
                && let Some(close) = self.m[i].filter(|&c| c < end)
                && i > stmt_start
                && self.toks[i - 1].is_ident()
                && !CONTROL_WORDS.contains(&self.toks[i - 1].text.as_str())
                && self.toks[i - 1].text != "__attribute__"
            {
                // Skip optional trailing attributes between `)` and `{`.
                let mut b = close + 1;
                while b < end && self.toks[b].is_word("__attribute__") {
                    b += 1;
                    if b < end && self.toks[b].is("(") {
                        b = skip_group(self.m, b, end);
                    }
                }
                if b < end && self.toks[b].is("{") && let Some(body_close) = self.m[b].filter(|&c| c < end) {
                    let name_tok = i - 1;
                    out.push(CFn {
                        name: self.toks[name_tok].text.clone(),
                        name_tok,
                        params_open: i,
                        params_close: close,
                        body_open: b,
                        range: stmt_start..body_close + 1,
                    });
                    i = body_close + 1;
                    stmt_start = i;
                    continue;
                }
            }
            if is_opener(tok) {
                i = skip_group(self.m, i, end);
                continue;
            }
            i += 1;
        }
    }

    fn analyze_fn(&self, f: &CFn) -> Analysis {
        let mut analysis = Analysis::default();
        let mut counters = Counters::default();
        let mut names: BTreeMap<String, String> = BTreeMap::new();

        // Parameters: last identifier before `[` or `,` / `)` in each parameter segment.
        for seg in split_top_level(self.toks, self.m, f.params_open + 1, f.params_close, ",") {
            if seg.is_empty() {
                continue;
            }
            if seg.len() == 1 && self.toks[seg.start].is_word("void") {
                continue;
            }
            if let Some(p_name) = self.extract_decl_ident(seg) {
                names.entry(p_name).or_insert_with(|| counters.param());
            }
        }

        // Local variable declarations inside function body + `for (Type i = ...)` headers.
        self.collect_locals(f.body_open + 1, f.range.end.saturating_sub(1), &mut names, &mut counters);

        // Keep member names after `->` verbatim (`.` is already handled by `emit_range`).
        for idx in f.range.start + 1..f.range.end {
            if self.toks[idx].is_ident() && self.toks[idx - 1].is("->") {
                analysis.role(idx, Role::Verbatim);
            }
        }

        analysis.push_scope(f.range.start, f.range.end, names);
        analysis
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

    /// Extract the declared variable/parameter identifier from a C declarator token range.
    fn extract_decl_ident(&self, range: Range<usize>) -> Option<String> {
        let mut end = range.end;
        // Stop before `=` initializer or `[` array suffix.
        let mut j = range.start;
        while j < range.end {
            let t = &self.toks[j];
            if t.is("=") || t.is("[") {
                end = j;
                break;
            }
            if t.is("(") {
                // Function pointer parameter `void (*cb)(...)`: find identifier after `*`.
                if self.m[j].is_some_and(|c| c < range.end)
                    && self.toks.get(j + 1).is_some_and(|n| n.is("*"))
                    && let Some(id) = self.toks.get(j + 2).filter(|n| n.is_ident())
                {
                    return Some(id.text.clone());
                }
                j = skip_group(self.m, j, range.end);
                continue;
            }
            j += 1;
        }
        // Scan backwards in `range.start..end` for the last non-keyword identifier.
        (range.start..end).rev().find_map(|k| {
            let t = &self.toks[k];
            (t.is_ident() && !is_keyword(&t.text)).then(|| t.text.clone())
        })
    }

    fn collect_locals(
        &self,
        start: usize,
        end: usize,
        names: &mut BTreeMap<String, String>,
        counters: &mut Counters,
    ) {
        let mut i = start;
        while i < end {
            let tok = &self.toks[i];
            // `for (Type var = ...; ...)`
            if tok.is_word("for")
                && self.toks.get(i + 1).is_some_and(|t| t.is("("))
                && let Some(close) = self.m[i + 1].filter(|&c| c < end)
            {
                let init_end = (i + 2..close)
                    .find(|&k| self.toks[k].is(";"))
                    .unwrap_or(close);
                if self.looks_like_c_decl(i + 2, init_end)
                    && let Some(id) = self.extract_decl_ident(i + 2..init_end)
                {
                    names.entry(id).or_insert_with(|| counters.local());
                }
                i = close + 1;
                continue;
            }
            // Statement-level declaration: `<type...> [*] name [= ...];`
            if (i == start
                || self.toks[i - 1].is(";")
                || self.toks[i - 1].is("{")
                || self.toks[i - 1].is("}"))
                && !CONTROL_WORDS.contains(&tok.text.as_str())
            {
                let mut stmt_end = i;
                while stmt_end < end && !self.toks[stmt_end].is(";") && !self.toks[stmt_end].is("{") && !self.toks[stmt_end].is("}") {
                    if self.toks[stmt_end].is("(") || self.toks[stmt_end].is("[") {
                        stmt_end = skip_group(self.m, stmt_end, end);
                    } else {
                        stmt_end += 1;
                    }
                }
                if stmt_end < end && self.toks[stmt_end].is(";") && self.looks_like_c_decl(i, stmt_end) {
                    if let Some(id) = self.extract_decl_ident(i..stmt_end) {
                        names.entry(id).or_insert_with(|| counters.local());
                    }
                    i = stmt_end + 1;
                    continue;
                }
            }
            i += 1;
        }
    }

    fn looks_like_c_decl(&self, start: usize, end: usize) -> bool {
        if start + 1 >= end {
            return false;
        }
        let first = &self.toks[start];
        if !first.is_ident() || CONTROL_WORDS.contains(&first.text.as_str()) {
            return false;
        }
        // Must have at least two identifiers (type + var) before `=` or `[` or `;`,
        // without an assignment/call/operator before the variable name.
        let mut ident_count = 0usize;
        let mut j = start;
        while j < end {
            let t = &self.toks[j];
            if t.is("=") || t.is("[") || t.is(",") {
                break;
            }
            if t.is("(") || t.is(".") || t.is("->") || t.is("+=") || t.is("-=") || t.is("|=") || t.is("&=") || t.is("^=") {
                return false;
            }
            if t.is_ident() {
                ident_count += 1;
            }
            j += 1;
        }
        ident_count >= 2
    }

    fn extract_types_and_schemas(
        &self,
    ) -> (Vec<TypeDecl>, Vec<TypeShape>, Vec<CStructSchema>, Vec<CEnumSchema>) {
        let mut decls = Vec::new();
        let mut shapes = Vec::new();
        let mut structs = Vec::new();
        let mut enums = Vec::new();
        self.scan_types_in(0, self.toks.len(), &mut decls, &mut shapes, &mut structs, &mut enums);
        (decls, shapes, structs, enums)
    }

    fn scan_types_in(
        &self,
        start: usize,
        end: usize,
        decls: &mut Vec<TypeDecl>,
        shapes: &mut Vec<TypeShape>,
        structs: &mut Vec<CStructSchema>,
        enums: &mut Vec<CEnumSchema>,
    ) {
        let mut i = start;
        while i < end {
            let tok = &self.toks[i];
            if tok.is_word("extern")
                && self.toks.get(i + 1).is_some_and(|t| t.kind == TokKind::Str)
                && self.toks.get(i + 2).is_some_and(|t| t.is("{"))
                && let Some(close) = self.m[i + 2].filter(|&c| c < end)
            {
                self.scan_types_in(i + 3, close, decls, shapes, structs, enums);
                i = close + 1;
                continue;
            }
            let is_typedef = tok.is_word("typedef");
            let kw_idx = if is_typedef { i + 1 } else { i };
            let Some(kw) = self.toks.get(kw_idx) else {
                break;
            };

            if kw.is_word("struct") || kw.is_word("enum") {
                let is_struct = kw.is_word("struct");
                let mut k = kw_idx + 1;
                let tag_name = if self.toks.get(k).is_some_and(|t| t.is_ident()) {
                    let t = self.toks[k].text.clone();
                    k += 1;
                    Some(t)
                } else {
                    None
                };
                if k < end && self.toks[k].is("{") && let Some(close) = self.m[k].filter(|&c| c < end) {
                    let name = if is_typedef
                        && self.toks.get(close + 1).is_some_and(|t| t.is_ident())
                    {
                        self.toks[close + 1].text.clone()
                    } else if let Some(tag) = tag_name {
                        tag
                    } else {
                        i = close + 1;
                        continue;
                    };
                    let line = kw.line;
                    if is_struct {
                        let fields = self.parse_struct_fields(k + 1, close);
                        decls.push(TypeDecl {
                            name: name.clone(),
                            kind: TypeDeclKind::Struct,
                            line,
                        });
                        if !fields.is_empty() {
                            let mut sorted: Vec<String> = fields
                                .iter()
                                .map(|f| format!("{}:{}", f.name, f.type_tokens.join(" ")))
                                .collect();
                            sorted.sort();
                            let sig = format!("struct{{{}}}", sorted.join(","));
                            shapes.push(TypeShape {
                                kind: TypeDeclKind::Struct,
                                name: name.clone(),
                                line,
                                is_test: false,
                                member_count: fields.len(),
                                serde_attrs: Vec::new(),
                                shape_blake3: blake3::hash(sig.as_bytes()).to_hex().to_string(),
                                canonical_signature: sig,
                            });
                            structs.push(CStructSchema { name, line, fields });
                        }
                    } else {
                        let variants = self.parse_enum_variants(k + 1, close);
                        decls.push(TypeDecl {
                            name: name.clone(),
                            kind: TypeDeclKind::Enum,
                            line,
                        });
                        if !variants.is_empty() {
                            let mut sorted = variants.clone();
                            sorted.sort();
                            let sig = format!("enum{{{}}}", sorted.join(","));
                            shapes.push(TypeShape {
                                kind: TypeDeclKind::Enum,
                                name: name.clone(),
                                line,
                                is_test: false,
                                member_count: variants.len(),
                                serde_attrs: Vec::new(),
                                shape_blake3: blake3::hash(sig.as_bytes()).to_hex().to_string(),
                                canonical_signature: sig,
                            });
                            enums.push(CEnumSchema { name, line, variants });
                        }
                    }
                    i = close + 1;
                    continue;
                }
            }
            if is_opener(tok) {
                i = skip_group(self.m, i, end);
                continue;
            }
            i += 1;
        }
    }

    fn parse_struct_fields(&self, start: usize, end: usize) -> Vec<CFieldRaw> {
        let mut fields = Vec::new();
        for seg in split_top_level(self.toks, self.m, start, end, ";") {
            if seg.is_empty() {
                continue;
            }
            // Function pointer field: `Ret (*name)(args...)`
            if let Some(open_p) = (seg.start..seg.end).find(|&k| {
                self.toks[k].is("(")
                    && self.toks.get(k + 1).is_some_and(|n| n.is("*"))
                    && self.toks.get(k + 2).is_some_and(|n| n.is_ident())
            }) {
                let name = self.toks[open_p + 2].text.clone();
                fields.push(CFieldRaw {
                    name,
                    type_tokens: vec!["fn_ptr".to_owned()],
                    is_pointer: true,
                    is_array: false,
                    is_fn_ptr: true,
                });
                continue;
            }
            // Regular field: `<qualifiers/type...> [*...] name [[N]]`
            let mut arr_pos = seg.end;
            let mut is_array = false;
            for k in seg.start..seg.end {
                if self.toks[k].is("[") {
                    arr_pos = k;
                    is_array = true;
                    break;
                }
            }
            let Some(name_idx) = (seg.start..arr_pos).rev().find(|&k| self.toks[k].is_ident()) else {
                continue;
            };
            let name = self.toks[name_idx].text.clone();
            let mut is_pointer = false;
            let mut type_tokens = Vec::new();
            for k in seg.start..name_idx {
                let t = &self.toks[k];
                if t.is("*") {
                    is_pointer = true;
                } else if t.is_ident()
                    && !matches!(t.text.as_str(), "const" | "volatile" | "restrict" | "struct" | "enum")
                {
                    type_tokens.push(t.text.clone());
                } else if is_closer(t) {
                    continue;
                }
            }
            if !type_tokens.is_empty() {
                fields.push(CFieldRaw {
                    name,
                    type_tokens,
                    is_pointer,
                    is_array,
                    is_fn_ptr: false,
                });
            }
        }
        fields
    }

    fn parse_enum_variants(&self, start: usize, end: usize) -> Vec<String> {
        let mut variants = Vec::new();
        for seg in split_top_level(self.toks, self.m, start, end, ",") {
            if let Some(first) = self.toks.get(seg.start).filter(|t| t.is_ident()) {
                variants.push(first.text.clone());
            }
        }
        variants
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn c_extracts_typedef_structs_enums_and_alpha_normalized_fns() {
        let src = r#"
#ifndef DEMO_H
#define DEMO_H
#ifdef __cplusplus
extern "C" {
#endif

typedef enum {
    DEMO_OK = 0,
    DEMO_ERR_BAD = 1
} demo_err_t;

typedef struct {
    uint32_t version;
    uint32_t flags;
    uint8_t  spec_id[32];
    bool     verified;
} demo_header_t;

static inline uint32_t sum_a(const uint8_t *buf, size_t len) {
    uint32_t acc = 0;
    for (size_t i = 0; i < len; ++i) {
        acc += buf[i];
    }
    return acc;
}

static inline uint32_t sum_b(const uint8_t *data, size_t n) {
    uint32_t total = 0;
    for (size_t k = 0; k < n; ++k) {
        total += data[k];
    }
    return total;
}

#ifdef __cplusplus
}
#endif
#endif
"#;
        let ext = extract_c(src, 1, usize::MAX);
        assert_eq!(ext.units.len(), 2);
        assert_eq!(ext.units[0].strict_blake3, ext.units[1].strict_blake3);
        let (structs, enums) = extract_c_raw_schemas(src);
        assert_eq!(structs.len(), 1);
        assert_eq!(structs[0].name, "demo_header_t");
        assert_eq!(structs[0].fields.len(), 4);
        assert_eq!(enums.len(), 1);
        assert_eq!(enums[0].name, "demo_err_t");
        assert_eq!(enums[0].variants.len(), 2);

        let blocks = extract_c_sub_blocks(src, 4);
        assert_eq!(blocks.len(), 2);
        assert!(blocks[0].symbol_name.starts_with("sum_a#for@"));
    }
}
