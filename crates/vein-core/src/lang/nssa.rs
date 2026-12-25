//! Pure, zero-I/O Noble SSA (`.nssa`) frontend.
//!
//! Total over arbitrary input (never panics or returns `None`), supporting:
//! - `@type Name = Base [where ...]` refinement aliases (type shapes + local alias resolution),
//! - `@struct Name { field: Type [where ...], @inv ... }` POD record schemas,
//! - `@pre` / `@post` function specifications (emitting `<fn>#spec` and `<fn>#body` split
//!   blocks when annotations are present, mirroring Verus/Lean proof-vs-spec splitting),
//! - `fn name(...) [-> Ret] { ... }` alpha-normalized SSA functions (`%param` -> `$pN`,
//!   `%local` -> `$lN`, recursive calls -> `$SELF_FN`, `call_sw @alias#<hash>` normalized
//!   by `<hash>` so Merkle v2 `SwImportId` calls match across human alias renames),
//! - `--blocks` sub-block extraction for `for` / `while` / `if` blocks AND `@inv` /
//!   `@decreases` loop-invariant templates (`<fn>#inv@L<start>-L<end>`) for VCGen retrieval.

use std::collections::BTreeMap;
use std::ops::Range;

use super::{
    Analysis, Counters, Cursor, EmitCtx, Role, SELF_FN, Tok, TokKind, UnitSpec, build_unit,
    emit_range, is_ident_continue, is_ident_start, last_line, lex_number, match_brackets,
    skip_group, split_top_level, total_lines,
};
use crate::normalize::{ExtractedUnit, FileExtraction, TypeDecl, TypeDeclKind, UnitKind};
use crate::types::TypeShape;

const KEYWORDS: &[&str] = &[
    "fn", "let", "mut", "const", "copy", "for", "in", "iter", "while", "loop", "if", "then",
    "else", "yield", "break", "continue", "ret", "return", "call", "call_sw", "select", "phi",
    "where", "forall", "self", "buf", "mem", "struct", "i8", "i16", "i32", "i64", "u8", "u16",
    "u32", "u64", "f32", "f64", "usize", "isize", "bool", "void", "true", "false",
    "readable_const", "writable_const", "readable_slice", "writable_slice", "readable_table",
    "arg_bound", "disjoint", "slice_eq", "preserved",
];

const OPS: &[&str] = &[
    "..", "->", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "+=", "-=", "*=", "/=",
];

fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

/// Raw `@struct` record extracted from an `.nssa` file for cross-language schema drift.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct NssaStructSchema {
    pub name: String,
    pub line: usize,
    pub fields: Vec<(String, String)>,
}

/// Extract `.nssa` functions, `#spec`/`#body` blocks, `@type`/`@struct` shapes, and
/// optional whole-file unit.
pub fn extract_nssa(
    source: &str,
    min_fn_tokens: usize,
    min_file_tokens: usize,
) -> FileExtraction {
    let toks = lex(source);
    let m = match_brackets(&toks);
    let nssa = Nssa { toks: &toks, m: &m };
    let mut units = Vec::new();
    let (type_decls, type_shapes, _) = nssa.extract_types_and_schemas();

    for f in nssa.find_functions() {
        let mut analysis = nssa.analyze_fn(&f);
        analysis.roles.insert(f.name_tok, Role::Replace(SELF_FN.to_owned()));
        let ctx = EmitCtx {
            toks: &toks,
            is_keyword,
            self_name: Some(&toks[f.name_tok].text),
        };
        let stream = emit_range(&ctx, f.full_range.clone(), &analysis);
        if stream.literal.len() >= min_fn_tokens {
            let start_line = toks[f.full_range.start].line;
            let spec = UnitSpec {
                kind: UnitKind::Function,
                name: f.name.clone(),
                start_line,
                end_line: last_line(&toks, f.full_range.clone(), start_line),
                is_test: false,
            };
            units.push(build_unit(spec, stream));
        }

        // Emit `#spec` and `#body` split blocks when `@pre`/`@post` annotations precede `fn`.
        if let Some(spec_range) = &f.spec_range {
            let spec_stream = emit_range(&ctx, spec_range.clone(), &analysis);
            if spec_stream.literal.len() >= min_fn_tokens.min(6) {
                let sl = toks[spec_range.start].line;
                units.push(build_unit(
                    UnitSpec {
                        kind: UnitKind::Block,
                        name: format!("{}#spec", f.name),
                        start_line: sl,
                        end_line: last_line(&toks, spec_range.clone(), sl),
                        is_test: false,
                    },
                    spec_stream,
                ));
            }
            let body_stream = emit_range(&ctx, f.body_range.clone(), &analysis);
            if body_stream.literal.len() >= min_fn_tokens {
                let bl = toks[f.body_range.start].line;
                units.push(build_unit(
                    UnitSpec {
                        kind: UnitKind::Block,
                        name: format!("{}#body", f.name),
                        start_line: bl,
                        end_line: last_line(&toks, f.body_range.clone(), bl),
                        is_test: false,
                    },
                    body_stream,
                ));
            }
        }
    }

    if !toks.is_empty() {
        let analysis = nssa.analyze_file();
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

/// Extract sub-function `.nssa` loop/branch blocks AND `@inv`/`@decreases` loop-invariant
/// templates (`<fn>#inv@L<start>-L<end>`, `<fn>#for@L...`, `<fn>#while@L...`, `<fn>#if@L...`).
pub fn extract_nssa_sub_blocks(source: &str, min_block_tokens: usize) -> Vec<ExtractedUnit> {
    let toks = lex(source);
    let m = match_brackets(&toks);
    let nssa = Nssa { toks: &toks, m: &m };
    let mut out = Vec::new();

    for f in nssa.find_functions() {
        let analysis = nssa.analyze_fn(&f);
        let ctx = EmitCtx {
            toks: &toks,
            is_keyword,
            self_name: Some(&toks[f.name_tok].text),
        };
        let body_start = f.body_range.start + 1;
        let body_end = f.body_range.end.saturating_sub(1);
        let mut i = body_start;
        while i < body_end {
            // Capture contiguous `@inv` / `@decreases` directives preceding a `for`/`while` loop.
            if toks[i].is_word("@inv") || toks[i].is_word("@decreases") {
                let inv_start = i;
                let mut k = i;
                while k < body_end
                    && (toks[k].is_word("@inv") || toks[k].is_word("@decreases"))
                {
                    let dir_line = toks[k].line;
                    k += 1;
                    while k < body_end && toks[k].line == dir_line {
                        k += 1;
                    }
                }
                // Include the loop header (`for %i in lo..hi`) up to its opening `{` in the
                // `#inv` template so similar loop shapes + invariants retrieve together!
                let mut inv_end = k;
                if k < body_end && (toks[k].is_word("for") || toks[k].is_word("while")) {
                    let mut h = k + 1;
                    while h < body_end && !toks[h].is("{") {
                        h += 1;
                    }
                    inv_end = h;
                }
                let mut stream = emit_range(&ctx, inv_start..inv_end, &analysis);
                if stream.literal.len() >= min_block_tokens.min(4) {
                    renumber_block_stream(&mut stream);
                    let sl = toks[inv_start].line;
                    out.push(build_unit(
                        UnitSpec {
                            kind: UnitKind::Block,
                            name: format!("{}#inv@L{sl}-L{}", f.name, last_line(&toks, inv_start..inv_end, sl)),
                            start_line: sl,
                            end_line: last_line(&toks, inv_start..inv_end, sl),
                            is_test: false,
                        },
                        stream,
                    ));
                }
                i = k;
                continue;
            }

            if toks[i].is_word("for") || toks[i].is_word("while") || toks[i].is_word("if") {
                let kind_lbl = toks[i].text.as_str();
                let mut h = i + 1;
                while h < body_end && !toks[h].is("{") {
                    h += 1;
                }
                if h < body_end && toks[h].is("{") {
                    let mut blk_end = skip_group(&m, h, body_end);
                    // Include `else { ... }` for `if` statements.
                    if kind_lbl == "if"
                        && blk_end < body_end
                        && toks[blk_end].is_word("else")
                        && toks.get(blk_end + 1).is_some_and(|t| t.is("{"))
                    {
                        blk_end = skip_group(&m, blk_end + 1, body_end);
                    }
                    let mut stream = emit_range(&ctx, i..blk_end, &analysis);
                    if stream.literal.len() >= min_block_tokens {
                        renumber_block_stream(&mut stream);
                        let sl = toks[i].line;
                        let el = last_line(&toks, i..blk_end, sl);
                        out.push(build_unit(
                            UnitSpec {
                                kind: UnitKind::Block,
                                name: format!("{}#{kind_lbl}@L{sl}-L{el}", f.name),
                                start_line: sl,
                                end_line: el,
                                is_test: false,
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

/// Renumber canonical SSA parameter/local bindings (`$pN`, `$lN`) to `$bN` by first
/// appearance inside a sub-block, so identical sub-blocks match regardless of how many
/// registers the enclosing function bound earlier.
fn renumber_block_stream(stream: &mut super::NormStream) {
    let mut renames: BTreeMap<String, String> = BTreeMap::new();
    for tok in &mut stream.strict {
        if is_canonical_binding(tok) {
            let next = renames.len();
            let mapped = renames
                .entry(tok.clone())
                .or_insert_with(|| format!("$b{next}"))
                .clone();
            *tok = mapped;
        }
    }
    for tok in &mut stream.literal {
        if is_canonical_binding(tok) {
            let next = renames.len();
            let mapped = renames
                .entry(tok.clone())
                .or_insert_with(|| format!("$b{next}"))
                .clone();
            *tok = mapped;
        }
    }
}

fn is_canonical_binding(token: &str) -> bool {
    token
        .strip_prefix("$p")
        .or_else(|| token.strip_prefix("$l"))
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// Extract `@struct` schemas and resolved `@type` aliases from `.nssa` source.
pub(crate) fn extract_nssa_raw_schemas(source: &str) -> (Vec<NssaStructSchema>, BTreeMap<String, String>) {
    let toks = lex(source);
    let m = match_brackets(&toks);
    let nssa = Nssa { toks: &toks, m: &m };
    let (_, _, schemas) = nssa.extract_types_and_schemas();
    let aliases = nssa.extract_type_aliases();
    (schemas, aliases)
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
            '"' => {
                let start = cur.pos();
                cur.bump();
                while let Some(ch) = cur.peek() {
                    if ch == '\\' {
                        cur.bump_n(2);
                    } else if ch == '"' {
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
            // SSA register `%name`
            '%' if cur.peek_at(1).is_some_and(is_ident_continue) => {
                let start = cur.pos();
                cur.bump();
                cur.take_while(is_ident_continue);
                toks.push(Tok::new(TokKind::Ident, cur.slice(start, cur.pos()), line, line));
            }
            // Directive `@pre`/`@post`/`@inv`/`@decreases`/`@type`/`@struct` or `call_sw @alias#hash`
            '@' if cur.peek_at(1).is_some_and(|ch| is_ident_start(ch) || ch == '#') => {
                let start = cur.pos();
                cur.bump();
                cur.take_while(|ch| is_ident_continue(ch) || ch == '#');
                toks.push(Tok::new(TokKind::Ident, cur.slice(start, cur.pos()), line, line));
            }
            c if c.is_ascii_digit() => {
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
// Structure & Alpha Normalization
// ---------------------------------------------------------------------------

struct Nssa<'a> {
    toks: &'a [Tok],
    m: &'a [Option<usize>],
}

struct NssaFn {
    name: String,
    name_tok: usize,
    spec_range: Option<Range<usize>>,
    params_open: usize,
    params_close: usize,
    body_range: Range<usize>,
    full_range: Range<usize>,
}

impl Nssa<'_> {
    fn find_functions(&self) -> Vec<NssaFn> {
        let mut out = Vec::new();
        let mut i = 0usize;
        let mut pending_spec_start: Option<usize> = None;

        while i < self.toks.len() {
            let t = &self.toks[i];
            if t.is_word("@pre") || t.is_word("@post") {
                if pending_spec_start.is_none() {
                    pending_spec_start = Some(i);
                }
                let dir_line = t.line;
                i += 1;
                while i < self.toks.len() && self.toks[i].line == dir_line {
                    i += 1;
                }
                continue;
            }
            if t.is_word("@type") {
                pending_spec_start = None;
                let dir_line = t.line;
                i += 1;
                while i < self.toks.len() && self.toks[i].line == dir_line {
                    i += 1;
                }
                continue;
            }
            if t.is_word("@struct") {
                pending_spec_start = None;
                let mut k = i + 1;
                while k < self.toks.len() && !self.toks[k].is("{") {
                    k += 1;
                }
                i = if k < self.toks.len() {
                    skip_group(self.m, k, self.toks.len())
                } else {
                    k
                };
                continue;
            }
            if t.is_word("fn")
                && let Some(name_tok) = self.toks.get(i + 1).filter(|n| n.is_ident())
                && self.toks.get(i + 2).is_some_and(|p| p.is("("))
                && let Some(params_close) = self.m[i + 2]
            {
                let mut k = params_close + 1;
                while k < self.toks.len()
                    && !self.toks[k].is("{")
                    && !self.toks[k].is(";")
                    && !self.toks[k].is_word("fn")
                {
                    k += 1;
                }
                if k < self.toks.len() && self.toks[k].is("{") {
                    let body_end = skip_group(self.m, k, self.toks.len());
                    let spec_range = pending_spec_start.take().map(|s| s..i);
                    let full_start = spec_range.as_ref().map_or(i, |r| r.start);
                    out.push(NssaFn {
                        name: name_tok.text.clone(),
                        name_tok: i + 1,
                        spec_range,
                        params_open: i + 2,
                        params_close,
                        body_range: k..body_end,
                        full_range: full_start..body_end,
                    });
                    i = body_end;
                    continue;
                }
            }
            pending_spec_start = None;
            i += 1;
        }
        out
    }

    fn analyze_fn(&self, f: &NssaFn) -> Analysis {
        let mut analysis = Analysis::default();
        let mut counters = Counters::default();
        let mut names: BTreeMap<String, String> = BTreeMap::new();

        // Bind function parameters (`%param` or `param: Type`) in declaration order.
        for seg in split_top_level(self.toks, self.m, f.params_open + 1, f.params_close, ",") {
            let mut bound_sigil = false;
            for idx in seg.clone() {
                let text = &self.toks[idx].text;
                if text.starts_with('%') {
                    names.entry(text.clone()).or_insert_with(|| counters.param());
                    bound_sigil = true;
                }
            }
            if !bound_sigil
                && let Some(colon) = (seg.start..seg.end).find(|&k| self.toks[k].is(":"))
                && colon > seg.start
            {
                let param_tok = &self.toks[colon - 1];
                let after_dot = colon >= 2 && self.toks[colon - 2].is(".");
                if param_tok.is_ident() && !after_dot && !is_keyword(&param_tok.text) {
                    names
                        .entry(param_tok.text.clone())
                        .or_insert_with(|| counters.param());
                }
            }
        }

        // Bind SSA locals (`%v = ...`, `%v: Type = ...`, `let mut %v = ...`, `for %i in ...`)
        // and normalize `call_sw @alias#hash`.
        let mut i = f.body_range.start;
        while i < f.body_range.end {
            let tok = &self.toks[i];
            if tok.is_word("for")
                && let Some(iter_tok) = self.toks.get(i + 1)
                && iter_tok.text.starts_with('%')
            {
                names
                    .entry(iter_tok.text.clone())
                    .or_insert_with(|| counters.local());
            }
            if tok.text.starts_with('%') && self.is_ssa_lhs_binding(i, f.body_range.end) {
                names
                    .entry(tok.text.clone())
                    .or_insert_with(|| counters.local());
            }
            // Merkle v2 `call_sw @human_alias#<hash>` -> `@#<hash>` (alias-independent!)
            if tok.text.starts_with('@')
                && let Some((_, hash)) = tok.text.split_once('#')
                && !hash.is_empty()
            {
                analysis.role(i, Role::Replace(format!("@#{hash}")));
            }
            i += 1;
        }

        // Also bind any `forall %j in ...` bound variables inside `@inv` / `@post`.
        for idx in f.full_range.clone() {
            if self.toks[idx].is_word("forall")
                && let Some(v) = self.toks.get(idx + 1)
                && v.text.starts_with('%')
            {
                names
                    .entry(v.text.clone())
                    .or_insert_with(|| counters.local());
            }
        }

        // Sweep any remaining `%reg` SSA registers in first-use order so block args,
        // tuple destructuring, or `@pre` registers are always alpha-normalized.
        for idx in f.full_range.clone() {
            let text = &self.toks[idx].text;
            if text.starts_with('%') {
                names.entry(text.clone()).or_insert_with(|| counters.local());
            }
        }

        analysis.push_scope(f.full_range.start, f.full_range.end, names);
        analysis
    }

    /// Whether `%reg` at `idx` sits on the LHS of an SSA assignment (`%x = ...`,
    /// `%x: i64 = ...`, or `%a, %b = ...`) on the same source line.
    fn is_ssa_lhs_binding(&self, idx: usize, limit: usize) -> bool {
        let Some(next) = self.toks.get(idx + 1) else {
            return false;
        };
        if next.is("=") {
            return true;
        }
        if next.is(":") {
            let line = self.toks[idx].line;
            let mut k = idx + 2;
            while k < limit && self.toks[k].line == line {
                if self.toks[k].is("=") {
                    return true;
                }
                if self.toks[k].is("{") || self.toks[k].is("}") {
                    return false;
                }
                k += 1;
            }
        }
        false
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

    fn extract_type_aliases(&self) -> BTreeMap<String, String> {
        let mut raw_aliases = BTreeMap::new();
        let mut i = 0usize;
        while i < self.toks.len() {
            if self.toks[i].is_word("@type")
                && let Some(name_tok) = self.toks.get(i + 1).filter(|t| t.is_ident())
                && self.toks.get(i + 2).is_some_and(|t| t.is("="))
                && let Some(base_tok) = self.toks.get(i + 3).filter(|t| t.is_ident())
            {
                raw_aliases.insert(name_tok.text.clone(), base_tok.text.clone());
            }
            i += 1;
        }
        // Resolve transitive chains (bounded to prevent cycles).
        let mut resolved = BTreeMap::new();
        for (name, base) in &raw_aliases {
            let mut cur = base.as_str();
            for _ in 0..16 {
                match raw_aliases.get(cur) {
                    Some(next) if next != cur => cur = next.as_str(),
                    _ => break,
                }
            }
            resolved.insert(name.clone(), cur.to_owned());
        }
        resolved
    }

    fn extract_types_and_schemas(&self) -> (Vec<TypeDecl>, Vec<TypeShape>, Vec<NssaStructSchema>) {
        let mut decls = Vec::new();
        let mut shapes = Vec::new();
        let mut schemas = Vec::new();
        let mut i = 0usize;

        while i < self.toks.len() {
            let tok = &self.toks[i];
            // `@type Name = Base [where ...]`
            if tok.is_word("@type")
                && let Some(name_tok) = self.toks.get(i + 1).filter(|t| t.is_ident())
                && self.toks.get(i + 2).is_some_and(|t| t.is("="))
            {
                let dir_line = tok.line;
                let mut end = i + 3;
                while end < self.toks.len() && self.toks[end].line == dir_line {
                    end += 1;
                }
                let rhs: String = self.toks[i + 3..end]
                    .iter()
                    .map(|t| t.text.as_str())
                    .collect::<Vec<_>>()
                    .join(" ");
                decls.push(TypeDecl {
                    name: name_tok.text.clone(),
                    kind: TypeDeclKind::Struct,
                    line: name_tok.line,
                });
                let sig = format!("nssa-type({rhs})");
                shapes.push(TypeShape {
                    kind: TypeDeclKind::Struct,
                    name: name_tok.text.clone(),
                    line: name_tok.line,
                    is_test: false,
                    member_count: 1,
                    serde_attrs: Vec::new(),
                    shape_blake3: blake3::hash(sig.as_bytes()).to_hex().to_string(),
                    canonical_signature: sig,
                });
                i = end;
                continue;
            }

            // `@struct Name { field: Type [where ...], @inv ... }`
            if tok.is_word("@struct")
                && let Some(name_tok) = self.toks.get(i + 1).filter(|t| t.is_ident())
                && self.toks.get(i + 2).is_some_and(|t| t.is("{"))
                && let Some(close) = self.m[i + 2]
            {
                let mut fields: Vec<(String, String)> = Vec::new();
                for seg in split_top_level(self.toks, self.m, i + 3, close, ",") {
                    if seg.is_empty() || self.toks[seg.start].text.starts_with('@') {
                        continue;
                    }
                    if let Some(colon) = (seg.start..seg.end).find(|&k| self.toks[k].is(":"))
                        && self.toks[seg.start].is_ident()
                    {
                        let fname = self.toks[seg.start].text.clone();
                        let mut ty_end = colon + 1;
                        while ty_end < seg.end && !self.toks[ty_end].is_word("where") {
                            ty_end += 1;
                        }
                        let ftype = self.toks[colon + 1..ty_end]
                            .iter()
                            .map(|t| t.text.as_str())
                            .collect::<Vec<_>>()
                            .join(" ");
                        if !ftype.is_empty() {
                            fields.push((fname, ftype));
                        }
                    }
                }
                decls.push(TypeDecl {
                    name: name_tok.text.clone(),
                    kind: TypeDeclKind::Struct,
                    line: name_tok.line,
                });
                if !fields.is_empty() {
                    let mut sorted_fields = fields.clone();
                    sorted_fields.sort();
                    let sig = format!(
                        "struct{{{}}}",
                        sorted_fields
                            .iter()
                            .map(|(k, v)| format!("{k}:{v}"))
                            .collect::<Vec<_>>()
                            .join(",")
                    );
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
                    schemas.push(NssaStructSchema {
                        name: name_tok.text.clone(),
                        line: name_tok.line,
                        fields,
                    });
                }
                i = close + 1;
                continue;
            }
            i += 1;
        }
        (decls, shapes, schemas)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nssa_alpha_normalizes_registers_and_call_sw_hashes() {
        let a = r#"
@pre writable_const 0 64
fn kernel_a(buf.u8 %dst, %len: i64) -> i64 {
  %c0 = const 0
  %res = call_sw @alias_alpha#deadbeef01234567(%dst, %len, %c0)
  ret %res
}
"#;
        let b = r#"
@pre writable_const 0 64
fn kernel_b(buf.u8 %out_buf, %n: i64) -> i64 {
  %zero = const 0
  %val = call_sw @totally_renamed_alias#deadbeef01234567(%out_buf, %n, %zero)
  ret %val
}
"#;
        let ea = extract_nssa(a, 1, usize::MAX);
        let eb = extract_nssa(b, 1, usize::MAX);
        let fa = ea.units.iter().find(|u| u.kind == UnitKind::Function).expect("fn a");
        let fb = eb.units.iter().find(|u| u.kind == UnitKind::Function).expect("fn b");
        assert_eq!(fa.strict_blake3, fb.strict_blake3);
        assert!(ea.units.iter().any(|u| u.symbol_name == "kernel_a#spec"));
        assert!(ea.units.iter().any(|u| u.symbol_name == "kernel_a#body"));
    }

    #[test]
    fn nssa_extracts_inv_and_loop_sub_blocks_and_struct_schemas() {
        let src = r#"
@type Port = u64 where 1 <= self && self <= 65535
@struct PacketHdr {
  src_port: Port,
  dst_port: Port,
  payload_len: u64 where 1 <= self && self <= 1500,
  @inv self.src_port != self.dst_port
}
fn fill_zero(buf.u8 %dst, %n: i64) -> i64 {
  %zero = const 0
  @inv %i <= %n
  @inv forall %j in 0..%i : mem.u8[%dst + %j] == 0
  @decreases %n - %i
  for %i in 0..%n {
    buf.store.u8 %dst, %i, %zero
  }
  ret %n
}
"#;
        let ext = extract_nssa(src, 1, usize::MAX);
        assert_eq!(ext.type_decls.len(), 2);
        let (schemas, aliases) = extract_nssa_raw_schemas(src);
        assert_eq!(aliases.get("Port").map(String::as_str), Some("u64"));
        assert_eq!(schemas.len(), 1);
        assert_eq!(schemas[0].name, "PacketHdr");
        assert_eq!(schemas[0].fields.len(), 3);

        let blocks = extract_nssa_sub_blocks(src, 4);
        assert!(blocks.iter().any(|b| b.symbol_name.starts_with("fill_zero#inv@")));
        assert!(blocks.iter().any(|b| b.symbol_name.starts_with("fill_zero#for@")));
    }

    #[test]
    fn noble_mem_fill_alpha_renaming_matches_across_repos_preserving_opcodes_and_pre() {
        use crate::{AnalysisConfig, Analyzer, CrossRepoPolicy, ExactMatchKind, SourceLanguage};

        let kernel_a = r#"
// Pilot mem_fill kernel with typed SSA registers and yield
@pre writable_slice %dst %len
@pre arg_bound %len 0 4096
fn mem_fill(%dst: buf.u8, %val: u8, %len: i64) -> i64 {
  %0: i64 = const 0
  %1: i64 = const 1
  for %i in %0..%len {
    buf.store.u8 %dst, %i, %val
  }
  %next: i64 = i64.add %len, %1
  if %next {
    yield %next
  }
  ret %next
}
"#;
        let kernel_b = r#"
// Renamed copy in another repository
@pre writable_slice %out_buf %count
@pre arg_bound %count 0 4096
fn zero_or_fill_buf(%out_buf: buf.u8, %byte: u8, %count: i64) -> i64 {
  %start: i64 = const 0
  %step: i64 = const 1
  for %idx in %start..%count {
    buf.store.u8 %out_buf, %idx, %byte
  }
  %total: i64 = i64.add %count, %step
  if %total {
    yield %total
  }
  ret %total
}
"#;
        let ea = extract_nssa(kernel_a, 1, usize::MAX);
        let eb = extract_nssa(kernel_b, 1, usize::MAX);
        let fa = ea
            .units
            .iter()
            .find(|u| u.kind == UnitKind::Function)
            .expect("mem_fill unit");
        let fb = eb
            .units
            .iter()
            .find(|u| u.kind == UnitKind::Function)
            .expect("zero_or_fill_buf unit");

        assert_eq!(fa.strict_tokens, fb.strict_tokens);
        assert_eq!(fa.strict_blake3, fb.strict_blake3);
        // Verify opcodes, types, and `@pre` structure are preserved verbatim while registers are normalized.
        assert!(fa.strict_tokens.iter().any(|t| t == "@pre"));
        assert!(fa.strict_tokens.iter().any(|t| t == "buf"));
        assert!(fa.strict_tokens.iter().any(|t| t == "store"));
        assert!(fa.strict_tokens.iter().any(|t| t == "i64"));
        assert!(fa.strict_tokens.iter().any(|t| t == "add"));
        assert!(fa.strict_tokens.iter().any(|t| t == "yield"));
        assert!(fa.strict_tokens.iter().any(|t| t == "$p0"));
        assert!(fa.strict_tokens.iter().any(|t| t == "$l0"));
        assert!(!fa.strict_tokens.iter().any(|t| t.starts_with('%')));

        // End-to-end Analyzer cross-repo exact match detection via SourceLanguage::Nssa (`--lang noble`).
        assert_eq!(SourceLanguage::parse_name("noble"), Some(SourceLanguage::Nssa));
        let mut analyzer = Analyzer::new(AnalysisConfig {
            cross_repo: CrossRepoPolicy::CrossRepoOnly,
            min_fn_tokens: 4,
            min_file_tokens: usize::MAX,
            ..Default::default()
        });
        analyzer.ingest_source_for_language(
            SourceLanguage::Nssa,
            "repo-alpha",
            "fixtures/pilot/mem_fill.nssa",
            kernel_a,
        );
        analyzer.ingest_source_for_language(
            SourceLanguage::Nssa,
            "repo-beta",
            "kernels/fill.nssa",
            kernel_b,
        );
        let report = analyzer.finish();
        assert!(
            report.matches.iter().any(|m| {
                m.exact_ast_match == ExactMatchKind::ExactNormalizedAst
                    && ((m.left.symbol == "mem_fill" && m.right.symbol == "zero_or_fill_buf")
                        || (m.left.symbol == "zero_or_fill_buf" && m.right.symbol == "mem_fill"))
            }),
            "expected exact cross-repo Noble match, got: {:?}",
            report.matches
        );
    }

    #[test]
    fn noble_plain_params_and_f64_ops_alpha_normalize() {
        let a = r#"
fn scale_a(input: f64, gain: f64) -> f64 {
  %0 = f64.mul input, gain
  ret %0
}
"#;
        let b = r#"
fn scale_b(x: f64, k: f64) -> f64 {
  %res = f64.mul x, k
  ret %res
}
"#;
        let ea = extract_nssa(a, 1, usize::MAX);
        let eb = extract_nssa(b, 1, usize::MAX);
        let fa = ea.units.iter().find(|u| u.kind == UnitKind::Function).expect("scale_a");
        let fb = eb.units.iter().find(|u| u.kind == UnitKind::Function).expect("scale_b");
        assert_eq!(fa.strict_tokens, fb.strict_tokens);
        assert_eq!(fa.strict_blake3, fb.strict_blake3);
        assert!(fa.strict_tokens.iter().any(|t| t == "f64"));
        assert!(fa.strict_tokens.iter().any(|t| t == "mul"));
    }
}
