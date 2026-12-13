//! Pure, zero-I/O Lean 4 frontend.
//!
//! A mode-stack lexer handles `--` line comments, nested `/- ... -/` (and `/--`, `/-!`)
//! block/doc comments, `"..."` multiline strings, `r#"..."#` raw strings, `s!"..."` /
//! `m!"..."` / `f!"..."` interpolated strings with nested `{ ... }` expressions, char
//! literals (`'a'`, `'\n'`) without breaking primed identifiers (`x'`, `h''`), guillemet
//! identifiers (`«foo bar»`), tuple projections (`.1`, `.2.1` kept verbatim, not parsed
//! as floats), and exact Lean 4 Unicode/ASCII synonyms (`λ`/`fun`, `→`/`->`, `←`/`<-`,
//! `↔`/`<->`, `≤`/`<=`, `≥`/`>=`, `≠`/`!=`, `∧`/`/\`, `∨`/`\/`, `∀`/`forall`,
//! `∃`/`exists`).
//!
//! Units: `def`, `theorem`/`lemma` (normalized to `theorem`), `abbrev`, `instance`,
//! `opaque` (with body), and `example`, qualified by enclosing `namespace` segments joined
//! with `::` (`Vermilion::Seq::push`). Leading `@[...]` attributes and modifiers
//! (`private`, `protected`, `noncomputable`, `partial`, ...) are stripped from the unit
//! stream so visibility/attribute changes do not mask clones; `private` sets
//! [`Visibility::Private`].
//!
//! Type shapes: `structure` -> [`TypeDeclKind::Struct`], `inductive`/`coinductive` ->
//! [`TypeDeclKind::Enum`], and `class` -> [`TypeDeclKind::Trait`], with generic type
//! parameters canonicalized to `$G0`, `$G1`, ... and self references to `$SELF`.
//!
//! Scope model: header parameters (`(x : T)`, `{x y : T}`, `⦃x : T⦄`, `[inst : C α]`,
//! bare params) become `$pN`; body binders (`let`/`have`, `fun`/`λ`, `forall`/`∀`,
//! `exists`/`∃`, `| pat =>` match/equation arms, `for x in`, and tactic binders `intro`,
//! `rintro`, `obtain`, `by_cases`, `rcases ... with`) become `$lN` in binding order.
//! Member names and tuple indices after `.`, constructors, keywords, and free names stay
//! verbatim; references to the unit's own name become `$SELF_FN`.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use super::{
    Analysis, Counters, Cursor, EmitCtx, NormStream, Role, SELF_FN, Tok, TokKind, UnitSpec,
    build_unit, emit_range, is_closer, is_ident_continue, is_ident_start, is_opener, last_line,
    lex_number, match_brackets, skip_group, split_top_level, total_lines,
};
use crate::normalize::{
    ExtractedUnit, FileExtraction, TypeDecl, TypeDeclKind, UnitKind, Visibility,
};
use crate::types::TypeShape;

/// Lean 4 keywords and built-in syntax words kept verbatim.
const KEYWORDS: &[&str] = &[
    "Prop",
    "Sort",
    "Type",
    "abbrev",
    "at",
    "attribute",
    "axiom",
    "bif",
    "break",
    "by",
    "by_cases",
    "calc",
    "cases",
    "catch",
    "class",
    "coinductive",
    "continue",
    "decreasing_by",
    "def",
    "deriving",
    "do",
    "elab",
    "elab_rules",
    "else",
    "end",
    "example",
    "exists",
    "export",
    "extends",
    "false",
    "finally",
    "for",
    "forall",
    "from",
    "fun",
    "generalizing",
    "have",
    "hiding",
    "if",
    "import",
    "in",
    "include",
    "induction",
    "inductive",
    "infix",
    "infixl",
    "infixr",
    "instance",
    "intro",
    "intros",
    "lemma",
    "let",
    "local",
    "macro",
    "macro_rules",
    "match",
    "meta",
    "mut",
    "mutual",
    "namespace",
    "nofun",
    "nomatch",
    "noncomputable",
    "nonrec",
    "notation",
    "obtain",
    "omit",
    "opaque",
    "open",
    "partial",
    "postfix",
    "prefix",
    "private",
    "protected",
    "public",
    "rcases",
    "renaming",
    "repeat",
    "return",
    "rintro",
    "scoped",
    "section",
    "set_option",
    "show",
    "sorry",
    "structure",
    "suffices",
    "syntax",
    "termination_by",
    "then",
    "theorem",
    "this",
    "true",
    "try",
    "universe",
    "universes",
    "unless",
    "unsafe",
    "using",
    "variable",
    "variables",
    "where",
    "while",
    "with",
];

fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

/// Modifiers that can precede a Lean 4 declaration keyword.
const MODIFIERS: &[&str] = &[
    "private",
    "protected",
    "public",
    "noncomputable",
    "partial",
    "unsafe",
    "nonrec",
    "scoped",
    "local",
    "meta",
    "irreducible",
];

/// Top-level command keywords that start a new command at column 0 (or `mutual` block column).
const COMMAND_STARTERS: &[&str] = &[
    "def",
    "theorem",
    "lemma",
    "abbrev",
    "structure",
    "class",
    "inductive",
    "coinductive",
    "instance",
    "opaque",
    "axiom",
    "example",
    "namespace",
    "section",
    "end",
    "mutual",
    "import",
    "open",
    "export",
    "variable",
    "variables",
    "universe",
    "universes",
    "set_option",
    "attribute",
    "initialize",
    "builtin_initialize",
    "syntax",
    "macro",
    "macro_rules",
    "elab",
    "elab_rules",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "declare_syntax_cat",
    "register_option",
    "register_simp_attr",
];

/// Lowercase Prelude constructors that must stay verbatim in patterns rather than being
/// alpha-renamed as pattern variables.
const PRELUDE_CTORS: &[&str] = &[
    "some", "none", "ok", "error", "inl", "inr", "nil", "cons", "zero", "succ", "mk", "unit",
    "true", "false", "tt", "ff",
];

/// Longest multi-character ASCII operators first.
const OPS: &[&str] = &[
    "<->", "<*>", "<$>", "<|>", ">>=", "<;>", ":=", "=>", "->", "<-", "<=", ">=", "!=", "==", "&&",
    "||", "++", "::", "..", "|>", "<|", "/\\", "\\/", ">>", "<<", "``",
];

/// Per-token layout metadata produced by [`lex`].
#[derive(Debug, Clone, Copy)]
struct Meta {
    /// 0-based column of the token's first character.
    col: usize,
    /// Whether this token is the first token on its source line.
    line_start: bool,
}

struct Lexed {
    toks: Vec<Tok>,
    meta: Vec<Meta>,
}

/// Raw field metadata of a Lean `structure` for cross-language schema-drift analysis.
#[derive(Debug, Clone)]
pub(crate) struct LeanStructField {
    pub name: String,
    pub type_tokens: Vec<String>,
    pub has_default: bool,
}

/// Raw record metadata of a Lean `structure` for cross-language schema-drift analysis.
#[derive(Debug, Clone)]
pub(crate) struct LeanStructRecord {
    pub name: String,
    pub line: usize,
    pub fields: Vec<LeanStructField>,
}

/// Extract raw `structure` field lists from Lean 4 `source` for [`crate::schema_drift`].
pub(crate) fn extract_lean_struct_records(source: &str) -> Vec<LeanStructRecord> {
    let lexed = lex(source);
    let m = match_brackets(&lexed.toks);
    let enclosing_close = compute_enclosing_close(&lexed.toks);
    let lean = Lean {
        toks: &lexed.toks,
        meta: &lexed.meta,
        m: &m,
        enclosing_close: &enclosing_close,
    };
    let parsed = lean.parse_commands();
    let mut out = Vec::new();
    for td in &parsed.type_cmds {
        if td.kind != TypeDeclKind::Struct || td.is_test {
            continue;
        }
        let body_start = lean.find_structure_body_start(td);
        let body_end = lean
            .find_deriving_clause(body_start, td.end)
            .unwrap_or(td.end);
        let fields = lean.parse_raw_structure_fields(body_start, body_end);
        if !fields.is_empty() {
            out.push(LeanStructRecord {
                name: td.name.clone(),
                line: td.line,
                fields,
            });
        }
    }
    out
}

/// Raw constructor metadata of a Lean `inductive` for cross-language ADT schema-drift analysis.
#[derive(Debug, Clone)]
pub(crate) struct LeanInductiveCtor {
    pub name: String,
    pub payloads: Vec<Vec<String>>,
}

/// Raw sum-type metadata of a Lean `inductive` for cross-language ADT schema-drift analysis.
#[derive(Debug, Clone)]
pub(crate) struct LeanInductiveRecord {
    pub name: String,
    pub line: usize,
    pub ctors: Vec<LeanInductiveCtor>,
}

/// Extract raw `inductive` constructor lists from Lean 4 `source` for [`crate::schema_drift`].
pub(crate) fn extract_lean_inductive_records(source: &str) -> Vec<LeanInductiveRecord> {
    let lexed = lex(source);
    let m = match_brackets(&lexed.toks);
    let enclosing_close = compute_enclosing_close(&lexed.toks);
    let lean = Lean {
        toks: &lexed.toks,
        meta: &lexed.meta,
        m: &m,
        enclosing_close: &enclosing_close,
    };
    let parsed = lean.parse_commands();
    let mut out = Vec::new();
    for td in &parsed.type_cmds {
        if td.kind != TypeDeclKind::Enum || td.is_test {
            continue;
        }
        let body_start = lean.find_inductive_body_start(td);
        let body_end = lean
            .find_deriving_clause(body_start, td.end)
            .unwrap_or(td.end);
        let ctors = lean.parse_raw_inductive_ctors(body_start, body_end);
        if !ctors.is_empty() {
            out.push(LeanInductiveRecord {
                name: td.name.clone(),
                line: td.line,
                ctors,
            });
        }
    }
    out
}

/// Raw signature metadata of a Lean `def` / `abbrev` for cross-language Verus `spec fn`
/// <-> Lean model drift detection.
#[derive(Debug, Clone)]
pub(crate) struct LeanFnRecord {
    pub name: String,
    pub line: usize,
    pub param_types: Vec<Vec<String>>,
    pub return_type: Vec<String>,
}

/// Extract typed `def` / `abbrev` signatures from Lean 4 `source` for [`crate::schema_drift`].
pub(crate) fn extract_lean_fn_records(source: &str) -> Vec<LeanFnRecord> {
    let lexed = lex(source);
    let m = match_brackets(&lexed.toks);
    let enclosing_close = compute_enclosing_close(&lexed.toks);
    let lean = Lean {
        toks: &lexed.toks,
        meta: &lexed.meta,
        m: &m,
        enclosing_close: &enclosing_close,
    };
    let parsed = lean.parse_commands();
    let mut out = Vec::new();
    for decl in &parsed.decls {
        if decl.is_test || decl.is_theorem || decl.is_tactic_decl {
            continue;
        }
        let kw = lean.toks[decl.kw_idx].text.as_str();
        if !matches!(kw, "def" | "abbrev") {
            continue;
        }
        let Some(leaf_name) = decl.name_parts.last() else {
            continue;
        };
        let header_end = lean
            .find_top_punct(decl.header_start, decl.end, ":=")
            .unwrap_or(decl.end);
        let mut param_types = Vec::new();
        let mut return_type = Vec::new();
        let mut k = decl.header_start;
        while k < header_end {
            if lean.is(k, ":") {
                return_type = lean.toks[k + 1..header_end]
                    .iter()
                    .map(|t| t.text.clone())
                    .collect();
                break;
            }
            if lean.is(k, "(") {
                let eg = lean.skip_any_group(k, header_end);
                let inner_end = eg.saturating_sub(1);
                if let Some(colon) = lean.find_top_punct(k + 1, inner_end, ":") {
                    let count = (k + 1..colon)
                        .filter(|&p| lean.toks[p].is_ident())
                        .count()
                        .max(1);
                    let ty: Vec<String> = lean.toks[colon + 1..inner_end]
                        .iter()
                        .map(|t| t.text.clone())
                        .collect();
                    if !ty.is_empty() {
                        for _ in 0..count {
                            param_types.push(ty.clone());
                        }
                    }
                }
                k = eg;
                continue;
            }
            if lean.is(k, "{") || lean.is(k, "[") || lean.is(k, "⦃") {
                k = lean.skip_any_group(k, header_end);
                continue;
            }
            k += 1;
        }
        if !param_types.is_empty() && !return_type.is_empty() {
            out.push(LeanFnRecord {
                name: leaf_name.clone(),
                line: lean.toks[decl.kw_idx].line,
                param_types,
                return_type,
            });
        }
    }
    out
}

/// Tokenize one Lean line for [`crate::diff_explain`]: `(is_literal, is_ident, text)`.
pub(crate) fn lex_lean_diff_tokens(line: &str) -> Vec<(bool, bool, String)> {
    lex(line)
        .toks
        .into_iter()
        .map(|t| {
            let is_lit = matches!(
                t.kind,
                TokKind::Str | TokKind::Int | TokKind::Float | TokKind::Bool
            );
            let is_ident = t.kind == TokKind::Ident;
            (is_lit, is_ident, t.text)
        })
        .collect()
}

/// Extract declaration units, `theorem`/`lemma` statement-vs-proof split units, `where`
/// local helpers, `structure`/`inductive`/`class` type shapes, and an optional whole-file
/// unit from Lean 4 `source`.
pub fn extract_lean(source: &str, min_fn_tokens: usize, min_file_tokens: usize) -> FileExtraction {
    let lexed = lex(source);
    let m = match_brackets(&lexed.toks);
    let enclosing_close = compute_enclosing_close(&lexed.toks);
    let lean = Lean {
        toks: &lexed.toks,
        meta: &lexed.meta,
        m: &m,
        enclosing_close: &enclosing_close,
    };

    let parsed = lean.parse_commands();
    let mut units = Vec::new();
    let mut type_decls = Vec::new();
    let mut type_shapes = Vec::new();

    for decl in &parsed.decls {
        lean.emit_decl_units(decl, min_fn_tokens, &mut units);
    }

    for td in &parsed.type_cmds {
        if let Some(shape) = lean.extract_type_shape(td) {
            type_decls.push(TypeDecl {
                kind: shape.kind,
                name: shape.name.clone(),
                line: shape.line,
            });
            type_shapes.push(shape);
        }
    }

    if !lean.toks.is_empty() && lean.toks.len() >= min_file_tokens {
        let mut analysis = Analysis::default();
        for skip in &parsed.header_skips {
            for i in skip.clone() {
                analysis.roles.insert(i, Role::Skip);
            }
        }
        for decl in &parsed.decls {
            let (sub, _) = lean.analyze_decl(decl);
            analysis.scopes.extend(sub.scopes);
            for (idx, role) in sub.roles {
                analysis.roles.entry(idx).or_insert(role);
            }
            if decl.is_lemma {
                analysis
                    .roles
                    .insert(decl.kw_idx, Role::Replace("theorem".to_owned()));
            }
        }
        let ctx = EmitCtx {
            toks: lean.toks,
            is_keyword,
            self_name: None,
        };
        let stream = emit_range(&ctx, 0..lean.toks.len(), &analysis);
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

    FileExtraction {
        units,
        type_decls,
        type_shapes,
    }
}

/// Extract inner Lean sub-proof and sub-function blocks (`·` tactic bullets, nested `by`,
/// `match`, `do`, and `if` blocks) of at least `min_block_tokens` normalized tokens as
/// [`UnitKind::Block`] units with bindings renumbered `$b0`, `$b1`, ... by first appearance.
pub fn extract_lean_sub_blocks(source: &str, min_block_tokens: usize) -> Vec<ExtractedUnit> {
    let lexed = lex(source);
    let m = match_brackets(&lexed.toks);
    let enclosing_close = compute_enclosing_close(&lexed.toks);
    let lean = Lean {
        toks: &lexed.toks,
        meta: &lexed.meta,
        m: &m,
        enclosing_close: &enclosing_close,
    };
    let parsed = lean.parse_commands();
    let mut blocks = Vec::new();
    for decl in &parsed.decls {
        lean.extract_decl_sub_blocks(decl, min_block_tokens, &mut blocks);
    }
    blocks
}

// ---------------------------------------------------------------------------
// Lexer
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy)]
enum Mode {
    Code {
        depth: usize,
    },
    InterpStr {
        seg_start: usize,
        seg_line: usize,
        seg_col: usize,
        seg_line_start: bool,
    },
}

enum Event {
    Token,
    OpenBrace,
    CloseBrace,
    InterpStr {
        seg_start: usize,
        seg_line: usize,
        seg_col: usize,
        seg_line_start: bool,
    },
    Eof,
}

enum StrStop {
    Interp,
    End,
}

struct LineTracker {
    line_start_pos: usize,
    last_tok_line: usize,
}

impl LineTracker {
    fn new() -> Self {
        Self {
            line_start_pos: 0,
            last_tok_line: 0,
        }
    }

    fn note_newline(&mut self, next_pos: usize) {
        self.line_start_pos = next_pos;
    }

    fn col_of(&self, pos: usize) -> usize {
        pos.saturating_sub(self.line_start_pos)
    }

    fn push(&mut self, toks: &mut Vec<Tok>, meta: &mut Vec<Meta>, tok: Tok, col: usize) {
        let line_start = tok.line != self.last_tok_line;
        self.last_tok_line = tok.line;
        toks.push(tok);
        meta.push(Meta { col, line_start });
    }
}

fn lex(source: &str) -> Lexed {
    let mut cur = Cursor::new(source);
    let mut toks = Vec::new();
    let mut meta = Vec::new();
    let mut tracker = LineTracker::new();
    let mut modes = vec![Mode::Code { depth: 0 }];

    while let Some(&mode) = modes.last() {
        match mode {
            Mode::InterpStr {
                seg_start,
                seg_line,
                seg_col,
                seg_line_start,
            } => {
                let stop = scan_interp_string(&mut cur, &mut tracker);
                let text = cur.slice(seg_start, cur.pos());
                if !text.is_empty() {
                    let tok = Tok::new(TokKind::Str, text, seg_line, cur.line());
                    if seg_line_start && seg_line != tracker.last_tok_line {
                        tracker.push(&mut toks, &mut meta, tok, seg_col);
                    } else {
                        tracker.last_tok_line = tok.line;
                        toks.push(tok);
                        meta.push(Meta {
                            col: seg_col,
                            line_start: false,
                        });
                    }
                }
                match stop {
                    StrStop::Interp => {
                        let line = cur.line();
                        let col = tracker.col_of(cur.pos());
                        cur.bump(); // consume `{`
                        tracker.push(
                            &mut toks,
                            &mut meta,
                            Tok::new(TokKind::Punct, "{", line, line),
                            col,
                        );
                        modes.push(Mode::Code { depth: 0 });
                    }
                    StrStop::End => {
                        modes.pop();
                    }
                }
            }
            Mode::Code { depth } => match lex_code(&mut cur, &mut tracker, &mut toks, &mut meta) {
                Event::Token => {}
                Event::OpenBrace => set_depth(&mut modes, depth + 1),
                Event::CloseBrace if depth == 0 && modes.len() > 1 => {
                    modes.pop();
                    if let Some(Mode::InterpStr {
                        seg_start,
                        seg_line,
                        seg_col,
                        seg_line_start,
                    }) = modes.last_mut()
                    {
                        *seg_start = cur.pos();
                        *seg_line = cur.line();
                        *seg_col = tracker.col_of(cur.pos());
                        *seg_line_start = false;
                    }
                }
                Event::CloseBrace => set_depth(&mut modes, depth.saturating_sub(1)),
                Event::InterpStr {
                    seg_start,
                    seg_line,
                    seg_col,
                    seg_line_start,
                } => modes.push(Mode::InterpStr {
                    seg_start,
                    seg_line,
                    seg_col,
                    seg_line_start,
                }),
                Event::Eof if modes.len() == 1 => break,
                Event::Eof => {
                    modes.pop();
                }
            },
        }
    }
    Lexed { toks, meta }
}

fn set_depth(modes: &mut [Mode], value: usize) {
    if let Some(Mode::Code { depth }) = modes.last_mut() {
        *depth = value;
    }
}

fn bump_tracking(cur: &mut Cursor, tracker: &mut LineTracker) -> Option<char> {
    let c = cur.bump()?;
    if c == '\n' {
        tracker.note_newline(cur.pos());
    }
    Some(c)
}

fn skip_trivia(cur: &mut Cursor, tracker: &mut LineTracker) {
    loop {
        match cur.peek() {
            None => return,
            Some(c) if c.is_whitespace() => {
                bump_tracking(cur, tracker);
            }
            Some('-') if cur.peek_at(1) == Some('-') => {
                while cur.peek().is_some_and(|c| c != '\n') {
                    cur.bump();
                }
            }
            Some('/') if cur.peek_at(1) == Some('-') => {
                cur.bump_n(2);
                let mut nesting = 1usize;
                while nesting > 0 && !cur.at_end() {
                    if cur.starts_with("/-") {
                        cur.bump_n(2);
                        nesting += 1;
                    } else if cur.starts_with("-/") {
                        cur.bump_n(2);
                        nesting -= 1;
                    } else {
                        bump_tracking(cur, tracker);
                    }
                }
            }
            Some(_) => return,
        }
    }
}

fn lex_code(
    cur: &mut Cursor,
    tracker: &mut LineTracker,
    toks: &mut Vec<Tok>,
    meta: &mut Vec<Meta>,
) -> Event {
    skip_trivia(cur, tracker);
    let Some(c) = cur.peek() else {
        return Event::Eof;
    };
    let start = cur.pos();
    let line = cur.line();
    let col = tracker.col_of(start);

    // Interpolated string literals: `s!"..."`, `m!"..."`, `f!"..."`.
    if matches!(c, 's' | 'm' | 'f') && cur.peek_at(1) == Some('!') && cur.peek_at(2) == Some('"') {
        let seg_line_start = line != tracker.last_tok_line;
        cur.bump_n(3);
        return Event::InterpStr {
            seg_start: start,
            seg_line: line,
            seg_col: col,
            seg_line_start,
        };
    }

    // Raw string literals: `r"..."`, `r#"..."#`, `r##"..."##`.
    if c == 'r'
        && let Some(hashes) = raw_string_hashes(cur)
    {
        cur.bump_n(1 + hashes + 1);
        scan_raw_string(cur, tracker, hashes);
        let text = cur.slice(start, cur.pos());
        tracker.push(
            toks,
            meta,
            Tok::new(TokKind::Str, text, line, cur.line()),
            col,
        );
        return Event::Token;
    }

    // Standard (possibly multiline) double-quoted string literal.
    if c == '"' {
        cur.bump();
        while let Some(d) = cur.peek() {
            if d == '\\' {
                bump_tracking(cur, tracker);
                bump_tracking(cur, tracker);
            } else if d == '"' {
                cur.bump();
                break;
            } else {
                bump_tracking(cur, tracker);
            }
        }
        let text = cur.slice(start, cur.pos());
        tracker.push(
            toks,
            meta,
            Tok::new(TokKind::Str, text, line, cur.line()),
            col,
        );
        return Event::Token;
    }

    // Character literal `'a'`, `'\n'`, `'\''`, etc. (without clobbering bare `'`).
    if c == '\''
        && let Some(len) = char_lit_len(cur)
    {
        cur.bump_n(len);
        let text = cur.slice(start, cur.pos());
        tracker.push(toks, meta, Tok::new(TokKind::Str, text, line, line), col);
        return Event::Token;
    }

    // Guillemet-escaped identifier `«foo bar»`.
    if c == '«' {
        cur.bump();
        while let Some(d) = bump_tracking(cur, tracker) {
            if d == '»' {
                break;
            }
        }
        let text = cur.slice(start, cur.pos());
        tracker.push(
            toks,
            meta,
            Tok::new(TokKind::Ident, text, line, cur.line()),
            col,
        );
        return Event::Token;
    }

    // Numbers (and tuple projections `.1`, `.2.1` kept verbatim as Ident after `.`).
    if c.is_ascii_digit() {
        let prev_is_dot = toks.last().is_some_and(|t| t.is("."));
        if prev_is_dot {
            let digits = cur.take_while(|d| d.is_ascii_digit());
            tracker.push(
                toks,
                meta,
                Tok::new(TokKind::Ident, digits, line, line),
                col,
            );
        } else {
            let (kind, text) = lex_number(cur);
            tracker.push(toks, meta, Tok::new(kind, text, line, line), col);
        }
        return Event::Token;
    }

    // Canonicalized single-char Unicode syntax synonyms.
    if let Some((kind, canonical)) = unicode_synonym(c) {
        cur.bump();
        tracker.push(toks, meta, Tok::new(kind, canonical, line, line), col);
        return Event::Token;
    }

    // Identifiers & keywords.
    if is_lean_ident_start(c) {
        cur.bump();
        while let Some(ch) = cur.peek() {
            if is_lean_ident_continue(ch, cur.peek_at(1)) {
                cur.bump();
            } else {
                break;
            }
        }
        let word = cur.slice(start, cur.pos());
        let kind = if word == "true" || word == "false" {
            TokKind::Bool
        } else {
            TokKind::Ident
        };
        tracker.push(toks, meta, Tok::new(kind, word, line, line), col);
        return Event::Token;
    }

    // Operators and punctuation.
    let text = match cur.eat_op(OPS) {
        Some(op) => op.to_owned(),
        None => {
            cur.bump();
            c.to_string()
        }
    };
    let event = match text.as_str() {
        "{" => Event::OpenBrace,
        "}" => Event::CloseBrace,
        _ => Event::Token,
    };
    tracker.push(toks, meta, Tok::new(TokKind::Punct, text, line, line), col);
    event
}

fn scan_interp_string(cur: &mut Cursor, tracker: &mut LineTracker) -> StrStop {
    while let Some(c) = cur.peek() {
        match c {
            '\\' => {
                bump_tracking(cur, tracker);
                bump_tracking(cur, tracker);
            }
            '"' => {
                cur.bump();
                return StrStop::End;
            }
            '{' => return StrStop::Interp,
            _ => {
                bump_tracking(cur, tracker);
            }
        }
    }
    StrStop::End
}

fn raw_string_hashes(cur: &Cursor) -> Option<usize> {
    let mut k = 1;
    while cur.peek_at(k) == Some('#') {
        k += 1;
    }
    (cur.peek_at(k) == Some('"')).then_some(k - 1)
}

fn scan_raw_string(cur: &mut Cursor, tracker: &mut LineTracker, hashes: usize) {
    while let Some(c) = cur.peek() {
        if c == '"' && (1..=hashes).all(|k| cur.peek_at(k) == Some('#')) {
            cur.bump_n(1 + hashes);
            return;
        }
        bump_tracking(cur, tracker);
    }
}

fn char_lit_len(cur: &Cursor) -> Option<usize> {
    let next = cur.peek_at(1)?;
    if next == '\'' || next == '\n' || next == '\r' {
        return None;
    }
    if next == '\\' {
        let esc = cur.peek_at(2)?;
        if esc == '\n' || esc == '\r' {
            return None;
        }
        if cur.peek_at(3) == Some('\'') {
            return Some(4);
        }
        // `\xHH` or `\uHHHH`
        for k in 4..=10 {
            match cur.peek_at(k) {
                Some('\'') => return Some(k + 1),
                Some('\n' | '\r') | None => return None,
                Some(_) => {}
            }
        }
        return None;
    }
    (cur.peek_at(2) == Some('\'')).then_some(3)
}

fn unicode_synonym(c: char) -> Option<(TokKind, &'static str)> {
    match c {
        'λ' => Some((TokKind::Ident, "fun")),
        '∀' => Some((TokKind::Ident, "forall")),
        '∃' => Some((TokKind::Ident, "exists")),
        '→' => Some((TokKind::Punct, "->")),
        '←' => Some((TokKind::Punct, "<-")),
        '↔' => Some((TokKind::Punct, "<->")),
        '≤' => Some((TokKind::Punct, "<=")),
        '≥' => Some((TokKind::Punct, ">=")),
        '≠' => Some((TokKind::Punct, "!=")),
        '∧' => Some((TokKind::Punct, "/\\")),
        '∨' => Some((TokKind::Punct, "\\/")),
        _ => None,
    }
}

fn is_lean_ident_start(c: char) -> bool {
    is_ident_start(c) && !matches!(c, 'λ' | '∀' | '∃' | 'Π' | 'Σ')
}

fn is_lean_ident_continue(c: char, next: Option<char>) -> bool {
    if c == '!' {
        return next != Some('=');
    }
    is_ident_continue(c)
        || matches!(
            c,
            '\'' | '?' | '₀'..='₉' | 'ₐ'..='ₜ' | 'ᵢ'..='ᵥ'
        )
}

// ---------------------------------------------------------------------------
// Command & declaration parsing
// ---------------------------------------------------------------------------

/// Precompute, in one O(n) pass, the nearest enclosing closing bracket after each token
/// index (or `toks.len()` when at top level), so scope-end queries are O(1).
fn compute_enclosing_close(toks: &[Tok]) -> Vec<usize> {
    let n = toks.len();
    let mut out = vec![n; n];
    // Stack of open token lists at each nesting level.
    let mut levels: Vec<Vec<usize>> = vec![Vec::new()];
    for (i, t) in toks.iter().enumerate() {
        let opens = is_opener(t) || t.is("⦃");
        let closes = is_closer(t) || t.is("⦄");
        if opens {
            if let Some(cur) = levels.last_mut() {
                cur.push(i);
            }
            levels.push(Vec::new());
        } else if closes {
            if levels.len() > 1
                && let Some(inner) = levels.pop()
            {
                for idx in inner {
                    out[idx] = i;
                }
            }
            if let Some(cur) = levels.last_mut() {
                cur.push(i);
            }
        } else if let Some(cur) = levels.last_mut() {
            cur.push(i);
        }
    }
    out
}

struct Lean<'a> {
    toks: &'a [Tok],
    meta: &'a [Meta],
    m: &'a [Option<usize>],
    enclosing_close: &'a [usize],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FrameKind {
    Namespace,
    Section,
    Mutual,
}

/// One binder group declared by a section/namespace/file `variable` command.
#[derive(Debug, Clone)]
struct SectionVar {
    group_range: Range<usize>,
    bound_names: Vec<String>,
    referenced_idents: BTreeSet<String>,
}

struct ScopeFrame {
    kind: FrameKind,
    segments: Vec<String>,
    col: usize,
    /// Indentation of commands inside a `mutual` block once observed.
    inner_col: Option<usize>,
    variables: Vec<SectionVar>,
}

struct Decl {
    kw_idx: usize,
    name_range: Option<Range<usize>>,
    name_parts: Vec<String>,
    header_start: usize,
    end: usize,
    symbol: String,
    visibility: Visibility,
    is_test: bool,
    is_lemma: bool,
    is_theorem: bool,
    is_tactic_decl: bool,
    section_vars: Vec<SectionVar>,
}

struct TypeCmd {
    kind: TypeDeclKind,
    name: String,
    name_end: usize,
    end: usize,
    line: usize,
    is_test: bool,
}

struct ParsedField {
    name: String,
    param_ranges: Vec<Range<usize>>,
    ty_range: Range<usize>,
    has_default: bool,
}

struct ParsedFile {
    decls: Vec<Decl>,
    type_cmds: Vec<TypeCmd>,
    header_skips: Vec<Range<usize>>,
}

impl<'a> Lean<'a> {
    fn tok(&self, i: usize) -> Option<&'a Tok> {
        self.toks.get(i)
    }

    fn is(&self, i: usize, punct: &str) -> bool {
        self.tok(i).is_some_and(|t| t.is(punct))
    }

    fn is_word(&self, i: usize, word: &str) -> bool {
        self.tok(i).is_some_and(|t| t.is_word(word))
    }

    fn is_open_any(&self, i: usize) -> bool {
        self.tok(i).is_some_and(|t| is_opener(t) || t.is("⦃"))
    }

    fn is_close_any(&self, i: usize) -> bool {
        self.tok(i).is_some_and(|t| is_closer(t) || t.is("⦄"))
    }

    fn skip_any_group(&self, i: usize, limit: usize) -> usize {
        if self.is(i, "⦃") {
            let mut depth = 0usize;
            let mut j = i;
            while j < limit {
                if self.is(j, "⦃") {
                    depth += 1;
                } else if self.is(j, "⦄") {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return j + 1;
                    }
                }
                j += 1;
            }
            return limit;
        }
        skip_group(self.m, i, limit)
    }

    fn bindable(&self, t: &Tok) -> bool {
        t.is_ident() && t.text != "_" && !is_keyword(&t.text)
    }

    fn is_command_start(&self, i: usize) -> bool {
        let Some(t) = self.tok(i) else {
            return false;
        };
        if t.is("@") && self.is(i + 1, "[") {
            return true;
        }
        if t.is("#") && self.tok(i + 1).is_some_and(Tok::is_ident) {
            return true;
        }
        if t.is_word("deriving") && self.is_word(i + 1, "instance") {
            return true;
        }
        t.is_ident()
            && (MODIFIERS.contains(&t.text.as_str()) || COMMAND_STARTERS.contains(&t.text.as_str()))
    }

    /// Parse dotted identifier starting at `i` (e.g. `Vermilion.Ir.Ty.render`).
    fn parse_dotted_name(&self, i: usize, limit: usize) -> Option<(Range<usize>, Vec<String>)> {
        let first = self
            .tok(i)
            .filter(|t| i < limit && t.is_ident() && !is_keyword(&t.text))?;
        let mut parts = vec![first.text.clone()];
        let mut j = i + 1;
        while j + 1 < limit
            && self.is(j, ".")
            && let Some(seg) = self.tok(j + 1).filter(|t| t.is_ident())
        {
            parts.push(seg.text.clone());
            j += 2;
        }
        Some((i..j, parts))
    }

    /// Skip optional universe level parameters `.{u, v}` starting at `i`.
    fn skip_universe_params(&self, i: usize, limit: usize) -> usize {
        if i + 1 < limit && self.is(i, ".") && self.is(i + 1, "{") {
            self.skip_any_group(i + 1, limit)
        } else {
            i
        }
    }

    /// Derive a readable symbol name for `elab` / `macro` / `macro_rules` / `elab_rules`
    /// declarations (e.g. `elab "vrml_usize_facts" : tactic => ...` -> `elab#vrml_usize_facts`).
    fn tactic_decl_symbol(
        &self,
        kw: &str,
        kw_idx: usize,
        header_end: usize,
        anon_counter: &mut usize,
    ) -> String {
        if matches!(kw, "elab" | "macro") {
            for k in kw_idx + 1..header_end {
                let t = &self.toks[k];
                if t.kind == TokKind::Str {
                    let clean: String = t
                        .text
                        .trim_matches('"')
                        .trim()
                        .chars()
                        .map(|c| {
                            if c.is_alphanumeric() || c == '_' {
                                c
                            } else {
                                '_'
                            }
                        })
                        .collect();
                    let clean = clean.trim_matches('_');
                    if !clean.is_empty() {
                        return format!("{kw}#{clean}");
                    }
                }
            }
        }
        *anon_counter += 1;
        format!("{kw}#{}", *anon_counter)
    }

    fn parse_commands(&self) -> ParsedFile {
        let mut frames: Vec<ScopeFrame> = Vec::new();
        let mut file_vars: Vec<SectionVar> = Vec::new();
        let mut decls = Vec::new();
        let mut type_cmds = Vec::new();
        let mut header_skips = Vec::new();
        let mut anon_counter = 0usize;

        let len = self.toks.len();
        let mut i = 0usize;

        while i < len {
            let mutual_col = frames
                .iter()
                .rev()
                .find(|f| f.kind == FrameKind::Mutual)
                .map(|f| (f.col, f.inner_col));

            if !self.meta[i].line_start {
                i += 1;
                continue;
            }
            let col = self.meta[i].col;
            let allowed = match mutual_col {
                None => col == 0,
                Some((m_col, None)) => col >= m_col,
                Some((m_col, Some(ic))) => col <= ic || (col <= m_col && self.is_word(i, "end")),
            };
            if !allowed || !self.is_command_start(i) {
                i += 1;
                continue;
            }

            // Record the indentation of the first item inside `mutual`.
            if let Some(frame) = frames
                .iter_mut()
                .rev()
                .find(|f| f.kind == FrameKind::Mutual)
                && frame.inner_col.is_none()
                && !self.is_word(i, "end")
            {
                frame.inner_col = Some(col);
            }

            let cmd_start = i;
            let mut j = i;
            let mut is_private = false;

            // Consume leading `@[...]` attributes and declaration modifiers.
            while j < len {
                if self.is(j, "@") && self.is(j + 1, "[") {
                    j = self.skip_any_group(j + 1, len);
                    continue;
                }
                if let Some(t) = self.tok(j)
                    && t.is_ident()
                    && MODIFIERS.contains(&t.text.as_str())
                {
                    if t.text == "private" {
                        is_private = true;
                    }
                    j += 1;
                    continue;
                }
                break;
            }
            let kw_idx = j;
            let Some(kw_tok) = self.tok(kw_idx) else {
                break;
            };
            let kw = kw_tok.text.as_str();

            // Determine where this command ends (start of next top-level command).
            let cmd_end = self.find_command_end(kw_idx + 1, col, &frames);

            match kw {
                "namespace" => {
                    if let Some((_, segs)) = self.parse_dotted_name(kw_idx + 1, cmd_end) {
                        frames.push(ScopeFrame {
                            kind: FrameKind::Namespace,
                            segments: segs,
                            col,
                            inner_col: None,
                            variables: Vec::new(),
                        });
                    }
                }
                "section" => {
                    let segs = self
                        .parse_dotted_name(kw_idx + 1, cmd_end)
                        .map(|(_, s)| s)
                        .unwrap_or_default();
                    frames.push(ScopeFrame {
                        kind: FrameKind::Section,
                        segments: segs,
                        col,
                        inner_col: None,
                        variables: Vec::new(),
                    });
                }
                "mutual" => {
                    frames.push(ScopeFrame {
                        kind: FrameKind::Mutual,
                        segments: Vec::new(),
                        col,
                        inner_col: None,
                        variables: Vec::new(),
                    });
                    // Step just past `mutual` so commands inside the block are parsed.
                    i = kw_idx + 1;
                    continue;
                }
                "end" => {
                    let target = self.parse_dotted_name(kw_idx + 1, cmd_end).map(|(_, s)| s);
                    pop_frame(&mut frames, target.as_deref());
                }
                "variable" | "variables" => {
                    let parsed_vars = self.parse_variable_groups(kw_idx + 1, cmd_end);
                    if let Some(frame) = frames.last_mut() {
                        frame.variables.extend(parsed_vars);
                    } else {
                        file_vars.extend(parsed_vars);
                    }
                }
                "import" | "open" | "set_option" | "universe" | "universes" => {
                    header_skips.push(cmd_start..cmd_end);
                }
                "elab" | "macro" | "macro_rules" | "elab_rules" => {
                    let body_start = self
                        .find_top_punct(kw_idx + 1, cmd_end, "=>")
                        .map_or(kw_idx + 1, |arrow| (arrow + 1).min(cmd_end));
                    let leaf = self.tactic_decl_symbol(kw, kw_idx, body_start, &mut anon_counter);
                    let mut full_parts = current_namespace(&frames);
                    full_parts.push(leaf.clone());
                    let is_test = is_test_symbol(&full_parts);
                    let symbol = full_parts.join("::");
                    decls.push(Decl {
                        kw_idx,
                        name_range: None,
                        name_parts: vec![leaf],
                        header_start: body_start,
                        end: cmd_end,
                        symbol,
                        visibility: if is_private {
                            Visibility::Private
                        } else {
                            Visibility::Public
                        },
                        is_test,
                        is_lemma: false,
                        is_theorem: false,
                        is_tactic_decl: true,
                        section_vars: Vec::new(),
                    });
                }
                "def" | "theorem" | "lemma" | "abbrev" | "instance" | "opaque" | "example" => {
                    let is_opaque = kw == "opaque";
                    if is_opaque && !self.has_body_marker(kw_idx + 1, cmd_end) {
                        i = cmd_end;
                        continue;
                    }
                    let (name_range, name_parts, header_start) = if kw == "example" {
                        anon_counter += 1;
                        (None, vec![format!("example#{anon_counter}")], kw_idx + 1)
                    } else if kw == "instance" {
                        // `instance [attr] [name] ... : Class ...`
                        if let Some((nr, parts)) = self.parse_dotted_name(kw_idx + 1, cmd_end) {
                            let after = self.skip_universe_params(nr.end, cmd_end);
                            (Some(nr), parts, after)
                        } else {
                            anon_counter += 1;
                            let hint = self
                                .instance_target_hint(kw_idx + 1, cmd_end)
                                .unwrap_or_else(|| format!("instance#{anon_counter}"));
                            (None, vec![format!("{hint}#{anon_counter}")], kw_idx + 1)
                        }
                    } else if let Some((nr, parts)) = self.parse_dotted_name(kw_idx + 1, cmd_end) {
                        let after = self.skip_universe_params(nr.end, cmd_end);
                        (Some(nr), parts, after)
                    } else {
                        i = cmd_end;
                        continue;
                    };

                    let ns = current_namespace(&frames);
                    let mut full_parts = ns;
                    full_parts.extend(name_parts.iter().cloned());
                    let is_test = is_test_symbol(&full_parts);
                    let symbol = full_parts.join("::");
                    let mut section_vars = file_vars.clone();
                    for f in &frames {
                        section_vars.extend(f.variables.iter().cloned());
                    }
                    decls.push(Decl {
                        kw_idx,
                        name_range,
                        name_parts,
                        header_start,
                        end: cmd_end,
                        symbol,
                        visibility: if is_private {
                            Visibility::Private
                        } else {
                            Visibility::Public
                        },
                        is_test,
                        is_lemma: kw == "lemma",
                        is_theorem: kw == "theorem" || kw == "lemma",
                        is_tactic_decl: false,
                        section_vars,
                    });
                }
                "structure" | "class" | "inductive" | "coinductive" => {
                    let kind = match kw {
                        "structure" => TypeDeclKind::Struct,
                        "class" => TypeDeclKind::Trait,
                        _ => TypeDeclKind::Enum,
                    };
                    if let Some((nr, parts)) = self.parse_dotted_name(kw_idx + 1, cmd_end) {
                        let ns = current_namespace(&frames);
                        let mut full = ns;
                        full.extend(parts.iter().cloned());
                        let is_test = is_test_symbol(&full);
                        let name = parts.last().cloned().unwrap_or_default();
                        let name_end = self.skip_universe_params(nr.end, cmd_end);
                        type_cmds.push(TypeCmd {
                            kind,
                            name,
                            name_end,
                            end: cmd_end,
                            line: self.toks[nr.start].line,
                            is_test,
                        });
                    }
                }
                _ => {}
            }
            i = cmd_end;
        }

        ParsedFile {
            decls,
            type_cmds,
            header_skips,
        }
    }

    fn find_command_end(&self, start: usize, cmd_col: usize, frames: &[ScopeFrame]) -> usize {
        let len = self.toks.len();
        let mutual_col = frames
            .iter()
            .rev()
            .find(|f| f.kind == FrameKind::Mutual)
            .map(|f| f.col);
        let mut j = start;
        while j < len {
            if self.is_open_any(j) {
                j = self.skip_any_group(j, len);
                continue;
            }
            if self.meta[j].line_start {
                let col = self.meta[j].col;
                let ends_mutual = mutual_col.is_some_and(|mc| col <= mc && self.is_word(j, "end"));
                if ends_mutual || (col <= cmd_col && self.is_command_start(j)) {
                    return j;
                }
            }
            j += 1;
        }
        len
    }

    fn has_body_marker(&self, start: usize, end: usize) -> bool {
        let mut j = start;
        while j < end {
            if self.is_open_any(j) {
                j = self.skip_any_group(j, end);
                continue;
            }
            if self.is(j, ":=") || self.is_word(j, "where") || self.is(j, "|") {
                return true;
            }
            j += 1;
        }
        false
    }

    fn instance_target_hint(&self, start: usize, end: usize) -> Option<String> {
        let mut j = start;
        while j < end {
            if self.is_open_any(j) {
                j = self.skip_any_group(j, end);
                continue;
            }
            if self.is(j, ":") {
                let (_, parts) = self.parse_dotted_name(j + 1, end)?;
                return Some(format!("instance_{}", parts.join("_")));
            }
            if self.is(j, ":=") || self.is_word(j, "where") {
                return None;
            }
            j += 1;
        }
        None
    }

    fn mark_dotted_self_calls(
        &self,
        range: Range<usize>,
        parts: &[String],
        analysis: &mut Analysis,
    ) {
        let pattern_len = parts.len() * 2 - 1;
        if pattern_len > range.len() {
            return;
        }
        let mut j = range.start;
        while j + pattern_len <= range.end {
            let after_dot = j > 0 && self.is(j - 1, ".");
            if !after_dot && self.matches_dotted(j, parts) {
                analysis.role(j, Role::Replace(SELF_FN.to_owned()));
                for k in j + 1..j + pattern_len {
                    analysis.role(k, Role::Skip);
                }
                j += pattern_len;
                continue;
            }
            j += 1;
        }
    }

    fn matches_dotted(&self, start: usize, parts: &[String]) -> bool {
        for (idx, part) in parts.iter().enumerate() {
            let tok_i = start + idx * 2;
            if !self
                .tok(tok_i)
                .is_some_and(|t| t.is_ident() && t.text == *part)
            {
                return false;
            }
            if idx + 1 < parts.len() && !self.is(tok_i + 1, ".") {
                return false;
            }
        }
        true
    }

    // -----------------------------------------------------------------------
    // Declaration unit emission, stmt/proof split, `where` helpers & blocks
    // -----------------------------------------------------------------------

    fn parse_variable_groups(&self, start: usize, end: usize) -> Vec<SectionVar> {
        let mut out = Vec::new();
        let mut j = start;
        while j < end {
            let t = &self.toks[j];
            if t.is("(") || t.is("{") || t.is("⦃") || t.is("[") {
                let eg = self.skip_any_group(j, end);
                let inner_end = eg.saturating_sub(1);
                let mut bound_names = Vec::new();
                let mut referenced_idents = BTreeSet::new();
                if t.is("[") {
                    if let Some(colon) = self.find_top_punct(j + 1, inner_end, ":") {
                        for k in j + 1..colon {
                            if self.bindable(&self.toks[k]) {
                                bound_names.push(self.toks[k].text.clone());
                            }
                        }
                        self.collect_free_idents(colon + 1..inner_end, &mut referenced_idents);
                    } else {
                        self.collect_free_idents(j + 1..inner_end, &mut referenced_idents);
                    }
                } else {
                    let colon = self.find_top_punct(j + 1, inner_end, ":");
                    let limit = colon.unwrap_or(inner_end);
                    for k in j + 1..limit {
                        if self.bindable(&self.toks[k]) {
                            bound_names.push(self.toks[k].text.clone());
                        }
                    }
                    if let Some(c) = colon {
                        self.collect_free_idents(c + 1..inner_end, &mut referenced_idents);
                    }
                }
                out.push(SectionVar {
                    group_range: j..eg,
                    bound_names,
                    referenced_idents,
                });
                j = eg;
                continue;
            }
            j += 1;
        }
        out
    }

    fn collect_free_idents(&self, range: Range<usize>, out: &mut BTreeSet<String>) {
        for i in range {
            if let Some(t) = self.tok(i)
                && t.is_ident()
                && !is_keyword(&t.text)
                && !(i > 0 && self.is(i - 1, "."))
            {
                out.insert(t.text.clone());
            }
        }
    }

    fn select_active_section_vars(&self, decl: &Decl) -> Vec<SectionVar> {
        if decl.section_vars.is_empty() {
            return Vec::new();
        }
        let mut needed = BTreeSet::new();
        self.collect_free_idents(decl.header_start..decl.end, &mut needed);
        let mut chosen = vec![false; decl.section_vars.len()];
        loop {
            let mut changed = false;
            for (idx, sv) in decl.section_vars.iter().enumerate() {
                if chosen[idx] {
                    continue;
                }
                let matches_bound = sv.bound_names.iter().any(|n| needed.contains(n));
                // Anonymous instance binders like `[Inhabited α]` are included when any
                // type variable they mention is in `needed`.
                let matches_anon_inst = sv.bound_names.is_empty()
                    && sv
                        .referenced_idents
                        .iter()
                        .any(|id| is_greek_type_var(id) && needed.contains(id));
                if matches_bound || matches_anon_inst {
                    chosen[idx] = true;
                    for id in &sv.referenced_idents {
                        needed.insert(id.clone());
                    }
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        decl.section_vars
            .iter()
            .zip(chosen)
            .filter(|(_, keep)| *keep)
            .map(|(sv, _)| sv.clone())
            .collect()
    }

    fn emit_decl_units(&self, decl: &Decl, min_fn_tokens: usize, units: &mut Vec<ExtractedUnit>) {
        let range = decl.kw_idx..decl.end;
        let (mut analysis, active_vars) = self.analyze_decl(decl);
        if decl.is_lemma {
            analysis
                .roles
                .insert(decl.kw_idx, Role::Replace("theorem".to_owned()));
        }
        if let Some(name_range) = &decl.name_range {
            analysis
                .roles
                .insert(name_range.start, Role::Replace(SELF_FN.to_owned()));
            for k in name_range.start + 1..name_range.end {
                analysis.roles.insert(k, Role::Skip);
            }
        }
        if decl.name_parts.len() > 1 {
            self.mark_dotted_self_calls(
                decl.header_start..decl.end,
                &decl.name_parts,
                &mut analysis,
            );
        }
        let self_name = (decl.name_parts.len() == 1)
            .then(|| decl.name_parts[0].as_str())
            .filter(|n| !n.is_empty());
        let ctx = EmitCtx {
            toks: self.toks,
            is_keyword,
            self_name,
        };

        // Emit prepended section variable binders (normalized under the decl's scope)
        // so `variable (xs : Seq α); def f := ...` matches `def f (xs : Seq α) := ...`.
        let var_prefix = self.emit_section_var_prefix(&ctx, &active_vars, &analysis);
        let full_stream = if var_prefix.literal.is_empty() {
            emit_range(&ctx, range.clone(), &analysis)
        } else {
            let head_part = emit_range(&ctx, decl.kw_idx..decl.header_start, &analysis);
            let rest_part = emit_range(&ctx, decl.header_start..decl.end, &analysis);
            concat_streams(&[head_part, var_prefix.clone(), rest_part])
        };

        let start_line = self.toks[decl.kw_idx].line;
        let end_line = last_line(self.toks, range.clone(), start_line);
        if full_stream.literal.len() >= min_fn_tokens {
            let spec = UnitSpec {
                kind: UnitKind::Function,
                name: decl.symbol.clone(),
                start_line,
                end_line,
                is_test: decl.is_test,
            };
            let mut unit = build_unit(spec, full_stream);
            unit.visibility = decl.visibility;
            units.push(unit);
        }

        // For theorems/lemmas with a `:=` proof body, emit distinct statement & proof
        // units (`UnitKind::Block` so `filter_redundant_block_matches` suppresses them
        // whenever the enclosing full theorem already matches).
        if decl.is_theorem
            && let Some(assign_idx) = self.find_top_punct(decl.header_start, decl.end, ":=")
        {
            let stmt_part = emit_range(&ctx, decl.header_start..assign_idx, &analysis);
            let mut stmt_stream = NormStream {
                strict: vec!["$LEAN_STMT".to_owned()],
                literal: vec!["$LEAN_STMT".to_owned()],
            };
            append_stream(&mut stmt_stream, &var_prefix);
            append_stream(&mut stmt_stream, &stmt_part);
            if stmt_stream.literal.len() >= min_fn_tokens {
                let stmt_end_line = last_line(self.toks, decl.kw_idx..assign_idx, start_line);
                let spec = UnitSpec {
                    kind: UnitKind::Block,
                    name: format!("{}#statement", decl.symbol),
                    start_line,
                    end_line: stmt_end_line,
                    is_test: decl.is_test,
                };
                let mut u = build_unit(spec, stmt_stream);
                u.visibility = decl.visibility;
                units.push(u);
            }

            let proof_start = assign_idx + 1;
            if proof_start < decl.end {
                let raw_proof = emit_range(&ctx, proof_start..decl.end, &analysis);
                let proof_stream = prefix_and_renumber_block("$LEAN_PROOF", &raw_proof);
                if proof_stream.literal.len() >= min_fn_tokens {
                    let proof_start_line = self.toks[proof_start].line;
                    let proof_end_line =
                        last_line(self.toks, proof_start..decl.end, proof_start_line);
                    let spec = UnitSpec {
                        kind: UnitKind::Block,
                        name: format!("{}#proof", decl.symbol),
                        start_line: proof_start_line,
                        end_line: proof_end_line,
                        is_test: decl.is_test,
                    };
                    let mut u = build_unit(spec, proof_stream);
                    u.visibility = decl.visibility;
                    units.push(u);
                }
            }
        }

        // Extract local `where` helpers inside `def`/`theorem`/`abbrev` as child units.
        self.emit_where_helpers(decl, min_fn_tokens, units);
    }

    fn emit_section_var_prefix(
        &self,
        ctx: &EmitCtx<'_>,
        active_vars: &[SectionVar],
        analysis: &Analysis,
    ) -> NormStream {
        let mut out = NormStream::default();
        if active_vars.is_empty() {
            return out;
        }
        // Build a lightweight analysis applying the decl's param + auto-implicit scopes
        // across each section variable's token range.
        let mut prefix_analysis = Analysis::default();
        for s in &analysis.scopes {
            if s.start == 0 || !s.names.is_empty() {
                prefix_analysis.push_scope(0, self.toks.len(), s.names.clone());
            }
        }
        for sv in active_vars {
            let sub = emit_range(ctx, sv.group_range.clone(), &prefix_analysis);
            append_stream(&mut out, &sub);
        }
        out
    }

    fn emit_where_helpers(
        &self,
        decl: &Decl,
        min_fn_tokens: usize,
        units: &mut Vec<ExtractedUnit>,
    ) {
        let kw = self.toks[decl.kw_idx].text.as_str();
        if !matches!(kw, "def" | "theorem" | "lemma" | "abbrev") {
            return;
        }
        let Some(where_idx) = self.find_decl_where(decl) else {
            return;
        };
        let body_start = where_idx + 1;
        if body_start >= decl.end {
            return;
        }
        let helper_col = self.meta[body_start].col;
        let mut j = body_start;
        while j < decl.end {
            if !self.meta[j].line_start || self.meta[j].col != helper_col {
                j += 1;
                continue;
            }
            // Skip `termination_by` / `decreasing_by` clauses after `where`.
            if self.is_word(j, "termination_by") || self.is_word(j, "decreasing_by") {
                break;
            }
            let h_start = j;
            if self.is(j, "@") && self.is(j + 1, "[") {
                j = self.skip_any_group(j + 1, decl.end);
            }
            while j < decl.end
                && self.toks[j].is_ident()
                && MODIFIERS.contains(&self.toks[j].text.as_str())
            {
                j += 1;
            }
            let Some((nr, parts)) = self.parse_dotted_name(j, decl.end) else {
                j = h_start + 1;
                continue;
            };
            // Find end of this local helper (next line at `<= helper_col`).
            let mut h_end = nr.end;
            while h_end < decl.end {
                if self.is_open_any(h_end) {
                    h_end = self.skip_any_group(h_end, decl.end);
                    continue;
                }
                if h_end > nr.end
                    && self.meta[h_end].line_start
                    && self.meta[h_end].col <= helper_col
                    && !self.is(h_end, "|")
                {
                    break;
                }
                h_end += 1;
            }
            if !self.has_body_marker(nr.end, h_end) {
                j = h_end.max(h_start + 1);
                continue;
            }
            let helper_decl = Decl {
                kw_idx: nr.start,
                name_range: Some(nr.clone()),
                name_parts: parts.clone(),
                header_start: nr.end,
                end: h_end,
                symbol: format!("{}::{}", decl.symbol, parts.join("::")),
                visibility: Visibility::Private,
                is_test: decl.is_test,
                is_lemma: false,
                is_theorem: false,
                is_tactic_decl: false,
                section_vars: Vec::new(),
            };
            let (mut analysis, _) = self.analyze_decl(&helper_decl);
            analysis
                .roles
                .insert(nr.start, Role::Replace(SELF_FN.to_owned()));
            for k in nr.start + 1..nr.end {
                analysis.roles.insert(k, Role::Skip);
            }
            let self_name = (parts.len() == 1).then(|| parts[0].as_str());
            let ctx = EmitCtx {
                toks: self.toks,
                is_keyword,
                self_name,
            };
            let mut stream = NormStream {
                strict: vec!["def".to_owned()],
                literal: vec!["def".to_owned()],
            };
            let body_stream = emit_range(&ctx, nr.start..h_end, &analysis);
            append_stream(&mut stream, &body_stream);
            if stream.literal.len() >= min_fn_tokens {
                let start_line = self.toks[nr.start].line;
                let spec = UnitSpec {
                    kind: UnitKind::Function,
                    name: helper_decl.symbol,
                    start_line,
                    end_line: last_line(self.toks, nr.start..h_end, start_line),
                    is_test: decl.is_test,
                };
                let mut u = build_unit(spec, stream);
                u.visibility = Visibility::Private;
                units.push(u);
            }
            j = h_end.max(h_start + 1);
        }
    }

    fn find_decl_where(&self, decl: &Decl) -> Option<usize> {
        let mut seen_body = false;
        let mut j = decl.header_start;
        while j < decl.end {
            if self.is_open_any(j) {
                j = self.skip_any_group(j, decl.end);
                continue;
            }
            if self.is(j, ":=") || self.is(j, "|") {
                seen_body = true;
            } else if seen_body && self.is_word(j, "where") && self.meta[j].line_start {
                return Some(j);
            }
            j += 1;
        }
        None
    }

    fn extract_decl_sub_blocks(
        &self,
        decl: &Decl,
        min_block_tokens: usize,
        out: &mut Vec<ExtractedUnit>,
    ) {
        let (analysis, _) = self.analyze_decl(decl);
        let self_name = (decl.name_parts.len() == 1)
            .then(|| decl.name_parts[0].as_str())
            .filter(|n| !n.is_empty());
        let ctx = EmitCtx {
            toks: self.toks,
            is_keyword,
            self_name,
        };
        let body_start = self
            .find_top_punct(decl.header_start, decl.end, ":=")
            .map(|idx| idx + 1)
            .unwrap_or(decl.header_start);
        if body_start >= decl.end {
            return;
        }
        let body_start_line = self.toks[body_start].line;
        let decl_end_line = last_line(self.toks, body_start..decl.end, body_start_line);

        let mut i = body_start;
        while i < decl.end {
            let t = &self.toks[i];
            let (kind_tag, blk_end) = if t.is("·") && self.meta[i].line_start {
                let col = self.meta[i].col;
                let end = self.find_layout_block_end(i + 1, decl.end, col, true);
                ("bullet", end)
            } else if t.is_word("by") && i > body_start {
                let col = self.meta[i].col;
                let end = self.find_layout_block_end(i + 1, decl.end, col, false);
                ("by", end)
            } else if t.is_word("match") {
                let col = self.meta[i].col;
                let end = self.find_layout_block_end(i + 1, decl.end, col, false);
                ("match", end)
            } else if t.is_word("do") {
                let col = self.meta[i].col;
                let end = self.find_layout_block_end(i + 1, decl.end, col, false);
                ("do", end)
            } else if t.is_word("if") && !self.is(i.saturating_sub(1), ".") {
                let col = self.meta[i].col;
                let end = self.find_layout_block_end(i + 1, decl.end, col, false);
                ("if", end)
            } else {
                i += 1;
                continue;
            };
            if blk_end > i + 2 {
                let start_line = self.toks[i].line;
                let end_line = last_line(self.toks, i..blk_end, start_line);
                // Skip blocks spanning the entire declaration body (already covered by decl/#proof).
                if !(start_line == body_start_line && end_line == decl_end_line) {
                    let raw = emit_range(&ctx, i..blk_end, &analysis);
                    let renumbered = renumber_block_stream(&raw);
                    if renumbered.literal.len() >= min_block_tokens {
                        let spec = UnitSpec {
                            kind: UnitKind::Block,
                            name: format!(
                                "{}#{}@L{}-L{}",
                                decl.symbol, kind_tag, start_line, end_line
                            ),
                            start_line,
                            end_line,
                            is_test: decl.is_test,
                        };
                        let mut u = build_unit(spec, renumbered);
                        u.visibility = decl.visibility;
                        out.push(u);
                    }
                }
            }
            i += 1;
        }
    }

    fn find_layout_block_end(
        &self,
        start: usize,
        limit: usize,
        anchor_col: usize,
        is_bullet: bool,
    ) -> usize {
        let hard_limit = self.enclosing_block_end(start.saturating_sub(1), limit);
        let mut j = start;
        while j < hard_limit {
            if self.is_open_any(j) {
                j = self.skip_any_group(j, hard_limit);
                continue;
            }
            if self.meta[j].line_start {
                let col = self.meta[j].col;
                if is_bullet && col <= anchor_col {
                    return j;
                }
                if !is_bullet && col < anchor_col {
                    return j;
                }
            }
            j += 1;
        }
        hard_limit
    }

    // -----------------------------------------------------------------------
    // Scope & binder analysis
    // -----------------------------------------------------------------------

    fn analyze_decl(&self, decl: &Decl) -> (Analysis, Vec<SectionVar>) {
        let mut analysis = Analysis::default();
        let mut counters = Counters::default();

        // 0. Active section/namespace `variable` telescope bindings first.
        let active_vars = self.select_active_section_vars(decl);
        let mut param_names = BTreeMap::new();
        for sv in &active_vars {
            for name in &sv.bound_names {
                param_names
                    .entry(name.clone())
                    .or_insert_with(|| counters.param());
            }
        }

        // 1. Header parameters between `header_start` and return type `:` / `:=` / `where` / `|`
        //    (skipped for `elab`/`macro`/`macro_rules`/`elab_rules` whose body starts right after `=>`).
        let mut j = if decl.is_tactic_decl {
            decl.end
        } else {
            decl.header_start
        };
        while j < decl.end {
            let t = &self.toks[j];
            if t.is(":") || t.is(":=") || t.is("|") || t.is_word("where") {
                break;
            }
            if t.is("(") || t.is("{") || t.is("⦃") {
                let end_g = self.skip_any_group(j, decl.end);
                let inner_end = end_g.saturating_sub(1);
                self.collect_binder_group(
                    j + 1,
                    inner_end,
                    &mut param_names,
                    &mut counters,
                    true,
                    &mut analysis,
                );
                j = end_g;
                continue;
            }
            if t.is("[") {
                let end_g = self.skip_any_group(j, decl.end);
                let inner_end = end_g.saturating_sub(1);
                // `[inst : Class α]` binds `inst`; anonymous `[Inhabited α]` binds nothing.
                if let Some(colon) = self.find_top_punct(j + 1, inner_end, ":") {
                    for k in j + 1..colon {
                        if self.bindable(&self.toks[k]) {
                            insert_binding(
                                &self.toks[k].text,
                                k,
                                &mut param_names,
                                &mut counters,
                                true,
                                &mut analysis,
                            );
                        }
                    }
                }
                j = end_g;
                continue;
            }
            if self.bindable(t) && !self.is(j + 1, ".") {
                insert_binding(
                    &t.text,
                    j,
                    &mut param_names,
                    &mut counters,
                    true,
                    &mut analysis,
                );
            }
            j += 1;
        }

        // 1b. Auto-implicit Greek type variables (`α`, `β`, `γ`, ...) not explicitly bound.
        let mut auto_implicits = BTreeMap::new();
        let mut ty_idx = 0usize;
        for sv in &active_vars {
            for k in sv.group_range.clone() {
                self.record_auto_implicit(k, &param_names, &mut auto_implicits, &mut ty_idx);
            }
        }
        for k in decl.header_start..decl.end {
            self.record_auto_implicit(k, &param_names, &mut auto_implicits, &mut ty_idx);
        }
        if !auto_implicits.is_empty() {
            analysis.push_scope(decl.header_start, decl.end, auto_implicits);
        }
        analysis.push_scope(decl.header_start, decl.end, param_names);

        // 2. Walk the header types and full declaration body for local scopes and binders.
        self.scan_body(decl.header_start, decl.end, &mut counters, &mut analysis);
        (analysis, active_vars)
    }

    fn record_auto_implicit(
        &self,
        k: usize,
        explicit_params: &BTreeMap<String, String>,
        auto_implicits: &mut BTreeMap<String, String>,
        ty_idx: &mut usize,
    ) {
        if let Some(t) = self.tok(k)
            && t.is_ident()
            && is_greek_type_var(&t.text)
            && !(k > 0 && self.is(k - 1, "."))
            && !explicit_params.contains_key(&t.text)
            && !auto_implicits.contains_key(&t.text)
        {
            auto_implicits.insert(t.text.clone(), format!("$t{}", *ty_idx));
            *ty_idx += 1;
        }
    }

    fn collect_binder_group(
        &self,
        start: usize,
        end: usize,
        names: &mut BTreeMap<String, String>,
        counters: &mut Counters,
        is_param: bool,
        analysis: &mut Analysis,
    ) {
        let limit = self.find_top_punct(start, end, ":").unwrap_or(end);
        let mut k = start;
        while k < limit {
            if self.is_open_any(k) {
                k = self.skip_any_group(k, limit);
                continue;
            }
            if self.is(k, ":=") {
                break;
            }
            let t = &self.toks[k];
            if self.bindable(t) && !(k > start && self.is(k - 1, ".")) && !self.is(k + 1, ".") {
                insert_binding(&t.text, k, names, counters, is_param, analysis);
            }
            k += 1;
        }
    }

    fn find_top_punct(&self, start: usize, end: usize, punct: &str) -> Option<usize> {
        let mut k = start;
        while k < end {
            if self.is_open_any(k) {
                k = self.skip_any_group(k, end);
                continue;
            }
            if self.is_close_any(k) {
                return None;
            }
            if self.is(k, punct) {
                return Some(k);
            }
            k += 1;
        }
        None
    }

    fn scan_body(
        &self,
        start: usize,
        end: usize,
        counters: &mut Counters,
        analysis: &mut Analysis,
    ) {
        let mut i = start;
        while i < end {
            let t = &self.toks[i];
            let after_dot = i > 0 && self.is(i - 1, ".");
            if !after_dot && t.is_ident() {
                match t.text.as_str() {
                    "let" | "have" => {
                        self.handle_let_or_have(i, end, counters, analysis);
                    }
                    "fun" => {
                        self.handle_lambda(i, end, counters, analysis);
                    }
                    "forall" | "exists" => {
                        self.handle_quantifier(i, end, counters, analysis);
                    }
                    "for" => {
                        self.handle_for(i, end, counters, analysis);
                    }
                    "intro" | "intros" => {
                        self.handle_intro(i, end, counters, analysis);
                    }
                    "rintro" | "obtain" => {
                        self.handle_rintro_or_obtain(i, end, counters, analysis);
                    }
                    "by_cases" => {
                        self.handle_by_cases(i, end, counters, analysis);
                    }
                    "rcases" => {
                        self.handle_rcases(i, end, counters, analysis);
                    }
                    "if" if self.is_word(i + 1, "let") => {
                        self.handle_if_let(i + 1, end, counters, analysis);
                    }
                    "with" => {
                        self.mark_struct_update_fields(i, end, analysis);
                    }
                    _ => {}
                }
            } else if t.is("|") {
                self.handle_match_arm(i, end, counters, analysis);
            }
            i += 1;
        }
    }

    fn handle_if_let(
        &self,
        let_idx: usize,
        end: usize,
        counters: &mut Counters,
        analysis: &mut Analysis,
    ) {
        let Some(assign_idx) = self.scan_until_assign(let_idx + 1, end) else {
            return;
        };
        let mut then_idx = assign_idx + 1;
        while then_idx < end && !self.is_word(then_idx, "then") {
            if self.is_open_any(then_idx) {
                then_idx = self.skip_any_group(then_idx, end);
                continue;
            }
            if self.is_close_any(then_idx) {
                return;
            }
            then_idx += 1;
        }
        if then_idx >= end {
            return;
        }
        let mut names = BTreeMap::new();
        self.collect_pattern_vars(let_idx + 1, assign_idx, &mut names, counters, analysis);
        let scope_end = self.enclosing_block_end(then_idx, end);
        analysis.push_scope(then_idx + 1, scope_end, names);
    }

    /// In `{ s with field := val, other := val2 }`, keep struct field labels before `:=` verbatim.
    fn mark_struct_update_fields(&self, with_idx: usize, end: usize, analysis: &mut Analysis) {
        let brace_end = self.enclosing_block_end(with_idx, end);
        if brace_end >= end || !self.is(brace_end, "}") {
            return;
        }
        let mut k = with_idx + 1;
        while k + 1 < brace_end {
            if self.is_open_any(k) {
                k = self.skip_any_group(k, brace_end);
                continue;
            }
            if self.toks[k].is_ident() && self.is(k + 1, ":=") {
                analysis.role(k, Role::Verbatim);
            }
            k += 1;
        }
    }

    fn handle_let_or_have(
        &self,
        i: usize,
        end: usize,
        counters: &mut Counters,
        analysis: &mut Analysis,
    ) {
        let mut k = i + 1;
        if k < end && (self.is_word(k, "mut") || self.is_word(k, "rec")) {
            k += 1;
        }
        if k >= end || self.is(k, ":") || self.is(k, ":=") {
            // Anonymous `have : P := ...`
            return;
        }
        let mut names = BTreeMap::new();
        let bind_start = k;
        // Scan pattern/name up to `:`, `:=`, or `<-`.
        let assign_idx = self.scan_until_assign(k, end);
        let Some(assign_idx) = assign_idx else {
            return;
        };
        let pat_end = self
            .find_top_punct(bind_start, assign_idx, ":")
            .unwrap_or(assign_idx);
        // First token may be a pattern `(a, b)` / `⟨a, b⟩` / `some x` / `.ok x` / `Ctor x`
        // or a local definition `name params...`.
        if bind_start < pat_end {
            let head = &self.toks[bind_start];
            let head_is_ctor = self.is(bind_start, ".")
                || (head.is_ident()
                    && (PRELUDE_CTORS.contains(&head.text.as_str())
                        || head.text.chars().next().is_some_and(char::is_uppercase)));
            let is_pattern_let = head_is_ctor
                || !head.is_ident()
                || !self.bindable(head)
                || self.has_let_fallback_pipe(i, assign_idx + 1, end);
            if !is_pattern_let {
                // `let f x y := ...` or `let x := ...`: bind `f` in outer scope, params inside rhs.
                insert_binding(
                    &head.text, bind_start, &mut names, counters, false, analysis,
                );
                if bind_start + 1 < pat_end {
                    let mut fn_params = BTreeMap::new();
                    let mut p = bind_start + 1;
                    while p < pat_end {
                        if self.is(p, "(") || self.is(p, "{") || self.is(p, "⦃") {
                            let eg = self.skip_any_group(p, pat_end);
                            self.collect_binder_group(
                                p + 1,
                                eg.saturating_sub(1),
                                &mut fn_params,
                                counters,
                                false,
                                analysis,
                            );
                            p = eg;
                        } else if self.bindable(&self.toks[p]) {
                            insert_binding(
                                &self.toks[p].text,
                                p,
                                &mut fn_params,
                                counters,
                                false,
                                analysis,
                            );
                            p += 1;
                        } else {
                            p += 1;
                        }
                    }
                    let rhs_end = self.let_rhs_end(i, assign_idx + 1, end);
                    analysis.push_scope(bind_start + 1, rhs_end, fn_params);
                }
            } else {
                self.collect_pattern_vars(bind_start, pat_end, &mut names, counters, analysis);
            }
        }
        let is_rec = self.is_word(i + 1, "rec");
        let scope_start = if is_rec {
            assign_idx + 1
        } else {
            self.let_rhs_end(i, assign_idx + 1, end)
        };
        let scope_end = self.enclosing_block_end(i, end);
        analysis.push_scope(scope_start, scope_end, names);
    }

    /// Whether the RHS of `let pat := expr | fallback` contains a top-level `|` fallback
    /// branch before the `let` expression ends.
    fn has_let_fallback_pipe(&self, let_idx: usize, rhs_start: usize, end: usize) -> bool {
        let rhs_end = self.let_rhs_end(let_idx, rhs_start, end);
        let mut j = rhs_start;
        while j < rhs_end {
            if self.is_open_any(j) {
                j = self.skip_any_group(j, rhs_end);
                continue;
            }
            if self.is(j, "|") {
                return true;
            }
            j += 1;
        }
        false
    }

    fn scan_until_assign(&self, start: usize, end: usize) -> Option<usize> {
        let mut j = start;
        while j < end {
            if self.is_open_any(j) {
                j = self.skip_any_group(j, end);
                continue;
            }
            if self.is_close_any(j) || self.is(j, ";") || self.is(j, "=>") {
                return None;
            }
            if self.is(j, ":=") || self.is(j, "<-") {
                return Some(j);
            }
            j += 1;
        }
        None
    }

    /// Estimate where a `let`/`have` RHS ends so shadowing (`let x := x + 1`) resolves
    /// `x` in the RHS to the outer binding and in following lines to the new local.
    fn let_rhs_end(&self, let_idx: usize, rhs_start: usize, end: usize) -> usize {
        let let_col = self.meta[let_idx].col;
        let let_line = self.toks[let_idx].line;
        let mut j = rhs_start;
        while j < end {
            if self.is_open_any(j) {
                j = self.skip_any_group(j, end);
                continue;
            }
            if self.is_close_any(j) {
                return j;
            }
            if self.is(j, ";") {
                return j + 1;
            }
            if self.is_word(j, "in") {
                return j + 1;
            }
            if j > rhs_start
                && self.meta[j].line_start
                && self.toks[j].line > let_line
                && self.meta[j].col <= let_col
                && !self.is(j, "|")
                && !self.is_word(j, "else")
                && !self.is_word(j, "then")
            {
                return j;
            }
            j += 1;
        }
        end
    }

    fn enclosing_block_end(&self, from: usize, limit: usize) -> usize {
        self.enclosing_close
            .get(from)
            .copied()
            .unwrap_or(limit)
            .min(limit)
    }

    fn handle_scoped_binders(
        &self,
        i: usize,
        end: usize,
        delim: &str,
        stop_on_rel: bool,
        counters: &mut Counters,
        analysis: &mut Analysis,
    ) {
        let Some(delim_idx) = self.find_top_punct(i + 1, end, delim) else {
            return;
        };
        let mut names = BTreeMap::new();
        let mut k = i + 1;
        while k < delim_idx {
            if self.is(k, "(") || self.is(k, "{") || self.is(k, "⦃") {
                let eg = self.skip_any_group(k, delim_idx);
                self.collect_binder_group(
                    k + 1,
                    eg.saturating_sub(1),
                    &mut names,
                    counters,
                    false,
                    analysis,
                );
                k = eg;
                continue;
            }
            if !stop_on_rel && self.is(k, "⟨") {
                let eg = self.skip_any_group(k, delim_idx);
                self.collect_pattern_vars(
                    k + 1,
                    eg.saturating_sub(1),
                    &mut names,
                    counters,
                    analysis,
                );
                k = eg;
                continue;
            }
            if self.is(k, ":")
                || (stop_on_rel && (self.is(k, "<") || self.is(k, "<=") || self.is(k, "∈")))
            {
                break;
            }
            if self.bindable(&self.toks[k]) {
                insert_binding(&self.toks[k].text, k, &mut names, counters, false, analysis);
            }
            k += 1;
        }
        let scope_end = self.enclosing_block_end(delim_idx, end);
        analysis.push_scope(delim_idx + 1, scope_end, names);
    }

    fn handle_lambda(
        &self,
        i: usize,
        end: usize,
        counters: &mut Counters,
        analysis: &mut Analysis,
    ) {
        // Pattern-matching lambda `fun | p => ...` is handled by `handle_match_arm`.
        if self.is(i + 1, "|") {
            return;
        }
        self.handle_scoped_binders(i, end, "=>", false, counters, analysis);
    }

    fn handle_quantifier(
        &self,
        i: usize,
        end: usize,
        counters: &mut Counters,
        analysis: &mut Analysis,
    ) {
        self.handle_scoped_binders(i, end, ",", true, counters, analysis);
    }

    fn handle_for(&self, i: usize, end: usize, counters: &mut Counters, analysis: &mut Analysis) {
        let mut j = i + 1;
        while j < end && !self.is_word(j, "in") {
            if self.is_open_any(j) {
                j = self.skip_any_group(j, end);
                continue;
            }
            if self.is_close_any(j) || self.is_word(j, "do") {
                return;
            }
            j += 1;
        }
        if j >= end {
            return;
        }
        let mut names = BTreeMap::new();
        self.collect_pattern_vars(i + 1, j, &mut names, counters, analysis);
        let scope_end = self.enclosing_block_end(j, end);
        analysis.push_scope(j + 1, scope_end, names);
    }

    fn handle_intro(&self, i: usize, end: usize, counters: &mut Counters, analysis: &mut Analysis) {
        let line = self.toks[i].line;
        let mut names = BTreeMap::new();
        let mut k = i + 1;
        while k < end && self.toks[k].line == line {
            if self.is(k, ";") || self.is(k, "<;>") || self.is_close_any(k) {
                break;
            }
            if self.bindable(&self.toks[k]) {
                insert_binding(&self.toks[k].text, k, &mut names, counters, false, analysis);
            }
            k += 1;
        }
        let scope_end = self.enclosing_block_end(k.saturating_sub(1), end);
        analysis.push_scope(k, scope_end, names);
    }

    fn handle_rintro_or_obtain(
        &self,
        i: usize,
        end: usize,
        counters: &mut Counters,
        analysis: &mut Analysis,
    ) {
        let line = self.toks[i].line;
        let mut k = i + 1;
        while k < end && self.toks[k].line == line {
            if self.is(k, ":=")
                || self.is(k, ":")
                || self.is(k, ";")
                || self.is(k, "<;>")
                || self.is_word(k, "from")
                || self.is_close_any(k)
            {
                break;
            }
            k += 1;
        }
        let mut names = BTreeMap::new();
        self.collect_pattern_vars(i + 1, k, &mut names, counters, analysis);
        let scope_end = self.enclosing_block_end(k.saturating_sub(1), end);
        let scope_start = if self.is(k, ":=") {
            self.let_rhs_end(i, k + 1, end)
        } else {
            k
        };
        analysis.push_scope(scope_start, scope_end, names);
    }

    fn handle_by_cases(
        &self,
        i: usize,
        end: usize,
        counters: &mut Counters,
        analysis: &mut Analysis,
    ) {
        if i + 2 < end && self.bindable(&self.toks[i + 1]) && self.is(i + 2, ":") {
            let mut names = BTreeMap::new();
            insert_binding(
                &self.toks[i + 1].text,
                i + 1,
                &mut names,
                counters,
                false,
                analysis,
            );
            let scope_end = self.enclosing_block_end(i + 2, end);
            analysis.push_scope(i + 3, scope_end, names);
        }
    }

    fn handle_rcases(
        &self,
        i: usize,
        end: usize,
        counters: &mut Counters,
        analysis: &mut Analysis,
    ) {
        let line = self.toks[i].line;
        let mut j = i + 1;
        while j < end && self.toks[j].line == line && !self.is_word(j, "with") {
            if self.is_open_any(j) {
                j = self.skip_any_group(j, end);
                continue;
            }
            j += 1;
        }
        if j >= end || !self.is_word(j, "with") {
            return;
        }
        let mut pat_end = j + 1;
        while pat_end < end && self.toks[pat_end].line == line {
            if self.is(pat_end, ";") || self.is(pat_end, "<;>") || self.is_close_any(pat_end) {
                break;
            }
            pat_end += 1;
        }
        let mut names = BTreeMap::new();
        self.collect_pattern_vars(j + 1, pat_end, &mut names, counters, analysis);
        let scope_end = self.enclosing_block_end(pat_end.saturating_sub(1), end);
        analysis.push_scope(pat_end, scope_end, names);
    }

    fn handle_match_arm(
        &self,
        pipe_idx: usize,
        end: usize,
        counters: &mut Counters,
        analysis: &mut Analysis,
    ) {
        let pipe_col = self.meta[pipe_idx].col;
        // Find `=>` on this arm (may span an or-pattern `| .a | .b =>`).
        let mut j = pipe_idx + 1;
        let mut arrow = None;
        while j < end {
            if self.is_open_any(j) {
                j = self.skip_any_group(j, end);
                continue;
            }
            if self.is_close_any(j) || self.is(j, ":=") || self.is(j, ";") {
                return;
            }
            if self.is(j, "=>") {
                arrow = Some(j);
                break;
            }
            // Don't cross into an unrelated outer command/arm if this `|` was a type/set-builder pipe.
            if self.meta[j].line_start && self.meta[j].col < pipe_col {
                return;
            }
            j += 1;
        }
        let Some(arrow) = arrow else {
            return;
        };
        let mut names = BTreeMap::new();
        self.collect_pattern_vars(pipe_idx + 1, arrow, &mut names, counters, analysis);
        // Arm ends at the next `|` at `<= pipe_col` or enclosing closer.
        let mut arm_end = arrow + 1;
        while arm_end < end {
            if self.is_open_any(arm_end) {
                arm_end = self.skip_any_group(arm_end, end);
                continue;
            }
            if self.is_close_any(arm_end) {
                break;
            }
            if self.is(arm_end, "|")
                && self.meta[arm_end].line_start
                && self.meta[arm_end].col <= pipe_col
            {
                break;
            }
            arm_end += 1;
        }
        analysis.push_scope(arrow + 1, arm_end, names);
    }

    /// Collect pattern-bound variable names in `[start, end)`, preserving constructors,
    /// qualified names, keywords, wildcards, and member names.
    fn collect_pattern_vars(
        &self,
        start: usize,
        end: usize,
        names: &mut BTreeMap<String, String>,
        counters: &mut Counters,
        analysis: &mut Analysis,
    ) {
        let mut k = start;
        while k < end {
            let t = &self.toks[k];
            if t.is(":") {
                // Type annotation inside a pattern `(x : Nat)`: skip until `,` or closer.
                k += 1;
                while k < end && !self.is(k, ",") && !self.is_close_any(k) {
                    if self.is_open_any(k) {
                        k = self.skip_any_group(k, end);
                    } else {
                        k += 1;
                    }
                }
                continue;
            }
            if t.is_ident() && is_pattern_var(self.toks, k, start, end) {
                insert_binding(&t.text, k, names, counters, false, analysis);
            }
            k += 1;
        }
    }

    // -----------------------------------------------------------------------
    // Structural TypeShape extraction (`structure`, `inductive`, `class`)
    // -----------------------------------------------------------------------

    fn extract_type_shape(&self, td: &TypeCmd) -> Option<TypeShape> {
        // Collect generic type parameters in header before `extends` / `where` / `:` / `:=`.
        let mut generics: BTreeMap<String, String> = BTreeMap::new();
        let mut g_idx = 0usize;
        let mut extends: Vec<String> = Vec::new();

        let mut j = td.name_end;
        while j < td.end {
            let t = &self.toks[j];
            if t.is_word("where") || t.is(":=") {
                j += 1;
                break;
            }
            if t.is("|") && td.kind == TypeDeclKind::Enum {
                break;
            }
            if t.is_word("extends") {
                j += 1;
                let ext_start = j;
                while j < td.end && !self.is_word(j, "where") && !self.is(j, ":=") {
                    if self.is_open_any(j) {
                        j = self.skip_any_group(j, td.end);
                        continue;
                    }
                    j += 1;
                }
                for seg in split_top_level(self.toks, self.m, ext_start, j, ",") {
                    let s = canonical_type_tokens(self.toks, seg, &td.name, &generics);
                    if !s.is_empty() {
                        extends.push(s);
                    }
                }
                if self.is_word(j, "where") || self.is(j, ":=") {
                    j += 1;
                }
                break;
            }
            if t.is("(") || t.is("{") || t.is("⦃") {
                let eg = self.skip_any_group(j, td.end);
                let inner_end = eg.saturating_sub(1);
                let limit = self
                    .find_top_punct(j + 1, inner_end, ":")
                    .unwrap_or(inner_end);
                for k in j + 1..limit {
                    if self.bindable(&self.toks[k]) && !generics.contains_key(&self.toks[k].text) {
                        generics.insert(self.toks[k].text.clone(), format!("$G{g_idx}"));
                        g_idx += 1;
                    }
                }
                j = eg;
                continue;
            }
            if t.is("[") {
                j = self.skip_any_group(j, td.end);
                continue;
            }
            if t.is(":") {
                // Result universe `: Type u` — skip to `where` or `|`.
                j += 1;
                while j < td.end
                    && !self.is_word(j, "where")
                    && !self.is(j, "|")
                    && !self.is(j, ":=")
                {
                    if self.is_open_any(j) {
                        j = self.skip_any_group(j, td.end);
                    } else {
                        j += 1;
                    }
                }
                continue;
            }
            if self.bindable(t) && !generics.contains_key(&t.text) {
                generics.insert(t.text.clone(), format!("$G{g_idx}"));
                g_idx += 1;
            }
            j += 1;
        }

        // Stop before trailing `deriving ...` clause.
        let body_end = self.find_deriving_clause(j, td.end).unwrap_or(td.end);

        let mut members = match td.kind {
            TypeDeclKind::Struct | TypeDeclKind::Trait => {
                self.parse_structure_fields(j, body_end, &td.name, &generics)
            }
            TypeDeclKind::Enum => self.parse_inductive_ctors(j, body_end, &td.name, &generics),
        };
        for ext in extends {
            members.push(format!("extends:{ext}"));
        }
        if members.is_empty() {
            return None;
        }
        members.sort();
        let prefix = match td.kind {
            TypeDeclKind::Struct => "struct",
            TypeDeclKind::Enum => "enum",
            TypeDeclKind::Trait => "trait",
        };
        let signature = format!("{prefix}{{{}}}", members.join(","));
        Some(TypeShape {
            kind: td.kind,
            name: td.name.clone(),
            line: td.line,
            is_test: td.is_test,
            member_count: members.len(),
            serde_attrs: Vec::new(),
            shape_blake3: blake3::hash(signature.as_bytes()).to_hex().to_string(),
            canonical_signature: signature,
        })
    }

    fn find_structure_body_start(&self, td: &TypeCmd) -> usize {
        let mut j = td.name_end;
        while j < td.end {
            if self.is_open_any(j) {
                j = self.skip_any_group(j, td.end);
                continue;
            }
            if self.is_word(j, "where") || self.is(j, ":=") {
                return j + 1;
            }
            j += 1;
        }
        td.end
    }

    fn find_inductive_body_start(&self, td: &TypeCmd) -> usize {
        let mut j = td.name_end;
        while j < td.end {
            if self.is_open_any(j) {
                j = self.skip_any_group(j, td.end);
                continue;
            }
            if self.is_word(j, "where") {
                return j + 1;
            }
            if self.is(j, "|") {
                return j;
            }
            j += 1;
        }
        td.end
    }

    fn parse_raw_inductive_ctors(&self, start: usize, end: usize) -> Vec<LeanInductiveCtor> {
        let mut ctors = Vec::new();
        let mut j = start;
        while j < end {
            if !self.is(j, "|") {
                j += 1;
                continue;
            }
            let ctor_start = j + 1;
            let mut next = ctor_start;
            while next < end {
                if self.is_open_any(next) {
                    next = self.skip_any_group(next, end);
                    continue;
                }
                if self.is(next, "|") {
                    break;
                }
                next += 1;
            }
            if ctor_start < next && self.toks[ctor_start].is_ident() {
                let name = self.toks[ctor_start].text.clone();
                let mut payloads = Vec::new();
                let mut k = ctor_start + 1;
                while k < next {
                    if self.is(k, ":") {
                        // GADT-style constructor `| c : T1 -> T2 -> Self`; split top-level `->` except final result.
                        let mut segs = Vec::new();
                        let mut seg_s = k + 1;
                        let mut m = k + 1;
                        while m < next {
                            if self.is_open_any(m) {
                                m = self.skip_any_group(m, next);
                                continue;
                            }
                            if self.is(m, "->") {
                                segs.push(seg_s..m);
                                seg_s = m + 1;
                            }
                            m += 1;
                        }
                        for seg in segs {
                            let toks: Vec<String> = self
                                .toks
                                .get(seg)
                                .unwrap_or_default()
                                .iter()
                                .map(|t| t.text.clone())
                                .collect();
                            if !toks.is_empty() {
                                payloads.push(toks);
                            }
                        }
                        break;
                    }
                    if self.is(k, "(") || self.is(k, "{") || self.is(k, "⦃") {
                        let eg = self.skip_any_group(k, next);
                        let inner_end = eg.saturating_sub(1);
                        if let Some(colon) = self.find_top_punct(k + 1, inner_end, ":") {
                            let count = (k + 1..colon)
                                .filter(|&p| self.toks[p].is_ident())
                                .count()
                                .max(1);
                            let ty_toks: Vec<String> = self
                                .toks
                                .get(colon + 1..inner_end)
                                .unwrap_or_default()
                                .iter()
                                .map(|t| t.text.clone())
                                .collect();
                            if !ty_toks.is_empty() {
                                for _ in 0..count {
                                    payloads.push(ty_toks.clone());
                                }
                            }
                        } else {
                            let ty_toks: Vec<String> = self
                                .toks
                                .get(k + 1..inner_end)
                                .unwrap_or_default()
                                .iter()
                                .map(|t| t.text.clone())
                                .collect();
                            if !ty_toks.is_empty() {
                                payloads.push(ty_toks);
                            }
                        }
                        k = eg;
                        continue;
                    }
                    k += 1;
                }
                ctors.push(LeanInductiveCtor { name, payloads });
            }
            j = next;
        }
        ctors
    }

    fn scan_structure_fields(&self, start: usize, end: usize) -> Vec<ParsedField> {
        let mut fields = Vec::new();
        let mut j = start;
        // Skip optional custom constructor `mk ::`.
        if j + 1 < end && self.toks[j].is_ident() && self.is(j + 1, "::") {
            j += 2;
        }
        if j >= end {
            return fields;
        }
        let field_col = self.meta[j].col;
        while j < end {
            if self.is(j, "@") && self.is(j + 1, "[") {
                j = self.skip_any_group(j + 1, end);
                continue;
            }
            if self.toks[j].is_ident() && MODIFIERS.contains(&self.toks[j].text.as_str()) {
                j += 1;
                continue;
            }
            if !self.toks[j].is_ident() || is_keyword(&self.toks[j].text) {
                j += 1;
                continue;
            }
            let name = self.toks[j].text.clone();
            let field_col_cur = self.meta[j].col;
            let mut k = j + 1;
            let mut param_ranges = Vec::new();
            while k < end && !self.is(k, ":") && !self.is(k, ":=") {
                if self.meta[k].line_start && self.meta[k].col <= field_col_cur {
                    break;
                }
                if self.is_open_any(k) {
                    let eg = self.skip_any_group(k, end);
                    param_ranges.push(k..eg);
                    k = eg;
                } else {
                    k += 1;
                }
            }
            if k >= end || !self.is(k, ":") {
                j = k.max(j + 1);
                continue;
            }
            let ty_start = k + 1;
            let mut ty_end = ty_start;
            let mut has_default = false;
            let mut next_field = ty_start;
            while next_field < end {
                if self.is_open_any(next_field) {
                    next_field = self.skip_any_group(next_field, end);
                    continue;
                }
                if self.is(next_field, ":=") {
                    ty_end = next_field;
                    has_default = true;
                    next_field += 1;
                    while next_field < end {
                        if self.is_open_any(next_field) {
                            next_field = self.skip_any_group(next_field, end);
                            continue;
                        }
                        if self.meta[next_field].line_start
                            && self.meta[next_field].col <= field_col
                        {
                            break;
                        }
                        next_field += 1;
                    }
                    break;
                }
                if next_field > ty_start
                    && self.meta[next_field].line_start
                    && self.meta[next_field].col <= field_col
                {
                    ty_end = next_field;
                    break;
                }
                next_field += 1;
                ty_end = next_field;
            }
            if ty_start < ty_end {
                fields.push(ParsedField {
                    name,
                    param_ranges,
                    ty_range: ty_start..ty_end,
                    has_default,
                });
            }
            j = next_field.max(j + 1);
        }
        fields
    }

    fn parse_raw_structure_fields(&self, start: usize, end: usize) -> Vec<LeanStructField> {
        self.scan_structure_fields(start, end)
            .into_iter()
            .filter(|f| f.param_ranges.is_empty())
            .map(|f| LeanStructField {
                name: f.name,
                type_tokens: self
                    .toks
                    .get(f.ty_range)
                    .unwrap_or_default()
                    .iter()
                    .map(|t| t.text.clone())
                    .collect(),
                has_default: f.has_default,
            })
            .collect()
    }

    fn find_deriving_clause(&self, start: usize, end: usize) -> Option<usize> {
        let mut j = start;
        while j < end {
            if self.is_open_any(j) {
                j = self.skip_any_group(j, end);
                continue;
            }
            if self.is_word(j, "deriving") {
                return Some(j);
            }
            j += 1;
        }
        None
    }

    fn parse_structure_fields(
        &self,
        start: usize,
        end: usize,
        self_name: &str,
        generics: &BTreeMap<String, String>,
    ) -> Vec<String> {
        let mut members = Vec::new();
        for f in self.scan_structure_fields(start, end) {
            let ty_str = canonical_type_tokens(self.toks, f.ty_range, self_name, generics);
            if ty_str.is_empty() {
                continue;
            }
            if f.param_ranges.is_empty() {
                members.push(format!("{}:{ty_str}", f.name));
            } else {
                let params: Vec<String> = f
                    .param_ranges
                    .into_iter()
                    .map(|r| canonical_type_tokens(self.toks, r, self_name, generics))
                    .collect();
                members.push(format!("{}({}):{ty_str}", f.name, params.join(",")));
            }
        }
        members
    }

    fn parse_inductive_ctors(
        &self,
        start: usize,
        end: usize,
        self_name: &str,
        generics: &BTreeMap<String, String>,
    ) -> Vec<String> {
        let mut members = Vec::new();
        let mut j = start;
        while j < end {
            if !self.is(j, "|") {
                j += 1;
                continue;
            }
            let ctor_start = j + 1;
            let mut next = ctor_start;
            while next < end {
                if self.is_open_any(next) {
                    next = self.skip_any_group(next, end);
                    continue;
                }
                if self.is(next, "|") {
                    break;
                }
                next += 1;
            }
            if ctor_start < next && self.toks[ctor_start].is_ident() {
                let ctor_name = &self.toks[ctor_start].text;
                let sig = self.canonical_ctor_payload(ctor_start + 1, next, self_name, generics);
                if sig.is_empty() {
                    members.push(ctor_name.clone());
                } else {
                    members.push(format!("{ctor_name}({sig})"));
                }
            }
            j = next;
        }
        members
    }

    fn canonical_ctor_payload(
        &self,
        start: usize,
        end: usize,
        self_name: &str,
        generics: &BTreeMap<String, String>,
    ) -> String {
        let mut parts = Vec::new();
        let mut k = start;
        while k < end {
            if self.is(k, ":") {
                let ty = canonical_type_tokens(self.toks, k + 1..end, self_name, generics);
                if !ty.is_empty() {
                    parts.push(ty);
                }
                break;
            }
            if self.is(k, "(") || self.is(k, "{") || self.is(k, "⦃") {
                let eg = self.skip_any_group(k, end);
                let inner_end = eg.saturating_sub(1);
                if let Some(colon) = self.find_top_punct(k + 1, inner_end, ":") {
                    let count = (k + 1..colon)
                        .filter(|&p| self.toks[p].is_ident())
                        .count()
                        .max(1);
                    let ty =
                        canonical_type_tokens(self.toks, colon + 1..inner_end, self_name, generics);
                    if !ty.is_empty() {
                        for _ in 0..count {
                            parts.push(ty.clone());
                        }
                    }
                } else {
                    let ty =
                        canonical_type_tokens(self.toks, k + 1..inner_end, self_name, generics);
                    if !ty.is_empty() {
                        parts.push(ty);
                    }
                }
                k = eg;
                continue;
            }
            k += 1;
        }
        parts.join(",")
    }
}

fn is_greek_type_var(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(c) = chars.next() else {
        return false;
    };
    chars.next().is_none() && ('α'..='ω').contains(&c) && c != 'λ'
}

fn append_stream(dst: &mut NormStream, src: &NormStream) {
    dst.strict.extend(src.strict.iter().cloned());
    dst.literal.extend(src.literal.iter().cloned());
}

fn concat_streams(parts: &[NormStream]) -> NormStream {
    let mut out = NormStream::default();
    for p in parts {
        append_stream(&mut out, p);
    }
    out
}

fn is_renumberable_var(tok: &str) -> bool {
    tok.starts_with("$p") || tok.starts_with("$l") || tok.starts_with("$t")
}

/// Renumber `$pN`/`$lN`/`$tN` placeholders inside a sub-block or proof body to `$b0`,
/// `$b1`, ... by first appearance, making the hash independent of outer binder counts.
fn renumber_block_stream(raw: &NormStream) -> NormStream {
    let mut map: BTreeMap<String, String> = BTreeMap::new();
    let mut next = 0usize;
    let mut remap = |tok: &str| -> String {
        if is_renumberable_var(tok) {
            map.entry(tok.to_owned())
                .or_insert_with(|| {
                    let s = format!("$b{next}");
                    next += 1;
                    s
                })
                .clone()
        } else {
            tok.to_owned()
        }
    };
    let mut strict = Vec::with_capacity(raw.strict.len());
    let mut literal = Vec::with_capacity(raw.literal.len());
    for (s, l) in raw.strict.iter().zip(&raw.literal) {
        if is_renumberable_var(l) {
            let r = remap(l);
            strict.push(r.clone());
            literal.push(r);
        } else {
            strict.push(s.clone());
            literal.push(l.clone());
        }
    }
    NormStream { strict, literal }
}

fn prefix_and_renumber_block(sentinel: &str, raw: &NormStream) -> NormStream {
    let inner = renumber_block_stream(raw);
    let mut out = NormStream {
        strict: Vec::with_capacity(inner.strict.len() + 1),
        literal: Vec::with_capacity(inner.literal.len() + 1),
    };
    out.strict.push(sentinel.to_owned());
    out.literal.push(sentinel.to_owned());
    append_stream(&mut out, &inner);
    out
}

fn insert_binding(
    name: &str,
    tok_idx: usize,
    names: &mut BTreeMap<String, String>,
    counters: &mut Counters,
    is_param: bool,
    analysis: &mut Analysis,
) {
    let replacement = names
        .entry(name.to_owned())
        .or_insert_with(|| {
            if is_param {
                counters.param()
            } else {
                counters.local()
            }
        })
        .clone();
    analysis.roles.insert(tok_idx, Role::Replace(replacement));
}

fn is_pattern_var(toks: &[Tok], k: usize, start: usize, end: usize) -> bool {
    let t = &toks[k];
    if !t.is_ident()
        || t.text == "_"
        || is_keyword(&t.text)
        || PRELUDE_CTORS.contains(&t.text.as_str())
    {
        return false;
    }
    if k > 0 && toks[k - 1].is(".") {
        return false;
    }
    if k + 1 < end && toks[k + 1].is(".") {
        return false;
    }
    // Keep uppercase-initial identifiers verbatim (types/constructors/modules like `Nat`, `Option`).
    if t.text.chars().next().is_some_and(char::is_uppercase) {
        return false;
    }
    // Skip field labels in struct patterns `{ field := x }` (ident immediately before `:=`).
    if k + 1 < end && toks[k + 1].is(":=") && k > start {
        return false;
    }
    true
}

fn canonical_type_tokens(
    toks: &[Tok],
    range: Range<usize>,
    self_name: &str,
    generics: &BTreeMap<String, String>,
) -> String {
    toks.get(range)
        .unwrap_or_default()
        .iter()
        .map(|t| {
            if t.is_ident() {
                if t.text == self_name {
                    "$SELF"
                } else if let Some(g) = generics.get(&t.text) {
                    g.as_str()
                } else {
                    t.text.as_str()
                }
            } else {
                t.text.as_str()
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn current_namespace(frames: &[ScopeFrame]) -> Vec<String> {
    let mut out = Vec::new();
    for f in frames {
        if f.kind == FrameKind::Namespace {
            out.extend(f.segments.iter().cloned());
        }
    }
    out
}

fn pop_frame(frames: &mut Vec<ScopeFrame>, target: Option<&[String]>) {
    match target {
        None => {
            frames.pop();
        }
        Some(segs) => {
            if let Some(pos) = frames.iter().rposition(|f| f.segments.as_slice() == segs) {
                frames.truncate(pos);
            } else {
                frames.pop();
            }
        }
    }
}

fn is_test_symbol(parts: &[String]) -> bool {
    if parts
        .iter()
        .any(|p| matches!(p.as_str(), "test" | "tests" | "Test" | "Tests"))
    {
        return true;
    }
    parts.last().is_some_and(|leaf| {
        leaf == "test"
            || leaf.starts_with("test_")
            || leaf.ends_with("_test")
            || leaf.ends_with("Test")
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::SourceLanguage;
    use crate::normalize::ExtractedUnit;
    use crate::{AnalysisConfig, Analyzer, CrossRepoPolicy, ExactMatchKind};

    fn units(src: &str) -> Vec<ExtractedUnit> {
        extract_lean(src, 0, usize::MAX).units
    }

    fn unit<'a>(us: &'a [ExtractedUnit], name: &str) -> &'a ExtractedUnit {
        let names: Vec<&str> = us.iter().map(|u| u.symbol_name.as_str()).collect();
        us.iter()
            .find(|u| u.symbol_name == name)
            .unwrap_or_else(|| panic!("no {name} in {names:?}"))
    }

    fn joined(u: &ExtractedUnit) -> String {
        u.strict_tokens.join(" ")
    }

    #[test]
    fn defs_and_theorems_alpha_normalize_across_unicode_and_ascii_synonyms() {
        let a = r#"
import Mathlib.Data.List.Basic

/-! Module doc comment /- with nested comment -/ -/

namespace Vermilion.Seq

/-- Doc comment ignored. -/
@[simp, grind =]
theorem index_push_prefix [Inhabited α] (xs : List α) (x : α) (i : Int)
    (low : 0 ≤ i) (high : i < xs.length) :
    (xs ++ [x]).getD i.toNat default = xs.getD i.toNat default := by
  have hb : i.toNat < xs.length := by omega
  simp [List.getD, List.getElem?_append_left hb]

end Vermilion.Seq
"#;
        let b = r#"
namespace Other.Seq

-- Different comment
@[simp]
lemma append_prefix [Inhabited α] (ys : List α) (elem : α) (idx : Int)
    (h0 : 0 <= idx) (h1 : idx < ys.length) :
    (ys ++ [elem]).getD idx.toNat default = ys.getD idx.toNat default := by
  have hbound : idx.toNat < ys.length := by omega
  simp [List.getD, List.getElem?_append_left hbound]

end Other.Seq
"#;
        let ua = units(a);
        let ub = units(b);
        let ta = unit(&ua, "Vermilion::Seq::index_push_prefix");
        let tb = unit(&ub, "Other::Seq::append_prefix");
        assert_eq!(ta.strict_tokens, tb.strict_tokens);
        assert_eq!(ta.strict_blake3, tb.strict_blake3);
        let toks = joined(ta);
        assert!(
            toks.starts_with(
                "theorem $SELF_FN [ Inhabited $t0 ] ( $p0 : List $t0 ) ( $p1 : $t0 ) ( $p2 : Int )"
            ),
            "{toks}"
        );
        assert!(
            toks.contains("have $l0 : $p2 . toNat < $p0 . length := by omega"),
            "{toks}"
        );
        assert!(toks.contains("List . getElem?_append_left $l0"), "{toks}");
    }

    #[test]
    fn interpolated_strings_match_arms_and_tuple_projections_normalize_cleanly() {
        let a = r#"
partial def Ty.render : Ty → String
  | .int => "Int"
  | .seq elem => s!"(Seq {elem.render})"
  | .map key value => s!"(Map {key.render} {value.render})"
  | .pair p => s!"({p.1}, {p.2.1})"
"#;
        let b = r#"
def Kind.format : Ty -> String
  | .int => "Int"
  | .seq inner => s!"(Seq {inner.render})"
  | .map k v => s!"(Map {k.render} {v.render})"
  | .pair tup => s!"({tup.1}, {tup.2.1})"
"#;
        let ua = units(a);
        let ub = units(b);
        let fa = unit(&ua, "Ty::render");
        let fb = unit(&ub, "Kind::format");
        assert_eq!(fa.strict_tokens, fb.strict_tokens);
        assert_eq!(fa.strict_blake3, fb.strict_blake3);
        let toks = joined(fa);
        assert!(
            toks.contains("| . seq $l0 => LIT:s!\"(Seq  { $l0 . render } LIT:)\""),
            "{toks}"
        );
        // Tuple projections `.1` and `.2.1` stay verbatim (not float or $INT).
        assert!(
            fa.normalized_tokens.contains(&"1".to_owned()),
            "{:?}",
            fa.normalized_tokens
        );
        assert!(
            fa.normalized_tokens.contains(&"2".to_owned()),
            "{:?}",
            fa.normalized_tokens
        );
    }

    #[test]
    fn tuple_projection_difference_does_not_collide_under_literal_abstraction() {
        let a = "def first (p : Int × Int) : Int := p.1\n";
        let b = "def second (p : Int × Int) : Int := p.2\n";
        let ua = units(a);
        let ub = units(b);
        assert_ne!(ua[0].literal_blake3, ub[0].literal_blake3);
    }

    #[test]
    fn lambdas_quantifiers_tactics_and_primed_idents_work() {
        let a = r#"
theorem ext {α : Type} [Inhabited α] (a b : List α)
    (h : ∀ i : Nat, i < a.length → a.getD i default = b.getD i default) : a = b := by
  by_cases h' : a.length = b.length
  · intro x hx
    exact h x hx
  · exact absurd h' h'
"#;
        let b = r#"
theorem ext2 {β : Type} [Inhabited β] (xs ys : List β)
    (h_eq : forall k : Nat, k < xs.length -> xs.getD k default = ys.getD k default) : xs = ys := by
  by_cases hlen' : xs.length = ys.length
  · intro n hn
    exact h_eq n hn
  · exact absurd hlen' hlen'
"#;
        let ua = units(a);
        let ub = units(b);
        assert_eq!(ua[0].strict_tokens, ub[0].strict_tokens);
        assert_eq!(ua[0].strict_blake3, ub[0].strict_blake3);
    }

    #[test]
    fn literals_split_strict_but_match_literal_hash() {
        let a = "def scaleA (x : Int) : Int := if x > 10 then x * 2 else 0\n";
        let b = "def scaleB (y : Int) : Int := if y > 99 then y * 5 else 1\n";
        let (ua, ub) = (units(a), units(b));
        assert_ne!(ua[0].strict_blake3, ub[0].strict_blake3);
        assert_eq!(ua[0].literal_blake3, ub[0].literal_blake3);
        assert!(ua[0].normalized_tokens.contains(&"$INT".to_owned()));
    }

    #[test]
    fn private_visibility_and_type_shapes_are_extracted() {
        let a = r#"
structure FunctionId (α : Type) where
  crateName : String
  modules : Array α
  name : String
  deriving Repr, BEq

inductive Expr where
  | var (name : String)
  | binary (lhs rhs : Expr)
  | tt
  deriving Repr

class Codec (α : Type) where
  encode : α → String
  decode : String → Option α

private def helper (x : Nat) : Nat := x + 1
"#;
        let b = r#"
structure FnKey (β : Type) where
  name : String
  crateName : String
  modules : Array β
  deriving Inhabited

inductive Term where
  | tt
  | binary (a b : Term)
  | var (id : String)

class Serializer (γ : Type) where
  decode : String -> Option γ
  encode : γ -> String
"#;
        let ea = extract_lean(a, 0, usize::MAX);
        let eb = extract_lean(b, 0, usize::MAX);
        assert_eq!(ea.units.len(), 1);
        assert_eq!(ea.units[0].visibility, Visibility::Private);

        assert_eq!(ea.type_shapes.len(), 3);
        assert_eq!(eb.type_shapes.len(), 3);
        for (sa, sb) in ea.type_shapes.iter().zip(&eb.type_shapes) {
            assert_eq!(sa.kind, sb.kind);
            assert_eq!(sa.canonical_signature, sb.canonical_signature);
            assert_eq!(sa.shape_blake3, sb.shape_blake3);
        }

        // End-to-end structural type clustering in Analyzer.
        let mut an = Analyzer::new(AnalysisConfig {
            cross_repo: CrossRepoPolicy::CrossRepoOnly,
            ..Default::default()
        });
        an.ingest_source_for_language(SourceLanguage::Lean, "ra", "A.lean", a);
        an.ingest_source_for_language(SourceLanguage::Lean, "rb", "B.lean", b);
        let report = an.finish();
        assert_eq!(report.structural_type_clusters.len(), 3);
        assert!(
            report
                .structural_type_clusters
                .iter()
                .all(|c| c.language == Some(SourceLanguage::Lean))
        );
    }

    #[test]
    fn analyzer_detects_exact_lean_clones() {
        let src_a = r#"
namespace RepoA
def weighItems (items : List Int) (bias : Int) : Int :=
  let acc := items.foldl (fun s x => if x > 10 then s + x * 2 else s - 1) bias
  if acc > 0 then acc else bias
end RepoA
"#;
        let src_b = r#"
namespace RepoB
def weighEntries (entries : List Int) (offset : Int) : Int :=
  let total := entries.foldl (λ t y => if y > 10 then t + y * 2 else t - 1) offset
  if total > 0 then total else offset
end RepoB
"#;
        let mut an = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_file_tokens: usize::MAX,
            min_shared_shingles: 4,
            ..Default::default()
        });
        an.ingest_source_for_language(SourceLanguage::Lean, "ra", "A.lean", src_a);
        an.ingest_source_for_language(SourceLanguage::Lean, "rb", "B.lean", src_b);
        let report = an.finish();
        assert_eq!(report.matches.len(), 1, "{:?}", report.matches);
        assert_eq!(
            report.matches[0].exact_ast_match,
            ExactMatchKind::ExactNormalizedAst
        );
    }

    #[test]
    fn mutual_blocks_and_char_and_raw_strings_extract_cleanly() {
        let src = r##"
mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n

  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end

def charsAndRaw (c : Char) : String :=
  if c == 'a' || c == '\n' then r#"raw "hello"!"# else «weird name»
"##;
        let us = units(src);
        let names: Vec<&str> = us.iter().map(|u| u.symbol_name.as_str()).collect();
        assert_eq!(names, ["isEven", "isOdd", "charsAndRaw"]);
        assert!(joined(&us[2]).contains("LIT:'a'"));
        assert!(joined(&us[2]).contains("LIT:'\\n'"));
        assert!(joined(&us[2]).contains("«weird name»"));
    }

    #[test]
    fn statement_vs_proof_split_catches_different_proofs_and_tactic_clones() {
        let same_stmt_a = r#"
theorem add_zero_right (n : Nat) (h : n >= 0) : n + 0 = n := by
  simp
"#;
        let same_stmt_b = r#"
lemma plus_zero (k : Nat) (hk : k ≥ 0) : k + 0 = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [Nat.add_succ, ih]
"#;
        let mut an = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 8,
            min_file_tokens: usize::MAX,
            min_shared_shingles: 3,
            ..Default::default()
        });
        an.ingest_source_for_language(SourceLanguage::Lean, "ra", "A.lean", same_stmt_a);
        an.ingest_source_for_language(SourceLanguage::Lean, "rb", "B.lean", same_stmt_b);
        let report = an.finish();
        assert!(
            report.matches.iter().any(|m| {
                m.left.symbol.ends_with("#statement")
                    && m.right.symbol.ends_with("#statement")
                    && m.exact_ast_match == ExactMatchKind::ExactNormalizedAst
            }),
            "expected exact #statement match across different proofs: {:?}",
            report.matches
        );

        // Different statements, identical tactic proof script -> `#proof` exact clone.
        let proof_a = r#"
theorem goal_a (xs : List Nat) (i : Nat) (h : i < xs.length) : xs.length > 0 := by
  by_cases h0 : xs.length = 0
  · simp [h0] at h
  · omega
"#;
        let proof_b = r#"
theorem goal_b (ys : List Int) (k : Nat) (hk : k < ys.length) : ys.length ≠ 0 := by
  by_cases h1 : ys.length = 0
  · simp [h1] at hk
  · omega
"#;
        let mut an2 = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 8,
            min_file_tokens: usize::MAX,
            min_shared_shingles: 3,
            ..Default::default()
        });
        an2.ingest_source_for_language(SourceLanguage::Lean, "ra", "A.lean", proof_a);
        an2.ingest_source_for_language(SourceLanguage::Lean, "rb", "B.lean", proof_b);
        let rep2 = an2.finish();
        assert!(
            rep2.matches.iter().any(|m| {
                m.left.symbol.ends_with("#proof")
                    && m.right.symbol.ends_with("#proof")
                    && m.exact_ast_match == ExactMatchKind::ExactNormalizedAst
            }),
            "expected exact #proof match across different statements: {:?}",
            rep2.matches
        );
    }

    #[test]
    fn section_variable_telescope_and_auto_implicit_greek_match_explicit_binders() {
        let with_section_vars = r#"
section
variable [Inhabited α] (xs : List α)
def lastOrDefault : α := xs.getD (xs.length - 1) default
end
"#;
        let explicit = r#"
def tailElem [Inhabited β] (ys : List β) : β := ys.getD (ys.length - 1) default
"#;
        let ua = units(with_section_vars);
        let ub = units(explicit);
        let fa = unit(&ua, "lastOrDefault");
        let fb = unit(&ub, "tailElem");
        assert_eq!(fa.strict_tokens, fb.strict_tokens);
        assert_eq!(fa.strict_blake3, fb.strict_blake3);
    }

    #[test]
    fn where_helpers_struct_updates_if_let_and_sub_blocks_work() {
        let src_a = r#"
def processA (cfg : Config) (opt : Option Int) : Config :=
  if let some val := opt then
    { cfg with limit := helper val }
  else
    cfg
where
  helper (n : Int) : Int :=
    if n > 10 then n * 2 + 1 else n + 3
"#;
        let src_b = r#"
def processB (state : Config) (maybe : Option Int) : Config :=
  if let some x := maybe then
    { state with limit := compute x }
  else
    state
where
  compute (m : Int) : Int :=
    if m > 10 then m * 2 + 1 else m + 3
"#;
        let ua = units(src_a);
        let ub = units(src_b);
        let ha = unit(&ua, "processA::helper");
        let hb = unit(&ub, "processB::compute");
        assert_eq!(ha.strict_tokens, hb.strict_tokens);
        assert_eq!(ha.strict_blake3, hb.strict_blake3);

        // Struct update field `limit` stays verbatim even if a local has the same name.
        let pa = unit(&ua, "processA");
        assert!(joined(pa).contains("with limit :="), "{}", joined(pa));

        // Sub-proof blocks via `extract_lean_sub_blocks`.
        let proof_src = r#"
theorem big (a b : Nat) (h : a < b) : a + 1 <= b := by
  by_cases h0 : a = 0
  · have t1 : 0 < b := by omega
    have t2 : 1 <= b := by omega
    simp [h0, t1, t2]
  · omega
"#;
        let blks = extract_lean_sub_blocks(proof_src, 8);
        assert!(
            blks.iter().any(|b| b.symbol_name.contains("#bullet@")),
            "expected bullet sub-block: {:?}",
            blks.iter().map(|b| &b.symbol_name).collect::<Vec<_>>()
        );
    }

    #[test]
    fn elab_macro_and_pattern_let_in_do_notation_normalize_cleanly() {
        let src_a = r#"
namespace Tactics
elab "check_bounds" : tactic => do
  let goal ← getMainGoal
  let some name := goal.name? | return ()
  let mut found := false
  for decl in (← goal.getDecl).lctx do
    if decl.userName == name then
      found := true
  if found then pure () else pure ()
end Tactics
"#;
        let src_b = r#"
namespace Tactics
elab "verify_limits" : tactic => do
  let target ← getMainGoal
  let some ident := target.name? | return ()
  let mut matched := false
  for entry in (← target.getDecl).lctx do
    if entry.userName == ident then
      matched := true
  if matched then pure () else pure ()
end Tactics
"#;
        let ua = units(src_a);
        let ub = units(src_b);
        let ea = unit(&ua, "Tactics::elab#check_bounds");
        let eb = unit(&ub, "Tactics::elab#verify_limits");
        assert!(joined(ea).contains("let some $l"), "{}", joined(ea));
        assert_eq!(ea.normalized_tokens, eb.normalized_tokens);
        assert_eq!(ea.literal_blake3, eb.literal_blake3);
    }

    #[test]
    fn analyzer_suppresses_redundant_statement_match_when_full_theorem_matches() {
        use crate::Analyzer;
        use crate::index::{AnalysisConfig, CrossRepoPolicy};

        let src_a = r#"
theorem add_comm_bound (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) : a + b ≤ b + c + c := by
  intro k
  simp [Nat.add_comm]
  omega
"#;
        let src_b = r#"
theorem sum_comm_bound (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x + y ≤ y + z + z := by
  intro m
  simp [Nat.add_comm]
  omega
"#;
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 8,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..Default::default()
        });
        analyzer.ingest_source_for_language(
            super::super::SourceLanguage::Lean,
            "r",
            "lean/A.lean",
            src_a,
        );
        analyzer.ingest_source_for_language(
            super::super::SourceLanguage::Lean,
            "r",
            "lean/B.lean",
            src_b,
        );
        let report = analyzer.finish();
        assert!(
            report
                .matches
                .iter()
                .any(|m| m.kind == UnitKind::Function && m.left.symbol == "add_comm_bound"),
            "expected full theorem match: {:?}",
            report.matches
        );
        assert!(
            !report
                .matches
                .iter()
                .any(|m| m.kind == UnitKind::Block && m.left.symbol.ends_with("#statement")),
            "redundant #statement block should be filtered when full theorem matches: {:?}",
            report.matches
        );
    }
}
