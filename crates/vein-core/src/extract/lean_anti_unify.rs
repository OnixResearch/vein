//! Pure, zero-I/O fail-closed literal anti-unification for Lean 4 declarations.
//!
//! Generalizes 2+ structurally identical (`literal_blake3`-matching) Lean 4
//! `theorem`/`lemma`/`def`/`abbrev` declarations whose tokens differ only in unambiguous
//! `Nat`, `Int`, `String`, or `Bool` literal constants outside pattern/binder positions.
//!
//! Repeated occurrences of the same literal tuple across a declaration (for instance, a
//! constant appearing in both a theorem's statement and its proof) share a single
//! generalized parameter `(p0 : T)`, keeping generalized theorem statements provable.

use std::collections::{BTreeMap, BTreeSet};

/// Default maximum number of distinct literal holes lifted by Lean anti-unification.
pub const DEFAULT_LEAN_MAX_PARAMS: usize = 4;

/// Unambiguous Lean 4 literal type inferred for an anti-unification hole.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize, serde::Deserialize,
)]
pub enum LeanLiteralType {
    Nat,
    Int,
    String,
    Bool,
}

impl LeanLiteralType {
    /// Canonical Lean 4 type identifier for this literal kind.
    pub fn lean_type_name(self) -> &'static str {
        match self {
            Self::Nat => "Nat",
            Self::Int => "Int",
            Self::String => "String",
            Self::Bool => "Bool",
        }
    }
}

/// One generalized literal parameter synthesized by Lean anti-unification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanHoleParam {
    /// Fresh parameter identifier (e.g. `"p0"`).
    pub name: String,
    /// Unambiguous Lean type of the hole (`Nat`, `Int`, `String`, `Bool`).
    pub lean_type: LeanLiteralType,
    /// Concrete literal argument for each input declaration, in member order.
    pub member_values: Vec<String>,
}

/// Successful anti-unification result for a group of 2+ near-clone Lean declarations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanAntiUnifyResult {
    /// Synthesized generalized declaration text (ready to place inside `namespace VeinShared`).
    pub generalized_decl: String,
    /// Synthesized hole parameters in deterministic left-to-right appearance order.
    pub holes: Vec<LeanHoleParam>,
    /// Per-member concrete literal argument lists, aligned with `holes`.
    pub member_args: Vec<Vec<String>>,
}

/// Lexical class of one byte-addressed Lean token.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SpanTokKind {
    Ident,
    Punct,
    Int,
    Float,
    Str,
    Char,
    InterpStr,
    Bool,
}

/// One Lean token with exact UTF-8 byte offsets into its source slice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SpanTok<'a> {
    pub kind: SpanTokKind,
    pub text: &'a str,
    pub canonical: &'a str,
    pub start: usize,
    pub end: usize,
}

/// Longest multi-character ASCII Lean 4 operators first.
const MULTI_OPS: &[&str] = &[
    "<->", "<*>", "<$>", "<|>", ">>=", "<;>", ":=", "=>", "->", "<-", "<=", ">=", "!=", "==", "&&",
    "||", "++", "::", "..", "|>", "<|", "/\\", "\\/", ">>", "<<", "``",
];

/// Lean 4 keywords and built-ins that are never treated as bound variables.
const LEAN_KEYWORDS: &[&str] = &[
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

/// Non-Nat/Int numeric types or algebraic typeclasses that make bare integer literals
/// ambiguous unless explicitly type-ascribed.
const OTHER_NUMERIC_TYPES: &[&str] = &[
    "UInt8",
    "UInt16",
    "UInt32",
    "UInt64",
    "USize",
    "Int8",
    "Int16",
    "Int32",
    "Int64",
    "ISize",
    "BitVec",
    "Fin",
    "Float",
    "Float32",
    "Rat",
    "Real",
    "ℚ",
    "ℝ",
    "OfNat",
    "Add",
    "Sub",
    "Mul",
    "Div",
    "Mod",
    "Ring",
    "CommRing",
    "Semiring",
    "Field",
    "LinearOrder",
    "HAdd",
    "HSub",
    "HMul",
    "HPow",
];

/// Tactics that expect a syntax-level numeral token rather than a `Nat` term expression.
const SYNTAX_NUMERAL_TACTICS: &[&str] = &[
    "nth_rw",
    "nth_rewrite",
    "rotate_left",
    "rotate_right",
    "congr",
    "iterate",
];

/// Declaration modifiers stripped before aligning declarations or emitting into `VeinShared`.
const DECL_MODIFIERS: &[&str] = &[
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

/// Strip leading `@[...]` attributes and visibility/elaboration modifiers from a declaration.
pub(crate) fn strip_leading_attrs_and_modifiers(raw: &str) -> &str {
    let mut rest = raw.trim_start();
    loop {
        if rest.starts_with("@[") {
            let Some(close) = find_matching_bracket_bytes(rest.as_bytes(), 1, b'[', b']') else {
                break;
            };
            rest = rest[close + 1..].trim_start();
            continue;
        }
        let mut stripped = false;
        for m in DECL_MODIFIERS {
            if let Some(after) = rest.strip_prefix(m)
                && after.starts_with(char::is_whitespace)
            {
                rest = after.trim_start();
                stripped = true;
                break;
            }
        }
        if !stripped {
            break;
        }
    }
    rest
}

/// Tokenize Lean 4 source into byte-addressed tokens (skipping whitespace and comments).
pub(crate) fn lex_lean_spans(src: &str) -> Vec<SpanTok<'_>> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut toks = Vec::new();
    let mut i = 0usize;

    while i < len {
        let Some(ch) = src[i..].chars().next() else {
            break;
        };
        if ch.is_whitespace() {
            i += ch.len_utf8();
            continue;
        }
        // Line comment `-- ...`
        if bytes[i] == b'-' && i + 1 < len && bytes[i + 1] == b'-' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment `/- ... -/`
        if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'-' {
            i += 2;
            let mut nesting = 1usize;
            while nesting > 0 && i < len {
                if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'-' {
                    i += 2;
                    nesting += 1;
                } else if bytes[i] == b'-' && i + 1 < len && bytes[i + 1] == b'/' {
                    i += 2;
                    nesting -= 1;
                } else {
                    i += 1;
                }
            }
            continue;
        }

        let start = i;

        // Interpolated string `s!"..."`, `m!"..."`, `f!"..."`
        if matches!(ch, 's' | 'm' | 'f')
            && i + 2 < len
            && bytes[i + 1] == b'!'
            && bytes[i + 2] == b'"'
        {
            i += 3;
            let mut brace_depth = 0usize;
            while i < len {
                if bytes[i] == b'\\' && brace_depth == 0 {
                    i = (i + 2).min(len);
                    continue;
                }
                if bytes[i] == b'{' {
                    brace_depth += 1;
                } else if bytes[i] == b'}' {
                    brace_depth = brace_depth.saturating_sub(1);
                } else if bytes[i] == b'"' && brace_depth == 0 {
                    i += 1;
                    break;
                }
                i += 1;
            }
            let text = &src[start..i];
            toks.push(SpanTok {
                kind: SpanTokKind::InterpStr,
                text,
                canonical: text,
                start,
                end: i,
            });
            continue;
        }

        // Raw string `r"..."`, `r#"..."#`
        if ch == 'r'
            && let Some(hashes) = raw_string_hashes_at(bytes, i)
        {
            i += 1 + hashes + 1;
            while i < len {
                if bytes[i] == b'"'
                    && i + hashes < len
                    && (1..=hashes).all(|k| bytes[i + k] == b'#')
                {
                    i += 1 + hashes;
                    break;
                }
                i += 1;
            }
            let text = &src[start..i];
            toks.push(SpanTok {
                kind: SpanTokKind::Str,
                text,
                canonical: text,
                start,
                end: i,
            });
            continue;
        }

        // Standard double-quoted string `"..."`
        if ch == '"' {
            i += 1;
            while i < len {
                if bytes[i] == b'\\' {
                    i = (i + 2).min(len);
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            let text = &src[start..i];
            toks.push(SpanTok {
                kind: SpanTokKind::Str,
                text,
                canonical: text,
                start,
                end: i,
            });
            continue;
        }

        // Character literal `'a'`, `'\n'`, `'\''`
        if ch == '\''
            && let Some(char_bytes) = char_lit_byte_len(&src[i..])
        {
            i += char_bytes;
            let text = &src[start..i];
            toks.push(SpanTok {
                kind: SpanTokKind::Char,
                text,
                canonical: text,
                start,
                end: i,
            });
            continue;
        }

        // Guillemet-escaped identifier `«...»`
        if ch == '«' {
            i += ch.len_utf8();
            while i < len {
                let Some(d) = src[i..].chars().next() else {
                    break;
                };
                i += d.len_utf8();
                if d == '»' {
                    break;
                }
            }
            let text = &src[start..i];
            toks.push(SpanTok {
                kind: SpanTokKind::Ident,
                text,
                canonical: text,
                start,
                end: i,
            });
            continue;
        }

        // Numeric literal or tuple projection `.1`
        if ch.is_ascii_digit() {
            let prev_is_dot = toks
                .last()
                .is_some_and(|t| t.kind == SpanTokKind::Punct && t.text == ".");
            if prev_is_dot {
                while i < len && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                let text = &src[start..i];
                toks.push(SpanTok {
                    kind: SpanTokKind::Ident,
                    text,
                    canonical: text,
                    start,
                    end: i,
                });
            } else {
                let (kind, end) = lex_number_span(src, start);
                i = end;
                let text = &src[start..i];
                toks.push(SpanTok {
                    kind,
                    text,
                    canonical: text,
                    start,
                    end: i,
                });
            }
            continue;
        }

        // Unicode syntax synonyms
        if let Some((kind, canonical)) = unicode_synonym(ch) {
            i += ch.len_utf8();
            toks.push(SpanTok {
                kind,
                text: &src[start..i],
                canonical,
                start,
                end: i,
            });
            continue;
        }

        // Identifiers & boolean literals
        if is_lean_ident_start(ch) {
            i += ch.len_utf8();
            while i < len {
                let Some(c) = src[i..].chars().next() else {
                    break;
                };
                let next_c = src[i + c.len_utf8()..].chars().next();
                if is_lean_ident_continue(c, next_c) {
                    i += c.len_utf8();
                } else {
                    break;
                }
            }
            let text = &src[start..i];
            let kind = if text == "true" || text == "false" {
                SpanTokKind::Bool
            } else {
                SpanTokKind::Ident
            };
            toks.push(SpanTok {
                kind,
                text,
                canonical: text,
                start,
                end: i,
            });
            continue;
        }

        // Operators and punctuation
        if let Some(&op) = MULTI_OPS.iter().find(|&&op| src[i..].starts_with(op)) {
            i += op.len();
            toks.push(SpanTok {
                kind: SpanTokKind::Punct,
                text: op,
                canonical: op,
                start,
                end: i,
            });
        } else {
            i += ch.len_utf8();
            let text = &src[start..i];
            toks.push(SpanTok {
                kind: SpanTokKind::Punct,
                text,
                canonical: text,
                start,
                end: i,
            });
        }
    }

    toks
}

/// Collect all parameter names bound in a Lean declaration header (explicit `(x : T)`,
/// implicit `{x : T}`, strict-implicit `⦃x : T⦄`, instance `[h : C]`, and bare params).
pub(crate) fn collect_header_binder_names(raw_decl: &str) -> BTreeSet<String> {
    let clean = strip_leading_attrs_and_modifiers(raw_decl);
    let toks = lex_lean_spans(clean);
    let Some(assign_idx) = find_top_level_punct_idx(&toks, ":=") else {
        return BTreeSet::new();
    };
    let header_start = skip_decl_head(&toks, assign_idx);
    let mut names = BTreeSet::new();
    let mut i = header_start;
    while i < assign_idx {
        let t = &toks[i];
        if t.kind == SpanTokKind::Punct && t.text == ":" {
            break;
        }
        if t.kind == SpanTokKind::Punct && matches!(t.text, "(" | "{" | "[" | "⦃") {
            let close = find_matching_tok_group(&toks, i, assign_idx);
            let inner_end = close.saturating_sub(1);
            let colon = find_punct_at_depth0(&toks, i + 1, inner_end, ":");
            let limit = if t.text == "[" {
                // In `[Inhabited α]` without `:`, there is no bound param name.
                match colon {
                    Some(c) => c,
                    None => i + 1,
                }
            } else {
                colon.unwrap_or(inner_end)
            };
            for tok in &toks[i + 1..limit] {
                if is_bindable_ident(tok) {
                    names.insert(tok.text.to_owned());
                }
            }
            i = close;
            continue;
        }
        if is_bindable_ident(t) {
            names.insert(t.text.to_owned());
        }
        i += 1;
    }
    names
}

/// Convenience wrapper for anti-unifying two Lean declarations.
pub fn anti_unify_lean_pair(
    left: &str,
    right: &str,
    shared_name: &str,
    max_params: usize,
) -> Result<LeanAntiUnifyResult, String> {
    let left_name = extract_decl_name(left).unwrap_or("left");
    let right_name = extract_decl_name(right).unwrap_or("right");
    anti_unify_lean_decls(
        &[left, right],
        &[left_name, right_name],
        shared_name,
        max_params,
    )
}

/// Attempt fail-closed literal anti-unification over 2+ near-clone Lean declarations.
///
/// `decl_texts` are the raw declaration sources, `orig_names` are their declared names,
/// `shared_name` is the target name for the synthesized generalized declaration, and
/// `max_params` bounds the number of distinct literal holes.
pub fn anti_unify_lean_decls(
    decl_texts: &[&str],
    orig_names: &[&str],
    shared_name: &str,
    max_params: usize,
) -> Result<LeanAntiUnifyResult, String> {
    if decl_texts.len() < 2 {
        return Err("anti-unification requires at least 2 declarations".to_owned());
    }
    if decl_texts.len() != orig_names.len() {
        return Err("declaration texts and names length mismatch".to_owned());
    }
    if max_params == 0 {
        return Err("max_params must be at least 1".to_owned());
    }
    if shared_name.is_empty() || shared_name.contains('.') {
        return Err(format!("invalid shared declaration name `{shared_name}`"));
    }

    let cleaned: Vec<&str> = decl_texts
        .iter()
        .map(|s| strip_leading_attrs_and_modifiers(s))
        .collect();
    let token_lists: Vec<Vec<SpanTok<'_>>> = cleaned.iter().map(|s| lex_lean_spans(s)).collect();

    let base_toks = &token_lists[0];
    if base_toks.len() < 4 {
        return Err("declaration is too short to anti-unify".to_owned());
    }
    let base_kw_fam = decl_kw_family(base_toks[0].text)
        .ok_or_else(|| format!("unsupported declaration keyword `{}`", base_toks[0].text))?;
    if base_toks[1].kind != SpanTokKind::Ident {
        return Err("missing declaration name identifier".to_owned());
    }
    if base_toks.get(2).is_some_and(|t| {
        t.kind == SpanTokKind::Punct
            && t.text == "."
            && !base_toks
                .get(3)
                .is_some_and(|n| n.kind == SpanTokKind::Punct && n.text == "{")
    }) {
        return Err("dotted declaration names cannot be automatically anti-unified".to_owned());
    }

    let assign_idx = find_top_level_punct_idx(base_toks, ":=")
        .ok_or_else(|| "declaration has no top-level `:=` body".to_owned())?;

    for (m_idx, toks) in token_lists.iter().enumerate().skip(1) {
        if toks.len() != base_toks.len() {
            return Err(format!(
                "member {m_idx} has differing token count ({} vs {})",
                toks.len(),
                base_toks.len()
            ));
        }
        let fam = decl_kw_family(toks[0].text)
            .ok_or_else(|| format!("unsupported declaration keyword `{}`", toks[0].text))?;
        if fam != base_kw_fam {
            return Err(format!(
                "declarations have incompatible kinds (`{}` vs `{}`)",
                base_toks[0].text, toks[0].text
            ));
        }
        if find_top_level_punct_idx(toks, ":=") != Some(assign_idx) {
            return Err("declarations do not align at top-level `:=`".to_owned());
        }
    }

    // Reject self-recursive declarations: lifting parameters changes call arity.
    for (m_idx, toks) in token_lists.iter().enumerate() {
        let name = orig_names[m_idx];
        for (ti, tok) in toks.iter().enumerate().skip(2) {
            let after_dot = toks[ti - 1].kind == SpanTokKind::Punct && toks[ti - 1].text == ".";
            if !after_dot && tok.kind == SpanTokKind::Ident && tok.text == name {
                return Err(format!(
                    "recursive declaration `{name}` cannot be automatically anti-unified"
                ));
            }
        }
    }

    // Collect bound-variable positions in member 0 so we can enforce strict alpha-equivalence
    // for identifiers while permitting parameter/local renaming.
    let bound_positions = compute_bound_var_positions(base_toks, assign_idx);
    for (m_idx, toks) in token_lists.iter().enumerate().skip(1) {
        let other_bound = compute_bound_var_positions(toks, assign_idx);
        if other_bound != bound_positions {
            return Err(format!(
                "member {m_idx} has differing binder structure and cannot be anti-unified"
            ));
        }
    }

    // Verify token-by-token structural alignment and collect literal-divergence positions.
    let mut diverging_positions: Vec<usize> = Vec::new();
    let mut fwd_alpha: Vec<BTreeMap<&str, &str>> = vec![BTreeMap::new(); token_lists.len()];
    let mut rev_alpha: Vec<BTreeMap<&str, &str>> = vec![BTreeMap::new(); token_lists.len()];

    for i in 2..base_toks.len() {
        let t0 = &base_toks[i];
        let mut all_same = true;
        for toks in token_lists.iter().skip(1) {
            if toks[i].kind != t0.kind || toks[i].canonical != t0.canonical {
                all_same = false;
                break;
            }
        }

        if all_same {
            // Even when two bound names happen to spell the same identifier, record the
            // binding correspondence so an inconsistent rename elsewhere is caught.
            if bound_positions.contains(&i) && t0.kind == SpanTokKind::Ident {
                for m_idx in 1..token_lists.len() {
                    let tm = token_lists[m_idx][i].text;
                    record_alpha_pair(&mut fwd_alpha[m_idx], &mut rev_alpha[m_idx], t0.text, tm)?;
                }
            }
            continue;
        }

        // Case 1: alpha-renamed bound variable.
        if bound_positions.contains(&i)
            && t0.kind == SpanTokKind::Ident
            && token_lists
                .iter()
                .skip(1)
                .all(|toks| toks[i].kind == SpanTokKind::Ident)
        {
            for m_idx in 1..token_lists.len() {
                let tm = token_lists[m_idx][i].text;
                record_alpha_pair(&mut fwd_alpha[m_idx], &mut rev_alpha[m_idx], t0.text, tm)?;
            }
            continue;
        }

        // Case 2: literal divergence (all members must be supported literals of the same kind).
        if is_supported_literal_kind(t0.kind)
            && token_lists
                .iter()
                .skip(1)
                .all(|toks| toks[i].kind == t0.kind)
        {
            diverging_positions.push(i);
            continue;
        }

        let other = token_lists
            .iter()
            .skip(1)
            .find(|toks| toks[i].canonical != t0.canonical || toks[i].kind != t0.kind)
            .map(|toks| toks[i].text)
            .unwrap_or(t0.text);
        return Err(format!(
            "declarations differ in non-parameterizable token `{}` vs `{other}`",
            t0.text
        ));
    }

    if diverging_positions.is_empty() {
        return Err("declarations have no literal differences to parameterize".to_owned());
    }

    // Precompute forbidden positions (patterns, binders, default values, syntax-numeral tactics)
    // and header parameter types for unambiguous integer literal typing.
    let forbidden = compute_forbidden_literal_positions(base_toks, assign_idx);
    let param_types = extract_simple_param_types(base_toks, assign_idx);
    let numeric_ctx = analyze_numeric_context(base_toks);

    // Collect existing identifiers in member 0 so fresh hole names `p0`, `p1`, ... never shadow.
    let existing_idents: BTreeSet<&str> = base_toks
        .iter()
        .filter(|t| t.kind == SpanTokKind::Ident)
        .map(|t| t.text)
        .collect();

    let mut holes: Vec<LeanHoleParam> = Vec::new();
    let mut hole_key_to_idx: BTreeMap<(LeanLiteralType, Vec<String>), usize> = BTreeMap::new();
    let mut span_replacements: Vec<(usize, usize, String)> = Vec::new();
    let mut next_param_num = 0usize;

    for pos in diverging_positions {
        let t0 = &base_toks[pos];
        if let Some(reason) = forbidden.get(&pos) {
            return Err(format!(
                "literal hole `{}` cannot be lifted: {reason}",
                t0.text
            ));
        }
        let lean_type = infer_literal_type(base_toks, pos, &param_types, &numeric_ctx)?;
        let member_values: Vec<String> = token_lists
            .iter()
            .map(|toks| toks[pos].text.to_owned())
            .collect();
        let key = (lean_type, member_values.clone());

        let hole_idx = if let Some(&idx) = hole_key_to_idx.get(&key) {
            idx
        } else {
            if holes.len() >= max_params {
                return Err(format!(
                    "anti-unification requires more than {max_params} distinct literal hole(s)"
                ));
            }
            let param_name = allocate_fresh_param_name(&existing_idents, &mut next_param_num);
            let idx = holes.len();
            holes.push(LeanHoleParam {
                name: param_name,
                lean_type,
                member_values,
            });
            hole_key_to_idx.insert(key, idx);
            idx
        };

        span_replacements.push((t0.start, t0.end, holes[hole_idx].name.clone()));
    }

    // Build synthesized generalized declaration from cleaned[0]:
    // 1. Rename declaration name -> `shared_name`
    // 2. Insert `(p0 : T0) (p1 : T1) ...` right after declaration name + optional `.{u, v}`
    // 3. Substitute every diverging literal token span with its hole parameter name
    let clean0 = cleaned[0];
    let name_tok = &base_toks[1];
    let header_insert_idx = skip_decl_head(base_toks, assign_idx);
    let hole_binders: String = holes
        .iter()
        .map(|h| format!("({} : {})", h.name, h.lean_type.lean_type_name()))
        .collect::<Vec<_>>()
        .join(" ");

    if header_insert_idx == 2 {
        // No universe params: replace name token directly with `<shared_name> (p0 : T0) ...`
        span_replacements.push((
            name_tok.start,
            name_tok.end,
            format!("{shared_name} {hole_binders}"),
        ));
    } else {
        // Universe params `.{u, v}` follow name: rename name, insert binders right after `}`.
        span_replacements.push((name_tok.start, name_tok.end, shared_name.to_owned()));
        let insert_byte = base_toks[header_insert_idx - 1].end;
        span_replacements.push((insert_byte, insert_byte, format!(" {hole_binders}")));
    }

    let generalized_decl = apply_local_replacements(clean0, span_replacements)?;

    let member_args: Vec<Vec<String>> = (0..decl_texts.len())
        .map(|m_idx| {
            holes
                .iter()
                .map(|h| h.member_values[m_idx].clone())
                .collect()
        })
        .collect();

    Ok(LeanAntiUnifyResult {
        generalized_decl,
        holes,
        member_args,
    })
}

fn extract_decl_name(raw: &str) -> Option<&str> {
    let clean = strip_leading_attrs_and_modifiers(raw);
    let toks = lex_lean_spans(clean);
    if toks.len() >= 2
        && decl_kw_family(toks[0].text).is_some()
        && toks[1].kind == SpanTokKind::Ident
    {
        Some(toks[1].text)
    } else {
        None
    }
}

fn decl_kw_family(kw: &str) -> Option<&'static str> {
    match kw {
        "theorem" | "lemma" => Some("theorem"),
        "def" => Some("def"),
        "abbrev" => Some("abbrev"),
        _ => None,
    }
}

fn is_supported_literal_kind(kind: SpanTokKind) -> bool {
    matches!(
        kind,
        SpanTokKind::Int | SpanTokKind::Str | SpanTokKind::Bool
    )
}

fn record_alpha_pair<'a>(
    fwd: &mut BTreeMap<&'a str, &'a str>,
    rev: &mut BTreeMap<&'a str, &'a str>,
    left: &'a str,
    right: &'a str,
) -> Result<(), String> {
    if let Some(&prev) = fwd.get(left)
        && prev != right
    {
        return Err(format!(
            "inconsistent bound variable renaming: `{left}` maps to both `{prev}` and `{right}`"
        ));
    }
    if let Some(&prev) = rev.get(right)
        && prev != left
    {
        return Err(format!(
            "inconsistent bound variable renaming: `{right}` maps from both `{prev}` and `{left}`"
        ));
    }
    fwd.insert(left, right);
    rev.insert(right, left);
    Ok(())
}

/// Find token indices that refer to variables bound within the declaration (header params
/// and local binders `let`/`have`/`fun`/`forall`/`exists`/`intro`/`rintro`/`obtain`/`| pat =>`).
fn compute_bound_var_positions(toks: &[SpanTok<'_>], assign_idx: usize) -> BTreeSet<usize> {
    let mut bound_names: BTreeSet<&str> = BTreeSet::new();
    let mut positions: BTreeSet<usize> = BTreeSet::new();

    // 1. Header parameter binders before top-level `:` or `:=`.
    let header_start = skip_decl_head(toks, assign_idx);
    let mut i = header_start;
    while i < assign_idx {
        let t = &toks[i];
        if t.kind == SpanTokKind::Punct && t.text == ":" {
            break;
        }
        if t.kind == SpanTokKind::Punct && matches!(t.text, "(" | "{" | "[" | "⦃") {
            let close = find_matching_tok_group(toks, i, assign_idx);
            let inner_end = close.saturating_sub(1);
            let colon = find_punct_at_depth0(toks, i + 1, inner_end, ":");
            let limit = if t.text == "[" {
                colon.unwrap_or(i + 1)
            } else {
                colon.unwrap_or(inner_end)
            };
            for (k, tok) in toks.iter().enumerate().take(limit).skip(i + 1) {
                if is_bindable_ident(tok) {
                    bound_names.insert(tok.text);
                    positions.insert(k);
                }
            }
            // Mark references to previously bound params inside this binder's type annotation.
            if let Some(c) = colon {
                mark_bound_refs(toks, c + 1, inner_end, &bound_names, &mut positions);
            }
            i = close;
            continue;
        }
        if is_bindable_ident(t) {
            bound_names.insert(t.text);
            positions.insert(i);
        }
        i += 1;
    }

    // 2. Scan remaining tokens (return type + body) tracking local binders.
    let mut j = i;
    while j < toks.len() {
        let t = &toks[j];
        let after_dot = j > 0 && toks[j - 1].kind == SpanTokKind::Punct && toks[j - 1].text == ".";

        if !after_dot && t.kind == SpanTokKind::Ident {
            match t.canonical {
                "let" | "have" => {
                    // `let x [: T] := ...` or `have h [: P] := ...`
                    if let Some(next) = toks.get(j + 1)
                        && is_bindable_ident(next)
                    {
                        bound_names.insert(next.text);
                        positions.insert(j + 1);
                    }
                    j += 1;
                    continue;
                }
                "fun" | "forall" | "exists" => {
                    let stop_punct = if t.canonical == "fun" { "=>" } else { "," };
                    let mut k = j + 1;
                    while k < toks.len() {
                        if toks[k].kind == SpanTokKind::Punct && toks[k].text == stop_punct {
                            break;
                        }
                        if toks[k].kind == SpanTokKind::Punct
                            && matches!(toks[k].text, "(" | "{" | "[" | "⦃")
                        {
                            let close = find_matching_tok_group(toks, k, toks.len());
                            let inner_end = close.saturating_sub(1);
                            let colon = find_punct_at_depth0(toks, k + 1, inner_end, ":");
                            let limit = colon.unwrap_or(inner_end);
                            for (p, tok) in toks.iter().enumerate().take(limit).skip(k + 1) {
                                if is_bindable_ident(tok) {
                                    bound_names.insert(tok.text);
                                    positions.insert(p);
                                }
                            }
                            if let Some(c) = colon {
                                mark_bound_refs(
                                    toks,
                                    c + 1,
                                    inner_end,
                                    &bound_names,
                                    &mut positions,
                                );
                            }
                            k = close;
                            continue;
                        }
                        if toks[k].kind == SpanTokKind::Punct && toks[k].text == ":" {
                            break;
                        }
                        if is_bindable_ident(&toks[k]) {
                            bound_names.insert(toks[k].text);
                            positions.insert(k);
                        }
                        k += 1;
                    }
                    j = k;
                    continue;
                }
                "intro" | "intros" | "rintro" => {
                    let mut k = j + 1;
                    while k < toks.len()
                        && is_bindable_ident(&toks[k])
                        && !is_tactic_starter(toks[k].text)
                    {
                        bound_names.insert(toks[k].text);
                        positions.insert(k);
                        k += 1;
                    }
                    j = k;
                    continue;
                }
                _ => {}
            }
        }

        if !after_dot && t.kind == SpanTokKind::Ident && bound_names.contains(t.text) {
            positions.insert(j);
        }
        j += 1;
    }

    positions
}

fn mark_bound_refs<'a>(
    toks: &[SpanTok<'a>],
    start: usize,
    end: usize,
    bound_names: &BTreeSet<&'a str>,
    positions: &mut BTreeSet<usize>,
) {
    for k in start..end {
        let after_dot = k > 0 && toks[k - 1].kind == SpanTokKind::Punct && toks[k - 1].text == ".";
        if !after_dot && toks[k].kind == SpanTokKind::Ident && bound_names.contains(toks[k].text) {
            positions.insert(k);
        }
    }
}

/// Compute token indices where a literal MUST NOT be lifted into a parameter, mapped to
/// a descriptive reason for fail-closed reporting.
fn compute_forbidden_literal_positions(
    toks: &[SpanTok<'_>],
    assign_idx: usize,
) -> BTreeMap<usize, &'static str> {
    let mut forbidden: BTreeMap<usize, &'static str> = BTreeMap::new();

    // 1. After `.` (member / projection) or after syntax-numeral tactic keywords.
    for i in 1..toks.len() {
        let prev = &toks[i - 1];
        if prev.kind == SpanTokKind::Punct && prev.text == "." {
            forbidden.insert(i, "literal appears after `.` projection");
        } else if prev.kind == SpanTokKind::Ident && SYNTAX_NUMERAL_TACTICS.contains(&prev.text) {
            forbidden.insert(i, "literal appears as a syntax-level tactic numeral");
        }
    }

    // 2. Header binder positions: binder LHS (before `:`) and binder default values (after `:=`).
    let header_start = skip_decl_head(toks, assign_idx);
    let mut i = header_start;
    while i < assign_idx {
        let t = &toks[i];
        if t.kind == SpanTokKind::Punct && t.text == ":" {
            break;
        }
        if t.kind == SpanTokKind::Punct && matches!(t.text, "(" | "{" | "[" | "⦃") {
            let close = find_matching_tok_group(toks, i, assign_idx);
            let inner_end = close.saturating_sub(1);
            let colon = find_punct_at_depth0(toks, i + 1, inner_end, ":");
            let default_assign = find_punct_at_depth0(toks, i + 1, inner_end, ":=");
            let lhs_end = colon.or(default_assign).unwrap_or(inner_end);
            for k in i + 1..lhs_end {
                forbidden.insert(k, "literal appears inside a declaration binder position");
            }
            if let Some(def_pos) = default_assign {
                for k in def_pos + 1..inner_end {
                    forbidden.insert(k, "literal appears inside a default parameter binder");
                }
            }
            i = close;
            continue;
        }
        forbidden.insert(i, "literal appears inside a declaration binder position");
        i += 1;
    }

    // 3. Match / cases / induction / fun pattern arms: `| <pattern> =>`.
    for i in 0..toks.len() {
        if toks[i].kind == SpanTokKind::Punct
            && toks[i].text == "|"
            && let Some(arrow) = find_pattern_arm_arrow(toks, i + 1)
        {
            for k in i + 1..arrow {
                forbidden.insert(k, "literal appears inside a pattern-matching arm");
            }
        }
    }

    // 4. `let` / `have` LHS patterns before `:` or `:=`, and `fun` binder LHS before `=>`.
    for i in 0..toks.len() {
        if toks[i].kind != SpanTokKind::Ident {
            continue;
        }
        let after_dot = i > 0 && toks[i - 1].kind == SpanTokKind::Punct && toks[i - 1].text == ".";
        if after_dot {
            continue;
        }
        match toks[i].canonical {
            "let" | "have" => {
                let mut k = i + 1;
                let mut depth = 0usize;
                while k < toks.len() {
                    let tk = &toks[k];
                    if tk.kind == SpanTokKind::Punct {
                        if matches!(tk.text, "(" | "[" | "{" | "⦃") {
                            depth += 1;
                        } else if matches!(tk.text, ")" | "]" | "}" | "⦄") {
                            if depth == 0 {
                                break;
                            }
                            depth -= 1;
                        } else if depth == 0 && matches!(tk.text, ":" | ":=") {
                            break;
                        }
                    }
                    forbidden.insert(k, "literal appears in a `let`/`have` binder pattern");
                    k += 1;
                }
            }
            "fun" => {
                let mut k = i + 1;
                while k < toks.len() {
                    let tk = &toks[k];
                    if tk.kind == SpanTokKind::Punct && matches!(tk.text, "=>" | "|") {
                        break;
                    }
                    if tk.kind == SpanTokKind::Punct && matches!(tk.text, "(" | "{" | "[" | "⦃") {
                        let close = find_matching_tok_group(toks, k, toks.len());
                        let inner_end = close.saturating_sub(1);
                        let colon = find_punct_at_depth0(toks, k + 1, inner_end, ":");
                        let limit = colon.unwrap_or(inner_end);
                        for p in k + 1..limit {
                            forbidden.insert(p, "literal appears in a `fun` binder pattern");
                        }
                        k = close;
                        continue;
                    }
                    forbidden.insert(k, "literal appears in a `fun` binder pattern");
                    k += 1;
                }
            }
            _ => {}
        }
    }

    forbidden
}

/// If `toks[start..]` starts a match-arm pattern ending with `=>` at depth 0 (before any
/// `;`, `:=`, `|`, or unmatched closer), return the token index of that `=>`.
fn find_pattern_arm_arrow(toks: &[SpanTok<'_>], start: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut k = start;
    while k < toks.len() {
        let t = &toks[k];
        if t.kind == SpanTokKind::Punct {
            match t.text {
                "(" | "[" | "{" | "⦃" | "⟨" => depth += 1,
                ")" | "]" | "}" | "⦄" | "⟩" => {
                    if depth == 0 {
                        return None;
                    }
                    depth -= 1;
                }
                "=>" if depth == 0 => return Some(k),
                "|" | ";" | ":=" if depth == 0 => return None,
                _ => {}
            }
        }
        k += 1;
    }
    None
}

/// Extract simple `Nat` / `Int` types for header parameters `(n : Nat)` / `(x : Int)`.
fn extract_simple_param_types<'a>(
    toks: &[SpanTok<'a>],
    assign_idx: usize,
) -> BTreeMap<&'a str, LeanLiteralType> {
    let mut map = BTreeMap::new();
    let header_start = skip_decl_head(toks, assign_idx);
    let mut i = header_start;
    while i < assign_idx {
        let t = &toks[i];
        if t.kind == SpanTokKind::Punct && t.text == ":" {
            break;
        }
        if t.kind == SpanTokKind::Punct && matches!(t.text, "(" | "{" | "⦃") {
            let close = find_matching_tok_group(toks, i, assign_idx);
            let inner_end = close.saturating_sub(1);
            if let Some(colon) = find_punct_at_depth0(toks, i + 1, inner_end, ":") {
                let ty_slice = &toks[colon + 1..inner_end];
                if ty_slice.len() == 1 {
                    let ty_opt = match ty_slice[0].text {
                        "Nat" | "ℕ" => Some(LeanLiteralType::Nat),
                        "Int" | "ℤ" => Some(LeanLiteralType::Int),
                        "String" => Some(LeanLiteralType::String),
                        "Bool" => Some(LeanLiteralType::Bool),
                        _ => None,
                    };
                    if let Some(ty) = ty_opt {
                        for tok in &toks[i + 1..colon] {
                            if is_bindable_ident(tok) {
                                map.insert(tok.text, ty);
                            }
                        }
                    }
                }
            }
            i = close;
            continue;
        }
        i += 1;
    }
    map
}

struct NumericContext {
    has_nat: bool,
    has_int: bool,
    has_other_numeric: bool,
    has_type_var_binder: bool,
}

fn analyze_numeric_context(toks: &[SpanTok<'_>]) -> NumericContext {
    let mut ctx = NumericContext {
        has_nat: false,
        has_int: false,
        has_other_numeric: false,
        has_type_var_binder: false,
    };
    for (i, t) in toks.iter().enumerate() {
        if t.kind != SpanTokKind::Ident {
            continue;
        }
        let after_dot = i > 0 && toks[i - 1].kind == SpanTokKind::Punct && toks[i - 1].text == ".";
        if after_dot {
            if matches!(t.text, "length" | "size") {
                ctx.has_nat = true;
            }
            continue;
        }
        match t.text {
            "Nat" | "ℕ" => ctx.has_nat = true,
            "Int" | "ℤ" => ctx.has_int = true,
            "Type" | "Sort" => ctx.has_type_var_binder = true,
            other if OTHER_NUMERIC_TYPES.contains(&other) => ctx.has_other_numeric = true,
            _ => {}
        }
    }
    ctx
}

fn infer_literal_type(
    toks: &[SpanTok<'_>],
    pos: usize,
    param_types: &BTreeMap<&str, LeanLiteralType>,
    ctx: &NumericContext,
) -> Result<LeanLiteralType, String> {
    match toks[pos].kind {
        SpanTokKind::Str => Ok(LeanLiteralType::String),
        SpanTokKind::Bool => Ok(LeanLiteralType::Bool),
        SpanTokKind::Int => infer_int_literal_type(toks, pos, param_types, ctx),
        _ => Err(format!(
            "unsupported literal token `{}` for Lean anti-unification",
            toks[pos].text
        )),
    }
}

fn infer_int_literal_type(
    toks: &[SpanTok<'_>],
    pos: usize,
    param_types: &BTreeMap<&str, LeanLiteralType>,
    ctx: &NumericContext,
) -> Result<LeanLiteralType, String> {
    // 1. Explicit type ascription `(lit : T)`
    if pos > 0
        && toks[pos - 1].kind == SpanTokKind::Punct
        && toks[pos - 1].text == "("
        && toks
            .get(pos + 1)
            .is_some_and(|t| t.kind == SpanTokKind::Punct && t.text == ":")
        && let Some(ty_tok) = toks.get(pos + 2)
        && toks
            .get(pos + 3)
            .is_some_and(|t| t.kind == SpanTokKind::Punct && t.text == ")")
    {
        return match ty_tok.text {
            "Nat" | "ℕ" => Ok(LeanLiteralType::Nat),
            "Int" | "ℤ" => Ok(LeanLiteralType::Int),
            other => Err(format!(
                "integer literal `{}` has unsupported explicit type `{other}`",
                toks[pos].text
            )),
        };
    }

    // 2. Check if preceded by unary `-` (cannot be `Nat`).
    let is_unary_minus = pos > 0
        && toks[pos - 1].kind == SpanTokKind::Punct
        && toks[pos - 1].text == "-"
        && (pos == 1 || is_expr_prefix_tok(&toks[pos - 2]));

    if ctx.has_other_numeric {
        return Err(format!(
            "cannot unambiguously type integer literal `{}` in presence of non-Nat/Int numeric types",
            toks[pos].text
        ));
    }

    // 3. Local operand hint from adjacent binary operator (`x + 5`, `5 < xs.length`, etc.).
    let local_hint = infer_local_binary_operand_hint(toks, pos, param_types);

    if is_unary_minus {
        if local_hint == Some(LeanLiteralType::Int) || (ctx.has_int && !ctx.has_nat) {
            return Ok(LeanLiteralType::Int);
        }
        return Err(format!(
            "cannot unambiguously determine signed type for negated integer literal `-{}`",
            toks[pos].text
        ));
    }

    if let Some(hint) = local_hint {
        return Ok(hint);
    }

    if ctx.has_nat && !ctx.has_int {
        return Ok(LeanLiteralType::Nat);
    }
    if ctx.has_int && !ctx.has_nat {
        return Ok(LeanLiteralType::Int);
    }
    if !ctx.has_nat && !ctx.has_int {
        if ctx.has_type_var_binder {
            return Err(format!(
                "integer literal `{}` in polymorphic declaration has ambiguous numeric type",
                toks[pos].text
            ));
        }
        // Lean 4 defaults bare integer literals with no other numeric type in scope to `Nat`.
        return Ok(LeanLiteralType::Nat);
    }

    Err(format!(
        "ambiguous integer literal `{}`: declaration mixes `Nat` and `Int` contexts",
        toks[pos].text
    ))
}

fn is_expr_prefix_tok(tok: &SpanTok<'_>) -> bool {
    match tok.kind {
        SpanTokKind::Punct => matches!(
            tok.text,
            "(" | "["
                | "{"
                | ","
                | ":="
                | "=>"
                | "="
                | "=="
                | "!="
                | "<"
                | "<="
                | ">"
                | ">="
                | "+"
                | "-"
                | "*"
                | "/"
                | "%"
                | ":"
                | ";"
        ),
        SpanTokKind::Ident => matches!(
            tok.canonical,
            "then" | "else" | "return" | "if" | "do" | "in" | "by"
        ),
        _ => false,
    }
}

fn infer_local_binary_operand_hint(
    toks: &[SpanTok<'_>],
    pos: usize,
    param_types: &BTreeMap<&str, LeanLiteralType>,
) -> Option<LeanLiteralType> {
    let mut hints = BTreeSet::new();
    // Look left: `<operand> <binop> <lit>`
    if pos >= 2
        && is_numeric_binop(&toks[pos - 1])
        && let Some(ty) = operand_type_ending_at(toks, pos - 2, param_types)
    {
        hints.insert(ty);
    }
    // Look right: `<lit> <binop> <operand>`
    if pos + 2 < toks.len()
        && is_numeric_binop(&toks[pos + 1])
        && let Some(ty) = operand_type_starting_at(toks, pos + 2, param_types)
    {
        hints.insert(ty);
    }
    if hints.len() == 1 {
        hints.into_iter().next()
    } else {
        None
    }
}

fn is_numeric_binop(tok: &SpanTok<'_>) -> bool {
    tok.kind == SpanTokKind::Punct
        && matches!(
            tok.canonical,
            "+" | "-" | "*" | "/" | "%" | "<" | "<=" | ">" | ">=" | "=" | "==" | "!="
        )
}

fn operand_type_ending_at(
    toks: &[SpanTok<'_>],
    idx: usize,
    param_types: &BTreeMap<&str, LeanLiteralType>,
) -> Option<LeanLiteralType> {
    let t = &toks[idx];
    if t.kind != SpanTokKind::Ident {
        return None;
    }
    let after_dot =
        idx > 0 && toks[idx - 1].kind == SpanTokKind::Punct && toks[idx - 1].text == ".";
    if after_dot {
        if matches!(t.text, "length" | "size") {
            return Some(LeanLiteralType::Nat);
        }
        return None;
    }
    param_types
        .get(t.text)
        .copied()
        .filter(|ty| matches!(ty, LeanLiteralType::Nat | LeanLiteralType::Int))
}

fn operand_type_starting_at(
    toks: &[SpanTok<'_>],
    idx: usize,
    param_types: &BTreeMap<&str, LeanLiteralType>,
) -> Option<LeanLiteralType> {
    let t = &toks[idx];
    if t.kind != SpanTokKind::Ident {
        return None;
    }
    if toks
        .get(idx + 1)
        .is_some_and(|p| p.kind == SpanTokKind::Punct && p.text == ".")
        && toks
            .get(idx + 2)
            .is_some_and(|m| m.kind == SpanTokKind::Ident && matches!(m.text, "length" | "size"))
    {
        return Some(LeanLiteralType::Nat);
    }
    param_types
        .get(t.text)
        .copied()
        .filter(|ty| matches!(ty, LeanLiteralType::Nat | LeanLiteralType::Int))
}

fn allocate_fresh_param_name(existing_idents: &BTreeSet<&str>, next_num: &mut usize) -> String {
    loop {
        let cand = format!("p{}", *next_num);
        *next_num += 1;
        if !existing_idents.contains(cand.as_str()) {
            return cand;
        }
    }
}

fn apply_local_replacements(
    src: &str,
    mut replacements: Vec<(usize, usize, String)>,
) -> Result<String, String> {
    replacements.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
    let mut out = src.to_owned();
    let mut prev_start = usize::MAX;
    for (start, end, repl) in replacements {
        if start > end || end > out.len() || end > prev_start {
            return Err("overlapping byte spans during Lean anti-unification synthesis".to_owned());
        }
        let needs_left_space = start > 0
            && !repl.starts_with(' ')
            && out[..start]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_')
            && repl
                .chars()
                .next()
                .is_some_and(|c| c.is_alphanumeric() || c == '_');
        let needs_right_space = end < out.len()
            && !repl.ends_with(' ')
            && repl
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_')
            && out[end..]
                .chars()
                .next()
                .is_some_and(|c| c.is_alphanumeric() || c == '_');
        let mut padded = String::new();
        if needs_left_space {
            padded.push(' ');
        }
        padded.push_str(&repl);
        if needs_right_space {
            padded.push(' ');
        }
        out.replace_range(start..end, &padded);
        prev_start = start;
    }
    Ok(out)
}

fn skip_decl_head(toks: &[SpanTok<'_>], limit: usize) -> usize {
    let mut i = 2.min(limit);
    // Optional universe level parameters `.{u, v}`
    if i + 1 < limit
        && toks[i].kind == SpanTokKind::Punct
        && toks[i].text == "."
        && toks[i + 1].kind == SpanTokKind::Punct
        && toks[i + 1].text == "{"
    {
        i = find_matching_tok_group(toks, i + 1, limit);
    }
    i
}

fn find_top_level_punct_idx(toks: &[SpanTok<'_>], punct: &str) -> Option<usize> {
    find_punct_at_depth0(toks, 0, toks.len(), punct)
}

fn find_punct_at_depth0(
    toks: &[SpanTok<'_>],
    start: usize,
    end: usize,
    punct: &str,
) -> Option<usize> {
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate().take(end).skip(start) {
        if t.kind == SpanTokKind::Punct {
            match t.text {
                "(" | "[" | "{" | "⦃" | "⟨" => depth += 1,
                ")" | "]" | "}" | "⦄" | "⟩" => depth = depth.saturating_sub(1),
                p if depth == 0 && p == punct => return Some(i),
                _ => {}
            }
        }
    }
    None
}

fn find_matching_tok_group(toks: &[SpanTok<'_>], start: usize, limit: usize) -> usize {
    let open = toks[start].text;
    let close = match open {
        "(" => ")",
        "[" => "]",
        "{" => "}",
        "⦃" => "⦄",
        "⟨" => "⟩",
        _ => return (start + 1).min(limit),
    };
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate().take(limit).skip(start) {
        if t.kind == SpanTokKind::Punct {
            if t.text == open {
                depth += 1;
            } else if t.text == close {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return i + 1;
                }
            }
        }
    }
    limit
}

fn find_matching_bracket_bytes(bytes: &[u8], start: usize, open: u8, close: u8) -> Option<usize> {
    let mut depth = 0usize;
    for (i, &b) in bytes.iter().enumerate().skip(start) {
        if b == open {
            depth += 1;
        } else if b == close {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

fn is_bindable_ident(tok: &SpanTok<'_>) -> bool {
    tok.kind == SpanTokKind::Ident
        && tok.text != "_"
        && !LEAN_KEYWORDS.contains(&tok.text)
        && !tok
            .text
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase())
}

fn is_tactic_starter(word: &str) -> bool {
    matches!(
        word,
        "simp"
            | "simp_all"
            | "dsimp"
            | "rw"
            | "rwa"
            | "omega"
            | "decide"
            | "rfl"
            | "exact"
            | "apply"
            | "refine"
            | "constructor"
            | "cases"
            | "induction"
            | "intro"
            | "intros"
            | "rintro"
            | "have"
            | "let"
            | "show"
            | "suffices"
            | "assumption"
            | "contradiction"
            | "trivial"
            | "aesop"
            | "ring"
            | "linarith"
            | "grind"
            | "bv_decide"
    )
}

fn raw_string_hashes_at(bytes: &[u8], start: usize) -> Option<usize> {
    let mut k = 1usize;
    while start + k < bytes.len() && bytes[start + k] == b'#' {
        k += 1;
    }
    (start + k < bytes.len() && bytes[start + k] == b'"').then_some(k - 1)
}

fn char_lit_byte_len(s: &str) -> Option<usize> {
    let mut chars = s.chars();
    if chars.next() != Some('\'') {
        return None;
    }
    let next = chars.next()?;
    if next == '\'' || next == '\n' || next == '\r' {
        return None;
    }
    if next == '\\' {
        let esc = chars.next()?;
        if esc == '\n' || esc == '\r' {
            return None;
        }
        let mut consumed = 1 + 1 + esc.len_utf8();
        for c in chars.take(8) {
            consumed += c.len_utf8();
            if c == '\'' {
                return Some(consumed);
            }
            if c == '\n' || c == '\r' {
                return None;
            }
        }
        return None;
    }
    if chars.next() == Some('\'') {
        Some(1 + next.len_utf8() + 1)
    } else {
        None
    }
}

fn lex_number_span(src: &str, start: usize) -> (SpanTokKind, usize) {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let radix_prefixed = start + 1 < len
        && bytes[start] == b'0'
        && matches!(bytes[start + 1], b'x' | b'X' | b'o' | b'O' | b'b' | b'B');
    let mut i = start;
    let mut is_float = false;
    while i < len {
        let b = bytes[i];
        if b == b'.' && !radix_prefixed && i + 1 < len && bytes[i + 1].is_ascii_digit() {
            is_float = true;
            i += 1;
        } else if matches!(b, b'e' | b'E') && !radix_prefixed {
            let signed = i + 1 < len && matches!(bytes[i + 1], b'+' | b'-');
            let digit_at = i + if signed { 2 } else { 1 };
            if digit_at < len && bytes[digit_at].is_ascii_digit() {
                is_float = true;
                i = digit_at;
            } else {
                i += 1;
            }
        } else if b.is_ascii_alphanumeric() || b == b'_' {
            i += 1;
        } else {
            break;
        }
    }
    (
        if is_float {
            SpanTokKind::Float
        } else {
            SpanTokKind::Int
        },
        i,
    )
}

fn unicode_synonym(c: char) -> Option<(SpanTokKind, &'static str)> {
    match c {
        'λ' => Some((SpanTokKind::Ident, "fun")),
        '∀' => Some((SpanTokKind::Ident, "forall")),
        '∃' => Some((SpanTokKind::Ident, "exists")),
        '→' => Some((SpanTokKind::Punct, "->")),
        '←' => Some((SpanTokKind::Punct, "<-")),
        '↔' => Some((SpanTokKind::Punct, "<->")),
        '≤' => Some((SpanTokKind::Punct, "<=")),
        '≥' => Some((SpanTokKind::Punct, ">=")),
        '≠' => Some((SpanTokKind::Punct, "!=")),
        '∧' => Some((SpanTokKind::Punct, "/\\")),
        '∨' => Some((SpanTokKind::Punct, "\\/")),
        _ => None,
    }
}

fn is_lean_ident_start(c: char) -> bool {
    (c == '_' || c.is_alphabetic()) && !matches!(c, 'λ' | '∀' | '∃' | 'Π' | 'Σ')
}

fn is_lean_ident_continue(c: char, next: Option<char>) -> bool {
    if c == '!' {
        return next != Some('=');
    }
    c == '_' || c.is_alphanumeric() || matches!(c, '\'' | '?' | '₀'..='₉' | 'ₐ'..='ₜ' | 'ᵢ'..='ᵥ')
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn anti_unifies_nat_theorems_deduplicating_repeated_hole() {
        let t1 = "theorem add_five (n : Nat) : n + 5 = 5 + n := by\n  have h : 5 + n = n + 5 := Nat.add_comm 5 n\n  exact h.symm";
        let t2 = "theorem add_ten (m : Nat) : m + 10 = 10 + m := by\n  have k : 10 + m = m + 10 := Nat.add_comm 10 m\n  exact k.symm";
        let res = anti_unify_lean_pair(t1, t2, "add_five_gen", 4).expect("anti-unify succeeds");
        assert_eq!(res.holes.len(), 1, "{res:?}");
        assert_eq!(res.holes[0].name, "p0");
        assert_eq!(res.holes[0].lean_type, LeanLiteralType::Nat);
        assert_eq!(res.member_args, vec![vec!["5"], vec!["10"]]);
        assert!(
            res.generalized_decl
                .starts_with("theorem add_five_gen (p0 : Nat) (n : Nat) : n + p0 = p0 + n := by"),
            "{}",
            res.generalized_decl
        );
        assert!(
            res.generalized_decl
                .contains("have h : p0 + n = n + p0 := Nat.add_comm p0 n"),
            "{}",
            res.generalized_decl
        );
    }

    #[test]
    fn anti_unifies_string_and_bool_and_int_literals() {
        let d1 =
            "def tagA (x : String) : String :=\n  if true then \"pre:\" ++ x else x ++ \"pre:\"";
        let d2 =
            "def tagB (y : String) : String :=\n  if false then \"suf:\" ++ y else y ++ \"suf:\"";
        let res = anti_unify_lean_pair(d1, d2, "tagA_gen", 4).expect("string+bool anti-unify");
        assert_eq!(res.holes.len(), 2);
        assert_eq!(res.holes[0].lean_type, LeanLiteralType::Bool);
        assert_eq!(res.holes[1].lean_type, LeanLiteralType::String);
        assert_eq!(
            res.member_args,
            vec![vec!["true", "\"pre:\""], vec!["false", "\"suf:\""]]
        );
        assert!(
            res.generalized_decl
                .contains("def tagA_gen (p0 : Bool) (p1 : String) (x : String) : String :="),
            "{}",
            res.generalized_decl
        );

        let i1 = "theorem int_five (x : Int) : x + 5 = 5 + x := by omega";
        let i2 = "theorem int_nine (y : Int) : y + 9 = 9 + y := by omega";
        let ires = anti_unify_lean_pair(i1, i2, "int_five_gen", 4).expect("int anti-unify");
        assert_eq!(ires.holes.len(), 1);
        assert_eq!(ires.holes[0].lean_type, LeanLiteralType::Int);
        assert!(
            ires.generalized_decl.contains(
                "theorem int_five_gen (p0 : Int) (x : Int) : x + p0 = p0 + x := by omega"
            ),
            "{}",
            ires.generalized_decl
        );
    }

    #[test]
    fn avoids_shadowing_existing_p0_identifier() {
        let d1 = "theorem t1 (p0 : Nat) : p0 + 3 = 3 + p0 := by omega";
        let d2 = "theorem t2 (q0 : Nat) : q0 + 7 = 7 + q0 := by omega";
        let res = anti_unify_lean_pair(d1, d2, "t1_gen", 4).expect("fresh param avoids p0");
        assert_eq!(res.holes[0].name, "p1");
        assert!(
            res.generalized_decl
                .contains("theorem t1_gen (p1 : Nat) (p0 : Nat) : p0 + p1 = p1 + p0 := by omega"),
            "{}",
            res.generalized_decl
        );
    }

    #[test]
    fn fails_closed_on_pattern_literal_and_default_binder() {
        let pat1 = "def f1 (n : Nat) : Nat := match n with | 5 => 1 | _ => 0";
        let pat2 = "def f2 (m : Nat) : Nat := match m with | 9 => 1 | _ => 0";
        let err = anti_unify_lean_pair(pat1, pat2, "f1_gen", 4).unwrap_err();
        assert!(err.contains("pattern"), "{err}");

        let def1 = "def g1 (n : Nat := 5) : Nat := n + 1";
        let def2 = "def g2 (m : Nat := 9) : Nat := m + 1";
        let err2 = anti_unify_lean_pair(def1, def2, "g1_gen", 4).unwrap_err();
        assert!(err2.contains("default parameter binder"), "{err2}");
    }

    #[test]
    fn fails_closed_on_max_params_and_ambiguous_numeric_types() {
        let a = "def h1 (x : Nat) : Nat := x + 1 + 2 + 3";
        let b = "def h2 (y : Nat) : Nat := y + 4 + 5 + 6";
        let err = anti_unify_lean_pair(a, b, "h1_gen", 2).unwrap_err();
        assert!(err.contains("more than 2"), "{err}");

        let u1 = "def u1 (x : UInt32) : UInt32 := x + 1";
        let u2 = "def u2 (y : UInt32) : UInt32 := y + 2";
        let uerr = anti_unify_lean_pair(u1, u2, "u1_gen", 4).unwrap_err();
        assert!(uerr.contains("non-Nat/Int"), "{uerr}");
    }

    #[test]
    fn fails_closed_on_syntax_numeral_tactic_and_recursion() {
        let t1 = "theorem s1 (a b : Nat) : a + b = b + a := by nth_rw 1 [Nat.add_comm]";
        let t2 = "theorem s2 (x y : Nat) : x + y = y + x := by nth_rw 2 [Nat.add_comm]";
        let err = anti_unify_lean_pair(t1, t2, "s1_gen", 4).unwrap_err();
        assert!(err.contains("syntax-level tactic numeral"), "{err}");

        let r1 = "def rec1 (n : Nat) : Nat := if n = 0 then 5 else rec1 (n - 1)";
        let r2 = "def rec2 (m : Nat) : Nat := if m = 0 then 9 else rec2 (m - 1)";
        let rerr = anti_unify_lean_pair(r1, r2, "rec1_gen", 4).unwrap_err();
        assert!(rerr.contains("recursive"), "{rerr}");
    }

    #[test]
    fn handles_unicode_synonyms_and_dependent_hypothesis_binder() {
        let a = "theorem b1 (n : Nat) (h : n ≤ 10) : n ≤ 10 + 1 := by omega";
        let b = "theorem b2 (m : Nat) (k : m <= 20) : m <= 20 + 1 := by omega";
        let res = anti_unify_lean_pair(a, b, "b1_gen", 4).expect("dependent binder hole");
        assert_eq!(res.holes.len(), 1);
        assert_eq!(res.holes[0].lean_type, LeanLiteralType::Nat);
        assert!(
            res.generalized_decl.contains(
                "theorem b1_gen (p0 : Nat) (n : Nat) (h : n ≤ p0) : n ≤ p0 + 1 := by omega"
            ),
            "{}",
            res.generalized_decl
        );
    }
}
