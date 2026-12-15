//! Pure, zero-I/O fail-closed literal, polymorphic type, and operator anti-unification
//! for Lean 4 declarations.
//!
//! Generalizes 2+ structurally identical Lean 4 `theorem`/`lemma`/`def`/`abbrev`
//! declarations whose tokens differ only in:
//! - unambiguous `Nat`, `Int`, `String`, or `Bool` literal constants outside pattern/binder
//!   positions (`(p0 : T)`),
//! - concrete ground type names in type positions (`(α0 : Type)`), emitted before dependent
//!   value parameters so `(α0 : Type) (xs : List α0)` typechecks cleanly in Lean 4, and/or
//! - pure qualified/unqualified operators whose Lean function signature is unambiguously
//!   inferable from context (`(op0 : Nat → Nat → Nat)`, `(op0 : Bool → Bool → Bool)`,
//!   `(op0 : Nat → Nat → Prop)`, etc.).
//!
//! Repeated occurrences of the same hole tuple across a declaration (for instance, a
//! constant appearing in both a theorem's statement and its proof, or `List Nat` appearing
//! multiple times) share a single generalized parameter, keeping generalized theorem
//! statements provable.

use std::collections::{BTreeMap, BTreeSet};

use super::lean::{find_matching_delim, is_common_tactic_kw};

/// Default maximum number of distinct holes lifted by Lean anti-unification.
pub const DEFAULT_LEAN_MAX_PARAMS: usize = 4;

/// Unambiguous Lean 4 type inferred for an anti-unification hole (literal, polymorphic
/// `Type`, or higher-order pure operator).
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize, serde::Deserialize,
)]
pub enum LeanLiteralType {
    Nat,
    Int,
    String,
    Bool,
    /// Polymorphic universe-0 type parameter (`(α0 : Type)`).
    Type,
    /// Higher-order binary operator on `Nat` (`(op0 : Nat → Nat → Nat)`).
    NatBinOp,
    /// Higher-order binary operator on `Int` (`(op0 : Int → Int → Int)`).
    IntBinOp,
    /// Higher-order binary operator on `Bool` (`(op0 : Bool → Bool → Bool)`).
    BoolBinOp,
    /// Higher-order binary relation on `Nat` (`(op0 : Nat → Nat → Prop)`).
    NatBinRel,
    /// Higher-order binary relation on `Int` (`(op0 : Int → Int → Prop)`).
    IntBinRel,
    /// Higher-order unary operator on `Nat` (`(op0 : Nat → Nat)`).
    NatUnaryOp,
    /// Higher-order unary operator on `Bool` (`(op0 : Bool → Bool)`).
    BoolUnaryOp,
}

impl LeanLiteralType {
    /// Canonical Lean 4 type expression for this hole kind.
    pub fn lean_type_name(self) -> &'static str {
        match self {
            Self::Nat => "Nat",
            Self::Int => "Int",
            Self::String => "String",
            Self::Bool => "Bool",
            Self::Type => "Type",
            Self::NatBinOp => "Nat → Nat → Nat",
            Self::IntBinOp => "Int → Int → Int",
            Self::BoolBinOp => "Bool → Bool → Bool",
            Self::NatBinRel => "Nat → Nat → Prop",
            Self::IntBinRel => "Int → Int → Prop",
            Self::NatUnaryOp => "Nat → Nat",
            Self::BoolUnaryOp => "Bool → Bool",
        }
    }

    /// Return `true` when this hole abstracts a polymorphic Lean `Type` parameter.
    pub fn is_type_hole(self) -> bool {
        matches!(self, Self::Type)
    }

    /// Return `true` when this hole abstracts a higher-order function or relation.
    pub fn is_op_hole(self) -> bool {
        matches!(
            self,
            Self::NatBinOp
                | Self::IntBinOp
                | Self::BoolBinOp
                | Self::NatBinRel
                | Self::IntBinRel
                | Self::NatUnaryOp
                | Self::BoolUnaryOp
        )
    }
}

/// One generalized parameter synthesized by Lean anti-unification (literal, type, or operator).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanHoleParam {
    /// Fresh parameter identifier (e.g. `"α0"`, `"p0"`, `"op0"`).
    pub name: String,
    /// Unambiguous Lean type of the hole (`Type`, `Nat`, `Int`, `String`, `Bool`, or op type).
    pub lean_type: LeanLiteralType,
    /// Concrete argument for each input declaration, in member order.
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

/// Built-in Lean 4 ground types in `Type 0` that are valid polymorphic type arguments.
const BUILTIN_GROUND_TYPES: &[&str] = &[
    "Nat",
    "ℕ",
    "Int",
    "ℤ",
    "Bool",
    "String",
    "Char",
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
    "Unit",
    "PUnit",
    "Float",
    "Float32",
    "ByteArray",
    "Empty",
];

/// Higher-kinded Lean 4 type constructors, typeclasses, universes, and `Prop` connectives
/// that MUST NOT be abstracted as an unconstrained `(α : Type)` parameter.
const NON_GROUND_TYPE_NAMES: &[&str] = &[
    "Type",
    "Prop",
    "Sort",
    "True",
    "False",
    "Eq",
    "HEq",
    "And",
    "Or",
    "Not",
    "Iff",
    "Exists",
    "List",
    "Option",
    "Array",
    "Prod",
    "Sum",
    "Except",
    "Subtype",
    "Sigma",
    "PSigma",
    "PProd",
    "PSum",
    "ULift",
    "PLift",
    "Fin",
    "BitVec",
    "Vector",
    "Subarray",
    "IO",
    "EIO",
    "BaseIO",
    "StateM",
    "StateT",
    "ReaderM",
    "ReaderT",
    "ExceptT",
    "OptionT",
    "Id",
    "Task",
    "Thunk",
    "Functor",
    "Applicative",
    "Monad",
    "Decidable",
    "DecidableEq",
    "DecidablePred",
    "DecidableRel",
    "Inhabited",
    "Nonempty",
    "BEq",
    "LawfulBEq",
    "Hashable",
    "Repr",
    "ToString",
    "Ord",
    "LT",
    "LE",
    "Add",
    "Sub",
    "Mul",
    "Div",
    "Mod",
    "Neg",
    "Pow",
    "HAdd",
    "HSub",
    "HMul",
    "HDiv",
    "HMod",
    "HPow",
    "HAppend",
    "Append",
    "OfNat",
    "Zero",
    "One",
    "Ring",
    "CommRing",
    "Semiring",
    "Field",
    "LinearOrder",
    "Membership",
    "GetElem",
    "ForIn",
    "Coe",
    "CoeT",
    "CoeHTCT",
];

/// Unary type/typeclass constructors whose immediate argument is a type position.
const UNARY_TYPE_CONTAINERS: &[&str] = &[
    "List",
    "Option",
    "Array",
    "Subtype",
    "Inhabited",
    "Nonempty",
    "BEq",
    "LawfulBEq",
    "DecidableEq",
    "Hashable",
    "Repr",
    "ToString",
    "Ord",
];

/// Binary type constructors whose next two arguments are type positions.
const BINARY_TYPE_CONTAINERS: &[&str] = &["Prod", "Sum", "Except", "PProd", "PSum"];

/// Type-specific / decidability tactics that fail on an unconstrained `(α0 : Type)` parameter.
const TYPE_SPECIFIC_TACTICS: &[&str] = &[
    "omega",
    "bv_decide",
    "decide",
    "native_decide",
    "ring",
    "linarith",
    "norm_num",
    "ac_rfl",
];

/// Tactics that depend on concrete operator identities and cannot safely generalize an op hole.
const OP_DEPENDENT_TACTICS: &[&str] = &[
    "omega",
    "bv_decide",
    "decide",
    "native_decide",
    "ring",
    "linarith",
    "norm_num",
    "ac_rfl",
    "simp",
    "simp_all",
    "dsimp",
];

/// Tactics whose following `[...]` list contains rewrite/simp lemma names (not types/ops).
const TACTIC_LEMMA_LIST_KWS: &[&str] = &[
    "simp",
    "dsimp",
    "simp_all",
    "rw",
    "rwa",
    "nth_rw",
    "nth_rewrite",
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
            let Some(close) = find_matching_delim(rest.as_bytes(), 1, b'[', b']') else {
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

/// One diverging site discovered during structural alignment of Lean declarations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DivergingSite {
    Literal {
        pos: usize,
    },
    TypeParam {
        pos: usize,
    },
    UnqualifiedOp {
        pos: usize,
        op_type: LeanLiteralType,
    },
    QualifiedOp {
        start_idx: usize,
        end_idx: usize,
        op_type: LeanLiteralType,
    },
}

/// Attempt fail-closed literal, polymorphic type, and operator anti-unification over 2+
/// near-clone Lean declarations.
///
/// `decl_texts` are the raw declaration sources, `orig_names` are their declared names,
/// `shared_name` is the target name for the synthesized generalized declaration, and
/// `max_params` bounds the total number of distinct holes (`Type`, literal, and operator).
///
/// Type-parameter holes `(α0 : Type)` are always emitted before value/operator holes and
/// original declaration parameters so dependent types like `(α0 : Type) (xs : List α0)`
/// elaborate cleanly in Lean 4.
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

    // Precompute forbidden positions, tactic lemma lists, syntactic type positions, and per-member
    // numeric contexts so alignment can recognize literal, type, and operator divergences.
    let forbidden = compute_forbidden_literal_positions(base_toks, assign_idx);
    let lemma_list = compute_tactic_lemma_list_positions(base_toks, assign_idx);
    let member_type_positions: Vec<BTreeSet<usize>> = token_lists
        .iter()
        .map(|toks| compute_type_positions(toks, assign_idx))
        .collect();
    let member_numeric_ctxs: Vec<NumericContext> = token_lists
        .iter()
        .map(|toks| analyze_numeric_context(toks))
        .collect();

    // Verify token-by-token structural alignment and collect diverging sites.
    let mut diverging_sites: Vec<DivergingSite> = Vec::new();
    let mut fwd_alpha: Vec<BTreeMap<&str, &str>> = vec![BTreeMap::new(); token_lists.len()];
    let mut rev_alpha: Vec<BTreeMap<&str, &str>> = vec![BTreeMap::new(); token_lists.len()];

    let mut i = 2usize;
    while i < base_toks.len() {
        // Case 0: diverging 3-token qualified pure operator (`Nat.min` vs `Nat.max`, `LE.le` vs `LT.lt`).
        if let Some(op_type) = detect_diverging_qualified_op(
            &token_lists,
            &member_numeric_ctxs,
            &bound_positions,
            &forbidden,
            &lemma_list,
            i,
        ) {
            diverging_sites.push(DivergingSite::QualifiedOp {
                start_idx: i,
                end_idx: i + 2,
                op_type,
            });
            i += 3;
            continue;
        }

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
            i += 1;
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
            i += 1;
            continue;
        }

        // Case 2: literal divergence (all members must be supported literals of the same kind).
        if is_supported_literal_kind(t0.kind)
            && token_lists
                .iter()
                .skip(1)
                .all(|toks| toks[i].kind == t0.kind)
        {
            diverging_sites.push(DivergingSite::Literal { pos: i });
            i += 1;
            continue;
        }

        // Case 3: concrete ground type divergence in type position (`Nat` vs `String`, etc.).
        if t0.kind == SpanTokKind::Ident
            && token_lists.iter().enumerate().all(|(m_idx, toks)| {
                is_valid_type_hole_at(
                    toks,
                    i,
                    &member_type_positions[m_idx],
                    &forbidden,
                    &lemma_list,
                )
            })
        {
            diverging_sites.push(DivergingSite::TypeParam { pos: i });
            i += 1;
            continue;
        }

        // Case 4: unqualified pure operator divergence (`min` vs `max` on unambiguous scalar type).
        if let Some(op_type) = detect_diverging_unqualified_op(
            &token_lists,
            &member_numeric_ctxs,
            &bound_positions,
            &forbidden,
            &lemma_list,
            i,
        ) {
            diverging_sites.push(DivergingSite::UnqualifiedOp { pos: i, op_type });
            i += 1;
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

    if diverging_sites.is_empty() {
        return Err("declarations have no literal or type differences to parameterize".to_owned());
    }

    // Collect type-hole positions and validate fail-closed safety guards for type & op holes.
    let type_hole_positions: BTreeSet<usize> = diverging_sites
        .iter()
        .filter_map(|site| match site {
            DivergingSite::TypeParam { pos } => Some(*pos),
            _ => None,
        })
        .collect();
    if !type_hole_positions.is_empty() {
        validate_type_holes_safety(base_toks, assign_idx, &type_hole_positions)?;
    }

    let has_op_holes = diverging_sites.iter().any(|site| {
        matches!(
            site,
            DivergingSite::QualifiedOp { .. } | DivergingSite::UnqualifiedOp { .. }
        )
    });
    if has_op_holes {
        validate_op_holes_safety(base_toks, assign_idx)?;
    }

    // Compute literal typing context excluding abstracted type-hole positions so e.g.
    // `List UInt32` vs `List String` does not poison `Nat` literal inference on `xs.length`.
    let param_types =
        extract_simple_param_types_excluding(base_toks, assign_idx, &type_hole_positions);
    let numeric_ctx = analyze_numeric_context_excluding(base_toks, &type_hole_positions);

    // Collect existing identifiers in member 0 so fresh hole names never shadow.
    let existing_idents: BTreeSet<&str> = base_toks
        .iter()
        .filter(|t| t.kind == SpanTokKind::Ident)
        .map(|t| t.text)
        .collect();

    // First pass over diverging sites: deduplicate into `type_holes` and `value_holes`
    // separately so type holes `(α0 : Type)` are always emitted BEFORE dependent value holes.
    let mut type_holes: Vec<LeanHoleParam> = Vec::new();
    let mut type_key_to_idx: BTreeMap<Vec<String>, usize> = BTreeMap::new();
    let mut value_holes: Vec<LeanHoleParam> = Vec::new();
    let mut value_key_to_idx: BTreeMap<(LeanLiteralType, Vec<String>), usize> = BTreeMap::new();

    let mut next_type_num = 0usize;
    let mut next_param_num = 0usize;
    let mut next_op_num = 0usize;
    let mut span_replacements: Vec<(usize, usize, String)> = Vec::new();

    for site in diverging_sites {
        match site {
            DivergingSite::TypeParam { pos } => {
                let t0 = &base_toks[pos];
                let member_values: Vec<String> = token_lists
                    .iter()
                    .map(|toks| toks[pos].text.to_owned())
                    .collect();
                let hole_name = if let Some(&idx) = type_key_to_idx.get(&member_values) {
                    type_holes[idx].name.clone()
                } else {
                    if type_holes.len() + value_holes.len() >= max_params {
                        return Err(format!(
                            "anti-unification requires more than {max_params} distinct hole(s)"
                        ));
                    }
                    let param_name =
                        allocate_fresh_named_param("α", &existing_idents, &mut next_type_num);
                    let idx = type_holes.len();
                    type_holes.push(LeanHoleParam {
                        name: param_name.clone(),
                        lean_type: LeanLiteralType::Type,
                        member_values: member_values.clone(),
                    });
                    type_key_to_idx.insert(member_values, idx);
                    param_name
                };
                span_replacements.push((t0.start, t0.end, hole_name));
            }
            DivergingSite::Literal { pos } => {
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
                let hole_name = if let Some(&idx) = value_key_to_idx.get(&key) {
                    value_holes[idx].name.clone()
                } else {
                    if type_holes.len() + value_holes.len() >= max_params {
                        return Err(format!(
                            "anti-unification requires more than {max_params} distinct literal hole(s)"
                        ));
                    }
                    let param_name =
                        allocate_fresh_named_param("p", &existing_idents, &mut next_param_num);
                    let idx = value_holes.len();
                    value_holes.push(LeanHoleParam {
                        name: param_name.clone(),
                        lean_type,
                        member_values,
                    });
                    value_key_to_idx.insert(key, idx);
                    param_name
                };
                span_replacements.push((t0.start, t0.end, hole_name));
            }
            DivergingSite::UnqualifiedOp { pos, op_type } => {
                let t0 = &base_toks[pos];
                let member_values: Vec<String> = token_lists
                    .iter()
                    .map(|toks| toks[pos].text.to_owned())
                    .collect();
                let key = (op_type, member_values.clone());
                let hole_name = if let Some(&idx) = value_key_to_idx.get(&key) {
                    value_holes[idx].name.clone()
                } else {
                    if type_holes.len() + value_holes.len() >= max_params {
                        return Err(format!(
                            "anti-unification requires more than {max_params} distinct hole(s)"
                        ));
                    }
                    let param_name =
                        allocate_fresh_named_param("op", &existing_idents, &mut next_op_num);
                    let idx = value_holes.len();
                    value_holes.push(LeanHoleParam {
                        name: param_name.clone(),
                        lean_type: op_type,
                        member_values,
                    });
                    value_key_to_idx.insert(key, idx);
                    param_name
                };
                span_replacements.push((t0.start, t0.end, hole_name));
            }
            DivergingSite::QualifiedOp {
                start_idx,
                end_idx,
                op_type,
            } => {
                let member_values: Vec<String> = token_lists
                    .iter()
                    .map(|toks| format!("{}.{}", toks[start_idx].text, toks[end_idx].text))
                    .collect();
                let key = (op_type, member_values.clone());
                let hole_name = if let Some(&idx) = value_key_to_idx.get(&key) {
                    value_holes[idx].name.clone()
                } else {
                    if type_holes.len() + value_holes.len() >= max_params {
                        return Err(format!(
                            "anti-unification requires more than {max_params} distinct hole(s)"
                        ));
                    }
                    let param_name =
                        allocate_fresh_named_param("op", &existing_idents, &mut next_op_num);
                    let idx = value_holes.len();
                    value_holes.push(LeanHoleParam {
                        name: param_name.clone(),
                        lean_type: op_type,
                        member_values,
                    });
                    value_key_to_idx.insert(key, idx);
                    param_name
                };
                span_replacements.push((
                    base_toks[start_idx].start,
                    base_toks[end_idx].end,
                    hole_name,
                ));
            }
        }
    }

    // Order holes: all type holes `(α0 : Type)` first, then value/operator holes.
    let mut holes = type_holes;
    holes.extend(value_holes);

    // Build synthesized generalized declaration from cleaned[0]:
    // 1. Rename declaration name -> `shared_name`
    // 2. Insert `(α0 : Type) ... (p0 : T0) ...` right after declaration name + optional `.{u, v}`
    // 3. Substitute every diverging token span with its hole parameter name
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
                        && !is_common_tactic_kw(toks[k].text)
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

/// Extract simple `Nat` / `Int` / `String` / `Bool` types for header parameters whose type
/// token is NOT in `excluded_positions` (e.g. abstracted type holes).
fn extract_simple_param_types_excluding<'a>(
    toks: &[SpanTok<'a>],
    assign_idx: usize,
    excluded_positions: &BTreeSet<usize>,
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
                let ty_idx = colon + 1;
                let ty_slice = &toks[ty_idx..inner_end];
                if ty_slice.len() == 1 && !excluded_positions.contains(&ty_idx) {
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
    analyze_numeric_context_excluding(toks, &BTreeSet::new())
}

fn analyze_numeric_context_excluding(
    toks: &[SpanTok<'_>],
    excluded_positions: &BTreeSet<usize>,
) -> NumericContext {
    let mut ctx = NumericContext {
        has_nat: false,
        has_int: false,
        has_other_numeric: false,
        has_type_var_binder: false,
    };
    for (i, t) in toks.iter().enumerate() {
        if t.kind != SpanTokKind::Ident || excluded_positions.contains(&i) {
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

// ---------------------------------------------------------------------------------------
// Polymorphic type-hole & higher-order operator-hole detection, safety guards,
// structural polymorphic hashing, and generalized-declaration matching
// ---------------------------------------------------------------------------------------

/// Compute token indices inside `[...]` rewrite/simp lemma lists after `simp`/`dsimp`/`rw` etc.
fn compute_tactic_lemma_list_positions(toks: &[SpanTok<'_>], assign_idx: usize) -> BTreeSet<usize> {
    let mut positions = BTreeSet::new();
    let mut i = assign_idx + 1;
    while i < toks.len() {
        let t = &toks[i];
        let after_dot = i > 0 && toks[i - 1].kind == SpanTokKind::Punct && toks[i - 1].text == ".";
        if !after_dot && t.kind == SpanTokKind::Ident && TACTIC_LEMMA_LIST_KWS.contains(&t.text) {
            let mut k = i + 1;
            // Skip optional `only`, `←`, numerals (for `nth_rw 1 [...]`), or `config` tokens.
            while k < toks.len() {
                if toks[k].kind == SpanTokKind::Punct && toks[k].text == "[" {
                    let close = find_matching_tok_group(toks, k, toks.len());
                    for p in k..close {
                        positions.insert(p);
                    }
                    i = close;
                    break;
                }
                if toks[k].kind == SpanTokKind::Ident && toks[k].text == "only"
                    || toks[k].kind == SpanTokKind::Int
                {
                    k += 1;
                    continue;
                }
                i += 1;
                break;
            }
            if k >= toks.len() {
                break;
            }
            continue;
        }
        i += 1;
    }
    positions
}

/// Compute token indices that occur in explicit syntactic type positions:
/// - header binder type annotations (`(xs : List Nat)`, `[Inhabited Nat]`, `{x : Nat}`)
/// - return type after top-level `:` for `def`/`abbrev`
/// - parenthesized type ascriptions `(expr : List Nat)`
/// - `let`/`have` type annotations (`let x : List Nat := ...`)
/// - `fun`/`forall`/`exists` binder type annotations
/// - arguments to known unary/binary type containers (`List`, `Option`, `Array`, `Prod`, `Sum`, `Except`, ...)
fn compute_type_positions(toks: &[SpanTok<'_>], assign_idx: usize) -> BTreeSet<usize> {
    let mut positions = BTreeSet::new();
    let header_start = skip_decl_head(toks, assign_idx);

    // 1. Header binders before top-level `:` or `:=`.
    let mut i = header_start;
    let mut top_ret_colon: Option<usize> = None;
    while i < assign_idx {
        let t = &toks[i];
        if t.kind == SpanTokKind::Punct && t.text == ":" {
            top_ret_colon = Some(i);
            break;
        }
        if t.kind == SpanTokKind::Punct && matches!(t.text, "(" | "{" | "[" | "⦃") {
            let close = find_matching_tok_group(toks, i, assign_idx);
            let inner_end = close.saturating_sub(1);
            let colon = find_punct_at_depth0(toks, i + 1, inner_end, ":");
            let default_assign = find_punct_at_depth0(toks, i + 1, inner_end, ":=");
            let ty_end = default_assign.unwrap_or(inner_end);
            if t.text == "[" {
                let ty_start = colon.map_or(i + 1, |c| c + 1);
                for p in ty_start..ty_end {
                    positions.insert(p);
                }
            } else if let Some(c) = colon {
                for p in (c + 1)..ty_end {
                    positions.insert(p);
                }
            }
            i = close;
            continue;
        }
        i += 1;
    }

    // 2. For `def` / `abbrev`, everything between top-level `:` and `:=` is a type expression.
    let is_value_decl = matches!(toks.first().map(|t| t.text), Some("def" | "abbrev"));
    if is_value_decl && let Some(ret_colon) = top_ret_colon {
        for p in (ret_colon + 1)..assign_idx {
            positions.insert(p);
        }
    }

    // 3. Scan statement + body for local type annotations and type-container arguments.
    let scan_start = top_ret_colon.map_or(assign_idx, |c| c + 1);
    let mut j = scan_start;
    while j < toks.len() {
        let t = &toks[j];
        let after_dot = j > 0 && toks[j - 1].kind == SpanTokKind::Punct && toks[j - 1].text == ".";

        // Parenthesized type ascription `( ... : T )`
        if t.kind == SpanTokKind::Punct && t.text == "(" {
            let close = find_matching_tok_group(toks, j, toks.len());
            let inner_end = close.saturating_sub(1);
            if let Some(colon) = find_punct_at_depth0(toks, j + 1, inner_end, ":") {
                let default_assign = find_punct_at_depth0(toks, colon + 1, inner_end, ":=");
                let ty_end = default_assign.unwrap_or(inner_end);
                for p in (colon + 1)..ty_end {
                    positions.insert(p);
                }
            }
        }

        if !after_dot && t.kind == SpanTokKind::Ident {
            match t.canonical {
                "let" | "have" => {
                    // `let x : T := ...` / `have h : P := ...`
                    let mut k = j + 1;
                    let mut depth = 0usize;
                    let mut colon_pos = None;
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
                            } else if depth == 0 && tk.text == ":" && colon_pos.is_none() {
                                colon_pos = Some(k);
                            } else if depth == 0 && tk.text == ":=" {
                                if let Some(c) = colon_pos {
                                    for p in (c + 1)..k {
                                        positions.insert(p);
                                    }
                                }
                                break;
                            }
                        }
                        k += 1;
                    }
                }
                "forall" | "exists" => {
                    // Unparenthesized `forall x : T, ...`
                    let mut k = j + 1;
                    let mut depth = 0usize;
                    let mut colon_pos = None;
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
                            } else if depth == 0 && tk.text == ":" && colon_pos.is_none() {
                                colon_pos = Some(k);
                            } else if depth == 0 && tk.text == "," {
                                if let Some(c) = colon_pos {
                                    for p in (c + 1)..k {
                                        positions.insert(p);
                                    }
                                }
                                break;
                            }
                        }
                        k += 1;
                    }
                }
                name if UNARY_TYPE_CONTAINERS.contains(&name) => {
                    mark_type_container_args(toks, j + 1, 1, &mut positions);
                }
                name if BINARY_TYPE_CONTAINERS.contains(&name) => {
                    mark_type_container_args(toks, j + 1, 2, &mut positions);
                }
                _ => {}
            }
        }
        j += 1;
    }

    positions
}

fn mark_type_container_args(
    toks: &[SpanTok<'_>],
    mut idx: usize,
    arity: usize,
    positions: &mut BTreeSet<usize>,
) {
    for _ in 0..arity {
        if idx >= toks.len() {
            break;
        }
        let t = &toks[idx];
        if t.kind == SpanTokKind::Punct && t.text == "(" {
            let close = find_matching_tok_group(toks, idx, toks.len());
            for p in (idx + 1)..close.saturating_sub(1) {
                positions.insert(p);
            }
            idx = close;
        } else if t.kind == SpanTokKind::Ident && !LEAN_KEYWORDS.contains(&t.text) {
            positions.insert(idx);
            idx += 1;
        } else {
            break;
        }
    }
}

/// Return `true` when `toks[pos]` is at the head of a type application and immediately
/// followed by a type argument (e.g. `List` in `List Nat` or `MyBox` in `MyBox Nat`),
/// meaning it has higher kind (`Type → Type`) rather than ground kind `Type`.
fn is_head_of_type_app_with_arg(toks: &[SpanTok<'_>], pos: usize) -> bool {
    let prev_is_arg_context = pos > 0
        && match toks[pos - 1].kind {
            SpanTokKind::Ident => !LEAN_KEYWORDS.contains(&toks[pos - 1].text),
            SpanTokKind::Punct => matches!(toks[pos - 1].text, ")" | "]" | "}" | "⦄"),
            _ => false,
        };
    if prev_is_arg_context {
        return false;
    }
    let Some(next) = toks.get(pos + 1) else {
        return false;
    };
    match next.kind {
        SpanTokKind::Ident => !LEAN_KEYWORDS.contains(&next.text),
        SpanTokKind::Punct => matches!(next.text, "(" | "{" | "⦃" | "["),
        SpanTokKind::Int => true,
        _ => false,
    }
}

/// Return `true` when `toks[pos]` is an abstractable concrete ground type (`: Type`) that can
/// safely be lifted into `(α0 : Type)`.
fn is_valid_type_hole_at(
    toks: &[SpanTok<'_>],
    pos: usize,
    type_positions: &BTreeSet<usize>,
    forbidden: &BTreeMap<usize, &'static str>,
    lemma_list: &BTreeSet<usize>,
) -> bool {
    let t = &toks[pos];
    if t.kind != SpanTokKind::Ident {
        return false;
    }
    if forbidden.contains_key(&pos) || lemma_list.contains(&pos) {
        return false;
    }
    let after_dot =
        pos > 0 && toks[pos - 1].kind == SpanTokKind::Punct && toks[pos - 1].text == ".";
    let before_dot = toks
        .get(pos + 1)
        .is_some_and(|n| n.kind == SpanTokKind::Punct && n.text == ".");
    if after_dot || before_dot {
        return false;
    }
    if LEAN_KEYWORDS.contains(&t.text) || NON_GROUND_TYPE_NAMES.contains(&t.text) {
        return false;
    }
    if is_head_of_type_app_with_arg(toks, pos) {
        return false;
    }
    if BUILTIN_GROUND_TYPES.contains(&t.text) {
        return true;
    }
    // Custom capitalized ground types (e.g. `User` vs `Item`) are accepted strictly inside
    // explicit syntactic type positions (`(xs : List User)`, `: Option User`, etc.).
    t.text
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_uppercase())
        && type_positions.contains(&pos)
}

/// Look up an unambiguous Lean 4 function/relation type for a qualified pure operator
/// `qual.name` (e.g. `Nat.min`, `Nat.max`, `Bool.and`, `LE.le`, `LT.lt`).
fn lookup_qualified_op_type(
    qual: &str,
    name: &str,
    numeric_ctx: &NumericContext,
) -> Option<LeanLiteralType> {
    match (qual, name) {
        (
            "Nat",
            "add" | "sub" | "mul" | "div" | "mod" | "min" | "max" | "gcd" | "lcm" | "pow" | "xor"
            | "land" | "lor",
        ) => Some(LeanLiteralType::NatBinOp),
        ("Nat", "succ" | "pred") => Some(LeanLiteralType::NatUnaryOp),
        ("Nat", "le" | "lt") => Some(LeanLiteralType::NatBinRel),
        (
            "Int",
            "add" | "sub" | "mul" | "tdiv" | "tmod" | "ediv" | "emod" | "fdiv" | "fmod" | "min"
            | "max",
        ) => Some(LeanLiteralType::IntBinOp),
        ("Int", "le" | "lt") => Some(LeanLiteralType::IntBinRel),
        ("Bool", "and" | "or" | "xor") => Some(LeanLiteralType::BoolBinOp),
        ("Bool", "not") => Some(LeanLiteralType::BoolUnaryOp),
        ("LE", "le") | ("LT", "lt") => {
            if numeric_ctx.has_other_numeric || numeric_ctx.has_type_var_binder {
                None
            } else if numeric_ctx.has_nat && !numeric_ctx.has_int {
                Some(LeanLiteralType::NatBinRel)
            } else if numeric_ctx.has_int && !numeric_ctx.has_nat {
                Some(LeanLiteralType::IntBinRel)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Look up an unambiguous Lean 4 function type for an unqualified pure operator (e.g. `min`/`max`).
fn lookup_unqualified_op_type(name: &str, numeric_ctx: &NumericContext) -> Option<LeanLiteralType> {
    match name {
        "min" | "max" => {
            if numeric_ctx.has_other_numeric || numeric_ctx.has_type_var_binder {
                None
            } else if numeric_ctx.has_nat && !numeric_ctx.has_int {
                Some(LeanLiteralType::NatBinOp)
            } else if numeric_ctx.has_int && !numeric_ctx.has_nat {
                Some(LeanLiteralType::IntBinOp)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Detect whether `token_lists[*][i..i+3]` is a diverging 3-token qualified pure operator
/// whose Lean function/relation type is identical and unambiguous across all members.
fn detect_diverging_qualified_op(
    token_lists: &[Vec<SpanTok<'_>>],
    member_numeric_ctxs: &[NumericContext],
    bound_positions: &BTreeSet<usize>,
    forbidden: &BTreeMap<usize, &'static str>,
    lemma_list: &BTreeSet<usize>,
    i: usize,
) -> Option<LeanLiteralType> {
    let base = &token_lists[0];
    if i + 2 >= base.len() {
        return None;
    }
    if bound_positions.contains(&i)
        || forbidden.contains_key(&i)
        || lemma_list.contains(&i)
        || lemma_list.contains(&(i + 2))
    {
        return None;
    }
    if i > 0 && base[i - 1].kind == SpanTokKind::Punct && base[i - 1].text == "." {
        return None;
    }
    if base
        .get(i + 3)
        .is_some_and(|n| n.kind == SpanTokKind::Punct && n.text == ".")
    {
        return None;
    }

    let mut any_diff = false;
    let mut common_ty: Option<LeanLiteralType> = None;
    for (m_idx, toks) in token_lists.iter().enumerate() {
        if toks[i].kind != SpanTokKind::Ident
            || toks[i + 1].kind != SpanTokKind::Punct
            || toks[i + 1].text != "."
            || toks[i + 2].kind != SpanTokKind::Ident
        {
            return None;
        }
        if m_idx > 0 && (toks[i].text != base[i].text || toks[i + 2].text != base[i + 2].text) {
            any_diff = true;
        }
        let ty =
            lookup_qualified_op_type(toks[i].text, toks[i + 2].text, &member_numeric_ctxs[m_idx])?;
        match common_ty {
            None => common_ty = Some(ty),
            Some(prev) if prev == ty => {}
            Some(_) => return None,
        }
    }

    any_diff.then_some(common_ty?)
}

/// Detect whether `token_lists[*][i]` is a diverging unqualified pure operator whose Lean
/// function type is identical and unambiguous across all members.
fn detect_diverging_unqualified_op(
    token_lists: &[Vec<SpanTok<'_>>],
    member_numeric_ctxs: &[NumericContext],
    bound_positions: &BTreeSet<usize>,
    forbidden: &BTreeMap<usize, &'static str>,
    lemma_list: &BTreeSet<usize>,
    i: usize,
) -> Option<LeanLiteralType> {
    let base = &token_lists[0];
    if bound_positions.contains(&i) || forbidden.contains_key(&i) || lemma_list.contains(&i) {
        return None;
    }
    if i > 0 && base[i - 1].kind == SpanTokKind::Punct && base[i - 1].text == "." {
        return None;
    }
    if base
        .get(i + 1)
        .is_some_and(|n| n.kind == SpanTokKind::Punct && n.text == ".")
    {
        return None;
    }

    let mut common_ty: Option<LeanLiteralType> = None;
    for (m_idx, toks) in token_lists.iter().enumerate() {
        if toks[i].kind != SpanTokKind::Ident {
            return None;
        }
        let ty = lookup_unqualified_op_type(toks[i].text, &member_numeric_ctxs[m_idx])?;
        match common_ty {
            None => common_ty = Some(ty),
            Some(prev) if prev == ty => {}
            Some(_) => return None,
        }
    }
    common_ty
}

/// Fail-closed safety checks when lifting one or more polymorphic `(α0 : Type)` holes:
/// - Rejects type-specific / numeric / decidability tactics (`omega`, `bv_decide`, `decide`, ...).
/// - Rejects typeclass-dependent operators (`+`, `-`, `*`, `<`, `<=`, `==`, `!=`, `++` on bare `α`,
///   `&&`, `||`) and type-specific dot projections on variables of bare abstracted type `α`.
/// - Rejects `BEq`/`Inhabited`/`ToString`/`Repr`/`Ord` operations on abstracted types unless
///   a matching instance binder `[...]` is present in the declaration header.
fn validate_type_holes_safety(
    toks: &[SpanTok<'_>],
    assign_idx: usize,
    type_hole_positions: &BTreeSet<usize>,
) -> Result<(), String> {
    // 1. Reject type-specific tactics in proof body.
    for i in (assign_idx + 1)..toks.len() {
        let after_dot = toks[i - 1].kind == SpanTokKind::Punct && toks[i - 1].text == ".";
        if !after_dot
            && toks[i].kind == SpanTokKind::Ident
            && TYPE_SPECIFIC_TACTICS.contains(&toks[i].text)
        {
            return Err(format!(
                "cannot generalize type hole in proof using type-specific tactic `{}`",
                toks[i].text
            ));
        }
    }

    // 2. Collect header instance classes and variables whose types are bare vs container type holes.
    let mut provided_classes: BTreeSet<&str> = BTreeSet::new();
    let mut bare_type_hole_vars: BTreeSet<&str> = BTreeSet::new();
    let mut container_type_hole_vars: BTreeSet<&str> = BTreeSet::new();

    let header_start = skip_decl_head(toks, assign_idx);
    let mut i = header_start;
    let mut top_ret_colon: Option<usize> = None;
    while i < assign_idx {
        let t = &toks[i];
        if t.kind == SpanTokKind::Punct && t.text == ":" {
            top_ret_colon = Some(i);
            break;
        }
        if t.kind == SpanTokKind::Punct && matches!(t.text, "(" | "{" | "[" | "⦃") {
            let close = find_matching_tok_group(toks, i, assign_idx);
            let inner_end = close.saturating_sub(1);
            let colon = find_punct_at_depth0(toks, i + 1, inner_end, ":");
            if t.text == "[" {
                let ty_start = colon.map_or(i + 1, |c| c + 1);
                if (ty_start..inner_end).any(|p| type_hole_positions.contains(&p))
                    && let Some(cls) = toks.get(ty_start)
                    && cls.kind == SpanTokKind::Ident
                {
                    provided_classes.insert(cls.text);
                }
            } else if let Some(c) = colon {
                let default_assign = find_punct_at_depth0(toks, c + 1, inner_end, ":=");
                let ty_end = default_assign.unwrap_or(inner_end);
                let is_bare = ty_end == c + 2 && type_hole_positions.contains(&(c + 1));
                let has_hole = (c + 1..ty_end).any(|p| type_hole_positions.contains(&p));
                if is_bare {
                    for tok in &toks[i + 1..c] {
                        if is_bindable_ident(tok) {
                            bare_type_hole_vars.insert(tok.text);
                        }
                    }
                } else if has_hole {
                    for tok in &toks[i + 1..c] {
                        if is_bindable_ident(tok) {
                            container_type_hole_vars.insert(tok.text);
                        }
                    }
                }
            }
            i = close;
            continue;
        }
        i += 1;
    }

    let is_value_decl = matches!(toks.first().map(|t| t.text), Some("def" | "abbrev"));
    let return_is_bare_type_hole = is_value_decl
        && top_ret_colon
            .is_some_and(|c| assign_idx == c + 2 && type_hole_positions.contains(&(c + 1)));
    let return_is_list_type_hole = is_value_decl
        && top_ret_colon.is_some_and(|c| {
            toks.get(c + 1)
                .is_some_and(|t| t.kind == SpanTokKind::Ident && t.text == "List")
                && (c + 2..assign_idx).any(|p| type_hole_positions.contains(&p))
        });

    // Reject a value declaration returning bare `α0` whose entire body is a concrete literal.
    if return_is_bare_type_hole
        && toks.len() == assign_idx + 2
        && is_supported_literal_kind(toks[assign_idx + 1].kind)
    {
        return Err(format!(
            "cannot generalize type hole: return value `{}` depends on concrete type",
            toks[assign_idx + 1].text
        ));
    }

    // 3. Scan statement + body for typeclass-dependent operations on abstracted types.
    let scan_start = top_ret_colon.map_or(assign_idx + 1, |c| c + 1);
    for k in scan_start..toks.len() {
        let t = &toks[k];
        let after_dot = k > 0 && toks[k - 1].kind == SpanTokKind::Punct && toks[k - 1].text == ".";

        if !after_dot && t.kind == SpanTokKind::Ident {
            // Bare `x : α0` checks.
            if bare_type_hole_vars.contains(t.text) {
                if toks
                    .get(k + 1)
                    .is_some_and(|n| n.kind == SpanTokKind::Punct && n.text == ".")
                {
                    let field = toks.get(k + 2).map_or("", |n| n.text);
                    return Err(format!(
                        "cannot generalize type hole: dot projection `{}.{field}` requires concrete type",
                        t.text
                    ));
                }
                if let Some(op) = adjacent_typeclass_op(toks, k, true) {
                    return Err(format!(
                        "cannot generalize type hole: operator `{op}` on `{}` requires typeclass instance",
                        t.text
                    ));
                }
            }

            // Container `xs : List α0` / `o : Option α0` checks.
            if container_type_hole_vars.contains(t.text) {
                if let Some(op) = adjacent_beq_op(toks, k)
                    && !provided_classes.contains("BEq")
                    && !provided_classes.contains("DecidableEq")
                {
                    return Err(format!(
                        "cannot generalize type hole: `{op}` on `{}` requires `[BEq]` instance",
                        t.text
                    ));
                }
                if toks
                    .get(k + 1)
                    .is_some_and(|n| n.kind == SpanTokKind::Punct && n.text == ".")
                    && let Some(method) = toks.get(k + 2)
                    && method.kind == SpanTokKind::Ident
                {
                    if matches!(method.text, "get!" | "head!" | "getLast!")
                        && !provided_classes.contains("Inhabited")
                    {
                        return Err(format!(
                            "cannot generalize type hole: `.{}` requires `[Inhabited]` instance",
                            method.text
                        ));
                    }
                    if matches!(method.text, "headD" | "getD")
                        && toks
                            .get(k + 3)
                            .is_some_and(|arg| is_supported_literal_kind(arg.kind))
                    {
                        return Err(format!(
                            "cannot generalize type hole: `.{}` default literal depends on concrete element type",
                            method.text
                        ));
                    }
                }
            }

            // Typeclass function calls mentioning abstracted type variables.
            let required_class = match t.text {
                "toString" => Some("ToString"),
                "repr" => Some("Repr"),
                "default" => Some("Inhabited"),
                _ => None,
            };
            if let Some(cls) = required_class
                && !provided_classes.contains(cls)
                && (t.text == "default"
                    || toks.get(k + 1).is_some_and(|arg| {
                        arg.kind == SpanTokKind::Ident
                            && (bare_type_hole_vars.contains(arg.text)
                                || container_type_hole_vars.contains(arg.text))
                    }))
            {
                return Err(format!(
                    "cannot generalize type hole: `{}` requires `[{cls}]` instance",
                    t.text
                ));
            }
        }

        // Reject bare element literals inside `[...]` list literals when returning `List α0`.
        if return_is_list_type_hole
            && k > assign_idx
            && t.kind == SpanTokKind::Punct
            && t.text == "["
        {
            let close = find_matching_tok_group(toks, k, toks.len());
            for elem in &toks[k + 1..close.saturating_sub(1)] {
                if is_supported_literal_kind(elem.kind) {
                    return Err(format!(
                        "cannot generalize type hole: list element literal `{}` depends on concrete element type",
                        elem.text
                    ));
                }
            }
        }
    }

    Ok(())
}

fn is_bare_typeclass_op(tok: &SpanTok<'_>) -> bool {
    if tok.kind != SpanTokKind::Punct {
        return false;
    }
    // Note: propositional `=` and `≠` (text `"≠"`) are polymorphic for any `α : Type`,
    // whereas ASCII `==` / `!=` require `BEq` and arithmetic/order ops require typeclasses.
    matches!(
        tok.text,
        "+" | "-"
            | "*"
            | "/"
            | "%"
            | "<"
            | "<="
            | ">"
            | ">="
            | "≤"
            | "≥"
            | "=="
            | "!="
            | "++"
            | "&&"
            | "||"
    )
}

fn adjacent_typeclass_op<'a>(
    toks: &[SpanTok<'a>],
    pos: usize,
    include_all_bare_ops: bool,
) -> Option<&'a str> {
    let check = |tok: &SpanTok<'_>| {
        if include_all_bare_ops {
            is_bare_typeclass_op(tok)
        } else {
            tok.kind == SpanTokKind::Punct && matches!(tok.text, "==" | "!=")
        }
    };
    if pos > 0 && check(&toks[pos - 1]) {
        return Some(toks[pos - 1].text);
    }
    if let Some(next) = toks.get(pos + 1)
        && check(next)
    {
        return Some(next.text);
    }
    None
}

fn adjacent_beq_op<'a>(toks: &[SpanTok<'a>], pos: usize) -> Option<&'a str> {
    adjacent_typeclass_op(toks, pos, false)
}

/// Fail-closed safety checks when lifting one or more higher-order operator holes.
fn validate_op_holes_safety(toks: &[SpanTok<'_>], assign_idx: usize) -> Result<(), String> {
    let has_by = toks
        .get(assign_idx + 1)
        .is_some_and(|t| t.kind == SpanTokKind::Ident && t.text == "by");
    if !has_by {
        return Ok(());
    }
    for i in (assign_idx + 2)..toks.len() {
        let after_dot = toks[i - 1].kind == SpanTokKind::Punct && toks[i - 1].text == ".";
        if !after_dot
            && toks[i].kind == SpanTokKind::Ident
            && OP_DEPENDENT_TACTICS.contains(&toks[i].text)
        {
            return Err(format!(
                "cannot generalize operator hole in proof using operator-dependent tactic `{}`",
                toks[i].text
            ));
        }
    }
    Ok(())
}

/// Compute a pure, deterministic structural BLAKE3 hash of a Lean declaration that abstracts:
/// - the declaration name,
/// - bound variable names (alpha-normalized `$v0`, `$v1`, ...),
/// - supported literals outside forbidden positions (`$LIT:Int`/`$LIT:Str`/`$LIT:Bool`),
/// - abstractable concrete ground type names in type positions (`$TYPE`), and
/// - pure qualified/unqualified operators with unambiguous Lean types (`$OP:...`),
///
/// while keeping all other tokens strict.
pub(crate) fn compute_structural_poly_blake3(raw_decl: &str) -> String {
    let clean = strip_leading_attrs_and_modifiers(raw_decl);
    let toks = lex_lean_spans(clean);
    let Some(assign_idx) = find_top_level_punct_idx(&toks, ":=") else {
        return blake3::hash(clean.as_bytes()).to_hex().to_string();
    };
    if toks.len() < 4 {
        return blake3::hash(clean.as_bytes()).to_hex().to_string();
    }

    let bound_positions = compute_bound_var_positions(&toks, assign_idx);
    let forbidden = compute_forbidden_literal_positions(&toks, assign_idx);
    let lemma_list = compute_tactic_lemma_list_positions(&toks, assign_idx);
    let type_positions = compute_type_positions(&toks, assign_idx);
    let numeric_ctx = analyze_numeric_context(&toks);

    let mut var_map: BTreeMap<&str, usize> = BTreeMap::new();
    let mut normalized = String::new();
    let mut i = 2usize;
    while i < toks.len() {
        if !normalized.is_empty() {
            normalized.push('\x1f');
        }
        // Normalize 3-token qualified pure operators (`Nat.min` -> `$OP:NatBinOp`).
        if i + 2 < toks.len()
            && toks[i].kind == SpanTokKind::Ident
            && toks[i + 1].kind == SpanTokKind::Punct
            && toks[i + 1].text == "."
            && toks[i + 2].kind == SpanTokKind::Ident
            && !bound_positions.contains(&i)
            && !forbidden.contains_key(&i)
            && !lemma_list.contains(&i)
            && !lemma_list.contains(&(i + 2))
            && (i == 0 || !(toks[i - 1].kind == SpanTokKind::Punct && toks[i - 1].text == "."))
            && !toks
                .get(i + 3)
                .is_some_and(|n| n.kind == SpanTokKind::Punct && n.text == ".")
            && let Some(op_ty) =
                lookup_qualified_op_type(toks[i].text, toks[i + 2].text, &numeric_ctx)
        {
            normalized.push_str("$OP:");
            normalized.push_str(op_ty.lean_type_name());
            i += 3;
            continue;
        }

        let after_dot = i > 0 && toks[i - 1].kind == SpanTokKind::Punct && toks[i - 1].text == ".";
        let before_dot = toks
            .get(i + 1)
            .is_some_and(|n| n.kind == SpanTokKind::Punct && n.text == ".");
        let t = &toks[i];
        if bound_positions.contains(&i) && t.kind == SpanTokKind::Ident {
            let next_id = var_map.len();
            let id = *var_map.entry(t.text).or_insert(next_id);
            normalized.push_str("$v");
            normalized.push_str(&id.to_string());
        } else if !forbidden.contains_key(&i) && is_supported_literal_kind(t.kind) {
            normalized.push_str(match t.kind {
                SpanTokKind::Int => "$LIT:Int",
                SpanTokKind::Str => "$LIT:Str",
                SpanTokKind::Bool => "$LIT:Bool",
                _ => "$LIT",
            });
        } else if is_valid_type_hole_at(&toks, i, &type_positions, &forbidden, &lemma_list) {
            normalized.push_str("$TYPE");
        } else if !bound_positions.contains(&i)
            && !forbidden.contains_key(&i)
            && !lemma_list.contains(&i)
            && !after_dot
            && !before_dot
            && t.kind == SpanTokKind::Ident
            && let Some(op_ty) = lookup_unqualified_op_type(t.text, &numeric_ctx)
        {
            normalized.push_str("$OP:");
            normalized.push_str(op_ty.lean_type_name());
        } else {
            normalized.push_str(t.canonical);
        }
        i += 1;
    }

    blake3::hash(normalized.as_bytes()).to_hex().to_string()
}

/// Parse leading Vein-synthesized hole binders `(α0 : Type)`, `(p0 : Nat)`, `(op0 : Nat → Nat → Nat)`
/// from a generalized declaration header, returning `(param_name, LeanLiteralType, binder_end_idx)`.
fn parse_leading_hole_binders<'a>(
    toks: &[SpanTok<'a>],
    assign_idx: usize,
) -> Vec<(&'a str, LeanLiteralType, usize)> {
    let mut out = Vec::new();
    let mut i = skip_decl_head(toks, assign_idx);
    while i < assign_idx {
        if toks[i].kind != SpanTokKind::Punct || toks[i].text != "(" {
            break;
        }
        let close = find_matching_tok_group(toks, i, assign_idx);
        let inner_end = close.saturating_sub(1);
        let Some(colon) = find_punct_at_depth0(toks, i + 1, inner_end, ":") else {
            break;
        };
        if colon != i + 2 || toks[i + 1].kind != SpanTokKind::Ident {
            break;
        }
        let param_name = toks[i + 1].text;
        let ty_tokens: Vec<&str> = toks[colon + 1..inner_end]
            .iter()
            .map(|t| t.canonical)
            .collect();
        let Some(hole_ty) = parse_hole_binder_type(param_name, &ty_tokens) else {
            break;
        };
        out.push((param_name, hole_ty, close));
        i = close;
    }
    out
}

fn parse_hole_binder_type(param_name: &str, ty_tokens: &[&str]) -> Option<LeanLiteralType> {
    let is_numbered = |prefix: &str| {
        param_name
            .strip_prefix(prefix)
            .is_some_and(|rest| !rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit()))
    };
    match ty_tokens {
        ["Type"] if is_numbered("α") => Some(LeanLiteralType::Type),
        ["Nat"] | ["ℕ"] if is_numbered("p") => Some(LeanLiteralType::Nat),
        ["Int"] | ["ℤ"] if is_numbered("p") => Some(LeanLiteralType::Int),
        ["String"] if is_numbered("p") => Some(LeanLiteralType::String),
        ["Bool"] if is_numbered("p") => Some(LeanLiteralType::Bool),
        ["Nat", "->", "Nat", "->", "Nat"] if is_numbered("op") => Some(LeanLiteralType::NatBinOp),
        ["Int", "->", "Int", "->", "Int"] if is_numbered("op") => Some(LeanLiteralType::IntBinOp),
        ["Bool", "->", "Bool", "->", "Bool"] if is_numbered("op") => {
            Some(LeanLiteralType::BoolBinOp)
        }
        ["Nat", "->", "Nat", "->", "Prop"] if is_numbered("op") => Some(LeanLiteralType::NatBinRel),
        ["Int", "->", "Int", "->", "Prop"] if is_numbered("op") => Some(LeanLiteralType::IntBinRel),
        ["Nat", "->", "Nat"] if is_numbered("op") => Some(LeanLiteralType::NatUnaryOp),
        ["Bool", "->", "Bool"] if is_numbered("op") => Some(LeanLiteralType::BoolUnaryOp),
        _ => None,
    }
}

/// Return `true` when `raw_decl` begins with at least one Vein-synthesized hole binder
/// (`(α0 : Type)`, `(p0 : Nat)`, `(op0 : Nat → Nat → Nat)`, ...).
pub(crate) fn has_leading_hole_binders(raw_decl: &str) -> bool {
    let clean = strip_leading_attrs_and_modifiers(raw_decl);
    let toks = lex_lean_spans(clean);
    let Some(assign_idx) = find_top_level_punct_idx(&toks, ":=") else {
        return false;
    };
    !parse_leading_hole_binders(&toks, assign_idx).is_empty()
}

/// Match a concrete candidate declaration against an existing generalized declaration in
/// `namespace VeinShared`, returning the ordered concrete arguments for the leading hole
/// binders if `cand_decl` is an exact, alpha-equivalent instantiation of `gen_decl`.
pub(crate) fn match_lean_decl_against_generalized(
    gen_decl: &str,
    cand_decl: &str,
    max_params: usize,
) -> Option<Vec<String>> {
    let gen_clean = strip_leading_attrs_and_modifiers(gen_decl);
    let cand_clean = strip_leading_attrs_and_modifiers(cand_decl);
    let gen_toks = lex_lean_spans(gen_clean);
    let cand_toks = lex_lean_spans(cand_clean);
    if gen_toks.len() < 4 || cand_toks.len() < 4 {
        return None;
    }
    if decl_kw_family(gen_toks[0].text)? != decl_kw_family(cand_toks[0].text)? {
        return None;
    }
    let gen_assign = find_top_level_punct_idx(&gen_toks, ":=")?;
    let cand_assign = find_top_level_punct_idx(&cand_toks, ":=")?;

    let leading = parse_leading_hole_binders(&gen_toks, gen_assign);
    if leading.is_empty() {
        return None;
    }
    let gen_bound = compute_bound_var_positions(&gen_toks, gen_assign);
    let cand_bound = compute_bound_var_positions(&cand_toks, cand_assign);
    let cand_forbidden = compute_forbidden_literal_positions(&cand_toks, cand_assign);
    let cand_lemma_list = compute_tactic_lemma_list_positions(&cand_toks, cand_assign);
    let cand_type_positions = compute_type_positions(&cand_toks, cand_assign);
    let cand_numeric_ctx = analyze_numeric_context(&cand_toks);
    let cand_param_types =
        extract_simple_param_types_excluding(&cand_toks, cand_assign, &BTreeSet::new());
    let cand_head_end = skip_decl_head(&cand_toks, cand_assign);

    let limit_k = leading.len().min(max_params);
    for k in 1..=limit_k {
        let hole_defs = &leading[..k];
        let gen_start = hole_defs[k - 1].2;
        let hole_map: BTreeMap<&str, (usize, LeanLiteralType)> = hole_defs
            .iter()
            .enumerate()
            .map(|(idx, (name, ty, _))| (*name, (idx, *ty)))
            .collect();

        let mut captured: Vec<Option<String>> = vec![None; k];
        let mut fwd_alpha: BTreeMap<&str, &str> = BTreeMap::new();
        let mut rev_alpha: BTreeMap<&str, &str> = BTreeMap::new();
        let mut gi = gen_start;
        let mut ci = cand_head_end;
        let mut ok = true;

        while gi < gen_toks.len() && ci < cand_toks.len() {
            let gt = &gen_toks[gi];
            let ct = &cand_toks[ci];
            let g_after_dot = gi > 0
                && gen_toks[gi - 1].kind == SpanTokKind::Punct
                && gen_toks[gi - 1].text == ".";

            if !g_after_dot
                && gt.kind == SpanTokKind::Ident
                && let Some(&(h_idx, h_ty)) = hole_map.get(gt.text)
            {
                let matched_val = match h_ty {
                    LeanLiteralType::Type => {
                        if is_valid_type_hole_at(
                            &cand_toks,
                            ci,
                            &cand_type_positions,
                            &cand_forbidden,
                            &cand_lemma_list,
                        ) {
                            ci += 1;
                            Some(ct.text.to_owned())
                        } else {
                            None
                        }
                    }
                    LeanLiteralType::Nat
                    | LeanLiteralType::Int
                    | LeanLiteralType::String
                    | LeanLiteralType::Bool => {
                        let kind_ok = match h_ty {
                            LeanLiteralType::String => ct.kind == SpanTokKind::Str,
                            LeanLiteralType::Bool => ct.kind == SpanTokKind::Bool,
                            LeanLiteralType::Nat => {
                                let unary_minus = ci > 0
                                    && cand_toks[ci - 1].kind == SpanTokKind::Punct
                                    && cand_toks[ci - 1].text == "-"
                                    && (ci == 1 || is_expr_prefix_tok(&cand_toks[ci - 2]));
                                ct.kind == SpanTokKind::Int && !unary_minus
                            }
                            LeanLiteralType::Int => ct.kind == SpanTokKind::Int,
                            _ => false,
                        };
                        let has_type_hole = hole_defs.iter().any(|(_, ty, _)| ty.is_type_hole());
                        let type_ok = if has_type_hole {
                            kind_ok
                        } else {
                            kind_ok
                                && infer_literal_type(
                                    &cand_toks,
                                    ci,
                                    &cand_param_types,
                                    &cand_numeric_ctx,
                                )
                                .ok()
                                    == Some(h_ty)
                        };
                        if !cand_forbidden.contains_key(&ci) && type_ok {
                            ci += 1;
                            Some(ct.text.to_owned())
                        } else {
                            None
                        }
                    }
                    op_ty if op_ty.is_op_hole() => {
                        if ci + 2 < cand_toks.len()
                            && cand_toks[ci].kind == SpanTokKind::Ident
                            && cand_toks[ci + 1].kind == SpanTokKind::Punct
                            && cand_toks[ci + 1].text == "."
                            && cand_toks[ci + 2].kind == SpanTokKind::Ident
                            && !cand_bound.contains(&ci)
                            && !cand_forbidden.contains_key(&ci)
                            && !cand_lemma_list.contains(&ci)
                            && lookup_qualified_op_type(
                                cand_toks[ci].text,
                                cand_toks[ci + 2].text,
                                &cand_numeric_ctx,
                            ) == Some(op_ty)
                        {
                            let val = format!("{}.{}", cand_toks[ci].text, cand_toks[ci + 2].text);
                            ci += 3;
                            Some(val)
                        } else if !cand_bound.contains(&ci)
                            && !cand_forbidden.contains_key(&ci)
                            && !cand_lemma_list.contains(&ci)
                            && ct.kind == SpanTokKind::Ident
                            && lookup_unqualified_op_type(ct.text, &cand_numeric_ctx) == Some(op_ty)
                        {
                            ci += 1;
                            Some(ct.text.to_owned())
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                let Some(val) = matched_val else {
                    ok = false;
                    break;
                };
                match &captured[h_idx] {
                    None => captured[h_idx] = Some(val),
                    Some(prev) if prev == &val => {}
                    Some(_) => {
                        ok = false;
                        break;
                    }
                }
                gi += 1;
                continue;
            }

            if gen_bound.contains(&gi)
                && cand_bound.contains(&ci)
                && gt.kind == SpanTokKind::Ident
                && ct.kind == SpanTokKind::Ident
            {
                if record_alpha_pair(&mut fwd_alpha, &mut rev_alpha, gt.text, ct.text).is_err() {
                    ok = false;
                    break;
                }
                gi += 1;
                ci += 1;
                continue;
            }

            if gt.kind == ct.kind && gt.canonical == ct.canonical {
                gi += 1;
                ci += 1;
                continue;
            }

            ok = false;
            break;
        }

        if ok && gi == gen_toks.len() && ci == cand_toks.len() {
            let args: Option<Vec<String>> = captured.into_iter().collect();
            if let Some(concrete_args) = args {
                return Some(concrete_args);
            }
        }
    }

    None
}

/// Check if `raw_decl` references any free (non-bound, non-dotted) identifier from `local_names`
/// other than `self_name`, returning the first offending name if found.
pub(crate) fn check_decl_references_local_names(
    raw_decl: &str,
    local_names: &BTreeSet<String>,
    self_name: &str,
) -> Option<String> {
    if let Some((prefix, _)) = self_name.split_once('.')
        && local_names.contains(prefix)
    {
        return Some(prefix.to_owned());
    }
    let clean = strip_leading_attrs_and_modifiers(raw_decl);
    let toks = lex_lean_spans(clean);
    let assign_idx = find_top_level_punct_idx(&toks, ":=").unwrap_or(toks.len());
    let header_start = skip_decl_head(&toks, assign_idx);
    let bound = compute_bound_var_positions(&toks, assign_idx);
    for (i, t) in toks.iter().enumerate().skip(header_start) {
        let after_dot = i > 0 && toks[i - 1].kind == SpanTokKind::Punct && toks[i - 1].text == ".";
        if after_dot || bound.contains(&i) || t.kind != SpanTokKind::Ident {
            continue;
        }
        if t.text != self_name && local_names.contains(t.text) {
            return Some(t.text.to_owned());
        }
        if i + 2 < toks.len()
            && toks[i + 1].kind == SpanTokKind::Punct
            && toks[i + 1].text == "."
            && toks[i + 2].kind == SpanTokKind::Ident
        {
            let dotted = format!("{}.{}", t.text, toks[i + 2].text);
            if dotted != self_name && local_names.contains(&dotted) {
                return Some(dotted);
            }
        }
    }
    None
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

fn allocate_fresh_named_param(
    prefix: &str,
    existing_idents: &BTreeSet<&str>,
    next_num: &mut usize,
) -> String {
    loop {
        let cand = format!("{prefix}{}", *next_num);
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

    #[test]
    fn anti_unifies_polymorphic_list_and_option_theorems_deduplicating_type_holes() {
        let l1 = "theorem len_append_nat (xs ys : List Nat) (zs : List Nat) : (xs ++ ys ++ zs).length = xs.length + ys.length + zs.length := by simp [List.length_append]";
        let l2 = "theorem len_append_str (as bs : List String) (cs : List String) : (as ++ bs ++ cs).length = as.length + bs.length + cs.length := by simp [List.length_append]";
        let res =
            anti_unify_lean_pair(l1, l2, "len_append_nat_gen", 4).expect("poly List anti-unify");
        assert_eq!(res.holes.len(), 1, "{res:?}");
        assert_eq!(res.holes[0].name, "α0");
        assert_eq!(res.holes[0].lean_type, LeanLiteralType::Type);
        assert_eq!(res.member_args, vec![vec!["Nat"], vec!["String"]]);
        assert!(
            res.generalized_decl.starts_with(
                "theorem len_append_nat_gen (α0 : Type) (xs ys : List α0) (zs : List α0) :"
            ),
            "{}",
            res.generalized_decl
        );

        let o1 = "theorem opt_map_nat (o : Option Nat) : o.map id = o := by cases o <;> rfl";
        let o2 = "theorem opt_map_bool (x : Option Bool) : x.map id = x := by cases x <;> rfl";
        let ores =
            anti_unify_lean_pair(o1, o2, "opt_map_nat_gen", 4).expect("poly Option anti-unify");
        assert_eq!(ores.holes.len(), 1);
        assert_eq!(ores.holes[0].lean_type, LeanLiteralType::Type);
        assert_eq!(ores.member_args, vec![vec!["Nat"], vec!["Bool"]]);
        assert!(
            ores.generalized_decl
                .contains("theorem opt_map_nat_gen (α0 : Type) (o : Option α0) : o.map id = o"),
            "{}",
            ores.generalized_decl
        );

        let p1 = "def swap_nat_bool (p : Prod Nat Bool) : Prod Bool Nat := (p.2, p.1)";
        let p2 = "def swap_str_int (q : Prod String Int) : Prod Int String := (q.2, q.1)";
        let pres =
            anti_unify_lean_pair(p1, p2, "swap_nat_bool_gen", 4).expect("two type holes Prod");
        assert_eq!(pres.holes.len(), 2);
        assert_eq!(pres.holes[0].name, "α0");
        assert_eq!(pres.holes[1].name, "α1");
        assert_eq!(
            pres.member_args,
            vec![vec!["Nat", "Bool"], vec!["String", "Int"]]
        );
        assert!(
            pres.generalized_decl.contains(
                "def swap_nat_bool_gen (α0 : Type) (α1 : Type) (p : Prod α0 α1) : Prod α1 α0 := (p.2, p.1)"
            ),
            "{}",
            pres.generalized_decl
        );
    }

    #[test]
    fn emits_type_holes_before_literal_holes_and_avoids_alpha0_collision() {
        let a = "def take_nat (α0 : List Nat) : List Nat := (α0.take 2).reverse";
        let b = "def take_str (ys : List String) : List String := (ys.take 5).reverse";
        let res = anti_unify_lean_pair(a, b, "take_nat_gen", 4).expect("combined type + lit");
        assert_eq!(res.holes.len(), 2, "{res:?}");
        assert_eq!(res.holes[0].name, "α1");
        assert_eq!(res.holes[0].lean_type, LeanLiteralType::Type);
        assert_eq!(res.holes[1].name, "p0");
        assert_eq!(res.holes[1].lean_type, LeanLiteralType::Nat);
        assert_eq!(res.member_args, vec![vec!["Nat", "2"], vec!["String", "5"]]);
        assert!(
            res.generalized_decl.contains(
                "def take_nat_gen (α1 : Type) (p0 : Nat) (α0 : List α1) : List α1 := (α0.take p0).reverse"
            ),
            "{}",
            res.generalized_decl
        );
    }

    #[test]
    fn anti_unifies_higher_order_pure_operator_and_relation_holes() {
        let f1 = "def fold_min (xs : List Nat) (init : Nat) : Nat := xs.foldl Nat.min init";
        let f2 = "def fold_max (ys : List Nat) (acc : Nat) : Nat := ys.foldl Nat.max acc";
        let res = anti_unify_lean_pair(f1, f2, "fold_min_gen", 4).expect("NatBinOp anti-unify");
        assert_eq!(res.holes.len(), 1, "{res:?}");
        assert_eq!(res.holes[0].name, "op0");
        assert_eq!(res.holes[0].lean_type, LeanLiteralType::NatBinOp);
        assert_eq!(res.member_args, vec![vec!["Nat.min"], vec!["Nat.max"]]);
        assert!(
            res.generalized_decl.contains(
                "def fold_min_gen (op0 : Nat → Nat → Nat) (xs : List Nat) (init : Nat) : Nat := xs.foldl op0 init"
            ),
            "{}",
            res.generalized_decl
        );

        let b1 = "def comb_and (a b : Bool) : Bool := Bool.and a b";
        let b2 = "def comb_or (x y : Bool) : Bool := Bool.or x y";
        let bres = anti_unify_lean_pair(b1, b2, "comb_and_gen", 4).expect("BoolBinOp anti-unify");
        assert_eq!(bres.holes[0].lean_type, LeanLiteralType::BoolBinOp);
        assert!(
            bres.generalized_decl.contains(
                "def comb_and_gen (op0 : Bool → Bool → Bool) (a b : Bool) : Bool := op0 a b"
            ),
            "{}",
            bres.generalized_decl
        );

        let r1 = "def rel_le (a b : Nat) : Prop := LE.le a b";
        let r2 = "def rel_lt (x y : Nat) : Prop := LT.lt x y";
        let rres = anti_unify_lean_pair(r1, r2, "rel_le_gen", 4).expect("NatBinRel anti-unify");
        assert_eq!(rres.holes[0].lean_type, LeanLiteralType::NatBinRel);
        assert_eq!(rres.member_args, vec![vec!["LE.le"], vec!["LT.lt"]]);
        assert!(
            rres.generalized_decl
                .contains("def rel_le_gen (op0 : Nat → Nat → Prop) (a b : Nat) : Prop := op0 a b"),
            "{}",
            rres.generalized_decl
        );
    }

    #[test]
    fn fails_closed_on_unsafe_type_and_operator_holes() {
        // 1. Type-specific tactics (`omega`, `decide`, `bv_decide`) with type holes fail closed.
        let o1 = "theorem a (n : Nat) : n + 0 = n := by omega";
        let o2 = "theorem b (x : Int) : x + 0 = x := by omega";
        let oerr = anti_unify_lean_pair(o1, o2, "a_gen", 4).unwrap_err();
        assert!(oerr.contains("omega"), "{oerr}");

        let d1 = "theorem d1 (x : Nat) : x = x := by decide";
        let d2 = "theorem d2 (y : String) : y = y := by decide";
        let derr = anti_unify_lean_pair(d1, d2, "d1_gen", 4).unwrap_err();
        assert!(derr.contains("decide"), "{derr}");

        // 2. Qualified prefix `Nat.add` vs `Int.add` fails closed (incompatible op signatures, never abstracts `Nat`).
        let q1 = "def q1 (x y : Nat) : Nat := Nat.add x y";
        let q2 = "def q2 (a b : Int) : Int := Int.add a b";
        assert!(anti_unify_lean_pair(q1, q2, "q1_gen", 4).is_err());

        // 3. Typeclass operators (`+` on bare `α`, `==` on `List α` without `[BEq]`) fail closed.
        let add1 = "def add1 (x : Nat) : Nat := x + x";
        let add2 = "def add2 (y : Int) : Int := y + y";
        let add_err = anti_unify_lean_pair(add1, add2, "add1_gen", 4).unwrap_err();
        assert!(add_err.contains("typeclass"), "{add_err}");

        let beq1 = "def beq1 (xs ys : List Nat) : Bool := xs == ys";
        let beq2 = "def beq2 (as bs : List String) : Bool := as == bs";
        let beq_err = anti_unify_lean_pair(beq1, beq2, "beq1_gen", 4).unwrap_err();
        assert!(beq_err.contains("BEq"), "{beq_err}");

        // 4. Higher-kinded type constructor (`List Nat` vs `Array Nat`) fails closed.
        let hk1 = "def hk1 (xs : List Nat) : Nat := xs.length";
        let hk2 = "def hk2 (xs : Array Nat) : Nat := xs.length";
        assert!(anti_unify_lean_pair(hk1, hk2, "hk1_gen", 4).is_err());
    }

    #[test]
    fn structural_poly_hash_and_generalized_matching_support_third_file_reuse() {
        let a = "theorem opt_map_nat (o : Option Nat) : o.map id = o := by cases o <;> rfl";
        let b = "theorem opt_map_bool (x : Option Bool) : x.map id = x := by cases x <;> rfl";
        let c =
            "theorem opt_map_str (opt : Option String) : opt.map id = opt := by cases opt <;> rfl";
        assert_eq!(
            compute_structural_poly_blake3(a),
            compute_structural_poly_blake3(b)
        );
        assert_eq!(
            compute_structural_poly_blake3(a),
            compute_structural_poly_blake3(c)
        );

        let res = anti_unify_lean_pair(a, b, "opt_map_nat_gen", 4).expect("anti-unify");
        assert!(has_leading_hole_binders(&res.generalized_decl));
        let matched = match_lean_decl_against_generalized(&res.generalized_decl, c, 4);
        assert_eq!(matched, Some(vec!["String".to_owned()]));
    }
}
