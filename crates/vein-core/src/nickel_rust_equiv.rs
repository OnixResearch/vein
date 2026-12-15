//! Pure, zero-I/O cross-language **Rust <-> Nickel** semantic equivalence and drift
//! proof synthesizer for Lean 4.
//!
//! Extracts named Nickel contract predicates from `.ncl` sources (top-level `let` bindings,
//! record/module fields, and pure predicate functions), lowers supported expressions
//! (anchored ASCII regexes, string length/equality/set-membership checks, boolean
//! combinators, and unsigned integer range bounds) into exact Lean 4 `List UInt8 -> Bool`
//! or `UInt64 -> Bool` definitions, pairs them with matching-signature Rust validators via
//! domain-name affinity, and synthesizes self-contained Lean 4 equivalence, directional
//! implication, and `bv_decide` pointwise counterexample probes (0 `sorry`, 0 `axiom`).
//!
//! Strictly fail-closed: unsupported Nickel or regex constructs (non-ASCII bytes,
//! unanchored patterns, backreferences, lookarounds, negated character classes, `.`,
//! shorthand classes like `\d`/`\w`/`\s`, alternation inside repetition, string
//! interpolation, or floating-point literals) are cleanly skipped and never panic.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use syn::spanned::Spanned;

use crate::algo_equiv::{IndexedAlgoFn, index_algo_functions};
use crate::extract::lean_proof::{
    LEAN_LEAF_SOLVE_INLINE, check_lean_proof_soundness_tokens, emit_bytes_lit,
    extract_lean_sig_key, sanitize_lean_ident, strip_standalone_lean_preamble,
    synthesize_lean_equiv_theorem_with_context, write_lean_solve_block,
};
use crate::extract::{
    FileEdit, FileEditKind, apply_file_edits, is_ident_continue, is_ident_start,
    line_col_to_byte_offset,
};
use crate::schema_drift::canonical_schema_name;
use crate::semantic_drift::{
    DriftRelation, DriftSite, RustDriftRepairPlan, build_lowercase_hex_repair,
    build_non_empty_guard_repair, classify_drift_probes, find_item_fn_at_site,
    has_domain_name_affinity, parse_bv_decide_counterexample, single_str_param_name,
    synthesize_full_input_witness,
};

/// Header comment for standalone Lean 4 Rust <-> Nickel probes.
pub const LEAN_RUST_NICKEL_HEADER: &str =
    "-- Auto-generated Lean 4 Rust <-> Nickel equivalence/drift probe synthesized by `vein`.";

const LEAN_STRIP_PREFIX_HELPER: &str = concat!(
    "def __vein_stripPrefix {α : Type} [BEq α] : List α → List α → Option (List α)\n",
    "  | rest, [] => Option.some rest\n",
    "  | x :: rest, p :: ps => if x == p then __vein_stripPrefix rest ps else Option.none\n",
    "  | [], _ :: _ => Option.none\n\n",
);

const LEAN_STRIP_SUFFIX_HELPER: &str = concat!(
    "def __vein_stripSuffix {α : Type} [BEq α] (xs suf : List α) : Option (List α) :=\n",
    "  (__vein_stripPrefix xs.reverse suf.reverse).map List.reverse\n\n",
);

const LEAN_LIST_ALL_IMP_HELPER: &str = concat!(
    "theorem __vein_list_all_imp (xs : List UInt8) (p q : UInt8 → Bool)\n",
    "    (hpq : ∀ b, p b = true → q b = true) (h : xs.all p = true) : xs.all q = true := by\n",
    "  rw [List.all_eq_true] at h ⊢; intro b hb; exact hpq b (h b hb)\n\n",
);

const LEAN_NZ_GRIND_BRANCH: &str = "(have __vein_nz : ∀ (n : UInt64), (n > (0 : UInt64)) = (!(n == (0 : UInt64))) := by (intro n; solve | grind | omega); have __vein_ge1 : ∀ (n : UInt64), (n >= (1 : UInt64)) = (!(n == (0 : UInt64))) := by (intro n; solve | grind | omega); grind)";

// ---------------------------------------------------------------------------
// Public Types
// ---------------------------------------------------------------------------

/// Expected `schema_version` of Kamacite's sandboxed Nickel contract export manifest.
pub const KAMACITE_NICKEL_CONTRACTS_SCHEMA_VERSION: &str = "kamacite.vein-nickel-contracts.v1";

/// One evaluated Nickel contract specification imported from Kamacite's
/// `kamacite.vein-nickel-contracts.v1` manifest (e.g. a resolved regex pattern from
/// `let`-bound regexes, record merges `&`, or relative `import` modules).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct NickelContractSpec {
    pub repo: String,
    pub path: String,
    pub symbol: String,
    pub line: usize,
    pub regex_pattern: String,
    pub source_snippet: String,
}

/// Input domain of a lowered Nickel contract predicate.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
#[serde(rename_all = "kebab-case")]
pub enum NickelDomainKind {
    String,
    Integer,
}

/// One extracted and Lean-4-lowered Nickel contract predicate.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct NickelContractPredicate {
    pub repo: String,
    pub path: String,
    pub symbol: String,
    pub line: usize,
    pub domain_kind: NickelDomainKind,
    pub param_ty_key: String,
    pub lean_expr: String,
    pub ir_summary: String,
    pub source_snippet: String,
}

/// A cross-language `(Rust validator, Nickel contract predicate)` pair ready for
/// Lean 4 kernel verification and drift classification.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct RustNickelDriftCandidate {
    pub rust_site: DriftSite,
    pub nickel_site: DriftSite,
    pub signature_key: String,
    pub shared_stems: Vec<String>,
    pub rust_ir: String,
    pub nickel_ir: String,
    pub nickel_predicate: NickelContractPredicate,
    pub equiv_probe_lean: String,
    pub rust_implies_nickel_lean: String,
    pub nickel_implies_rust_lean: String,
    pub pointwise_cex_lean: Option<String>,
}

/// Verified cross-language Rust <-> Nickel equivalence or drift finding produced after
/// running the Lean 4 probes in [`RustNickelDriftCandidate`].
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct RustNickelDriftFinding {
    pub rust_site: DriftSite,
    pub nickel_site: DriftSite,
    pub relation: DriftRelation,
    pub signature_key: String,
    pub shared_stems: Vec<String>,
    pub rust_ir: String,
    pub nickel_ir: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_input_witness: Option<String>,
    #[serde(default)]
    pub high_confidence: bool,
}

/// Deterministic, fail-closed tightening edit plan for a weaker Nickel regex contract whose
/// paired Rust validators reject uppercase hex (`'A'..='F'`).
///
/// The CLI must verify [`Self::tightened_source`] against every site in
/// [`Self::paired_rust_sites`] via Lean 4 (`ProvenEquivalent`) before applying [`Self::edit`].
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct NickelTighteningPlan {
    pub repo: String,
    pub path: String,
    pub symbol: String,
    pub line: usize,
    pub old_regex: String,
    pub new_regex: String,
    pub tightened_source: String,
    pub edit: crate::extract::FileEdit,
    pub paired_rust_sites: Vec<DriftSite>,
    pub summary: String,
}

/// Compute a deterministic BLAKE3 fingerprint for caching the Lean 4 probe verdict of a
/// [`RustNickelDriftCandidate`].
pub fn rust_nickel_probe_fingerprint(candidate: &RustNickelDriftCandidate) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"vein-rust-nickel-probe-v1\0");
    hasher.update(candidate.equiv_probe_lean.as_bytes());
    hasher.update(b"\0");
    hasher.update(candidate.rust_implies_nickel_lean.as_bytes());
    hasher.update(b"\0");
    hasher.update(candidate.nickel_implies_rust_lean.as_bytes());
    hasher.update(b"\0");
    if let Some(cex) = candidate.pointwise_cex_lean.as_deref() {
        hasher.update(cex.as_bytes());
    }
    hasher.finalize().to_hex().to_string()
}

fn ir_requires_nonempty_str(rust_ir: &str) -> bool {
    let is_conjunction_or_guard = rust_ir.starts_with("(and ")
        || rust_ir.starts_with("(if (eq (len $P0) int(0)) bool(false)")
        || rust_ir.starts_with("(not (eq (len $P0) int(0)))")
        || rust_ir.starts_with("(ne (len $P0) int(0))")
        || rust_ir.starts_with("(gt (len $P0) int(0))")
        || rust_ir.starts_with("(ge (len $P0) int(1))");
    if !is_conjunction_or_guard {
        return false;
    }
    rust_ir.contains("(not (eq (len $P0) int(0)))")
        || rust_ir.contains("(not (eq int(0) (len $P0)))")
        || rust_ir.contains("(ne (len $P0) int(0))")
        || rust_ir.contains("(ne int(0) (len $P0))")
        || rust_ir.contains("(gt (len $P0) int(0))")
        || rust_ir.contains("(lt int(0) (len $P0))")
        || rust_ir.contains("(ge (len $P0) int(1))")
        || rust_ir.contains("(le int(1) (len $P0))")
        || rust_ir.contains("(if (eq (len $P0) int(0)) bool(false)")
}

fn synthesize_empty_string_witness(
    candidate: &RustNickelDriftCandidate,
    relation: DriftRelation,
    counterexample: Option<&str>,
) -> Option<String> {
    if counterexample.is_some()
        || candidate.nickel_predicate.domain_kind != NickelDomainKind::String
    {
        return None;
    }
    if relation == DriftRelation::StrictlyWeaker
        && candidate.nickel_ir.starts_with("(iter_all (bytes $P0)")
        && ir_requires_nonempty_str(&candidate.rust_ir)
    {
        return Some(String::new());
    }
    if relation == DriftRelation::StrictlyStronger
        && candidate.rust_ir.starts_with("(iter_all (bytes $P0)")
        && ir_requires_nonempty_str(&candidate.nickel_ir)
    {
        return Some(String::new());
    }
    None
}

/// Classify a [`RustNickelDriftCandidate`] from the pass/fail outcomes of its Lean 4
/// probes and an already-parsed optional counterexample string (e.g. from cache).
pub fn build_rust_nickel_finding_with_counterexample(
    candidate: &RustNickelDriftCandidate,
    equiv_ok: bool,
    rust_implies_nickel_ok: bool,
    nickel_implies_rust_ok: bool,
    parsed_counterexample: Option<String>,
) -> RustNickelDriftFinding {
    let relation = classify_drift_probes(equiv_ok, rust_implies_nickel_ok, nickel_implies_rust_ok);
    let counterexample = if relation == DriftRelation::ProvenEquivalent {
        None
    } else {
        parsed_counterexample
    };
    let full_input_witness = if relation == DriftRelation::ProvenEquivalent {
        None
    } else {
        synthesize_full_input_witness(
            &candidate.rust_ir,
            &candidate.nickel_ir,
            counterexample.as_deref(),
        )
        .or_else(|| synthesize_empty_string_witness(candidate, relation, counterexample.as_deref()))
    };
    let has_witness = counterexample.is_some() || full_input_witness.is_some();
    let exact_core_match =
        symbols_have_exact_core_match(&candidate.rust_site.symbol, &candidate.nickel_site.symbol);
    let high_confidence = relation == DriftRelation::ProvenEquivalent
        || (matches!(
            relation,
            DriftRelation::StrictlyWeaker | DriftRelation::StrictlyStronger
        ) && has_witness)
        || exact_core_match
        || candidate.shared_stems.len() >= 2;
    RustNickelDriftFinding {
        rust_site: candidate.rust_site.clone(),
        nickel_site: candidate.nickel_site.clone(),
        relation,
        signature_key: candidate.signature_key.clone(),
        shared_stems: candidate.shared_stems.clone(),
        rust_ir: candidate.rust_ir.clone(),
        nickel_ir: candidate.nickel_ir.clone(),
        counterexample,
        full_input_witness,
        high_confidence,
    }
}

/// Classify a [`RustNickelDriftCandidate`] from the pass/fail outcomes of its Lean 4
/// probes and optional `bv_decide` counterexample output.
pub fn build_rust_nickel_finding(
    candidate: &RustNickelDriftCandidate,
    equiv_ok: bool,
    rust_implies_nickel_ok: bool,
    nickel_implies_rust_ok: bool,
    pointwise_cex_output: Option<&str>,
) -> RustNickelDriftFinding {
    let parsed = pointwise_cex_output.and_then(parse_bv_decide_counterexample);
    build_rust_nickel_finding_with_counterexample(
        candidate,
        equiv_ok,
        rust_implies_nickel_ok,
        nickel_implies_rust_ok,
        parsed,
    )
}

// ---------------------------------------------------------------------------
// Nickel Lexer (Pure, Total, Zero-I/O)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum TokKind {
    Ident(String),
    Keyword(String),
    Str(String),
    Int(u64),
    Punct(String),
    UnsupportedLit,
}

#[derive(Debug, Clone)]
struct Tok {
    kind: TokKind,
    start: usize,
    end: usize,
    line: usize,
}

impl Tok {
    fn is_kw(&self, kw: &str) -> bool {
        matches!(&self.kind, TokKind::Keyword(k) if k == kw)
    }

    fn is_punct(&self, p: &str) -> bool {
        matches!(&self.kind, TokKind::Punct(s) if s == p)
    }

    fn as_ident(&self) -> Option<&str> {
        match &self.kind {
            TokKind::Ident(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_str(&self) -> Option<&str> {
        match &self.kind {
            TokKind::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_int(&self) -> Option<u64> {
        match self.kind {
            TokKind::Int(v) => Some(v),
            _ => None,
        }
    }
}

const NICKEL_KEYWORDS: &[&str] = &[
    "else", "false", "forall", "fun", "if", "import", "in", "let", "match", "null", "rec", "then",
    "true",
];

const TWO_CHAR_PUNCTS: &[&str] = &[
    "=>", "==", "!=", "<=", ">=", "&&", "||", "|>", "->", "++", "..",
];

fn unescape_plain_nickel_string(raw_body: &str) -> Option<String> {
    if raw_body.contains("%{") {
        return None;
    }
    let mut out = String::with_capacity(raw_body.len());
    let mut chars = raw_body.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            let esc = chars.next()?;
            match esc {
                '\\' => out.push('\\'),
                '"' => out.push('"'),
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                't' => out.push('\t'),
                '%' => out.push('%'),
                other => {
                    // Fail closed on arbitrary escape sequences (e.g. \xNN / \u{...}).
                    let _ = other;
                    return None;
                }
            }
        } else {
            out.push(c);
        }
    }
    Some(out)
}

fn lex_plain_string(src: &str, start: usize) -> Option<(usize, TokKind)> {
    let tail = src.get(start..)?;
    let mut chars = tail.char_indices().skip(1);
    while let Some((rel, ch)) = chars.next() {
        match ch {
            '\\' => {
                chars.next()?;
            }
            '"' => {
                let raw_body = tail.get(1..rel)?;
                let end = start + rel + 1;
                let kind = match unescape_plain_nickel_string(raw_body) {
                    Some(decoded) => TokKind::Str(decoded),
                    None => TokKind::UnsupportedLit,
                };
                return Some((end, kind));
            }
            _ => {}
        }
    }
    None
}

fn lex_multiline_string(src: &str, start: usize) -> Option<(usize, TokKind)> {
    let tail = src.get(start..)?;
    if !tail.starts_with('m') {
        return None;
    }
    let after_m = tail.get(1..)?;
    let percents = after_m.bytes().take_while(|&b| b == b'%').count();
    if percents == 0 || !after_m.get(percents..)?.starts_with('"') {
        return None;
    }
    let body_rel = 1 + percents + 1;
    let close = format!("\"{}", "%".repeat(percents));
    let interp = format!("{}{{", "%".repeat(percents));
    let body_tail = tail.get(body_rel..)?;
    let close_rel = body_tail.find(&close)?;
    let body = body_tail.get(..close_rel)?;
    let end = start + body_rel + close_rel + close.len();
    let kind = if body.contains(&interp) {
        TokKind::UnsupportedLit
    } else {
        TokKind::Str(body.to_owned())
    };
    Some((end, kind))
}

fn lex_nickel(src: &str) -> Vec<Tok> {
    let mut tokens = Vec::new();
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut line = 1usize;

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Line comment `# ...`
        if b == b'#' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Multiline / raw string `m%"..."%`
        if b == b'm' && bytes.get(i + 1) == Some(&b'%') {
            if let Some((end, kind)) = lex_multiline_string(src, i) {
                let start_line = line;
                if let Some(span) = src.get(i..end) {
                    line += span.bytes().filter(|&x| x == b'\n').count();
                }
                tokens.push(Tok {
                    kind,
                    start: i,
                    end,
                    line: start_line,
                });
                i = end;
                continue;
            }
            // Unterminated multiline string: stop lexing cleanly.
            break;
        }
        // Plain string `"..."`
        if b == b'"' {
            if let Some((end, kind)) = lex_plain_string(src, i) {
                let start_line = line;
                if let Some(span) = src.get(i..end) {
                    line += span.bytes().filter(|&x| x == b'\n').count();
                }
                tokens.push(Tok {
                    kind,
                    start: i,
                    end,
                    line: start_line,
                });
                i = end;
                continue;
            }
            break;
        }
        // Numeric literal
        if b.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
            }
            let is_float =
                bytes.get(i) == Some(&b'.') && bytes.get(i + 1).is_some_and(u8::is_ascii_digit);
            if is_float {
                i += 1;
                while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                }
                tokens.push(Tok {
                    kind: TokKind::UnsupportedLit,
                    start,
                    end: i,
                    line,
                });
            } else {
                let raw = src.get(start..i).unwrap_or_default().replace('_', "");
                let kind = match raw.parse::<u64>() {
                    Ok(v) => TokKind::Int(v),
                    Err(_) => TokKind::UnsupportedLit,
                };
                tokens.push(Tok {
                    kind,
                    start,
                    end: i,
                    line,
                });
            }
            continue;
        }
        // Identifier or keyword
        if let Some(ch) = src.get(i..).and_then(|s| s.chars().next())
            && is_ident_start(ch)
        {
            let start = i;
            let tail = src.get(i..).unwrap_or_default();
            let len = tail
                .find(|c: char| !is_ident_continue(c))
                .unwrap_or(tail.len());
            i += len;
            let text = src.get(start..i).unwrap_or_default();
            let kind = if NICKEL_KEYWORDS.contains(&text) {
                TokKind::Keyword(text.to_owned())
            } else {
                TokKind::Ident(text.to_owned())
            };
            tokens.push(Tok {
                kind,
                start,
                end: i,
                line,
            });
            continue;
        }
        // Two-char punctuation
        if let Some(two) = src.get(i..i + 2)
            && TWO_CHAR_PUNCTS.contains(&two)
        {
            tokens.push(Tok {
                kind: TokKind::Punct(two.to_owned()),
                start: i,
                end: i + 2,
                line,
            });
            i += 2;
            continue;
        }
        // Single-char punctuation / fallback
        let ch_len = src
            .get(i..)
            .and_then(|s| s.chars().next())
            .map_or(1, char::len_utf8);
        let text = src.get(i..i + ch_len).unwrap_or_default();
        tokens.push(Tok {
            kind: TokKind::Punct(text.to_owned()),
            start: i,
            end: i + ch_len,
            line,
        });
        i += ch_len;
    }

    tokens
}

// ---------------------------------------------------------------------------
// Anchored ASCII Regex Parser & Lean 4 Lowerer
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
struct AsciiCharClass {
    /// Sorted, merged inclusive ASCII byte ranges (each `0 <= lo <= hi <= 127`).
    ranges: Vec<(u8, u8)>,
}

impl AsciiCharClass {
    fn from_ranges(mut ranges: Vec<(u8, u8)>) -> Option<Self> {
        if ranges.is_empty() {
            return None;
        }
        for &(lo, hi) in &ranges {
            if lo > hi || hi > 127 {
                return None;
            }
        }
        ranges.sort_unstable();
        let mut merged: Vec<(u8, u8)> = Vec::with_capacity(ranges.len());
        for (lo, hi) in ranges {
            if let Some(last) = merged.last_mut()
                && lo <= last.1.saturating_add(1)
            {
                if hi > last.1 {
                    last.1 = hi;
                }
                continue;
            }
            merged.push((lo, hi));
        }
        Some(Self { ranges: merged })
    }

    fn to_lean_lambda(&self) -> String {
        let mut parts: Vec<String> = Vec::with_capacity(self.ranges.len());
        for &(lo, hi) in &self.ranges {
            if lo == hi {
                parts.push(format!("(b == ({lo} : UInt8))"));
            } else {
                parts.push(format!("((b >= ({lo} : UInt8)) && (b <= ({hi} : UInt8)))"));
            }
        }
        let body = fold_left_binop(&parts, "||");
        format!("(fun b : UInt8 => {body})")
    }

    fn ir_summary(&self) -> String {
        let mut out = String::from("[");
        for &(lo, hi) in &self.ranges {
            let push_b = |buf: &mut String, byte: u8| {
                if byte.is_ascii_graphic() && !matches!(byte, b'[' | b']' | b'\\' | b'-') {
                    buf.push(char::from(byte));
                } else {
                    let _ = write!(buf, "\\x{byte:02x}");
                }
            };
            push_b(&mut out, lo);
            if lo != hi {
                out.push('-');
                push_b(&mut out, hi);
            }
        }
        out.push(']');
        out
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Quantifier {
    Exact(u64),
    Range { min: u64, max: Option<u64> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum RegexBody {
    CharClassRepeat {
        class: AsciiCharClass,
        quant: Quantifier,
    },
    LiteralAlternation(Vec<Vec<u8>>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct AnchoredRegex {
    prefix: Vec<u8>,
    body: Option<RegexBody>,
    suffix: Vec<u8>,
}

fn is_regex_meta(b: u8) -> bool {
    matches!(
        b,
        b'.' | b'^'
            | b'$'
            | b'*'
            | b'+'
            | b'?'
            | b'('
            | b')'
            | b'['
            | b']'
            | b'{'
            | b'}'
            | b'|'
            | b'\\'
    )
}

fn unescape_regex_literal_escape(next: u8) -> Option<u8> {
    // Only allow explicit literal escapes of punctuation/metacharacters.
    // Reject shorthand classes (`\d`, `\w`, `\s`, `\b`), backreferences (`\1`..`\9`),
    // and Unicode properties (`\p`).
    match next {
        b'.' | b'-' | b'/' | b'_' | b':' | b'+' | b'\\' | b'^' | b'$' | b'*' | b'?' | b'('
        | b')' | b'[' | b']' | b'{' | b'}' | b'|' | b',' => Some(next),
        _ => None,
    }
}

fn parse_char_class(bytes: &[u8], start: usize) -> Option<(AsciiCharClass, usize)> {
    // Expect `bytes[start] == b'['`.
    if bytes.get(start) != Some(&b'[') {
        return None;
    }
    let mut i = start + 1;
    // Fail closed on negated classes (`[^...]`) — UTF-8 multi-byte chars cannot match 1 byte.
    if bytes.get(i) == Some(&b'^') {
        return None;
    }
    let mut atoms: Vec<(u8, bool)> = Vec::new(); // (byte, was_escaped)
    while i < bytes.len() {
        let b = bytes[i];
        if !b.is_ascii() {
            return None;
        }
        if b == b']' {
            if atoms.is_empty() {
                return None;
            }
            let ranges = build_char_class_ranges(&atoms)?;
            let class = AsciiCharClass::from_ranges(ranges)?;
            return Some((class, i + 1));
        }
        if b == b'[' {
            // Fail closed on POSIX classes like `[[:alpha:]]` or nested brackets.
            return None;
        }
        if b == b'\\' {
            let esc = *bytes.get(i + 1)?;
            let decoded = unescape_regex_literal_escape(esc)?;
            atoms.push((decoded, true));
            i += 2;
        } else {
            atoms.push((b, false));
            i += 1;
        }
    }
    None
}

fn build_char_class_ranges(atoms: &[(u8, bool)]) -> Option<Vec<(u8, u8)>> {
    let mut ranges = Vec::new();
    let mut i = 0usize;
    while i < atoms.len() {
        let (b, _) = atoms[i];
        if i + 2 < atoms.len() && atoms[i + 1] == (b'-', false) {
            let (hi, _) = atoms[i + 2];
            if b > hi {
                return None;
            }
            ranges.push((b, hi));
            i += 3;
        } else {
            ranges.push((b, b));
            i += 1;
        }
    }
    Some(ranges)
}

fn parse_quantifier(bytes: &[u8], start: usize) -> Option<(Quantifier, usize)> {
    let Some(&b) = bytes.get(start) else {
        return Some((Quantifier::Exact(1), start));
    };
    let (quant, end) = match b {
        b'*' => (Quantifier::Range { min: 0, max: None }, start + 1),
        b'+' => (Quantifier::Range { min: 1, max: None }, start + 1),
        b'?' => (
            Quantifier::Range {
                min: 0,
                max: Some(1),
            },
            start + 1,
        ),
        b'{' => {
            let mut i = start + 1;
            let n1_start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i == n1_start {
                return None;
            }
            let min = std::str::from_utf8(bytes.get(n1_start..i)?)
                .ok()?
                .parse::<u64>()
                .ok()?;
            match bytes.get(i) {
                Some(&b'}') => (Quantifier::Exact(min), i + 1),
                Some(&b',') => {
                    i += 1;
                    if bytes.get(i) == Some(&b'}') {
                        (Quantifier::Range { min, max: None }, i + 1)
                    } else {
                        let n2_start = i;
                        while i < bytes.len() && bytes[i].is_ascii_digit() {
                            i += 1;
                        }
                        if i == n2_start || bytes.get(i) != Some(&b'}') {
                            return None;
                        }
                        let max = std::str::from_utf8(bytes.get(n2_start..i)?)
                            .ok()?
                            .parse::<u64>()
                            .ok()?;
                        if min > max {
                            return None;
                        }
                        let q = if min == max {
                            Quantifier::Exact(min)
                        } else {
                            Quantifier::Range {
                                min,
                                max: Some(max),
                            }
                        };
                        (q, i + 1)
                    }
                }
                _ => return None,
            }
        }
        _ => return Some((Quantifier::Exact(1), start)),
    };
    // Fail closed on lazy/possessive modifiers (`+?`, `*?`, `{M,N}?`).
    if matches!(bytes.get(end), Some(b'?' | b'+' | b'*' | b'{')) {
        return None;
    }
    Some((quant, end))
}

fn parse_literal_alt_group(bytes: &[u8], start: usize) -> Option<(Vec<Vec<u8>>, usize)> {
    if bytes.get(start) != Some(&b'(') {
        return None;
    }
    let mut i = start + 1;
    // Allow non-capturing `(?:...)`, reject lookarounds / flags `(?=...`, `(?!...`, `(?i)`.
    if bytes.get(i) == Some(&b'?') {
        if bytes.get(i + 1) == Some(&b':') {
            i += 2;
        } else {
            return None;
        }
    }
    let mut alts: Vec<Vec<u8>> = Vec::new();
    let mut cur: Vec<u8> = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if !b.is_ascii() {
            return None;
        }
        match b {
            b')' => {
                // Fail closed if the group itself is quantified (e.g. `(ab|cd)+`).
                if matches!(bytes.get(i + 1), Some(b'*' | b'+' | b'?' | b'{')) {
                    return None;
                }
                alts.push(cur);
                return Some((alts, i + 1));
            }
            b'|' => {
                alts.push(cur);
                cur = Vec::new();
                i += 1;
            }
            b'\\' => {
                let esc = *bytes.get(i + 1)?;
                let decoded = unescape_regex_literal_escape(esc)?;
                cur.push(decoded);
                i += 2;
            }
            other if is_regex_meta(other) => return None,
            other => {
                cur.push(other);
                i += 1;
            }
        }
    }
    None
}

fn parse_anchored_ascii_regex(pattern: &str) -> Option<AnchoredRegex> {
    if !pattern.is_ascii() {
        return None;
    }
    let inner = pattern.strip_prefix('^')?.strip_suffix('$')?;
    let bytes = inner.as_bytes();
    let mut i = 0usize;
    let mut prefix: Vec<u8> = Vec::new();
    let mut body: Option<RegexBody> = None;
    let mut suffix: Vec<u8> = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        match b {
            b'\\' => {
                let esc = *bytes.get(i + 1)?;
                let decoded = unescape_regex_literal_escape(esc)?;
                // Fail closed if a literal byte is quantified (e.g. `a+`).
                if matches!(bytes.get(i + 2), Some(b'*' | b'+' | b'?' | b'{')) {
                    return None;
                }
                if body.is_none() {
                    prefix.push(decoded);
                } else {
                    suffix.push(decoded);
                }
                i += 2;
            }
            b'[' => {
                if body.is_some() {
                    // More than one character-class repeat is outside our single-slice fragment.
                    return None;
                }
                let (class, after_class) = parse_char_class(bytes, i)?;
                let (quant, after_quant) = parse_quantifier(bytes, after_class)?;
                body = Some(RegexBody::CharClassRepeat { class, quant });
                i = after_quant;
            }
            b'(' => {
                if body.is_some() {
                    return None;
                }
                let (alts, after_grp) = parse_literal_alt_group(bytes, i)?;
                body = Some(RegexBody::LiteralAlternation(alts));
                i = after_grp;
            }
            other if is_regex_meta(other) => return None,
            other => {
                // Fail closed if a bare literal character is quantified (e.g. `a{3}`, `x+`).
                if matches!(bytes.get(i + 1), Some(b'*' | b'+' | b'?' | b'{')) {
                    return None;
                }
                if body.is_none() {
                    prefix.push(other);
                } else {
                    suffix.push(other);
                }
                i += 1;
            }
        }
    }

    // If `body` is a `LiteralAlternation`, combine prefix & suffix directly into each alternative
    // so `^pre_(a|b)_suf$` lowers cleanly to a disjunction of exact byte-list equalities.
    if let Some(RegexBody::LiteralAlternation(alts)) = body {
        let combined: Vec<Vec<u8>> = alts
            .into_iter()
            .map(|mid| {
                let mut full = Vec::with_capacity(prefix.len() + mid.len() + suffix.len());
                full.extend_from_slice(&prefix);
                full.extend_from_slice(&mid);
                full.extend_from_slice(&suffix);
                full
            })
            .collect();
        return Some(AnchoredRegex {
            prefix: Vec::new(),
            body: Some(RegexBody::LiteralAlternation(combined)),
            suffix: Vec::new(),
        });
    }

    Some(AnchoredRegex {
        prefix,
        body,
        suffix,
    })
}

fn fold_left_binop(parts: &[String], op: &str) -> String {
    let mut iter = parts.iter();
    let Some(first) = iter.next() else {
        return "false".to_owned();
    };
    let mut acc = first.clone();
    for next in iter {
        acc = format!("({acc} {op} {next})");
    }
    acc
}

fn render_char_class_repeat_lean(
    var: &str,
    class: &AsciiCharClass,
    quant: Quantifier,
    out_u8_preds: &mut BTreeSet<String>,
) -> String {
    let lam = class.to_lean_lambda();
    out_u8_preds.insert(lam.clone());
    let all_expr = format!("(({var}).all {lam})");
    match quant {
        Quantifier::Exact(0) => format!("((({var}).length.toUInt64) == (0 : UInt64))"),
        Quantifier::Exact(n) => {
            format!("(((({var}).length.toUInt64) == ({n} : UInt64)) && {all_expr})")
        }
        Quantifier::Range { min: 0, max: None } => all_expr,
        Quantifier::Range { min: 1, max: None } => {
            format!("((!((({var}).length.toUInt64) == (0 : UInt64))) && {all_expr})")
        }
        Quantifier::Range { min, max: None } => {
            format!("(((({var}).length.toUInt64) >= ({min} : UInt64)) && {all_expr})")
        }
        Quantifier::Range {
            min: 0,
            max: Some(max),
        } => {
            format!("(((({var}).length.toUInt64) <= ({max} : UInt64)) && {all_expr})")
        }
        Quantifier::Range {
            min,
            max: Some(max),
        } => {
            format!(
                "(((((({var}).length.toUInt64) >= ({min} : UInt64)) && ((({var}).length.toUInt64) <= ({max} : UInt64)))) && {all_expr})"
            )
        }
    }
}

struct LeanEmitFlags {
    needs_strip_prefix: bool,
    needs_strip_suffix: bool,
    u8_preds: BTreeSet<String>,
}

impl LeanEmitFlags {
    fn new() -> Self {
        Self {
            needs_strip_prefix: false,
            needs_strip_suffix: false,
            u8_preds: BTreeSet::new(),
        }
    }
}

fn render_anchored_regex_lean(
    regex: &AnchoredRegex,
    var: &str,
    flags: &mut LeanEmitFlags,
) -> String {
    match &regex.body {
        None => {
            let lit = emit_bytes_lit(&regex.prefix);
            format!("({var} == {lit})")
        }
        Some(RegexBody::LiteralAlternation(alts)) => {
            if alts.is_empty() {
                return "false".to_owned();
            }
            let eqs: Vec<String> = alts
                .iter()
                .map(|a| format!("({var} == {})", emit_bytes_lit(a)))
                .collect();
            fold_left_binop(&eqs, "||")
        }
        Some(RegexBody::CharClassRepeat { class, quant }) => {
            let has_pre = !regex.prefix.is_empty();
            let has_suf = !regex.suffix.is_empty();
            match (has_pre, has_suf) {
                (false, false) => {
                    render_char_class_repeat_lean(var, class, *quant, &mut flags.u8_preds)
                }
                (true, false) => {
                    flags.needs_strip_prefix = true;
                    let pre_lit = emit_bytes_lit(&regex.prefix);
                    let inner = render_char_class_repeat_lean(
                        "__vein_rest",
                        class,
                        *quant,
                        &mut flags.u8_preds,
                    );
                    format!(
                        "(match (__vein_stripPrefix {var} {pre_lit}) with | Option.some __vein_rest => {inner} | Option.none => false)"
                    )
                }
                (false, true) => {
                    flags.needs_strip_prefix = true;
                    flags.needs_strip_suffix = true;
                    let suf_lit = emit_bytes_lit(&regex.suffix);
                    let inner = render_char_class_repeat_lean(
                        "__vein_rest",
                        class,
                        *quant,
                        &mut flags.u8_preds,
                    );
                    format!(
                        "(match (__vein_stripSuffix {var} {suf_lit}) with | Option.some __vein_rest => {inner} | Option.none => false)"
                    )
                }
                (true, true) => {
                    flags.needs_strip_prefix = true;
                    flags.needs_strip_suffix = true;
                    let pre_lit = emit_bytes_lit(&regex.prefix);
                    let suf_lit = emit_bytes_lit(&regex.suffix);
                    let inner = render_char_class_repeat_lean(
                        "__vein_mid",
                        class,
                        *quant,
                        &mut flags.u8_preds,
                    );
                    format!(
                        "(match (__vein_stripPrefix {var} {pre_lit}) with | Option.some __vein_rest => (match (__vein_stripSuffix __vein_rest {suf_lit}) with | Option.some __vein_mid => {inner} | Option.none => false) | Option.none => false)"
                    )
                }
            }
        }
    }
}

fn render_anchored_regex_ir(regex: &AnchoredRegex) -> String {
    let pre_str = std::str::from_utf8(&regex.prefix).unwrap_or_default();
    let suf_str = std::str::from_utf8(&regex.suffix).unwrap_or_default();
    match &regex.body {
        None => format!("(eq $P0 str(\"{pre_str}\"))"),
        Some(RegexBody::LiteralAlternation(alts)) => {
            let parts: Vec<String> = alts
                .iter()
                .map(|a| {
                    format!(
                        "(eq $P0 str(\"{}\"))",
                        std::str::from_utf8(a).unwrap_or_default()
                    )
                })
                .collect();
            format!("(or {})", parts.join(" "))
        }
        Some(RegexBody::CharClassRepeat { class, quant }) => {
            let len_part = match *quant {
                Quantifier::Exact(n) => format!("(eq (len $R) int({n}))"),
                Quantifier::Range { min: 0, max: None } => String::new(),
                Quantifier::Range { min: 1, max: None } => "(gt (len $R) int(0))".to_owned(),
                Quantifier::Range { min, max: None } => format!("(ge (len $R) int({min}))"),
                Quantifier::Range {
                    min: 0,
                    max: Some(max),
                } => format!("(le (len $R) int({max}))"),
                Quantifier::Range {
                    min,
                    max: Some(max),
                } => format!("(and (ge (len $R) int({min})) (le (len $R) int({max})))"),
            };
            let class_part = format!("(iter_all (bytes $R) $B0 (class {}))", class.ir_summary());
            let body_ir = if len_part.is_empty() {
                class_part
            } else {
                format!("(and {len_part} {class_part})")
            };
            let with_suf = if regex.suffix.is_empty() {
                body_ir
            } else {
                format!("(strip_suffix str(\"{suf_str}\") {body_ir})")
            };
            if regex.prefix.is_empty() {
                with_suf.replace("$R", "$P0")
            } else {
                format!("(and (strip_prefix $P0 str(\"{pre_str}\")) {with_suf})")
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Nickel Predicate Expression AST & Parser
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    fn flip(self) -> Self {
        match self {
            Self::Eq => Self::Eq,
            Self::Ne => Self::Ne,
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
        }
    }

    fn ir_name(self) -> &'static str {
        match self {
            Self::Eq => "eq",
            Self::Ne => "ne",
            Self::Lt => "lt",
            Self::Le => "le",
            Self::Gt => "gt",
            Self::Ge => "ge",
        }
    }

    fn render_lean(self, lhs: &str, rhs: &str) -> String {
        match self {
            Self::Eq => format!("({lhs} == {rhs})"),
            Self::Ne => format!("(!({lhs} == {rhs}))"),
            Self::Lt => format!("({lhs} < {rhs})"),
            Self::Le => format!("({lhs} <= {rhs})"),
            Self::Gt => format!("({lhs} > {rhs})"),
            Self::Ge => format!("({lhs} >= {rhs})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum NickelPredExpr {
    BoolLit(bool),
    Not(Box<NickelPredExpr>),
    And(Box<NickelPredExpr>, Box<NickelPredExpr>),
    Or(Box<NickelPredExpr>, Box<NickelPredExpr>),
    If {
        cond: Box<NickelPredExpr>,
        then_br: Box<NickelPredExpr>,
        else_br: Box<NickelPredExpr>,
    },
    RegexMatch(AnchoredRegex),
    StrLenCmp {
        op: CmpOp,
        value: u64,
    },
    StrEq {
        value: String,
        negated: bool,
    },
    StrInSet(Vec<String>),
    IntCmp {
        op: CmpOp,
        value: u64,
    },
    IsStringGuard,
    IsNumberGuard,
}

impl NickelPredExpr {
    /// Infer the single consistent domain (`String` or `Integer`), failing closed if the
    /// expression mixes string and integer operations or never constrains the parameter domain.
    fn infer_domain(&self) -> Option<NickelDomainKind> {
        let mut has_str = false;
        let mut has_int = false;
        self.collect_domains(&mut has_str, &mut has_int);
        match (has_str, has_int) {
            (true, false) => Some(NickelDomainKind::String),
            (false, true) => Some(NickelDomainKind::Integer),
            _ => None,
        }
    }

    fn contains_regex(&self) -> bool {
        match self {
            Self::RegexMatch(_) => true,
            Self::Not(inner) => inner.contains_regex(),
            Self::And(a, b) | Self::Or(a, b) => a.contains_regex() || b.contains_regex(),
            Self::If {
                cond,
                then_br,
                else_br,
            } => cond.contains_regex() || then_br.contains_regex() || else_br.contains_regex(),
            Self::BoolLit(_)
            | Self::StrLenCmp { .. }
            | Self::StrEq { .. }
            | Self::StrInSet(_)
            | Self::IntCmp { .. }
            | Self::IsStringGuard
            | Self::IsNumberGuard => false,
        }
    }

    fn collect_domains(&self, has_str: &mut bool, has_int: &mut bool) {
        match self {
            Self::BoolLit(_) => {}
            Self::Not(inner) => inner.collect_domains(has_str, has_int),
            Self::And(a, b) | Self::Or(a, b) => {
                a.collect_domains(has_str, has_int);
                b.collect_domains(has_str, has_int);
            }
            Self::If {
                cond,
                then_br,
                else_br,
            } => {
                cond.collect_domains(has_str, has_int);
                then_br.collect_domains(has_str, has_int);
                else_br.collect_domains(has_str, has_int);
            }
            Self::RegexMatch(_)
            | Self::StrLenCmp { .. }
            | Self::StrEq { .. }
            | Self::StrInSet(_)
            | Self::IsStringGuard => {
                *has_str = true;
            }
            Self::IntCmp { .. } | Self::IsNumberGuard => {
                *has_int = true;
            }
        }
    }

    /// Simplify domain type guards (`std.is_string s`, `std.is_number x`) that are tautologies
    /// in the typed Lean 4 domain.
    fn simplify_domain_guards(&self) -> Self {
        match self {
            Self::IsStringGuard | Self::IsNumberGuard => Self::BoolLit(true),
            Self::Not(inner) => {
                let s = inner.simplify_domain_guards();
                match s {
                    Self::BoolLit(b) => Self::BoolLit(!b),
                    other => Self::Not(Box::new(other)),
                }
            }
            Self::And(a, b) => {
                let sa = a.simplify_domain_guards();
                let sb = b.simplify_domain_guards();
                match (sa, sb) {
                    (Self::BoolLit(true), x) | (x, Self::BoolLit(true)) => x,
                    (Self::BoolLit(false), _) | (_, Self::BoolLit(false)) => Self::BoolLit(false),
                    (x, y) => Self::And(Box::new(x), Box::new(y)),
                }
            }
            Self::Or(a, b) => {
                let sa = a.simplify_domain_guards();
                let sb = b.simplify_domain_guards();
                match (sa, sb) {
                    (Self::BoolLit(false), x) | (x, Self::BoolLit(false)) => x,
                    (Self::BoolLit(true), _) | (_, Self::BoolLit(true)) => Self::BoolLit(true),
                    (x, y) => Self::Or(Box::new(x), Box::new(y)),
                }
            }
            Self::If {
                cond,
                then_br,
                else_br,
            } => {
                let sc = cond.simplify_domain_guards();
                let st = then_br.simplify_domain_guards();
                let se = else_br.simplify_domain_guards();
                match sc {
                    Self::BoolLit(true) => st,
                    Self::BoolLit(false) => se,
                    other => Self::If {
                        cond: Box::new(other),
                        then_br: Box::new(st),
                        else_br: Box::new(se),
                    },
                }
            }
            other => other.clone(),
        }
    }

    /// Returns `true` when this (guard-simplified) predicate is strictly a positive string
    /// literal equality (`s == "..."`), string-set membership (`std.array.elem s [...]`),
    /// or a disjunction (`||`) thereof.
    fn is_literal_enum_predicate(&self) -> bool {
        match self {
            Self::StrEq { negated: false, .. } | Self::StrInSet(_) => true,
            Self::Or(a, b) => a.is_literal_enum_predicate() && b.is_literal_enum_predicate(),
            _ => false,
        }
    }

    fn render_lean(
        &self,
        var: &str,
        int_lean_ty: &str,
        int_max: u64,
        flags: &mut LeanEmitFlags,
    ) -> Option<String> {
        match self {
            Self::BoolLit(b) => Some(if *b { "true" } else { "false" }.to_owned()),
            Self::IsStringGuard | Self::IsNumberGuard => Some("true".to_owned()),
            Self::Not(inner) => {
                let code = inner.render_lean(var, int_lean_ty, int_max, flags)?;
                Some(format!("(!{code})"))
            }
            Self::And(a, b) => {
                let la = a.render_lean(var, int_lean_ty, int_max, flags)?;
                let lb = b.render_lean(var, int_lean_ty, int_max, flags)?;
                Some(format!("({la} && {lb})"))
            }
            Self::Or(a, b) => {
                let la = a.render_lean(var, int_lean_ty, int_max, flags)?;
                let lb = b.render_lean(var, int_lean_ty, int_max, flags)?;
                Some(format!("({la} || {lb})"))
            }
            Self::If {
                cond,
                then_br,
                else_br,
            } => {
                let lc = cond.render_lean(var, int_lean_ty, int_max, flags)?;
                let lt = then_br.render_lean(var, int_lean_ty, int_max, flags)?;
                let le = else_br.render_lean(var, int_lean_ty, int_max, flags)?;
                Some(format!("(if {lc} then {lt} else {le})"))
            }
            Self::RegexMatch(rx) => Some(render_anchored_regex_lean(rx, var, flags)),
            Self::StrLenCmp { op, value } => {
                let lhs = format!("(({var}).length.toUInt64)");
                let rhs = format!("({value} : UInt64)");
                Some(op.render_lean(&lhs, &rhs))
            }
            Self::StrEq { value, negated } => {
                let lit = emit_bytes_lit(value.as_bytes());
                if *negated {
                    Some(format!("(!({var} == {lit}))"))
                } else {
                    Some(format!("({var} == {lit})"))
                }
            }
            Self::StrInSet(items) => {
                if items.is_empty() {
                    return Some("false".to_owned());
                }
                let eqs: Vec<String> = items
                    .iter()
                    .map(|s| format!("({var} == {})", emit_bytes_lit(s.as_bytes())))
                    .collect();
                Some(fold_left_binop(&eqs, "||"))
            }
            Self::IntCmp { op, value } => {
                if *value > int_max {
                    return None;
                }
                let rhs = format!("({value} : {int_lean_ty})");
                Some(op.render_lean(var, &rhs))
            }
        }
    }

    fn ir_summary(&self) -> String {
        match self {
            Self::BoolLit(b) => format!("bool({b})"),
            Self::IsStringGuard => "(is_string $P0)".to_owned(),
            Self::IsNumberGuard => "(is_number $P0)".to_owned(),
            Self::Not(inner) => format!("(not {})", inner.ir_summary()),
            Self::And(a, b) => format!("(and {} {})", a.ir_summary(), b.ir_summary()),
            Self::Or(a, b) => format!("(or {} {})", a.ir_summary(), b.ir_summary()),
            Self::If {
                cond,
                then_br,
                else_br,
            } => format!(
                "(if {} {} {})",
                cond.ir_summary(),
                then_br.ir_summary(),
                else_br.ir_summary()
            ),
            Self::RegexMatch(rx) => render_anchored_regex_ir(rx),
            Self::StrLenCmp { op, value } => format!("({} (len $P0) int({value}))", op.ir_name()),
            Self::StrEq { value, negated } => {
                if *negated {
                    format!("(ne $P0 str(\"{value}\"))")
                } else {
                    format!("(eq $P0 str(\"{value}\"))")
                }
            }
            Self::StrInSet(items) => {
                let parts: Vec<String> = items
                    .iter()
                    .map(|s| format!("(eq $P0 str(\"{s}\"))"))
                    .collect();
                format!("(or {})", parts.join(" "))
            }
            Self::IntCmp { op, value } => format!("({} $P0 int({value}))", op.ir_name()),
        }
    }
}

/// Scalar operand parsed during comparison expressions.
enum ValOperand {
    Param,
    StrLen,
    StrLit(String),
    IntLit(u64),
}

struct PredParser<'a> {
    toks: &'a [Tok],
    pos: usize,
    param: &'a str,
}

impl<'a> PredParser<'a> {
    fn peek(&self) -> Option<&'a Tok> {
        self.toks.get(self.pos)
    }

    fn peek_at(&self, offset: usize) -> Option<&'a Tok> {
        self.toks.get(self.pos + offset)
    }

    fn eat_punct(&mut self, p: &str) -> bool {
        if self.peek().is_some_and(|t| t.is_punct(p)) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if self.peek().is_some_and(|t| t.is_kw(kw)) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn eat_dotted_path(&mut self, segments: &[&str]) -> bool {
        let saved = self.pos;
        for (idx, seg) in segments.iter().enumerate() {
            if idx > 0 && !self.eat_punct(".") {
                self.pos = saved;
                return false;
            }
            if self.peek().and_then(Tok::as_ident) != Some(*seg) {
                self.pos = saved;
                return false;
            }
            self.pos += 1;
        }
        true
    }

    fn eat_param(&mut self) -> bool {
        if self.peek().and_then(Tok::as_ident) == Some(self.param) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn parse_expr(&mut self) -> Option<NickelPredExpr> {
        if self.eat_kw("if") {
            let cond = self.parse_or()?;
            if !self.eat_kw("then") {
                return None;
            }
            let then_br = self.parse_expr()?;
            if !self.eat_kw("else") {
                return None;
            }
            let else_br = self.parse_expr()?;
            return Some(NickelPredExpr::If {
                cond: Box::new(cond),
                then_br: Box::new(then_br),
                else_br: Box::new(else_br),
            });
        }
        self.parse_or()
    }

    fn parse_or(&mut self) -> Option<NickelPredExpr> {
        let mut lhs = self.parse_and()?;
        while self.eat_punct("||") {
            let rhs = self.parse_and()?;
            lhs = NickelPredExpr::Or(Box::new(lhs), Box::new(rhs));
        }
        Some(lhs)
    }

    fn parse_and(&mut self) -> Option<NickelPredExpr> {
        let mut lhs = self.parse_not()?;
        while self.eat_punct("&&") {
            let rhs = self.parse_not()?;
            lhs = NickelPredExpr::And(Box::new(lhs), Box::new(rhs));
        }
        Some(lhs)
    }

    fn parse_not(&mut self) -> Option<NickelPredExpr> {
        if self.eat_punct("!") {
            let inner = self.parse_not()?;
            return Some(NickelPredExpr::Not(Box::new(inner)));
        }
        self.parse_atom_or_cmp()
    }

    fn parse_atom_or_cmp(&mut self) -> Option<NickelPredExpr> {
        // Parenthesized boolean expression — backtrack cleanly if parens wrap a value operand
        // like `(std.string.length s) == 64`.
        if self.peek().is_some_and(|t| t.is_punct("(")) {
            let saved = self.pos;
            self.pos += 1;
            if let Some(inner) = self.parse_expr()
                && self.eat_punct(")")
            {
                return Some(inner);
            }
            self.pos = saved;
        }

        if self.eat_kw("true") {
            return Some(NickelPredExpr::BoolLit(true));
        }
        if self.eat_kw("false") {
            return Some(NickelPredExpr::BoolLit(false));
        }

        // `std.string.is_match "<regex>" s`
        if self.eat_dotted_path(&["std", "string", "is_match"]) {
            let pattern = self.parse_str_lit()?;
            if !self.eat_param_possibly_parens() {
                return None;
            }
            let rx = parse_anchored_ascii_regex(&pattern)?;
            return Some(NickelPredExpr::RegexMatch(rx));
        }

        // `std.array.elem s ["a", "b", ...]`
        if self.eat_dotted_path(&["std", "array", "elem"]) {
            if !self.eat_param_possibly_parens() {
                return None;
            }
            let items = self.parse_str_array()?;
            return Some(NickelPredExpr::StrInSet(items));
        }

        // `std.is_string s`
        if self.eat_dotted_path(&["std", "is_string"]) {
            if !self.eat_param_possibly_parens() {
                return None;
            }
            return Some(NickelPredExpr::IsStringGuard);
        }

        // `std.is_number x` / `std.number.is_integer x`
        if self.eat_dotted_path(&["std", "is_number"])
            || self.eat_dotted_path(&["std", "number", "is_integer"])
        {
            if !self.eat_param_possibly_parens() {
                return None;
            }
            return Some(NickelPredExpr::IsNumberGuard);
        }

        // Pipe form: `s |> std.string.is_match "^..."`
        if self.peek().and_then(Tok::as_ident) == Some(self.param)
            && self.peek_at(1).is_some_and(|t| t.is_punct("|>"))
        {
            let saved = self.pos;
            self.pos += 2;
            if self.eat_dotted_path(&["std", "string", "is_match"]) {
                let pattern = self.parse_str_lit()?;
                let rx = parse_anchored_ascii_regex(&pattern)?;
                return Some(NickelPredExpr::RegexMatch(rx));
            }
            if self.eat_dotted_path(&["std", "is_string"]) {
                return Some(NickelPredExpr::IsStringGuard);
            }
            if self.eat_dotted_path(&["std", "is_number"])
                || self.eat_dotted_path(&["std", "number", "is_integer"])
            {
                return Some(NickelPredExpr::IsNumberGuard);
            }
            self.pos = saved;
        }

        // Comparison: `<val> <cmp> <val>`
        let lhs = self.parse_val_operand()?;
        let op = self.parse_cmp_op()?;
        let rhs = self.parse_val_operand()?;
        build_cmp_expr(lhs, op, rhs)
    }

    fn eat_param_possibly_parens(&mut self) -> bool {
        let saved = self.pos;
        if self.eat_param() {
            return true;
        }
        if self.eat_punct("(") && self.eat_param() && self.eat_punct(")") {
            return true;
        }
        self.pos = saved;
        false
    }

    fn parse_str_lit(&mut self) -> Option<String> {
        let saved = self.pos;
        if let Some(s) = self.peek().and_then(Tok::as_str) {
            self.pos += 1;
            return Some(s.to_owned());
        }
        if self.eat_punct("(")
            && let Some(s) = self.peek().and_then(Tok::as_str)
        {
            let owned = s.to_owned();
            self.pos += 1;
            if self.eat_punct(")") {
                return Some(owned);
            }
        }
        self.pos = saved;
        None
    }

    fn parse_str_array(&mut self) -> Option<Vec<String>> {
        let has_paren = self.eat_punct("(");
        if !self.eat_punct("[") {
            return None;
        }
        let mut items = Vec::new();
        while !self.peek().is_some_and(|t| t.is_punct("]")) {
            let s = self.peek().and_then(Tok::as_str)?;
            items.push(s.to_owned());
            self.pos += 1;
            if !self.eat_punct(",") {
                break;
            }
        }
        if !self.eat_punct("]") {
            return None;
        }
        if has_paren && !self.eat_punct(")") {
            return None;
        }
        Some(items)
    }

    fn parse_cmp_op(&mut self) -> Option<CmpOp> {
        let op = match self.peek()? {
            t if t.is_punct("==") => CmpOp::Eq,
            t if t.is_punct("!=") => CmpOp::Ne,
            t if t.is_punct("<") => CmpOp::Lt,
            t if t.is_punct("<=") => CmpOp::Le,
            t if t.is_punct(">") => CmpOp::Gt,
            t if t.is_punct(">=") => CmpOp::Ge,
            _ => return None,
        };
        self.pos += 1;
        Some(op)
    }

    fn parse_val_operand(&mut self) -> Option<ValOperand> {
        if self.eat_punct("(") {
            let inner = self.parse_val_operand()?;
            if !self.eat_punct(")") {
                return None;
            }
            return Some(inner);
        }
        if self.eat_dotted_path(&["std", "string", "length"]) {
            if !self.eat_param_possibly_parens() {
                return None;
            }
            return Some(ValOperand::StrLen);
        }
        if self.peek().and_then(Tok::as_ident) == Some(self.param)
            && self.peek_at(1).is_some_and(|t| t.is_punct("|>"))
        {
            let saved = self.pos;
            self.pos += 2;
            if self.eat_dotted_path(&["std", "string", "length"]) {
                return Some(ValOperand::StrLen);
            }
            self.pos = saved;
        }
        if self.eat_param() {
            return Some(ValOperand::Param);
        }
        if let Some(s) = self.peek().and_then(Tok::as_str) {
            self.pos += 1;
            return Some(ValOperand::StrLit(s.to_owned()));
        }
        if let Some(n) = self.peek().and_then(Tok::as_int) {
            self.pos += 1;
            return Some(ValOperand::IntLit(n));
        }
        None
    }
}

fn build_cmp_expr(lhs: ValOperand, op: CmpOp, rhs: ValOperand) -> Option<NickelPredExpr> {
    match (lhs, rhs) {
        (ValOperand::StrLen, ValOperand::IntLit(v)) => {
            Some(NickelPredExpr::StrLenCmp { op, value: v })
        }
        (ValOperand::IntLit(v), ValOperand::StrLen) => Some(NickelPredExpr::StrLenCmp {
            op: op.flip(),
            value: v,
        }),
        (ValOperand::Param, ValOperand::StrLit(s)) | (ValOperand::StrLit(s), ValOperand::Param) => {
            match op {
                CmpOp::Eq => Some(NickelPredExpr::StrEq {
                    value: s,
                    negated: false,
                }),
                CmpOp::Ne => Some(NickelPredExpr::StrEq {
                    value: s,
                    negated: true,
                }),
                _ => None,
            }
        }
        (ValOperand::Param, ValOperand::IntLit(v)) => Some(NickelPredExpr::IntCmp { op, value: v }),
        (ValOperand::IntLit(v), ValOperand::Param) => Some(NickelPredExpr::IntCmp {
            op: op.flip(),
            value: v,
        }),
        _ => None,
    }
}

fn is_binding_expr_terminator(tok: Option<&Tok>) -> bool {
    match tok {
        None => true,
        Some(t) => {
            t.is_kw("in")
                || t.is_punct(",")
                || t.is_punct("}")
                || t.is_punct(";")
                || t.is_punct(")")
                || t.is_punct("]")
        }
    }
}

// ---------------------------------------------------------------------------
// Nickel Contract Binding Extractor
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy)]
struct ZeroLowerBoundOp {
    op_start: usize,
    op_end: usize,
    replacement: &'static str,
    old_expr: &'static str,
    new_expr: &'static str,
}

#[derive(Debug, Clone)]
struct ExtractedNickelPredicate {
    predicate: NickelContractPredicate,
    expr: NickelPredExpr,
    rhs_byte_start: usize,
    rhs_byte_end: usize,
    rhs_str_tokens: Vec<(usize, usize, String)>,
    rhs_zero_lower_bounds: Vec<ZeroLowerBoundOp>,
}

fn parse_from_predicate_rhs(toks: &[Tok], start: usize) -> Option<(NickelPredExpr, usize)> {
    // Expect `std.contract.from_predicate <arg>`
    let mut i = start;
    for (seg_idx, seg) in ["std", "contract", "from_predicate"].iter().enumerate() {
        if seg_idx > 0 {
            if !toks.get(i).is_some_and(|t| t.is_punct(".")) {
                return None;
            }
            i += 1;
        }
        if toks.get(i).and_then(Tok::as_ident) != Some(*seg) {
            return None;
        }
        i += 1;
    }

    // Peel optional wrapping parentheses around the predicate argument.
    let mut open_parens = 0usize;
    while toks.get(i).is_some_and(|t| t.is_punct("(")) {
        open_parens += 1;
        i += 1;
    }

    let (expr, mut end) = if toks.get(i).is_some_and(|t| t.is_kw("fun")) {
        parse_fun_predicate(toks, i)?
    } else {
        // Eta-reduced form: `std.contract.from_predicate (std.string.is_match "^...$")`
        let mut p = PredParser {
            toks,
            pos: i,
            param: "__vein_eta",
        };
        if p.eat_dotted_path(&["std", "string", "is_match"]) {
            let pat = p.parse_str_lit()?;
            let rx = parse_anchored_ascii_regex(&pat)?;
            (NickelPredExpr::RegexMatch(rx), p.pos)
        } else {
            return None;
        }
    };

    for _ in 0..open_parens {
        if !toks.get(end).is_some_and(|t| t.is_punct(")")) {
            return None;
        }
        end += 1;
    }
    if !is_binding_expr_terminator(toks.get(end)) {
        return None;
    }
    Some((expr, end))
}

fn parse_fun_predicate(toks: &[Tok], start: usize) -> Option<(NickelPredExpr, usize)> {
    if !toks.get(start).is_some_and(|t| t.is_kw("fun")) {
        return None;
    }
    let param = toks.get(start + 1)?.as_ident()?;
    if !toks.get(start + 2).is_some_and(|t| t.is_punct("=>")) {
        return None;
    }
    let mut parser = PredParser {
        toks,
        pos: start + 3,
        param,
    };
    let expr = parser.parse_expr()?;
    if !is_binding_expr_terminator(toks.get(parser.pos)) {
        return None;
    }
    Some((expr, parser.pos))
}

fn try_parse_predicate_rhs(toks: &[Tok], start: usize) -> Option<(NickelPredExpr, usize)> {
    if let Some(res) = parse_from_predicate_rhs(toks, start) {
        return Some(res);
    }
    // Also support `fun s => <expr>` (optionally parenthesized).
    let mut i = start;
    let mut open_parens = 0usize;
    while toks.get(i).is_some_and(|t| t.is_punct("(")) {
        open_parens += 1;
        i += 1;
    }
    let (expr, mut end) = parse_fun_predicate(toks, i)?;
    for _ in 0..open_parens {
        if !toks.get(end).is_some_and(|t| t.is_punct(")")) {
            return None;
        }
        end += 1;
    }
    if !is_binding_expr_terminator(toks.get(end)) {
        return None;
    }
    Some((expr, end))
}

fn can_start_record_field(prev: Option<&Tok>) -> bool {
    match prev {
        None => true,
        Some(t) => t.is_punct("{") || t.is_punct(",") || t.is_punct(";") || t.is_kw("in"),
    }
}

/// Skip optional Nickel metadata annotations (`| doc "..."`, `| default`, `: Type`) between
/// a binding name and its `=` token, respecting nested delimiters.
fn find_binding_equals(toks: &[Tok], start: usize) -> Option<usize> {
    let mut i = start;
    let mut depth = 0usize;
    while i < toks.len() {
        let t = &toks[i];
        if depth == 0 {
            if t.is_punct("=") {
                return Some(i);
            }
            if t.is_punct(",")
                || t.is_punct(";")
                || t.is_punct("}")
                || t.is_punct(")")
                || t.is_punct("]")
                || t.is_kw("in")
                || t.is_kw("let")
            {
                return None;
            }
        }
        if t.is_punct("(") || t.is_punct("[") || t.is_punct("{") {
            depth += 1;
        } else if t.is_punct(")") || t.is_punct("]") || t.is_punct("}") {
            depth = depth.checked_sub(1)?;
        }
        i += 1;
    }
    None
}

fn extract_nickel_predicates_internal(
    repo: &str,
    path: &str,
    source: &str,
) -> Vec<ExtractedNickelPredicate> {
    let toks = lex_nickel(source);
    let mut results = Vec::new();
    let mut i = 0usize;

    while i < toks.len() {
        let binding = if toks[i].is_kw("let") {
            let mut j = i + 1;
            if toks.get(j).is_some_and(|t| t.is_kw("rec")) {
                j += 1;
            }
            if let Some(name_tok) = toks.get(j)
                && let Some(sym) = name_tok.as_ident()
                && let Some(eq_idx) = find_binding_equals(&toks, j + 1)
            {
                Some((sym.to_owned(), name_tok.line, toks[i].start, eq_idx + 1))
            } else {
                None
            }
        } else if let Some(sym) = toks[i].as_ident()
            && can_start_record_field(i.checked_sub(1).and_then(|p| toks.get(p)))
            && let Some(eq_idx) = find_binding_equals(&toks, i + 1)
        {
            Some((sym.to_owned(), toks[i].line, toks[i].start, eq_idx + 1))
        } else {
            None
        };

        if let Some((symbol, line, span_start, rhs_start)) = binding
            && let Some((raw_expr, rhs_end)) = try_parse_predicate_rhs(&toks, rhs_start)
            && let Some(domain_kind) = raw_expr.infer_domain()
        {
            let expr = raw_expr.simplify_domain_guards();
            let mut flags = LeanEmitFlags::new();
            let (param_ty_key, lean_expr_opt) = match domain_kind {
                NickelDomainKind::String => (
                    "(&str) -> Bool".to_owned(),
                    expr.render_lean("s", "UInt64", u64::MAX, &mut flags)
                        .map(|body| format!("(fun (s : List UInt8) => {body})")),
                ),
                NickelDomainKind::Integer => (
                    "(U64) -> Bool".to_owned(),
                    expr.render_lean("x", "UInt64", u64::MAX, &mut flags)
                        .map(|body| format!("(fun (x : UInt64) => {body})")),
                ),
            };
            if let Some(lean_expr) = lean_expr_opt {
                let span_end = rhs_end
                    .checked_sub(1)
                    .and_then(|idx| toks.get(idx))
                    .map_or(span_start, |t| t.end);
                let rhs_byte_start = toks.get(rhs_start).map_or(span_start, |t| t.start);
                let rhs_toks = toks.get(rhs_start..rhs_end).unwrap_or_default();
                let rhs_str_tokens = rhs_toks
                    .iter()
                    .filter_map(|t| t.as_str().map(|s| (t.start, t.end, s.to_owned())))
                    .collect();
                let mut rhs_zero_lower_bounds = Vec::new();
                for pair in rhs_toks.windows(2) {
                    if pair[0].is_punct(">=") && pair[1].as_int() == Some(0) {
                        rhs_zero_lower_bounds.push(ZeroLowerBoundOp {
                            op_start: pair[0].start,
                            op_end: pair[0].end,
                            replacement: ">",
                            old_expr: ">= 0",
                            new_expr: "> 0",
                        });
                    } else if pair[0].as_int() == Some(0) && pair[1].is_punct("<=") {
                        rhs_zero_lower_bounds.push(ZeroLowerBoundOp {
                            op_start: pair[1].start,
                            op_end: pair[1].end,
                            replacement: "<",
                            old_expr: "0 <=",
                            new_expr: "0 <",
                        });
                    }
                }
                let source_snippet = source
                    .get(span_start..span_end)
                    .unwrap_or_default()
                    .trim()
                    .to_owned();
                let ir_summary = expr.ir_summary();
                results.push(ExtractedNickelPredicate {
                    predicate: NickelContractPredicate {
                        repo: repo.to_owned(),
                        path: path.to_owned(),
                        symbol,
                        line,
                        domain_kind,
                        param_ty_key,
                        lean_expr,
                        ir_summary,
                        source_snippet,
                    },
                    expr,
                    rhs_byte_start,
                    rhs_byte_end: span_end,
                    rhs_str_tokens,
                    rhs_zero_lower_bounds,
                });
                i = rhs_end;
                continue;
            }
        }
        i += 1;
    }

    results.sort_by(|a, b| {
        (
            a.predicate.repo.as_str(),
            a.predicate.path.as_str(),
            a.predicate.line,
            a.predicate.symbol.as_str(),
        )
            .cmp(&(
                b.predicate.repo.as_str(),
                b.predicate.path.as_str(),
                b.predicate.line,
                b.predicate.symbol.as_str(),
            ))
    });
    results
}

/// Parse a single Nickel (`.ncl`) source string (pure, total, zero-I/O) and extract every
/// supported contract or function predicate lowered to Lean 4.
pub fn extract_nickel_predicates(
    repo: &str,
    path: &str,
    source: &str,
) -> Vec<NickelContractPredicate> {
    extract_nickel_predicates_internal(repo, path, source)
        .into_iter()
        .map(|e| e.predicate)
        .collect()
}

#[derive(Debug, serde::Deserialize)]
struct KamaciteContractsManifestWire {
    schema_version: String,
    #[serde(default)]
    files: Vec<KamaciteEvaluatedFileWire>,
}

#[derive(Debug, serde::Deserialize)]
struct KamaciteEvaluatedFileWire {
    source_envelope: KamaciteSourceEnvelopeWire,
    #[serde(default)]
    bindings: Vec<KamaciteBindingWire>,
    #[serde(default)]
    error: Option<String>,
}

#[derive(Debug, serde::Deserialize)]
struct KamaciteSourceEnvelopeWire {
    path: String,
}

#[derive(Debug, serde::Deserialize)]
struct KamaciteBindingWire {
    name: String,
    #[serde(default)]
    value_json: String,
    #[serde(default)]
    regex_patterns: Vec<String>,
}

fn extract_single_regex_from_json_value(key: &str, value: &serde_json::Value) -> Option<String> {
    let mut found = BTreeSet::new();
    collect_json_regex_strings(key, value, &mut found);
    if found.len() == 1 {
        found.into_iter().next()
    } else {
        None
    }
}

fn collect_json_regex_strings(key: &str, value: &serde_json::Value, out: &mut BTreeSet<String>) {
    match value {
        serde_json::Value::String(text) => {
            let key_lower = key.to_ascii_lowercase();
            let looks_like_regex_key = matches!(
                key_lower.as_str(),
                "regex" | "pattern" | "match" | "re" | "expr"
            ) || key_lower.ends_with("_regex")
                || key_lower.ends_with("_pattern")
                || key_lower.ends_with("_re");
            let looks_like_anchored =
                text.len() >= 2 && (text.starts_with('^') || text.ends_with('$'));
            if looks_like_regex_key || looks_like_anchored {
                out.insert(text.clone());
            }
        }
        serde_json::Value::Array(items) => {
            for item in items {
                collect_json_regex_strings(key, item, out);
            }
        }
        serde_json::Value::Object(map) => {
            for (nested_key, nested_val) in map {
                collect_json_regex_strings(nested_key, nested_val, out);
            }
        }
        serde_json::Value::Null | serde_json::Value::Bool(_) | serde_json::Value::Number(_) => {}
    }
}

fn collect_kamacite_specs_from_binding(
    repo: &str,
    path: &str,
    binding: &KamaciteBindingWire,
    out: &mut Vec<NickelContractSpec>,
) {
    if binding.regex_patterns.len() == 1 {
        let pat = &binding.regex_patterns[0];
        if parse_anchored_ascii_regex(pat).is_some() {
            let source_snippet = if binding.value_json.trim().is_empty() {
                format!("{} = \"{pat}\"", binding.name)
            } else {
                format!("{} = {}", binding.name, binding.value_json)
            };
            out.push(NickelContractSpec {
                repo: repo.to_owned(),
                path: path.to_owned(),
                symbol: binding.name.clone(),
                line: 1,
                regex_pattern: pat.clone(),
                source_snippet,
            });
        }
        return;
    }
    if binding.regex_patterns.len() > 1
        && let Ok(serde_json::Value::Object(map)) =
            serde_json::from_str::<serde_json::Value>(&binding.value_json)
    {
        for (sub_key, sub_val) in &map {
            if let Some(pat) = extract_single_regex_from_json_value(sub_key, sub_val)
                && parse_anchored_ascii_regex(&pat).is_some()
            {
                let source_snippet = serde_json::to_string(sub_val)
                    .map(|v| format!("{sub_key} = {v}"))
                    .unwrap_or_else(|_| format!("{sub_key} = \"{pat}\""));
                out.push(NickelContractSpec {
                    repo: repo.to_owned(),
                    path: path.to_owned(),
                    symbol: sub_key.clone(),
                    line: 1,
                    regex_pattern: pat,
                    source_snippet,
                });
            }
        }
    }
}

/// Pure, zero-I/O parser for Kamacite's `kamacite.vein-nickel-contracts.v1` JSON manifest
/// exported by `kamacite-validate export-nickel-contracts`.
///
/// Extracts evaluated regex/predicate bindings (resolving `let`-bound regexes, record
/// merges `&`, and imported Nickel base modules) into [`NickelContractSpec`] entries ready
/// for Lean 4 equivalence/drift lowering via
/// [`find_rust_nickel_candidates_from_groups_with_specs`].
///
/// Strictly fail-closed: rejects unknown schema versions and skips files with evaluation
/// errors or unsupported regex patterns without panicking.
pub fn parse_kamacite_nickel_contracts_json(
    repo: &str,
    json: &str,
) -> Result<Vec<NickelContractSpec>, String> {
    let manifest: KamaciteContractsManifestWire = serde_json::from_str(json)
        .map_err(|e| format!("failed to parse Kamacite Nickel contracts JSON: {e}"))?;
    if manifest.schema_version != KAMACITE_NICKEL_CONTRACTS_SCHEMA_VERSION {
        return Err(format!(
            "unsupported Kamacite Nickel contracts schema_version `{}` (expected `{}`)",
            manifest.schema_version, KAMACITE_NICKEL_CONTRACTS_SCHEMA_VERSION
        ));
    }

    let mut specs = Vec::new();
    for file in &manifest.files {
        if file.error.is_some() {
            continue;
        }
        let path = file.source_envelope.path.as_str();
        if path.trim().is_empty() {
            continue;
        }
        for binding in &file.bindings {
            if binding.name.trim().is_empty() {
                continue;
            }
            collect_kamacite_specs_from_binding(repo, path, binding, &mut specs);
        }
    }

    specs.sort_by(|a, b| {
        (
            a.repo.as_str(),
            a.path.as_str(),
            a.symbol.as_str(),
            a.regex_pattern.as_str(),
        )
            .cmp(&(
                b.repo.as_str(),
                b.path.as_str(),
                b.symbol.as_str(),
                b.regex_pattern.as_str(),
            ))
    });
    let mut seen: BTreeSet<(String, String, String)> = BTreeSet::new();
    specs.retain(|spec| seen.insert((spec.repo.clone(), spec.path.clone(), spec.symbol.clone())));
    Ok(specs)
}

fn lower_nickel_contract_spec(spec: &NickelContractSpec) -> Option<ExtractedNickelPredicate> {
    let rx = parse_anchored_ascii_regex(&spec.regex_pattern)?;
    let raw_expr = NickelPredExpr::RegexMatch(rx);
    let domain_kind = raw_expr.infer_domain()?;
    let expr = raw_expr.simplify_domain_guards();
    let mut flags = LeanEmitFlags::new();
    let body = expr.render_lean("s", "UInt64", u64::MAX, &mut flags)?;
    let lean_expr = format!("(fun (s : List UInt8) => {body})");
    let ir_summary = expr.ir_summary();
    Some(ExtractedNickelPredicate {
        predicate: NickelContractPredicate {
            repo: spec.repo.clone(),
            path: spec.path.clone(),
            symbol: spec.symbol.clone(),
            line: spec.line.max(1),
            domain_kind,
            param_ty_key: "(&str) -> Bool".to_owned(),
            lean_expr,
            ir_summary,
            source_snippet: spec.source_snippet.clone(),
        },
        expr,
        rhs_byte_start: 0,
        rhs_byte_end: 0,
        rhs_str_tokens: Vec::new(),
        rhs_zero_lower_bounds: Vec::new(),
    })
}

// ---------------------------------------------------------------------------
// Domain-Name Affinity & Signature Matching
// ---------------------------------------------------------------------------

const VALIDATOR_LEAD_PREFIXES: &[&str] = &["is_", "valid_", "validate_", "check_", "verify_"];

const AFFINITY_STOPWORDS: &[&str] = &[
    "is",
    "valid",
    "validate",
    "check",
    "verify",
    "parse",
    "safe",
    "good",
    "ok",
    "from",
    "to",
    "as",
    "get",
    "has",
    "of",
    "the",
    "for",
    "in",
    "non",
    "empty",
    "ascii",
    "lower",
    "lowercase",
    "upper",
    "uppercase",
    "str",
    "bytes",
    "byte",
    "char",
    "len",
    "length",
    "canonical",
    "admissible",
    "allowed",
    "expected",
    "value",
    "input",
    "fn",
];

fn normalize_symbol_snake(symbol: &str) -> String {
    canonical_schema_name(&symbol.replace("::", "_"))
}

fn strip_validator_prefix(snake: &str) -> &str {
    for prefix in VALIDATOR_LEAD_PREFIXES {
        if let Some(rest) = snake.strip_prefix(prefix)
            && !rest.is_empty()
        {
            return rest;
        }
    }
    snake
}

fn symbols_have_exact_core_match(rust_symbol: &str, nickel_symbol: &str) -> bool {
    let rust_snake = normalize_symbol_snake(rust_symbol);
    let nickel_snake = normalize_symbol_snake(nickel_symbol);
    let rust_core = strip_validator_prefix(&rust_snake);
    let nickel_core = strip_validator_prefix(&nickel_snake);
    !rust_core.is_empty() && rust_core == nickel_core
}

fn rust_ir_is_char_class_validator(rust_ir: &str) -> bool {
    rust_ir.contains("iter_all") || rust_ir.contains("iter_any")
}

fn domain_stems_from_snake(snake: &str) -> BTreeSet<String> {
    snake
        .split('_')
        .filter(|tok| tok.len() >= 3 && !AFFINITY_STOPWORDS.contains(tok))
        .map(str::to_owned)
        .collect()
}

fn has_digest_algo_stem(stems: &BTreeSet<String>) -> bool {
    stems.contains("blake3") || stems.contains("sha256")
}

fn compute_shared_domain_stems(
    rust_site: &DriftSite,
    nickel_site: &DriftSite,
    allow_digest_alias: bool,
) -> Option<Vec<String>> {
    let rust_snake = normalize_symbol_snake(&rust_site.symbol);
    let nickel_snake = normalize_symbol_snake(&nickel_site.symbol);
    let rust_core = strip_validator_prefix(&rust_snake);
    let nickel_core = strip_validator_prefix(&nickel_snake);

    let exact_shared: Vec<String> = if !rust_core.is_empty() && rust_core == nickel_core {
        vec![rust_core.to_owned()]
    } else {
        Vec::new()
    };

    let rust_stems = domain_stems_from_snake(&rust_snake);
    let nickel_stems = domain_stems_from_snake(&nickel_snake);

    let rust_norm = DriftSite {
        repo: rust_site.repo.clone(),
        path: rust_site.path.clone(),
        symbol: rust_snake.clone(),
        line: rust_site.line,
    };
    let nickel_norm = DriftSite {
        repo: nickel_site.repo.clone(),
        path: nickel_site.path.clone(),
        symbol: nickel_snake.clone(),
        line: nickel_site.line,
    };

    if !has_domain_name_affinity(&[rust_norm], &[nickel_norm], &exact_shared) {
        if allow_digest_alias
            && ((has_digest_algo_stem(&rust_stems) && nickel_stems.contains("digest"))
                || (rust_stems.contains("digest") && has_digest_algo_stem(&nickel_stems)))
        {
            return Some(vec!["digest".to_owned()]);
        }
        return None;
    }

    let mut shared: Vec<String> = rust_stems.intersection(&nickel_stems).cloned().collect();
    if shared.is_empty() {
        shared = exact_shared;
    }
    Some(shared)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MatchedParamKind {
    Str,
    U32,
    U64,
}

impl MatchedParamKind {
    fn from_sig_and_domain(sig_key: &str, domain: NickelDomainKind) -> Option<Self> {
        match (sig_key, domain) {
            ("(&str) -> Bool", NickelDomainKind::String) => Some(Self::Str),
            ("(U32) -> Bool", NickelDomainKind::Integer) => Some(Self::U32),
            ("(U64) -> Bool" | "(Usize) -> Bool", NickelDomainKind::Integer) => Some(Self::U64),
            _ => None,
        }
    }

    fn lean_param_ty(self) -> &'static str {
        match self {
            Self::Str => "(List UInt8)",
            Self::U32 => "UInt32",
            Self::U64 => "UInt64",
        }
    }

    fn int_max(self) -> u64 {
        match self {
            Self::U32 => u64::from(u32::MAX),
            Self::Str | Self::U64 => u64::MAX,
        }
    }
}

// ---------------------------------------------------------------------------
// Rust -> Lean Definition Extractor & Cross-Language Probe Synthesizer
// ---------------------------------------------------------------------------

struct RustLeanLowering {
    preamble: String,
    rust_def: String,
    has_strip_prefix: bool,
    uses_list_any: bool,
    u8_preds: BTreeSet<String>,
}

fn extract_outer_param_name(def_line: &str) -> Option<&str> {
    let open = def_line.find('(')?;
    let rest = def_line.get(open + 1..)?;
    let colon = rest.find(':')?;
    let name = rest.get(..colon)?.trim();
    if name.is_empty() { None } else { Some(name) }
}

fn contains_ident(haystack: &str, ident: &str) -> bool {
    let bytes = haystack.as_bytes();
    let needle = ident.as_bytes();
    if needle.is_empty() || needle.len() > bytes.len() {
        return false;
    }
    let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut start = 0usize;
    while let Some(rel) = haystack.get(start..).and_then(|s| s.find(ident)) {
        let idx = start + rel;
        let before_ok = idx == 0 || !is_word(bytes[idx - 1]);
        let after_idx = idx + needle.len();
        let after_ok = after_idx == bytes.len() || !is_word(bytes[after_idx]);
        if before_ok && after_ok {
            return true;
        }
        start = idx + 1;
    }
    false
}

/// Extract closed `(fun <ident> : UInt8 => ...)` predicates from a Lean 4 function body.
fn extract_u8_iter_predicates(lean_body: &str, outer_param: Option<&str>) -> BTreeSet<String> {
    let mut preds = BTreeSet::new();
    let needle = "(fun ";
    let bytes = lean_body.as_bytes();
    let mut search = 0usize;

    while let Some(rel) = lean_body.get(search..).and_then(|s| s.find(needle)) {
        let start = search + rel;
        search = start + needle.len();

        // Find the matching closing parenthesis for this `(fun ...)`.
        let mut depth = 0usize;
        let mut end = None;
        for (offset, &b) in bytes.get(start..).unwrap_or_default().iter().enumerate() {
            if b == b'(' {
                depth += 1;
            } else if b == b')' {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    end = Some(start + offset + 1);
                    break;
                }
            }
        }
        let Some(end_idx) = end else {
            continue;
        };
        let Some(lam) = lean_body.get(start..end_idx) else {
            continue;
        };
        let Some(header_and_body) = lam.strip_prefix("(fun ").and_then(|s| s.strip_suffix(')'))
        else {
            continue;
        };
        let Some((header, body)) = header_and_body.split_once("=>") else {
            continue;
        };
        let Some((lam_var_raw, lam_ty_raw)) = header.split_once(':') else {
            continue;
        };
        let lam_var = lam_var_raw.trim().trim_start_matches('(');
        let lam_ty = lam_ty_raw.trim().trim_end_matches(')');
        if lam_ty != "UInt8" || lam_var.is_empty() {
            continue;
        }
        // Skip lambdas that capture the outer function parameter.
        if let Some(outer) = outer_param
            && outer != lam_var
            && contains_ident(body, outer)
        {
            continue;
        }
        preds.insert(lam.to_owned());
        // Mirror `lean_proof.rs`: if used with `.any `, also record the negated predicate so
        // `List.any_eq_not_all_not` bridges cleanly.
        let prefix = lean_body.get(..start).unwrap_or_default().trim_end();
        if prefix.ends_with(".any") {
            let trimmed_body = body.trim();
            preds.insert(format!("(fun {lam_var} : UInt8 => !{trimmed_body})"));
        }
    }

    preds
}

fn lower_rust_fn_to_lean(func: &IndexedAlgoFn) -> Option<RustLeanLowering> {
    let self_equiv = synthesize_lean_equiv_theorem_with_context(
        &func.item_fn,
        &func.item_fn,
        &func.lean_ctx,
        &func.lean_ctx,
    )?;
    let opt_marker = "set_option linter.unusedVariables false\n\n";
    let opt_end = self_equiv.find(opt_marker)? + opt_marker.len();
    let left_marker = "def __vein_left";
    let left_rel = self_equiv.get(opt_end..)?.find(left_marker)?;
    let left_idx = opt_end + left_rel;
    let right_marker = "\n\ndef __vein_right";
    let right_rel = self_equiv.get(left_idx..)?.find(right_marker)?;
    let right_idx = left_idx + right_rel;

    let preamble = self_equiv.get(opt_end..left_idx)?.to_owned();
    let left_def = self_equiv.get(left_idx..right_idx)?;
    let rust_def = format!(
        "def __vein_rust{}\n\n",
        left_def.strip_prefix("def __vein_left")?
    );
    let first_line = rust_def.lines().next().unwrap_or_default();
    let outer_param = extract_outer_param_name(first_line);
    let u8_preds = extract_u8_iter_predicates(&rust_def, outer_param);
    let has_strip_prefix = preamble.contains("def __vein_stripPrefix");
    let uses_list_any = rust_def.contains(".any ");

    Some(RustLeanLowering {
        preamble,
        rust_def,
        has_strip_prefix,
        uses_list_any,
        u8_preds,
    })
}

struct CrossProbeContext<'a> {
    param_kind: MatchedParamKind,
    preamble: &'a str,
    rust_def: &'a str,
    nickel_def: &'a str,
    uses_list_any: bool,
    has_strip_prefix: bool,
    rust_u8_preds: &'a BTreeSet<String>,
    nickel_u8_preds: &'a BTreeSet<String>,
}

fn render_cross_equiv_probe(ctx: &CrossProbeContext<'_>) -> Option<String> {
    let mut out = String::new();
    let _ = writeln!(out, "{LEAN_RUST_NICKEL_HEADER}");
    let _ = writeln!(out, "import Std.Tactic.BVDecide\n");
    let _ = writeln!(out, "set_option linter.unusedVariables false\n");
    if !ctx.preamble.is_empty() {
        out.push_str(ctx.preamble);
    }
    out.push_str(ctx.rust_def);
    out.push_str(ctx.nickel_def);
    let param_ty = ctx.param_kind.lean_param_ty();
    let _ = writeln!(out, "theorem vein_rust_nickel_equiv (arg_0 : {param_ty}) :");
    let _ = writeln!(out, "    __vein_rust arg_0 = __vein_nickel arg_0 := by");
    let _ = writeln!(out, "  unfold __vein_rust __vein_nickel");

    if ctx.param_kind == MatchedParamKind::Str {
        if ctx.uses_list_any {
            let _ = writeln!(out, "  all_goals try simp only [List.any_eq_not_all_not]");
        }
        let mut bridges = 0usize;
        for rp in ctx.rust_u8_preds {
            for np in ctx.nickel_u8_preds {
                if rp != np && bridges < 16 {
                    bridges += 1;
                    let _ = writeln!(
                        out,
                        "  all_goals try rw [show {rp} = {np} by funext __vein_x; first | (revert __vein_x; decide) | decide | grind | bv_decide (config := {{ acNf := true }}) | bv_decide]"
                    );
                }
            }
        }
        if ctx.uses_list_any {
            let _ = writeln!(out, "  all_goals try simp only [Bool.not_not]");
        }
        let _ = writeln!(out, "  all_goals");
        let split_branch = format!(
            "(try dsimp only; repeat split; all_goals solve | {LEAN_LEAF_SOLVE_INLINE} | {LEAN_NZ_GRIND_BRANCH})"
        );
        let strip_prefix_branch = format!(
            "(have __vein_sp_some : ∀ (xs p rest : List UInt8), __vein_stripPrefix xs p = Option.some rest → xs = p ++ rest := (by intro xs p; induction p generalizing xs with | nil => intro rest h; simp [__vein_stripPrefix] at h; simpa using h | cons y ys ih => intro rest h; cases xs with | nil => simp [__vein_stripPrefix] at h | cons x xs => simp [__vein_stripPrefix] at h; rcases h with ⟨rfl, hrest⟩; simpa using ih xs rest hrest); try dsimp +zetaHave only; split <;> (try (rename_i __vein_hsp; have __vein_hxs := __vein_sp_some _ _ _ __vein_hsp; subst __vein_hxs)); all_goals solve | {LEAN_LEAF_SOLVE_INLINE} | simp +decide)"
        );
        let mut extra_branches: Vec<&str> = vec![LEAN_NZ_GRIND_BRANCH, split_branch.as_str()];
        if ctx.has_strip_prefix {
            extra_branches.push(strip_prefix_branch.as_str());
        }
        write_lean_solve_block(&mut out, "    ", &extra_branches);
    } else {
        write_lean_solve_block(&mut out, "  ", &[]);
    }

    check_lean_proof_soundness_tokens(&out).ok()?;
    Some(out)
}

fn render_cross_implication_probe(
    ctx: &CrossProbeContext<'_>,
    rust_to_nickel: bool,
) -> Option<String> {
    let (antecedent_fn, consequent_fn, ant_preds, con_preds, thm_name) = if rust_to_nickel {
        (
            "__vein_rust",
            "__vein_nickel",
            ctx.rust_u8_preds,
            ctx.nickel_u8_preds,
            "vein_rust_implies_nickel",
        )
    } else {
        (
            "__vein_nickel",
            "__vein_rust",
            ctx.nickel_u8_preds,
            ctx.rust_u8_preds,
            "vein_nickel_implies_rust",
        )
    };

    let mut out = String::new();
    let _ = writeln!(out, "{LEAN_RUST_NICKEL_HEADER}");
    let _ = writeln!(out, "import Std.Tactic.BVDecide\n");
    let _ = writeln!(out, "set_option linter.unusedVariables false\n");
    if !ctx.preamble.is_empty() {
        out.push_str(ctx.preamble);
    }
    out.push_str(ctx.rust_def);
    out.push_str(ctx.nickel_def);
    if ctx.param_kind == MatchedParamKind::Str {
        out.push_str(LEAN_LIST_ALL_IMP_HELPER);
    }

    let param_ty = ctx.param_kind.lean_param_ty();
    let _ = writeln!(out, "theorem {thm_name} (arg_0 : {param_ty}) :");
    let _ = writeln!(
        out,
        "    {antecedent_fn} arg_0 = true → {consequent_fn} arg_0 = true := by"
    );
    let _ = writeln!(out, "  unfold __vein_rust __vein_nickel");
    let _ = writeln!(out, "  intro __vein_h");
    let _ = writeln!(out, "  try simp only [Bool.and_eq_true] at __vein_h ⊢");
    let mut extra_branches: Vec<String> = Vec::new();
    if ctx.param_kind == MatchedParamKind::Str {
        extra_branches.push(LEAN_NZ_GRIND_BRANCH.to_owned());
        let mut bridges = 0usize;
        for ap in ant_preds {
            for cp in con_preds {
                if bridges < 8 {
                    bridges += 1;
                    extra_branches.push(format!(
                        "(have __vein_hi : ∀ (xs : List UInt8), xs.all {ap} = true → xs.all {cp} = true := fun xs h => __vein_list_all_imp xs _ _ (fun __vein_x __vein_xh => by solve | (revert __vein_x __vein_xh; decide) | decide | grind | bv_decide) h; grind)"
                    ));
                    extra_branches.push(format!(
                        "(have __vein_hi : ∀ (xs : List UInt8), xs.all {ap} = true → xs.all {cp} = true := fun xs h => __vein_list_all_imp xs _ _ (fun __vein_x __vein_xh => by solve | (revert __vein_x __vein_xh; decide) | decide | grind | bv_decide) h; {LEAN_NZ_GRIND_BRANCH})"
                    ));
                }
            }
        }
    }
    let extra_refs: Vec<&str> = extra_branches.iter().map(String::as_str).collect();
    write_lean_solve_block(&mut out, "  ", &extra_refs);

    check_lean_proof_soundness_tokens(&out).ok()?;
    Some(out)
}

fn render_cross_pointwise_cex_probe(ctx: &CrossProbeContext<'_>) -> Option<String> {
    if ctx.param_kind != MatchedParamKind::Str {
        let mut out = String::new();
        let _ = writeln!(out, "{LEAN_RUST_NICKEL_HEADER}");
        let _ = writeln!(out, "import Std.Tactic.BVDecide\n");
        let _ = writeln!(out, "set_option linter.unusedVariables false\n");
        if !ctx.preamble.is_empty() {
            out.push_str(ctx.preamble);
        }
        out.push_str(ctx.rust_def);
        out.push_str(ctx.nickel_def);
        let param_ty = ctx.param_kind.lean_param_ty();
        let _ = writeln!(out, "theorem vein_scalar_cex (arg_0 : {param_ty}) :");
        let _ = writeln!(out, "    __vein_rust arg_0 = __vein_nickel arg_0 := by");
        let _ = writeln!(out, "  unfold __vein_rust __vein_nickel");
        let _ = writeln!(out, "  bv_decide");
        check_lean_proof_soundness_tokens(&out).ok()?;
        return Some(out);
    }

    if ctx.rust_u8_preds.len() == 1 && ctx.nickel_u8_preds.len() == 1 {
        let rp = ctx.rust_u8_preds.iter().next()?;
        let np = ctx.nickel_u8_preds.iter().next()?;
        if rp != np {
            let mut out = String::new();
            let _ = writeln!(out, "{LEAN_RUST_NICKEL_HEADER}");
            let _ = writeln!(out, "import Std.Tactic.BVDecide\n");
            let _ = writeln!(out, "set_option linter.unusedVariables false\n");
            let _ = writeln!(out, "theorem vein_byte_cex (b : UInt8) :");
            let _ = writeln!(out, "    ({rp} b) = ({np} b) := by");
            let _ = writeln!(out, "  bv_decide");
            check_lean_proof_soundness_tokens(&out).ok()?;
            return Some(out);
        }
    }

    None
}

// ---------------------------------------------------------------------------
// Public Cross-Language Candidate Builder
// ---------------------------------------------------------------------------

/// Discover domain-aligned `(Rust validator, Nickel contract predicate)` pairs from pre-indexed
/// Rust equivalence `groups` and `nickel_sources` (`(repo, path, source)` tuples), synthesizing
/// self-contained Lean 4 equivalence, implication, and pointwise counterexample probes.
pub fn find_rust_nickel_candidates_from_groups(
    groups: BTreeMap<(usize, String), Vec<IndexedAlgoFn>>,
    nickel_sources: &[(String, String, String)],
) -> Vec<RustNickelDriftCandidate> {
    find_rust_nickel_candidates_from_groups_with_specs(groups, nickel_sources, &[])
}

/// Like [`find_rust_nickel_candidates_from_groups`], additionally merging evaluated
/// [`NickelContractSpec`] entries (e.g. from [`parse_kamacite_nickel_contracts_json`]) by
/// `(repo, path, symbol)` so `let`-bound regexes, record merges `&`, and relative `import`
/// modules are lowered cleanly into Lean 4 alongside statically extracted predicates.
pub fn find_rust_nickel_candidates_from_groups_with_specs(
    groups: BTreeMap<(usize, String), Vec<IndexedAlgoFn>>,
    nickel_sources: &[(String, String, String)],
    extra_specs: &[NickelContractSpec],
) -> Vec<RustNickelDriftCandidate> {
    // 1. Extract all supported Nickel contract predicates deterministically.
    let mut nickel_preds: Vec<ExtractedNickelPredicate> = Vec::new();
    for (repo, path, source) in nickel_sources {
        nickel_preds.extend(extract_nickel_predicates_internal(repo, path, source));
    }
    if !extra_specs.is_empty() {
        let mut seen_keys: BTreeSet<(String, String, String)> = nickel_preds
            .iter()
            .map(|p| {
                (
                    p.predicate.repo.clone(),
                    p.predicate.path.clone(),
                    p.predicate.symbol.clone(),
                )
            })
            .collect();
        for spec in extra_specs {
            let key = (spec.repo.clone(), spec.path.clone(), spec.symbol.clone());
            if seen_keys.insert(key)
                && let Some(extracted) = lower_nickel_contract_spec(spec)
            {
                nickel_preds.push(extracted);
            }
        }
    }
    nickel_preds.sort_by(|a, b| {
        (
            a.predicate.repo.as_str(),
            a.predicate.path.as_str(),
            a.predicate.line,
            a.predicate.symbol.as_str(),
        )
            .cmp(&(
                b.predicate.repo.as_str(),
                b.predicate.path.as_str(),
                b.predicate.line,
                b.predicate.symbol.as_str(),
            ))
    });
    if nickel_preds.is_empty() {
        return Vec::new();
    }

    // 2. Collect supported-signature Rust validators from `groups`.
    let mut rust_fns: Vec<(IndexedAlgoFn, String)> = Vec::new();
    for members in groups.into_values() {
        for member in members {
            let Some(sig_key) = extract_lean_sig_key(&member.item_fn) else {
                continue;
            };
            if matches!(
                sig_key.as_str(),
                "(&str) -> Bool" | "(U32) -> Bool" | "(U64) -> Bool" | "(Usize) -> Bool"
            ) {
                rust_fns.push((member, sig_key));
            }
        }
    }
    rust_fns.sort_by(|(a, _), (b, _)| {
        (a.repo.as_str(), a.path.as_str(), a.line, a.symbol.as_str()).cmp(&(
            b.repo.as_str(),
            b.path.as_str(),
            b.line,
            b.symbol.as_str(),
        ))
    });

    // Cache Rust -> Lean lowering per indexed Rust function index.
    let mut lowered_rust: BTreeMap<usize, Option<RustLeanLowering>> = BTreeMap::new();
    let mut seen_pairs: BTreeSet<(DriftSite, DriftSite)> = BTreeSet::new();
    let mut candidates: Vec<RustNickelDriftCandidate> = Vec::new();

    for np in &nickel_preds {
        let nickel_site = DriftSite {
            repo: np.predicate.repo.clone(),
            path: np.predicate.path.clone(),
            symbol: np.predicate.symbol.clone(),
            line: np.predicate.line,
        };

        for (rust_idx, (rust_fn, sig_key)) in rust_fns.iter().enumerate() {
            let Some(param_kind) =
                MatchedParamKind::from_sig_and_domain(sig_key, np.predicate.domain_kind)
            else {
                continue;
            };
            let rust_site = DriftSite {
                repo: rust_fn.repo.clone(),
                path: rust_fn.path.clone(),
                symbol: rust_fn.symbol.clone(),
                line: rust_fn.line,
            };
            let rust_has_prefix = rust_fn.canonical_ir.contains("strip_prefix");
            let nickel_has_prefix = np.predicate.ir_summary.contains("strip_prefix");
            let allow_digest_alias =
                !np.expr.is_literal_enum_predicate() && rust_has_prefix == nickel_has_prefix;
            let Some(shared_stems) =
                compute_shared_domain_stems(&rust_site, &nickel_site, allow_digest_alias)
            else {
                continue;
            };
            if np.expr.is_literal_enum_predicate()
                && rust_ir_is_char_class_validator(&rust_fn.canonical_ir)
                && !symbols_have_exact_core_match(&rust_site.symbol, &nickel_site.symbol)
            {
                continue;
            }
            if !seen_pairs.insert((rust_site.clone(), nickel_site.clone())) {
                continue;
            }

            let lowered = lowered_rust
                .entry(rust_idx)
                .or_insert_with(|| lower_rust_fn_to_lean(rust_fn));
            let Some(rust_lean) = lowered.as_ref() else {
                continue;
            };

            let mut nickel_flags = LeanEmitFlags::new();
            let var = if param_kind == MatchedParamKind::Str {
                "s"
            } else {
                "x"
            };
            let Some(nickel_body) = np.expr.render_lean(
                var,
                param_kind.lean_param_ty(),
                param_kind.int_max(),
                &mut nickel_flags,
            ) else {
                continue;
            };
            let nickel_def = format!(
                "def __vein_nickel ({var} : {}) : Bool :=\n  {nickel_body}\n\n",
                param_kind.lean_param_ty()
            );

            let has_strip_prefix = nickel_flags.needs_strip_prefix || rust_lean.has_strip_prefix;
            let mut preamble = rust_lean.preamble.clone();
            if nickel_flags.needs_strip_prefix && !rust_lean.has_strip_prefix {
                preamble.push_str(LEAN_STRIP_PREFIX_HELPER);
            }
            if nickel_flags.needs_strip_suffix {
                preamble.push_str(LEAN_STRIP_SUFFIX_HELPER);
            }

            let probe_ctx = CrossProbeContext {
                param_kind,
                preamble: &preamble,
                rust_def: &rust_lean.rust_def,
                nickel_def: &nickel_def,
                uses_list_any: rust_lean.uses_list_any,
                has_strip_prefix,
                rust_u8_preds: &rust_lean.u8_preds,
                nickel_u8_preds: &nickel_flags.u8_preds,
            };

            let Some(equiv_probe_lean) = render_cross_equiv_probe(&probe_ctx) else {
                continue;
            };
            let Some(rust_implies_nickel_lean) = render_cross_implication_probe(&probe_ctx, true)
            else {
                continue;
            };
            let Some(nickel_implies_rust_lean) = render_cross_implication_probe(&probe_ctx, false)
            else {
                continue;
            };
            let pointwise_cex_lean = render_cross_pointwise_cex_probe(&probe_ctx);

            candidates.push(RustNickelDriftCandidate {
                rust_site,
                nickel_site: nickel_site.clone(),
                signature_key: sig_key.clone(),
                shared_stems,
                rust_ir: rust_fn.canonical_ir.clone(),
                nickel_ir: np.predicate.ir_summary.clone(),
                nickel_predicate: np.predicate.clone(),
                equiv_probe_lean,
                rust_implies_nickel_lean,
                nickel_implies_rust_lean,
                pointwise_cex_lean,
            });
        }
    }

    candidates.sort_by(|a, b| (&a.nickel_site, &a.rust_site).cmp(&(&b.nickel_site, &b.rust_site)));
    candidates
}

/// Discover domain-aligned `(Rust validator, Nickel contract predicate)` pairs across
/// `rust_sources` and `nickel_sources` (`(repo, path, source)` tuples) and synthesize
/// self-contained Lean 4 equivalence, implication, and pointwise counterexample probes.
pub fn find_rust_nickel_candidates(
    rust_sources: &[(String, String, String)],
    nickel_sources: &[(String, String, String)],
    min_nodes: usize,
) -> Vec<RustNickelDriftCandidate> {
    if nickel_sources.is_empty() {
        return Vec::new();
    }
    let rust_groups = index_algo_functions(rust_sources, min_nodes);
    find_rust_nickel_candidates_from_groups(rust_groups, nickel_sources)
}

// ---------------------------------------------------------------------------
// Persistent Rust <-> Nickel Equivalence Certificate Bundle Renderer
// ---------------------------------------------------------------------------

/// Render a single self-contained, zero-`sorry`, zero-`axiom` Lean 4 proof certificate bundle
/// (`RustNickelEquivCerts.lean`) containing every `(Nickel contract, Rust validator)` pair
/// verified as [`DriftRelation::ProvenEquivalent`], deterministically sorted by
/// `(nickel_site, rust_site)`.
///
/// Each proven theorem is wrapped in a sanitized unique namespace
/// (`VeinRustNickel_<idx>_<sanitized_sym>`) with a descriptive unique theorem name
/// (`equiv_<sanitized_rust>_<sanitized_nickel>`) so multiple theorems never collide on
/// `__vein_rust`, `__vein_nickel`, or helper definitions.
///
/// Returns `None` when zero `ProvenEquivalent` pairs are present or soundness checks fail.
pub fn render_rust_nickel_equiv_certs_bundle(
    candidates: &[RustNickelDriftCandidate],
    findings: &[RustNickelDriftFinding],
) -> Option<(String, usize)> {
    let mut cand_by_pair: BTreeMap<(&DriftSite, &DriftSite), &RustNickelDriftCandidate> =
        BTreeMap::new();
    for cand in candidates {
        cand_by_pair.insert((&cand.nickel_site, &cand.rust_site), cand);
    }

    let mut proven_pairs: BTreeSet<(&DriftSite, &DriftSite)> = BTreeSet::new();
    for finding in findings {
        if finding.relation == DriftRelation::ProvenEquivalent {
            proven_pairs.insert((&finding.nickel_site, &finding.rust_site));
        }
    }
    if proven_pairs.is_empty() {
        return None;
    }

    let mut out = String::new();
    let _ = writeln!(out, "{LEAN_RUST_NICKEL_HEADER}");
    let _ = writeln!(out, "import Std.Tactic.BVDecide\n");
    let _ = writeln!(out, "set_option linter.unusedVariables false");

    let mut used_namespaces: BTreeSet<String> = BTreeSet::new();
    let mut emitted_count = 0usize;

    for pair in proven_pairs {
        let Some(cand) = cand_by_pair.get(&pair).copied() else {
            continue;
        };
        if check_lean_proof_soundness_tokens(&cand.equiv_probe_lean).is_err() {
            continue;
        }
        let body = strip_standalone_lean_preamble(&cand.equiv_probe_lean);
        let rust_clean = sanitize_lean_ident(&cand.rust_site.symbol);
        let nickel_clean = sanitize_lean_ident(&cand.nickel_site.symbol);
        let renamed_body = body.replacen(
            "theorem vein_rust_nickel_equiv ",
            &format!("theorem equiv_{rust_clean}_{nickel_clean} "),
            1,
        );
        emitted_count += 1;
        let base_ns = format!("VeinRustNickel_{emitted_count:03}_{nickel_clean}");
        let mut ns = base_ns.clone();
        let mut disambig = 1usize;
        while !used_namespaces.insert(ns.clone()) {
            ns = format!("{base_ns}_{disambig}");
            disambig += 1;
        }

        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "-- Rust {}/{}:{} {} ≡ Nickel {}/{}:{} {}",
            cand.rust_site.repo,
            cand.rust_site.path,
            cand.rust_site.line,
            cand.rust_site.symbol,
            cand.nickel_site.repo,
            cand.nickel_site.path,
            cand.nickel_site.line,
            cand.nickel_site.symbol,
        );
        let _ = writeln!(out, "namespace {ns}\n");
        out.push_str(&renamed_body);
        if !renamed_body.ends_with('\n') {
            out.push('\n');
        }
        let _ = writeln!(out, "\nend {ns}");
    }

    if emitted_count == 0 {
        return None;
    }
    check_lean_proof_soundness_tokens(&out).ok()?;
    Some((out, emitted_count))
}

// ---------------------------------------------------------------------------
// Proof-Carrying Nickel Contract Tightening Planner
// ---------------------------------------------------------------------------

const HEX_MIXED_CLASS: &str = "[0-9a-fA-F]";
const HEX_LOWER_CLASS: &str = "[0-9a-f]";
const EMPTY_QUANT_SUFFIX: &str = "]*$";
const NONEMPTY_QUANT_SUFFIX: &str = "]+$";

fn has_uppercase_hex_witness(finding: &RustNickelDriftFinding) -> bool {
    if let Some(cex) = finding.counterexample.as_deref() {
        if ('A'..='F').any(|ch| cex.contains(&format!("('{ch}')"))) {
            return true;
        }
        if let Some((lhs, rhs)) = cex.split_once('=')
            && lhs.trim() == "b"
            && let Some(tok) = rhs.split_whitespace().next()
            && let Ok(byte) = tok.parse::<u8>()
            && matches!(byte, b'A'..=b'F')
        {
            return true;
        }
        return false;
    }
    finding
        .full_input_witness
        .as_deref()
        .is_some_and(|w| w.bytes().any(|b| matches!(b, b'A'..=b'F')))
}

fn has_empty_string_witness(finding: &RustNickelDriftFinding) -> bool {
    if finding.full_input_witness.as_deref() == Some("") {
        return true;
    }
    finding
        .counterexample
        .as_deref()
        .is_some_and(|cex| matches!(cex.trim(), "\"\"" | "s = \"\"" | "arg_0 = \"\""))
}

fn has_zero_int_counterexample(finding: &RustNickelDriftFinding) -> bool {
    let Some(cex) = finding.counterexample.as_deref() else {
        return false;
    };
    let Some((lhs, rhs)) = cex.split_once('=') else {
        return false;
    };
    lhs.trim() == "arg_0" && rhs.split_whitespace().next() == Some("0")
}

fn rust_ir_is_lowercase_hex_64(rust_ir: &str) -> bool {
    rust_ir.contains("int(64)")
        && (rust_ir.contains("is_ascii_lower_hex")
            || (rust_ir.contains("is_ascii_hexdigit") && rust_ir.contains("is_ascii_uppercase"))
            || (rust_ir.contains("byte(97)") && rust_ir.contains("byte(102)")))
}

fn has_length_only_hex_drift(finding: &RustNickelDriftFinding) -> bool {
    finding.nickel_ir.trim() == "(eq (len $P0) int(64))"
        && rust_ir_is_lowercase_hex_64(&finding.rust_ir)
}

fn build_length_only_hex_tightening_plan(
    repo: &str,
    path: &str,
    symbol: &str,
    line: usize,
    source: &str,
    matched: &ExtractedNickelPredicate,
    paired_rust_sites: Vec<DriftSite>,
) -> Option<NickelTighteningPlan> {
    if matched.predicate.domain_kind != NickelDomainKind::String
        || !matches!(
            matched.expr,
            NickelPredExpr::StrLenCmp {
                op: CmpOp::Eq,
                value: 64,
            }
        )
    {
        return None;
    }
    let rhs_slice = source.get(matched.rhs_byte_start..matched.rhs_byte_end)?;
    let toks = lex_nickel(rhs_slice);
    // Find unique `std . string . length <param> == 64` or `64 == std . string . length <param>`.
    let mut matches: Vec<(usize, usize, String)> = Vec::new();
    for i in 0..toks.len() {
        // Form A: `std . string . length <param> == 64` (7 tokens)
        if i + 6 < toks.len()
            && toks[i].as_ident() == Some("std")
            && toks[i + 1].is_punct(".")
            && toks[i + 2].as_ident() == Some("string")
            && toks[i + 3].is_punct(".")
            && toks[i + 4].as_ident() == Some("length")
            && let Some(param) = toks[i + 5].as_ident()
            && toks[i + 6].is_punct("==")
            && i + 7 < toks.len()
            && toks[i + 7].as_int() == Some(64)
        {
            matches.push((
                matched.rhs_byte_start + toks[i].start,
                matched.rhs_byte_start + toks[i + 7].end,
                param.to_owned(),
            ));
        }
        // Form B: `64 == std . string . length <param>` (8 tokens)
        if i + 7 < toks.len()
            && toks[i].as_int() == Some(64)
            && toks[i + 1].is_punct("==")
            && toks[i + 2].as_ident() == Some("std")
            && toks[i + 3].is_punct(".")
            && toks[i + 4].as_ident() == Some("string")
            && toks[i + 5].is_punct(".")
            && toks[i + 6].as_ident() == Some("length")
            && let Some(param) = toks[i + 7].as_ident()
        {
            matches.push((
                matched.rhs_byte_start + toks[i].start,
                matched.rhs_byte_start + toks[i + 7].end,
                param.to_owned(),
            ));
        }
    }
    if matches.len() != 1 {
        return None;
    }
    let (start_byte, end_byte, param) = matches.into_iter().next()?;
    let old_expr = source.get(start_byte..end_byte)?.to_owned();
    let new_expr = format!("std.string.is_match \"^[0-9a-f]{{64}}$\" {param}");
    let edit = crate::extract::FileEdit {
        repo: repo.to_owned(),
        path: path.to_owned(),
        kind: crate::extract::FileEditKind::ReplaceSpan,
        start_byte,
        end_byte,
        replacement: new_expr.clone(),
        description: format!(
            "tighten Nickel contract `{symbol}` length-only check `{old_expr}` -> `{new_expr}`"
        ),
    };
    let tightened_source = crate::extract::apply_file_edits(Some(source), &[&edit]).ok()?;
    let summary = format!(
        "tighten {repo}/{path}:{line} `{symbol}` `{old_expr}` -> `{new_expr}` ({} paired Rust validator(s))",
        paired_rust_sites.len()
    );
    Some(NickelTighteningPlan {
        repo: repo.to_owned(),
        path: path.to_owned(),
        symbol: symbol.to_owned(),
        line,
        old_regex: old_expr,
        new_regex: "^[0-9a-f]{64}$".to_owned(),
        tightened_source,
        edit,
        paired_rust_sites,
        summary,
    })
}

struct RegexTightenSpec<'a> {
    repo: &'a str,
    path: &'a str,
    symbol: &'a str,
    line: usize,
    source: &'a str,
    matched: &'a ExtractedNickelPredicate,
    old_needle: &'a str,
    new_needle: &'a str,
    require_suffix: bool,
    paired_rust_sites: Vec<DriftSite>,
}

fn build_regex_tightening_plan(spec: RegexTightenSpec<'_>) -> Option<NickelTighteningPlan> {
    if !spec.matched.expr.contains_regex() {
        return None;
    }
    let rhs_slice = spec
        .source
        .get(spec.matched.rhs_byte_start..spec.matched.rhs_byte_end)?;
    let raw_matches: Vec<(usize, &str)> = rhs_slice.match_indices(spec.old_needle).collect();
    if raw_matches.is_empty() {
        return None;
    }
    let allow_multi = spec.old_needle == HEX_MIXED_CLASS;
    if !allow_multi && raw_matches.len() != 1 {
        return None;
    }

    let mut seen_tok_starts: BTreeSet<usize> = BTreeSet::new();
    let mut old_regexes: Vec<String> = Vec::new();
    let mut new_regexes: Vec<String> = Vec::new();

    for &(rel_start, _) in &raw_matches {
        let m_start = spec.matched.rhs_byte_start + rel_start;
        let m_end = m_start + spec.old_needle.len();
        let enclosing_strs: Vec<&(usize, usize, String)> = spec
            .matched
            .rhs_str_tokens
            .iter()
            .filter(|(tok_start, tok_end, _)| *tok_start < m_start && m_end < *tok_end)
            .collect();
        if enclosing_strs.len() != 1 {
            return None;
        }
        let (tok_start, _, tok_regex) = enclosing_strs[0];
        if !allow_multi && tok_regex.matches(spec.old_needle).count() != 1 {
            return None;
        }
        if spec.require_suffix && !tok_regex.ends_with(spec.old_needle) {
            return None;
        }
        if seen_tok_starts.insert(*tok_start) {
            parse_anchored_ascii_regex(tok_regex)?;
            let updated = tok_regex.replace(spec.old_needle, spec.new_needle);
            parse_anchored_ascii_regex(&updated)?;
            old_regexes.push(tok_regex.clone());
            new_regexes.push(updated);
        }
    }

    let first_start = spec.matched.rhs_byte_start + raw_matches[0].0;
    let last_end = spec.matched.rhs_byte_start + raw_matches.last()?.0 + spec.old_needle.len();
    let span_slice = spec.source.get(first_start..last_end)?;
    if span_slice.matches(spec.old_needle).count() != raw_matches.len() {
        return None;
    }
    let replacement = span_slice.replace(spec.old_needle, spec.new_needle);
    let old_regex = old_regexes.join(" || ");
    let new_regex = new_regexes.join(" || ");

    let edit = FileEdit {
        repo: spec.repo.to_owned(),
        path: spec.path.to_owned(),
        kind: FileEditKind::ReplaceSpan,
        start_byte: first_start,
        end_byte: last_end,
        replacement,
        description: format!(
            "tighten Nickel contract `{}` regex `{old_regex}` -> `{new_regex}`",
            spec.symbol
        ),
    };
    let tightened_source = apply_file_edits(Some(spec.source), &[&edit]).ok()?;
    let summary = format!(
        "tighten {}/{}:{} `{}` regex `{old_regex}` -> `{new_regex}` ({} paired Rust validator(s))",
        spec.repo,
        spec.path,
        spec.line,
        spec.symbol,
        spec.paired_rust_sites.len()
    );

    Some(NickelTighteningPlan {
        repo: spec.repo.to_owned(),
        path: spec.path.to_owned(),
        symbol: spec.symbol.to_owned(),
        line: spec.line,
        old_regex,
        new_regex,
        tightened_source,
        edit,
        paired_rust_sites: spec.paired_rust_sites,
        summary,
    })
}

fn build_int_lower_bound_tightening_plan(
    repo: &str,
    path: &str,
    symbol: &str,
    line: usize,
    source: &str,
    matched: &ExtractedNickelPredicate,
    paired_rust_sites: Vec<DriftSite>,
) -> Option<NickelTighteningPlan> {
    if matched.predicate.domain_kind != NickelDomainKind::Integer {
        return None;
    }
    if matched.rhs_zero_lower_bounds.len() != 1 {
        return None;
    }
    let op = matched.rhs_zero_lower_bounds[0];
    let edit = crate::extract::FileEdit {
        repo: repo.to_owned(),
        path: path.to_owned(),
        kind: crate::extract::FileEditKind::ReplaceSpan,
        start_byte: op.op_start,
        end_byte: op.op_end,
        replacement: op.replacement.to_owned(),
        description: format!(
            "tighten Nickel contract `{symbol}` bound `{}` -> `{}`",
            op.old_expr, op.new_expr
        ),
    };
    let tightened_source = crate::extract::apply_file_edits(Some(source), &[&edit]).ok()?;
    let summary = format!(
        "tighten {repo}/{path}:{line} `{symbol}` bound `{}` -> `{}` ({} paired Rust validator(s))",
        op.old_expr,
        op.new_expr,
        paired_rust_sites.len()
    );

    Some(NickelTighteningPlan {
        repo: repo.to_owned(),
        path: path.to_owned(),
        symbol: symbol.to_owned(),
        line,
        old_regex: op.old_expr.to_owned(),
        new_regex: op.new_expr.to_owned(),
        tightened_source,
        edit,
        paired_rust_sites,
        summary,
    })
}

/// Synthesize deterministic, fail-closed tightening edits for Nickel contracts that Lean 4
/// proved `StrictlyWeaker` than paired Rust validators:
///
/// 1. Mixed-case hex class `[0-9a-fA-F]` -> `[0-9a-f]` (uppercase hex `'A'..='F'` witness).
/// 2. Empty-string quantifier `]*$` -> `]+$` (empty-string `""` witness).
/// 3. Integer lower bound `>= 0` -> `> 0` or `0 <=` -> `0 <` (`arg_0 = 0` counterexample).
///
/// Strictly fail-closed:
/// - Requires at least one `high_confidence` `StrictlyWeaker` finding with a matching witness.
/// - Skips any Nickel contract that has ANY `ProvenEquivalent` finding.
/// - Requires **exactly one** unambiguous match inside the binding's RHS expression.
pub fn plan_rust_nickel_tightening(
    findings: &[RustNickelDriftFinding],
    nickel_sources: &[(String, String, String)],
) -> Vec<NickelTighteningPlan> {
    let mut source_map: BTreeMap<(&str, &str), &str> = BTreeMap::new();
    for (repo, path, source) in nickel_sources {
        source_map.insert((repo.as_str(), path.as_str()), source.as_str());
    }

    let mut by_nickel_contract: BTreeMap<
        (String, String, String, usize),
        Vec<&RustNickelDriftFinding>,
    > = BTreeMap::new();
    for finding in findings {
        let key = (
            finding.nickel_site.repo.clone(),
            finding.nickel_site.path.clone(),
            finding.nickel_site.symbol.clone(),
            finding.nickel_site.line,
        );
        by_nickel_contract.entry(key).or_default().push(finding);
    }

    // Cache extracted predicates per `(repo, path)` so multi-contract files are lexed once.
    let mut extracted_by_file: BTreeMap<(String, String), Vec<ExtractedNickelPredicate>> =
        BTreeMap::new();
    let mut plans = Vec::new();

    for ((repo, path, symbol, line), group_findings) in by_nickel_contract {
        // Never tighten if any Rust validator already proves equivalent to the contract.
        if group_findings
            .iter()
            .any(|f| f.relation == DriftRelation::ProvenEquivalent)
        {
            continue;
        }

        let mut hex_paired: BTreeSet<DriftSite> = BTreeSet::new();
        let mut len64_hex_paired: BTreeSet<DriftSite> = BTreeSet::new();
        let mut empty_paired: BTreeSet<DriftSite> = BTreeSet::new();
        let mut int_zero_paired: BTreeSet<DriftSite> = BTreeSet::new();
        for f in &group_findings {
            if !(f.high_confidence && f.relation == DriftRelation::StrictlyWeaker) {
                continue;
            }
            if has_uppercase_hex_witness(f) {
                hex_paired.insert(f.rust_site.clone());
            } else if has_length_only_hex_drift(f) {
                len64_hex_paired.insert(f.rust_site.clone());
            } else if has_empty_string_witness(f) {
                empty_paired.insert(f.rust_site.clone());
            } else if has_zero_int_counterexample(f) {
                int_zero_paired.insert(f.rust_site.clone());
            }
        }
        if hex_paired.is_empty()
            && len64_hex_paired.is_empty()
            && empty_paired.is_empty()
            && int_zero_paired.is_empty()
        {
            continue;
        }

        let Some(&source) = source_map.get(&(repo.as_str(), path.as_str())) else {
            continue;
        };

        let preds = extracted_by_file
            .entry((repo.clone(), path.clone()))
            .or_insert_with(|| extract_nickel_predicates_internal(&repo, &path, source));

        let matched_preds: Vec<&ExtractedNickelPredicate> = preds
            .iter()
            .filter(|p| p.predicate.symbol == symbol && p.predicate.line == line)
            .collect();
        if matched_preds.len() != 1 {
            continue;
        }
        let matched = matched_preds[0];

        let plan = if !hex_paired.is_empty() {
            build_regex_tightening_plan(RegexTightenSpec {
                repo: &repo,
                path: &path,
                symbol: &symbol,
                line,
                source,
                matched,
                old_needle: HEX_MIXED_CLASS,
                new_needle: HEX_LOWER_CLASS,
                require_suffix: false,
                paired_rust_sites: hex_paired.into_iter().collect(),
            })
        } else if !len64_hex_paired.is_empty() {
            build_length_only_hex_tightening_plan(
                &repo,
                &path,
                &symbol,
                line,
                source,
                matched,
                len64_hex_paired.into_iter().collect(),
            )
        } else if !empty_paired.is_empty() {
            build_regex_tightening_plan(RegexTightenSpec {
                repo: &repo,
                path: &path,
                symbol: &symbol,
                line,
                source,
                matched,
                old_needle: EMPTY_QUANT_SUFFIX,
                new_needle: NONEMPTY_QUANT_SUFFIX,
                require_suffix: true,
                paired_rust_sites: empty_paired.into_iter().collect(),
            })
        } else {
            build_int_lower_bound_tightening_plan(
                &repo,
                &path,
                &symbol,
                line,
                source,
                matched,
                int_zero_paired.into_iter().collect(),
            )
        };

        if let Some(p) = plan {
            plans.push(p);
        }
    }

    plans
}

/// Synthesize deterministic, fail-closed in-place Rust repair plans for standalone Rust
/// validators that Lean 4 proved strictly weaker than a paired Nickel contract
/// (`DriftRelation::StrictlyStronger`, i.e., Nickel strictly implies Rust):
///
/// 1. `lowercase-hex`: tightens `.is_ascii_hexdigit()` / `u8::is_ascii_hexdigit` /
///    `char::is_ascii_hexdigit` when the Nickel contract rejects uppercase `'A'..='F'`.
/// 2. `non-empty-guard`: prepends `!<param>.is_empty() && ...` when the Nickel contract
///    rejects the empty string `""` and the Rust validator omits a length/non-empty guard.
///
/// Strictly fail-closed:
/// - Skips any Rust validator that already has ANY `ProvenEquivalent` finding.
/// - Requires `high_confidence && relation == DriftRelation::StrictlyStronger`.
/// - Every plan is syntax-checked via `syn::parse_file` and should be Lean-4-verified
///   against `plan.canonical_site` (the paired Nickel contract) before writing to disk.
pub fn plan_rust_repairs_from_nickel_drift(
    findings: &[RustNickelDriftFinding],
    rust_sources: &[(String, String, String)],
) -> Vec<RustDriftRepairPlan> {
    let mut source_map: BTreeMap<(&str, &str), &str> = BTreeMap::new();
    for (repo, path, source) in rust_sources {
        source_map.insert((repo.as_str(), path.as_str()), source.as_str());
    }

    let mut by_rust_site: BTreeMap<DriftSite, Vec<&RustNickelDriftFinding>> = BTreeMap::new();
    for finding in findings {
        by_rust_site
            .entry(finding.rust_site.clone())
            .or_default()
            .push(finding);
    }

    let mut plans: Vec<RustDriftRepairPlan> = Vec::new();
    for (rust_site, group_findings) in by_rust_site {
        // Never mutate a Rust validator that already proves equivalent to any Nickel contract.
        if group_findings
            .iter()
            .any(|f| f.relation == DriftRelation::ProvenEquivalent)
        {
            continue;
        }

        let mut hex_nickel_site: Option<DriftSite> = None;
        let mut nonempty_nickel_site: Option<DriftSite> = None;
        for f in &group_findings {
            if !(f.high_confidence && f.relation == DriftRelation::StrictlyStronger) {
                continue;
            }
            if has_uppercase_hex_witness(f) && hex_nickel_site.is_none() {
                hex_nickel_site = Some(f.nickel_site.clone());
            } else if has_empty_string_witness(f)
                && !f.rust_ir.contains("(eq (len $P0)")
                && nonempty_nickel_site.is_none()
            {
                nonempty_nickel_site = Some(f.nickel_site.clone());
            }
        }
        let (want_lower_hex, canonical_site) = if let Some(ns) = hex_nickel_site {
            (true, ns)
        } else if let Some(ns) = nonempty_nickel_site {
            (false, ns)
        } else {
            continue;
        };

        let Some(&source) = source_map.get(&(rust_site.repo.as_str(), rust_site.path.as_str()))
        else {
            continue;
        };
        let Ok(parsed) = syn::parse_file(source) else {
            continue;
        };
        let Some(func) = find_item_fn_at_site(&parsed.items, &rust_site.symbol, rust_site.line)
        else {
            continue;
        };
        let Some(body_start) = line_col_to_byte_offset(source, func.block.span().start()) else {
            continue;
        };
        let Some(body_end) = line_col_to_byte_offset(source, func.block.span().end()) else {
            continue;
        };

        let repair_spec = if want_lower_hex {
            build_lowercase_hex_repair(source, body_start, body_end)
                .map(|(s, e, r)| ("lowercase-hex", s, e, r))
        } else {
            single_str_param_name(func)
                .and_then(|param| build_non_empty_guard_repair(source, func, &param))
                .map(|(s, e, r)| ("non-empty-guard", s, e, r))
        };
        let Some((kind, start_byte, end_byte, replacement)) = repair_spec else {
            continue;
        };

        let edit = FileEdit {
            repo: rust_site.repo.clone(),
            path: rust_site.path.clone(),
            kind: FileEditKind::ReplaceSpan,
            start_byte,
            end_byte,
            replacement,
            description: format!(
                "tighten `{}` ({kind}) to match Nickel contract `{}`",
                rust_site.symbol, canonical_site.symbol
            ),
        };
        let Ok(repaired_source) = apply_file_edits(Some(source), &[&edit]) else {
            continue;
        };
        if syn::parse_file(&repaired_source).is_err() {
            continue;
        }
        let summary = format!(
            "repair {}/{}:{} `{}` ({kind}) to match Nickel contract {}/{}:{} `{}`",
            rust_site.repo,
            rust_site.path,
            rust_site.line,
            rust_site.symbol,
            canonical_site.repo,
            canonical_site.path,
            canonical_site.line,
            canonical_site.symbol
        );
        plans.push(RustDriftRepairPlan {
            repo: rust_site.repo,
            path: rust_site.path,
            symbol: rust_site.symbol,
            line: rust_site.line,
            repair_kind: kind.to_owned(),
            edit,
            repaired_source,
            canonical_site,
            summary,
        });
    }

    plans
}

// ---------------------------------------------------------------------------
// Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_top_level_record_and_function_nickel_predicates() {
        let src = r#"
# Top-level let contract
let Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match "^[0-9a-f]{64}$" s) in
let is_valid_port = fun x => x >= 1 && x <= 65535 in
{
  CanonicalDigest
    | doc "b3-prefixed digest"
    = std.contract.from_predicate (fun s => std.string.is_match "^b3:[0-9a-f]{64}$" s),
  RequirementMode = std.contract.from_predicate (fun s => std.array.elem s ["optional", "required"]),
  SafeSegment = std.contract.from_predicate (fun s =>
    std.string.length s > 0 && std.string.length s <= 64 && s != "." && s != ".."
  ),
  EtaHex = std.contract.from_predicate (std.string.is_match "^[0-9a-f]{1,8}$"),
}
"#;
        let preds = extract_nickel_predicates("mantle", "contracts.ncl", src);
        let syms: Vec<&str> = preds.iter().map(|p| p.symbol.as_str()).collect();
        assert_eq!(
            syms,
            vec![
                "Blake3Hex",
                "is_valid_port",
                "CanonicalDigest",
                "RequirementMode",
                "SafeSegment",
                "EtaHex",
            ]
        );
        assert_eq!(preds[0].domain_kind, NickelDomainKind::String);
        assert!(preds[0].lean_expr.contains("(64 : UInt64)"));
        assert_eq!(preds[1].domain_kind, NickelDomainKind::Integer);
        assert!(preds[1].lean_expr.contains("(65535 : UInt64)"));
        assert!(preds[2].lean_expr.contains("__vein_stripPrefix"));
        assert!(preds[3].lean_expr.contains("(111 : UInt8)"));
        assert!(preds[4].lean_expr.contains("(46 : UInt8)"));
        assert!(preds[5].lean_expr.contains("(8 : UInt64)"));
    }

    #[test]
    fn fails_closed_on_unsupported_regex_and_nickel_features() {
        let src = r#"
{
  Unanchored = std.contract.from_predicate (fun s => std.string.is_match "[0-9a-f]{64}" s),
  Backref = std.contract.from_predicate (fun s => std.string.is_match "^([a-z])\\1$" s),
  Lookahead = std.contract.from_predicate (fun s => std.string.is_match "^(?=a)[a-z]+$" s),
  AltInRepeat = std.contract.from_predicate (fun s => std.string.is_match "^(ab|cd)+$" s),
  NegatedClass = std.contract.from_predicate (fun s => std.string.is_match "^[^/]+$" s),
  DotWildcard = std.contract.from_predicate (fun s => std.string.is_match "^.+$" s),
  NonAscii = std.contract.from_predicate (fun s => std.string.is_match "^café$" s),
  ShorthandDigit = std.contract.from_predicate (fun s => std.string.is_match "^\\d{4}$" s),
  FloatBound = std.contract.from_predicate (fun x => x >= 1.5 && x <= 2.5),
  GoodHex = std.contract.from_predicate (fun s => std.string.is_match "^[0-9a-f]{64}$" s),
}
"#;
        let preds = extract_nickel_predicates("demo", "bad.ncl", src);
        assert_eq!(preds.len(), 1, "only GoodHex should extract: {preds:?}");
        assert_eq!(preds[0].symbol, "GoodHex");
    }

    #[test]
    fn supports_multiline_raw_regex_and_escaped_char_class_chars() {
        let src = r#"
let SafeName = std.contract.from_predicate (fun s =>
  std.string.is_match m%"^[a-zA-Z0-9._+\-]+$"% s
) in
let FileName = std.contract.from_predicate (fun s =>
  std.string.is_match "^[a-z0-9_-]+\\.ncl$" s
) in
{ SafeName = SafeName, FileName = FileName }
"#;
        let preds = extract_nickel_predicates("demo", "raw.ncl", src);
        assert_eq!(preds.len(), 2, "got: {preds:?}");
        assert_eq!(preds[0].symbol, "SafeName");
        assert!(
            preds[0].lean_expr.contains("(45 : UInt8)")
                || preds[0].lean_expr.contains("(43 : UInt8)")
        );
        assert_eq!(preds[1].symbol, "FileName");
        assert!(preds[1].lean_expr.contains("__vein_stripSuffix"));
    }

    #[test]
    fn pairs_rust_and_nickel_by_domain_affinity_and_emits_sound_probes() {
        let rust_sources = vec![(
            "mantle".to_owned(),
            "crates/core/src/lib.rs".to_owned(),
            r#"
pub fn is_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}
pub fn is_canonical_digest(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("b3:") else { return false; };
    rest.len() == 64 && rest.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}
pub fn content_bound_requirement_mode_is_supported_borrowed(mode: &str) -> bool {
    mode == "optional" || mode == "required"
}
"#
            .to_owned(),
        )];
        let nickel_sources = vec![(
            "mantle".to_owned(),
            "schemas/contracts.ncl".to_owned(),
            r#"
{
  Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match "^[0-9a-fA-F]{64}$" s),
  CanonicalDigest = std.contract.from_predicate (fun s => std.string.is_match "^b3:[0-9a-f]{64}$" s),
  RequirementMode = std.contract.from_predicate (fun s => std.array.elem s ["optional", "required"]),
}
"#
            .to_owned(),
        )];

        let cands = find_rust_nickel_candidates(&rust_sources, &nickel_sources, 3);
        assert_eq!(
            cands.len(),
            3,
            "expected 3 domain-aligned pairs, got: {cands:#?}"
        );

        for c in &cands {
            assert!(check_lean_proof_soundness_tokens(&c.equiv_probe_lean).is_ok());
            assert!(check_lean_proof_soundness_tokens(&c.rust_implies_nickel_lean).is_ok());
            assert!(check_lean_proof_soundness_tokens(&c.nickel_implies_rust_lean).is_ok());
            if let Some(cex) = &c.pointwise_cex_lean {
                assert!(check_lean_proof_soundness_tokens(cex).is_ok());
            }
        }

        let b3 = cands
            .iter()
            .find(|c| c.nickel_site.symbol == "Blake3Hex")
            .expect("Blake3Hex candidate");
        assert_eq!(b3.rust_site.symbol, "is_blake3_hex");
        assert!(b3.pointwise_cex_lean.is_some());

        let finding = build_rust_nickel_finding(
            b3,
            false,
            true,
            false,
            Some(
                "error: The prover found a counterexample, consider the following assignment:\nb = 67\n",
            ),
        );
        assert_eq!(finding.relation, DriftRelation::StrictlyWeaker);
        assert_eq!(finding.counterexample.as_deref(), Some("b = 67 ('C')"));
        assert_eq!(finding.full_input_witness, Some("C".repeat(64)));
        assert!(finding.high_confidence);
    }

    #[test]
    fn suppresses_literal_enum_vs_char_class_false_positives_but_keeps_real_pairs() {
        let rust_sources = vec![(
            "mantle".to_owned(),
            "crates/core/src/hash.rs".to_owned(),
            r#"
pub fn is_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}
pub fn is_blake3_algorithm(s: &str) -> bool {
    s == "BLAKE3"
}
"#
            .to_owned(),
        )];
        let nickel_sources = vec![(
            "mantle".to_owned(),
            "schemas/hash.ncl".to_owned(),
            r#"
{
  Blake3Algorithm = std.contract.from_predicate (fun value => std.is_string value && value == "BLAKE3"),
  Blake3HexContract = std.contract.from_predicate (fun s => std.string.is_match "^[0-9a-fA-F]{64}$" s),
}
"#
            .to_owned(),
        )];

        let cands = find_rust_nickel_candidates(&rust_sources, &nickel_sources, 3);
        let pairs: Vec<(&str, &str)> = cands
            .iter()
            .map(|c| (c.nickel_site.symbol.as_str(), c.rust_site.symbol.as_str()))
            .collect();

        // Blake3Algorithm MUST NOT pair with byte-loop validator is_blake3_hex.
        assert!(
            !pairs.contains(&("Blake3Algorithm", "is_blake3_hex")),
            "false-positive literal-enum vs char-class pair was not suppressed: {pairs:?}"
        );
        // Blake3Algorithm STILL pairs with literal-enum Rust validator is_blake3_algorithm.
        assert!(
            pairs.contains(&("Blake3Algorithm", "is_blake3_algorithm")),
            "expected Blake3Algorithm <-> is_blake3_algorithm pair, got: {pairs:?}"
        );
        // Blake3HexContract STILL pairs with is_blake3_hex.
        let hex_cand = cands
            .iter()
            .find(|c| {
                c.nickel_site.symbol == "Blake3HexContract" && c.rust_site.symbol == "is_blake3_hex"
            })
            .expect("expected Blake3HexContract <-> is_blake3_hex pair");

        let hex_finding = build_rust_nickel_finding(
            hex_cand,
            false,
            true,
            false,
            Some(
                "error: The prover found a counterexample, consider the following assignment:\nb = 65\n",
            ),
        );
        assert_eq!(hex_finding.relation, DriftRelation::StrictlyWeaker);
        assert_eq!(hex_finding.counterexample.as_deref(), Some("b = 65 ('A')"));
        assert!(hex_finding.high_confidence);

        // Weak single-stem incomparable finding without exact core match has high_confidence = false.
        let mut weak_cand = hex_cand.clone();
        weak_cand.shared_stems = vec!["blake3".to_owned()];
        weak_cand.nickel_site.symbol = "Blake3CustomTag".to_owned();
        let weak_incomp = build_rust_nickel_finding(&weak_cand, false, false, false, None);
        assert_eq!(weak_incomp.relation, DriftRelation::Incomparable);
        assert!(!weak_incomp.high_confidence);

        // Witness-less single-stem drift without exact core match also has high_confidence = false.
        weak_cand.rust_ir = "(eq (len $P0) int(64))".to_owned();
        weak_cand.nickel_ir = "(gt (len $P0) int(0))".to_owned();
        let weak_no_witness = build_rust_nickel_finding(&weak_cand, false, true, false, None);
        assert_eq!(weak_no_witness.relation, DriftRelation::StrictlyWeaker);
        assert!(weak_no_witness.counterexample.is_none());
        assert!(weak_no_witness.full_input_witness.is_none());
        assert!(!weak_no_witness.high_confidence);

        // JSON backwards compatibility: missing `high_confidence` defaults to `false`.
        let mut json_val = serde_json::to_value(&hex_finding).expect("serialize finding");
        json_val
            .as_object_mut()
            .expect("object")
            .remove("high_confidence");
        let roundtrip: RustNickelDriftFinding =
            serde_json::from_value(json_val).expect("deserialize legacy finding");
        assert!(!roundtrip.high_confidence);
    }

    #[test]
    fn pure_kernel_tactics_precede_bv_decide_in_equiv_and_implication_probes() {
        let rust_sources = vec![(
            "mantle".to_owned(),
            "crates/core/src/lib.rs".to_owned(),
            r#"
pub fn is_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}
pub fn is_valid_port(port: u64) -> bool {
    port >= 1 && port <= 65535
}
"#
            .to_owned(),
        )];
        let nickel_sources = vec![(
            "mantle".to_owned(),
            "schemas/contracts.ncl".to_owned(),
            r#"
{
  Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match "^[0-9a-f]{64}$" s),
  ValidPort = std.contract.from_predicate (fun x => x >= 1 && x <= 65535),
}
"#
            .to_owned(),
        )];

        let cands = find_rust_nickel_candidates(&rust_sources, &nickel_sources, 2);
        assert_eq!(cands.len(), 2, "got: {cands:#?}");

        for cand in &cands {
            // In equiv_probe_lean, pure-kernel tactics appear before bv_decide in theorem body.
            let equiv_body = cand
                .equiv_probe_lean
                .split_once("theorem vein_rust_nickel_equiv")
                .map(|(_, b)| b)
                .expect("equiv theorem");
            let grind_pos = equiv_body.find("grind").expect("grind in equiv probe");
            let decide_pos = equiv_body.find("decide").expect("decide in equiv probe");
            let bv_pos = equiv_body
                .find("bv_decide")
                .expect("bv_decide fallback in equiv probe");
            assert!(
                decide_pos < bv_pos,
                "expected decide before bv_decide in equiv_probe_lean:\n{equiv_body}"
            );
            assert!(
                grind_pos < bv_pos,
                "expected grind before bv_decide in equiv_probe_lean:\n{equiv_body}"
            );

            // In rust_implies_nickel_lean, pure-kernel tactics also precede bv_decide.
            let imp_body = cand
                .rust_implies_nickel_lean
                .split_once("theorem vein_rust_implies_nickel")
                .map(|(_, b)| b)
                .expect("implication theorem");
            let imp_grind = imp_body.find("grind").expect("grind in implication probe");
            let imp_decide = imp_body
                .find("decide")
                .expect("decide in implication probe");
            let imp_bv = imp_body
                .find("bv_decide")
                .expect("bv_decide fallback in implication probe");
            assert!(
                imp_grind < imp_bv && imp_decide < imp_bv,
                "expected grind and decide before bv_decide in rust_implies_nickel_lean:\n{imp_body}"
            );
        }

        // String probe uses `(revert __vein_x; decide)` before `bv_decide` on predicate bridges.
        let b3 = cands
            .iter()
            .find(|c| c.nickel_site.symbol == "Blake3Hex")
            .expect("Blake3Hex candidate");
        let bridge_line = b3
            .equiv_probe_lean
            .lines()
            .find(|l| l.contains("funext __vein_x"))
            .expect("funext bridge line");
        let rev_decide = bridge_line
            .find("(revert __vein_x; decide)")
            .expect("revert decide in bridge");
        let bridge_bv = bridge_line
            .find("bv_decide")
            .expect("bv_decide fallback in bridge");
        assert!(
            rev_decide < bridge_bv,
            "expected `(revert __vein_x; decide)` before `bv_decide`: {bridge_line}"
        );
    }

    fn mk_finding(
        rust_sym: &str,
        nickel_sym: &str,
        nickel_line: usize,
        relation: DriftRelation,
        high_confidence: bool,
        counterexample: Option<&str>,
        full_input_witness: Option<&str>,
    ) -> RustNickelDriftFinding {
        RustNickelDriftFinding {
            rust_site: DriftSite {
                repo: "mantle".to_owned(),
                path: format!("crates/{rust_sym}/src/lib.rs"),
                symbol: rust_sym.to_owned(),
                line: 10,
            },
            nickel_site: DriftSite {
                repo: "mantle".to_owned(),
                path: "schemas/digest.ncl".to_owned(),
                symbol: nickel_sym.to_owned(),
                line: nickel_line,
            },
            relation,
            signature_key: "(&str) -> Bool".to_owned(),
            shared_stems: vec!["blake3".to_owned(), "hex".to_owned()],
            rust_ir:
                "(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_lower_hex $B0)))"
                    .to_owned(),
            nickel_ir: "(regex [0-9A-Fa-f]{64})".to_owned(),
            counterexample: counterexample.map(str::to_owned),
            full_input_witness: full_input_witness.map(str::to_owned),
            high_confidence,
        }
    }

    #[test]
    fn plan_rust_nickel_tightening_synthesizes_byte_exact_edits_for_weaker_hex_contracts() {
        let ncl_src = concat!(
            "let Blake3Hex = std.contract.from_predicate (fun s =>\n",
            "  std.is_string s && std.string.is_match \"^[0-9a-fA-F]{64}$\" s\n",
            ") in\n",
            "{\n",
            "  CanonicalDigest = std.contract.from_predicate (fun s => std.string.is_match m%\"^b3:[0-9a-fA-F]{64}$\"% s),\n",
            "}\n",
        );
        let nickel_sources = vec![(
            "mantle".to_owned(),
            "schemas/digest.ncl".to_owned(),
            ncl_src.to_owned(),
        )];
        let findings = vec![
            mk_finding(
                "is_blake3_hex_b",
                "Blake3Hex",
                1,
                DriftRelation::StrictlyWeaker,
                true,
                Some("b = 67 ('C')"),
                Some(&"C".repeat(64)),
            ),
            mk_finding(
                "is_blake3_hex_a",
                "Blake3Hex",
                1,
                DriftRelation::StrictlyWeaker,
                true,
                Some("b = 65 ('A')"),
                Some(&"A".repeat(64)),
            ),
            mk_finding(
                "is_canonical_digest",
                "CanonicalDigest",
                5,
                DriftRelation::StrictlyWeaker,
                true,
                None,
                Some(&format!("b3:{}", "F".repeat(64))),
            ),
        ];

        let plans = plan_rust_nickel_tightening(&findings, &nickel_sources);
        assert_eq!(plans.len(), 2, "expected 2 tightening plans: {plans:#?}");

        let b3 = plans
            .iter()
            .find(|p| p.symbol == "Blake3Hex")
            .expect("Blake3Hex plan");
        assert_eq!(b3.old_regex, "^[0-9a-fA-F]{64}$");
        assert_eq!(b3.new_regex, "^[0-9a-f]{64}$");
        assert_eq!(b3.paired_rust_sites.len(), 2);
        assert_eq!(b3.paired_rust_sites[0].symbol, "is_blake3_hex_a");
        assert_eq!(b3.paired_rust_sites[1].symbol, "is_blake3_hex_b");
        assert!(b3.tightened_source.contains("\"^[0-9a-f]{64}$\""));
        assert!(b3.tightened_source.contains("m%\"^b3:[0-9a-fA-F]{64}$\"%"));

        let dig = plans
            .iter()
            .find(|p| p.symbol == "CanonicalDigest")
            .expect("CanonicalDigest plan");
        assert_eq!(dig.old_regex, "^b3:[0-9a-fA-F]{64}$");
        assert_eq!(dig.new_regex, "^b3:[0-9a-f]{64}$");
        assert!(dig.tightened_source.contains("m%\"^b3:[0-9a-f]{64}$\"%"));

        // Both edits compose cleanly on the same file via apply_file_edits.
        let edit_refs: Vec<&crate::extract::FileEdit> = plans.iter().map(|p| &p.edit).collect();
        let combined =
            crate::extract::apply_file_edits(Some(ncl_src), &edit_refs).expect("combined edits");
        assert!(combined.contains("\"^[0-9a-f]{64}$\""));
        assert!(combined.contains("m%\"^b3:[0-9a-f]{64}$\"%"));
        assert!(!combined.contains("[0-9a-fA-F]"));
    }

    #[test]
    fn plan_rust_nickel_tightening_fails_closed_on_equiv_non_hex_or_ambiguous_contracts() {
        let ncl_src = concat!(
            "{\n",
            "  IntentionallyMixed = std.contract.from_predicate (fun s => std.string.is_match \"^[0-9a-fA-F]{64}$\" s),\n",
            "  NonHexWitness = std.contract.from_predicate (fun s => std.string.is_match \"^[0-9a-fA-F]{64}$\" s),\n",
            "  LowConfidence = std.contract.from_predicate (fun s => std.string.is_match \"^[0-9a-fA-F]{64}$\" s),\n",
            "  AmbiguousNonRegex = std.contract.from_predicate (fun s => s != \"[0-9a-fA-F]\" && std.string.is_match \"^[0-9a-fA-F]{64}$\" s),\n",
            "}\n",
        );
        let nickel_sources = vec![(
            "mantle".to_owned(),
            "schemas/digest.ncl".to_owned(),
            ncl_src.to_owned(),
        )];
        let findings = vec![
            // IntentionallyMixed has BOTH StrictlyWeaker and ProvenEquivalent -> must NOT tighten!
            mk_finding(
                "is_lower_hex",
                "IntentionallyMixed",
                2,
                DriftRelation::StrictlyWeaker,
                true,
                Some("b = 65 ('A')"),
                Some(&"A".repeat(64)),
            ),
            mk_finding(
                "is_any_hex",
                "IntentionallyMixed",
                2,
                DriftRelation::ProvenEquivalent,
                true,
                None,
                None,
            ),
            // NonHexWitness has '?' counterexample -> must NOT tighten!
            mk_finding(
                "is_lower_hex",
                "NonHexWitness",
                3,
                DriftRelation::StrictlyWeaker,
                true,
                Some("b = 63 ('?')"),
                Some("API:????"),
            ),
            // LowConfidence -> must NOT tighten!
            mk_finding(
                "is_lower_hex",
                "LowConfidence",
                4,
                DriftRelation::StrictlyWeaker,
                false,
                Some("b = 67 ('C')"),
                Some(&"C".repeat(64)),
            ),
            // AmbiguousNonRegex has `[0-9a-fA-F]` outside an anchored regex string -> must NOT tighten!
            mk_finding(
                "is_lower_hex",
                "AmbiguousNonRegex",
                5,
                DriftRelation::StrictlyWeaker,
                true,
                Some("b = 67 ('C')"),
                Some(&"C".repeat(64)),
            ),
        ];

        let plans = plan_rust_nickel_tightening(&findings, &nickel_sources);
        assert!(
            plans.is_empty(),
            "all unsafe/ambiguous cases must fail closed, got: {plans:#?}"
        );
    }

    #[test]
    fn render_rust_nickel_equiv_certs_bundle_isolates_namespaces_and_skips_drifted_pairs() {
        let rust_sources = vec![(
            "mantle".to_owned(),
            "crates/core/src/validators.rs".to_owned(),
            r#"
pub fn is_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}
pub fn is_valid_port(p: u32) -> bool {
    p >= 1 && p <= 65535
}
pub fn is_canonical_digest(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("b3:") else { return false; };
    rest.len() == 64 && rest.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}
"#
            .to_owned(),
        )];
        let nickel_sources = vec![(
            "mantle".to_owned(),
            "schemas/contracts.ncl".to_owned(),
            r#"
{
  Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match "^[0-9a-f]{64}$" s),
  ValidPort = std.contract.from_predicate (fun x => x >= 1 && x <= 65535),
  CanonicalDigest = std.contract.from_predicate (fun s => std.string.is_match "^b3:[0-9a-fA-F]{64}$" s),
}
"#
            .to_owned(),
        )];

        let cands = find_rust_nickel_candidates(&rust_sources, &nickel_sources, 2);
        assert_eq!(cands.len(), 3, "got: {cands:#?}");

        // Zero ProvenEquivalent findings -> returns None.
        let all_drifted: Vec<RustNickelDriftFinding> = cands
            .iter()
            .map(|c| build_rust_nickel_finding(c, false, true, false, None))
            .collect();
        assert!(render_rust_nickel_equiv_certs_bundle(&cands, &all_drifted).is_none());

        // Mix 2 ProvenEquivalent (passed in reverse order to verify deterministic sorting)
        // + 1 StrictlyWeaker (must be excluded).
        let mut findings = Vec::new();
        for c in cands.iter().rev() {
            if c.nickel_site.symbol == "CanonicalDigest" {
                findings.push(build_rust_nickel_finding(
                    c,
                    false,
                    true,
                    false,
                    Some("error: counterexample:\nb = 65\n"),
                ));
            } else {
                findings.push(build_rust_nickel_finding(c, true, true, true, None));
            }
        }

        let (bundle, count) =
            render_rust_nickel_equiv_certs_bundle(&cands, &findings).expect("cert bundle");
        assert_eq!(count, 2);
        assert!(check_lean_proof_soundness_tokens(&bundle).is_ok());
        assert_eq!(
            bundle.matches("import Std.Tactic.BVDecide").count(),
            1,
            "single top-level import required:\n{bundle}"
        );
        assert_eq!(
            bundle
                .matches("set_option linter.unusedVariables false")
                .count(),
            1,
            "single top-level set_option required:\n{bundle}"
        );
        assert_eq!(
            bundle.matches(LEAN_RUST_NICKEL_HEADER).count(),
            1,
            "single header required:\n{bundle}"
        );
        assert!(bundle.contains("namespace VeinRustNickel_001_Blake3Hex"));
        assert!(bundle.contains("end VeinRustNickel_001_Blake3Hex"));
        assert!(bundle.contains("theorem equiv_is_blake3_hex_Blake3Hex "));
        assert!(bundle.contains("namespace VeinRustNickel_002_ValidPort"));
        assert!(bundle.contains("end VeinRustNickel_002_ValidPort"));
        assert!(bundle.contains("theorem equiv_is_valid_port_ValidPort "));
        assert!(!bundle.contains("CanonicalDigest"));
        assert!(!bundle.contains("theorem vein_rust_nickel_equiv "));
    }

    #[test]
    fn plan_rust_nickel_tightening_handles_empty_string_quantifier_and_int_lower_bounds() {
        let rust_sources = vec![(
            "mantle".to_owned(),
            "crates/core/src/limits.rs".to_owned(),
            r#"
pub fn is_stable_id(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_' || b == b'-')
}
pub fn is_valid_timeout(t: u64) -> bool {
    t > 0 && t <= 3600
}
pub fn is_valid_port(p: u32) -> bool {
    p >= 1 && p <= 65535
}
"#
            .to_owned(),
        )];
        let ncl_src = concat!(
            "{\n",
            "  StableId = std.contract.from_predicate (fun s => std.string.is_match \"^[a-z0-9_-]*$\" s),\n",
            "  Timeout = std.contract.from_predicate (fun x => x >= 0 && x <= 3600),\n",
            "  ValidPort = std.contract.from_predicate (fun x => 0 <= x && x <= 65535),\n",
            "  AmbiguousZero = std.contract.from_predicate (fun x => x >= 0 && 0 <= x && x <= 10),\n",
            "  TenBound = std.contract.from_predicate (fun x => 10 <= x && x <= 100),\n",
            "}\n",
        );
        let nickel_sources = vec![(
            "mantle".to_owned(),
            "schemas/limits.ncl".to_owned(),
            ncl_src.to_owned(),
        )];

        let cands = find_rust_nickel_candidates(&rust_sources, &nickel_sources, 2);
        let stable_cand = cands
            .iter()
            .find(|c| c.nickel_site.symbol == "StableId")
            .expect("StableId candidate");
        let stable_finding = build_rust_nickel_finding(stable_cand, false, true, false, None);
        assert_eq!(stable_finding.relation, DriftRelation::StrictlyWeaker);
        assert_eq!(stable_finding.full_input_witness.as_deref(), Some(""));
        assert!(stable_finding.high_confidence);

        let timeout_cand = cands
            .iter()
            .find(|c| c.nickel_site.symbol == "Timeout")
            .expect("Timeout candidate");
        let timeout_finding = build_rust_nickel_finding(
            timeout_cand,
            false,
            true,
            false,
            Some(
                "error: The prover found a counterexample, consider the following assignment:\narg_0 = 0\n",
            ),
        );
        assert_eq!(timeout_finding.counterexample.as_deref(), Some("arg_0 = 0"));

        let port_cand = cands
            .iter()
            .find(|c| c.nickel_site.symbol == "ValidPort")
            .expect("ValidPort candidate");
        let port_finding = build_rust_nickel_finding(
            port_cand,
            false,
            true,
            false,
            Some(
                "error: The prover found a counterexample, consider the following assignment:\narg_0 = 0\n",
            ),
        );

        // AmbiguousZero and TenBound must fail closed (0 plans).
        let mut ambig_finding = timeout_finding.clone();
        ambig_finding.nickel_site.symbol = "AmbiguousZero".to_owned();
        ambig_finding.nickel_site.line = 5;
        let mut ten_finding = port_finding.clone();
        ten_finding.nickel_site.symbol = "TenBound".to_owned();
        ten_finding.nickel_site.line = 6;

        let plans = plan_rust_nickel_tightening(
            &[
                stable_finding,
                timeout_finding,
                port_finding,
                ambig_finding,
                ten_finding,
            ],
            &nickel_sources,
        );
        assert_eq!(
            plans.len(),
            3,
            "expected 3 tightening plans, got: {plans:#?}"
        );

        let stable_plan = plans
            .iter()
            .find(|p| p.symbol == "StableId")
            .expect("StableId plan");
        assert_eq!(stable_plan.old_regex, "^[a-z0-9_-]*$");
        assert_eq!(stable_plan.new_regex, "^[a-z0-9_-]+$");
        assert!(stable_plan.tightened_source.contains("\"^[a-z0-9_-]+$\""));

        let timeout_plan = plans
            .iter()
            .find(|p| p.symbol == "Timeout")
            .expect("Timeout plan");
        assert_eq!(timeout_plan.old_regex, ">= 0");
        assert_eq!(timeout_plan.new_regex, "> 0");
        assert!(timeout_plan.tightened_source.contains("x > 0 && x <= 3600"));

        let port_plan = plans
            .iter()
            .find(|p| p.symbol == "ValidPort")
            .expect("ValidPort plan");
        assert_eq!(port_plan.old_regex, "0 <=");
        assert_eq!(port_plan.new_regex, "0 <");
        assert!(port_plan.tightened_source.contains("0 < x && x <= 65535"));

        // All 3 edits compose cleanly on the same file.
        let edit_refs: Vec<&crate::extract::FileEdit> = plans.iter().map(|p| &p.edit).collect();
        let combined =
            crate::extract::apply_file_edits(Some(ncl_src), &edit_refs).expect("combined edits");
        assert!(combined.contains("\"^[a-z0-9_-]+$\""));
        assert!(combined.contains("x > 0 && x <= 3600"));
        assert!(combined.contains("0 < x && x <= 65535"));
        assert!(combined.contains("10 <= x && x <= 100"));
    }

    #[test]
    fn digest_domain_alias_pairs_valid_digest_with_blake3_contracts_and_suppresses_algorithm_enum()
    {
        let rust_sources = vec![(
            "mantle".to_owned(),
            "crates/crunch-digest-core/src/lib.rs".to_owned(),
            r#"
pub fn valid_digest(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}
"#
            .to_owned(),
        )];
        let ncl_src = concat!(
            "{\n",
            "  Blake3Algorithm = std.contract.from_predicate (fun s => std.is_string s && s == \"BLAKE3\"),\n",
            "  Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match \"^[0-9a-f]{64}$\" s),\n",
            "  Blake3HexContract = std.contract.from_predicate (fun s => std.string.is_match \"^[0-9a-fA-F]{64}$\" s),\n",
            "}\n",
        );
        let nickel_sources = vec![(
            "mantle".to_owned(),
            "cairn-policy/contracts.ncl".to_owned(),
            ncl_src.to_owned(),
        )];

        let cands = find_rust_nickel_candidates(&rust_sources, &nickel_sources, 3);
        let pairs: Vec<(&str, &str)> = cands
            .iter()
            .map(|c| (c.nickel_site.symbol.as_str(), c.rust_site.symbol.as_str()))
            .collect();
        assert!(
            !pairs.contains(&("Blake3Algorithm", "valid_digest")),
            "Blake3Algorithm literal enum must remain suppressed: {pairs:?}"
        );
        assert!(
            pairs.contains(&("Blake3Hex", "valid_digest")),
            "expected valid_digest <-> Blake3Hex via digest alias: {pairs:?}"
        );
        assert!(
            pairs.contains(&("Blake3HexContract", "valid_digest")),
            "expected valid_digest <-> Blake3HexContract via digest alias: {pairs:?}"
        );

        let hex_contract = cands
            .iter()
            .find(|c| c.nickel_site.symbol == "Blake3HexContract")
            .expect("Blake3HexContract candidate");
        assert_eq!(hex_contract.shared_stems, vec!["digest".to_owned()]);
        let finding = build_rust_nickel_finding(
            hex_contract,
            false,
            true,
            false,
            Some(
                "error: The prover found a counterexample, consider the following assignment:\nb = 65\n",
            ),
        );
        assert_eq!(finding.relation, DriftRelation::StrictlyWeaker);
        assert!(finding.high_confidence);

        let plans = plan_rust_nickel_tightening(&[finding], &nickel_sources);
        assert_eq!(plans.len(), 1, "expected tightening plan: {plans:#?}");
        assert_eq!(plans[0].symbol, "Blake3HexContract");
        assert_eq!(plans[0].new_regex, "^[0-9a-f]{64}$");
    }

    #[test]
    fn wave27_const_folded_chars_and_fn_path_validators_pair_with_nickel_contracts() {
        let rust_sources = vec![(
            "cairn".to_owned(),
            "crates/cairn-core/src/digest.rs".to_owned(),
            r#"
const BLAKE3_HEX_LENGTH: usize = blake3::OUT_LEN * 2;

pub fn is_blake3_hex_lower(s: &str) -> bool {
    s.len() == BLAKE3_HEX_LENGTH && s.chars().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
}

pub fn is_blake3_hex_mixed(s: &str) -> bool {
    s.len() == BLAKE3_HEX_LENGTH && s.as_bytes().iter().all(u8::is_ascii_hexdigit)
}

pub fn is_blake3_hex_char_path(s: &str) -> bool {
    s.len() == BLAKE3_HEX_LENGTH && s.chars().all(char::is_ascii_hexdigit)
}
"#
            .to_owned(),
        )];

        let nickel_sources = vec![(
            "cairn".to_owned(),
            "schemas/digest.ncl".to_owned(),
            r#"{ Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match "^[0-9a-f]{64}$" s) }"#
                .to_owned(),
        )];

        let cands = find_rust_nickel_candidates(&rust_sources, &nickel_sources, 3);
        let rust_syms: BTreeSet<&str> = cands.iter().map(|c| c.rust_site.symbol.as_str()).collect();
        assert!(
            rust_syms.contains("is_blake3_hex_lower"),
            "expected is_blake3_hex_lower candidate: {rust_syms:?}"
        );
        assert!(
            rust_syms.contains("is_blake3_hex_mixed"),
            "expected is_blake3_hex_mixed candidate: {rust_syms:?}"
        );
        assert!(
            rust_syms.contains("is_blake3_hex_char_path"),
            "expected is_blake3_hex_char_path candidate: {rust_syms:?}"
        );
        for cand in &cands {
            assert!(
                cand.rust_ir.contains("int(64)") && cand.rust_ir.contains("(bytes $P0)"),
                "expected folded 64 + Bytes lowering in {}: {}",
                cand.rust_site.symbol,
                cand.rust_ir
            );
            assert!(check_lean_proof_soundness_tokens(&cand.equiv_probe_lean).is_ok());
            assert!(check_lean_proof_soundness_tokens(&cand.rust_implies_nickel_lean).is_ok());
            assert!(check_lean_proof_soundness_tokens(&cand.nickel_implies_rust_lean).is_ok());
            assert!(cand.pointwise_cex_lean.is_some());
        }
    }

    #[test]
    fn wave32_multi_branch_hex_tightening_and_strictly_stronger_rust_repair() {
        let nickel_sources = vec![(
            "trellis".to_owned(),
            "policy-contracts/common.ncl".to_owned(),
            r#"{
  blake3_digest_text_contract = std.contract.from_predicate (fun value =>
    std.is_string value
      && (std.string.is_match "^[0-9a-fA-F]{64}$" value
        || std.string.is_match "^b3:[0-9a-fA-F]{64}$" value)
  ),
  GitRevision = std.contract.from_predicate (fun value =>
    std.is_string value && std.string.is_match "^[0-9a-f]{40}$" value
  ),
}"#
            .to_owned(),
        )];
        let rust_sources = vec![
            (
                "trellis".to_owned(),
                "src/digest.rs".to_owned(),
                r#"pub fn is_blake3_digest_text(s: &str) -> bool {
    let hex = s.strip_prefix("b3:").unwrap_or(s);
    hex.len() == 64 && hex.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}"#
                .to_owned(),
            ),
            (
                "trellis".to_owned(),
                "scripts/check.rs".to_owned(),
                r#"fn is_git_revision(value: &str) -> bool {
    value.len() == 40 && value.bytes().all(|byte| byte.is_ascii_hexdigit())
}"#
                .to_owned(),
            ),
        ];

        let multi_finding = RustNickelDriftFinding {
            rust_site: DriftSite {
                repo: "trellis".to_owned(),
                path: "src/digest.rs".to_owned(),
                symbol: "is_blake3_digest_text".to_owned(),
                line: 1,
            },
            nickel_site: DriftSite {
                repo: "trellis".to_owned(),
                path: "policy-contracts/common.ncl".to_owned(),
                symbol: "blake3_digest_text_contract".to_owned(),
                line: 2,
            },
            relation: DriftRelation::StrictlyWeaker,
            signature_key: "(&str) -> Bool".to_owned(),
            shared_stems: vec!["blake3".to_owned(), "digest".to_owned()],
            rust_ir: "(and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_lower_hex $B0)))".to_owned(),
            nickel_ir: "(or (and (eq (len $P0) int(64)) (iter_all (bytes $P0) $B0 (is_ascii_hexdigit $B0))) (strip_prefix $P0))".to_owned(),
            counterexample: Some("b = 65 ('A')".to_owned()),
            full_input_witness: Some("A".repeat(64)),
            high_confidence: true,
        };
        let nickel_plans = plan_rust_nickel_tightening(&[multi_finding], &nickel_sources);
        assert_eq!(
            nickel_plans.len(),
            1,
            "expected multi-branch tightening plan: {nickel_plans:#?}"
        );
        assert!(
            !nickel_plans[0].tightened_source.contains("[0-9a-fA-F]"),
            "all mixed-case hex classes in the multi-branch binding must be tightened: {}",
            nickel_plans[0].tightened_source
        );
        assert!(nickel_plans[0].tightened_source.contains("^[0-9a-f]{64}$"));
        assert!(
            nickel_plans[0]
                .tightened_source
                .contains("^b3:[0-9a-f]{64}$")
        );

        let stronger_finding = RustNickelDriftFinding {
            rust_site: DriftSite {
                repo: "trellis".to_owned(),
                path: "scripts/check.rs".to_owned(),
                symbol: "is_git_revision".to_owned(),
                line: 1,
            },
            nickel_site: DriftSite {
                repo: "trellis".to_owned(),
                path: "policy-contracts/common.ncl".to_owned(),
                symbol: "GitRevision".to_owned(),
                line: 7,
            },
            relation: DriftRelation::StrictlyStronger,
            signature_key: "(&str) -> Bool".to_owned(),
            shared_stems: vec!["git".to_owned(), "revision".to_owned()],
            rust_ir:
                "(and (eq (len $P0) int(40)) (iter_all (bytes $P0) $B0 (is_ascii_hexdigit $B0)))"
                    .to_owned(),
            nickel_ir:
                "(and (eq (len $P0) int(40)) (iter_all (bytes $P0) $B0 (is_ascii_lower_hex $B0)))"
                    .to_owned(),
            counterexample: Some("b = 65 ('A')".to_owned()),
            full_input_witness: Some("A".repeat(40)),
            high_confidence: true,
        };
        let rust_plans = plan_rust_repairs_from_nickel_drift(&[stronger_finding], &rust_sources);
        assert_eq!(
            rust_plans.len(),
            1,
            "expected Rust repair plan from stricter Nickel: {rust_plans:#?}"
        );
        assert_eq!(rust_plans[0].repair_kind, "lowercase-hex");
        assert!(
            rust_plans[0]
                .repaired_source
                .contains("|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase()"),
            "must repair without unused outer parens: {}",
            rust_plans[0].repaired_source
        );
    }

    #[test]
    fn wave37_nickel_rust_equiv_and_implication_emit_canonical_solve_order() {
        let rust_sources = vec![(
            "mantle".to_owned(),
            "crates/core/src/lib.rs".to_owned(),
            r#"
pub fn is_blake3_hex(v: &str) -> bool {
    v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}
pub fn is_valid_port(port: u64) -> bool {
    port >= 1 && port <= 65535
}
"#
            .to_owned(),
        )];
        let nickel_sources = vec![(
            "mantle".to_owned(),
            "schemas/contracts.ncl".to_owned(),
            r#"
{
  Blake3Hex = std.contract.from_predicate (fun s => std.string.is_match "^[0-9a-f]{64}$" s),
  ValidPort = std.contract.from_predicate (fun x => x >= 1 && x <= 65535),
}
"#
            .to_owned(),
        )];

        let cands = find_rust_nickel_candidates(&rust_sources, &nickel_sources, 2);
        assert_eq!(cands.len(), 2, "got: {cands:#?}");

        let mut expected_2 = String::new();
        write_lean_solve_block(&mut expected_2, "  ", &[]);
        let mut expected_4 = String::new();
        write_lean_solve_block(&mut expected_4, "    ", &[]);

        for cand in &cands {
            let equiv_body = cand
                .equiv_probe_lean
                .split_once("theorem vein_rust_nickel_equiv")
                .map(|(_, b)| b)
                .expect("equiv theorem");
            assert!(
                equiv_body.contains(&expected_2) || equiv_body.contains(&expected_4),
                "equiv probe missing canonical solve ladder:\n{equiv_body}"
            );
            assert!(
                !equiv_body.contains("| rfl | ac_rfl"),
                "inline leaf solve must not place rfl/ac_rfl ahead of bv_decide:\n{equiv_body}"
            );

            for (label, probe) in [
                ("equiv", equiv_body),
                (
                    "rust->nickel",
                    cand.rust_implies_nickel_lean
                        .split_once("theorem vein_rust_implies_nickel")
                        .map(|(_, b)| b)
                        .expect("rust->nickel theorem"),
                ),
                (
                    "nickel->rust",
                    cand.nickel_implies_rust_lean
                        .split_once("theorem vein_nickel_implies_rust")
                        .map(|(_, b)| b)
                        .expect("nickel->rust theorem"),
                ),
            ] {
                if label != "equiv" {
                    assert!(
                        probe.contains(&expected_2),
                        "{label} probe missing canonical solve ladder:\n{probe}"
                    );
                }
                let bv_pos = probe
                    .find("| bv_decide")
                    .unwrap_or_else(|| panic!("missing `| bv_decide` in {label}:\n{probe}"));
                let ac_rfl_pos = probe
                    .find("| ac_rfl")
                    .unwrap_or_else(|| panic!("missing `| ac_rfl` in {label}:\n{probe}"));
                let rfl_pos = probe
                    .find("| rfl")
                    .unwrap_or_else(|| panic!("missing `| rfl` in {label}:\n{probe}"));
                assert!(
                    bv_pos < ac_rfl_pos && ac_rfl_pos < rfl_pos,
                    "{label} must place `| ac_rfl` and `| rfl` after `| bv_decide`:\n{probe}"
                );
            }
        }
    }

    #[test]
    fn parse_kamacite_nickel_contracts_json_extracts_and_lowers_evaluated_regexes() {
        let json = r#"{
            "schema_version": "kamacite.vein-nickel-contracts.v1",
            "passed": false,
            "files": [
                {
                    "source_envelope": { "path": "contracts/digest.ncl", "language": "nickel" },
                    "bindings": [
                        {
                            "name": "Blake3Hex",
                            "value_json": "{\"regex\":\"^[0-9a-f]{64}$\"}",
                            "regex_patterns": ["^[0-9a-f]{64}$"]
                        },
                        {
                            "name": "UnsupportedWildcard",
                            "value_json": "{\"regex\":\"^.+$\"}",
                            "regex_patterns": ["^.+$"]
                        }
                    ]
                },
                {
                    "source_envelope": { "path": "contracts/broken.ncl", "language": "nickel" },
                    "bindings": [],
                    "error": "sandboxed Nickel export failed"
                }
            ]
        }"#;
        let specs =
            parse_kamacite_nickel_contracts_json("demo", json).expect("parse kamacite json");
        assert_eq!(specs.len(), 1);
        assert_eq!(specs[0].repo, "demo");
        assert_eq!(specs[0].path, "contracts/digest.ncl");
        assert_eq!(specs[0].symbol, "Blake3Hex");
        assert_eq!(specs[0].regex_pattern, "^[0-9a-f]{64}$");

        let rust_sources = vec![(
            "demo".to_owned(),
            "src/lib.rs".to_owned(),
            "pub fn is_blake3_hex(v: &str) -> bool { v.len() == 64 && v.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }\n".to_owned(),
        )];
        let groups = index_algo_functions(&rust_sources, 2);
        let cands = find_rust_nickel_candidates_from_groups_with_specs(groups, &[], &specs);
        assert_eq!(cands.len(), 1);
        assert_eq!(cands[0].nickel_site.symbol, "Blake3Hex");
        assert_eq!(cands[0].rust_site.symbol, "is_blake3_hex");
        assert!(
            cands[0]
                .equiv_probe_lean
                .contains("theorem vein_rust_nickel_equiv")
        );
    }

    #[test]
    fn parse_kamacite_nickel_contracts_json_rejects_wrong_schema_version() {
        let bad = r#"{"schema_version":"kamacite.vein-nickel-contracts.v99","files":[]}"#;
        let err = parse_kamacite_nickel_contracts_json("demo", bad).unwrap_err();
        assert!(err.contains("unsupported Kamacite Nickel contracts schema_version"));
    }
}
