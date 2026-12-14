//! Pure, zero-I/O direct Lean 4 equivalence proof synthesizer.
//!
//! Given two pure Rust functions (`left` and `right`) over Rust's pure scalar, byte-slice/str,
//! and ADT fragment (`bool`, `char`, `()`, `u8`..`usize`, `i8`..`isize`, `&str`, `&[u8]`,
//! `Option<T>`, `Result<T, E>`, and arbitrary nested tuples `(T1, T2, ...)`),
//! translates both functions into typed Lean 4 definitions (`Bool`, `Char`, `Unit`,
//! `UInt8`..`UInt64`, `Int8`..`Int64`, `List UInt8`, `Option`, `Except`, `Prod`) and emits a
//! self-contained Lean 4 equivalence theorem proved by structural case splitting, pointwise
//! iterator predicate bridging, and kernel decision procedures (`rfl` / `ac_rfl` / `grind` /
//! `decide` / `bv_decide` / `omega` / `simp`) with **zero `sorry` and zero `axiom`**.
//!
//! Strictly fail-closed: returns `None` for any construct outside the supported pure fragment
//! (mutable references, mutability, arbitrary loops, external calls, unsupported macros,
//! generics, `async`, `unsafe`, `#[cfg]`, ambiguous literal/constructor types, or mismatched
//! signatures).

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use super::diff_proof::has_disallowed_cfg_or_unsafe;
use crate::algo_equiv::{AlgoEquivalenceMatch, extract_single_return_from_block};
use crate::macro_ast::{ParsedMacroBody, parse_known_macro};
use crate::normalize::{ConstLiteral, PrimitiveConstMap, strip_parens_expr};

/// Maximum inline depth for pure same-file helper functions during Lean synthesis.
const MAX_LEAN_HELPER_INLINE_DEPTH: usize = 2;

/// Pure, zero-I/O lexical context from a function's enclosing module: unambiguous primitive
/// `const` definitions and small pure same-file helper functions.
#[derive(Clone, Default)]
pub struct LeanSynthesisContext {
    pub(crate) consts: PrimitiveConstMap,
    pub(crate) helpers: BTreeMap<String, syn::ItemFn>,
}

impl LeanSynthesisContext {
    /// Construct a synthesis context from unambiguous primitive constants and pure helper
    /// functions defined in the same module.
    pub(crate) fn new(consts: PrimitiveConstMap, helpers: BTreeMap<String, syn::ItemFn>) -> Self {
        Self { consts, helpers }
    }
}

/// Lean 4 header comment for standalone synthesized equivalence proof files.
pub const LEAN_EQUIV_HEADER: &str =
    "-- Auto-generated Lean 4 equivalence proof synthesized by `vein --find-algo-equiv`.";

/// Lean 4 header comment for bundled equivalence proof modules.
pub const LEAN_EQUIV_BUNDLE_HEADER: &str =
    "-- Auto-generated Lean 4 equivalence proof bundle synthesized by `vein --find-algo-equiv`.";

/// Forbidden soundness-breaking tokens that must never appear in synthesized or verified
/// Lean 4 proof terms outside comments and string literals.
const FORBIDDEN_SOUNDNESS_TOKENS: &[&str] = &["sorry", "admit", "axiom", "sorryAx"];

/// Maximum decision-tree expansion steps while compiling a `match` / `if let` matrix.
const MAX_MATCH_MATRIX_STEPS: usize = 256;

/// Maximum leaf goals produced by automatic top-level `rcases` splitting on sum/Bool params.
const MAX_CASE_SPLIT_BRANCHES: usize = 16;

/// Lean 4 reserved keywords, built-in type names, and internal synthesis identifiers that
/// must be escaped when used as Rust parameter or local variable names.
const LEAN_RESERVED_IDENTS: &[&str] = &[
    "Prop",
    "Sort",
    "Type",
    "Bool",
    "Char",
    "Unit",
    "Option",
    "Except",
    "Prod",
    "List",
    "UInt8",
    "UInt16",
    "UInt32",
    "UInt64",
    "Int8",
    "Int16",
    "Int32",
    "Int64",
    "USize",
    "ISize",
    "Nat",
    "Int",
    "true",
    "false",
    "some",
    "none",
    "ok",
    "error",
    "def",
    "abbrev",
    "theorem",
    "lemma",
    "example",
    "axiom",
    "sorry",
    "admit",
    "sorryAx",
    "let",
    "in",
    "fun",
    "if",
    "then",
    "else",
    "match",
    "with",
    "do",
    "by",
    "have",
    "show",
    "from",
    "where",
    "import",
    "open",
    "namespace",
    "section",
    "end",
    "variable",
    "variables",
    "universe",
    "structure",
    "inductive",
    "class",
    "instance",
    "set_option",
    "attribute",
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "mutual",
    "return",
    "for",
    "while",
    "break",
    "continue",
    "try",
    "catch",
    "finally",
    "unless",
    "macro",
    "syntax",
    "elab",
    "prefix",
    "postfix",
    "infix",
    "infixl",
    "infixr",
    "notation",
    "scoped",
    "local",
    "deriving",
    "extends",
    "export",
    "nomatch",
    "opaque",
    "xor",
    "decide",
    "bv_decide",
    "omega",
    "simp",
    "rfl",
    "ac_rfl",
    "grind",
    "unfold",
    "cases",
    "rcases",
    "first",
    "split",
    "repeat",
    "all_goals",
    "dsimp",
    "exfalso",
    "apply",
    "congrArg",
    "with_reducible",
    "__vein_left",
    "__vein_right",
];

// ---------------------------------------------------------------------------
// Recursive Pure Lean 4 Type Model
// ---------------------------------------------------------------------------

/// Supported Rust primitive scalar types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ScalarTy {
    Bool,
    Char,
    U8,
    U16,
    U32,
    U64,
    Usize,
    I8,
    I16,
    I32,
    I64,
    Isize,
}

impl ScalarTy {
    fn from_name(name: &str) -> Option<Self> {
        match name {
            "bool" => Some(Self::Bool),
            "char" => Some(Self::Char),
            "u8" => Some(Self::U8),
            "u16" => Some(Self::U16),
            "u32" => Some(Self::U32),
            "u64" => Some(Self::U64),
            "usize" => Some(Self::Usize),
            "i8" => Some(Self::I8),
            "i16" => Some(Self::I16),
            "i32" => Some(Self::I32),
            "i64" => Some(Self::I64),
            "isize" => Some(Self::Isize),
            _ => None,
        }
    }

    /// Fixed-width Lean 4 scalar type name.
    /// `usize`/`isize` map to 64-bit `UInt64`/`Int64`.
    fn lean_name(self) -> &'static str {
        match self {
            Self::Bool => "Bool",
            Self::Char => "Char",
            Self::U8 => "UInt8",
            Self::U16 => "UInt16",
            Self::U32 => "UInt32",
            Self::U64 | Self::Usize => "UInt64",
            Self::I8 => "Int8",
            Self::I16 => "Int16",
            Self::I32 => "Int32",
            Self::I64 | Self::Isize => "Int64",
        }
    }

    fn is_int(self) -> bool {
        !matches!(self, Self::Bool | Self::Char)
    }

    fn is_signed(self) -> bool {
        matches!(
            self,
            Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::Isize
        )
    }

    fn width_bits(self) -> Option<u8> {
        match self {
            Self::Bool | Self::Char => None,
            Self::U8 | Self::I8 => Some(8),
            Self::U16 | Self::I16 => Some(16),
            Self::U32 | Self::I32 => Some(32),
            Self::U64 | Self::Usize | Self::I64 | Self::Isize => Some(64),
        }
    }

    fn int_bounds(self) -> Option<(i128, i128)> {
        match self {
            Self::Bool | Self::Char => None,
            Self::U8 => Some((0, i128::from(u8::MAX))),
            Self::U16 => Some((0, i128::from(u16::MAX))),
            Self::U32 => Some((0, i128::from(u32::MAX))),
            Self::U64 | Self::Usize => Some((0, i128::from(u64::MAX))),
            Self::I8 => Some((i128::from(i8::MIN), i128::from(i8::MAX))),
            Self::I16 => Some((i128::from(i16::MIN), i128::from(i16::MAX))),
            Self::I32 => Some((i128::from(i32::MIN), i128::from(i32::MAX))),
            Self::I64 | Self::Isize => Some((i128::from(i64::MIN), i128::from(i64::MAX))),
        }
    }

    fn lean_cast_method(width: u8, signed: bool) -> Option<&'static str> {
        match (signed, width) {
            (false, 8) => Some("toUInt8"),
            (false, 16) => Some("toUInt16"),
            (false, 32) => Some("toUInt32"),
            (false, 64) => Some("toUInt64"),
            (true, 8) => Some("toInt8"),
            (true, 16) => Some("toInt16"),
            (true, 32) => Some("toInt32"),
            (true, 64) => Some("toInt64"),
            _ => None,
        }
    }

    /// Emit a Lean 4 scalar cast matching exact Rust `as` cast semantics:
    /// - `bool -> int`: `if e then 1 else 0`
    /// - `char -> int`: `e.val` (u32) then resize/reinterpret
    /// - `u8 -> char`: `Char.ofNat e.toNat`
    /// - unsigned widening: zero-extension (`toUInt<W>`)
    /// - signed widening: sign-extension (`toInt<W>`)
    /// - narrowing: two's-complement truncation
    /// - same-width signed<->unsigned: bit reinterpretation
    fn emit_cast(expr: &str, src: Self, dst: Self) -> Option<String> {
        if src.lean_name() == dst.lean_name() {
            return Some(expr.to_owned());
        }
        if dst == Self::Bool {
            return None;
        }
        if dst == Self::Char {
            return if src == Self::U8 {
                Some(format!("(Char.ofNat ({expr}).toNat)"))
            } else {
                None
            };
        }
        if src == Self::Char {
            let as_u32 = format!("({expr}).val");
            return Self::emit_cast(&as_u32, Self::U32, dst);
        }
        if src == Self::Bool {
            return Some(format!(
                "(if {expr} then (1 : {}) else (0 : {}))",
                dst.lean_name(),
                dst.lean_name()
            ));
        }
        let src_w = src.width_bits()?;
        let dst_w = dst.width_bits()?;
        let src_signed = src.is_signed();
        let dst_signed = dst.is_signed();
        let to_dst = Self::lean_cast_method(dst_w, dst_signed)?;
        if src_signed == dst_signed || src_w == dst_w {
            Some(format!("({expr}).{to_dst}"))
        } else {
            let resize = Self::lean_cast_method(dst_w, src_signed)?;
            Some(format!("(({expr}).{resize}).{to_dst}"))
        }
    }

    fn emit_int_lit(self, value: i128) -> Option<String> {
        let (min, max) = self.int_bounds()?;
        if value < min || value > max {
            return None;
        }
        if value < 0 {
            let mag = value.unsigned_abs();
            Some(format!("(-{mag} : {})", self.lean_name()))
        } else {
            Some(format!("({value} : {})", self.lean_name()))
        }
    }

    fn emit_min_lit(self) -> Option<String> {
        let (min, _) = self.int_bounds()?;
        self.emit_int_lit(min)
    }

    fn emit_max_lit(self) -> Option<String> {
        let (_, max) = self.int_bounds()?;
        self.emit_int_lit(max)
    }
}

/// Recursive pure Rust type supported by the Lean 4 equivalence proof synthesizer.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum LeanTy {
    Unit,
    Scalar(ScalarTy),
    /// Immutable UTF-8 string slice (`&str`), modeled as its byte list `List UInt8`.
    Str,
    /// Immutable byte slice (`&[u8]`), modeled as `List UInt8`.
    ByteSlice,
    Option(Box<LeanTy>),
    Result {
        ok: Box<LeanTy>,
        err: Box<LeanTy>,
    },
    /// Tuple with 2 or more elements, lowered to right-associated Lean `Prod`.
    Tuple(Vec<LeanTy>),
}

impl LeanTy {
    fn from_syn(ty: &syn::Type) -> Option<Self> {
        match ty {
            syn::Type::Paren(p) => Self::from_syn(&p.elem),
            syn::Type::Group(g) => Self::from_syn(&g.elem),
            syn::Type::Reference(tr) => {
                if tr.mutability.is_some() {
                    return None;
                }
                match tr.elem.as_ref() {
                    syn::Type::Path(tp) if tp.qself.is_none() && tp.path.is_ident("str") => {
                        Some(Self::Str)
                    }
                    syn::Type::Slice(ts) => match Self::from_syn(&ts.elem)? {
                        Self::Scalar(ScalarTy::U8) => Some(Self::ByteSlice),
                        _ => None,
                    },
                    _ => None,
                }
            }
            syn::Type::Tuple(tt) => {
                if tt.elems.is_empty() {
                    Some(Self::Unit)
                } else if tt.elems.len() == 1 {
                    None
                } else {
                    let mut elems = Vec::with_capacity(tt.elems.len());
                    for elem in &tt.elems {
                        elems.push(Self::from_syn(elem)?);
                    }
                    Some(Self::Tuple(elems))
                }
            }
            syn::Type::Path(tp) => {
                if tp.qself.is_some() {
                    return None;
                }
                if let Some(ident) = tp.path.get_ident() {
                    return ScalarTy::from_name(&ident.to_string()).map(Self::Scalar);
                }
                let segs: Vec<String> = tp
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect();
                let last = tp.path.segments.last()?;
                let syn::PathArguments::AngleBracketed(ab) = &last.arguments else {
                    return None;
                };
                let type_args: Vec<&syn::Type> = ab
                    .args
                    .iter()
                    .map(|a| match a {
                        syn::GenericArgument::Type(t) => Some(t),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;

                if is_option_type_segments(&segs) && type_args.len() == 1 {
                    return Some(Self::Option(Box::new(Self::from_syn(type_args[0])?)));
                }
                if is_result_type_segments(&segs) && type_args.len() == 2 {
                    return Some(Self::Result {
                        ok: Box::new(Self::from_syn(type_args[0])?),
                        err: Box::new(Self::from_syn(type_args[1])?),
                    });
                }
                None
            }
            _ => None,
        }
    }

    fn as_scalar(&self) -> Option<ScalarTy> {
        match self {
            Self::Scalar(s) => Some(*s),
            _ => None,
        }
    }

    fn is_adt(&self) -> bool {
        matches!(
            self,
            Self::Unit | Self::Option(_) | Self::Result { .. } | Self::Tuple(_)
        )
    }

    fn contains_seq(&self) -> bool {
        match self {
            Self::Str | Self::ByteSlice => true,
            Self::Unit | Self::Scalar(_) => false,
            Self::Option(inner) => inner.contains_seq(),
            Self::Result { ok, err } => ok.contains_seq() || err.contains_seq(),
            Self::Tuple(elems) => elems.iter().any(Self::contains_seq),
        }
    }

    fn supports_try(&self) -> bool {
        matches!(self, Self::Option(_) | Self::Result { .. })
    }

    /// Deterministic signature key distinguishing `&str` from `&[u8]` and all scalar/ADT types.
    fn sig_key(&self) -> String {
        match self {
            Self::Unit => "()".to_owned(),
            Self::Scalar(s) => format!("{s:?}"),
            Self::Str => "&str".to_owned(),
            Self::ByteSlice => "&[u8]".to_owned(),
            Self::Option(inner) => format!("Option<{}>", inner.sig_key()),
            Self::Result { ok, err } => format!("Result<{}, {}>", ok.sig_key(), err.sig_key()),
            Self::Tuple(elems) => format!(
                "({})",
                elems.iter().map(Self::sig_key).collect::<Vec<_>>().join(", ")
            ),
        }
    }

    /// Render the Lean 4 type expression. Compound types are parenthesized so the output
    /// is always safe both at top level and as a type constructor argument.
    fn lean_type(&self) -> String {
        match self {
            Self::Unit => "Unit".to_owned(),
            Self::Scalar(s) => s.lean_name().to_owned(),
            Self::Str | Self::ByteSlice => "(List UInt8)".to_owned(),
            Self::Option(inner) => format!("(Option {})", inner.lean_type()),
            // Lean 4 `Except` puts the error type FIRST: `Except E T`.
            Self::Result { ok, err } => format!("(Except {} {})", err.lean_type(), ok.lean_type()),
            Self::Tuple(elems) => render_right_assoc_prod_ty(elems),
        }
    }
}

fn emit_bytes_lit(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "([] : List UInt8)".to_owned();
    }
    let parts: Vec<String> = bytes.iter().map(|b| format!("({b} : UInt8)")).collect();
    format!("[{}]", parts.join(", "))
}

fn render_right_assoc_prod_ty(elems: &[LeanTy]) -> String {
    match elems {
        [] => "Unit".to_owned(),
        [single] => single.lean_type(),
        [head, tail @ ..] => {
            format!(
                "({} × {})",
                head.lean_type(),
                render_right_assoc_prod_ty(tail)
            )
        }
    }
}

/// Emit a Lean 4 right-associated `Prod` projection for Rust tuple index `idx` of an
/// `arity`-element tuple.
fn emit_tuple_proj(base: &str, idx: usize, arity: usize) -> Option<String> {
    if arity < 2 || idx >= arity {
        return None;
    }
    let mut out = format!("({base})");
    for _ in 0..idx {
        out.push_str(".2");
    }
    if idx + 1 < arity {
        out.push_str(".1");
    }
    Some(out)
}

/// Emit a right-associated Lean 4 tuple value from translated element expressions.
fn render_right_assoc_tuple_expr(elems: &[String]) -> String {
    match elems {
        [] => "Unit.unit".to_owned(),
        [single] => single.clone(),
        [head, tail @ ..] => format!("({head}, {})", render_right_assoc_tuple_expr(tail)),
    }
}

fn is_option_type_segments(segs: &[String]) -> bool {
    matches!(
        segs.iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .as_slice(),
        ["Option"] | ["core", "option", "Option"] | ["std", "option", "Option"]
    )
}

fn is_result_type_segments(segs: &[String]) -> bool {
    matches!(
        segs.iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .as_slice(),
        ["Result"] | ["core", "result", "Result"] | ["std", "result", "Result"]
    )
}

fn is_some_path_segments(segs: &[String]) -> bool {
    matches!(
        segs.iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .as_slice(),
        ["Some"]
            | ["Option", "Some"]
            | ["core", "option", "Option", "Some"]
            | ["std", "option", "Option", "Some"]
    )
}

fn is_none_path_segments(segs: &[String]) -> bool {
    matches!(
        segs.iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .as_slice(),
        ["None"]
            | ["Option", "None"]
            | ["core", "option", "Option", "None"]
            | ["std", "option", "Option", "None"]
    )
}

fn is_ok_path_segments(segs: &[String]) -> bool {
    matches!(
        segs.iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .as_slice(),
        ["Ok"]
            | ["Result", "Ok"]
            | ["core", "result", "Result", "Ok"]
            | ["std", "result", "Result", "Ok"]
    )
}

fn is_err_path_segments(segs: &[String]) -> bool {
    matches!(
        segs.iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .as_slice(),
        ["Err"]
            | ["Result", "Err"]
            | ["core", "result", "Result", "Err"]
            | ["std", "result", "Result", "Err"]
    )
}

fn path_segments(path: &syn::Path) -> Vec<String> {
    path.segments.iter().map(|s| s.ident.to_string()).collect()
}

/// Extract turbofish `LeanTy` from `Option::<T>::...` or `Result::<T, E>::...` paths.
fn extract_adt_turbofish_ty(path: &syn::Path) -> Option<LeanTy> {
    for seg in &path.segments {
        let name = seg.ident.to_string();
        let syn::PathArguments::AngleBracketed(ab) = &seg.arguments else {
            continue;
        };
        let type_args: Vec<&syn::Type> = ab
            .args
            .iter()
            .map(|a| match a {
                syn::GenericArgument::Type(t) => Some(t),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        if name == "Option" && type_args.len() == 1 {
            return Some(LeanTy::Option(Box::new(LeanTy::from_syn(type_args[0])?)));
        }
        if name == "Result" && type_args.len() == 2 {
            return Some(LeanTy::Result {
                ok: Box::new(LeanTy::from_syn(type_args[0])?),
                err: Box::new(LeanTy::from_syn(type_args[1])?),
            });
        }
    }
    None
}

fn emit_char_lit(ch: char) -> String {
    format!("(Char.ofNat {})", u32::from(ch))
}

/// Sanitize an arbitrary symbol string into a clean ASCII Lean 4 identifier that never
/// collides with Lean keywords or forbidden soundness tokens.
pub fn sanitize_lean_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    let trimmed = out.trim_matches('_');
    let mut ident = if trimmed.is_empty() {
        "item".to_owned()
    } else {
        trimmed.to_owned()
    };
    if ident.as_bytes().first().is_some_and(u8::is_ascii_digit) {
        ident.insert_str(0, "n_");
    }
    if is_reserved_or_forbidden_lean_ident(&ident) || ident.starts_with("__vein_") {
        ident.insert_str(0, "v_");
    }
    ident
}

fn is_reserved_or_forbidden_lean_ident(ident: &str) -> bool {
    FORBIDDEN_SOUNDNESS_TOKENS.contains(&ident) || LEAN_RESERVED_IDENTS.contains(&ident)
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct UnsoundLeanToken {
    token: &'static str,
    line: usize,
    line_text: String,
}

fn is_lean_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}

fn is_lean_ident_continue(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'' | '?' | '!')
}

/// Scan Lean 4 source text for unsound proof tokens (`sorry`, `admit`, `axiom`, `sorryAx`)
/// outside line comments (`-- ...`), arbitrarily nested block/doc comments (`/- ... -/`),
/// string literals (`"..."` and `r#*"..."#*`), char literals (`'...'`), and
/// guillemet-escaped identifiers (`«...»`).
fn scan_lean_unsound_tokens(src: &str) -> Vec<UnsoundLeanToken> {
    let chars: Vec<char> = src.chars().collect();
    let lines: Vec<&str> = src.lines().collect();
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut block_comment_depth = 0usize;
    let mut prev_was_ident_char = false;

    while i < chars.len() {
        let c = chars[i];
        if block_comment_depth > 0 {
            if c == '/' && chars.get(i + 1) == Some(&'-') {
                block_comment_depth += 1;
                i += 2;
                continue;
            }
            if c == '-' && chars.get(i + 1) == Some(&'/') {
                block_comment_depth -= 1;
                i += 2;
                prev_was_ident_char = false;
                continue;
            }
            if c == '\n' {
                line += 1;
            }
            i += 1;
            continue;
        }

        // Line comment: `-- ...` until newline.
        if c == '-' && chars.get(i + 1) == Some(&'-') {
            i += 2;
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            prev_was_ident_char = false;
            continue;
        }

        // Block / doc comment: `/- ... -/` (nestable in Lean 4).
        if c == '/' && chars.get(i + 1) == Some(&'-') {
            block_comment_depth = 1;
            i += 2;
            prev_was_ident_char = false;
            continue;
        }

        // Raw string literal: `r"..."`, `r#"..."#`, etc.
        if c == 'r' && !prev_was_ident_char {
            let mut hashes = 0usize;
            while chars.get(i + 1 + hashes) == Some(&'#') {
                hashes += 1;
            }
            if chars.get(i + 1 + hashes) == Some(&'"') {
                i += 2 + hashes;
                while i < chars.len() {
                    if chars[i] == '"' {
                        let mut matched_hashes = 0usize;
                        while matched_hashes < hashes
                            && chars.get(i + 1 + matched_hashes) == Some(&'#')
                        {
                            matched_hashes += 1;
                        }
                        if matched_hashes == hashes {
                            i += 1 + hashes;
                            break;
                        }
                    }
                    if chars[i] == '\n' {
                        line += 1;
                    }
                    i += 1;
                }
                prev_was_ident_char = false;
                continue;
            }
        }

        // Standard string literal: `"..."` with backslash escapes.
        if c == '"' {
            i += 1;
            while i < chars.len() {
                if chars[i] == '\\' {
                    if chars.get(i + 1) == Some(&'\n') {
                        line += 1;
                    }
                    i = (i + 2).min(chars.len());
                } else if chars[i] == '"' {
                    i += 1;
                    break;
                } else {
                    if chars[i] == '\n' {
                        line += 1;
                    }
                    i += 1;
                }
            }
            prev_was_ident_char = false;
            continue;
        }

        // Guillemet-escaped identifier: `«...»`.
        if c == '«' {
            i += 1;
            while i < chars.len() {
                if chars[i] == '»' {
                    i += 1;
                    break;
                }
                if chars[i] == '\n' {
                    line += 1;
                    i += 1;
                    break;
                }
                i += 1;
            }
            prev_was_ident_char = true;
            continue;
        }

        // Character literal: `'a'` or `'\''` (only when not trailing an identifier like `x'`).
        if c == '\'' && !prev_was_ident_char {
            if chars.get(i + 1) == Some(&'\\') {
                let mut k = i + 2;
                let limit = (i + 10).min(chars.len());
                if k < limit {
                    k += 1;
                }
                while k < limit && chars[k] != '\'' && chars[k] != '\n' {
                    k += 1;
                }
                if k < limit && chars[k] == '\'' {
                    i = k + 1;
                    prev_was_ident_char = false;
                    continue;
                }
            } else if chars
                .get(i + 1)
                .is_some_and(|ch| *ch != '\'' && *ch != '\n')
                && chars.get(i + 2) == Some(&'\'')
            {
                i += 3;
                prev_was_ident_char = false;
                continue;
            }
        }

        // Identifier / keyword token.
        if is_lean_ident_start(c) {
            let preceded_by_dot = i > 0 && chars[i - 1] == '.';
            let start = i;
            i += 1;
            while i < chars.len() && is_lean_ident_continue(chars[i]) {
                i += 1;
            }
            let ident: String = chars[start..i].iter().collect();
            let forbidden = match ident.as_str() {
                "sorryAx" => Some("sorryAx"),
                "sorry" if !preceded_by_dot => Some("sorry"),
                "admit" if !preceded_by_dot => Some("admit"),
                "axiom" if !preceded_by_dot => Some("axiom"),
                _ => None,
            };
            if let Some(token) = forbidden {
                let line_text = lines
                    .get(line.saturating_sub(1))
                    .copied()
                    .unwrap_or("")
                    .to_owned();
                out.push(UnsoundLeanToken {
                    token,
                    line,
                    line_text,
                });
            }
            prev_was_ident_char = true;
            continue;
        }

        if c == '\n' {
            line += 1;
            prev_was_ident_char = false;
        } else {
            prev_was_ident_char = is_lean_ident_continue(c);
        }
        i += 1;
    }

    out
}

/// Pure, zero-I/O Lean 4 soundness guard: verifies that `after` introduces zero new
/// `sorry`, `admit`, `axiom`, or `sorryAx` tokens outside comments, strings, raw strings,
/// char literals, and guillemet identifiers compared to `before` (`None` for newly created
/// files). Rejects unsound edits even when the Lean compiler would otherwise exit 0 with
/// warnings (`sorry`/`axiom`), triggering automatic bisection rollback.
pub fn check_lean_proof_soundness(before: Option<&str>, after: &str) -> Result<(), String> {
    let after_tokens = scan_lean_unsound_tokens(after);
    if after_tokens.is_empty() {
        return Ok(());
    }

    let mut newly_introduced = Vec::new();
    match before {
        None => {
            newly_introduced.extend(after_tokens);
        }
        Some(before_src) => {
            let before_tokens = scan_lean_unsound_tokens(before_src);
            let mut budget: BTreeMap<(&'static str, String), usize> = BTreeMap::new();
            for occ in before_tokens {
                *budget
                    .entry((occ.token, occ.line_text.trim().to_owned()))
                    .or_insert(0) += 1;
            }
            for occ in after_tokens {
                let key = (occ.token, occ.line_text.trim().to_owned());
                if let Some(remaining) = budget.get_mut(&key)
                    && *remaining > 0
                {
                    *remaining -= 1;
                    continue;
                }
                newly_introduced.push(occ);
            }
        }
    }

    if newly_introduced.is_empty() {
        return Ok(());
    }

    let details: Vec<String> = newly_introduced
        .iter()
        .map(|occ| format!("`{}` at line {}", occ.token, occ.line))
        .collect();
    Err(format!(
        "Lean soundness guard rejected newly introduced unsound token(s): {}",
        details.join(", ")
    ))
}

/// Pure, zero-I/O soundness token check for newly synthesized Lean 4 source code.
///
/// Equivalent to [`check_lean_proof_soundness`]`(None, src)`.
pub fn check_lean_proof_soundness_tokens(src: &str) -> Result<(), String> {
    check_lean_proof_soundness(None, src)
}

// ---------------------------------------------------------------------------
// AST safety guards and signature extraction
// ---------------------------------------------------------------------------

fn simple_immutable_ident_pat(pat: &syn::Pat) -> Option<String> {
    match pat {
        syn::Pat::Ident(pi)
            if pi.by_ref.is_none() && pi.mutability.is_none() && pi.subpat.is_none() =>
        {
            Some(pi.ident.to_string())
        }
        syn::Pat::Paren(pp) => simple_immutable_ident_pat(&pp.pat),
        _ => None,
    }
}

fn strip_pat_type_and_parens(pat: &syn::Pat) -> Option<(&syn::Pat, Option<LeanTy>)> {
    match pat {
        syn::Pat::Paren(pp) => strip_pat_type_and_parens(&pp.pat),
        syn::Pat::Type(pt) => {
            let ty = LeanTy::from_syn(&pt.ty)?;
            Some((&pt.pat, Some(ty)))
        }
        other => Some((other, None)),
    }
}

fn extract_pure_sig(func: &syn::ItemFn) -> Option<(Vec<(String, LeanTy)>, LeanTy)> {
    if has_disallowed_cfg_or_unsafe(func, false) {
        return None;
    }
    let sig = &func.sig;
    if sig.asyncness.is_some()
        || sig.unsafety.is_some()
        || sig.abi.is_some()
        || sig.variadic.is_some()
        || sig
            .generics
            .params
            .iter()
            .any(|p| !matches!(p, syn::GenericParam::Lifetime(_)))
        || sig.generics.where_clause.is_some()
    {
        return None;
    }
    let ret_ty = match &sig.output {
        syn::ReturnType::Default => LeanTy::Unit,
        syn::ReturnType::Type(_, ty) => LeanTy::from_syn(ty)?,
    };
    let mut params = Vec::with_capacity(sig.inputs.len());
    for (idx, input) in sig.inputs.iter().enumerate() {
        let syn::FnArg::Typed(pt) = input else {
            return None;
        };
        let pname = match &*pt.pat {
            syn::Pat::Wild(_) => format!("_unused_{idx}"),
            other => simple_immutable_ident_pat(other)?,
        };
        let ty = LeanTy::from_syn(&pt.ty)?;
        params.push((pname, ty));
    }
    Some((params, ret_ty))
}

// ---------------------------------------------------------------------------
// Type-directed Rust -> Lean 4 translator
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct LocalBinding {
    lean_name: String,
    ty: LeanTy,
}

#[derive(Debug, Clone)]
struct TryStep {
    val_var: String,
    scrut_code: String,
    scrut_ty: LeanTy,
}

#[derive(Clone, Copy)]
enum MatchArmBody<'a> {
    Expr(&'a syn::Expr),
    Block(&'a syn::Block),
    Stmts(&'a [syn::Stmt]),
}

#[derive(Clone)]
struct MatchRow<'a> {
    cols: Vec<(String, LeanTy, Option<&'a syn::Pat>)>,
    bindings: Vec<(String, String, LeanTy)>,
    body: MatchArmBody<'a>,
}

fn const_literal_ty(lit: &ConstLiteral) -> Option<LeanTy> {
    if lit.ty == "&str" {
        return Some(LeanTy::Str);
    }
    ScalarTy::from_name(lit.ty).map(LeanTy::Scalar)
}

fn translate_const_literal(lit: &ConstLiteral) -> Option<(String, LeanTy)> {
    if lit.ty == "&str" {
        let parsed: syn::LitStr = syn::parse_str(&lit.rust_expr).ok()?;
        return Some((emit_bytes_lit(parsed.value().as_bytes()), LeanTy::Str));
    }
    let st = ScalarTy::from_name(lit.ty)?;
    match st {
        ScalarTy::Bool => match lit.rust_expr.as_str() {
            "true" => Some(("true".to_owned(), LeanTy::Scalar(ScalarTy::Bool))),
            "false" => Some(("false".to_owned(), LeanTy::Scalar(ScalarTy::Bool))),
            _ => None,
        },
        ScalarTy::Char => {
            let parsed: syn::LitChar = syn::parse_str(&lit.rust_expr).ok()?;
            Some((emit_char_lit(parsed.value()), LeanTy::Scalar(ScalarTy::Char)))
        }
        ScalarTy::U8 if lit.rust_expr.starts_with("b'") => {
            let parsed: syn::LitByte = syn::parse_str(&lit.rust_expr).ok()?;
            Some((
                ScalarTy::U8.emit_int_lit(i128::from(parsed.value()))?,
                LeanTy::Scalar(ScalarTy::U8),
            ))
        }
        other if other.is_int() => {
            let val: i128 = lit.rust_expr.parse().ok()?;
            Some((other.emit_int_lit(val)?, LeanTy::Scalar(other)))
        }
        _ => None,
    }
}

struct LeanTranslator<'ctx> {
    scopes: Vec<BTreeMap<String, LocalBinding>>,
    used_lean_names: BTreeSet<String>,
    temp_counter: usize,
    fn_ret_ty: LeanTy,
    try_frames: Vec<Vec<TryStep>>,
    try_allowed: bool,
    in_closure: bool,
    matrix_steps: usize,
    ctx: &'ctx LeanSynthesisContext,
    inline_depth: usize,
    needs_strip_prefix: bool,
    uses_list_any: bool,
    iter_predicates: BTreeSet<(ScalarTy, String)>,
    outer_lookup_threshold: Option<usize>,
    outer_lookup_hit: Cell<bool>,
}

impl<'ctx> LeanTranslator<'ctx> {
    fn new(fn_ret_ty: LeanTy, ctx: &'ctx LeanSynthesisContext) -> Self {
        Self {
            scopes: vec![BTreeMap::new()],
            used_lean_names: BTreeSet::new(),
            temp_counter: 0,
            fn_ret_ty,
            try_frames: Vec::new(),
            try_allowed: false,
            in_closure: false,
            matrix_steps: 0,
            ctx,
            inline_depth: 0,
            needs_strip_prefix: false,
            uses_list_any: false,
            iter_predicates: BTreeSet::new(),
            outer_lookup_threshold: None,
            outer_lookup_hit: Cell::new(false),
        }
    }

    fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn fresh_temp(&mut self, prefix: &str) -> String {
        let id = self.temp_counter;
        self.temp_counter += 1;
        format!("__vein_{prefix}{id}")
    }

    fn alloc_lean_name(&mut self, rust_name: &str) -> String {
        let base = sanitize_lean_ident(rust_name);
        if self.used_lean_names.insert(base.clone()) {
            return base;
        }
        let mut suffix = 1usize;
        loop {
            let candidate = format!("{base}_{suffix}");
            if self.used_lean_names.insert(candidate.clone()) {
                return candidate;
            }
            suffix += 1;
        }
    }

    fn bind(&mut self, rust_name: String, ty: LeanTy) -> String {
        let lean_name = self.alloc_lean_name(&rust_name);
        if let Some(top) = self.scopes.last_mut() {
            top.insert(
                rust_name,
                LocalBinding {
                    lean_name: lean_name.clone(),
                    ty,
                },
            );
        }
        lean_name
    }

    fn lookup(&self, rust_name: &str) -> Option<&LocalBinding> {
        for (idx, scope) in self.scopes.iter().enumerate().rev() {
            if let Some(binding) = scope.get(rust_name) {
                if let Some(thresh) = self.outer_lookup_threshold
                    && idx < thresh
                {
                    self.outer_lookup_hit.set(true);
                }
                return Some(binding);
            }
        }
        None
    }

    fn lookup_const(&self, rust_name: &str) -> Option<&ConstLiteral> {
        self.ctx.consts.get(rust_name)?.as_ref()
    }

    fn wrap_try_steps(&mut self, steps: Vec<TryStep>, mut body: String) -> Option<String> {
        for step in steps.into_iter().rev() {
            body = match &step.scrut_ty {
                LeanTy::Option(_) => format!(
                    "(match {} with | Option.none => (Option.none : {}) | Option.some {} => {})",
                    step.scrut_code,
                    self.fn_ret_ty.lean_type(),
                    step.val_var,
                    body
                ),
                LeanTy::Result { .. } => {
                    let err_var = self.fresh_temp("e");
                    format!(
                        "(match {} with | Except.error {err_var} => (Except.error {err_var} : {}) | Except.ok {} => {})",
                        step.scrut_code,
                        self.fn_ret_ty.lean_type(),
                        step.val_var,
                        body
                    )
                }
                _ => return None,
            };
        }
        Some(body)
    }

    fn with_try_frame<F>(&mut self, allow_try: bool, f: F) -> Option<String>
    where
        F: FnOnce(&mut Self) -> Option<String>,
    {
        let prev_allowed = self.try_allowed;
        self.try_allowed = allow_try && !self.in_closure && self.fn_ret_ty.supports_try();
        self.try_frames.push(Vec::new());
        let res = f(self);
        let steps = self.try_frames.pop().unwrap_or_default();
        self.try_allowed = prev_allowed;
        let code = res?;
        self.wrap_try_steps(steps, code)
    }

    fn with_try_disabled<T, F>(&mut self, f: F) -> T
    where
        F: FnOnce(&mut Self) -> T,
    {
        let prev = self.try_allowed;
        self.try_allowed = false;
        let res = f(self);
        self.try_allowed = prev;
        res
    }

    /// Bind an irrefutable pattern (`_`, `()`, `x`, `(p0, p1, ...)`) against `val_expr`
    /// of type `ty`, appending `(lean_var, val_expr, ty)` let-bindings to `let_binds`.
    fn bind_irrefutable_pat(
        &mut self,
        pat: &syn::Pat,
        val_expr: &str,
        ty: &LeanTy,
        let_binds: &mut Vec<(String, String, LeanTy)>,
    ) -> Option<()> {
        match pat {
            syn::Pat::Paren(pp) => self.bind_irrefutable_pat(&pp.pat, val_expr, ty, let_binds),
            syn::Pat::Type(pt) => {
                let annotated = LeanTy::from_syn(&pt.ty)?;
                if &annotated != ty {
                    return None;
                }
                self.bind_irrefutable_pat(&pt.pat, val_expr, ty, let_binds)
            }
            syn::Pat::Wild(_) => Some(()),
            syn::Pat::Ident(pi)
                if pi.by_ref.is_none() && pi.mutability.is_none() && pi.subpat.is_none() =>
            {
                let name = pi.ident.to_string();
                if matches!(ty, LeanTy::Option(_)) && name == "None" {
                    return None;
                }
                let lean_var = self.bind(name, ty.clone());
                let_binds.push((lean_var, val_expr.to_owned(), ty.clone()));
                Some(())
            }
            syn::Pat::Tuple(pt) => {
                if pt.elems.is_empty() {
                    return if *ty == LeanTy::Unit { Some(()) } else { None };
                }
                let LeanTy::Tuple(elem_tys) = ty else {
                    return None;
                };
                if pt.elems.len() != elem_tys.len() {
                    return None;
                }
                let arity = elem_tys.len();
                for (idx, (sub_pat, sub_ty)) in pt.elems.iter().zip(elem_tys.iter()).enumerate() {
                    let proj = emit_tuple_proj(val_expr, idx, arity)?;
                    self.bind_irrefutable_pat(sub_pat, &proj, sub_ty, let_binds)?;
                }
                Some(())
            }
            _ => None,
        }
    }

    fn infer_expr_ty(&self, expr: &syn::Expr) -> Option<LeanTy> {
        self.infer_expr_ty_with_extra(expr, &BTreeMap::new())
    }

    fn infer_expr_ty_with_extra(
        &self,
        expr: &syn::Expr,
        extra: &BTreeMap<String, LeanTy>,
    ) -> Option<LeanTy> {
        match expr {
            syn::Expr::Paren(p) => self.infer_expr_ty_with_extra(&p.expr, extra),
            syn::Expr::Group(g) => self.infer_expr_ty_with_extra(&g.expr, extra),
            syn::Expr::Lit(el) => match &el.lit {
                syn::Lit::Bool(_) => Some(LeanTy::Scalar(ScalarTy::Bool)),
                syn::Lit::Char(_) => Some(LeanTy::Scalar(ScalarTy::Char)),
                syn::Lit::Byte(_) => Some(LeanTy::Scalar(ScalarTy::U8)),
                syn::Lit::Str(_) => Some(LeanTy::Str),
                syn::Lit::ByteStr(_) => Some(LeanTy::ByteSlice),
                syn::Lit::Int(li) => {
                    let suffix = li.suffix();
                    if suffix.is_empty() {
                        None
                    } else {
                        ScalarTy::from_name(suffix).map(LeanTy::Scalar)
                    }
                }
                _ => None,
            },
            syn::Expr::Tuple(et) => {
                if et.elems.is_empty() {
                    return Some(LeanTy::Unit);
                }
                if et.elems.len() == 1 {
                    return None;
                }
                let mut tys = Vec::with_capacity(et.elems.len());
                for elem in &et.elems {
                    tys.push(self.infer_expr_ty_with_extra(elem, extra)?);
                }
                Some(LeanTy::Tuple(tys))
            }
            syn::Expr::Field(ef) => {
                let syn::Member::Unnamed(idx) = &ef.member else {
                    return None;
                };
                let base_ty = self.infer_expr_ty_with_extra(&ef.base, extra)?;
                let LeanTy::Tuple(elems) = base_ty else {
                    return None;
                };
                elems.get(idx.index as usize).cloned()
            }
            syn::Expr::Path(ep) if ep.qself.is_none() => {
                if let Some(ident) = ep.path.get_ident() {
                    let name = ident.to_string();
                    if let Some(ty) = extra.get(&name) {
                        return Some(ty.clone());
                    }
                    if let Some(b) = self.lookup(&name) {
                        return Some(b.ty.clone());
                    }
                    return self.lookup_const(&name).and_then(const_literal_ty);
                }
                let segs = path_segments(&ep.path);
                if segs.len() == 2
                    && matches!(segs[1].as_str(), "MIN" | "MAX")
                    && let Some(st) = ScalarTy::from_name(&segs[0])
                    && st.is_int()
                {
                    return Some(LeanTy::Scalar(st));
                }
                if is_none_path_segments(&segs) {
                    return extract_adt_turbofish_ty(&ep.path);
                }
                None
            }
            syn::Expr::Call(ec) => {
                let syn::Expr::Path(ep) = strip_parens_expr(&ec.func) else {
                    return None;
                };
                if ep.qself.is_some() {
                    return None;
                }
                let segs = path_segments(&ep.path);
                if ec.args.len() == 1 {
                    if is_some_path_segments(&segs) {
                        if let Some(tf) = extract_adt_turbofish_ty(&ep.path) {
                            return Some(tf);
                        }
                        let inner = self.infer_expr_ty_with_extra(&ec.args[0], extra)?;
                        return Some(LeanTy::Option(Box::new(inner)));
                    }
                    if is_ok_path_segments(&segs) || is_err_path_segments(&segs) {
                        return extract_adt_turbofish_ty(&ep.path);
                    }
                    if let Some(dst_st) = parse_int_try_from_path(&segs) {
                        return Some(LeanTy::Result {
                            ok: Box::new(LeanTy::Scalar(dst_st)),
                            err: Box::new(LeanTy::Unit),
                        });
                    }
                }
                if let Some(ident) = ep.path.get_ident()
                    && let Some(helper_fn) = self.ctx.helpers.get(&ident.to_string())
                    && helper_fn.sig.inputs.len() == ec.args.len()
                {
                    let (_, helper_ret) = extract_pure_sig(helper_fn)?;
                    return Some(helper_ret);
                }
                None
            }
            syn::Expr::Try(et) => match self.infer_expr_ty_with_extra(&et.expr, extra)? {
                LeanTy::Option(inner) => Some(*inner),
                LeanTy::Result { ok, .. } => Some(*ok),
                _ => None,
            },
            syn::Expr::Reference(er) if er.mutability.is_none() => {
                let inner = self.infer_expr_ty_with_extra(&er.expr, extra)?;
                if matches!(inner, LeanTy::Scalar(_) | LeanTy::Str | LeanTy::ByteSlice) {
                    Some(inner)
                } else {
                    None
                }
            }
            syn::Expr::Unary(u) => match u.op {
                syn::UnOp::Not(_) | syn::UnOp::Neg(_) => {
                    self.infer_expr_ty_with_extra(&u.expr, extra)
                }
                syn::UnOp::Deref(_) => {
                    let inner = self.infer_expr_ty_with_extra(&u.expr, extra)?;
                    if matches!(inner, LeanTy::Scalar(_) | LeanTy::Str | LeanTy::ByteSlice) {
                        Some(inner)
                    } else {
                        None
                    }
                }
                _ => None,
            },
            syn::Expr::Binary(b) => match b.op {
                syn::BinOp::And(_)
                | syn::BinOp::Or(_)
                | syn::BinOp::Eq(_)
                | syn::BinOp::Ne(_)
                | syn::BinOp::Lt(_)
                | syn::BinOp::Le(_)
                | syn::BinOp::Gt(_)
                | syn::BinOp::Ge(_) => Some(LeanTy::Scalar(ScalarTy::Bool)),
                syn::BinOp::Shl(_) | syn::BinOp::Shr(_) => {
                    self.infer_expr_ty_with_extra(&b.left, extra)
                }
                syn::BinOp::Add(_)
                | syn::BinOp::Sub(_)
                | syn::BinOp::Mul(_)
                | syn::BinOp::Div(_)
                | syn::BinOp::Rem(_)
                | syn::BinOp::BitAnd(_)
                | syn::BinOp::BitOr(_)
                | syn::BinOp::BitXor(_) => self
                    .infer_expr_ty_with_extra(&b.left, extra)
                    .or_else(|| self.infer_expr_ty_with_extra(&b.right, extra)),
                _ => None,
            },
            syn::Expr::Cast(c) => LeanTy::from_syn(&c.ty),
            syn::Expr::If(ie) => {
                let (_, else_expr) = ie.else_branch.as_ref()?;
                if let syn::Expr::Let(el) = strip_parens_expr(&ie.cond) {
                    let mut then_extra = extra.clone();
                    if let Some(scrut_ty) = self.infer_expr_ty_with_extra(&el.expr, extra) {
                        collect_inferred_pat_bindings(&el.pat, &scrut_ty, &mut then_extra);
                    }
                    return self
                        .infer_block_ty_with_extra(&ie.then_branch, &then_extra)
                        .or_else(|| self.infer_expr_ty_with_extra(else_expr, extra));
                }
                self.infer_block_ty_with_extra(&ie.then_branch, extra)
                    .or_else(|| self.infer_expr_ty_with_extra(else_expr, extra))
            }
            syn::Expr::Block(eb) if eb.label.is_none() => {
                self.infer_block_ty_with_extra(&eb.block, extra)
            }
            syn::Expr::Match(em) => {
                let scrut_ty = self.infer_expr_ty_with_extra(&em.expr, extra);
                for arm in &em.arms {
                    let mut arm_extra = extra.clone();
                    if let Some(st) = &scrut_ty {
                        collect_inferred_pat_bindings(&arm.pat, st, &mut arm_extra);
                    }
                    if let Some(ty) = self.infer_expr_ty_with_extra(&arm.body, &arm_extra) {
                        return Some(ty);
                    }
                }
                None
            }
            syn::Expr::Macro(em) => {
                if let Some(Ok(ParsedMacroBody::Matches { guard: None, .. })) =
                    parse_known_macro(&em.mac)
                {
                    Some(LeanTy::Scalar(ScalarTy::Bool))
                } else {
                    None
                }
            }
            syn::Expr::MethodCall(mc) => self.infer_method_call_ty(mc, extra),
            _ => None,
        }
    }

    fn infer_method_call_ty(
        &self,
        mc: &syn::ExprMethodCall,
        extra: &BTreeMap<String, LeanTy>,
    ) -> Option<LeanTy> {
        if mc.turbofish.is_some() {
            return None;
        }
        let method = mc.method.to_string();
        // Range membership: `(lo..=hi).contains(&x)` / `(lo..hi).contains(&x)`
        if method == "contains"
            && mc.args.len() == 1
            && matches!(strip_parens_expr(&mc.receiver), syn::Expr::Range(_))
        {
            return Some(LeanTy::Scalar(ScalarTy::Bool));
        }
        // Byte-iterator combinators: `s.bytes().all(...)` / `slice.iter().copied().any(...)`
        if matches!(method.as_str(), "all" | "any")
            && mc.args.len() == 1
            && self
                .extract_byte_iter_source_with_extra(&mc.receiver, extra)
                .is_some()
        {
            return Some(LeanTy::Scalar(ScalarTy::Bool));
        }
        let recv_ty = self.infer_expr_ty_with_extra(&mc.receiver, extra)?;
        match recv_ty {
            LeanTy::Scalar(st) => match (method.as_str(), mc.args.len()) {
                ("wrapping_neg", 0)
                | ("wrapping_add" | "wrapping_sub" | "wrapping_mul", 1)
                | ("saturating_add" | "saturating_sub", 1)
                    if st.is_int() =>
                {
                    Some(LeanTy::Scalar(st))
                }
                ("min" | "max", 1) | ("clamp", 2) => Some(LeanTy::Scalar(st)),
                ("checked_add" | "checked_sub", 1) if st.is_int() => {
                    Some(LeanTy::Option(Box::new(LeanTy::Scalar(st))))
                }
                (
                    "is_ascii_digit"
                    | "is_ascii_hexdigit"
                    | "is_ascii_uppercase"
                    | "is_ascii_lowercase"
                    | "is_ascii_alphabetic"
                    | "is_ascii_alphanumeric",
                    0,
                ) if matches!(st, ScalarTy::U8 | ScalarTy::Char) => {
                    Some(LeanTy::Scalar(ScalarTy::Bool))
                }
                _ => None,
            },
            LeanTy::Str | LeanTy::ByteSlice => match (method.as_str(), mc.args.len()) {
                ("len", 0) => Some(LeanTy::Scalar(ScalarTy::Usize)),
                ("is_empty", 0) => Some(LeanTy::Scalar(ScalarTy::Bool)),
                ("as_bytes", 0) if recv_ty == LeanTy::Str => Some(LeanTy::ByteSlice),
                ("strip_prefix", 1) => Some(LeanTy::Option(Box::new(recv_ty))),
                ("contains", 1) if recv_ty == LeanTy::ByteSlice => {
                    Some(LeanTy::Scalar(ScalarTy::Bool))
                }
                _ => None,
            },
            LeanTy::Option(inner) => match (method.as_str(), mc.args.len()) {
                ("is_some" | "is_none", 0) | ("is_some_and" | "is_none_or", 1) => {
                    Some(LeanTy::Scalar(ScalarTy::Bool))
                }
                ("unwrap_or" | "unwrap_or_else", 1) => Some(*inner),
                ("ok_or", 1) => {
                    let err_ty = self.infer_expr_ty_with_extra(&mc.args[0], extra)?;
                    Some(LeanTy::Result {
                        ok: inner,
                        err: Box::new(err_ty),
                    })
                }
                ("ok_or_else", 1) => {
                    let err_ty = self.infer_zero_arg_closure_ty(&mc.args[0], extra)?;
                    Some(LeanTy::Result {
                        ok: inner,
                        err: Box::new(err_ty),
                    })
                }
                ("map", 1) => {
                    let out = self.infer_one_arg_closure_ty(&mc.args[0], &inner, extra)?;
                    Some(LeanTy::Option(Box::new(out)))
                }
                ("map_or", 2) => self
                    .infer_expr_ty_with_extra(&mc.args[0], extra)
                    .or_else(|| self.infer_one_arg_closure_ty(&mc.args[1], &inner, extra)),
                ("and_then", 1) => {
                    let out = self.infer_one_arg_closure_ty(&mc.args[0], &inner, extra)?;
                    if matches!(out, LeanTy::Option(_)) {
                        Some(out)
                    } else {
                        None
                    }
                }
                _ => None,
            },
            LeanTy::Result { ok, err } => match (method.as_str(), mc.args.len()) {
                ("is_ok" | "is_err", 0) | ("is_ok_and" | "is_err_and", 1) => {
                    Some(LeanTy::Scalar(ScalarTy::Bool))
                }
                ("unwrap_or" | "unwrap_or_else", 1) => Some(*ok),
                ("ok", 0) => Some(LeanTy::Option(ok)),
                ("err", 0) => Some(LeanTy::Option(err)),
                ("map", 1) => {
                    let out = self.infer_one_arg_closure_ty(&mc.args[0], &ok, extra)?;
                    Some(LeanTy::Result {
                        ok: Box::new(out),
                        err,
                    })
                }
                ("map_err", 1) => {
                    let out = self.infer_one_arg_closure_ty(&mc.args[0], &err, extra)?;
                    Some(LeanTy::Result {
                        ok,
                        err: Box::new(out),
                    })
                }
                ("map_or", 2) => self
                    .infer_expr_ty_with_extra(&mc.args[0], extra)
                    .or_else(|| self.infer_one_arg_closure_ty(&mc.args[1], &ok, extra)),
                ("and_then", 1) => {
                    let out = self.infer_one_arg_closure_ty(&mc.args[0], &ok, extra)?;
                    if matches!(out, LeanTy::Result { .. }) {
                        Some(out)
                    } else {
                        None
                    }
                }
                _ => None,
            },
            LeanTy::Unit | LeanTy::Tuple(_) => None,
        }
    }

    /// Recognize a pure byte-iterator expression (`s.bytes()`, `s.as_bytes().iter().copied()`,
    /// `slice.iter()`, etc.) and return the underlying `&str` or `&[u8]` expression and its type.
    fn extract_byte_iter_source_with_extra<'e>(
        &self,
        expr: &'e syn::Expr,
        extra: &BTreeMap<String, LeanTy>,
    ) -> Option<(&'e syn::Expr, LeanTy)> {
        let stripped = strip_parens_expr(expr);
        let syn::Expr::MethodCall(mc) = stripped else {
            return None;
        };
        if mc.turbofish.is_some() || !mc.args.is_empty() {
            return None;
        }
        match mc.method.to_string().as_str() {
            "copied" | "cloned" => {
                self.extract_byte_iter_source_with_extra(&mc.receiver, extra)
            }
            "bytes" => {
                let ty = self.infer_expr_ty_with_extra(&mc.receiver, extra)?;
                if ty == LeanTy::Str {
                    Some((&mc.receiver, ty))
                } else {
                    None
                }
            }
            "iter" | "into_iter" => {
                let ty = self.infer_expr_ty_with_extra(&mc.receiver, extra)?;
                if ty == LeanTy::ByteSlice {
                    Some((&mc.receiver, ty))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn infer_zero_arg_closure_ty(
        &self,
        expr: &syn::Expr,
        extra: &BTreeMap<String, LeanTy>,
    ) -> Option<LeanTy> {
        let syn::Expr::Closure(cl) = strip_parens_expr(expr) else {
            return None;
        };
        if !cl.inputs.is_empty() {
            return None;
        }
        if let syn::ReturnType::Type(_, rt) = &cl.output {
            return LeanTy::from_syn(rt);
        }
        self.infer_expr_ty_with_extra(&cl.body, extra)
    }

    fn infer_one_arg_closure_ty(
        &self,
        expr: &syn::Expr,
        arg_ty: &LeanTy,
        extra: &BTreeMap<String, LeanTy>,
    ) -> Option<LeanTy> {
        let syn::Expr::Closure(cl) = strip_parens_expr(expr) else {
            return None;
        };
        if cl.inputs.len() != 1 {
            return None;
        }
        if let syn::ReturnType::Type(_, rt) = &cl.output {
            return LeanTy::from_syn(rt);
        }
        let mut inner_extra = extra.clone();
        collect_inferred_pat_bindings(&cl.inputs[0], arg_ty, &mut inner_extra);
        self.infer_expr_ty_with_extra(&cl.body, &inner_extra)
    }

    fn infer_block_ty_with_extra(
        &self,
        block: &syn::Block,
        extra: &BTreeMap<String, LeanTy>,
    ) -> Option<LeanTy> {
        if block.stmts.is_empty() {
            return Some(LeanTy::Unit);
        }
        let mut local_extra = extra.clone();
        for stmt in &block.stmts[..block.stmts.len() - 1] {
            if let syn::Stmt::Local(local) = stmt
                && let Some(init) = &local.init
                && init.diverge.is_none()
            {
                let (pat, explicit) = match strip_pat_type_and_parens(&local.pat) {
                    Some(v) => v,
                    None => continue,
                };
                if let Some(ty) =
                    explicit.or_else(|| self.infer_expr_ty_with_extra(&init.expr, &local_extra))
                {
                    collect_inferred_pat_bindings(pat, &ty, &mut local_extra);
                }
            }
        }
        let last = block.stmts.last()?;
        match last {
            syn::Stmt::Expr(syn::Expr::Return(r), _) => match r.expr.as_deref() {
                Some(e) => self
                    .infer_expr_ty_with_extra(e, &local_extra)
                    .or_else(|| Some(self.fn_ret_ty.clone())),
                None => Some(LeanTy::Unit),
            },
            syn::Stmt::Expr(e, None) => self.infer_expr_ty_with_extra(e, &local_extra),
            _ => None,
        }
    }

    /// Infer the type of an untyped `let name = <int_lit>;` from its usage in `rest`.
    fn infer_local_ty_from_rest(
        &self,
        var_name: &str,
        rest: &[syn::Stmt],
        expected_block_ty: &LeanTy,
    ) -> Option<LeanTy> {
        if let Some(last) = rest.last() {
            let tail_expr = match last {
                syn::Stmt::Expr(syn::Expr::Return(r), _) => r.expr.as_deref(),
                syn::Stmt::Expr(e, None) => Some(e),
                _ => None,
            };
            if let Some(e) = tail_expr
                && is_ident_expr(e, var_name)
            {
                return Some(expected_block_ty.clone());
            }
        }
        for stmt in rest {
            if let Some(ty) = self.find_binary_peer_ty_in_stmt(var_name, stmt) {
                return Some(ty);
            }
        }
        None
    }

    fn find_binary_peer_ty_in_stmt(&self, var_name: &str, stmt: &syn::Stmt) -> Option<LeanTy> {
        match stmt {
            syn::Stmt::Local(l) => l
                .init
                .as_ref()
                .and_then(|init| self.find_binary_peer_ty_in_expr(var_name, &init.expr)),
            syn::Stmt::Expr(e, _) => self.find_binary_peer_ty_in_expr(var_name, e),
            _ => None,
        }
    }

    fn find_binary_peer_ty_in_expr(&self, var_name: &str, expr: &syn::Expr) -> Option<LeanTy> {
        match expr {
            syn::Expr::Paren(p) => self.find_binary_peer_ty_in_expr(var_name, &p.expr),
            syn::Expr::Group(g) => self.find_binary_peer_ty_in_expr(var_name, &g.expr),
            syn::Expr::Unary(u) => self.find_binary_peer_ty_in_expr(var_name, &u.expr),
            syn::Expr::Return(r) => r
                .expr
                .as_deref()
                .and_then(|e| self.find_binary_peer_ty_in_expr(var_name, e)),
            syn::Expr::Binary(b) => {
                let same_operand_ty = matches!(
                    b.op,
                    syn::BinOp::Add(_)
                        | syn::BinOp::Sub(_)
                        | syn::BinOp::Mul(_)
                        | syn::BinOp::Div(_)
                        | syn::BinOp::Rem(_)
                        | syn::BinOp::BitAnd(_)
                        | syn::BinOp::BitOr(_)
                        | syn::BinOp::BitXor(_)
                        | syn::BinOp::Eq(_)
                        | syn::BinOp::Ne(_)
                        | syn::BinOp::Lt(_)
                        | syn::BinOp::Le(_)
                        | syn::BinOp::Gt(_)
                        | syn::BinOp::Ge(_)
                );
                if same_operand_ty {
                    if is_ident_expr(&b.left, var_name)
                        && let Some(ty) = self.infer_expr_ty(&b.right)
                    {
                        return Some(ty);
                    }
                    if is_ident_expr(&b.right, var_name)
                        && let Some(ty) = self.infer_expr_ty(&b.left)
                    {
                        return Some(ty);
                    }
                }
                self.find_binary_peer_ty_in_expr(var_name, &b.left)
                    .or_else(|| self.find_binary_peer_ty_in_expr(var_name, &b.right))
            }
            syn::Expr::If(ie) => self
                .find_binary_peer_ty_in_expr(var_name, &ie.cond)
                .or_else(|| {
                    ie.then_branch
                        .stmts
                        .iter()
                        .find_map(|s| self.find_binary_peer_ty_in_stmt(var_name, s))
                })
                .or_else(|| {
                    ie.else_branch
                        .as_ref()
                        .and_then(|(_, e)| self.find_binary_peer_ty_in_expr(var_name, e))
                }),
            syn::Expr::Block(eb) => eb
                .block
                .stmts
                .iter()
                .find_map(|s| self.find_binary_peer_ty_in_stmt(var_name, s)),
            syn::Expr::Match(em) => self
                .find_binary_peer_ty_in_expr(var_name, &em.expr)
                .or_else(|| {
                    em.arms
                        .iter()
                        .find_map(|arm| self.find_binary_peer_ty_in_expr(var_name, &arm.body))
                }),
            _ => None,
        }
    }

    fn translate_block(&mut self, block: &syn::Block, expected: &LeanTy) -> Option<String> {
        self.push_scope();
        let res = self.translate_stmts(&block.stmts, expected);
        self.pop_scope();
        res
    }

    fn translate_stmts(&mut self, stmts: &[syn::Stmt], expected: &LeanTy) -> Option<String> {
        if stmts.is_empty() {
            return if *expected == LeanTy::Unit {
                Some("Unit.unit".to_owned())
            } else {
                None
            };
        }
        if stmts.len() == 1 {
            return self.translate_tail_stmt(&stmts[0], expected);
        }

        let first = &stmts[0];
        let rest = &stmts[1..];
        let allow_try = *expected == self.fn_ret_ty;

        // 1. `let` statement (immutable binding, tuple destructuring, or `let ... else`)
        if let syn::Stmt::Local(local) = first {
            let init = local.init.as_ref()?;
            if let Some((_, diverge)) = &init.diverge {
                return self.translate_let_else(local, &init.expr, diverge, rest, expected);
            }
            return self.with_try_frame(allow_try, |tr| {
                let (pat, explicit_ty) = strip_pat_type_and_parens(&local.pat)?;
                let var_ty = explicit_ty
                    .or_else(|| tr.infer_expr_ty(&init.expr))
                    .or_else(|| {
                        let ident = simple_immutable_ident_pat(pat)?;
                        tr.infer_local_ty_from_rest(&ident, rest, expected)
                    })?;
                let (init_code, actual_ty) = tr.translate_expr(&init.expr, Some(&var_ty))?;
                if actual_ty != var_ty {
                    return None;
                }
                if let Some(simple_name) = simple_immutable_ident_pat(pat) {
                    if matches!(var_ty, LeanTy::Option(_)) && simple_name == "None" {
                        return None;
                    }
                    let lean_var = tr.bind(simple_name, var_ty.clone());
                    let rest_code = tr.translate_stmts(rest, expected)?;
                    return Some(format!(
                        "(let {lean_var} : {} := {init_code}; {rest_code})",
                        var_ty.lean_type()
                    ));
                }
                if matches!(pat, syn::Pat::Wild(_)) {
                    let rest_code = tr.translate_stmts(rest, expected)?;
                    return Some(rest_code);
                }
                let holder = tr.fresh_temp("p");
                let mut binds = Vec::new();
                tr.bind_irrefutable_pat(pat, &holder, &var_ty, &mut binds)?;
                let mut rest_code = tr.translate_stmts(rest, expected)?;
                for (lvar, expr_code, bty) in binds.into_iter().rev() {
                    rest_code = format!(
                        "(let {lvar} : {} := {expr_code}; {rest_code})",
                        bty.lean_type()
                    );
                }
                Some(format!(
                    "(let {holder} : {} := {init_code}; {rest_code})",
                    var_ty.lean_type()
                ))
            });
        }

        // 2. Early-return guard statement:
        //    `if cond { return val; } rest` or `if let pat = scrut { return val; } rest`
        if let syn::Stmt::Expr(syn::Expr::If(expr_if), _) = first
            && expr_if.else_branch.is_none()
            && let Some(ret_expr) = extract_single_return_from_block(&expr_if.then_branch)
        {
            if *expected != self.fn_ret_ty || self.in_closure {
                return None;
            }
            if let syn::Expr::Let(expr_let) = strip_parens_expr(&expr_if.cond) {
                return self.with_try_frame(true, |tr| {
                    let scrut_ty = tr.infer_expr_ty(&expr_let.expr)?;
                    let (scrut_code, actual_ty) =
                        tr.translate_expr(&expr_let.expr, Some(&scrut_ty))?;
                    if actual_ty != scrut_ty {
                        return None;
                    }
                    let scrut_var = tr.fresh_temp("m");
                    let rows = vec![
                        MatchRow {
                            cols: vec![(scrut_var.clone(), scrut_ty.clone(), Some(&expr_let.pat))],
                            bindings: Vec::new(),
                            body: MatchArmBody::Expr(ret_expr),
                        },
                        MatchRow {
                            cols: vec![(scrut_var.clone(), scrut_ty.clone(), None)],
                            bindings: Vec::new(),
                            body: MatchArmBody::Stmts(rest),
                        },
                    ];
                    let compiled = tr.compile_match_matrix(rows, expected)?;
                    Some(format!(
                        "(let {scrut_var} : {} := {scrut_code}; {compiled})",
                        scrut_ty.lean_type()
                    ))
                });
            }
            return self.with_try_frame(true, |tr| {
                let (cond_code, cond_ty) =
                    tr.translate_expr(&expr_if.cond, Some(&LeanTy::Scalar(ScalarTy::Bool)))?;
                if cond_ty != LeanTy::Scalar(ScalarTy::Bool) {
                    return None;
                }
                let ret_code = tr.with_try_frame(true, |inner| {
                    let fn_ret = inner.fn_ret_ty.clone();
                    let (code, ret_ty) = inner.translate_expr(ret_expr, Some(&fn_ret))?;
                    if &ret_ty != expected {
                        return None;
                    }
                    Some(code)
                })?;
                let rest_code = tr.translate_stmts(rest, expected)?;
                Some(format!("(if {cond_code} then {ret_code} else {rest_code})"))
            });
        }

        // 3. Early-return byte-iterator `for` loop:
        //    `for b in s.bytes() { if cond { return false; } } rest`
        //    `for b in s.bytes() { if cond { return true; } } rest`
        if let syn::Stmt::Expr(syn::Expr::ForLoop(for_loop), _) = first
            && *expected == LeanTy::Scalar(ScalarTy::Bool)
            && *expected == self.fn_ret_ty
            && !self.in_closure
            && let Some(loop_code) = self.translate_early_return_byte_for_loop(for_loop, rest)
        {
            return Some(loop_code);
        }

        // 4. Semicolon-terminated pure statement (e.g. `check()?; rest` where `check()` returns `Result<(), E>`)
        if let syn::Stmt::Expr(expr, Some(_)) = first {
            return self.with_try_frame(allow_try, |tr| {
                let (_, ty) = tr.translate_expr(expr, Some(&LeanTy::Unit))?;
                if ty != LeanTy::Unit {
                    return None;
                }
                tr.translate_stmts(rest, expected)
            });
        }

        None
    }

    fn translate_early_return_byte_for_loop(
        &mut self,
        for_loop: &syn::ExprForLoop,
        rest: &[syn::Stmt],
    ) -> Option<String> {
        if for_loop.label.is_some() || for_loop.body.stmts.len() != 1 {
            return None;
        }
        let syn::Stmt::Expr(syn::Expr::If(inner_if), _) = &for_loop.body.stmts[0] else {
            return None;
        };
        if inner_if.else_branch.is_some() {
            return None;
        }
        let ret_expr = extract_single_return_from_block(&inner_if.then_branch)?;
        let ret_lit = match strip_parens_expr(ret_expr) {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Bool(b),
                ..
            }) => b.value,
            _ => return None,
        };
        let (src_expr, src_ty) = self
            .extract_byte_iter_source_with_extra(&for_loop.expr, &BTreeMap::new())?;
        let (src_code, actual_src_ty) = self.translate_expr(src_expr, Some(&src_ty))?;
        if actual_src_ty != src_ty {
            return None;
        }
        let item_name = match strip_pat_parens(&for_loop.pat) {
            syn::Pat::Reference(pr) if pr.mutability.is_none() => {
                simple_immutable_ident_pat(&pr.pat)?
            }
            other => simple_immutable_ident_pat(other)?,
        };
        let bool_ty = LeanTy::Scalar(ScalarTy::Bool);
        let u8_ty = LeanTy::Scalar(ScalarTy::U8);

        let prev_in_closure = self.in_closure;
        let prev_try_allowed = self.try_allowed;
        let prev_thresh = self.outer_lookup_threshold;
        let prev_hit = self.outer_lookup_hit.get();
        self.in_closure = true;
        self.try_allowed = false;
        self.push_scope();
        let lean_item = self.bind(item_name, u8_ty);
        self.outer_lookup_threshold = Some(self.scopes.len() - 1);
        self.outer_lookup_hit.set(false);
        let cond_res = self.translate_expr(&inner_if.cond, Some(&bool_ty));
        let is_closed = !self.outer_lookup_hit.get();
        self.pop_scope();
        self.in_closure = prev_in_closure;
        self.try_allowed = prev_try_allowed;
        self.outer_lookup_threshold = prev_thresh;
        self.outer_lookup_hit.set(prev_hit || !is_closed);

        let (cond_code, cond_ty) = cond_res?;
        if cond_ty != bool_ty {
            return None;
        }
        let rest_code = self.translate_stmts(rest, &bool_ty)?;

        if !ret_lit {
            let pred_lam = format!("(fun {lean_item} : UInt8 => !{cond_code})");
            if is_closed {
                self.iter_predicates
                    .insert((ScalarTy::U8, pred_lam.clone()));
            }
            let all_code = format!("(({src_code}).all {pred_lam})");
            if rest_code == "true" {
                Some(all_code)
            } else {
                Some(format!("({all_code} && {rest_code})"))
            }
        } else {
            self.uses_list_any = true;
            let pred_lam = format!("(fun {lean_item} : UInt8 => {cond_code})");
            if is_closed {
                self.iter_predicates
                    .insert((ScalarTy::U8, pred_lam.clone()));
                self.iter_predicates
                    .insert((ScalarTy::U8, format!("(fun {lean_item} : UInt8 => !{cond_code})")));
            }
            let any_code = format!("(({src_code}).any {pred_lam})");
            if rest_code == "false" {
                Some(any_code)
            } else {
                Some(format!("({any_code} || {rest_code})"))
            }
        }
    }

    fn translate_let_else(
        &mut self,
        local: &syn::Local,
        scrutinee: &syn::Expr,
        diverge: &syn::Expr,
        rest: &[syn::Stmt],
        expected: &LeanTy,
    ) -> Option<String> {
        if *expected != self.fn_ret_ty || self.in_closure {
            return None;
        }
        let diverge_ret = match diverge {
            syn::Expr::Block(eb) => extract_single_return_from_block(&eb.block)?,
            syn::Expr::Return(r) => r.expr.as_deref()?,
            _ => return None,
        };
        let (pat, explicit_ty) = strip_pat_type_and_parens(&local.pat)?;
        self.with_try_frame(true, |tr| {
            let scrut_ty = explicit_ty.or_else(|| tr.infer_expr_ty(scrutinee))?;
            let (scrut_code, actual_ty) = tr.translate_expr(scrutinee, Some(&scrut_ty))?;
            if actual_ty != scrut_ty {
                return None;
            }
            let scrut_var = tr.fresh_temp("m");
            let rows = vec![
                MatchRow {
                    cols: vec![(scrut_var.clone(), scrut_ty.clone(), Some(pat))],
                    bindings: Vec::new(),
                    body: MatchArmBody::Stmts(rest),
                },
                MatchRow {
                    cols: vec![(scrut_var.clone(), scrut_ty.clone(), None)],
                    bindings: Vec::new(),
                    body: MatchArmBody::Expr(diverge_ret),
                },
            ];
            let compiled = tr.compile_match_matrix(rows, expected)?;
            Some(format!(
                "(let {scrut_var} : {} := {scrut_code}; {compiled})",
                scrut_ty.lean_type()
            ))
        })
    }

    fn translate_tail_stmt(&mut self, stmt: &syn::Stmt, expected: &LeanTy) -> Option<String> {
        let allow_try = *expected == self.fn_ret_ty;
        match stmt {
            syn::Stmt::Expr(syn::Expr::Return(ret), _) => {
                if self.in_closure {
                    return None;
                }
                self.with_try_frame(allow_try, |tr| match ret.expr.as_deref() {
                    Some(expr) => {
                        let fn_ret = tr.fn_ret_ty.clone();
                        let (code, ty) = tr.translate_expr(expr, Some(&fn_ret))?;
                        if &ty != expected {
                            return None;
                        }
                        Some(code)
                    }
                    None => {
                        if tr.fn_ret_ty == LeanTy::Unit && *expected == LeanTy::Unit {
                            Some("Unit.unit".to_owned())
                        } else {
                            None
                        }
                    }
                })
            }
            syn::Stmt::Expr(syn::Expr::If(expr_if), Some(_)) => {
                // `if c { return a; } else { return b; };` at tail
                self.with_try_frame(allow_try, |tr| {
                    let (code, ty) = tr.translate_if(expr_if, Some(expected))?;
                    if &ty != expected {
                        return None;
                    }
                    Some(code)
                })
            }
            syn::Stmt::Expr(expr, None) => self.with_try_frame(allow_try, |tr| {
                let (code, ty) = tr.translate_expr(expr, Some(expected))?;
                if &ty != expected {
                    return None;
                }
                Some(code)
            }),
            syn::Stmt::Expr(expr, Some(_)) if *expected == LeanTy::Unit => {
                self.with_try_frame(allow_try, |tr| {
                    let (_, ty) = tr.translate_expr(expr, Some(&LeanTy::Unit))?;
                    if ty != LeanTy::Unit {
                        return None;
                    }
                    Some("Unit.unit".to_owned())
                })
            }
            _ => None,
        }
    }

    fn translate_expr(
        &mut self,
        expr: &syn::Expr,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        match expr {
            syn::Expr::Paren(p) => self.translate_expr(&p.expr, expected),
            syn::Expr::Group(g) => self.translate_expr(&g.expr, expected),
            syn::Expr::Block(eb) if eb.label.is_none() => {
                let ty = expected
                    .cloned()
                    .or_else(|| self.infer_block_ty_with_extra(&eb.block, &BTreeMap::new()))?;
                let code = self.translate_block(&eb.block, &ty)?;
                Some((code, ty))
            }
            syn::Expr::Return(ret) => {
                if self.in_closure {
                    return None;
                }
                match ret.expr.as_deref() {
                    Some(inner) => {
                        let fn_ret = self.fn_ret_ty.clone();
                        let (code, ty) = self.translate_expr(inner, Some(&fn_ret))?;
                        if let Some(exp) = expected
                            && exp != &ty
                        {
                            return None;
                        }
                        Some((code, ty))
                    }
                    None => {
                        if self.fn_ret_ty != LeanTy::Unit {
                            return None;
                        }
                        if let Some(exp) = expected
                            && *exp != LeanTy::Unit
                        {
                            return None;
                        }
                        Some(("Unit.unit".to_owned(), LeanTy::Unit))
                    }
                }
            }
            syn::Expr::Lit(el) => self.translate_lit(&el.lit, expected),
            syn::Expr::Tuple(et) => self.translate_tuple(et, expected),
            syn::Expr::Field(ef) => self.translate_field(ef, expected),
            syn::Expr::Path(ep) if ep.qself.is_none() => self.translate_path(ep, expected),
            syn::Expr::Call(ec) => self.translate_call(ec, expected),
            syn::Expr::Try(et) => self.translate_try(et, expected),
            syn::Expr::Reference(er) if er.mutability.is_none() => {
                let (code, ty) = self.translate_expr(&er.expr, expected)?;
                if matches!(ty, LeanTy::Scalar(_) | LeanTy::Str | LeanTy::ByteSlice) {
                    Some((code, ty))
                } else {
                    None
                }
            }
            syn::Expr::Unary(u) => self.translate_unary(u, expected),
            syn::Expr::Binary(b) => self.translate_binary(b, expected),
            syn::Expr::Cast(c) => self.translate_cast(c, expected),
            syn::Expr::If(ie) => self.translate_if(ie, expected),
            syn::Expr::Match(em) => self.translate_match(em, expected),
            syn::Expr::Macro(em) => self.translate_macro(em, expected),
            syn::Expr::MethodCall(mc) => self.translate_method_call(mc, expected),
            _ => None,
        }
    }

    fn translate_tuple(
        &mut self,
        et: &syn::ExprTuple,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        if et.elems.is_empty() {
            if let Some(exp) = expected
                && *exp != LeanTy::Unit
            {
                return None;
            }
            return Some(("Unit.unit".to_owned(), LeanTy::Unit));
        }
        if et.elems.len() == 1 {
            return None;
        }
        let exp_elems = match expected {
            Some(LeanTy::Tuple(elems)) if elems.len() == et.elems.len() => Some(elems),
            Some(_) => return None,
            None => None,
        };
        let mut codes = Vec::with_capacity(et.elems.len());
        let mut tys = Vec::with_capacity(et.elems.len());
        for (idx, elem) in et.elems.iter().enumerate() {
            let elem_exp = exp_elems.map(|v| &v[idx]);
            let (code, ty) = self.translate_expr(elem, elem_exp)?;
            codes.push(code);
            tys.push(ty);
        }
        Some((render_right_assoc_tuple_expr(&codes), LeanTy::Tuple(tys)))
    }

    fn translate_field(
        &mut self,
        ef: &syn::ExprField,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        let syn::Member::Unnamed(idx) = &ef.member else {
            return None;
        };
        let field_idx = idx.index as usize;
        let base_ty = self.infer_expr_ty(&ef.base)?;
        let LeanTy::Tuple(elems) = &base_ty else {
            return None;
        };
        let field_ty = elems.get(field_idx)?.clone();
        if let Some(exp) = expected
            && exp != &field_ty
        {
            return None;
        }
        let (base_code, actual_base_ty) = self.translate_expr(&ef.base, Some(&base_ty))?;
        if actual_base_ty != base_ty {
            return None;
        }
        let proj = emit_tuple_proj(&base_code, field_idx, elems.len())?;
        Some((proj, field_ty))
    }

    fn translate_path(
        &self,
        ep: &syn::ExprPath,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        let segs = path_segments(&ep.path);

        // `None` / `Option::None` / `core::option::Option::None` / `std::option::Option::None`
        if is_none_path_segments(&segs) {
            let opt_ty = extract_adt_turbofish_ty(&ep.path)
                .or_else(|| expected.cloned())
                .filter(|t| matches!(t, LeanTy::Option(_)))?;
            if let Some(exp) = expected
                && exp != &opt_ty
            {
                return None;
            }
            return Some((format!("(Option.none : {})", opt_ty.lean_type()), opt_ty));
        }

        // Primitive integer bounds: `u32::MAX`, `i64::MIN`, etc.
        if segs.len() == 2
            && let Some(st) = ScalarTy::from_name(&segs[0])
            && st.is_int()
        {
            let ty = LeanTy::Scalar(st);
            if let Some(exp) = expected
                && exp != &ty
            {
                return None;
            }
            let lit = match segs[1].as_str() {
                "MIN" => st.emit_min_lit()?,
                "MAX" => st.emit_max_lit()?,
                _ => return None,
            };
            return Some((lit, ty));
        }

        // Local variable or parameter lookup, falling back to unambiguous same-file `const`.
        let ident = ep.path.get_ident()?.to_string();
        if let Some(binding) = self.lookup(&ident) {
            if let Some(exp) = expected
                && exp != &binding.ty
            {
                return None;
            }
            return Some((binding.lean_name.clone(), binding.ty.clone()));
        }
        let const_lit = self.lookup_const(&ident)?;
        let (code, ty) = translate_const_literal(const_lit)?;
        if let Some(exp) = expected
            && exp != &ty
        {
            return None;
        }
        Some((code, ty))
    }

    fn translate_call(
        &mut self,
        ec: &syn::ExprCall,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        let syn::Expr::Path(ep) = strip_parens_expr(&ec.func) else {
            return None;
        };
        if ep.qself.is_some() {
            return None;
        }
        let segs = path_segments(&ep.path);
        let turbofish = extract_adt_turbofish_ty(&ep.path);

        if ec.args.len() == 1 {
            if is_some_path_segments(&segs) {
                let expected_opt = turbofish.as_ref().or(expected);
                let inner_exp = match expected_opt {
                    Some(LeanTy::Option(inner)) => Some(inner.as_ref()),
                    Some(_) => return None,
                    None => None,
                };
                let (arg_code, arg_ty) = self.translate_expr(&ec.args[0], inner_exp)?;
                let opt_ty = LeanTy::Option(Box::new(arg_ty));
                if let Some(exp) = expected
                    && exp != &opt_ty
                {
                    return None;
                }
                return Some((format!("(Option.some {arg_code})"), opt_ty));
            }

            if is_ok_path_segments(&segs) {
                let res_ty = turbofish.or_else(|| expected.cloned())?;
                let LeanTy::Result { ok, .. } = &res_ty else {
                    return None;
                };
                if let Some(exp) = expected
                    && exp != &res_ty
                {
                    return None;
                }
                let (arg_code, arg_ty) = self.translate_expr(&ec.args[0], Some(ok))?;
                if &arg_ty != ok.as_ref() {
                    return None;
                }
                return Some((
                    format!("(Except.ok {arg_code} : {})", res_ty.lean_type()),
                    res_ty,
                ));
            }

            if is_err_path_segments(&segs) {
                let res_ty = turbofish.or_else(|| expected.cloned())?;
                let LeanTy::Result { err, .. } = &res_ty else {
                    return None;
                };
                if let Some(exp) = expected
                    && exp != &res_ty
                {
                    return None;
                }
                let (arg_code, arg_ty) = self.translate_expr(&ec.args[0], Some(err))?;
                if &arg_ty != err.as_ref() {
                    return None;
                }
                return Some((
                    format!("(Except.error {arg_code} : {})", res_ty.lean_type()),
                    res_ty,
                ));
            }

            if let Some(dst_st) = parse_int_try_from_path(&segs) {
                let res_ty = LeanTy::Result {
                    ok: Box::new(LeanTy::Scalar(dst_st)),
                    err: Box::new(LeanTy::Unit),
                };
                if let Some(exp) = expected
                    && exp != &res_ty
                {
                    return None;
                }
                let (arg_code, arg_ty) = self.translate_expr(&ec.args[0], None)?;
                let src_st = arg_ty.as_scalar()?;
                if !src_st.is_int() {
                    return None;
                }
                let code = self.emit_int_try_from(&arg_code, src_st, dst_st, &res_ty)?;
                return Some((code, res_ty));
            }
        }

        // Pure same-file helper call (bounded by `MAX_LEAN_HELPER_INLINE_DEPTH`).
        if self.inline_depth < MAX_LEAN_HELPER_INLINE_DEPTH
            && let Some(ident) = ep.path.get_ident()
            && let Some(helper_fn) = self.ctx.helpers.get(&ident.to_string())
            && helper_fn.sig.inputs.len() == ec.args.len()
        {
            let (helper_params, helper_ret) = extract_pure_sig(helper_fn)?;
            if let Some(exp) = expected
                && exp != &helper_ret
            {
                return None;
            }
            let mut arg_codes = Vec::with_capacity(ec.args.len());
            for (arg_expr, (_, param_ty)) in ec.args.iter().zip(&helper_params) {
                let (code, actual_ty) = self.translate_expr(arg_expr, Some(param_ty))?;
                if &actual_ty != param_ty {
                    return None;
                }
                arg_codes.push((code, param_ty.clone()));
            }

            // Translate helper body in an isolated lexical scope stack so it cannot capture
            // caller locals, while sharing temp names and collected iterator predicates.
            let saved_scopes = std::mem::take(&mut self.scopes);
            let saved_ret = std::mem::replace(&mut self.fn_ret_ty, helper_ret.clone());
            let saved_try_frames = std::mem::take(&mut self.try_frames);
            let saved_try_allowed = self.try_allowed;
            let saved_in_closure = self.in_closure;
            let saved_thresh = self.outer_lookup_threshold;
            let saved_hit = self.outer_lookup_hit.get();
            self.scopes = vec![BTreeMap::new()];
            self.try_allowed = false;
            self.in_closure = false;
            self.outer_lookup_threshold = None;
            self.outer_lookup_hit.set(false);
            self.inline_depth += 1;

            let mut param_binds = Vec::with_capacity(helper_params.len());
            for ((pname, pty), (acode, _)) in helper_params.into_iter().zip(arg_codes) {
                let lean_p = self.bind(pname, pty.clone());
                param_binds.push((lean_p, acode, pty));
            }
            let body_res = self.translate_block(&helper_fn.block, &helper_ret);

            self.inline_depth -= 1;
            self.scopes = saved_scopes;
            self.fn_ret_ty = saved_ret;
            self.try_frames = saved_try_frames;
            self.try_allowed = saved_try_allowed;
            self.in_closure = saved_in_closure;
            self.outer_lookup_threshold = saved_thresh;
            self.outer_lookup_hit.set(saved_hit);

            let mut code = body_res?;
            for (lean_p, acode, pty) in param_binds.into_iter().rev() {
                code = format!("(let {lean_p} : {} := {acode}; {code})", pty.lean_type());
            }
            return Some((code, helper_ret));
        }

        None
    }

    fn emit_int_try_from(
        &mut self,
        arg_code: &str,
        src: ScalarTy,
        dst: ScalarTy,
        res_ty: &LeanTy,
    ) -> Option<String> {
        let (src_min, src_max) = src.int_bounds()?;
        let (dst_min, dst_max) = dst.int_bounds()?;
        let v = self.fresh_temp("tf");
        let res_str = res_ty.lean_type();
        let cast_code = ScalarTy::emit_cast(&v, src, dst)?;
        let mut checks = Vec::new();
        if src_min < dst_min {
            let lo = src.emit_int_lit(dst_min)?;
            checks.push(format!("({v} >= {lo})"));
        }
        if src_max > dst_max {
            let hi = src.emit_int_lit(dst_max)?;
            checks.push(format!("({v} <= {hi})"));
        }
        let body = if checks.is_empty() {
            format!("(Except.ok {cast_code} : {res_str})")
        } else {
            format!(
                "(if ({}) then (Except.ok {cast_code} : {res_str}) else (Except.error Unit.unit : {res_str}))",
                checks.join(" && ")
            )
        };
        Some(format!("(let {v} : {} := {arg_code}; {body})", src.lean_name()))
    }

    fn translate_try(
        &mut self,
        et: &syn::ExprTry,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        if !self.try_allowed || self.in_closure {
            return None;
        }
        let scrut_hint = match (&self.fn_ret_ty, expected) {
            (LeanTy::Option(_), Some(exp)) => Some(LeanTy::Option(Box::new(exp.clone()))),
            (LeanTy::Result { err, .. }, Some(exp)) => Some(LeanTy::Result {
                ok: Box::new(exp.clone()),
                err: err.clone(),
            }),
            _ => None,
        };
        let (scrut_code, scrut_ty) = self.translate_expr(&et.expr, scrut_hint.as_ref())?;
        let val_ty = match (&scrut_ty, &self.fn_ret_ty) {
            (LeanTy::Option(inner), LeanTy::Option(_)) => inner.as_ref().clone(),
            (LeanTy::Result { ok, err }, LeanTy::Result { err: fn_err, .. }) if err == fn_err => {
                ok.as_ref().clone()
            }
            _ => return None,
        };
        if let Some(exp) = expected
            && exp != &val_ty
        {
            return None;
        }
        let val_var = self.fresh_temp("try");
        let frame = self.try_frames.last_mut()?;
        frame.push(TryStep {
            val_var: val_var.clone(),
            scrut_code,
            scrut_ty,
        });
        Some((val_var, val_ty))
    }

    fn translate_lit(&self, lit: &syn::Lit, expected: Option<&LeanTy>) -> Option<(String, LeanTy)> {
        match lit {
            syn::Lit::Bool(lb) => {
                let ty = LeanTy::Scalar(ScalarTy::Bool);
                if let Some(exp) = expected
                    && exp != &ty
                {
                    return None;
                }
                let s = if lb.value { "true" } else { "false" };
                Some((s.to_owned(), ty))
            }
            syn::Lit::Char(lc) => {
                let ty = LeanTy::Scalar(ScalarTy::Char);
                if let Some(exp) = expected
                    && exp != &ty
                {
                    return None;
                }
                Some((emit_char_lit(lc.value()), ty))
            }
            syn::Lit::Byte(lb) => {
                let ty = LeanTy::Scalar(ScalarTy::U8);
                if let Some(exp) = expected
                    && exp != &ty
                {
                    return None;
                }
                let val = i128::from(lb.value());
                Some((ScalarTy::U8.emit_int_lit(val)?, ty))
            }
            syn::Lit::Str(ls) => {
                let ty = LeanTy::Str;
                if let Some(exp) = expected
                    && exp != &ty
                {
                    return None;
                }
                Some((emit_bytes_lit(ls.value().as_bytes()), ty))
            }
            syn::Lit::ByteStr(lbs) => {
                let ty = LeanTy::ByteSlice;
                if let Some(exp) = expected
                    && exp != &ty
                {
                    return None;
                }
                Some((emit_bytes_lit(&lbs.value()), ty))
            }
            syn::Lit::Int(li) => {
                let suffix = li.suffix();
                let st = if suffix.is_empty() {
                    expected?.as_scalar()?
                } else {
                    let parsed = ScalarTy::from_name(suffix)?;
                    if let Some(exp) = expected
                        && exp != &LeanTy::Scalar(parsed)
                    {
                        return None;
                    }
                    parsed
                };
                if !st.is_int() {
                    return None;
                }
                let val: i128 = li.base10_parse().ok()?;
                Some((st.emit_int_lit(val)?, LeanTy::Scalar(st)))
            }
            _ => None,
        }
    }

    fn translate_unary(
        &mut self,
        unary: &syn::ExprUnary,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        match unary.op {
            syn::UnOp::Not(_) => {
                let (inner_code, inner_ty) = self.translate_expr(&unary.expr, expected)?;
                if let Some(exp) = expected
                    && exp != &inner_ty
                {
                    return None;
                }
                let st = inner_ty.as_scalar()?;
                if st == ScalarTy::Bool {
                    Some((format!("(!{inner_code})"), inner_ty))
                } else if st.is_int() {
                    Some((format!("(~~~{inner_code})"), inner_ty))
                } else {
                    None
                }
            }
            syn::UnOp::Neg(_) => {
                // Special-case negated integer literals so `-128i8` / `-2147483648i32` /
                // `-9223372036854775808i64` parse cleanly without positive overflow.
                if let syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Int(li),
                    ..
                }) = strip_parens_expr(&unary.expr)
                {
                    let suffix = li.suffix();
                    let st = if suffix.is_empty() {
                        expected?.as_scalar()?
                    } else {
                        let parsed = ScalarTy::from_name(suffix)?;
                        if let Some(exp) = expected
                            && exp != &LeanTy::Scalar(parsed)
                        {
                            return None;
                        }
                        parsed
                    };
                    if !st.is_signed() {
                        return None;
                    }
                    let mag: i128 = li.base10_parse().ok()?;
                    let neg_val = mag.checked_neg()?;
                    return Some((st.emit_int_lit(neg_val)?, LeanTy::Scalar(st)));
                }

                let (inner_code, inner_ty) = self.translate_expr(&unary.expr, expected)?;
                let st = inner_ty.as_scalar()?;
                if !st.is_signed() {
                    return None;
                }
                if let Some(exp) = expected
                    && exp != &inner_ty
                {
                    return None;
                }
                Some((format!("(-{inner_code})"), inner_ty))
            }
            syn::UnOp::Deref(_) => {
                let (inner_code, inner_ty) = self.translate_expr(&unary.expr, expected)?;
                if matches!(
                    inner_ty,
                    LeanTy::Scalar(_) | LeanTy::Str | LeanTy::ByteSlice
                ) {
                    Some((inner_code, inner_ty))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn translate_binary(
        &mut self,
        bin: &syn::ExprBinary,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        let bool_ty = LeanTy::Scalar(ScalarTy::Bool);
        match bin.op {
            syn::BinOp::And(_) | syn::BinOp::Or(_) => {
                if let Some(exp) = expected
                    && exp != &bool_ty
                {
                    return None;
                }
                let (l_code, l_ty) = self.translate_expr(&bin.left, Some(&bool_ty))?;
                // RHS of `&&`/`||` is short-circuiting: forbid `?` inside RHS.
                let (r_code, r_ty) =
                    self.with_try_disabled(|tr| tr.translate_expr(&bin.right, Some(&bool_ty)))?;
                if l_ty != bool_ty || r_ty != bool_ty {
                    return None;
                }
                let op = if matches!(bin.op, syn::BinOp::And(_)) {
                    "&&"
                } else {
                    "||"
                };
                Some((format!("({l_code} {op} {r_code})"), bool_ty))
            }
            syn::BinOp::Eq(_) | syn::BinOp::Ne(_) => {
                if let Some(exp) = expected
                    && exp != &bool_ty
                {
                    return None;
                }
                let operand_ty = self
                    .infer_expr_ty(&bin.left)
                    .or_else(|| self.infer_expr_ty(&bin.right))?;
                let (l_code, l_ty) = self.translate_expr(&bin.left, Some(&operand_ty))?;
                let (r_code, r_ty) = self.translate_expr(&bin.right, Some(&operand_ty))?;
                if l_ty != operand_ty || r_ty != operand_ty {
                    return None;
                }
                let eq_code = self.emit_structural_eq(&operand_ty, &l_code, &r_code)?;
                let rendered = if matches!(bin.op, syn::BinOp::Ne(_)) {
                    format!("(!{eq_code})")
                } else {
                    eq_code
                };
                Some((rendered, bool_ty))
            }
            syn::BinOp::Lt(_) | syn::BinOp::Le(_) | syn::BinOp::Gt(_) | syn::BinOp::Ge(_) => {
                if let Some(exp) = expected
                    && exp != &bool_ty
                {
                    return None;
                }
                let operand_ty = self
                    .infer_expr_ty(&bin.left)
                    .or_else(|| self.infer_expr_ty(&bin.right))?;
                let st = operand_ty.as_scalar()?;
                let (l_code, l_ty) = self.translate_expr(&bin.left, Some(&operand_ty))?;
                let (r_code, r_ty) = self.translate_expr(&bin.right, Some(&operand_ty))?;
                if l_ty != operand_ty || r_ty != operand_ty {
                    return None;
                }
                let rendered = emit_scalar_comparison(bin.op, st, &l_code, &r_code)?;
                Some((rendered, bool_ty))
            }
            syn::BinOp::Shl(_) | syn::BinOp::Shr(_) => {
                let lhs_ty = expected
                    .cloned()
                    .or_else(|| self.infer_expr_ty(&bin.left))?;
                let lhs_st = lhs_ty.as_scalar()?;
                if !lhs_st.is_int() {
                    return None;
                }
                let (l_code, l_ty) = self.translate_expr(&bin.left, Some(&lhs_ty))?;
                if l_ty != lhs_ty {
                    return None;
                }
                // Rust allows shifts by any integer type; Lean requires matching RHS type.
                let rhs_hint = self
                    .infer_expr_ty(&bin.right)
                    .unwrap_or_else(|| lhs_ty.clone());
                let (r_code, r_ty) = self.translate_expr(&bin.right, Some(&rhs_hint))?;
                let r_st = r_ty.as_scalar()?;
                if !r_st.is_int() {
                    return None;
                }
                let rhs_aligned = ScalarTy::emit_cast(&r_code, r_st, lhs_st)?;
                let op = if matches!(bin.op, syn::BinOp::Shl(_)) {
                    "<<<"
                } else {
                    ">>>"
                };
                Some((format!("({l_code} {op} {rhs_aligned})"), lhs_ty))
            }
            syn::BinOp::Add(_)
            | syn::BinOp::Sub(_)
            | syn::BinOp::Mul(_)
            | syn::BinOp::Div(_)
            | syn::BinOp::Rem(_) => {
                let ty = expected
                    .cloned()
                    .or_else(|| self.infer_expr_ty(&bin.left))
                    .or_else(|| self.infer_expr_ty(&bin.right))?;
                let st = ty.as_scalar()?;
                if !st.is_int() {
                    return None;
                }
                let (l_code, l_ty) = self.translate_expr(&bin.left, Some(&ty))?;
                let (r_code, r_ty) = self.translate_expr(&bin.right, Some(&ty))?;
                if l_ty != ty || r_ty != ty {
                    return None;
                }
                let op = match bin.op {
                    syn::BinOp::Add(_) => "+",
                    syn::BinOp::Sub(_) => "-",
                    syn::BinOp::Mul(_) => "*",
                    syn::BinOp::Div(_) => "/",
                    syn::BinOp::Rem(_) => "%",
                    _ => return None,
                };
                Some((format!("({l_code} {op} {r_code})"), ty))
            }
            syn::BinOp::BitAnd(_) | syn::BinOp::BitOr(_) | syn::BinOp::BitXor(_) => {
                let ty = expected
                    .cloned()
                    .or_else(|| self.infer_expr_ty(&bin.left))
                    .or_else(|| self.infer_expr_ty(&bin.right))?;
                let st = ty.as_scalar()?;
                if st == ScalarTy::Char {
                    return None;
                }
                let (l_code, l_ty) = self.translate_expr(&bin.left, Some(&ty))?;
                let (r_code, r_ty) = self.translate_expr(&bin.right, Some(&ty))?;
                if l_ty != ty || r_ty != ty {
                    return None;
                }
                if st == ScalarTy::Bool {
                    let rendered = match bin.op {
                        syn::BinOp::BitAnd(_) => format!("({l_code} && {r_code})"),
                        syn::BinOp::BitOr(_) => format!("({l_code} || {r_code})"),
                        syn::BinOp::BitXor(_) => format!("(xor {l_code} {r_code})"),
                        _ => return None,
                    };
                    Some((rendered, bool_ty))
                } else {
                    let op = match bin.op {
                        syn::BinOp::BitAnd(_) => "&&&",
                        syn::BinOp::BitOr(_) => "|||",
                        syn::BinOp::BitXor(_) => "^^^",
                        _ => return None,
                    };
                    Some((format!("({l_code} {op} {r_code})"), ty))
                }
            }
            _ => None,
        }
    }

    /// Emit structural boolean equality on any `LeanTy` (works without requiring `BEq Except`).
    fn emit_structural_eq(&mut self, ty: &LeanTy, lhs: &str, rhs: &str) -> Option<String> {
        match ty {
            LeanTy::Unit => Some("true".to_owned()),
            LeanTy::Scalar(_) | LeanTy::Str | LeanTy::ByteSlice => {
                Some(format!("({lhs} == {rhs})"))
            }
            LeanTy::Option(inner) => {
                let lv = self.fresh_temp("eqa");
                let rv = self.fresh_temp("eqb");
                let inner_eq = self.emit_structural_eq(inner, &lv, &rv)?;
                Some(format!(
                    "(match {lhs}, {rhs} with | Option.none, Option.none => true | Option.some {lv}, Option.some {rv} => {inner_eq} | _, _ => false)"
                ))
            }
            LeanTy::Result { ok, err } => {
                let lv = self.fresh_temp("eqa");
                let rv = self.fresh_temp("eqb");
                let ok_eq = self.emit_structural_eq(ok, &lv, &rv)?;
                let le = self.fresh_temp("eqea");
                let re = self.fresh_temp("eqeb");
                let err_eq = self.emit_structural_eq(err, &le, &re)?;
                Some(format!(
                    "(match {lhs}, {rhs} with | Except.ok {lv}, Except.ok {rv} => {ok_eq} | Except.error {le}, Except.error {re} => {err_eq} | _, _ => false)"
                ))
            }
            LeanTy::Tuple(elems) => {
                let lv = self.fresh_temp("eql");
                let rv = self.fresh_temp("eqr");
                let arity = elems.len();
                let mut parts = Vec::with_capacity(arity);
                for (idx, elem_ty) in elems.iter().enumerate() {
                    let lp = emit_tuple_proj(&lv, idx, arity)?;
                    let rp = emit_tuple_proj(&rv, idx, arity)?;
                    parts.push(self.emit_structural_eq(elem_ty, &lp, &rp)?);
                }
                let ty_str = ty.lean_type();
                Some(format!(
                    "(let {lv} : {ty_str} := {lhs}; let {rv} : {ty_str} := {rhs}; ({}))",
                    parts.join(" && ")
                ))
            }
        }
    }

    fn translate_cast(
        &mut self,
        cast: &syn::ExprCast,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        let dst_ty = LeanTy::from_syn(&cast.ty)?;
        let dst_st = dst_ty.as_scalar()?;
        if let Some(exp) = expected
            && exp != &dst_ty
        {
            return None;
        }
        let src_hint = self
            .infer_expr_ty(&cast.expr)
            .or_else(|| Some(dst_ty.clone()));
        let (inner_code, src_ty) = self.translate_expr(&cast.expr, src_hint.as_ref())?;
        let src_st = src_ty.as_scalar()?;
        let cast_code = ScalarTy::emit_cast(&inner_code, src_st, dst_st)?;
        Some((cast_code, dst_ty))
    }

    fn translate_if(
        &mut self,
        if_expr: &syn::ExprIf,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        let (_, else_expr) = if_expr.else_branch.as_ref()?;

        // `if let pat = scrut { then } else { els }`
        if let syn::Expr::Let(expr_let) = strip_parens_expr(&if_expr.cond) {
            let scrut_ty = self.infer_expr_ty(&expr_let.expr)?;
            let (scrut_code, actual_ty) = self.translate_expr(&expr_let.expr, Some(&scrut_ty))?;
            if actual_ty != scrut_ty {
                return None;
            }
            let branch_ty = expected
                .cloned()
                .or_else(|| {
                    let mut extra = BTreeMap::new();
                    collect_inferred_pat_bindings(&expr_let.pat, &scrut_ty, &mut extra);
                    self.infer_block_ty_with_extra(&if_expr.then_branch, &extra)
                })
                .or_else(|| self.infer_expr_ty(else_expr))?;
            let scrut_var = self.fresh_temp("m");
            let rows = vec![
                MatchRow {
                    cols: vec![(scrut_var.clone(), scrut_ty.clone(), Some(&expr_let.pat))],
                    bindings: Vec::new(),
                    body: MatchArmBody::Block(&if_expr.then_branch),
                },
                MatchRow {
                    cols: vec![(scrut_var.clone(), scrut_ty.clone(), None)],
                    bindings: Vec::new(),
                    body: MatchArmBody::Expr(else_expr),
                },
            ];
            let compiled = self.compile_match_matrix(rows, &branch_ty)?;
            return Some((
                format!(
                    "(let {scrut_var} : {} := {scrut_code}; {compiled})",
                    scrut_ty.lean_type()
                ),
                branch_ty,
            ));
        }

        let bool_ty = LeanTy::Scalar(ScalarTy::Bool);
        let (cond_code, cond_ty) = self.translate_expr(&if_expr.cond, Some(&bool_ty))?;
        if cond_ty != bool_ty {
            return None;
        }
        let branch_ty = expected
            .cloned()
            .or_else(|| self.infer_block_ty_with_extra(&if_expr.then_branch, &BTreeMap::new()))
            .or_else(|| self.infer_expr_ty(else_expr))?;
        let branch_allow_try = branch_ty == self.fn_ret_ty && self.try_allowed;
        let then_code = self.with_try_frame(branch_allow_try, |tr| {
            tr.translate_block(&if_expr.then_branch, &branch_ty)
        })?;
        let else_code = self.with_try_frame(branch_allow_try, |tr| {
            let (code, else_ty) = tr.translate_expr(else_expr, Some(&branch_ty))?;
            if else_ty != branch_ty {
                return None;
            }
            Some(code)
        })?;
        Some((
            format!("(if {cond_code} then {then_code} else {else_code})"),
            branch_ty,
        ))
    }

    fn translate_match(
        &mut self,
        expr_match: &syn::ExprMatch,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        if expr_match.arms.is_empty() {
            return None;
        }
        let scrut_ty = self.infer_expr_ty(&expr_match.expr)?;
        let (scrut_code, actual_scrut_ty) =
            self.translate_expr(&expr_match.expr, Some(&scrut_ty))?;
        if actual_scrut_ty != scrut_ty {
            return None;
        }
        let arm_ty = expected.cloned().or_else(|| {
            for arm in &expr_match.arms {
                let mut extra = BTreeMap::new();
                collect_inferred_pat_bindings(&arm.pat, &scrut_ty, &mut extra);
                if let Some(ty) = self.infer_expr_ty_with_extra(&arm.body, &extra) {
                    return Some(ty);
                }
            }
            None
        })?;

        let scrut_var = self.fresh_temp("m");
        let mut rows = Vec::with_capacity(expr_match.arms.len());
        for arm in &expr_match.arms {
            if arm.guard.is_some() {
                return None;
            }
            rows.push(MatchRow {
                cols: vec![(scrut_var.clone(), scrut_ty.clone(), Some(&arm.pat))],
                bindings: Vec::new(),
                body: MatchArmBody::Expr(&arm.body),
            });
        }

        let compiled = self.compile_match_matrix(rows, &arm_ty)?;
        Some((
            format!(
                "(let {scrut_var} : {} := {scrut_code}; {compiled})",
                scrut_ty.lean_type()
            ),
            arm_ty,
        ))
    }

    fn translate_macro(
        &mut self,
        em: &syn::ExprMacro,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        let bool_ty = LeanTy::Scalar(ScalarTy::Bool);
        if let Some(exp) = expected
            && exp != &bool_ty
        {
            return None;
        }
        let Ok(ParsedMacroBody::Matches {
            expr: scrutinee,
            pat,
            guard: None,
        }) = parse_known_macro(&em.mac)?
        else {
            return None;
        };
        let scrut_ty = self.infer_expr_ty(&scrutinee)?;
        let (scrut_code, actual_ty) = self.translate_expr(&scrutinee, Some(&scrut_ty))?;
        if actual_ty != scrut_ty {
            return None;
        }
        let true_expr: syn::Expr = syn::parse_str("true").ok()?;
        let false_expr: syn::Expr = syn::parse_str("false").ok()?;
        let scrut_var = self.fresh_temp("m");
        let rows = vec![
            MatchRow {
                cols: vec![(scrut_var.clone(), scrut_ty.clone(), Some(&pat))],
                bindings: Vec::new(),
                body: MatchArmBody::Expr(&true_expr),
            },
            MatchRow {
                cols: vec![(scrut_var.clone(), scrut_ty.clone(), None)],
                bindings: Vec::new(),
                body: MatchArmBody::Expr(&false_expr),
            },
        ];
        let compiled = self.compile_match_matrix(rows, &bool_ty)?;
        Some((
            format!(
                "(let {scrut_var} : {} := {scrut_code}; {compiled})",
                scrut_ty.lean_type()
            ),
            bool_ty,
        ))
    }

    /// Maranget-style recursive pattern-matrix compiler supporting `Option`, `Result`,
    /// nested `Tuple`, `Unit`, `Bool`, `Char`, integer literals, ranges, and or-patterns.
    /// Guarantees exhaustiveness (fails closed with `None` if any branch is uncovered).
    fn compile_match_matrix<'a>(
        &mut self,
        mut rows: Vec<MatchRow<'a>>,
        arm_ty: &LeanTy,
    ) -> Option<String> {
        self.matrix_steps += 1;
        if self.matrix_steps > MAX_MATCH_MATRIX_STEPS || rows.is_empty() {
            return None;
        }

        // Simplify any irrefutable columns (`_`, `()`, non-`None` ident) in row 0.
        let mut refutable_col = None;
        {
            let row0 = &mut rows[0];
            while !row0.cols.is_empty() {
                let pat_opt = row0.cols[0].2.map(strip_pat_parens);
                row0.cols[0].2 = pat_opt;
                match pat_opt {
                    None | Some(syn::Pat::Wild(_)) => {
                        row0.cols.remove(0);
                    }
                    Some(syn::Pat::Tuple(pt)) if pt.elems.is_empty() => {
                        if row0.cols[0].1 != LeanTy::Unit {
                            return None;
                        }
                        row0.cols.remove(0);
                    }
                    Some(syn::Pat::Ident(pi))
                        if pi.by_ref.is_none()
                            && pi.mutability.is_none()
                            && pi.subpat.is_none()
                            && !(matches!(row0.cols[0].1, LeanTy::Option(_))
                                && pi.ident == "None") =>
                    {
                        let (scrut_var, ty, _) = row0.cols.remove(0);
                        row0.bindings.push((pi.ident.to_string(), scrut_var, ty));
                    }
                    _ => {
                        refutable_col = Some(0);
                        break;
                    }
                }
            }
        }

        // Base case: row 0 matched unconditionally!
        let Some(col_idx) = refutable_col else {
            let row0 = rows.into_iter().next()?;
            return self.translate_match_leaf(row0, arm_ty);
        };

        let (col_var, col_ty, _) = rows[0].cols[col_idx].clone();

        // Dispatch on column type.
        match &col_ty {
            LeanTy::Tuple(elem_tys) => {
                let arity = elem_tys.len();
                let expanded = expand_or_rows_on_col(rows, &col_var)?;
                let mut next_rows = Vec::with_capacity(expanded.len());
                for mut row in expanded {
                    if let Some(pos) = row.cols.iter().position(|(v, _, _)| v == &col_var) {
                        let (_, ty, pat_opt) = row.cols.remove(pos);
                        let pat_opt = pat_opt.map(strip_pat_parens);
                        match pat_opt {
                            None | Some(syn::Pat::Wild(_)) => {}
                            Some(syn::Pat::Ident(pi))
                                if pi.by_ref.is_none()
                                    && pi.mutability.is_none()
                                    && pi.subpat.is_none() =>
                            {
                                row.bindings
                                    .push((pi.ident.to_string(), col_var.clone(), ty));
                            }
                            Some(syn::Pat::Tuple(pt)) if pt.elems.len() == arity => {
                                for (i, (sub_pat, sub_ty)) in
                                    pt.elems.iter().zip(elem_tys.iter()).enumerate()
                                {
                                    let proj = emit_tuple_proj(&col_var, i, arity)?;
                                    row.cols
                                        .insert(pos + i, (proj, sub_ty.clone(), Some(sub_pat)));
                                }
                            }
                            _ => return None,
                        }
                    }
                    next_rows.push(row);
                }
                self.compile_match_matrix(next_rows, arm_ty)
            }
            LeanTy::Option(inner_ty) => {
                let expanded = expand_or_rows_on_col(rows, &col_var)?;
                let some_var = self.fresh_temp("v");
                let mut some_rows = Vec::new();
                let mut none_rows = Vec::new();

                for mut row in expanded {
                    let Some(pos) = row.cols.iter().position(|(v, _, _)| v == &col_var) else {
                        some_rows.push(row.clone());
                        none_rows.push(row);
                        continue;
                    };
                    let (_, ty, pat_opt) = row.cols.remove(pos);
                    let pat_opt = pat_opt.map(strip_pat_parens);
                    match pat_opt {
                        None | Some(syn::Pat::Wild(_)) => {
                            some_rows.push(row.clone());
                            none_rows.push(row);
                        }
                        Some(syn::Pat::Ident(pi))
                            if pi.by_ref.is_none()
                                && pi.mutability.is_none()
                                && pi.subpat.is_none() =>
                        {
                            if pi.ident == "None" {
                                none_rows.push(row);
                            } else {
                                row.bindings
                                    .push((pi.ident.to_string(), col_var.clone(), ty));
                                some_rows.push(row.clone());
                                none_rows.push(row);
                            }
                        }
                        Some(syn::Pat::Path(pp))
                            if pp.qself.is_none()
                                && is_none_path_segments(&path_segments(&pp.path)) =>
                        {
                            none_rows.push(row);
                        }
                        Some(syn::Pat::TupleStruct(pts))
                            if pts.qself.is_none()
                                && pts.elems.len() == 1
                                && is_some_path_segments(&path_segments(&pts.path)) =>
                        {
                            row.cols.insert(
                                pos,
                                (
                                    some_var.clone(),
                                    inner_ty.as_ref().clone(),
                                    Some(&pts.elems[0]),
                                ),
                            );
                            some_rows.push(row);
                        }
                        _ => return None,
                    }
                }

                let some_code = self.compile_match_matrix(some_rows, arm_ty)?;
                let none_code = self.compile_match_matrix(none_rows, arm_ty)?;
                Some(format!(
                    "(match {col_var} with | Option.some {some_var} => {some_code} | Option.none => {none_code})"
                ))
            }
            LeanTy::Result { ok, err } => {
                let expanded = expand_or_rows_on_col(rows, &col_var)?;
                let ok_var = self.fresh_temp("v");
                let err_var = self.fresh_temp("e");
                let mut ok_rows = Vec::new();
                let mut err_rows = Vec::new();

                for mut row in expanded {
                    let Some(pos) = row.cols.iter().position(|(v, _, _)| v == &col_var) else {
                        ok_rows.push(row.clone());
                        err_rows.push(row);
                        continue;
                    };
                    let (_, ty, pat_opt) = row.cols.remove(pos);
                    let pat_opt = pat_opt.map(strip_pat_parens);
                    match pat_opt {
                        None | Some(syn::Pat::Wild(_)) => {
                            ok_rows.push(row.clone());
                            err_rows.push(row);
                        }
                        Some(syn::Pat::Ident(pi))
                            if pi.by_ref.is_none()
                                && pi.mutability.is_none()
                                && pi.subpat.is_none() =>
                        {
                            row.bindings
                                .push((pi.ident.to_string(), col_var.clone(), ty));
                            ok_rows.push(row.clone());
                            err_rows.push(row);
                        }
                        Some(syn::Pat::TupleStruct(pts))
                            if pts.qself.is_none() && pts.elems.len() == 1 =>
                        {
                            let segs = path_segments(&pts.path);
                            if is_ok_path_segments(&segs) {
                                row.cols.insert(
                                    pos,
                                    (ok_var.clone(), ok.as_ref().clone(), Some(&pts.elems[0])),
                                );
                                ok_rows.push(row);
                            } else if is_err_path_segments(&segs) {
                                row.cols.insert(
                                    pos,
                                    (err_var.clone(), err.as_ref().clone(), Some(&pts.elems[0])),
                                );
                                err_rows.push(row);
                            } else {
                                return None;
                            }
                        }
                        _ => return None,
                    }
                }

                let ok_code = self.compile_match_matrix(ok_rows, arm_ty)?;
                let err_code = self.compile_match_matrix(err_rows, arm_ty)?;
                Some(format!(
                    "(match {col_var} with | Except.ok {ok_var} => {ok_code} | Except.error {err_var} => {err_code})"
                ))
            }
            LeanTy::Scalar(ScalarTy::Bool) => {
                let expanded = expand_or_rows_on_col(rows, &col_var)?;
                let mut true_rows = Vec::new();
                let mut false_rows = Vec::new();

                for mut row in expanded {
                    let Some(pos) = row.cols.iter().position(|(v, _, _)| v == &col_var) else {
                        true_rows.push(row.clone());
                        false_rows.push(row);
                        continue;
                    };
                    let (_, ty, pat_opt) = row.cols.remove(pos);
                    let pat_opt = pat_opt.map(strip_pat_parens);
                    match pat_opt {
                        None | Some(syn::Pat::Wild(_)) => {
                            true_rows.push(row.clone());
                            false_rows.push(row);
                        }
                        Some(syn::Pat::Ident(pi))
                            if pi.by_ref.is_none()
                                && pi.mutability.is_none()
                                && pi.subpat.is_none() =>
                        {
                            row.bindings
                                .push((pi.ident.to_string(), col_var.clone(), ty));
                            true_rows.push(row.clone());
                            false_rows.push(row);
                        }
                        Some(syn::Pat::Lit(pl)) => match &pl.lit {
                            syn::Lit::Bool(lb) if lb.value => true_rows.push(row),
                            syn::Lit::Bool(lb) if !lb.value => false_rows.push(row),
                            _ => return None,
                        },
                        _ => return None,
                    }
                }

                let true_code = self.compile_match_matrix(true_rows, arm_ty)?;
                let false_code = self.compile_match_matrix(false_rows, arm_ty)?;
                Some(format!("(if {col_var} then {true_code} else {false_code})"))
            }
            LeanTy::Scalar(st) => {
                let pat = rows[0].cols[col_idx].2?;
                let cond = emit_scalar_pat_cond(pat, *st, &col_var)?;
                let mut then_rows = rows.clone();
                then_rows[0].cols.remove(col_idx);
                let else_rows = rows.into_iter().skip(1).collect();
                let then_code = self.compile_match_matrix(then_rows, arm_ty)?;
                let else_code = self.compile_match_matrix(else_rows, arm_ty)?;
                Some(format!("(if {cond} then {then_code} else {else_code})"))
            }
            LeanTy::Str => {
                let pat = rows[0].cols[col_idx].2?;
                let cond = emit_str_pat_cond(pat, &col_var)?;
                let mut then_rows = rows.clone();
                then_rows[0].cols.remove(col_idx);
                let else_rows = rows.into_iter().skip(1).collect();
                let then_code = self.compile_match_matrix(then_rows, arm_ty)?;
                let else_code = self.compile_match_matrix(else_rows, arm_ty)?;
                Some(format!("(if {cond} then {then_code} else {else_code})"))
            }
            LeanTy::ByteSlice | LeanTy::Unit => None,
        }
    }

    fn translate_match_leaf(&mut self, row: MatchRow<'_>, arm_ty: &LeanTy) -> Option<String> {
        let allow_try = *arm_ty == self.fn_ret_ty && self.try_allowed;
        self.push_scope();
        let mut let_binds = Vec::with_capacity(row.bindings.len());
        for (rust_name, expr_code, ty) in row.bindings {
            let lean_name = self.bind(rust_name, ty.clone());
            let_binds.push((lean_name, expr_code, ty));
        }
        let body_res = self.with_try_frame(allow_try, |tr| match row.body {
            MatchArmBody::Expr(expr) => {
                let (code, ty) = tr.translate_expr(expr, Some(arm_ty))?;
                if &ty != arm_ty {
                    return None;
                }
                Some(code)
            }
            MatchArmBody::Block(block) => tr.translate_block(block, arm_ty),
            MatchArmBody::Stmts(stmts) => tr.translate_stmts(stmts, arm_ty),
        });
        self.pop_scope();
        let mut code = body_res?;
        for (lean_name, expr_code, ty) in let_binds.into_iter().rev() {
            code = format!(
                "(let {lean_name} : {} := {expr_code}; {code})",
                ty.lean_type()
            );
        }
        Some(code)
    }

    fn translate_method_call(
        &mut self,
        mc: &syn::ExprMethodCall,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        if mc.turbofish.is_some() {
            return None;
        }
        let method = mc.method.to_string();

        // Range membership: `(lo..=hi).contains(&x)` / `(lo..hi).contains(&x)`
        if method == "contains"
            && mc.args.len() == 1
            && let syn::Expr::Range(er) = strip_parens_expr(&mc.receiver)
        {
            return self.translate_range_contains(er, &mc.args[0], expected);
        }

        // Byte-iterator combinators: `s.bytes().all(|b| ...)` / `s.bytes().any(|b| ...)` /
        // `slice.iter().copied().all(|b| ...)`
        if matches!(method.as_str(), "all" | "any")
            && mc.args.len() == 1
            && let Some((src_expr, src_ty)) =
                self.extract_byte_iter_source_with_extra(&mc.receiver, &BTreeMap::new())
        {
            return self.translate_byte_iter_method(
                src_expr,
                src_ty,
                &method,
                &mc.args[0],
                expected,
            );
        }

        let recv_hint = self
            .infer_expr_ty(&mc.receiver)
            .or_else(|| match method.as_str() {
                "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "wrapping_neg"
                | "saturating_add" | "saturating_sub" | "min" | "max" | "clamp" => {
                    expected.cloned()
                }
                "checked_add" | "checked_sub" => match expected {
                    Some(LeanTy::Option(inner)) => Some(inner.as_ref().clone()),
                    _ => None,
                },
                _ => None,
            })?;
        let (recv_code, recv_ty) = self.translate_expr(&mc.receiver, Some(&recv_hint))?;
        if recv_ty != recv_hint {
            return None;
        }

        let (code, res_ty) = match recv_ty {
            LeanTy::Scalar(st) => {
                self.translate_scalar_method(st, &recv_code, &method, &mc.args)?
            }
            LeanTy::Str | LeanTy::ByteSlice => {
                self.translate_seq_method(recv_ty, &recv_code, &method, &mc.args)?
            }
            LeanTy::Option(inner) => {
                self.translate_option_method(*inner, &recv_code, &method, &mc.args, expected)?
            }
            LeanTy::Result { ok, err } => {
                self.translate_result_method(*ok, *err, &recv_code, &method, &mc.args, expected)?
            }
            LeanTy::Unit | LeanTy::Tuple(_) => return None,
        };

        if let Some(exp) = expected
            && exp != &res_ty
        {
            return None;
        }
        Some((code, res_ty))
    }

    fn translate_range_contains(
        &mut self,
        range: &syn::ExprRange,
        arg: &syn::Expr,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        let bool_ty = LeanTy::Scalar(ScalarTy::Bool);
        if let Some(exp) = expected
            && exp != &bool_ty
        {
            return None;
        }
        let inner_arg = match strip_parens_expr(arg) {
            syn::Expr::Reference(r) if r.mutability.is_none() => &r.expr,
            other => other,
        };
        let elem_ty = self
            .infer_expr_ty(inner_arg)
            .or_else(|| range.start.as_deref().and_then(|e| self.infer_expr_ty(e)))
            .or_else(|| range.end.as_deref().and_then(|e| self.infer_expr_ty(e)))?;
        let st = elem_ty.as_scalar()?;
        if !st.is_int() && st != ScalarTy::Char {
            return None;
        }
        let (arg_code, actual_ty) = self.translate_expr(inner_arg, Some(&elem_ty))?;
        if actual_ty != elem_ty {
            return None;
        }
        let v = self.fresh_temp("r");
        let mut checks = Vec::new();
        if let Some(start) = range.start.as_deref() {
            let (lo_code, lo_ty) = self.translate_expr(start, Some(&elem_ty))?;
            if lo_ty != elem_ty {
                return None;
            }
            checks.push(emit_scalar_comparison(
                syn::BinOp::Ge(Default::default()),
                st,
                &v,
                &lo_code,
            )?);
        }
        if let Some(end) = range.end.as_deref() {
            let (hi_code, hi_ty) = self.translate_expr(end, Some(&elem_ty))?;
            if hi_ty != elem_ty {
                return None;
            }
            let hi_op = match range.limits {
                syn::RangeLimits::Closed(_) => syn::BinOp::Le(Default::default()),
                syn::RangeLimits::HalfOpen(_) => syn::BinOp::Lt(Default::default()),
            };
            checks.push(emit_scalar_comparison(hi_op, st, &v, &hi_code)?);
        }
        let cond = if checks.is_empty() {
            "true".to_owned()
        } else {
            format!("({})", checks.join(" && "))
        };
        Some((
            format!("(let {v} : {} := {arg_code}; {cond})", st.lean_name()),
            bool_ty,
        ))
    }

    fn translate_byte_iter_method(
        &mut self,
        src_expr: &syn::Expr,
        src_ty: LeanTy,
        method: &str,
        closure_expr: &syn::Expr,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        let bool_ty = LeanTy::Scalar(ScalarTy::Bool);
        if let Some(exp) = expected
            && exp != &bool_ty
        {
            return None;
        }
        let (src_code, actual_src_ty) = self.translate_expr(src_expr, Some(&src_ty))?;
        if actual_src_ty != src_ty {
            return None;
        }
        let syn::Expr::Closure(cl) = strip_parens_expr(closure_expr) else {
            return None;
        };
        if cl.asyncness.is_some()
            || cl.constness.is_some()
            || cl.lifetimes.is_some()
            || cl.inputs.len() != 1
        {
            return None;
        }
        if let syn::ReturnType::Type(_, rt) = &cl.output
            && LeanTy::from_syn(rt)? != bool_ty
        {
            return None;
        }
        let (param_pat, explicit_ty) = strip_pat_type_and_parens(&cl.inputs[0])?;
        if let Some(ty) = explicit_ty
            && ty != LeanTy::Scalar(ScalarTy::U8)
        {
            return None;
        }
        let u8_ty = LeanTy::Scalar(ScalarTy::U8);

        let prev_in_closure = self.in_closure;
        let prev_try_allowed = self.try_allowed;
        let prev_thresh = self.outer_lookup_threshold;
        let prev_hit = self.outer_lookup_hit.get();
        self.in_closure = true;
        self.try_allowed = false;
        self.push_scope();
        let lean_param = match strip_pat_parens(param_pat) {
            syn::Pat::Wild(_) => self.fresh_temp("b"),
            syn::Pat::Reference(pr) if pr.mutability.is_none() => {
                let name = simple_immutable_ident_pat(&pr.pat)?;
                self.bind(name, u8_ty)
            }
            other => {
                let name = simple_immutable_ident_pat(other)?;
                self.bind(name, u8_ty)
            }
        };
        self.outer_lookup_threshold = Some(self.scopes.len() - 1);
        self.outer_lookup_hit.set(false);
        let body_res = self.translate_expr(&cl.body, Some(&bool_ty));
        let is_closed = !self.outer_lookup_hit.get();
        self.pop_scope();
        self.in_closure = prev_in_closure;
        self.try_allowed = prev_try_allowed;
        self.outer_lookup_threshold = prev_thresh;
        self.outer_lookup_hit.set(prev_hit || !is_closed);

        let (body_code, body_ty) = body_res?;
        if body_ty != bool_ty {
            return None;
        }
        let pred_lam = format!("(fun {lean_param} : UInt8 => {body_code})");
        if is_closed {
            self.iter_predicates
                .insert((ScalarTy::U8, pred_lam.clone()));
            if method == "any" {
                self.iter_predicates.insert((
                    ScalarTy::U8,
                    format!("(fun {lean_param} : UInt8 => !{body_code})"),
                ));
            }
        }
        if method == "any" {
            self.uses_list_any = true;
        }
        Some((format!("(({src_code}).{method} {pred_lam})"), bool_ty))
    }

    fn translate_seq_method(
        &mut self,
        recv_ty: LeanTy,
        recv_code: &str,
        method: &str,
        args: &syn::punctuated::Punctuated<syn::Expr, syn::Token![,]>,
    ) -> Option<(String, LeanTy)> {
        match (method, args.len()) {
            ("len", 0) => Some((
                format!("(({recv_code}).length.toUInt64)"),
                LeanTy::Scalar(ScalarTy::Usize),
            )),
            ("is_empty", 0) => Some((
                format!("((({recv_code}).length.toUInt64) == (0 : UInt64))"),
                LeanTy::Scalar(ScalarTy::Bool),
            )),
            ("as_bytes", 0) if recv_ty == LeanTy::Str => {
                Some((recv_code.to_owned(), LeanTy::ByteSlice))
            }
            ("strip_prefix", 1) => {
                let (pre_code, pre_ty) = self.translate_expr(&args[0], Some(&recv_ty))?;
                if pre_ty != recv_ty {
                    return None;
                }
                self.needs_strip_prefix = true;
                Some((
                    format!("(__vein_stripPrefix {recv_code} {pre_code})"),
                    LeanTy::Option(Box::new(recv_ty)),
                ))
            }
            ("contains", 1) if recv_ty == LeanTy::ByteSlice => {
                let inner_arg = match strip_parens_expr(&args[0]) {
                    syn::Expr::Reference(r) if r.mutability.is_none() => &r.expr,
                    other => other,
                };
                let u8_ty = LeanTy::Scalar(ScalarTy::U8);
                let (arg_code, arg_ty) = self.translate_expr(inner_arg, Some(&u8_ty))?;
                if arg_ty != u8_ty {
                    return None;
                }
                Some((
                    format!("(({recv_code}).contains {arg_code})"),
                    LeanTy::Scalar(ScalarTy::Bool),
                ))
            }
            _ => None,
        }
    }

    fn translate_scalar_method(
        &mut self,
        st: ScalarTy,
        recv_code: &str,
        method: &str,
        args: &syn::punctuated::Punctuated<syn::Expr, syn::Token![,]>,
    ) -> Option<(String, LeanTy)> {
        let ty = LeanTy::Scalar(st);
        let ty_name = st.lean_name();
        match (method, args.len()) {
            ("wrapping_neg", 0) if st.is_int() => {
                if st.is_signed() {
                    Some((format!("(-{recv_code})"), ty))
                } else {
                    Some((format!("((0 : {ty_name}) - {recv_code})"), ty))
                }
            }
            ("wrapping_add" | "wrapping_sub" | "wrapping_mul", 1) if st.is_int() => {
                let (arg_code, arg_ty) = self.translate_expr(&args[0], Some(&ty))?;
                if arg_ty != ty {
                    return None;
                }
                let op = match method {
                    "wrapping_add" => "+",
                    "wrapping_sub" => "-",
                    "wrapping_mul" => "*",
                    _ => return None,
                };
                Some((format!("({recv_code} {op} {arg_code})"), ty))
            }
            ("min" | "max", 1) => {
                let (arg_code, arg_ty) = self.translate_expr(&args[0], Some(&ty))?;
                if arg_ty != ty {
                    return None;
                }
                let a = self.fresh_temp("a");
                let b = self.fresh_temp("b");
                let op = if method == "min" {
                    syn::BinOp::Le(Default::default())
                } else {
                    syn::BinOp::Ge(Default::default())
                };
                let cmp = emit_scalar_comparison(op, st, &a, &b)?;
                Some((
                    format!(
                        "(let {a} : {ty_name} := {recv_code}; let {b} : {ty_name} := {arg_code}; if {cmp} then {a} else {b})"
                    ),
                    ty,
                ))
            }
            ("clamp", 2) => {
                let (lo_code, lo_ty) = self.translate_expr(&args[0], Some(&ty))?;
                let (hi_code, hi_ty) = self.translate_expr(&args[1], Some(&ty))?;
                if lo_ty != ty || hi_ty != ty {
                    return None;
                }
                let v = self.fresh_temp("v");
                let lo = self.fresh_temp("lo");
                let hi = self.fresh_temp("hi");
                let lt_lo =
                    emit_scalar_comparison(syn::BinOp::Lt(Default::default()), st, &v, &lo)?;
                let gt_hi =
                    emit_scalar_comparison(syn::BinOp::Gt(Default::default()), st, &v, &hi)?;
                Some((
                    format!(
                        "(let {v} : {ty_name} := {recv_code}; let {lo} : {ty_name} := {lo_code}; let {hi} : {ty_name} := {hi_code}; if {lt_lo} then {lo} else if {gt_hi} then {hi} else {v})"
                    ),
                    ty,
                ))
            }
            ("saturating_add", 1) if st.is_int() => {
                let (arg_code, arg_ty) = self.translate_expr(&args[0], Some(&ty))?;
                if arg_ty != ty {
                    return None;
                }
                let a = self.fresh_temp("a");
                let b = self.fresh_temp("b");
                let s = self.fresh_temp("s");
                let max_lit = st.emit_max_lit()?;
                if st.is_signed() {
                    let zero = st.emit_int_lit(0)?;
                    let min_lit = st.emit_min_lit()?;
                    Some((
                        format!(
                            "(let {a} : {ty_name} := {recv_code}; let {b} : {ty_name} := {arg_code}; let {s} : {ty_name} := ({a} + {b}); if (({b} >= {zero}) && ({s} < {a})) then {max_lit} else if (({b} < {zero}) && ({s} > {a})) then {min_lit} else {s})"
                        ),
                        ty,
                    ))
                } else {
                    Some((
                        format!(
                            "(let {a} : {ty_name} := {recv_code}; let {b} : {ty_name} := {arg_code}; let {s} : {ty_name} := ({a} + {b}); if ({s} < {a}) then {max_lit} else {s})"
                        ),
                        ty,
                    ))
                }
            }
            ("saturating_sub", 1) if st.is_int() => {
                let (arg_code, arg_ty) = self.translate_expr(&args[0], Some(&ty))?;
                if arg_ty != ty {
                    return None;
                }
                let a = self.fresh_temp("a");
                let b = self.fresh_temp("b");
                let zero = st.emit_int_lit(0)?;
                if st.is_signed() {
                    let d = self.fresh_temp("d");
                    let min_lit = st.emit_min_lit()?;
                    let max_lit = st.emit_max_lit()?;
                    Some((
                        format!(
                            "(let {a} : {ty_name} := {recv_code}; let {b} : {ty_name} := {arg_code}; let {d} : {ty_name} := ({a} - {b}); if (({b} < {zero}) && ({d} < {a})) then {max_lit} else if (({b} >= {zero}) && ({d} > {a})) then {min_lit} else {d})"
                        ),
                        ty,
                    ))
                } else {
                    Some((
                        format!(
                            "(let {a} : {ty_name} := {recv_code}; let {b} : {ty_name} := {arg_code}; if ({a} < {b}) then {zero} else ({a} - {b}))"
                        ),
                        ty,
                    ))
                }
            }
            ("checked_add", 1) if st.is_int() => {
                let (arg_code, arg_ty) = self.translate_expr(&args[0], Some(&ty))?;
                if arg_ty != ty {
                    return None;
                }
                let opt_ty = LeanTy::Option(Box::new(ty));
                let opt_str = opt_ty.lean_type();
                let a = self.fresh_temp("a");
                let b = self.fresh_temp("b");
                let s = self.fresh_temp("s");
                if st.is_signed() {
                    let zero = st.emit_int_lit(0)?;
                    Some((
                        format!(
                            "(let {a} : {ty_name} := {recv_code}; let {b} : {ty_name} := {arg_code}; let {s} : {ty_name} := ({a} + {b}); if ((({b} >= {zero}) && ({s} < {a})) || (({b} < {zero}) && ({s} > {a}))) then (Option.none : {opt_str}) else (Option.some {s}))"
                        ),
                        opt_ty,
                    ))
                } else {
                    Some((
                        format!(
                            "(let {a} : {ty_name} := {recv_code}; let {b} : {ty_name} := {arg_code}; let {s} : {ty_name} := ({a} + {b}); if ({s} < {a}) then (Option.none : {opt_str}) else (Option.some {s}))"
                        ),
                        opt_ty,
                    ))
                }
            }
            ("checked_sub", 1) if st.is_int() => {
                let (arg_code, arg_ty) = self.translate_expr(&args[0], Some(&ty))?;
                if arg_ty != ty {
                    return None;
                }
                let opt_ty = LeanTy::Option(Box::new(ty));
                let opt_str = opt_ty.lean_type();
                let a = self.fresh_temp("a");
                let b = self.fresh_temp("b");
                if st.is_signed() {
                    let d = self.fresh_temp("d");
                    let zero = st.emit_int_lit(0)?;
                    Some((
                        format!(
                            "(let {a} : {ty_name} := {recv_code}; let {b} : {ty_name} := {arg_code}; let {d} : {ty_name} := ({a} - {b}); if ((({b} < {zero}) && ({d} < {a})) || (({b} >= {zero}) && ({d} > {a}))) then (Option.none : {opt_str}) else (Option.some {d}))"
                        ),
                        opt_ty,
                    ))
                } else {
                    Some((
                        format!(
                            "(let {a} : {ty_name} := {recv_code}; let {b} : {ty_name} := {arg_code}; if ({a} < {b}) then (Option.none : {opt_str}) else (Option.some ({a} - {b})))"
                        ),
                        opt_ty,
                    ))
                }
            }
            (
                "is_ascii_digit"
                | "is_ascii_hexdigit"
                | "is_ascii_uppercase"
                | "is_ascii_lowercase"
                | "is_ascii_alphabetic"
                | "is_ascii_alphanumeric",
                0,
            ) if matches!(st, ScalarTy::U8 | ScalarTy::Char) => {
                let v = self.fresh_temp("ch");
                let expr = emit_ascii_predicate(method, st, &v)?;
                Some((
                    format!("(let {v} : {ty_name} := {recv_code}; {expr})"),
                    LeanTy::Scalar(ScalarTy::Bool),
                ))
            }
            _ => None,
        }
    }

    fn translate_option_method(
        &mut self,
        inner: LeanTy,
        recv_code: &str,
        method: &str,
        args: &syn::punctuated::Punctuated<syn::Expr, syn::Token![,]>,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        let bool_ty = LeanTy::Scalar(ScalarTy::Bool);
        match (method, args.len()) {
            ("is_some", 0) => Some((format!("({recv_code}).isSome"), bool_ty)),
            ("is_none", 0) => Some((format!("({recv_code}).isNone"), bool_ty)),
            ("unwrap_or", 1) => {
                let (def_code, def_ty) = self.translate_expr(&args[0], Some(&inner))?;
                if def_ty != inner {
                    return None;
                }
                let v = self.fresh_temp("v");
                Some((
                    format!(
                        "(match {recv_code} with | Option.some {v} => {v} | Option.none => {def_code})"
                    ),
                    inner,
                ))
            }
            ("unwrap_or_else", 1) => {
                let (def_code, def_ty) = self.translate_zero_arg_closure(&args[0], Some(&inner))?;
                if def_ty != inner {
                    return None;
                }
                let v = self.fresh_temp("v");
                Some((
                    format!(
                        "(match {recv_code} with | Option.some {v} => {v} | Option.none => {def_code})"
                    ),
                    inner,
                ))
            }
            ("ok_or", 1) => {
                let err_hint = match expected {
                    Some(LeanTy::Result { err, .. }) => Some(err.as_ref()),
                    _ => None,
                };
                let (err_code, err_ty) = self.translate_expr(&args[0], err_hint)?;
                let res_ty = LeanTy::Result {
                    ok: Box::new(inner),
                    err: Box::new(err_ty),
                };
                let res_str = res_ty.lean_type();
                let v = self.fresh_temp("v");
                Some((
                    format!(
                        "(match {recv_code} with | Option.some {v} => (Except.ok {v} : {res_str}) | Option.none => (Except.error {err_code} : {res_str}))"
                    ),
                    res_ty,
                ))
            }
            ("ok_or_else", 1) => {
                let err_hint = match expected {
                    Some(LeanTy::Result { err, .. }) => Some(err.as_ref()),
                    _ => None,
                };
                let (err_code, err_ty) = self.translate_zero_arg_closure(&args[0], err_hint)?;
                let res_ty = LeanTy::Result {
                    ok: Box::new(inner),
                    err: Box::new(err_ty),
                };
                let res_str = res_ty.lean_type();
                let v = self.fresh_temp("v");
                Some((
                    format!(
                        "(match {recv_code} with | Option.some {v} => (Except.ok {v} : {res_str}) | Option.none => (Except.error {err_code} : {res_str}))"
                    ),
                    res_ty,
                ))
            }
            ("is_some_and" | "is_none_or", 1) => {
                let v = self.fresh_temp("v");
                let (pred_code, pred_ty) =
                    self.translate_one_arg_closure(&args[0], &v, &inner, Some(&bool_ty))?;
                if pred_ty != bool_ty {
                    return None;
                }
                let none_val = if method == "is_some_and" {
                    "false"
                } else {
                    "true"
                };
                Some((
                    format!(
                        "(match {recv_code} with | Option.some {v} => {pred_code} | Option.none => {none_val})"
                    ),
                    bool_ty,
                ))
            }
            ("map", 1) => {
                let out_hint = match expected {
                    Some(LeanTy::Option(out)) => Some(out.as_ref()),
                    _ => None,
                };
                let v = self.fresh_temp("v");
                let (body_code, out_ty) =
                    self.translate_one_arg_closure(&args[0], &v, &inner, out_hint)?;
                let res_ty = LeanTy::Option(Box::new(out_ty));
                let res_str = res_ty.lean_type();
                Some((
                    format!(
                        "(match {recv_code} with | Option.some {v} => (Option.some {body_code}) | Option.none => (Option.none : {res_str}))"
                    ),
                    res_ty,
                ))
            }
            ("map_or", 2) => {
                let (def_code, def_ty) = self.translate_expr(&args[0], expected)?;
                let v = self.fresh_temp("v");
                let (body_code, body_ty) =
                    self.translate_one_arg_closure(&args[1], &v, &inner, Some(&def_ty))?;
                if body_ty != def_ty {
                    return None;
                }
                Some((
                    format!(
                        "(match {recv_code} with | Option.some {v} => {body_code} | Option.none => {def_code})"
                    ),
                    def_ty,
                ))
            }
            ("and_then", 1) => {
                let v = self.fresh_temp("v");
                let (body_code, res_ty) =
                    self.translate_one_arg_closure(&args[0], &v, &inner, expected)?;
                if !matches!(res_ty, LeanTy::Option(_)) {
                    return None;
                }
                let res_str = res_ty.lean_type();
                Some((
                    format!(
                        "(match {recv_code} with | Option.some {v} => {body_code} | Option.none => (Option.none : {res_str}))"
                    ),
                    res_ty,
                ))
            }
            _ => None,
        }
    }

    fn translate_result_method(
        &mut self,
        ok: LeanTy,
        err: LeanTy,
        recv_code: &str,
        method: &str,
        args: &syn::punctuated::Punctuated<syn::Expr, syn::Token![,]>,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        let bool_ty = LeanTy::Scalar(ScalarTy::Bool);
        match (method, args.len()) {
            ("is_ok", 0) => Some((
                format!("(match {recv_code} with | Except.ok _ => true | Except.error _ => false)"),
                bool_ty,
            )),
            ("is_err", 0) => Some((
                format!("(match {recv_code} with | Except.ok _ => false | Except.error _ => true)"),
                bool_ty,
            )),
            ("unwrap_or", 1) => {
                let (def_code, def_ty) = self.translate_expr(&args[0], Some(&ok))?;
                if def_ty != ok {
                    return None;
                }
                let v = self.fresh_temp("v");
                Some((
                    format!(
                        "(match {recv_code} with | Except.ok {v} => {v} | Except.error _ => {def_code})"
                    ),
                    ok,
                ))
            }
            ("unwrap_or_else", 1) => {
                let ev = self.fresh_temp("e");
                let (def_code, def_ty) =
                    self.translate_one_arg_closure(&args[0], &ev, &err, Some(&ok))?;
                if def_ty != ok {
                    return None;
                }
                let v = self.fresh_temp("v");
                Some((
                    format!(
                        "(match {recv_code} with | Except.ok {v} => {v} | Except.error {ev} => {def_code})"
                    ),
                    ok,
                ))
            }
            ("ok", 0) => {
                let opt_ty = LeanTy::Option(Box::new(ok));
                let opt_str = opt_ty.lean_type();
                let v = self.fresh_temp("v");
                Some((
                    format!(
                        "(match {recv_code} with | Except.ok {v} => (Option.some {v}) | Except.error _ => (Option.none : {opt_str}))"
                    ),
                    opt_ty,
                ))
            }
            ("err", 0) => {
                let opt_ty = LeanTy::Option(Box::new(err));
                let opt_str = opt_ty.lean_type();
                let ev = self.fresh_temp("e");
                Some((
                    format!(
                        "(match {recv_code} with | Except.ok _ => (Option.none : {opt_str}) | Except.error {ev} => (Option.some {ev}))"
                    ),
                    opt_ty,
                ))
            }
            ("is_ok_and", 1) => {
                let v = self.fresh_temp("v");
                let (pred_code, pred_ty) =
                    self.translate_one_arg_closure(&args[0], &v, &ok, Some(&bool_ty))?;
                if pred_ty != bool_ty {
                    return None;
                }
                Some((
                    format!(
                        "(match {recv_code} with | Except.ok {v} => {pred_code} | Except.error _ => false)"
                    ),
                    bool_ty,
                ))
            }
            ("is_err_and", 1) => {
                let ev = self.fresh_temp("e");
                let (pred_code, pred_ty) =
                    self.translate_one_arg_closure(&args[0], &ev, &err, Some(&bool_ty))?;
                if pred_ty != bool_ty {
                    return None;
                }
                Some((
                    format!(
                        "(match {recv_code} with | Except.ok _ => false | Except.error {ev} => {pred_code})"
                    ),
                    bool_ty,
                ))
            }
            ("map", 1) => {
                let out_hint = match expected {
                    Some(LeanTy::Result { ok: out_ok, .. }) => Some(out_ok.as_ref()),
                    _ => None,
                };
                let v = self.fresh_temp("v");
                let ev = self.fresh_temp("e");
                let (body_code, out_ok) =
                    self.translate_one_arg_closure(&args[0], &v, &ok, out_hint)?;
                let res_ty = LeanTy::Result {
                    ok: Box::new(out_ok),
                    err: Box::new(err),
                };
                let res_str = res_ty.lean_type();
                Some((
                    format!(
                        "(match {recv_code} with | Except.ok {v} => (Except.ok {body_code} : {res_str}) | Except.error {ev} => (Except.error {ev} : {res_str}))"
                    ),
                    res_ty,
                ))
            }
            ("map_err", 1) => {
                let out_hint = match expected {
                    Some(LeanTy::Result { err: out_err, .. }) => Some(out_err.as_ref()),
                    _ => None,
                };
                let v = self.fresh_temp("v");
                let ev = self.fresh_temp("e");
                let (body_code, out_err) =
                    self.translate_one_arg_closure(&args[0], &ev, &err, out_hint)?;
                let res_ty = LeanTy::Result {
                    ok: Box::new(ok),
                    err: Box::new(out_err),
                };
                let res_str = res_ty.lean_type();
                Some((
                    format!(
                        "(match {recv_code} with | Except.ok {v} => (Except.ok {v} : {res_str}) | Except.error {ev} => (Except.error {body_code} : {res_str}))"
                    ),
                    res_ty,
                ))
            }
            ("map_or", 2) => {
                let (def_code, def_ty) = self.translate_expr(&args[0], expected)?;
                let v = self.fresh_temp("v");
                let (body_code, body_ty) =
                    self.translate_one_arg_closure(&args[1], &v, &ok, Some(&def_ty))?;
                if body_ty != def_ty {
                    return None;
                }
                Some((
                    format!(
                        "(match {recv_code} with | Except.ok {v} => {body_code} | Except.error _ => {def_code})"
                    ),
                    def_ty,
                ))
            }
            ("and_then", 1) => {
                let v = self.fresh_temp("v");
                let ev = self.fresh_temp("e");
                let (body_code, res_ty) =
                    self.translate_one_arg_closure(&args[0], &v, &ok, expected)?;
                let LeanTy::Result { err: out_err, .. } = &res_ty else {
                    return None;
                };
                if out_err.as_ref() != &err {
                    return None;
                }
                let res_str = res_ty.lean_type();
                Some((
                    format!(
                        "(match {recv_code} with | Except.ok {v} => {body_code} | Except.error {ev} => (Except.error {ev} : {res_str}))"
                    ),
                    res_ty,
                ))
            }
            _ => None,
        }
    }

    fn translate_zero_arg_closure(
        &mut self,
        expr: &syn::Expr,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        let syn::Expr::Closure(cl) = strip_parens_expr(expr) else {
            return None;
        };
        if cl.asyncness.is_some()
            || cl.constness.is_some()
            || cl.lifetimes.is_some()
            || !cl.inputs.is_empty()
        {
            return None;
        }
        let body_exp = match &cl.output {
            syn::ReturnType::Default => expected.cloned(),
            syn::ReturnType::Type(_, rt) => {
                let explicit = LeanTy::from_syn(rt)?;
                if let Some(exp) = expected
                    && exp != &explicit
                {
                    return None;
                }
                Some(explicit)
            }
        };
        let prev_in_closure = self.in_closure;
        let prev_try_allowed = self.try_allowed;
        self.in_closure = true;
        self.try_allowed = false;
        let res = self.translate_expr(&cl.body, body_exp.as_ref());
        self.in_closure = prev_in_closure;
        self.try_allowed = prev_try_allowed;
        res
    }

    fn translate_one_arg_closure(
        &mut self,
        expr: &syn::Expr,
        arg_var: &str,
        arg_ty: &LeanTy,
        expected: Option<&LeanTy>,
    ) -> Option<(String, LeanTy)> {
        let syn::Expr::Closure(cl) = strip_parens_expr(expr) else {
            return None;
        };
        if cl.asyncness.is_some()
            || cl.constness.is_some()
            || cl.lifetimes.is_some()
            || cl.inputs.len() != 1
        {
            return None;
        }
        let body_exp = match &cl.output {
            syn::ReturnType::Default => expected.cloned(),
            syn::ReturnType::Type(_, rt) => {
                let explicit = LeanTy::from_syn(rt)?;
                if let Some(exp) = expected
                    && exp != &explicit
                {
                    return None;
                }
                Some(explicit)
            }
        };
        let prev_in_closure = self.in_closure;
        let prev_try_allowed = self.try_allowed;
        self.in_closure = true;
        self.try_allowed = false;
        self.push_scope();
        let mut let_binds = Vec::new();
        let bind_ok = self.bind_irrefutable_pat(&cl.inputs[0], arg_var, arg_ty, &mut let_binds);
        let res = if bind_ok.is_some() {
            self.translate_expr(&cl.body, body_exp.as_ref())
        } else {
            None
        };
        self.pop_scope();
        self.in_closure = prev_in_closure;
        self.try_allowed = prev_try_allowed;
        let (mut body_code, body_ty) = res?;
        for (lvar, expr_code, bty) in let_binds.into_iter().rev() {
            body_code = format!(
                "(let {lvar} : {} := {expr_code}; {body_code})",
                bty.lean_type()
            );
        }
        Some((body_code, body_ty))
    }
}

// ---------------------------------------------------------------------------
// Pattern helpers
// ---------------------------------------------------------------------------

fn strip_pat_parens(mut pat: &syn::Pat) -> &syn::Pat {
    while let syn::Pat::Paren(pp) = pat {
        pat = &pp.pat;
    }
    pat
}

fn collect_inferred_pat_bindings(pat: &syn::Pat, ty: &LeanTy, out: &mut BTreeMap<String, LeanTy>) {
    match strip_pat_parens(pat) {
        syn::Pat::Type(pt) => {
            let inner_ty = LeanTy::from_syn(&pt.ty).unwrap_or_else(|| ty.clone());
            collect_inferred_pat_bindings(&pt.pat, &inner_ty, out);
        }
        syn::Pat::Ident(pi)
            if pi.by_ref.is_none() && pi.mutability.is_none() && pi.subpat.is_none() =>
        {
            let name = pi.ident.to_string();
            if !(matches!(ty, LeanTy::Option(_)) && name == "None") {
                out.insert(name, ty.clone());
            }
        }
        syn::Pat::Tuple(pt) => {
            if let LeanTy::Tuple(elems) = ty
                && pt.elems.len() == elems.len()
            {
                for (sub_pat, sub_ty) in pt.elems.iter().zip(elems.iter()) {
                    collect_inferred_pat_bindings(sub_pat, sub_ty, out);
                }
            }
        }
        syn::Pat::TupleStruct(pts) if pts.qself.is_none() && pts.elems.len() == 1 => {
            let segs = path_segments(&pts.path);
            match ty {
                LeanTy::Option(inner) if is_some_path_segments(&segs) => {
                    collect_inferred_pat_bindings(&pts.elems[0], inner, out);
                }
                LeanTy::Result { ok, .. } if is_ok_path_segments(&segs) => {
                    collect_inferred_pat_bindings(&pts.elems[0], ok, out);
                }
                LeanTy::Result { err, .. } if is_err_path_segments(&segs) => {
                    collect_inferred_pat_bindings(&pts.elems[0], err, out);
                }
                _ => {}
            }
        }
        syn::Pat::Or(po) => {
            if let Some(first) = po.cases.first() {
                collect_inferred_pat_bindings(first, ty, out);
            }
        }
        _ => {}
    }
}

fn expand_or_rows_on_col<'a>(rows: Vec<MatchRow<'a>>, col_var: &str) -> Option<Vec<MatchRow<'a>>> {
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        if let Some(pos) = row.cols.iter().position(|(v, _, _)| v == col_var)
            && let Some(pat) = row.cols[pos].2
            && let syn::Pat::Or(po) = strip_pat_parens(pat)
        {
            if po.cases.is_empty() {
                return None;
            }
            for case in &po.cases {
                let mut cloned = row.clone();
                cloned.cols[pos].2 = Some(case);
                out.push(cloned);
            }
            continue;
        }
        out.push(row);
    }
    Some(out)
}

fn emit_scalar_pat_cond(pat: &syn::Pat, scrut_ty: ScalarTy, scrut_var: &str) -> Option<String> {
    match strip_pat_parens(pat) {
        syn::Pat::Lit(pl) => {
            let lit_code = match (&pl.lit, scrut_ty) {
                (syn::Lit::Bool(lb), ScalarTy::Bool) => {
                    if lb.value { "true" } else { "false" }.to_owned()
                }
                (syn::Lit::Char(lc), ScalarTy::Char) => emit_char_lit(lc.value()),
                (syn::Lit::Byte(lb), ScalarTy::U8) => {
                    ScalarTy::U8.emit_int_lit(i128::from(lb.value()))?
                }
                (syn::Lit::Int(li), ty) if ty.is_int() => {
                    let suffix = li.suffix();
                    if !suffix.is_empty() && ScalarTy::from_name(suffix) != Some(ty) {
                        return None;
                    }
                    let val: i128 = li.base10_parse().ok()?;
                    ty.emit_int_lit(val)?
                }
                _ => return None,
            };
            Some(format!("({scrut_var} == {lit_code})"))
        }
        syn::Pat::Range(pr) => {
            let start = pr.start.as_deref()?;
            let end = pr.end.as_deref()?;
            let lo = eval_const_scalar_pat_expr(start, scrut_ty)?;
            let hi = eval_const_scalar_pat_expr(end, scrut_ty)?;
            let hi_op = match pr.limits {
                syn::RangeLimits::Closed(_) => "<=",
                syn::RangeLimits::HalfOpen(_) => "<",
            };
            Some(format!(
                "(({scrut_var} >= {lo}) && ({scrut_var} {hi_op} {hi}))"
            ))
        }
        syn::Pat::Or(po) => {
            if po.cases.is_empty() {
                return None;
            }
            let mut conds = Vec::with_capacity(po.cases.len());
            for case in &po.cases {
                conds.push(emit_scalar_pat_cond(case, scrut_ty, scrut_var)?);
            }
            Some(format!("({})", conds.join(" || ")))
        }
        _ => None,
    }
}

fn eval_const_scalar_pat_expr(expr: &syn::Expr, ty: ScalarTy) -> Option<String> {
    match strip_parens_expr(expr) {
        syn::Expr::Lit(el) => match (&el.lit, ty) {
            (syn::Lit::Char(lc), ScalarTy::Char) => Some(emit_char_lit(lc.value())),
            (syn::Lit::Byte(lb), ScalarTy::U8) => ScalarTy::U8.emit_int_lit(i128::from(lb.value())),
            (syn::Lit::Int(li), ty) if ty.is_int() => {
                let suffix = li.suffix();
                if !suffix.is_empty() && ScalarTy::from_name(suffix) != Some(ty) {
                    return None;
                }
                let val: i128 = li.base10_parse().ok()?;
                ty.emit_int_lit(val)
            }
            _ => None,
        },
        syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) && ty.is_signed() => {
            let syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Int(li),
                ..
            }) = strip_parens_expr(&u.expr)
            else {
                return None;
            };
            let suffix = li.suffix();
            if !suffix.is_empty() && ScalarTy::from_name(suffix) != Some(ty) {
                return None;
            }
            let mag: i128 = li.base10_parse().ok()?;
            ty.emit_int_lit(mag.checked_neg()?)
        }
        _ => None,
    }
}

/// Emit a Lean 4 scalar comparison returning `Bool` in the exact `bv_decide`-native fragment.
///
/// Key Lean 4.36.0 `bv_decide` invariants:
/// - `!=` is emitted as `!(lhs == rhs)` because `bv_decide` abstracts `bne` on `Int*`/`UInt*`.
/// - `Bool` ordering (`<`, `<=`, `>`, `>=`) is lowered directly to propositional connectives
///   (`false < true`) because `bv_decide` abstracts `decide (a < b)` on `Bool`.
fn emit_scalar_comparison(op: syn::BinOp, ty: ScalarTy, lhs: &str, rhs: &str) -> Option<String> {
    if ty == ScalarTy::Bool {
        return Some(match op {
            syn::BinOp::Eq(_) => format!("({lhs} == {rhs})"),
            syn::BinOp::Ne(_) => format!("(!({lhs} == {rhs}))"),
            syn::BinOp::Lt(_) => format!("((!{lhs}) && {rhs})"),
            syn::BinOp::Le(_) => format!("((!{lhs}) || {rhs})"),
            syn::BinOp::Gt(_) => format!("({lhs} && (!{rhs}))"),
            syn::BinOp::Ge(_) => format!("({lhs} || (!{rhs}))"),
            _ => return None,
        });
    }
    Some(match op {
        syn::BinOp::Eq(_) => format!("({lhs} == {rhs})"),
        syn::BinOp::Ne(_) => format!("(!({lhs} == {rhs}))"),
        syn::BinOp::Lt(_) => format!("({lhs} < {rhs})"),
        syn::BinOp::Le(_) => format!("({lhs} <= {rhs})"),
        syn::BinOp::Gt(_) => format!("({lhs} > {rhs})"),
        syn::BinOp::Ge(_) => format!("({lhs} >= {rhs})"),
        _ => return None,
    })
}

fn parse_int_try_from_path(segs: &[String]) -> Option<ScalarTy> {
    if segs.len() == 2 && segs[1] == "try_from" {
        let st = ScalarTy::from_name(&segs[0])?;
        if st.is_int() {
            return Some(st);
        }
    }
    None
}

fn emit_str_pat_cond(pat: &syn::Pat, scrut_var: &str) -> Option<String> {
    match strip_pat_parens(pat) {
        syn::Pat::Lit(pl) => match &pl.lit {
            syn::Lit::Str(ls) => {
                let lit_code = emit_bytes_lit(ls.value().as_bytes());
                Some(format!("({scrut_var} == {lit_code})"))
            }
            _ => None,
        },
        syn::Pat::Or(po) => {
            if po.cases.is_empty() {
                return None;
            }
            let mut conds = Vec::with_capacity(po.cases.len());
            for case in &po.cases {
                conds.push(emit_str_pat_cond(case, scrut_var)?);
            }
            Some(format!("({})", conds.join(" || ")))
        }
        _ => None,
    }
}

fn emit_ascii_predicate(method: &str, st: ScalarTy, var: &str) -> Option<String> {
    let (val, ty_name) = match st {
        ScalarTy::U8 => (var.to_owned(), "UInt8"),
        ScalarTy::Char => (format!("({var}).val"), "UInt32"),
        _ => return None,
    };
    let in_range = |lo: u8, hi: u8| -> String {
        format!("(({val} >= ({lo} : {ty_name})) && ({val} <= ({hi} : {ty_name})))")
    };
    Some(match method {
        "is_ascii_digit" => in_range(b'0', b'9'),
        "is_ascii_uppercase" => in_range(b'A', b'Z'),
        "is_ascii_lowercase" => in_range(b'a', b'z'),
        "is_ascii_alphabetic" => format!("({} || {})", in_range(b'A', b'Z'), in_range(b'a', b'z')),
        "is_ascii_alphanumeric" => format!(
            "({} || {} || {})",
            in_range(b'0', b'9'),
            in_range(b'A', b'Z'),
            in_range(b'a', b'z')
        ),
        "is_ascii_hexdigit" => format!(
            "({} || {} || {})",
            in_range(b'0', b'9'),
            in_range(b'A', b'F'),
            in_range(b'a', b'f')
        ),
        _ => return None,
    })
}

fn is_ident_expr(expr: &syn::Expr, name: &str) -> bool {
    matches!(
        strip_parens_expr(expr),
        syn::Expr::Path(ep) if ep.qself.is_none() && ep.path.is_ident(name)
    )
}

// ---------------------------------------------------------------------------
// Smart ADT & Sequence Proof Tactic Generator
// ---------------------------------------------------------------------------

struct ProofScriptContext<'a> {
    params: &'a [(String, LeanTy)],
    ret_ty: &'a LeanTy,
    uses_list_any: bool,
    left_iter_preds: &'a BTreeSet<(ScalarTy, String)>,
    right_iter_preds: &'a BTreeSet<(ScalarTy, String)>,
}

/// Build an `rcases` pattern for `ty`, destructuring `Unit`, `Tuple`, `Option`, `Result`,
/// and `Bool` up to `MAX_CASE_SPLIT_BRANCHES` total leaf goals. Returns `(pattern, did_split)`.
fn build_rcases_pattern(
    ty: &LeanTy,
    stem: &str,
    branches: &mut usize,
    counter: &mut usize,
) -> (String, bool) {
    match ty {
        LeanTy::Unit => ("⟨⟩".to_owned(), true),
        LeanTy::Scalar(ScalarTy::Bool) => {
            if *branches * 2 <= MAX_CASE_SPLIT_BRANCHES {
                *branches *= 2;
                ("(_ | _)".to_owned(), true)
            } else {
                let id = *counter;
                *counter += 1;
                (format!("{stem}_{id}"), false)
            }
        }
        LeanTy::Scalar(_) | LeanTy::Str | LeanTy::ByteSlice => {
            let id = *counter;
            *counter += 1;
            (format!("{stem}_{id}"), false)
        }
        LeanTy::Tuple(elems) => {
            let pat = build_tuple_rcases_pattern(elems, stem, branches, counter);
            (pat, true)
        }
        LeanTy::Option(inner) => {
            if *branches * 2 <= MAX_CASE_SPLIT_BRANCHES {
                *branches *= 2;
                let (inner_pat, _) = build_rcases_pattern(inner, stem, branches, counter);
                (format!("(_ | {inner_pat})"), true)
            } else {
                let id = *counter;
                *counter += 1;
                (format!("{stem}_{id}"), false)
            }
        }
        LeanTy::Result { ok, err } => {
            if *branches * 2 <= MAX_CASE_SPLIT_BRANCHES {
                *branches *= 2;
                let (err_pat, _) = build_rcases_pattern(err, stem, branches, counter);
                let (ok_pat, _) = build_rcases_pattern(ok, stem, branches, counter);
                (format!("({err_pat} | {ok_pat})"), true)
            } else {
                let id = *counter;
                *counter += 1;
                (format!("{stem}_{id}"), false)
            }
        }
    }
}

fn build_tuple_rcases_pattern(
    elems: &[LeanTy],
    stem: &str,
    branches: &mut usize,
    counter: &mut usize,
) -> String {
    match elems {
        [] => "⟨⟩".to_owned(),
        [single] => build_rcases_pattern(single, stem, branches, counter).0,
        [head, tail @ ..] => {
            let (head_pat, _) = build_rcases_pattern(head, stem, branches, counter);
            let tail_pat = build_tuple_rcases_pattern(tail, stem, branches, counter);
            format!("⟨{head_pat}, {tail_pat}⟩")
        }
    }
}

fn emit_proof_tactic_script(body: &mut String, script_ctx: &ProofScriptContext<'_>) {
    let _ = writeln!(body, "  unfold __vein_left __vein_right");

    let mut branches = 1usize;
    let mut split_commands = Vec::new();
    for (idx, (_, ty)) in script_ctx.params.iter().enumerate() {
        let arg_name = format!("arg_{idx}");
        let mut counter = 0usize;
        let (pat, did_split) = build_rcases_pattern(ty, &arg_name, &mut branches, &mut counter);
        if did_split {
            if split_commands.is_empty() {
                split_commands.push(format!("  rcases {arg_name} with {pat}"));
            } else {
                split_commands.push(format!("  all_goals rcases {arg_name} with {pat}"));
            }
        }
    }

    for cmd in &split_commands {
        let _ = writeln!(body, "{cmd}");
    }

    let has_seq = script_ctx.params.iter().any(|(_, t)| t.contains_seq())
        || script_ctx.ret_ty.contains_seq()
        || script_ctx.uses_list_any
        || !script_ctx.left_iter_preds.is_empty()
        || !script_ctx.right_iter_preds.is_empty();

    if has_seq {
        if script_ctx.uses_list_any {
            let _ = writeln!(
                body,
                "  all_goals try simp only [List.any_eq_not_all_not, Bool.not_not]"
            );
        }
        // Bridge any non-syntactically-identical closed iterator predicates via `funext` + `bv_decide`.
        let mut emitted_bridges = 0usize;
        for (l_ty, l_pred) in script_ctx.left_iter_preds {
            for (r_ty, r_pred) in script_ctx.right_iter_preds {
                if l_ty == r_ty && l_pred != r_pred && emitted_bridges < 16 {
                    emitted_bridges += 1;
                    let _ = writeln!(
                        body,
                        "  all_goals try rw [show {l_pred} = {r_pred} by funext __vein_x; first | bv_decide (config := {{ acNf := true }}) | bv_decide | grind]"
                    );
                }
            }
        }
        let leaf_first = "first | with_reducible rfl | rfl | bv_decide (config := { acNf := true }) | bv_decide | ac_rfl | grind | decide | omega | simp";
        let _ = writeln!(body, "  all_goals");
        let _ = writeln!(body, "    first");
        let _ = writeln!(body, "    | with_reducible rfl");
        let _ = writeln!(body, "    | rfl");
        let _ = writeln!(body, "    | bv_decide (config := {{ acNf := true }})");
        let _ = writeln!(body, "    | bv_decide");
        let _ = writeln!(body, "    | ac_rfl");
        let _ = writeln!(body, "    | grind");
        let _ = writeln!(body, "    | decide");
        let _ = writeln!(body, "    | omega");
        let _ = writeln!(body, "    | simp");
        let _ = writeln!(
            body,
            "    | (try dsimp only; repeat split; all_goals first | {leaf_first} | (exfalso; first | bv_decide (config := {{ acNf := true }}) | bv_decide | grind | omega))"
        );
        return;
    }

    let needs_adt_discharge = !split_commands.is_empty() || script_ctx.ret_ty.is_adt();

    if !needs_adt_discharge {
        let _ = writeln!(body, "  first");
        let _ = writeln!(body, "  | with_reducible rfl");
        let _ = writeln!(body, "  | bv_decide (config := {{ acNf := true }})");
        let _ = writeln!(body, "  | bv_decide");
        let _ = writeln!(body, "  | rfl");
        let _ = writeln!(body, "  | ac_rfl");
        let _ = writeln!(body, "  | grind");
        let _ = writeln!(body, "  | decide");
        let _ = writeln!(body, "  | omega");
        let _ = writeln!(body, "  | simp");
        return;
    }

    let indent = if split_commands.is_empty() {
        "  "
    } else {
        let _ = writeln!(body, "  all_goals");
        "    "
    };
    let leaf_first = "first | with_reducible rfl | bv_decide (config := { acNf := true }) | bv_decide | rfl | ac_rfl | grind | decide | omega | simp";
    let peel_ctors = "repeat (first | apply congrArg Option.some | apply congrArg Except.ok | apply congrArg Except.error | apply congrArg₂ Prod.mk)";
    let _ = writeln!(body, "{indent}first");
    let _ = writeln!(body, "{indent}| with_reducible rfl");
    let _ = writeln!(body, "{indent}| bv_decide (config := {{ acNf := true }})");
    let _ = writeln!(body, "{indent}| bv_decide");
    let _ = writeln!(body, "{indent}| rfl");
    let _ = writeln!(body, "{indent}| ac_rfl");
    let _ = writeln!(body, "{indent}| grind");
    let _ = writeln!(body, "{indent}| decide");
    let _ = writeln!(body, "{indent}| omega");
    let _ = writeln!(body, "{indent}| simp");
    let _ = writeln!(body, "{indent}| ({peel_ctors}; all_goals {leaf_first})");
    let _ = writeln!(
        body,
        "{indent}| (try dsimp only; repeat split; all_goals first | {leaf_first} | (exfalso; first | bv_decide (config := {{ acNf := true }}) | bv_decide | grind | omega) | ({peel_ctors}; all_goals {leaf_first}))"
    );
}

// ---------------------------------------------------------------------------
// Public Synthesis API
// ---------------------------------------------------------------------------

fn render_lean_equiv_body(
    left: &syn::ItemFn,
    right: &syn::ItemFn,
    left_ctx: &LeanSynthesisContext,
    right_ctx: &LeanSynthesisContext,
    theorem_name: &str,
) -> Option<String> {
    let (left_params, left_ret) = extract_pure_sig(left)?;
    let (right_params, right_ret) = extract_pure_sig(right)?;
    if left_ret != right_ret || left_params.len() != right_params.len() {
        return None;
    }
    for ((_, lt), (_, rt)) in left_params.iter().zip(&right_params) {
        if lt != rt {
            return None;
        }
    }

    let mut left_tr = LeanTranslator::new(left_ret.clone(), left_ctx);
    let mut left_lean_params = Vec::with_capacity(left_params.len());
    for (name, ty) in &left_params {
        let lname = left_tr.bind(name.clone(), ty.clone());
        left_lean_params.push(format!("({lname} : {})", ty.lean_type()));
    }
    let left_body = left_tr.translate_block(&left.block, &left_ret)?;

    let mut right_tr = LeanTranslator::new(right_ret.clone(), right_ctx);
    let mut right_lean_params = Vec::with_capacity(right_params.len());
    for (name, ty) in &right_params {
        let lname = right_tr.bind(name.clone(), ty.clone());
        right_lean_params.push(format!("({lname} : {})", ty.lean_type()));
    }
    let right_body = right_tr.translate_block(&right.block, &right_ret)?;

    let thm_ident = sanitize_lean_ident(theorem_name);
    let ret_lean = left_ret.lean_type();

    let left_sig_args = if left_lean_params.is_empty() {
        String::new()
    } else {
        format!(" {}", left_lean_params.join(" "))
    };
    let right_sig_args = if right_lean_params.is_empty() {
        String::new()
    } else {
        format!(" {}", right_lean_params.join(" "))
    };

    let proof_params: Vec<String> = left_params
        .iter()
        .enumerate()
        .map(|(idx, (_, ty))| format!("(arg_{idx} : {})", ty.lean_type()))
        .collect();
    let proof_args: Vec<String> = (0..left_params.len())
        .map(|idx| format!("arg_{idx}"))
        .collect();

    let proof_param_clause = if proof_params.is_empty() {
        String::new()
    } else {
        format!(" {}", proof_params.join(" "))
    };
    let left_call = if proof_args.is_empty() {
        "__vein_left".to_owned()
    } else {
        format!("__vein_left {}", proof_args.join(" "))
    };
    let right_call = if proof_args.is_empty() {
        "__vein_right".to_owned()
    } else {
        format!("__vein_right {}", proof_args.join(" "))
    };

    let mut body = String::new();
    if left_tr.needs_strip_prefix || right_tr.needs_strip_prefix {
        let _ = writeln!(
            body,
            "def __vein_stripPrefix {{α : Type}} [BEq α] : List α → List α → Option (List α)"
        );
        let _ = writeln!(body, "  | rest, [] => Option.some rest");
        let _ = writeln!(
            body,
            "  | x :: rest, p :: ps => if x == p then __vein_stripPrefix rest ps else Option.none"
        );
        let _ = writeln!(body, "  | [], _ :: _ => Option.none\n");
    }
    let _ = writeln!(body, "def __vein_left{left_sig_args} : {ret_lean} :=");
    let _ = writeln!(body, "  {left_body}\n");
    let _ = writeln!(body, "def __vein_right{right_sig_args} : {ret_lean} :=");
    let _ = writeln!(body, "  {right_body}\n");
    let _ = writeln!(body, "theorem {thm_ident}{proof_param_clause} :");
    let _ = writeln!(body, "    {left_call} = {right_call} := by");
    let script_ctx = ProofScriptContext {
        params: &left_params,
        ret_ty: &left_ret,
        uses_list_any: left_tr.uses_list_any || right_tr.uses_list_any,
        left_iter_preds: &left_tr.iter_predicates,
        right_iter_preds: &right_tr.iter_predicates,
    };
    emit_proof_tactic_script(&mut body, &script_ctx);

    // Fail-closed self-audit: never emit a proof containing `sorry`/`admit`/`axiom`.
    check_lean_proof_soundness_tokens(&body).ok()?;
    Some(body)
}

/// Probes synthesized for comparing two same-signature pure functions during semantic-drift
/// analysis: equivalence, directional implication (`left → right`, `right → left` for
/// `Bool`-returning validators), and a `bv_decide` pointwise counterexample probe.
#[derive(Debug, Clone)]
pub(crate) struct LeanDriftProbes {
    pub(crate) equiv_lean: String,
    pub(crate) left_implies_right_lean: Option<String>,
    pub(crate) right_implies_left_lean: Option<String>,
    pub(crate) pointwise_cex_lean: Option<String>,
}

/// Extract a deterministic pure signature key (`&str -> Bool`, etc.) if `func` lies in the
/// Lean-synthesizable fragment.
pub(crate) fn extract_lean_sig_key(func: &syn::ItemFn) -> Option<String> {
    let (params, ret) = extract_pure_sig(func)?;
    let p_str = params
        .iter()
        .map(|(_, ty)| ty.sig_key())
        .collect::<Vec<_>>()
        .join(", ");
    Some(format!("({p_str}) -> {}", ret.sig_key()))
}

struct ImplicationProbeInput<'a> {
    left_def: &'a str,
    right_def: &'a str,
    strip_prefix_def: &'a str,
    proof_param_clause: &'a str,
    antecedent_call: &'a str,
    consequent_call: &'a str,
    antecedent_preds: &'a BTreeSet<(ScalarTy, String)>,
    consequent_preds: &'a BTreeSet<(ScalarTy, String)>,
}

fn render_implication_probe(input: &ImplicationProbeInput<'_>) -> Option<String> {
    let mut out = String::new();
    let _ = writeln!(out, "{LEAN_EQUIV_HEADER}");
    let _ = writeln!(out, "import Std.Tactic.BVDecide\n");
    let _ = writeln!(out, "set_option linter.unusedVariables false\n");
    if !input.strip_prefix_def.is_empty() {
        out.push_str(input.strip_prefix_def);
    }
    out.push_str(input.left_def);
    out.push_str(input.right_def);
    let _ = writeln!(
        out,
        "theorem __vein_list_all_imp (xs : List UInt8) (p q : UInt8 → Bool)\n    (hpq : ∀ b, p b = true → q b = true) (h : xs.all p = true) : xs.all q = true := by\n  rw [List.all_eq_true] at h ⊢; intro b hb; exact hpq b (h b hb)\n"
    );
    let _ = writeln!(out, "theorem vein_drift_imp{} :", input.proof_param_clause);
    let _ = writeln!(
        out,
        "    {} = true → {} = true := by",
        input.antecedent_call, input.consequent_call
    );
    let _ = writeln!(out, "  unfold __vein_left __vein_right");
    let _ = writeln!(out, "  intro __vein_h");
    let _ = writeln!(out, "  try simp only [Bool.and_eq_true] at __vein_h ⊢");
    let _ = writeln!(out, "  first");
    let _ = writeln!(out, "  | bv_decide (config := {{ acNf := true }})");
    let _ = writeln!(out, "  | bv_decide");
    let _ = writeln!(out, "  | grind");
    let _ = writeln!(out, "  | decide");
    let mut bridges = 0usize;
    for (lt, lp) in input.antecedent_preds {
        for (rt, rp) in input.consequent_preds {
            if *lt == ScalarTy::U8 && *rt == ScalarTy::U8 && bridges < 8 {
                bridges += 1;
                let _ = writeln!(
                    out,
                    "  | (have __vein_hi : ∀ (xs : List UInt8), xs.all {lp} = true → xs.all {rp} = true := fun xs h => __vein_list_all_imp xs _ _ (fun __vx __vh => by bv_decide) h; grind)"
                );
            }
        }
    }
    check_lean_proof_soundness_tokens(&out).ok()?;
    Some(out)
}

/// Synthesize equivalence, directional implication, and pointwise `bv_decide` counterexample
/// probes for two same-signature pure Rust functions.
pub(crate) fn synthesize_lean_drift_probes(
    left: &syn::ItemFn,
    right: &syn::ItemFn,
    left_ctx: &LeanSynthesisContext,
    right_ctx: &LeanSynthesisContext,
) -> Option<LeanDriftProbes> {
    let equiv_lean = synthesize_lean_equiv_theorem_with_context(left, right, left_ctx, right_ctx)?;
    let (left_params, left_ret) = extract_pure_sig(left)?;
    let (right_params, right_ret) = extract_pure_sig(right)?;
    if left_ret != right_ret || left_params.len() != right_params.len() {
        return None;
    }

    let mut left_tr = LeanTranslator::new(left_ret.clone(), left_ctx);
    let mut left_lean_params = Vec::with_capacity(left_params.len());
    for (name, ty) in &left_params {
        let lname = left_tr.bind(name.clone(), ty.clone());
        left_lean_params.push(format!("({lname} : {})", ty.lean_type()));
    }
    let left_body = left_tr.translate_block(&left.block, &left_ret)?;

    let mut right_tr = LeanTranslator::new(right_ret.clone(), right_ctx);
    let mut right_lean_params = Vec::with_capacity(right_params.len());
    for (name, ty) in &right_params {
        let lname = right_tr.bind(name.clone(), ty.clone());
        right_lean_params.push(format!("({lname} : {})", ty.lean_type()));
    }
    let right_body = right_tr.translate_block(&right.block, &right_ret)?;

    let ret_lean = left_ret.lean_type();
    let left_sig_args = if left_lean_params.is_empty() {
        String::new()
    } else {
        format!(" {}", left_lean_params.join(" "))
    };
    let right_sig_args = if right_lean_params.is_empty() {
        String::new()
    } else {
        format!(" {}", right_lean_params.join(" "))
    };
    let left_def = format!("def __vein_left{left_sig_args} : {ret_lean} :=\n  {left_body}\n\n");
    let right_def = format!("def __vein_right{right_sig_args} : {ret_lean} :=\n  {right_body}\n\n");
    let strip_prefix_def = if left_tr.needs_strip_prefix || right_tr.needs_strip_prefix {
        concat!(
            "def __vein_stripPrefix {α : Type} [BEq α] : List α → List α → Option (List α)\n",
            "  | rest, [] => Option.some rest\n",
            "  | x :: rest, p :: ps => if x == p then __vein_stripPrefix rest ps else Option.none\n",
            "  | [], _ :: _ => Option.none\n\n",
        )
    } else {
        ""
    };

    let proof_params: Vec<String> = left_params
        .iter()
        .enumerate()
        .map(|(idx, (_, ty))| format!("(arg_{idx} : {})", ty.lean_type()))
        .collect();
    let proof_args: Vec<String> = (0..left_params.len())
        .map(|idx| format!("arg_{idx}"))
        .collect();
    let proof_param_clause = if proof_params.is_empty() {
        String::new()
    } else {
        format!(" {}", proof_params.join(" "))
    };
    let left_call = if proof_args.is_empty() {
        "__vein_left".to_owned()
    } else {
        format!("__vein_left {}", proof_args.join(" "))
    };
    let right_call = if proof_args.is_empty() {
        "__vein_right".to_owned()
    } else {
        format!("__vein_right {}", proof_args.join(" "))
    };

    let (left_implies_right_lean, right_implies_left_lean) =
        if left_ret == LeanTy::Scalar(ScalarTy::Bool) {
            (
                render_implication_probe(&ImplicationProbeInput {
                    left_def: &left_def,
                    right_def: &right_def,
                    strip_prefix_def,
                    proof_param_clause: &proof_param_clause,
                    antecedent_call: &left_call,
                    consequent_call: &right_call,
                    antecedent_preds: &left_tr.iter_predicates,
                    consequent_preds: &right_tr.iter_predicates,
                }),
                render_implication_probe(&ImplicationProbeInput {
                    left_def: &left_def,
                    right_def: &right_def,
                    strip_prefix_def,
                    proof_param_clause: &proof_param_clause,
                    antecedent_call: &right_call,
                    consequent_call: &left_call,
                    antecedent_preds: &right_tr.iter_predicates,
                    consequent_preds: &left_tr.iter_predicates,
                }),
            )
        } else {
            (None, None)
        };

    // Build a focused `bv_decide` counterexample probe:
    // - For pure scalar functions, directly run `bv_decide` on `__vein_left = __vein_right`.
    // - For byte-slice / `&str` functions with single closed `UInt8` predicates, compare the
    //   byte predicates pointwise so `bv_decide` reports the exact diverging byte (e.g. `b = 65` = `'A'`).
    let pointwise_cex_lean = if left_params.iter().all(|(_, ty)| ty.as_scalar().is_some())
        && left_ret.as_scalar().is_some()
    {
        let mut cex = String::new();
        let _ = writeln!(cex, "{LEAN_EQUIV_HEADER}");
        let _ = writeln!(cex, "import Std.Tactic.BVDecide\n");
        let _ = writeln!(cex, "set_option linter.unusedVariables false\n");
        cex.push_str(&left_def);
        cex.push_str(&right_def);
        let _ = writeln!(cex, "theorem vein_cex{proof_param_clause} :");
        let _ = writeln!(cex, "    {left_call} = {right_call} := by");
        let _ = writeln!(cex, "  unfold __vein_left __vein_right");
        let _ = writeln!(cex, "  bv_decide");
        Some(cex)
    } else if left_tr.iter_predicates.len() == 1
        && right_tr.iter_predicates.len() == 1
        && let (Some((ScalarTy::U8, lp)), Some((ScalarTy::U8, rp))) = (
            left_tr.iter_predicates.iter().next(),
            right_tr.iter_predicates.iter().next(),
        )
        && lp != rp
    {
        let mut cex = String::new();
        let _ = writeln!(cex, "{LEAN_EQUIV_HEADER}");
        let _ = writeln!(cex, "import Std.Tactic.BVDecide\n");
        let _ = writeln!(cex, "set_option linter.unusedVariables false\n");
        let _ = writeln!(cex, "theorem vein_byte_cex (b : UInt8) :");
        let _ = writeln!(cex, "    ({lp} b) = ({rp} b) := by");
        let _ = writeln!(cex, "  bv_decide");
        Some(cex)
    } else {
        None
    };

    Some(LeanDriftProbes {
        equiv_lean,
        left_implies_right_lean,
        right_implies_left_lean,
        pointwise_cex_lean,
    })
}

/// Synthesize a standalone, self-contained Lean 4 equivalence theorem proving
/// `∀ args, __vein_left args = __vein_right args` for two pure scalar/byte-slice/ADT Rust
/// functions.
///
/// The emitted file imports `Std.Tactic.BVDecide`, compiles with zero warnings/errors on
/// Lean 4, and contains zero `sorry` and zero `axiom`.
pub fn synthesize_lean_equiv_theorem(left: &syn::ItemFn, right: &syn::ItemFn) -> Option<String> {
    let empty = LeanSynthesisContext::default();
    synthesize_lean_equiv_theorem_with_context(left, right, &empty, &empty)
}

/// Like [`synthesize_lean_equiv_theorem`], supplying module-scoped primitive `const`s and
/// pure same-file helper functions for both `left` and `right`.
pub fn synthesize_lean_equiv_theorem_with_context(
    left: &syn::ItemFn,
    right: &syn::ItemFn,
    left_ctx: &LeanSynthesisContext,
    right_ctx: &LeanSynthesisContext,
) -> Option<String> {
    let left_name = sanitize_lean_ident(&left.sig.ident.to_string());
    let right_name = sanitize_lean_ident(&right.sig.ident.to_string());
    let theorem_name = format!("vein_equiv_{left_name}_{right_name}");
    synthesize_lean_equiv_theorem_named_with_context(
        left,
        right,
        left_ctx,
        right_ctx,
        &theorem_name,
    )
}

/// Like [`synthesize_lean_equiv_theorem`], parsing `left_src` and `right_src` as Rust
/// `syn::ItemFn` items directly (pure, zero-I/O, fail-closed).
pub fn synthesize_lean_equiv_theorem_from_str(left_src: &str, right_src: &str) -> Option<String> {
    let left: syn::ItemFn = syn::parse_str(left_src).ok()?;
    let right: syn::ItemFn = syn::parse_str(right_src).ok()?;
    synthesize_lean_equiv_theorem(&left, &right)
}

/// Like [`synthesize_lean_equiv_theorem`], using an explicit sanitized theorem name.
pub fn synthesize_lean_equiv_theorem_named(
    left: &syn::ItemFn,
    right: &syn::ItemFn,
    theorem_name: &str,
) -> Option<String> {
    let empty = LeanSynthesisContext::default();
    synthesize_lean_equiv_theorem_named_with_context(left, right, &empty, &empty, theorem_name)
}

fn synthesize_lean_equiv_theorem_named_with_context(
    left: &syn::ItemFn,
    right: &syn::ItemFn,
    left_ctx: &LeanSynthesisContext,
    right_ctx: &LeanSynthesisContext,
    theorem_name: &str,
) -> Option<String> {
    let body = render_lean_equiv_body(left, right, left_ctx, right_ctx, theorem_name)?;
    let mut out = String::new();
    let _ = writeln!(out, "{LEAN_EQUIV_HEADER}");
    let _ = writeln!(out, "import Std.Tactic.BVDecide\n");
    let _ = writeln!(out, "set_option linter.unusedVariables false\n");
    out.push_str(&body);
    check_lean_proof_soundness_tokens(&out).ok()?;
    Some(out)
}

/// Strip standalone file header (`-- ...`, `import ...`, `set_option ...`) from a
/// synthesized single-theorem Lean proof so it can be nested inside a namespace in a
/// combined bundle module.
fn strip_standalone_lean_preamble(src: &str) -> String {
    let mut kept = Vec::new();
    let mut in_body = false;
    for line in src.lines() {
        let trimmed = line.trim();
        if !in_body {
            if trimmed.is_empty()
                || trimmed.starts_with("--")
                || trimmed.starts_with("import ")
                || trimmed.starts_with("set_option ")
            {
                continue;
            }
            in_body = true;
        }
        kept.push(line);
    }
    kept.join("\n")
}

/// Combine multiple [`AlgoEquivalenceMatch`] items that carry `lean_proof` into a single
/// collision-free Lean 4 module, placing each proof in its own deterministically named
/// unique `namespace VeinEquiv_<idx>_<left>_<right> ... end ...` block.
pub fn synthesize_lean_equiv_bundle(matches: &[AlgoEquivalenceMatch]) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "{LEAN_EQUIV_BUNDLE_HEADER}");
    let _ = writeln!(out, "import Std.Tactic.BVDecide\n");
    let _ = writeln!(out, "set_option linter.unusedVariables false");

    let mut used_namespaces = BTreeSet::new();
    let mut emitted_idx = 0usize;

    for m in matches {
        let Some(proof_src) = &m.lean_proof else {
            continue;
        };
        if check_lean_proof_soundness_tokens(proof_src).is_err() {
            continue;
        }
        emitted_idx += 1;
        let left_clean = sanitize_lean_ident(&m.left_symbol);
        let right_clean = sanitize_lean_ident(&m.right_symbol);
        let base_ns = format!("VeinEquiv_{emitted_idx:03}_{left_clean}_{right_clean}");
        let mut ns = base_ns.clone();
        let mut disambig = 1usize;
        while !used_namespaces.insert(ns.clone()) {
            ns = format!("{base_ns}_{disambig}");
            disambig += 1;
        }

        let body = strip_standalone_lean_preamble(proof_src);
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "-- {}/{}:{} {} ≡ {}/{}:{} {}",
            m.left_repo,
            m.left_path,
            m.left_line,
            m.left_symbol,
            m.right_repo,
            m.right_path,
            m.right_line,
            m.right_symbol
        );
        let _ = writeln!(out, "namespace {ns}\n");
        out.push_str(&body);
        if !body.ends_with('\n') {
            out.push('\n');
        }
        let _ = writeln!(out, "\nend {ns}");
    }

    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_fn(src: &str) -> syn::ItemFn {
        syn::parse_str(src).expect("valid Rust test function")
    }

    #[test]
    fn synthesizes_demorgan_range_theorem_with_zero_sorry() {
        let left =
            parse_fn("pub fn in_range_a(x: u32, lo: u32, hi: u32) -> bool { !(x < lo || x > hi) }");
        let right = parse_fn(
            "pub fn in_range_b(v: u32, min: u32, max: u32) -> bool { v >= min && v <= max }",
        );
        let lean = synthesize_lean_equiv_theorem(&left, &right)
            .expect("should synthesize Lean 4 proof for pure scalar De Morgan");
        assert!(lean.contains("import Std.Tactic.BVDecide"), "{lean}");
        assert!(
            lean.contains("def __vein_left (x : UInt32) (lo : UInt32) (hi : UInt32) : Bool :="),
            "{lean}"
        );
        assert!(
            lean.contains("def __vein_right (v : UInt32) (min : UInt32) (max : UInt32) : Bool :="),
            "{lean}"
        );
        assert!(
            lean.contains("theorem vein_equiv_in_range_a_in_range_b"),
            "{lean}"
        );
        assert!(lean.contains("bv_decide"), "{lean}");
        assert!(check_lean_proof_soundness_tokens(&lean).is_ok());
    }

    #[test]
    fn synthesizes_arithmetic_bitwise_shifts_casts_if_let_and_match() {
        let cases = [
            (
                "pub fn add_a(a: i64, b: i64) -> i64 { a + b }",
                "pub fn add_b(x: i64, y: i64) -> i64 { y + x }",
            ),
            (
                "pub fn mask_a(x: u32) -> u32 { (x >> 8u8) & 0xff }",
                "pub fn mask_b(v: u32) -> u32 { (v & 0xff00) >> 8 }",
            ),
            (
                "pub fn cast_a(x: i8) -> u32 { x as u32 }",
                "pub fn cast_b(y: i8) -> u32 { (y as i32) as u32 }",
            ),
            (
                "pub fn guard_a(x: u8) -> bool { if x < b'0' { return false; } if x > b'9' { return false; } true }",
                "pub fn guard_b(b: u8) -> bool { b >= 48 && b <= 57 }",
            ),
            (
                "pub fn match_a(flag: bool, x: usize) -> usize { let inc = x + 1; match flag { true => inc, false => x } }",
                "pub fn match_b(b: bool, v: usize) -> usize { if b { 1 + v } else { v } }",
            ),
            (
                "pub fn match_int_a(x: i32) -> i32 { match x { -1 => 0, 1 | 2 => 10, 3..=5 => 20, _ => x } }",
                "pub fn match_int_b(y: i32) -> i32 { if y == -1 { 0 } else if y == 1 || y == 2 { 10 } else if y >= 3 && y <= 5 { 20 } else { y } }",
            ),
            (
                "pub fn kw_a(in_val: u16, end: u16) -> u16 { in_val.wrapping_add(end) }",
                "pub fn kw_b(a: u16, b: u16) -> u16 { b + a }",
            ),
            (
                "pub fn ne_a(x: i32) -> bool { x != -1 }",
                "pub fn ne_b(y: i32) -> bool { !(y == -1) }",
            ),
        ];

        for (l_src, r_src) in cases {
            let l = parse_fn(l_src);
            let r = parse_fn(r_src);
            let lean = synthesize_lean_equiv_theorem(&l, &r)
                .unwrap_or_else(|| panic!("expected Lean synthesis for `{l_src}` vs `{r_src}`"));
            assert!(
                check_lean_proof_soundness_tokens(&lean).is_ok(),
                "unsound token in:\n{lean}"
            );
            // `!=` must be lowered to `!(lhs == rhs)` for bv_decide compatibility.
            assert!(!lean.contains("!="), "unexpected `!=` in:\n{lean}");
        }
    }

    #[test]
    fn synthesizes_option_result_tuple_char_unit_and_pure_methods() {
        let cases = [
            (
                "pub fn opt_if_let(x: Option<u32>, d: u32) -> u32 { if let Some(v) = x { v } else { d } }",
                "pub fn opt_unwrap(x: Option<u32>, d: u32) -> u32 { x.unwrap_or(d) }",
            ),
            (
                "pub fn opt_unwrap_else(x: Option<u32>, d: u32) -> u32 { x.unwrap_or_else(|| d + 1) }",
                "pub fn opt_match(x: Option<u32>, d: u32) -> u32 { match x { Some(v) => v, None => 1 + d } }",
            ),
            (
                "pub fn opt_is_some(x: Option<u32>) -> bool { x.is_some() }",
                "pub fn opt_not_none(x: Option<u32>) -> bool { !x.is_none() }",
            ),
            (
                "pub fn opt_ok_or(x: Option<u32>, e: u8) -> Result<u32, u8> { x.ok_or(e) }",
                "pub fn opt_match_res(x: Option<u32>, e: u8) -> Result<u32, u8> { match x { Some(v) => Ok(v), None => Err(e) } }",
            ),
            (
                "pub fn res_ok_match(r: Result<u32, bool>) -> Option<u32> { match r { Ok(v) => Some(v), Err(_) => None } }",
                "pub fn res_ok_method(r: Result<u32, bool>) -> Option<u32> { r.ok() }",
            ),
            (
                "pub fn res_err_method(r: Result<u32, bool>) -> Option<bool> { r.err() }",
                "pub fn res_err_if_let(r: Result<u32, bool>) -> Option<bool> { if let Err(e) = r { Some(e) } else { None } }",
            ),
            (
                "pub fn res_try(a: Result<u32, u8>, b: Result<u32, u8>) -> Result<u32, u8> { let x = a?; let y = b?; Ok(x + y) }",
                "pub fn res_match(a: Result<u32, u8>, b: Result<u32, u8>) -> Result<u32, u8> { match a { Ok(x) => match b { Ok(y) => Ok(y + x), Err(e) => Err(e) }, Err(e) => Err(e) } }",
            ),
            (
                "pub fn tuple_swap_a(p: (u32, u32)) -> (u32, u32) { let (a, b) = p; (b, a) }",
                "pub fn tuple_swap_b(p: (u32, u32)) -> (u32, u32) { (p.1, p.0) }",
            ),
            (
                "pub fn triple_a(t: (u32, u16, bool)) -> (bool, u16, u32) { let (a, b, c) = t; (c, b, a) }",
                "pub fn triple_b(t: (u32, u16, bool)) -> (bool, u16, u32) { (t.2, t.1, t.0) }",
            ),
            (
                "pub fn min_a(a: u32, b: u32) -> u32 { a.min(b) }",
                "pub fn min_b(a: u32, b: u32) -> u32 { if a <= b { a } else { b } }",
            ),
            (
                "pub fn clamp_a(x: i32, lo: i32, hi: i32) -> i32 { x.clamp(lo, hi) }",
                "pub fn clamp_b(x: i32, lo: i32, hi: i32) -> i32 { if x < lo { lo } else if x > hi { hi } else { x } }",
            ),
            (
                "pub fn sat_add_a(a: u32, b: u32) -> u32 { a.saturating_add(b) }",
                "pub fn sat_add_b(a: u32, b: u32) -> u32 { b.saturating_add(a) }",
            ),
            (
                "pub fn chk_add_a(a: i32, b: i32) -> Option<i32> { a.checked_add(b) }",
                "pub fn chk_add_b(a: i32, b: i32) -> Option<i32> { b.checked_add(a) }",
            ),
            (
                "pub fn char_range_a(c: char) -> bool { !(c < 'a' || c > 'z') }",
                "pub fn char_range_b(c: char) -> bool { c >= 'a' && c <= 'z' }",
            ),
            (
                "pub fn unit_a(u: ()) -> () { u }",
                "pub fn unit_b(_: ()) -> () { () }",
            ),
        ];

        for (l_src, r_src) in cases {
            let l = parse_fn(l_src);
            let r = parse_fn(r_src);
            let lean = synthesize_lean_equiv_theorem(&l, &r).unwrap_or_else(|| {
                panic!("expected ADT Lean synthesis for `{l_src}` vs `{r_src}`")
            });
            assert!(
                check_lean_proof_soundness_tokens(&lean).is_ok(),
                "unsound token in:\n{lean}"
            );
            assert!(!lean.contains("!="), "unexpected `!=` in:\n{lean}");
        }
    }

    #[test]
    fn except_type_puts_error_first_and_try_rejects_mismatched_error_types() {
        let l = parse_fn("pub fn f(r: Result<u32, bool>) -> Result<u32, bool> { r }");
        let lean = synthesize_lean_equiv_theorem(&l, &l).expect("Result<u32, bool> should lower");
        assert!(
            lean.contains("(r : (Except Bool UInt32)) : (Except Bool UInt32)"),
            "Lean Except must place error type first:\n{lean}"
        );

        // Mismatched `?` error types (`u8` -> `u16` requires `From`) must fail closed.
        let bad_try =
            parse_fn("pub fn f(a: Result<u32, u8>) -> Result<u32, u16> { let x = a?; Ok(x) }");
        assert!(synthesize_lean_equiv_theorem(&bad_try, &bad_try).is_none());

        // `?` inside a non-return-typed `if` branch must fail closed (never unsoundly hoisted).
        let bad_cond_try = parse_fn(
            "pub fn f(c: bool, a: Result<u32, u8>) -> Result<u32, u8> { Ok(if c { a? } else { 0 }) }",
        );
        assert!(synthesize_lean_equiv_theorem(&bad_cond_try, &bad_cond_try).is_none());

        // Non-exhaustive match must fail closed.
        let non_exhaustive =
            parse_fn("pub fn f(x: Option<u32>) -> u32 { match x { Some(v) => v } }");
        assert!(synthesize_lean_equiv_theorem(&non_exhaustive, &non_exhaustive).is_none());
    }

    #[test]
    fn fails_closed_on_impure_references_generics_mismatched_sigs_and_loops() {
        let mut_ref_fn = parse_fn("pub fn f(x: &mut u32) -> bool { *x == 0 }");
        assert!(synthesize_lean_equiv_theorem(&mut_ref_fn, &mut_ref_fn).is_none());

        let owned_str_fn = parse_fn("pub fn f(s: String) -> bool { s.is_empty() }");
        assert!(synthesize_lean_equiv_theorem(&owned_str_fn, &owned_str_fn).is_none());

        // `&str` and `&[u8]` must not conflate on signature check even though both map to `List UInt8`.
        let str_fn = parse_fn("pub fn f(s: &str) -> bool { s.is_empty() }");
        let slice_fn = parse_fn("pub fn g(s: &[u8]) -> bool { s.is_empty() }");
        assert!(synthesize_lean_equiv_theorem(&str_fn, &slice_fn).is_none());

        let mut_fn = parse_fn("pub fn f(mut x: u32) -> u32 { x }");
        assert!(synthesize_lean_equiv_theorem(&mut_fn, &mut_fn).is_none());

        let loop_fn =
            parse_fn("pub fn f(n: u32) -> u32 { let mut s = 0; for i in 0..n { s += i; } s }");
        assert!(synthesize_lean_equiv_theorem(&loop_fn, &loop_fn).is_none());

        let generic_fn = parse_fn("pub fn f<T>(x: u32) -> u32 { x }");
        assert!(synthesize_lean_equiv_theorem(&generic_fn, &generic_fn).is_none());

        let unsafe_fn = parse_fn("pub unsafe fn f(x: u32) -> u32 { x }");
        assert!(synthesize_lean_equiv_theorem(&unsafe_fn, &unsafe_fn).is_none());

        let cfg_fn = parse_fn("#[cfg(unix)] pub fn f(x: u32) -> u32 { x }");
        assert!(synthesize_lean_equiv_theorem(&cfg_fn, &cfg_fn).is_none());

        let left_u32 = parse_fn("pub fn f(x: u32) -> u32 { x }");
        let right_u64 = parse_fn("pub fn g(x: u64) -> u64 { x }");
        assert!(synthesize_lean_equiv_theorem(&left_u32, &right_u64).is_none());

        let left_usize = parse_fn("pub fn f(x: usize) -> usize { x }");
        assert!(synthesize_lean_equiv_theorem(&left_usize, &right_u64).is_none());

        let bad_cast = parse_fn("pub fn f(x: u32) -> bool { x as bool }");
        assert!(synthesize_lean_equiv_theorem(&bad_cast, &bad_cast).is_none());
    }

    #[test]
    fn synthesizes_str_bytes_iter_range_strip_prefix_const_and_helper_theorems() {
        let left = parse_fn(
            "pub fn valid_digest(value: &str) -> bool { value.len() == 64 && value.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) }",
        );
        let right = parse_fn(
            "pub fn is_lower_blake3(v: &str) -> bool { if v.len() != 64 { return false; } v.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) }",
        );
        let lean = synthesize_lean_equiv_theorem(&left, &right)
            .expect("should synthesize Lean 4 proof for &str BLAKE3 hex validators");
        assert!(lean.contains("(List UInt8)"), "{lean}");
        assert!(lean.contains("funext __vein_x"), "{lean}");
        assert!(check_lean_proof_soundness_tokens(&lean).is_ok());

        // `u32::try_from` + `.map_or`
        let tf_a = parse_fn(
            "pub fn exceeds_a(count: usize, limit: u32) -> bool { u32::try_from(count).map_or(true, |v| v > limit) }",
        );
        let tf_b = parse_fn(
            "pub fn exceeds_b(n: usize, max: u32) -> bool { n > (max as usize) }",
        );
        let lean_tf = synthesize_lean_equiv_theorem(&tf_a, &tf_b)
            .expect("should synthesize Lean 4 proof for u32::try_from + map_or");
        assert!(check_lean_proof_soundness_tokens(&lean_tf).is_ok());
    }

    #[test]
    fn soundness_token_checker_detects_real_tokens_and_ignores_comments_and_strings() {
        let clean = concat!(
            "theorem add_zero (n : Nat) : n + 0 = n := by\n",
            "  -- sorry admit axiom sorryAx in line comment\n",
            "  /- sorry in block comment /- nested admit sorryAx -/ axiom -/\n",
            "  /-- doc comment with sorry and axiom -/\n",
            "  let msg := \"sorry admit \\\"axiom\\\" sorryAx\"\n",
            "  let raw0 := r\"sorry admit axiom\"\n",
            "  let raw1 := r#\"sorry admit \"axiom\" sorryAx\"#\n",
            "  let raw2 := r##\"sorry \"# admit\"##\n",
            "  let sorry_count := 0\n",
            "  let admitted := true\n",
            "  let my_axiom := 1\n",
            "  let sorry' := 2\n",
            "  let «sorry» := 3\n",
            "  let «axiom» := 4\n",
            "  omega\n",
        );
        assert!(check_lean_proof_soundness_tokens(clean).is_ok());
        assert!(check_lean_proof_soundness(None, clean).is_ok());
        assert!(check_lean_proof_soundness(Some("def x := 1\n"), clean).is_ok());

        let err_sorry =
            check_lean_proof_soundness_tokens("theorem bad : False := by\n  sorry\n").unwrap_err();
        assert!(err_sorry.contains("soundness guard"), "{err_sorry}");
        assert!(err_sorry.contains("`sorry` at line 2"), "{err_sorry}");

        let err_admit = check_lean_proof_soundness_tokens("theorem bad : False := by\n  · admit\n")
            .unwrap_err();
        assert!(err_admit.contains("`admit` at line 2"), "{err_admit}");

        let err_axiom = check_lean_proof_soundness_tokens("axiom magic : False\n").unwrap_err();
        assert!(err_axiom.contains("`axiom` at line 1"), "{err_axiom}");

        let err_sorry_ax =
            check_lean_proof_soundness_tokens("def x := sorryAx False false\n").unwrap_err();
        assert!(
            err_sorry_ax.contains("`sorryAx` at line 1"),
            "{err_sorry_ax}"
        );

        let err_root_sorry_ax =
            check_lean_proof_soundness_tokens("def x := _root_.sorryAx False false\n").unwrap_err();
        assert!(
            err_root_sorry_ax.contains("`sorryAx` at line 1"),
            "{err_root_sorry_ax}"
        );

        // Real tokens after char literals (`'"'`, `'\''`) or block comments are caught.
        let after_char_quote = "def q : Char := '\"'\ntheorem bad : False := by sorry\n";
        let err_char = check_lean_proof_soundness(None, after_char_quote).unwrap_err();
        assert!(err_char.contains("`sorry` at line 2"), "{err_char}");

        let after_escaped_char = "def q : Char := '\\''\ntheorem bad : False := by admit\n";
        let err_esc = check_lean_proof_soundness(None, after_escaped_char).unwrap_err();
        assert!(err_esc.contains("`admit` at line 2"), "{err_esc}");

        let after_block_comment = "theorem bad : False := by /- ok -/ admit\n";
        assert!(check_lean_proof_soundness(None, after_block_comment).is_err());

        // Pre-existing unchanged `axiom` shifted by `import Shared` is allowed,
        // while introducing a new `sorry`, moving `sorry` to a different line,
        // or uncommenting a `-- sorry` is rejected.
        let before = "axiom external_oracle : Prop\ntheorem t : True := by trivial\n";
        let shifted_ok =
            "import Shared\naxiom external_oracle : Prop\ntheorem t : True := by trivial\n";
        assert!(check_lean_proof_soundness(Some(before), shifted_ok).is_ok());

        let newly_unsound =
            "import Shared\naxiom external_oracle : Prop\ntheorem t : True := by sorry\n";
        let err_new = check_lean_proof_soundness(Some(before), newly_unsound).unwrap_err();
        assert!(err_new.contains("`sorry` at line 3"), "{err_new}");

        let before_moved = "theorem a : True := by sorry\ntheorem b : True := by trivial\n";
        let after_moved = "theorem a : True := by trivial\ntheorem b : True := by sorry\n";
        assert!(check_lean_proof_soundness(Some(before_moved), after_moved).is_err());

        let before_commented = "theorem a : True := by\n  -- sorry\n  trivial\n";
        let after_uncommented = "theorem a : True := by\n  sorry\n";
        assert!(check_lean_proof_soundness(Some(before_commented), after_uncommented).is_err());
    }

    #[test]
    fn bundle_isolates_multiple_proofs_in_unique_namespaces() {
        let l1 = parse_fn("pub fn f(a: u32, b: u32) -> u32 { a + b }");
        let r1 = parse_fn("pub fn g(x: u32, y: u32) -> u32 { y + x }");
        let p1 = synthesize_lean_equiv_theorem(&l1, &r1).unwrap();

        let mk_match = |left_sym: &str, right_sym: &str, proof: String| AlgoEquivalenceMatch {
            left_repo: "r".to_owned(),
            left_path: "src/lib.rs".to_owned(),
            left_symbol: left_sym.to_owned(),
            left_line: 1,
            right_repo: "r".to_owned(),
            right_path: "src/lib.rs".to_owned(),
            right_symbol: right_sym.to_owned(),
            right_line: 10,
            canonical_ir: "(add $P0 $P1)".to_owned(),
            syntactic_match: false,
            proof_test: None,
            vermilion_proof: None,
            lean_proof: Some(proof),
        };

        let bundle =
            synthesize_lean_equiv_bundle(&[mk_match("f", "g", p1.clone()), mk_match("f", "g", p1)]);
        assert_eq!(bundle.matches("import Std.Tactic.BVDecide").count(), 1);
        assert!(bundle.contains("namespace VeinEquiv_001_f_g"), "{bundle}");
        assert!(bundle.contains("namespace VeinEquiv_002_f_g"), "{bundle}");
        assert!(check_lean_proof_soundness_tokens(&bundle).is_ok());
    }
}
