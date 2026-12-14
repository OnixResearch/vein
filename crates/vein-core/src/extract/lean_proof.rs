//! Pure, zero-I/O direct Lean 4 equivalence proof synthesizer.
//!
//! Given two pure scalar Rust functions (`left` and `right`) over Rust's primitive scalar
//! fragment (`bool`, `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i64`, `usize`, `isize`),
//! translates both functions into typed Lean 4 definitions (`Bool`, `UInt8`..`UInt64`,
//! `Int8`..`Int64`) and emits a self-contained Lean 4 equivalence theorem proved by kernel
//! decision procedures (`rfl` / `decide` / `bv_decide` / `omega` / `simp`) with **zero
//! `sorry` and zero `axiom`**.
//!
//! Strictly fail-closed: returns `None` for any construct outside the pure scalar fragment
//! (references, mutability, loops, external calls, unsupported macros, generics, `async`,
//! `unsafe`, `#[cfg]`, ambiguous literal types, or mismatched signatures).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use super::diff_proof::has_disallowed_cfg_or_unsafe;
use crate::algo_equiv::{AlgoEquivalenceMatch, extract_single_return_from_block};
use crate::normalize::strip_parens_expr;

/// Lean 4 header comment for standalone synthesized equivalence proof files.
pub const LEAN_EQUIV_HEADER: &str =
    "-- Auto-generated Lean 4 equivalence proof synthesized by `vein --find-algo-equiv`.";

/// Lean 4 header comment for bundled equivalence proof modules.
pub const LEAN_EQUIV_BUNDLE_HEADER: &str =
    "-- Auto-generated Lean 4 equivalence proof bundle synthesized by `vein --find-algo-equiv`.";

/// Forbidden soundness-breaking tokens that must never appear in synthesized or verified
/// Lean 4 proof terms outside comments and string literals.
const FORBIDDEN_SOUNDNESS_TOKENS: &[&str] = &["sorry", "admit", "axiom", "sorryAx"];

/// Lean 4 reserved keywords, built-in type names, and internal synthesis identifiers that
/// must be escaped when used as Rust parameter or local variable names.
const LEAN_RESERVED_IDENTS: &[&str] = &[
    "Prop",
    "Sort",
    "Type",
    "Bool",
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
    "xor",
    "decide",
    "bv_decide",
    "omega",
    "simp",
    "rfl",
    "unfold",
    "__vein_left",
    "__vein_right",
];

/// Supported Rust scalar primitive types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ScalarTy {
    Bool,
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

    fn from_syn(ty: &syn::Type) -> Option<Self> {
        let syn::Type::Path(tp) = ty else {
            return None;
        };
        if tp.qself.is_some() {
            return None;
        }
        let ident = tp.path.get_ident()?.to_string();
        Self::from_name(&ident)
    }

    /// Fixed-width Lean 4 scalar type supported natively by `Std.Tactic.BVDecide`.
    /// `usize`/`isize` map to 64-bit `UInt64`/`Int64`.
    fn lean_name(self) -> &'static str {
        match self {
            Self::Bool => "Bool",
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
        self != Self::Bool
    }

    fn is_signed(self) -> bool {
        matches!(
            self,
            Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::Isize
        )
    }

    fn width_bits(self) -> Option<u8> {
        match self {
            Self::Bool => None,
            Self::U8 | Self::I8 => Some(8),
            Self::U16 | Self::I16 => Some(16),
            Self::U32 | Self::I32 => Some(32),
            Self::U64 | Self::Usize | Self::I64 | Self::Isize => Some(64),
        }
    }

    fn int_bounds(self) -> Option<(i128, i128)> {
        match self {
            Self::Bool => None,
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

fn local_binding_pat(pat: &syn::Pat) -> Option<(String, Option<ScalarTy>)> {
    match pat {
        syn::Pat::Type(pt) => {
            let name = simple_immutable_ident_pat(&pt.pat)?;
            let ty = ScalarTy::from_syn(&pt.ty)?;
            Some((name, Some(ty)))
        }
        other => Some((simple_immutable_ident_pat(other)?, None)),
    }
}

fn extract_scalar_sig(func: &syn::ItemFn) -> Option<(Vec<(String, ScalarTy)>, ScalarTy)> {
    if has_disallowed_cfg_or_unsafe(func, false) {
        return None;
    }
    let sig = &func.sig;
    if sig.asyncness.is_some()
        || sig.unsafety.is_some()
        || sig.abi.is_some()
        || sig.variadic.is_some()
        || !sig.generics.params.is_empty()
        || sig.generics.where_clause.is_some()
    {
        return None;
    }
    let syn::ReturnType::Type(_, ret_ty) = &sig.output else {
        return None;
    };
    let ret_scalar = ScalarTy::from_syn(ret_ty)?;
    let mut params = Vec::with_capacity(sig.inputs.len());
    for input in &sig.inputs {
        let syn::FnArg::Typed(pt) = input else {
            return None;
        };
        let pname = simple_immutable_ident_pat(&pt.pat)?;
        let ty = ScalarTy::from_syn(&pt.ty)?;
        params.push((pname, ty));
    }
    Some((params, ret_scalar))
}

// ---------------------------------------------------------------------------
// Type-directed Rust -> Lean 4 translator
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct LocalBinding {
    lean_name: String,
    ty: ScalarTy,
}

struct LeanTranslator {
    scopes: Vec<BTreeMap<String, LocalBinding>>,
    used_lean_names: BTreeSet<String>,
    temp_counter: usize,
    fn_ret_ty: ScalarTy,
}

impl LeanTranslator {
    fn new(fn_ret_ty: ScalarTy) -> Self {
        Self {
            scopes: vec![BTreeMap::new()],
            used_lean_names: BTreeSet::new(),
            temp_counter: 0,
            fn_ret_ty,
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

    fn bind(&mut self, rust_name: String, ty: ScalarTy) -> String {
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
        for scope in self.scopes.iter().rev() {
            if let Some(binding) = scope.get(rust_name) {
                return Some(binding);
            }
        }
        None
    }

    fn infer_expr_ty(&self, expr: &syn::Expr) -> Option<ScalarTy> {
        match expr {
            syn::Expr::Paren(p) => self.infer_expr_ty(&p.expr),
            syn::Expr::Group(g) => self.infer_expr_ty(&g.expr),
            syn::Expr::Lit(el) => match &el.lit {
                syn::Lit::Bool(_) => Some(ScalarTy::Bool),
                syn::Lit::Byte(_) => Some(ScalarTy::U8),
                syn::Lit::Int(li) => {
                    let suffix = li.suffix();
                    if suffix.is_empty() {
                        None
                    } else {
                        ScalarTy::from_name(suffix)
                    }
                }
                _ => None,
            },
            syn::Expr::Path(ep) if ep.qself.is_none() => {
                let ident = ep.path.get_ident()?.to_string();
                self.lookup(&ident).map(|b| b.ty)
            }
            syn::Expr::Unary(u) => match u.op {
                syn::UnOp::Not(_) | syn::UnOp::Neg(_) => self.infer_expr_ty(&u.expr),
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
                | syn::BinOp::Ge(_) => Some(ScalarTy::Bool),
                syn::BinOp::Shl(_) | syn::BinOp::Shr(_) => self.infer_expr_ty(&b.left),
                syn::BinOp::Add(_)
                | syn::BinOp::Sub(_)
                | syn::BinOp::Mul(_)
                | syn::BinOp::Div(_)
                | syn::BinOp::Rem(_)
                | syn::BinOp::BitAnd(_)
                | syn::BinOp::BitOr(_)
                | syn::BinOp::BitXor(_) => self
                    .infer_expr_ty(&b.left)
                    .or_else(|| self.infer_expr_ty(&b.right)),
                _ => None,
            },
            syn::Expr::Cast(c) => ScalarTy::from_syn(&c.ty),
            syn::Expr::If(ie) => {
                let (_, else_expr) = ie.else_branch.as_ref()?;
                self.infer_block_ty(&ie.then_branch)
                    .or_else(|| self.infer_expr_ty(else_expr))
            }
            syn::Expr::Block(eb) if eb.label.is_none() => self.infer_block_ty(&eb.block),
            syn::Expr::Match(em) => em.arms.iter().find_map(|arm| self.infer_expr_ty(&arm.body)),
            syn::Expr::MethodCall(mc) => {
                let m = mc.method.to_string();
                if matches!(
                    m.as_str(),
                    "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "wrapping_neg"
                ) {
                    self.infer_expr_ty(&mc.receiver)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn infer_block_ty(&self, block: &syn::Block) -> Option<ScalarTy> {
        let last = block.stmts.last()?;
        match last {
            syn::Stmt::Expr(syn::Expr::Return(r), _) => self
                .infer_expr_ty(r.expr.as_deref()?)
                .or(Some(self.fn_ret_ty)),
            syn::Stmt::Expr(e, None) => self.infer_expr_ty(e),
            _ => None,
        }
    }

    /// Infer the type of an untyped `let name = <int_lit>;` from its usage in `rest`.
    fn infer_local_ty_from_rest(
        &self,
        var_name: &str,
        rest: &[syn::Stmt],
        expected_block_ty: ScalarTy,
    ) -> Option<ScalarTy> {
        // Direct tail return of `var_name` -> `expected_block_ty`.
        if let Some(last) = rest.last() {
            let tail_expr = match last {
                syn::Stmt::Expr(syn::Expr::Return(r), _) => r.expr.as_deref(),
                syn::Stmt::Expr(e, None) => Some(e),
                _ => None,
            };
            if let Some(e) = tail_expr
                && is_ident_expr(e, var_name)
            {
                return Some(expected_block_ty);
            }
        }
        // Binary operation pairing `var_name` with a typed sibling expression.
        for stmt in rest {
            if let Some(ty) = self.find_binary_peer_ty_in_stmt(var_name, stmt) {
                return Some(ty);
            }
        }
        None
    }

    fn find_binary_peer_ty_in_stmt(&self, var_name: &str, stmt: &syn::Stmt) -> Option<ScalarTy> {
        match stmt {
            syn::Stmt::Local(l) => l
                .init
                .as_ref()
                .and_then(|init| self.find_binary_peer_ty_in_expr(var_name, &init.expr)),
            syn::Stmt::Expr(e, _) => self.find_binary_peer_ty_in_expr(var_name, e),
            _ => None,
        }
    }

    fn find_binary_peer_ty_in_expr(&self, var_name: &str, expr: &syn::Expr) -> Option<ScalarTy> {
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

    fn translate_block(&mut self, block: &syn::Block, expected: ScalarTy) -> Option<String> {
        self.push_scope();
        let res = self.translate_stmts(&block.stmts, expected);
        self.pop_scope();
        res
    }

    fn translate_stmts(&mut self, stmts: &[syn::Stmt], expected: ScalarTy) -> Option<String> {
        if stmts.is_empty() {
            return None;
        }
        if stmts.len() == 1 {
            return self.translate_tail_stmt(&stmts[0], expected);
        }

        let first = &stmts[0];
        let rest = &stmts[1..];

        // 1. Immutable `let x [: Ty] = init; rest`
        if let syn::Stmt::Local(local) = first {
            let init = local.init.as_ref()?;
            if init.diverge.is_some() {
                return None;
            }
            let (var_name, explicit_ty) = local_binding_pat(&local.pat)?;
            let var_ty = explicit_ty
                .or_else(|| self.infer_expr_ty(&init.expr))
                .or_else(|| self.infer_local_ty_from_rest(&var_name, rest, expected))?;
            let (init_code, actual_ty) = self.translate_expr(&init.expr, Some(var_ty))?;
            if actual_ty != var_ty {
                return None;
            }
            let lean_var = self.bind(var_name, var_ty);
            let rest_code = self.translate_stmts(rest, expected)?;
            return Some(format!(
                "(let {lean_var} : {} := {init_code}; {rest_code})",
                var_ty.lean_name()
            ));
        }

        // 2. Early-return guard statement: `if cond { return val; } rest`
        if let syn::Stmt::Expr(syn::Expr::If(expr_if), _) = first
            && expr_if.else_branch.is_none()
            && let Some(ret_expr) = extract_single_return_from_block(&expr_if.then_branch)
        {
            let (cond_code, cond_ty) = self.translate_expr(&expr_if.cond, Some(ScalarTy::Bool))?;
            if cond_ty != ScalarTy::Bool {
                return None;
            }
            let (ret_code, ret_ty) = self.translate_expr(ret_expr, Some(self.fn_ret_ty))?;
            if ret_ty != expected {
                return None;
            }
            let rest_code = self.translate_stmts(rest, expected)?;
            return Some(format!("(if {cond_code} then {ret_code} else {rest_code})"));
        }

        None
    }

    fn translate_tail_stmt(&mut self, stmt: &syn::Stmt, expected: ScalarTy) -> Option<String> {
        match stmt {
            syn::Stmt::Expr(syn::Expr::Return(ret), _) => {
                let expr = ret.expr.as_deref()?;
                let (code, ty) = self.translate_expr(expr, Some(self.fn_ret_ty))?;
                if ty != expected {
                    return None;
                }
                Some(code)
            }
            syn::Stmt::Expr(syn::Expr::If(expr_if), Some(_)) => {
                // `if c { return a; } else { return b; };` at tail
                let (_, else_expr) = expr_if.else_branch.as_ref()?;
                let (cond_code, cond_ty) =
                    self.translate_expr(&expr_if.cond, Some(ScalarTy::Bool))?;
                if cond_ty != ScalarTy::Bool {
                    return None;
                }
                let then_code = self.translate_block(&expr_if.then_branch, expected)?;
                let (else_code, else_ty) = self.translate_expr(else_expr, Some(expected))?;
                if else_ty != expected {
                    return None;
                }
                Some(format!(
                    "(if {cond_code} then {then_code} else {else_code})"
                ))
            }
            syn::Stmt::Expr(expr, None) => {
                let (code, ty) = self.translate_expr(expr, Some(expected))?;
                if ty != expected {
                    return None;
                }
                Some(code)
            }
            _ => None,
        }
    }

    fn translate_expr(
        &mut self,
        expr: &syn::Expr,
        expected: Option<ScalarTy>,
    ) -> Option<(String, ScalarTy)> {
        match expr {
            syn::Expr::Paren(p) => self.translate_expr(&p.expr, expected),
            syn::Expr::Group(g) => self.translate_expr(&g.expr, expected),
            syn::Expr::Block(eb) if eb.label.is_none() => {
                let ty = expected.or_else(|| self.infer_block_ty(&eb.block))?;
                let code = self.translate_block(&eb.block, ty)?;
                Some((code, ty))
            }
            syn::Expr::Return(ret) => {
                let inner = ret.expr.as_deref()?;
                let (code, ty) = self.translate_expr(inner, Some(self.fn_ret_ty))?;
                if let Some(exp) = expected
                    && exp != ty
                {
                    return None;
                }
                Some((code, ty))
            }
            syn::Expr::Lit(el) => self.translate_lit(&el.lit, expected),
            syn::Expr::Path(ep) if ep.qself.is_none() => {
                let ident = ep.path.get_ident()?.to_string();
                let binding = self.lookup(&ident)?;
                if let Some(exp) = expected
                    && exp != binding.ty
                {
                    return None;
                }
                Some((binding.lean_name.clone(), binding.ty))
            }
            syn::Expr::Unary(u) => self.translate_unary(u, expected),
            syn::Expr::Binary(b) => self.translate_binary(b, expected),
            syn::Expr::Cast(c) => self.translate_cast(c, expected),
            syn::Expr::If(ie) => self.translate_if(ie, expected),
            syn::Expr::Match(em) => self.translate_match(em, expected),
            syn::Expr::MethodCall(mc) => self.translate_wrapping_method(mc, expected),
            _ => None,
        }
    }

    fn translate_lit(
        &self,
        lit: &syn::Lit,
        expected: Option<ScalarTy>,
    ) -> Option<(String, ScalarTy)> {
        match lit {
            syn::Lit::Bool(lb) => {
                if let Some(exp) = expected
                    && exp != ScalarTy::Bool
                {
                    return None;
                }
                let s = if lb.value { "true" } else { "false" };
                Some((s.to_owned(), ScalarTy::Bool))
            }
            syn::Lit::Byte(lb) => {
                if let Some(exp) = expected
                    && exp != ScalarTy::U8
                {
                    return None;
                }
                let val = i128::from(lb.value());
                Some((ScalarTy::U8.emit_int_lit(val)?, ScalarTy::U8))
            }
            syn::Lit::Int(li) => {
                let suffix = li.suffix();
                let ty = if suffix.is_empty() {
                    expected?
                } else {
                    let parsed = ScalarTy::from_name(suffix)?;
                    if let Some(exp) = expected
                        && exp != parsed
                    {
                        return None;
                    }
                    parsed
                };
                if !ty.is_int() {
                    return None;
                }
                let val: i128 = li.base10_parse().ok()?;
                Some((ty.emit_int_lit(val)?, ty))
            }
            _ => None,
        }
    }

    fn translate_unary(
        &mut self,
        unary: &syn::ExprUnary,
        expected: Option<ScalarTy>,
    ) -> Option<(String, ScalarTy)> {
        match unary.op {
            syn::UnOp::Not(_) => {
                let (inner_code, inner_ty) = self.translate_expr(&unary.expr, expected)?;
                if let Some(exp) = expected
                    && exp != inner_ty
                {
                    return None;
                }
                if inner_ty == ScalarTy::Bool {
                    Some((format!("(!{inner_code})"), ScalarTy::Bool))
                } else {
                    Some((format!("(~~~{inner_code})"), inner_ty))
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
                    let ty = if suffix.is_empty() {
                        expected?
                    } else {
                        let parsed = ScalarTy::from_name(suffix)?;
                        if let Some(exp) = expected
                            && exp != parsed
                        {
                            return None;
                        }
                        parsed
                    };
                    if !ty.is_signed() {
                        return None;
                    }
                    let mag: i128 = li.base10_parse().ok()?;
                    let neg_val = mag.checked_neg()?;
                    return Some((ty.emit_int_lit(neg_val)?, ty));
                }

                let (inner_code, inner_ty) = self.translate_expr(&unary.expr, expected)?;
                if !inner_ty.is_signed() {
                    return None;
                }
                if let Some(exp) = expected
                    && exp != inner_ty
                {
                    return None;
                }
                Some((format!("(-{inner_code})"), inner_ty))
            }
            _ => None,
        }
    }

    fn translate_binary(
        &mut self,
        bin: &syn::ExprBinary,
        expected: Option<ScalarTy>,
    ) -> Option<(String, ScalarTy)> {
        match bin.op {
            syn::BinOp::And(_) | syn::BinOp::Or(_) => {
                if let Some(exp) = expected
                    && exp != ScalarTy::Bool
                {
                    return None;
                }
                let (l_code, l_ty) = self.translate_expr(&bin.left, Some(ScalarTy::Bool))?;
                let (r_code, r_ty) = self.translate_expr(&bin.right, Some(ScalarTy::Bool))?;
                if l_ty != ScalarTy::Bool || r_ty != ScalarTy::Bool {
                    return None;
                }
                let op = if matches!(bin.op, syn::BinOp::And(_)) {
                    "&&"
                } else {
                    "||"
                };
                Some((format!("({l_code} {op} {r_code})"), ScalarTy::Bool))
            }
            syn::BinOp::Eq(_)
            | syn::BinOp::Ne(_)
            | syn::BinOp::Lt(_)
            | syn::BinOp::Le(_)
            | syn::BinOp::Gt(_)
            | syn::BinOp::Ge(_) => {
                if let Some(exp) = expected
                    && exp != ScalarTy::Bool
                {
                    return None;
                }
                let operand_ty = self
                    .infer_expr_ty(&bin.left)
                    .or_else(|| self.infer_expr_ty(&bin.right))?;
                let (l_code, l_ty) = self.translate_expr(&bin.left, Some(operand_ty))?;
                let (r_code, r_ty) = self.translate_expr(&bin.right, Some(operand_ty))?;
                if l_ty != operand_ty || r_ty != operand_ty {
                    return None;
                }
                let rendered = emit_comparison(bin.op, operand_ty, &l_code, &r_code)?;
                Some((rendered, ScalarTy::Bool))
            }
            syn::BinOp::Shl(_) | syn::BinOp::Shr(_) => {
                let lhs_ty = expected.or_else(|| self.infer_expr_ty(&bin.left))?;
                if !lhs_ty.is_int() {
                    return None;
                }
                let (l_code, l_ty) = self.translate_expr(&bin.left, Some(lhs_ty))?;
                if l_ty != lhs_ty {
                    return None;
                }
                // Rust allows shifts by any integer type; Lean requires matching RHS type.
                let rhs_hint = self.infer_expr_ty(&bin.right).unwrap_or(lhs_ty);
                let (r_code, r_ty) = self.translate_expr(&bin.right, Some(rhs_hint))?;
                if !r_ty.is_int() {
                    return None;
                }
                let rhs_aligned = ScalarTy::emit_cast(&r_code, r_ty, lhs_ty)?;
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
                    .or_else(|| self.infer_expr_ty(&bin.left))
                    .or_else(|| self.infer_expr_ty(&bin.right))?;
                if !ty.is_int() {
                    return None;
                }
                let (l_code, l_ty) = self.translate_expr(&bin.left, Some(ty))?;
                let (r_code, r_ty) = self.translate_expr(&bin.right, Some(ty))?;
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
                    .or_else(|| self.infer_expr_ty(&bin.left))
                    .or_else(|| self.infer_expr_ty(&bin.right))?;
                let (l_code, l_ty) = self.translate_expr(&bin.left, Some(ty))?;
                let (r_code, r_ty) = self.translate_expr(&bin.right, Some(ty))?;
                if l_ty != ty || r_ty != ty {
                    return None;
                }
                if ty == ScalarTy::Bool {
                    let rendered = match bin.op {
                        syn::BinOp::BitAnd(_) => format!("({l_code} && {r_code})"),
                        syn::BinOp::BitOr(_) => format!("({l_code} || {r_code})"),
                        syn::BinOp::BitXor(_) => format!("(xor {l_code} {r_code})"),
                        _ => return None,
                    };
                    Some((rendered, ScalarTy::Bool))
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

    fn translate_cast(
        &mut self,
        cast: &syn::ExprCast,
        expected: Option<ScalarTy>,
    ) -> Option<(String, ScalarTy)> {
        let dst_ty = ScalarTy::from_syn(&cast.ty)?;
        if let Some(exp) = expected
            && exp != dst_ty
        {
            return None;
        }
        let src_hint = self.infer_expr_ty(&cast.expr).or(Some(dst_ty));
        let (inner_code, src_ty) = self.translate_expr(&cast.expr, src_hint)?;
        let cast_code = ScalarTy::emit_cast(&inner_code, src_ty, dst_ty)?;
        Some((cast_code, dst_ty))
    }

    fn translate_if(
        &mut self,
        if_expr: &syn::ExprIf,
        expected: Option<ScalarTy>,
    ) -> Option<(String, ScalarTy)> {
        let (_, else_expr) = if_expr.else_branch.as_ref()?;
        let (cond_code, cond_ty) = self.translate_expr(&if_expr.cond, Some(ScalarTy::Bool))?;
        if cond_ty != ScalarTy::Bool {
            return None;
        }
        let branch_ty = expected
            .or_else(|| self.infer_block_ty(&if_expr.then_branch))
            .or_else(|| self.infer_expr_ty(else_expr))?;
        let then_code = self.translate_block(&if_expr.then_branch, branch_ty)?;
        let (else_code, else_ty) = self.translate_expr(else_expr, Some(branch_ty))?;
        if else_ty != branch_ty {
            return None;
        }
        Some((
            format!("(if {cond_code} then {then_code} else {else_code})"),
            branch_ty,
        ))
    }

    fn translate_match(
        &mut self,
        expr_match: &syn::ExprMatch,
        expected: Option<ScalarTy>,
    ) -> Option<(String, ScalarTy)> {
        if expr_match.arms.is_empty() {
            return None;
        }
        let scrut_ty = self.infer_expr_ty(&expr_match.expr)?;
        let (scrut_code, actual_scrut_ty) =
            self.translate_expr(&expr_match.expr, Some(scrut_ty))?;
        if actual_scrut_ty != scrut_ty {
            return None;
        }
        let arm_ty = expected.or_else(|| {
            expr_match
                .arms
                .iter()
                .find_map(|arm| self.infer_expr_ty(&arm.body))
        })?;

        let scrut_var = self.fresh_temp("m");
        let mut conditional_arms: Vec<(String, String)> = Vec::new();
        let mut fallback_body: Option<String> = None;
        let mut covered_bool_true = false;
        let mut covered_bool_false = false;

        for arm in &expr_match.arms {
            if arm.guard.is_some() {
                return None;
            }
            match classify_match_pat(&arm.pat, scrut_ty, &scrut_var)? {
                MatchPatKind::Wildcard => {
                    let (body_code, body_ty) = self.translate_expr(&arm.body, Some(arm_ty))?;
                    if body_ty != arm_ty {
                        return None;
                    }
                    fallback_body = Some(body_code);
                    break;
                }
                MatchPatKind::Ident(rust_ident) => {
                    self.push_scope();
                    let lean_var = self.bind(rust_ident, scrut_ty);
                    let body_res = self.translate_expr(&arm.body, Some(arm_ty));
                    self.pop_scope();
                    let (body_code, body_ty) = body_res?;
                    if body_ty != arm_ty {
                        return None;
                    }
                    fallback_body = Some(format!(
                        "(let {lean_var} : {} := {scrut_var}; {body_code})",
                        scrut_ty.lean_name()
                    ));
                    break;
                }
                MatchPatKind::Cond {
                    cond,
                    bool_true,
                    bool_false,
                } => {
                    covered_bool_true |= bool_true;
                    covered_bool_false |= bool_false;
                    let (body_code, body_ty) = self.translate_expr(&arm.body, Some(arm_ty))?;
                    if body_ty != arm_ty {
                        return None;
                    }
                    conditional_arms.push((cond, body_code));
                }
            }
        }

        let mut chain = match fallback_body {
            Some(fb) => fb,
            None if scrut_ty == ScalarTy::Bool && covered_bool_true && covered_bool_false => {
                // Exhaustive `match b { true => ..., false => ... }` without wildcard.
                conditional_arms.pop()?.1
            }
            None => return None,
        };

        for (cond, body) in conditional_arms.into_iter().rev() {
            chain = format!("(if {cond} then {body} else {chain})");
        }

        Some((
            format!(
                "(let {scrut_var} : {} := {scrut_code}; {chain})",
                scrut_ty.lean_name()
            ),
            arm_ty,
        ))
    }

    fn translate_wrapping_method(
        &mut self,
        mc: &syn::ExprMethodCall,
        expected: Option<ScalarTy>,
    ) -> Option<(String, ScalarTy)> {
        if mc.turbofish.is_some() {
            return None;
        }
        let method = mc.method.to_string();
        let ty = expected.or_else(|| self.infer_expr_ty(&mc.receiver))?;
        if !ty.is_int() {
            return None;
        }
        let (recv_code, recv_ty) = self.translate_expr(&mc.receiver, Some(ty))?;
        if recv_ty != ty {
            return None;
        }
        match method.as_str() {
            "wrapping_neg" if mc.args.is_empty() => {
                if ty.is_signed() {
                    Some((format!("(-{recv_code})"), ty))
                } else {
                    Some((format!("((0 : {}) - {recv_code})", ty.lean_name()), ty))
                }
            }
            "wrapping_add" | "wrapping_sub" | "wrapping_mul" if mc.args.len() == 1 => {
                let (arg_code, arg_ty) = self.translate_expr(&mc.args[0], Some(ty))?;
                if arg_ty != ty {
                    return None;
                }
                let op = match method.as_str() {
                    "wrapping_add" => "+",
                    "wrapping_sub" => "-",
                    "wrapping_mul" => "*",
                    _ => return None,
                };
                Some((format!("({recv_code} {op} {arg_code})"), ty))
            }
            _ => None,
        }
    }
}

enum MatchPatKind {
    Wildcard,
    Ident(String),
    Cond {
        cond: String,
        bool_true: bool,
        bool_false: bool,
    },
}

fn classify_match_pat(pat: &syn::Pat, scrut_ty: ScalarTy, scrut_var: &str) -> Option<MatchPatKind> {
    match pat {
        syn::Pat::Paren(pp) => classify_match_pat(&pp.pat, scrut_ty, scrut_var),
        syn::Pat::Wild(_) => Some(MatchPatKind::Wildcard),
        syn::Pat::Ident(pi)
            if pi.by_ref.is_none() && pi.mutability.is_none() && pi.subpat.is_none() =>
        {
            Some(MatchPatKind::Ident(pi.ident.to_string()))
        }
        syn::Pat::Lit(pl) => {
            let (lit_code, bool_true, bool_false) = match (&pl.lit, scrut_ty) {
                (syn::Lit::Bool(lb), ScalarTy::Bool) => {
                    let s = if lb.value { "true" } else { "false" };
                    (s.to_owned(), lb.value, !lb.value)
                }
                (syn::Lit::Byte(lb), ScalarTy::U8) => (
                    ScalarTy::U8.emit_int_lit(i128::from(lb.value()))?,
                    false,
                    false,
                ),
                (syn::Lit::Int(li), ty) if ty.is_int() => {
                    let suffix = li.suffix();
                    if !suffix.is_empty() && ScalarTy::from_name(suffix) != Some(ty) {
                        return None;
                    }
                    let val: i128 = li.base10_parse().ok()?;
                    (ty.emit_int_lit(val)?, false, false)
                }
                _ => return None,
            };
            Some(MatchPatKind::Cond {
                cond: format!("({scrut_var} == {lit_code})"),
                bool_true,
                bool_false,
            })
        }
        syn::Pat::Range(pr) => {
            if !scrut_ty.is_int() {
                return None;
            }
            let start = pr.start.as_deref()?;
            let end = pr.end.as_deref()?;
            let lo = eval_const_int_pat_expr(start, scrut_ty)?;
            let hi = eval_const_int_pat_expr(end, scrut_ty)?;
            let hi_op = match pr.limits {
                syn::RangeLimits::Closed(_) => "<=",
                syn::RangeLimits::HalfOpen(_) => "<",
            };
            Some(MatchPatKind::Cond {
                cond: format!("(({scrut_var} >= {lo}) && ({scrut_var} {hi_op} {hi}))"),
                bool_true: false,
                bool_false: false,
            })
        }
        syn::Pat::Or(po) => {
            if po.cases.is_empty() {
                return None;
            }
            let mut conds = Vec::with_capacity(po.cases.len());
            let mut bool_true = false;
            let mut bool_false = false;
            for case in &po.cases {
                match classify_match_pat(case, scrut_ty, scrut_var)? {
                    MatchPatKind::Cond {
                        cond,
                        bool_true: bt,
                        bool_false: bf,
                    } => {
                        bool_true |= bt;
                        bool_false |= bf;
                        conds.push(cond);
                    }
                    MatchPatKind::Wildcard | MatchPatKind::Ident(_) => return None,
                }
            }
            Some(MatchPatKind::Cond {
                cond: format!("({})", conds.join(" || ")),
                bool_true,
                bool_false,
            })
        }
        _ => None,
    }
}

fn eval_const_int_pat_expr(expr: &syn::Expr, ty: ScalarTy) -> Option<String> {
    match strip_parens_expr(expr) {
        syn::Expr::Lit(el) => match (&el.lit, ty) {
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

/// Emit a Lean 4 comparison returning `Bool` in the exact `bv_decide`-native fragment.
///
/// Key Lean 4.36.0 `bv_decide` invariants:
/// - `!=` is emitted as `!(lhs == rhs)` because `bv_decide` abstracts `bne` on `Int*`/`UInt*`.
/// - `Bool` ordering (`<`, `<=`, `>`, `>=`) is lowered directly to propositional connectives
///   (`false < true`) because `bv_decide` abstracts `decide (a < b)` on `Bool`.
fn emit_comparison(op: syn::BinOp, ty: ScalarTy, lhs: &str, rhs: &str) -> Option<String> {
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

fn is_ident_expr(expr: &syn::Expr, name: &str) -> bool {
    matches!(
        strip_parens_expr(expr),
        syn::Expr::Path(ep) if ep.qself.is_none() && ep.path.is_ident(name)
    )
}

// ---------------------------------------------------------------------------
// Public Synthesis API
// ---------------------------------------------------------------------------

fn render_lean_equiv_body(
    left: &syn::ItemFn,
    right: &syn::ItemFn,
    theorem_name: &str,
) -> Option<String> {
    let (left_params, left_ret) = extract_scalar_sig(left)?;
    let (right_params, right_ret) = extract_scalar_sig(right)?;
    if left_ret != right_ret || left_params.len() != right_params.len() {
        return None;
    }
    for ((_, lt), (_, rt)) in left_params.iter().zip(&right_params) {
        if lt != rt {
            return None;
        }
    }

    let mut left_tr = LeanTranslator::new(left_ret);
    let mut left_lean_params = Vec::with_capacity(left_params.len());
    for (name, ty) in &left_params {
        let lname = left_tr.bind(name.clone(), *ty);
        left_lean_params.push(format!("({lname} : {})", ty.lean_name()));
    }
    let left_body = left_tr.translate_block(&left.block, left_ret)?;

    let mut right_tr = LeanTranslator::new(right_ret);
    let mut right_lean_params = Vec::with_capacity(right_params.len());
    for (name, ty) in &right_params {
        let lname = right_tr.bind(name.clone(), *ty);
        right_lean_params.push(format!("({lname} : {})", ty.lean_name()));
    }
    let right_body = right_tr.translate_block(&right.block, right_ret)?;

    let thm_ident = sanitize_lean_ident(theorem_name);
    let ret_lean = left_ret.lean_name();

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
        .map(|(idx, (_, ty))| format!("(arg_{idx} : {})", ty.lean_name()))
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
    let _ = writeln!(body, "def __vein_left{left_sig_args} : {ret_lean} :=");
    let _ = writeln!(body, "  {left_body}\n");
    let _ = writeln!(body, "def __vein_right{right_sig_args} : {ret_lean} :=");
    let _ = writeln!(body, "  {right_body}\n");
    let _ = writeln!(body, "theorem {thm_ident}{proof_param_clause} :");
    let _ = writeln!(body, "    {left_call} = {right_call} := by");
    let _ = writeln!(body, "  unfold __vein_left __vein_right");
    let _ = writeln!(body, "  first");
    let _ = writeln!(body, "  | rfl");
    let _ = writeln!(body, "  | ac_rfl");
    let _ = writeln!(body, "  | grind");
    let _ = writeln!(body, "  | decide");
    let _ = writeln!(body, "  | bv_decide (config := {{ acNf := true }})");
    let _ = writeln!(body, "  | bv_decide");
    let _ = writeln!(body, "  | omega");
    let _ = writeln!(body, "  | simp");

    // Fail-closed self-audit: never emit a proof containing `sorry`/`admit`/`axiom`.
    check_lean_proof_soundness_tokens(&body).ok()?;
    Some(body)
}

/// Synthesize a standalone, self-contained Lean 4 equivalence theorem proving
/// `∀ args, __vein_left args = __vein_right args` for two pure scalar Rust functions.
///
/// The emitted file imports `Std.Tactic.BVDecide`, compiles with zero warnings/errors on
/// Lean 4, and contains zero `sorry` and zero `axiom`.
pub fn synthesize_lean_equiv_theorem(left: &syn::ItemFn, right: &syn::ItemFn) -> Option<String> {
    let left_name = sanitize_lean_ident(&left.sig.ident.to_string());
    let right_name = sanitize_lean_ident(&right.sig.ident.to_string());
    let theorem_name = format!("vein_equiv_{left_name}_{right_name}");
    synthesize_lean_equiv_theorem_named(left, right, &theorem_name)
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
    let body = render_lean_equiv_body(left, right, theorem_name)?;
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
    fn fails_closed_on_impure_references_generics_mismatched_sigs_and_loops() {
        let ref_fn = parse_fn("pub fn f(s: &str) -> bool { s.is_empty() }");
        assert!(synthesize_lean_equiv_theorem(&ref_fn, &ref_fn).is_none());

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
