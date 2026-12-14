//! Pure, zero-I/O Kani differential equivalence & panic-freedom harness synthesizer.
//!
//! Synthesizes self-contained `#![cfg(kani)]` bounded model-checking harnesses proving
//! both value equivalence (`assert_eq!(l, r)`) and identical panic-freedom between two
//! Rust functions (`__vein_left` and `__vein_right`), including allocating, `std`, or
//! potentially-panicking implementations outside Lean 4's pure `#![no_std]` fragment.
//!
//! Also emits deterministic JSON validation manifests consumable by
//! `compiler-lab validate vein-equiv`.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use proc_macro2::{Ident, Span, TokenStream, TokenTree};
use quote::ToTokens;
use syn::ext::IdentExt;

use super::diff_proof::has_disallowed_cfg_or_unsafe;

/// Schema version for `compiler-lab validate vein-equiv` JSON manifests.
pub const COMPILER_LAB_EQUIV_SCHEMA_VERSION: u32 = 1;

/// Primitive scalar parameter types supported directly via `kani::any()`.
const KANI_SCALAR_TYPES: &[&str] = &[
    "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128", "usize", "isize", "bool",
    "char",
];

/// Synthesized `#![cfg(kani)]` bounded differential equivalence harness.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct KaniEquivHarness {
    pub harness_name: String,
    pub left_symbol: String,
    pub right_symbol: String,
    pub rust_source: String,
    pub bounded_len: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KaniParamType {
    Scalar(&'static str),
    StrRef,
    ByteSliceRef,
}

impl KaniParamType {
    fn from_syn(ty: &syn::Type) -> Option<Self> {
        match ty {
            syn::Type::Reference(r) => {
                if r.mutability.is_some() {
                    return None;
                }
                if let Some(lt) = &r.lifetime
                    && lt.ident != "static"
                {
                    return None;
                }
                match r.elem.as_ref() {
                    syn::Type::Path(tp) if tp.qself.is_none() && tp.path.is_ident("str") => {
                        Some(Self::StrRef)
                    }
                    syn::Type::Slice(sl) => match sl.elem.as_ref() {
                        syn::Type::Path(tp) if tp.qself.is_none() && tp.path.is_ident("u8") => {
                            Some(Self::ByteSliceRef)
                        }
                        _ => None,
                    },
                    _ => None,
                }
            }
            syn::Type::Path(tp) if tp.qself.is_none() => {
                let name = tp.path.get_ident()?.to_string();
                KANI_SCALAR_TYPES
                    .iter()
                    .copied()
                    .find(|&s| s == name)
                    .map(Self::Scalar)
            }
            _ => None,
        }
    }
}

/// Canonical structural representation of a deterministic `PartialEq + Debug` return type.
#[derive(Debug, Clone, PartialEq, Eq)]
enum KaniReturnType {
    Unit,
    Scalar(&'static str),
    String,
    StrRef,
    ByteSliceRef,
    Option(Box<KaniReturnType>),
    Vec(Box<KaniReturnType>),
    Result(Box<KaniReturnType>, Box<KaniReturnType>),
    Tuple(Vec<KaniReturnType>),
}

impl KaniReturnType {
    fn from_return(output: &syn::ReturnType) -> Option<Self> {
        match output {
            syn::ReturnType::Default => Some(Self::Unit),
            syn::ReturnType::Type(_, ty) => Self::from_syn(ty),
        }
    }

    fn from_syn(ty: &syn::Type) -> Option<Self> {
        match ty {
            syn::Type::Paren(p) => Self::from_syn(&p.elem),
            syn::Type::Group(g) => Self::from_syn(&g.elem),
            syn::Type::Tuple(t) => {
                if t.elems.is_empty() {
                    return Some(Self::Unit);
                }
                let mut elems = Vec::with_capacity(t.elems.len());
                for elem in &t.elems {
                    elems.push(Self::from_syn(elem)?);
                }
                Some(Self::Tuple(elems))
            }
            syn::Type::Reference(r) => {
                if r.mutability.is_some() {
                    return None;
                }
                if let Some(lt) = &r.lifetime
                    && lt.ident != "static"
                {
                    return None;
                }
                match r.elem.as_ref() {
                    syn::Type::Path(tp) if tp.qself.is_none() && tp.path.is_ident("str") => {
                        Some(Self::StrRef)
                    }
                    syn::Type::Slice(sl) => match sl.elem.as_ref() {
                        syn::Type::Path(tp) if tp.qself.is_none() && tp.path.is_ident("u8") => {
                            Some(Self::ByteSliceRef)
                        }
                        _ => None,
                    },
                    _ => None,
                }
            }
            syn::Type::Path(tp) if tp.qself.is_none() => {
                let seg = tp.path.segments.last()?;
                let prefix_ok = match tp.path.segments.len() {
                    1 => tp.path.leading_colon.is_none(),
                    2 | 3 => {
                        let first = tp.path.segments.first()?.ident.to_string();
                        matches!(first.as_str(), "core" | "alloc" | "std")
                    }
                    _ => false,
                };
                if !prefix_ok {
                    return None;
                }
                let name = seg.ident.to_string();
                if let Some(scalar) = KANI_SCALAR_TYPES.iter().copied().find(|&s| s == name) {
                    return matches!(seg.arguments, syn::PathArguments::None)
                        .then_some(Self::Scalar(scalar));
                }
                match name.as_str() {
                    "String" => {
                        matches!(seg.arguments, syn::PathArguments::None).then_some(Self::String)
                    }
                    "Option" => {
                        let inner = single_type_arg(&seg.arguments)?;
                        Some(Self::Option(Box::new(Self::from_syn(inner)?)))
                    }
                    "Vec" => {
                        let inner = single_type_arg(&seg.arguments)?;
                        Some(Self::Vec(Box::new(Self::from_syn(inner)?)))
                    }
                    "Result" => {
                        let (ok, err) = two_type_args(&seg.arguments)?;
                        Some(Self::Result(
                            Box::new(Self::from_syn(ok)?),
                            Box::new(Self::from_syn(err)?),
                        ))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

fn single_type_arg(args: &syn::PathArguments) -> Option<&syn::Type> {
    let syn::PathArguments::AngleBracketed(ab) = args else {
        return None;
    };
    if ab.args.len() != 1 {
        return None;
    }
    match ab.args.first()? {
        syn::GenericArgument::Type(t) => Some(t),
        _ => None,
    }
}

fn two_type_args(args: &syn::PathArguments) -> Option<(&syn::Type, &syn::Type)> {
    let syn::PathArguments::AngleBracketed(ab) = args else {
        return None;
    };
    if ab.args.len() != 2 {
        return None;
    }
    match (ab.args.first()?, ab.args.get(1)?) {
        (syn::GenericArgument::Type(a), syn::GenericArgument::Type(b)) => Some((a, b)),
        _ => None,
    }
}

fn stream_mentions_ident(stream: TokenStream, target: &str) -> bool {
    for tree in stream {
        match tree {
            TokenTree::Ident(id) if id == target => return true,
            TokenTree::Group(g) if stream_mentions_ident(g.stream(), target) => return true,
            _ => {}
        }
    }
    false
}

fn extract_kani_sig(func: &syn::ItemFn) -> Option<(Vec<KaniParamType>, KaniReturnType)> {
    if has_disallowed_cfg_or_unsafe(func, true) {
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
    let fn_name = sig.ident.unraw().to_string();
    if stream_mentions_ident(func.block.to_token_stream(), &fn_name) {
        return None;
    }
    let ret = KaniReturnType::from_return(&sig.output)?;
    let mut params = Vec::with_capacity(sig.inputs.len());
    for input in &sig.inputs {
        let syn::FnArg::Typed(pt) = input else {
            return None;
        };
        let mut pat = pt.pat.as_ref();
        while let syn::Pat::Paren(pp) = pat {
            pat = &pp.pat;
        }
        let syn::Pat::Ident(pi) = pat else {
            return None;
        };
        if pi.by_ref.is_some() || pi.subpat.is_some() {
            return None;
        }
        params.push(KaniParamType::from_syn(&pt.ty)?);
    }
    Some((params, ret))
}

fn sanitize_harness_segment(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push('_');
        }
    }
    let trimmed = out.trim_matches('_');
    if trimmed.is_empty() {
        "fn".to_owned()
    } else {
        trimmed.to_owned()
    }
}

fn render_renamed_fn(func: &syn::ItemFn, new_name: &str) -> String {
    let mut cloned = func.clone();
    cloned.attrs.clear();
    cloned.vis = syn::Visibility::Inherited;
    cloned.sig.ident = Ident::new(new_name, Span::call_site());
    cloned.to_token_stream().to_string()
}

/// Synthesize a self-contained `#![cfg(kani)]` differential equivalence and panic-freedom
/// harness for `left` and `right` bounded to slices/strings of length `<= max_slice_len`.
///
/// Returns `None` (fail-closed) when signatures do not match, when either function uses
/// `unsafe`, `async`, `extern`, generics, `#[cfg]`, self-recursion, or unsupported types,
/// or when the generated harness does not parse cleanly with `syn::parse_file`.
pub fn synthesize_kani_equiv_harness(
    left: &syn::ItemFn,
    right: &syn::ItemFn,
    max_slice_len: usize,
) -> Option<KaniEquivHarness> {
    let (left_params, left_ret) = extract_kani_sig(left)?;
    let (right_params, right_ret) = extract_kani_sig(right)?;
    if left_params != right_params || left_ret != right_ret {
        return None;
    }

    let left_symbol = left.sig.ident.unraw().to_string();
    let right_symbol = right.sig.ident.unraw().to_string();
    let harness_name = format!(
        "kani_equiv_{}_{}",
        sanitize_harness_segment(&left_symbol),
        sanitize_harness_segment(&right_symbol),
    );
    if syn::parse_str::<Ident>(&harness_name).is_err() {
        return None;
    }

    let left_rendered = render_renamed_fn(left, "__vein_left");
    let right_rendered = render_renamed_fn(right, "__vein_right");

    let unwind_bound = max_slice_len.saturating_add(2).max(2);

    let mut out = String::new();
    let _ = writeln!(out, "#![cfg(kani)]");
    let _ = writeln!(out);
    let _ = writeln!(out, "{left_rendered}");
    let _ = writeln!(out);
    let _ = writeln!(out, "{right_rendered}");
    let _ = writeln!(out);
    let _ = writeln!(out, "#[kani::proof]");
    let _ = writeln!(out, "#[kani::unwind({unwind_bound})]");
    let _ = writeln!(out, "fn {harness_name}() {{");

    let mut call_args = Vec::with_capacity(left_params.len());
    for (idx, param_ty) in left_params.iter().enumerate() {
        let arg = format!("arg_{idx}");
        match *param_ty {
            KaniParamType::Scalar(ty_name) => {
                let _ = writeln!(out, "    let {arg}: {ty_name} = kani::any();");
            }
            KaniParamType::ByteSliceRef => {
                let _ = writeln!(
                    out,
                    "    let {arg}_buf: [u8; {max_slice_len}] = kani::any();"
                );
                let _ = writeln!(out, "    let {arg}_len: usize = kani::any();");
                let _ = writeln!(out, "    kani::assume({arg}_len <= {max_slice_len});");
                let _ = writeln!(out, "    let {arg}: &[u8] = &{arg}_buf[..{arg}_len];");
            }
            KaniParamType::StrRef => {
                let _ = writeln!(
                    out,
                    "    let {arg}_buf: [u8; {max_slice_len}] = kani::any();"
                );
                let _ = writeln!(out, "    let {arg}_len: usize = kani::any();");
                let _ = writeln!(out, "    kani::assume({arg}_len <= {max_slice_len});");
                let _ = writeln!(
                    out,
                    "    let {arg}_utf8 = core::str::from_utf8(&{arg}_buf[..{arg}_len]);"
                );
                let _ = writeln!(out, "    kani::assume({arg}_utf8.is_ok());");
                let _ = writeln!(out, "    let {arg}: &str = match {arg}_utf8 {{");
                let _ = writeln!(out, "        Ok(s) => s,");
                let _ = writeln!(out, "        Err(_) => return,");
                let _ = writeln!(out, "    }};");
            }
        }
        call_args.push(arg);
    }

    let args_joined = call_args.join(", ");
    let _ = writeln!(out, "    let l = __vein_left({args_joined});");
    let _ = writeln!(out, "    let r = __vein_right({args_joined});");
    let _ = writeln!(out, "    assert_eq!(l, r);");
    let _ = writeln!(out, "}}");

    // Fail closed: synthesized Rust harness must parse cleanly.
    syn::parse_file(&out).ok()?;

    Some(KaniEquivHarness {
        harness_name,
        left_symbol,
        right_symbol,
        rust_source: out,
        bounded_len: max_slice_len,
    })
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct CompilerLabEquivPair {
    left: String,
    right: String,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct CompilerLabEquivManifest {
    schema_version: u32,
    validator: &'static str,
    cert_path: String,
    harness_paths: Vec<String>,
    pairs: Vec<CompilerLabEquivPair>,
    manifest_blake3: String,
}

/// Synthesize a [`KaniEquivHarness`] directly from raw Rust file sources and symbol names
/// (convenience entry point for CLI adapters that do not depend on `syn`).
pub fn synthesize_kani_equiv_harness_from_sources(
    left_source: &str,
    left_symbol: &str,
    right_source: &str,
    right_symbol: &str,
    max_slice_len: usize,
) -> Option<KaniEquivHarness> {
    fn find_fn<'a>(items: &'a [syn::Item], target: &str) -> Option<&'a syn::ItemFn> {
        let leaf = target.rsplit("::").next().unwrap_or(target);
        for item in items {
            match item {
                syn::Item::Fn(func) if func.sig.ident.unraw() == leaf => return Some(func),
                syn::Item::Mod(m) => {
                    if let Some((_, inner)) = &m.content
                        && let Some(found) = find_fn(inner, target)
                    {
                        return Some(found);
                    }
                }
                _ => {}
            }
        }
        None
    }
    let left_file = syn::parse_file(left_source).ok()?;
    let right_file = syn::parse_file(right_source).ok()?;
    let left_fn = find_fn(&left_file.items, left_symbol)?;
    let right_fn = find_fn(&right_file.items, right_symbol)?;
    synthesize_kani_equiv_harness(left_fn, right_fn, max_slice_len)
}

/// Emit a deterministic JSON manifest consumable by `compiler-lab validate vein-equiv`.
pub fn synthesize_compiler_lab_equiv_manifest(
    cert_path: &str,
    harness_paths: &[String],
    left_right_pairs: &[(String, String)],
) -> String {
    let sorted_harnesses: Vec<String> = harness_paths
        .iter()
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let sorted_pairs: Vec<CompilerLabEquivPair> = left_right_pairs
        .iter()
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|(left, right)| CompilerLabEquivPair { left, right })
        .collect();

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"vein-compiler-lab-equiv-v1\0");
    hasher.update(cert_path.as_bytes());
    hasher.update(b"\0");
    for hp in &sorted_harnesses {
        hasher.update(hp.as_bytes());
        hasher.update(b"\0");
    }
    for pair in &sorted_pairs {
        hasher.update(pair.left.as_bytes());
        hasher.update(b"=");
        hasher.update(pair.right.as_bytes());
        hasher.update(b"\0");
    }
    let manifest_blake3 = hasher.finalize().to_hex().to_string();

    let manifest = CompilerLabEquivManifest {
        schema_version: COMPILER_LAB_EQUIV_SCHEMA_VERSION,
        validator: "vein-equiv",
        cert_path: cert_path.to_owned(),
        harness_paths: sorted_harnesses,
        pairs: sorted_pairs,
        manifest_blake3,
    };
    serde_json::to_string_pretty(&manifest).unwrap_or_else(|_| "{}".to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_fn(src: &str) -> syn::ItemFn {
        syn::parse_str(src).expect("valid rust fn")
    }

    #[test]
    fn synthesizes_valid_kani_harness_for_scalar_params() {
        let left = parse_fn(
            "pub fn clamp_a(x: u128, lo: i64, flag: bool, ch: char) -> usize { if flag && ch.is_ascii() && lo >= 0 { (x as usize).saturating_add(lo as usize) } else { 0 } }",
        );
        let right = parse_fn(
            "fn clamp_b(v: u128, min: i64, ok: bool, c: char) -> usize { if !ok || !c.is_ascii() || min < 0 { 0 } else { (v as usize).saturating_add(min as usize) } }",
        );
        let harness =
            synthesize_kani_equiv_harness(&left, &right, 16).expect("scalar harness must synth");
        assert_eq!(harness.harness_name, "kani_equiv_clamp_a_clamp_b");
        assert_eq!(harness.left_symbol, "clamp_a");
        assert_eq!(harness.right_symbol, "clamp_b");
        assert_eq!(harness.bounded_len, 16);
        assert!(harness.rust_source.starts_with("#![cfg(kani)]"));
        assert!(harness.rust_source.contains("#[kani::proof]"));
        assert!(harness.rust_source.contains("#[kani::unwind(18)]"));
        assert!(
            harness
                .rust_source
                .contains("let arg_0: u128 = kani::any();")
        );
        assert!(
            harness
                .rust_source
                .contains("let arg_1: i64 = kani::any();")
        );
        assert!(
            harness
                .rust_source
                .contains("let arg_2: bool = kani::any();")
        );
        assert!(
            harness
                .rust_source
                .contains("let arg_3: char = kani::any();")
        );
        assert!(
            harness
                .rust_source
                .contains("let l = __vein_left(arg_0, arg_1, arg_2, arg_3);")
        );
        assert!(
            harness
                .rust_source
                .contains("let r = __vein_right(arg_0, arg_1, arg_2, arg_3);")
        );
        assert!(harness.rust_source.contains("assert_eq!(l, r);"));
        syn::parse_file(&harness.rust_source).expect("scalar kani harness must parse as Rust");
    }

    #[test]
    fn synthesizes_valid_kani_harness_for_str_and_allocating_std_functions() {
        let left = parse_fn(
            r#"pub fn normalize_a(s: &str) -> String {
                let mut out = String::new();
                for ch in s.chars() {
                    out.push(ch.to_ascii_lowercase());
                }
                out
            }"#,
        );
        let right = parse_fn(
            r#"pub fn normalize_b(input: &str) -> std::string::String {
                input.to_ascii_lowercase()
            }"#,
        );
        let harness =
            synthesize_kani_equiv_harness(&left, &right, 8).expect("&str harness must synthesize");
        assert_eq!(harness.bounded_len, 8);
        assert!(harness.rust_source.contains("[u8; 8] = kani::any()"));
        assert!(
            harness
                .rust_source
                .contains("core::str::from_utf8(&arg_0_buf[..arg_0_len])")
        );
        assert!(
            harness
                .rust_source
                .contains("kani::assume(arg_0_utf8.is_ok())")
        );
        assert!(harness.rust_source.contains("assert_eq!(l, r);"));
        syn::parse_file(&harness.rust_source).expect("&str kani harness must parse as Rust");
    }

    #[test]
    fn synthesizes_valid_kani_harness_for_byte_slice_params() {
        let left = parse_fn(
            "pub fn sum_a(bytes: &[u8], seed: u8) -> u32 { bytes.iter().fold(seed as u32, |a, b| a.wrapping_add(*b as u32)) }",
        );
        let right = parse_fn(
            "pub fn sum_b(raw: &[u8], init: u8) -> u32 { let mut acc = init as u32; for b in raw { acc = acc.wrapping_add(*b as u32); } acc }",
        );
        let harness =
            synthesize_kani_equiv_harness(&left, &right, 12).expect("&[u8] harness must synth");
        assert!(
            harness
                .rust_source
                .contains("let arg_0_buf: [u8; 12] = kani::any();")
        );
        assert!(
            harness
                .rust_source
                .contains("kani::assume(arg_0_len <= 12);")
        );
        assert!(
            harness
                .rust_source
                .contains("let arg_0: &[u8] = &arg_0_buf[..arg_0_len];")
        );
        assert!(harness.rust_source.contains("let arg_1: u8 = kani::any();"));
        syn::parse_file(&harness.rust_source).expect("&[u8] kani harness must parse as Rust");
    }

    #[test]
    fn fails_closed_on_mismatched_signatures_or_unsafe() {
        let f_u32 = parse_fn("pub fn a(x: u32) -> bool { x == 0 }");
        let f_u64 = parse_fn("pub fn b(x: u64) -> bool { x == 0 }");
        let f_ret = parse_fn("pub fn c(x: u32) -> usize { x as usize }");
        let f_arity = parse_fn("pub fn d(x: u32, y: u32) -> bool { x == y }");
        let f_unsafe_sig = parse_fn("pub unsafe fn e(x: u32) -> bool { x == 0 }");
        let f_unsafe_blk = parse_fn("pub fn f(x: u32) -> bool { unsafe { x == 0 } }");
        let f_mut_slice = parse_fn("pub fn g(xs: &mut [u8]) -> usize { xs.len() }");

        assert!(synthesize_kani_equiv_harness(&f_u32, &f_u64, 8).is_none());
        assert!(synthesize_kani_equiv_harness(&f_u32, &f_ret, 8).is_none());
        assert!(synthesize_kani_equiv_harness(&f_u32, &f_arity, 8).is_none());
        assert!(synthesize_kani_equiv_harness(&f_unsafe_sig, &f_u32, 8).is_none());
        assert!(synthesize_kani_equiv_harness(&f_u32, &f_unsafe_blk, 8).is_none());
        assert!(synthesize_kani_equiv_harness(&f_mut_slice, &f_mut_slice, 8).is_none());
    }

    #[test]
    fn compiler_lab_manifest_is_valid_and_deterministic() {
        let json_a = synthesize_compiler_lab_equiv_manifest(
            "crates/shared/proofs/EquivCerts.lean",
            &[
                "proofs/kani_b.rs".to_owned(),
                "proofs/kani_a.rs".to_owned(),
                "proofs/kani_a.rs".to_owned(),
            ],
            &[
                ("b_left".to_owned(), "b_right".to_owned()),
                ("a_left".to_owned(), "a_right".to_owned()),
            ],
        );
        let json_b = synthesize_compiler_lab_equiv_manifest(
            "crates/shared/proofs/EquivCerts.lean",
            &["proofs/kani_a.rs".to_owned(), "proofs/kani_b.rs".to_owned()],
            &[
                ("a_left".to_owned(), "a_right".to_owned()),
                ("b_left".to_owned(), "b_right".to_owned()),
            ],
        );
        assert_eq!(json_a, json_b);
        let val: serde_json::Value = serde_json::from_str(&json_a).expect("valid JSON");
        assert_eq!(val["schema_version"], 1);
        assert_eq!(val["validator"], "vein-equiv");
        assert_eq!(val["cert_path"], "crates/shared/proofs/EquivCerts.lean");
        assert_eq!(val["harness_paths"].as_array().unwrap().len(), 2);
        assert_eq!(val["pairs"].as_array().unwrap().len(), 2);
        assert_eq!(val["manifest_blake3"].as_str().unwrap().len(), 64);
    }
}
