//! Proof-carrying differential test synthesizer for verified delegations.
//!
//! Given an original Rust function AST, a delegation call expression, and a module name,
//! synthesizes a self-contained `#[cfg(test)] mod <test_name>` that embeds a renamed copy
//! of the original function (`fn __vein_orig(...)`) and asserts exact output equivalence
//! `__vein_orig(args...) == (<delegate_call_expr>)` over deterministic exhaustive /
//! boundary / hex-domain corpora.
//!
//! Strictly pure and zero-I/O; fails closed (`None`) on any unsupported signature,
//! mutability, genericity, async/unsafe modifier, recursion, or parse failure.

use proc_macro2::{Ident, TokenStream, TokenTree};
use quote::ToTokens;
use syn::visit::Visit;

/// Supported parameter types for deterministic differential test corpora.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DiffParamType {
    U8,
    Bool,
    Char,
    StrRef,
    ByteSliceRef,
    Usize,
    U32,
    U64,
    I32,
    I64,
}

impl DiffParamType {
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
                match name.as_str() {
                    "u8" => Some(Self::U8),
                    "bool" => Some(Self::Bool),
                    "char" => Some(Self::Char),
                    "usize" => Some(Self::Usize),
                    "u32" => Some(Self::U32),
                    "u64" => Some(Self::U64),
                    "i32" => Some(Self::I32),
                    "i64" => Some(Self::I64),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn corpus_size_estimate(self) -> usize {
        match self {
            Self::U8 => 256,
            Self::Bool => 2,
            Self::Char => 131,
            Self::StrRef => 25,
            Self::ByteSliceRef => 25,
            Self::Usize | Self::U32 | Self::U64 => 7,
            Self::I32 | Self::I64 => 9,
        }
    }
}

/// Whether `ty` is a deterministic `PartialEq + Debug` return type safe for `assert_eq!`.
fn is_supported_return_type(ty: &syn::Type) -> bool {
    match ty {
        syn::Type::Tuple(t) => t.elems.iter().all(is_supported_return_type),
        syn::Type::Reference(r) => {
            if r.mutability.is_some() {
                return false;
            }
            if let Some(lt) = &r.lifetime
                && lt.ident != "static"
            {
                return false;
            }
            match r.elem.as_ref() {
                syn::Type::Path(tp) if tp.qself.is_none() && tp.path.is_ident("str") => true,
                syn::Type::Slice(sl) => matches!(
                    sl.elem.as_ref(),
                    syn::Type::Path(tp) if tp.qself.is_none() && tp.path.is_ident("u8")
                ),
                _ => false,
            }
        }
        syn::Type::Path(tp) if tp.qself.is_none() => {
            if tp.path.leading_colon.is_some() || tp.path.segments.len() != 1 {
                return false;
            }
            let seg = &tp.path.segments[0];
            let name = seg.ident.to_string();
            match name.as_str() {
                "bool" | "char" | "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8"
                | "i16" | "i32" | "i64" | "i128" | "isize" | "String" => {
                    matches!(seg.arguments, syn::PathArguments::None)
                }
                "Option" | "Vec" => {
                    single_type_arg(&seg.arguments).is_some_and(is_supported_return_type)
                }
                "Result" => two_type_args(&seg.arguments).is_some_and(|(ok, err)| {
                    is_supported_return_type(ok) && is_supported_return_type(err)
                }),
                _ => false,
            }
        }
        _ => false,
    }
}

pub(super) fn single_type_arg(args: &syn::PathArguments) -> Option<&syn::Type> {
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

pub(super) fn two_type_args(args: &syn::PathArguments) -> Option<(&syn::Type, &syn::Type)> {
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

fn is_supported_return(output: &syn::ReturnType) -> bool {
    match output {
        syn::ReturnType::Default => true,
        syn::ReturnType::Type(_, ty) => is_supported_return_type(ty),
    }
}

/// Conservative check: fail closed if `block` references `fn_name` as an identifier
/// (preventing broken or delegating recursive calls inside `__vein_orig`).
pub(super) fn block_mentions_ident(stream: TokenStream, target: &str) -> bool {
    for tree in stream {
        match tree {
            TokenTree::Ident(id) if id == target => return true,
            TokenTree::Group(g) if block_mentions_ident(g.stream(), target) => return true,
            _ => {}
        }
    }
    false
}

fn is_valid_test_mod_name(name: &str) -> bool {
    !name.is_empty()
        && syn::parse_str::<Ident>(name).is_ok()
        && !matches!(
            name,
            "super" | "self" | "Self" | "crate" | "__vein_orig" | "differential_equivalence"
        )
}

/// Conservative check: fail closed if `item_fn` contains `#[cfg(...)]` / `#[cfg_attr(...)]`
/// attributes (anywhere in the item, signature, or body) or inner `unsafe` blocks/items.
/// When `reject_super_and_raw_unsafe` is `true`, also rejects raw token mentions of `unsafe`
/// in the body or `super` in the signature/body.
pub(super) fn has_disallowed_cfg_or_unsafe(
    item_fn: &syn::ItemFn,
    reject_super_and_raw_unsafe: bool,
) -> bool {
    struct GuardVisitor {
        disallowed: bool,
    }

    impl<'ast> Visit<'ast> for GuardVisitor {
        fn visit_attribute(&mut self, attr: &'ast syn::Attribute) {
            if attr.path().is_ident("cfg") || attr.path().is_ident("cfg_attr") {
                self.disallowed = true;
            }
        }

        fn visit_expr_unsafe(&mut self, _: &'ast syn::ExprUnsafe) {
            self.disallowed = true;
        }

        fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
            if node.sig.unsafety.is_some() {
                self.disallowed = true;
                return;
            }
            syn::visit::visit_item_fn(self, node);
        }

        fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
            if node.unsafety.is_some() {
                self.disallowed = true;
                return;
            }
            syn::visit::visit_item_impl(self, node);
        }

        fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
            if node.unsafety.is_some() {
                self.disallowed = true;
                return;
            }
            syn::visit::visit_item_trait(self, node);
        }

        fn visit_item_foreign_mod(&mut self, _: &'ast syn::ItemForeignMod) {
            self.disallowed = true;
        }
    }

    let mut visitor = GuardVisitor { disallowed: false };
    visitor.visit_item_fn(item_fn);
    visitor.disallowed
        || (reject_super_and_raw_unsafe
            && (block_mentions_ident(item_fn.block.to_token_stream(), "unsafe")
                || block_mentions_ident(item_fn.sig.to_token_stream(), "super")
                || block_mentions_ident(item_fn.block.to_token_stream(), "super")))
}

fn render_corpus_binding(idx: usize, ty: DiffParamType, compact_domains: bool) -> (String, String) {
    let var = format!("__vein_corpus_{idx}");
    match ty {
        DiffParamType::U8 => {
            if compact_domains {
                let decl = format!(
                    "let {var}: &[u8] = &[0, 1, b'0', b'9', b'A', b'F', b'G', b'a', b'f', b'g', b'z', 127, 128, 255];"
                );
                (decl, format!("{var}.iter().copied()"))
            } else {
                (String::new(), "0u8..=255u8".to_owned())
            }
        }
        DiffParamType::Bool => {
            let decl = format!("let {var}: &[bool] = &[false, true];");
            (decl, format!("{var}.iter().copied()"))
        }
        DiffParamType::Char => {
            if compact_domains {
                let decl = format!(
                    "let {var}: &[char] = &['\\0', ' ', '0', '9', 'A', 'F', 'G', 'Z', 'a', 'f', 'g', 'z', '\\x7f', '\\u{{00e9}}', '\\u{{1f980}}'];"
                );
                (decl, format!("{var}.iter().copied()"))
            } else {
                let decl =
                    format!("let {var}_extra: &[char] = &['\\u{{00e9}}', '\\u{{1f980}}', '\\0'];");
                (
                    decl,
                    format!("(0u8..=127u8).map(char::from).chain({var}_extra.iter().copied())"),
                )
            }
        }
        DiffParamType::StrRef => {
            let decl = format!(
                concat!(
                    "let {var}: &[&str] = &[\n",
                    "            \"\",\n",
                    "            \"0\",\n",
                    "            \"9\",\n",
                    "            \"a\",\n",
                    "            \"f\",\n",
                    "            \"g\",\n",
                    "            \"A\",\n",
                    "            \"F\",\n",
                    "            \"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcde\",\n",
                    "            \"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\",\n",
                    "            \"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0\",\n",
                    "            \"0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF\",\n",
                    "            \"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdeG\",\n",
                    "            \"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdeg\",\n",
                    "            \"blake3:\",\n",
                    "            \"blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcde\",\n",
                    "            \"blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\",\n",
                    "            \"blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0\",\n",
                    "            \"blake3:0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF\",\n",
                    "            \"blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdeg\",\n",
                    "            \"sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\",\n",
                    "            \"\\u{{00e9}}\",\n",
                    "            \"\\u{{1f980}}\",\n",
                    "            \"blake3:\\u{{1f980}}\",\n",
                    "            \"\\0\",\n",
                    "            \"0\\0\",\n",
                    "        ];"
                ),
                var = var
            );
            (decl, format!("{var}.iter().copied()"))
        }
        DiffParamType::ByteSliceRef => {
            let decl = format!(
                concat!(
                    "let {var}: &[&[u8]] = &[\n",
                    "            b\"\",\n",
                    "            b\"0\",\n",
                    "            b\"9\",\n",
                    "            b\"a\",\n",
                    "            b\"f\",\n",
                    "            b\"g\",\n",
                    "            b\"A\",\n",
                    "            b\"F\",\n",
                    "            b\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcde\",\n",
                    "            b\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\",\n",
                    "            b\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0\",\n",
                    "            b\"0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF\",\n",
                    "            b\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdeg\",\n",
                    "            b\"blake3:\",\n",
                    "            b\"blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcde\",\n",
                    "            b\"blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\",\n",
                    "            b\"blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0\",\n",
                    "            b\"blake3:0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF\",\n",
                    "            b\"blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdeg\",\n",
                    "            b\"sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\",\n",
                    "            \"\\u{{00e9}}\".as_bytes(),\n",
                    "            \"\\u{{1f980}}\".as_bytes(),\n",
                    "            b\"\\0\",\n",
                    "            b\"0\\0\",\n",
                    "            b\"\\xff\\x00\\x80\",\n",
                    "        ];"
                ),
                var = var
            );
            (decl, format!("{var}.iter().copied()"))
        }
        DiffParamType::Usize => {
            let decl = format!("let {var}: &[usize] = &[0, 1, 2, 32, 64, 128, usize::MAX];");
            (decl, format!("{var}.iter().copied()"))
        }
        DiffParamType::U32 => {
            let decl = format!("let {var}: &[u32] = &[0, 1, 2, 32, 64, 128, u32::MAX];");
            (decl, format!("{var}.iter().copied()"))
        }
        DiffParamType::U64 => {
            let decl = format!("let {var}: &[u64] = &[0, 1, 2, 32, 64, 128, u64::MAX];");
            (decl, format!("{var}.iter().copied()"))
        }
        DiffParamType::I32 => {
            let decl =
                format!("let {var}: &[i32] = &[i32::MIN, -1, 0, 1, 2, 32, 64, 128, i32::MAX];");
            (decl, format!("{var}.iter().copied()"))
        }
        DiffParamType::I64 => {
            let decl =
                format!("let {var}: &[i64] = &[i64::MIN, -1, 0, 1, 2, 32, 64, 128, i64::MAX];");
            (decl, format!("{var}.iter().copied()"))
        }
    }
}

/// Synthesize an isolated `#[cfg(test)] mod <test_name>` verifying that a renamed copy
/// (`fn __vein_orig(...)`) of `orig_fn` produces identical outputs to `delegate_call_expr`
/// across exhaustive / boundary / hex-domain inputs.
///
/// Returns `None` (fail-closed) if `orig_fn` is `async`/`unsafe`/`extern`/variadic/generic,
/// takes more than 3 parameters, uses unsupported or mutable parameter/return types,
/// calls itself recursively, or if the inputs/output do not parse cleanly as Rust.
pub fn synthesize_differential_test(
    orig_fn: &syn::ItemFn,
    delegate_call_expr: &str,
    test_name: &str,
) -> Option<String> {
    if !is_valid_test_mod_name(test_name) {
        return None;
    }
    let parsed_delegate: syn::Expr = syn::parse_str(delegate_call_expr).ok()?;
    if block_mentions_ident(parsed_delegate.to_token_stream(), "super")
        || block_mentions_ident(parsed_delegate.to_token_stream(), "unsafe")
    {
        return None;
    }
    if has_disallowed_cfg_or_unsafe(orig_fn, true) {
        return None;
    }

    let sig = &orig_fn.sig;
    if sig.asyncness.is_some()
        || sig.unsafety.is_some()
        || sig.variadic.is_some()
        || sig.abi.is_some()
        || !sig.generics.params.is_empty()
        || sig.generics.where_clause.is_some()
    {
        return None;
    }
    if sig.inputs.len() > 3 || !is_supported_return(&sig.output) {
        return None;
    }
    let orig_name = sig.ident.to_string();
    if block_mentions_ident(orig_fn.block.to_token_stream(), &orig_name) {
        return None;
    }

    let mut params: Vec<(String, DiffParamType)> = Vec::with_capacity(sig.inputs.len());
    for input in &sig.inputs {
        let syn::FnArg::Typed(pat_ty) = input else {
            return None;
        };
        let syn::Pat::Ident(pi) = pat_ty.pat.as_ref() else {
            return None;
        };
        if pi.by_ref.is_some() || pi.subpat.is_some() {
            return None;
        }
        let param_name = pi.ident.to_string();
        if param_name == "__vein_orig" || param_name.starts_with("__vein_corpus_") {
            return None;
        }
        let param_ty = DiffParamType::from_syn(&pat_ty.ty)?;
        params.push((param_name, param_ty));
    }

    // Build renamed copy `fn __vein_orig(...)` without outer attributes or visibility.
    let mut cloned = orig_fn.clone();
    cloned.attrs.clear();
    cloned.vis = syn::Visibility::Inherited;
    cloned.sig.ident = Ident::new("__vein_orig", cloned.sig.ident.span());
    let orig_rendered = cloned.to_token_stream().to_string();

    // Prevent combinatorial blowup on multi-parameter Cartesian products (e.g. 3 x u8 = 16M,
    // 3 x char = 2.25M).
    let total_product: usize = params
        .iter()
        .try_fold(1usize, |acc, (_, ty)| {
            acc.checked_mul(ty.corpus_size_estimate())
        })
        .unwrap_or(usize::MAX);
    let compact_domains = params.len() >= 2 && total_product > 100_000;

    let mut corpus_decls = Vec::new();
    let mut iter_exprs = Vec::new();
    for (idx, (_, ty)) in params.iter().enumerate() {
        let (decl, iter_expr) = render_corpus_binding(idx, *ty, compact_domains);
        if !decl.is_empty() {
            corpus_decls.push(decl);
        }
        iter_exprs.push(iter_expr);
    }

    let arg_list = params
        .iter()
        .map(|(name, _)| name.as_str())
        .collect::<Vec<_>>()
        .join(", ");
    let delegate_rendered = parsed_delegate.to_token_stream().to_string();

    let mut out = String::new();
    out.push_str("#[cfg(test)]\n");
    out.push_str(&format!("mod {test_name} {{\n"));
    out.push_str("    #[allow(unused_imports)]\n");
    out.push_str("    use super::*;\n\n");
    out.push_str(&format!("    {orig_rendered}\n\n"));
    out.push_str("    #[test]\n");
    out.push_str("    fn differential_equivalence() {\n");
    for decl in &corpus_decls {
        out.push_str(&format!("        {decl}\n"));
    }

    for (depth, ((param_name, _), iter_expr)) in params.iter().zip(&iter_exprs).enumerate() {
        let indent = "    ".repeat(depth + 2);
        out.push_str(&format!("{indent}for {param_name} in {iter_expr} {{\n"));
    }
    let body_indent = "    ".repeat(params.len() + 2);
    out.push_str(&format!(
        "{body_indent}assert_eq!(__vein_orig({arg_list}), ({delegate_rendered}));\n"
    ));
    for depth in (0..params.len()).rev() {
        let indent = "    ".repeat(depth + 2);
        out.push_str(&format!("{indent}}}\n"));
    }

    out.push_str("    }\n");
    out.push_str("}\n");

    // Fail closed: generated Rust test module must parse cleanly.
    syn::parse_file(&out).ok()?;
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_fn(src: &str) -> syn::ItemFn {
        syn::parse_str(src).expect("valid test fn")
    }

    #[test]
    fn synthesizes_exhaustive_u8_differential_test() {
        let f = parse_fn(
            "pub fn is_hex_byte(b: u8) -> bool { b.is_ascii_digit() || (b'a'..=b'f').contains(&b) }",
        );
        let generated =
            synthesize_differential_test(&f, "::dep::is_lower_hex_byte(b)", "vein_diff_hex_byte")
                .expect("should synthesize");
        syn::parse_file(&generated).expect("generated test parses");
        assert!(generated.contains("mod vein_diff_hex_byte"));
        assert!(generated.contains("fn __vein_orig"));
        assert!(generated.contains("0u8..=255u8"));
        assert!(generated.contains("__vein_orig(b)"));
        assert!(
            generated.contains(":: dep :: is_lower_hex_byte (b)")
                || generated.contains("is_lower_hex_byte")
        );
    }

    #[test]
    fn synthesizes_str_and_bytes_and_char_and_int_and_bool_tests() {
        let f_str = parse_fn(
            r#"pub fn is_blake3_ref(s: &str) -> bool { s.strip_prefix("blake3:").is_some_and(|h| h.len() == 64) }"#,
        );
        let gen_str = synthesize_differential_test(
            &f_str,
            r#"::content_identity_core::is_prefixed_blake3(s, "blake3:")"#,
            "vein_diff_blake3_ref",
        )
        .expect("str test");
        syn::parse_file(&gen_str).expect("str test parses");
        assert!(gen_str.contains("blake3:0123456789abcdef"));
        assert!(gen_str.contains("sha256:0123456789abcdef"));
        assert!(gen_str.contains("\\u{1f980}"));
        assert!(gen_str.contains("\\0"));

        let f_bytes = parse_fn(
            "fn check_bytes(raw: &[u8], len: usize, strict: bool) -> bool { raw.len() == len && strict }",
        );
        let gen_bytes = synthesize_differential_test(
            &f_bytes,
            "::dep::check(raw, len, strict)",
            "vein_diff_bytes",
        )
        .expect("bytes+usize+bool test");
        syn::parse_file(&gen_bytes).expect("bytes test parses");
        assert!(gen_bytes.contains("usize::MAX"));
        assert!(gen_bytes.contains("[false, true]"));

        let f_char = parse_fn(
            "fn check_char(c: char, n: i64) -> Option<i32> { if c.is_ascii() && n >= 0 { Some(0) } else { None } }",
        );
        let gen_char =
            synthesize_differential_test(&f_char, "::dep::check_char(c, n)", "vein_diff_char")
                .expect("char+i64 test");
        syn::parse_file(&gen_char).expect("char test parses");
        assert!(gen_char.contains("0u8..=127u8"));
        assert!(!gen_char.contains("Vec<char>"));
        assert!(!gen_char.contains(".collect()"));
        assert!(gen_char.contains("\\u{00e9}"));
        assert!(gen_char.contains("i64::MIN"));
        assert!(gen_char.contains("i64::MAX"));

        // 3 x char compacts instead of generating 131^3 (2.25M) iterations.
        let f_3char = parse_fn("fn check3(a: char, b: char, c: char) -> bool { a == b || b == c }");
        let gen_3char =
            synthesize_differential_test(&f_3char, "::dep::check3(a, b, c)", "vein_diff_3char")
                .expect("3-char test");
        syn::parse_file(&gen_3char).expect("3-char test parses");
        assert!(!gen_3char.contains("0u8..=127u8"), "{gen_3char}");
        assert!(!gen_3char.contains("Vec<char>"), "{gen_3char}");
        assert!(gen_3char.contains("&[char]"), "{gen_3char}");
    }

    #[test]
    fn fails_closed_on_async_unsafe_generic_arity_mut_and_unsupported_types() {
        let cases = [
            "async fn f(x: u8) -> bool { x == 0 }",
            "unsafe fn f(x: u8) -> bool { x == 0 }",
            "fn f<T>(x: u8) -> bool { let _ = std::marker::PhantomData::<T>; x == 0 }",
            "fn f(a: u8, b: u8, c: u8, d: u8) -> bool { a == b && c == d }",
            "fn f(buf: &mut [u8]) -> usize { buf.len() }",
            "fn f(s: String) -> usize { s.len() }",
            "fn f(x: u8) -> CustomType { CustomType(x) }",
            "fn f(x: u8) -> f64 { x as f64 }",
            "fn f(n: u32) -> u32 { if n == 0 { 0 } else { f(n - 1) } }",
            "#[cfg(unix)] fn f(x: u8) -> bool { x == 0 }",
            "#[cfg_attr(test, inline)] fn f(x: u8) -> bool { x == 0 }",
            "fn f(x: u8) -> bool { #[cfg(unix)] { x == 0 } }",
            "fn f(x: u8) -> bool { super::helper(x) }",
            "fn f(x: u8) -> bool { unsafe { x == 0 } }",
        ];
        for src in cases {
            let f = parse_fn(src);
            assert!(
                synthesize_differential_test(&f, "::dep::g()", "vein_diff_reject").is_none(),
                "expected None for `{src}`"
            );
        }
        // Invalid test_name or unparseable delegate expression fails closed.
        let ok_fn = parse_fn("fn f(x: u8) -> bool { x == 0 }");
        assert!(synthesize_differential_test(&ok_fn, "::dep::g(x)", "bad-name").is_none());
        assert!(synthesize_differential_test(&ok_fn, "::dep::g(", "good_name").is_none());
    }
}
