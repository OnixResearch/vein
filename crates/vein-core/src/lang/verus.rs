//! Pure, zero-I/O Verus (`verus! { ... }` / `verus_! { ... }`) macro-body frontend.
//!
//! `syn::parse_file` treats `verus! { ... }` as an opaque `syn::Item::Macro`, hiding all
//! `spec fn`, `proof fn`, `broadcast proof fn`, `exec fn`, `impl`, `trait`, `struct`, and
//! `enum` declarations inside Verus blocks. This module walks the `proc_macro2::TokenStream`
//! inside Verus macro invocations (preserving exact source line numbers from spans) and:
//! - Emits alpha-normalized `Function`/`Method` units (with `$pN` params, `$r` named return,
//!   `$lN` locals/quantifier binders, and `$SELF_FN` recursion).
//! - Splits functions carrying Verus contracts (`requires`/`ensures`/`decreases`/`recommends`)
//!   into independent `#spec` (`$VERUS_SPEC`) and `#body` (`$VERUS_BODY`) `UnitKind::Block`
//!   units so identical specifications proved differently AND identical proofs for different
//!   theorems are both detected.
//! - Extracts `TypeDecl` and structural `TypeShape` fingerprints for `struct`/`enum`/`trait`
//!   declarations inside `verus! { ... }`.
//! - Extracts `struct`, `enum`, and `spec fn` records for cross-language Verus <-> Lean
//!   schema and specification drift checking.

use std::collections::BTreeMap;

use proc_macro2::{Delimiter, Spacing, TokenStream, TokenTree};

use crate::normalize::{
    ExtractedUnit, FileExtraction, TypeDecl, TypeDeclKind, UnitKind, Visibility, hash_tokens,
};
use crate::types::TypeShape;

/// Verus and Rust keywords kept verbatim during alpha-normalization.
const VERUS_KEYWORDS: &[&str] = &[
    "Self",
    "as",
    "assert",
    "assume",
    "async",
    "auto",
    "await",
    "break",
    "broadcast",
    "by",
    "choose",
    "closed",
    "const",
    "continue",
    "crate",
    "decreases",
    "default",
    "dyn",
    "else",
    "ensures",
    "enum",
    "exec",
    "exists",
    "extern",
    "false",
    "fn",
    "for",
    "forall",
    "ghost",
    "group",
    "if",
    "impl",
    "in",
    "int",
    "invariant",
    "invariant_ensures",
    "invariant_except_break",
    "is",
    "let",
    "loop",
    "match",
    "matches",
    "mod",
    "move",
    "mut",
    "nat",
    "no_unwind",
    "open",
    "proof",
    "pub",
    "recommends",
    "ref",
    "requires",
    "return",
    "reveal",
    "reveal_with_fuel",
    "self",
    "spec",
    "static",
    "struct",
    "super",
    "tracked",
    "trait",
    "true",
    "type",
    "uninterp",
    "unsafe",
    "use",
    "via",
    "when",
    "where",
    "while",
    "bool",
    "char",
    "str",
    "u8",
    "u16",
    "u32",
    "u64",
    "u128",
    "usize",
    "i8",
    "i16",
    "i32",
    "i64",
    "i128",
    "isize",
    "f32",
    "f64",
    "Some",
    "None",
    "Ok",
    "Err",
];

fn is_verus_keyword(s: &str) -> bool {
    VERUS_KEYWORDS.contains(&s)
}

/// Whether `item` is a `verus! { ... }` or `verus_! { ... }` macro invocation
/// (including qualified forms like `vstd::prelude::verus!`).
pub(crate) fn is_verus_macro(item: &syn::ItemMacro) -> bool {
    item.mac
        .path
        .segments
        .last()
        .is_some_and(|seg| matches!(seg.ident.to_string().as_str(), "verus" | "verus_"))
}

// ---------------------------------------------------------------------------
// Flat token stream with matched delimiter links and exact spans
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VTokKind {
    Ident,
    Literal,
    Punct,
    Open,
    Close,
}

#[derive(Debug, Clone)]
struct VTok {
    kind: VTokKind,
    text: String,
    line: usize,
    end_line: usize,
}

impl VTok {
    fn is(&self, s: &str) -> bool {
        self.text == s
    }

    fn is_ident(&self) -> bool {
        self.kind == VTokKind::Ident
    }

    fn is_word(&self, w: &str) -> bool {
        self.kind == VTokKind::Ident && self.text == w
    }
}

fn flatten_stream(stream: &TokenStream, out: &mut Vec<VTok>) {
    let trees: Vec<TokenTree> = stream.clone().into_iter().collect();
    let mut i = 0usize;
    while i < trees.len() {
        match &trees[i] {
            TokenTree::Group(g) => {
                let (open, close) = match g.delimiter() {
                    Delimiter::Parenthesis => (Some("("), Some(")")),
                    Delimiter::Brace => (Some("{"), Some("}")),
                    Delimiter::Bracket => (Some("["), Some("]")),
                    Delimiter::None => (None, None),
                };
                let start_line = g.span_open().start().line.max(1);
                let end_line = g.span_close().end().line.max(start_line);
                if let Some(op) = open {
                    out.push(VTok {
                        kind: VTokKind::Open,
                        text: op.to_owned(),
                        line: start_line,
                        end_line: start_line,
                    });
                }
                flatten_stream(&g.stream(), out);
                if let Some(cl) = close {
                    out.push(VTok {
                        kind: VTokKind::Close,
                        text: cl.to_owned(),
                        line: end_line,
                        end_line,
                    });
                }
                i += 1;
            }
            TokenTree::Ident(id) => {
                let line = id.span().start().line.max(1);
                let end_line = id.span().end().line.max(line);
                out.push(VTok {
                    kind: VTokKind::Ident,
                    text: id.to_string(),
                    line,
                    end_line,
                });
                i += 1;
            }
            TokenTree::Literal(lit) => {
                let line = lit.span().start().line.max(1);
                let end_line = lit.span().end().line.max(line);
                out.push(VTok {
                    kind: VTokKind::Literal,
                    text: lit.to_string(),
                    line,
                    end_line,
                });
                i += 1;
            }
            TokenTree::Punct(p) => {
                let line = p.span().start().line.max(1);
                let mut end_line = p.span().end().line.max(line);
                let mut text = String::new();
                text.push(p.as_char());
                let mut cur_joint = p.spacing() == Spacing::Joint;
                let mut k = i + 1;
                // Join multi-char Verus/Rust operators (`<==>`, `==>`, `<==`, `&&&`, `|||`,
                // `::`, `->`, `=>`, `<=`, `>=`, `==`, `!=`, `..=`, `..`, `&&`, `||`).
                while cur_joint && k < trees.len() {
                    if let TokenTree::Punct(next_p) = &trees[k] {
                        let cand = format!("{text}{}", next_p.as_char());
                        let valid_prefix = matches!(
                            cand.as_str(),
                            "::" | "->"
                                | "=>"
                                | "<="
                                | ">="
                                | "=="
                                | "!="
                                | "&&"
                                | "||"
                                | "&&&"
                                | "|||"
                                | ".."
                                | "..="
                                | "==>"
                                | "<=="
                                | "<==>"
                                | "<<"
                                | ">>"
                                | "+="
                                | "-="
                                | "*="
                                | "/="
                                | "%="
                                | "&="
                                | "|="
                                | "^="
                                | "=~="
                                | "=~~="
                                | "=~"
                                | "=~~"
                        );
                        if valid_prefix {
                            text = cand;
                            end_line = next_p.span().end().line.max(end_line);
                            cur_joint = next_p.spacing() == Spacing::Joint;
                            k += 1;
                            continue;
                        }
                    }
                    break;
                }
                out.push(VTok {
                    kind: VTokKind::Punct,
                    text,
                    line,
                    end_line,
                });
                i = k;
            }
        }
    }
}

fn match_delims(toks: &[VTok]) -> Vec<Option<usize>> {
    let mut matches = vec![None; toks.len()];
    let mut stack: Vec<(usize, &str)> = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        match t.kind {
            VTokKind::Open => stack.push((i, t.text.as_str())),
            VTokKind::Close => {
                let expected = match t.text.as_str() {
                    ")" => "(",
                    "}" => "{",
                    "]" => "[",
                    _ => "",
                };
                if let Some(&(open_idx, open_ch)) = stack.last()
                    && open_ch == expected
                {
                    stack.pop();
                    matches[open_idx] = Some(i);
                    matches[i] = Some(open_idx);
                }
            }
            _ => {}
        }
    }
    matches
}

// ---------------------------------------------------------------------------
// Schema & Spec records exported for `schema_drift`
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub(crate) struct VerusStructRecord {
    pub name: String,
    pub line: usize,
    pub fields: Vec<(String, Vec<String>)>,
}

#[derive(Debug, Clone)]
pub(crate) struct VerusEnumRecord {
    pub name: String,
    pub line: usize,
    pub variants: Vec<(String, Vec<Vec<String>>)>,
}

#[derive(Debug, Clone)]
pub(crate) struct VerusSpecFnRecord {
    pub name: String,
    pub line: usize,
    pub params: Vec<(String, Vec<String>)>,
    pub return_type: Vec<String>,
}

/// Extract `struct`, `enum`, and `spec fn` records from all `verus! { ... }` blocks in `file`.
pub(crate) fn extract_verus_schemas_from_syn(
    file: &syn::File,
) -> (
    Vec<VerusStructRecord>,
    Vec<VerusEnumRecord>,
    Vec<VerusSpecFnRecord>,
) {
    let mut structs = Vec::new();
    let mut enums = Vec::new();
    let mut spec_fns = Vec::new();
    collect_verus_schemas_in_items(&file.items, &mut structs, &mut enums, &mut spec_fns);
    (structs, enums, spec_fns)
}

fn collect_verus_schemas_in_items(
    items: &[syn::Item],
    structs: &mut Vec<VerusStructRecord>,
    enums: &mut Vec<VerusEnumRecord>,
    spec_fns: &mut Vec<VerusSpecFnRecord>,
) {
    for item in items {
        match item {
            syn::Item::Macro(mac) if is_verus_macro(mac) => {
                let mut toks = Vec::new();
                flatten_stream(&mac.mac.tokens, &mut toks);
                let links = match_delims(&toks);
                let parser = VerusParser {
                    toks: &toks,
                    links: &links,
                };
                parser.collect_schemas(0, toks.len(), structs, enums, spec_fns);
            }
            syn::Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    collect_verus_schemas_in_items(inner, structs, enums, spec_fns);
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Main `extract_verus_macro` entry point
// ---------------------------------------------------------------------------

/// Extract units (`Function`/`Method`, plus `#spec` & `#body` split blocks), `TypeDecl`s,
/// and structural `TypeShape`s from the token stream inside `verus! { ... }`.
pub(crate) fn extract_verus_macro(
    tokens: &TokenStream,
    mod_prefix: &str,
    in_test: bool,
    min_fn_tokens: usize,
) -> FileExtraction {
    let mut toks = Vec::new();
    flatten_stream(tokens, &mut toks);
    let links = match_delims(&toks);
    let parser = VerusParser {
        toks: &toks,
        links: &links,
    };
    let mut out = FileExtraction {
        units: Vec::new(),
        type_decls: Vec::new(),
        type_shapes: Vec::new(),
    };
    parser.extract_items(
        0,
        toks.len(),
        &ItemScope {
            prefix: mod_prefix.to_owned(),
            in_impl: None,
            is_trait_impl: false,
            in_test,
            min_fn_tokens,
        },
        &mut out,
    );
    out
}

struct VerusFnMeta {
    item_start: usize,
    fn_kw_idx: usize,
    limit: usize,
    vis: Visibility,
    is_test: bool,
    is_spec_mode: bool,
    is_proof_mode: bool,
}

#[derive(Clone)]
struct ItemScope {
    prefix: String,
    in_impl: Option<String>,
    is_trait_impl: bool,
    in_test: bool,
    min_fn_tokens: usize,
}

impl ItemScope {
    fn qualify(&self, leaf: &str) -> String {
        match (&self.prefix.is_empty(), &self.in_impl) {
            (true, None) => leaf.to_owned(),
            (false, None) => format!("{}::{leaf}", self.prefix),
            (true, Some(ty)) => format!("{ty}::{leaf}"),
            (false, Some(ty)) => format!("{}::{ty}::{leaf}", self.prefix),
        }
    }
}

struct VerusParser<'a> {
    toks: &'a [VTok],
    links: &'a [Option<usize>],
}

impl<'a> VerusParser<'a> {
    fn skip_group(&self, idx: usize, limit: usize) -> usize {
        if idx < limit
            && self.toks[idx].kind == VTokKind::Open
            && let Some(close) = self.links[idx]
        {
            return (close + 1).min(limit);
        }
        (idx + 1).min(limit)
    }

    /// Skip Rust/Verus attributes `#[...]` and `#![...]`, returning whether `#[test]` or
    /// `#[cfg(test)]` appeared.
    fn skip_attrs(&self, mut i: usize, limit: usize) -> (usize, bool) {
        let mut is_test = false;
        while i < limit && self.toks[i].is("#") {
            let mut k = i + 1;
            if k < limit && self.toks[k].is("!") {
                k += 1;
            }
            if k < limit && self.toks[k].is("[") {
                let end = self.skip_group(k, limit);
                let inner = &self.toks[k + 1..end.saturating_sub(1)];
                if inner.iter().any(|t| t.is_word("test")) {
                    is_test = true;
                }
                i = end;
            } else {
                break;
            }
        }
        (i, is_test)
    }

    /// Skip `pub`, `pub(crate)`, `pub(super)`, `pub(in ...)`, returning `(next_idx, Visibility)`.
    fn parse_visibility(&self, mut i: usize, limit: usize) -> (usize, Visibility) {
        if i < limit && self.toks[i].is_word("pub") {
            i += 1;
            if i < limit && self.toks[i].is("(") {
                let end = self.skip_group(i, limit);
                return (end, Visibility::Private);
            }
            return (i, Visibility::Public);
        }
        (i, Visibility::Private)
    }

    /// Skip generic parameter list `<...>` starting at `<`.
    fn skip_generics(&self, i: usize, limit: usize) -> usize {
        if i >= limit || !self.toks[i].is("<") {
            return i;
        }
        let mut depth = 0usize;
        let mut k = i;
        while k < limit {
            if self.toks[k].kind == VTokKind::Open {
                k = self.skip_group(k, limit);
                continue;
            }
            if self.toks[k].is("<") {
                depth += 1;
            } else if self.toks[k].is(">") {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return k + 1;
                }
            } else if self.toks[k].is(">>") {
                depth = depth.saturating_sub(2);
                if depth == 0 {
                    return k + 1;
                }
            }
            k += 1;
        }
        limit
    }

    fn extract_items(&self, start: usize, end: usize, scope: &ItemScope, out: &mut FileExtraction) {
        let mut i = start;
        while i < end {
            let (after_attrs, attr_test) = self.skip_attrs(i, end);
            if after_attrs >= end {
                break;
            }
            let item_start = after_attrs;
            let (mut j, vis) = self.parse_visibility(after_attrs, end);
            let item_is_test = scope.in_test || attr_test;

            // Skip Verus/Rust item qualifiers before `fn` / `struct` / `enum` / `trait` / `impl`.
            let mut is_spec_mode = false;
            let mut is_proof_mode = false;
            while j < end && self.toks[j].is_ident() {
                match self.toks[j].text.as_str() {
                    "open" | "closed" | "uninterp" => {
                        is_spec_mode = true;
                        j += 1;
                        if j < end && self.toks[j].is("(") {
                            j = self.skip_group(j, end);
                        }
                    }
                    "spec" => {
                        is_spec_mode = true;
                        j += 1;
                        if j < end && self.toks[j].is("(") {
                            j = self.skip_group(j, end);
                        }
                    }
                    "proof" | "broadcast" => {
                        is_proof_mode = true;
                        j += 1;
                    }
                    "exec" | "const" | "async" | "unsafe" | "default" | "tracked" | "ghost" => {
                        j += 1;
                    }
                    "extern" => {
                        j += 1;
                        if j < end && self.toks[j].kind == VTokKind::Literal {
                            j += 1;
                        }
                    }
                    _ => break,
                }
            }
            if j >= end {
                break;
            }

            let kw = self.toks[j].text.as_str();
            match kw {
                "fn" => {
                    let fn_meta = VerusFnMeta {
                        item_start,
                        fn_kw_idx: j,
                        limit: end,
                        vis,
                        is_test: item_is_test,
                        is_spec_mode,
                        is_proof_mode,
                    };
                    let next = self.parse_fn_item(&fn_meta, scope, out);
                    i = next.max(i + 1);
                }
                "impl" => {
                    let next = self.parse_impl_item(j, end, item_is_test, scope, out);
                    i = next.max(i + 1);
                }
                "trait" => {
                    let next = self.parse_trait_item(j, end, item_is_test, scope, out);
                    i = next.max(i + 1);
                }
                "struct" => {
                    let next = self.parse_struct_item(j, end, item_is_test, out);
                    i = next.max(i + 1);
                }
                "enum" => {
                    let next = self.parse_enum_item(j, end, item_is_test, out);
                    i = next.max(i + 1);
                }
                "mod" => {
                    let next = self.parse_mod_item(j, end, item_is_test, scope, out);
                    i = next.max(i + 1);
                }
                _ => {
                    i = self.skip_to_item_end(j, end);
                }
            }
        }
    }

    fn skip_to_item_end(&self, mut i: usize, limit: usize) -> usize {
        while i < limit {
            if self.toks[i].is(";") {
                return i + 1;
            }
            if self.toks[i].is("{") {
                return self.skip_group(i, limit);
            }
            if self.toks[i].kind == VTokKind::Open {
                i = self.skip_group(i, limit);
                continue;
            }
            i += 1;
        }
        limit
    }

    fn parse_mod_item(
        &self,
        kw_idx: usize,
        limit: usize,
        is_test: bool,
        scope: &ItemScope,
        out: &mut FileExtraction,
    ) -> usize {
        let Some(name_tok) = self.toks.get(kw_idx + 1).filter(|t| t.is_ident()) else {
            return self.skip_to_item_end(kw_idx, limit);
        };
        let mod_name = name_tok.text.clone();
        let mut k = kw_idx + 2;
        while k < limit && !self.toks[k].is("{") && !self.toks[k].is(";") {
            k += 1;
        }
        if k < limit && self.toks[k].is("{") {
            let close = self.links[k].unwrap_or(limit.saturating_sub(1));
            let next_prefix = if scope.prefix.is_empty() {
                mod_name
            } else {
                format!("{}::{mod_name}", scope.prefix)
            };
            let child_scope = ItemScope {
                prefix: next_prefix,
                in_impl: None,
                is_trait_impl: false,
                in_test: is_test,
                min_fn_tokens: scope.min_fn_tokens,
            };
            self.extract_items(k + 1, close, &child_scope, out);
            return (close + 1).min(limit);
        }
        (k + 1).min(limit)
    }

    fn parse_impl_item(
        &self,
        kw_idx: usize,
        limit: usize,
        is_test: bool,
        scope: &ItemScope,
        out: &mut FileExtraction,
    ) -> usize {
        let mut k = kw_idx + 1;
        if k < limit && self.toks[k].is("<") {
            k = self.skip_generics(k, limit);
        }
        let header_start = k;
        let mut for_idx = None;
        let mut where_idx = None;
        while k < limit && !self.toks[k].is("{") && !self.toks[k].is(";") {
            if self.toks[k].kind == VTokKind::Open {
                k = self.skip_group(k, limit);
                continue;
            }
            if self.toks[k].is("<") {
                k = self.skip_generics(k, limit);
                continue;
            }
            if self.toks[k].is_word("for") && for_idx.is_none() {
                for_idx = Some(k);
            } else if self.toks[k].is_word("where") && where_idx.is_none() {
                where_idx = Some(k);
            }
            k += 1;
        }
        if k >= limit || !self.toks[k].is("{") {
            return (k + 1).min(limit);
        }
        let header_end = where_idx.unwrap_or(k);
        let (impl_label, is_trait_impl) = if let Some(fi) = for_idx {
            let trait_name = compact_type_name(&self.toks[header_start..fi]);
            let ty_name = compact_type_name(&self.toks[fi + 1..header_end]);
            (format!("<{ty_name} as {trait_name}>"), true)
        } else {
            (
                compact_type_name(&self.toks[header_start..header_end]),
                false,
            )
        };
        let close = self.links[k].unwrap_or(limit.saturating_sub(1));
        let child_scope = ItemScope {
            prefix: scope.prefix.clone(),
            in_impl: Some(impl_label),
            is_trait_impl,
            in_test: is_test,
            min_fn_tokens: scope.min_fn_tokens,
        };
        self.extract_items(k + 1, close, &child_scope, out);
        (close + 1).min(limit)
    }

    fn parse_trait_item(
        &self,
        kw_idx: usize,
        limit: usize,
        is_test: bool,
        scope: &ItemScope,
        out: &mut FileExtraction,
    ) -> usize {
        let Some(name_tok) = self.toks.get(kw_idx + 1).filter(|t| t.is_ident()) else {
            return self.skip_to_item_end(kw_idx, limit);
        };
        let name = name_tok.text.clone();
        let line = name_tok.line;
        out.type_decls.push(TypeDecl {
            kind: TypeDeclKind::Trait,
            name: name.clone(),
            line,
        });
        let mut k = kw_idx + 2;
        while k < limit && !self.toks[k].is("{") && !self.toks[k].is(";") {
            if self.toks[k].kind == VTokKind::Open {
                k = self.skip_group(k, limit);
                continue;
            }
            k += 1;
        }
        if k >= limit || !self.toks[k].is("{") {
            return (k + 1).min(limit);
        }
        let close = self.links[k].unwrap_or(limit.saturating_sub(1));
        let child_scope = ItemScope {
            prefix: scope.prefix.clone(),
            in_impl: Some(name),
            is_trait_impl: true,
            in_test: is_test,
            min_fn_tokens: scope.min_fn_tokens,
        };
        self.extract_items(k + 1, close, &child_scope, out);
        (close + 1).min(limit)
    }

    fn parse_struct_item(
        &self,
        kw_idx: usize,
        limit: usize,
        is_test: bool,
        out: &mut FileExtraction,
    ) -> usize {
        let Some(name_tok) = self.toks.get(kw_idx + 1).filter(|t| t.is_ident()) else {
            return self.skip_to_item_end(kw_idx, limit);
        };
        let name = name_tok.text.clone();
        let line = name_tok.line;
        out.type_decls.push(TypeDecl {
            kind: TypeDeclKind::Struct,
            name: name.clone(),
            line,
        });
        let mut k = kw_idx + 2;
        if k < limit && self.toks[k].is("<") {
            k = self.skip_generics(k, limit);
        }
        while k < limit && !self.toks[k].is("{") && !self.toks[k].is(";") {
            if self.toks[k].kind == VTokKind::Open {
                k = self.skip_group(k, limit);
                continue;
            }
            k += 1;
        }
        if k < limit && self.toks[k].is("{") {
            let close = self.links[k].unwrap_or(limit.saturating_sub(1));
            let fields = self.parse_named_struct_fields(k + 1, close);
            if !fields.is_empty() {
                let mut members: Vec<String> = fields
                    .iter()
                    .map(|(fname, ty)| format!("{fname}:{}", ty.join("")))
                    .collect();
                members.sort();
                let sig = format!("struct{{{}}}", members.join(";"));
                let shape_blake3 = hash_tokens(std::slice::from_ref(&sig));
                out.type_shapes.push(TypeShape {
                    kind: TypeDeclKind::Struct,
                    name,
                    line,
                    is_test,
                    member_count: members.len(),
                    canonical_signature: sig,
                    shape_blake3,
                    serde_attrs: Vec::new(),
                });
            }
            return (close + 1).min(limit);
        }
        (k + 1).min(limit)
    }

    fn parse_enum_item(
        &self,
        kw_idx: usize,
        limit: usize,
        is_test: bool,
        out: &mut FileExtraction,
    ) -> usize {
        let Some(name_tok) = self.toks.get(kw_idx + 1).filter(|t| t.is_ident()) else {
            return self.skip_to_item_end(kw_idx, limit);
        };
        let name = name_tok.text.clone();
        let line = name_tok.line;
        out.type_decls.push(TypeDecl {
            kind: TypeDeclKind::Enum,
            name: name.clone(),
            line,
        });
        let mut k = kw_idx + 2;
        if k < limit && self.toks[k].is("<") {
            k = self.skip_generics(k, limit);
        }
        while k < limit && !self.toks[k].is("{") && !self.toks[k].is(";") {
            if self.toks[k].kind == VTokKind::Open {
                k = self.skip_group(k, limit);
                continue;
            }
            k += 1;
        }
        if k < limit && self.toks[k].is("{") {
            let close = self.links[k].unwrap_or(limit.saturating_sub(1));
            let variants = self.parse_enum_variants(k + 1, close);
            if !variants.is_empty() {
                let mut members: Vec<String> = variants
                    .iter()
                    .map(|(vname, payloads)| {
                        if payloads.is_empty() {
                            vname.clone()
                        } else {
                            let ps: Vec<String> = payloads.iter().map(|p| p.join("")).collect();
                            format!("{vname}({})", ps.join(","))
                        }
                    })
                    .collect();
                members.sort();
                let sig = format!("enum{{{}}}", members.join(";"));
                let shape_blake3 = hash_tokens(std::slice::from_ref(&sig));
                out.type_shapes.push(TypeShape {
                    kind: TypeDeclKind::Enum,
                    name,
                    line,
                    is_test,
                    member_count: members.len(),
                    canonical_signature: sig,
                    shape_blake3,
                    serde_attrs: Vec::new(),
                });
            }
            return (close + 1).min(limit);
        }
        (k + 1).min(limit)
    }

    fn parse_fn_item(
        &self,
        meta: &VerusFnMeta,
        scope: &ItemScope,
        out: &mut FileExtraction,
    ) -> usize {
        let item_start = meta.item_start;
        let fn_kw_idx = meta.fn_kw_idx;
        let limit = meta.limit;
        let vis = meta.vis;
        let is_test = meta.is_test;
        let is_spec_mode = meta.is_spec_mode;
        let is_proof_mode = meta.is_proof_mode;
        let Some(name_tok) = self.toks.get(fn_kw_idx + 1).filter(|t| t.is_ident()) else {
            return self.skip_to_item_end(fn_kw_idx, limit);
        };
        let fn_name = name_tok.text.clone();
        let mut k = fn_kw_idx + 2;
        if k < limit && self.toks[k].is("<") {
            k = self.skip_generics(k, limit);
        }
        if k >= limit || !self.toks[k].is("(") {
            return self.skip_to_item_end(fn_kw_idx, limit);
        }
        let params_open = k;
        let params_close = self.links[params_open].unwrap_or(limit.saturating_sub(1));
        k = (params_close + 1).min(limit);

        // Optional return type: `-> Ty` or Verus named return `-> (ret: Ty)`.
        let mut ret_var_name: Option<String> = None;
        if k < limit && self.toks[k].is("->") {
            k += 1;
            if k < limit && self.toks[k].is("(") {
                let rc = self.links[k].unwrap_or(limit.saturating_sub(1));
                if k + 2 < rc && self.toks[k + 1].is_ident() && self.toks[k + 2].is(":") {
                    ret_var_name = Some(self.toks[k + 1].text.clone());
                }
                k = (rc + 1).min(limit);
            } else {
                while k < limit
                    && !self.toks[k].is("{")
                    && !self.toks[k].is(";")
                    && !is_verus_clause_kw(&self.toks[k])
                    && !self.toks[k].is_word("where")
                {
                    if self.toks[k].kind == VTokKind::Open {
                        k = self.skip_group(k, limit);
                    } else if self.toks[k].is("<") {
                        k = self.skip_generics(k, limit);
                    } else {
                        k += 1;
                    }
                }
            }
        }

        // Scan optional `where` + Verus clauses (`requires`, `ensures`, `decreases`,
        // `recommends`, `when`, `via`, `no_unwind`) until body `{ ... }` or `;`.
        let mut has_contract_clause = false;
        while k < limit && !self.toks[k].is("{") && !self.toks[k].is(";") {
            if is_verus_clause_kw(&self.toks[k]) {
                has_contract_clause = true;
            }
            if self.toks[k].kind == VTokKind::Open {
                k = self.skip_group(k, limit);
            } else {
                k += 1;
            }
        }
        let body_start = k;
        let item_end = if body_start < limit && self.toks[body_start].is("{") {
            self.skip_group(body_start, limit)
        } else {
            (body_start + 1).min(limit)
        };
        let has_body = body_start < limit && self.toks[body_start].is("{");
        if !has_body && !has_contract_clause {
            return item_end;
        }

        let start_line = self.toks[item_start].line;
        let end_line = self.toks[item_end.saturating_sub(1)]
            .end_line
            .max(start_line);
        let eff_vis = if scope.is_trait_impl {
            Visibility::Public
        } else {
            vis
        };
        let unit_kind = if scope.in_impl.is_some() {
            UnitKind::Method
        } else {
            UnitKind::Function
        };
        let symbol = scope.qualify(&fn_name);
        let mode_tag = if is_spec_mode {
            "spec"
        } else if is_proof_mode {
            "proof"
        } else {
            "exec"
        };

        // Collect parameter names from `(param1: T1, ...)` for scope-aware alpha-normalization.
        let mut param_map = BTreeMap::new();
        let mut param_idx = 0usize;
        for (pname, _) in self.parse_fn_params(params_open + 1, params_close) {
            if pname != "self" && !param_map.contains_key(&pname) {
                param_map.insert(pname, format!("$p{param_idx}"));
                param_idx += 1;
            }
        }
        if let Some(ref rname) = ret_var_name {
            param_map.insert(rname.clone(), "$r".to_owned());
        }

        // 1. Full unit (mode + fn + signature + clauses + body).
        let (full_strict, full_lit) =
            self.normalize_slice(fn_kw_idx, item_end, &fn_name, Some(mode_tag), &param_map);
        if full_lit.len() >= scope.min_fn_tokens {
            let strict_blake3 = hash_tokens(&full_strict);
            let literal_blake3 = hash_tokens(&full_lit);
            out.units.push(ExtractedUnit {
                kind: unit_kind,
                symbol_name: symbol.clone(),
                start_line,
                end_line,
                line_count: end_line.saturating_sub(start_line) + 1,
                normalized_tokens: full_lit.clone(),
                strict_tokens: full_strict,
                blake3_hex: literal_blake3.clone(),
                strict_blake3,
                literal_blake3,
                is_test,
                visibility: eff_vis,
            });
        }

        // 2. `#spec` and `#body` split blocks when the Verus function carries contracts
        //    (e.g. `requires`/`ensures`/`decreases`).
        if has_contract_clause {
            let (mut spec_strict, mut spec_lit) =
                self.normalize_slice(fn_kw_idx, body_start, &fn_name, None, &param_map);
            spec_strict.insert(0, "$VERUS_SPEC".to_owned());
            spec_lit.insert(0, "$VERUS_SPEC".to_owned());
            if spec_lit.len() >= scope.min_fn_tokens {
                let spec_end_line = self.toks[body_start.saturating_sub(1)]
                    .end_line
                    .max(start_line);
                let strict_blake3 = hash_tokens(&spec_strict);
                let literal_blake3 = hash_tokens(&spec_lit);
                out.units.push(ExtractedUnit {
                    kind: UnitKind::Block,
                    symbol_name: format!("{symbol}#spec"),
                    start_line,
                    end_line: spec_end_line,
                    line_count: spec_end_line.saturating_sub(start_line) + 1,
                    normalized_tokens: spec_lit,
                    strict_tokens: spec_strict,
                    blake3_hex: literal_blake3.clone(),
                    strict_blake3,
                    literal_blake3,
                    is_test,
                    visibility: eff_vis,
                });
            }

            if has_body {
                let (raw_body_s, raw_body_l) =
                    self.normalize_slice(body_start, item_end, &fn_name, None, &param_map);
                let (body_strict, body_lit) =
                    renumber_block("$VERUS_BODY", &raw_body_s, &raw_body_l);
                if body_lit.len() >= scope.min_fn_tokens {
                    let body_start_line = self.toks[body_start].line;
                    let strict_blake3 = hash_tokens(&body_strict);
                    let literal_blake3 = hash_tokens(&body_lit);
                    out.units.push(ExtractedUnit {
                        kind: UnitKind::Block,
                        symbol_name: format!("{symbol}#body"),
                        start_line: body_start_line,
                        end_line,
                        line_count: end_line.saturating_sub(body_start_line) + 1,
                        normalized_tokens: body_lit,
                        strict_tokens: body_strict,
                        blake3_hex: literal_blake3.clone(),
                        strict_blake3,
                        literal_blake3,
                        is_test,
                        visibility: eff_vis,
                    });
                }
            }
        }

        item_end
    }

    fn normalize_slice(
        &self,
        start: usize,
        end: usize,
        fn_name: &str,
        mode_tag: Option<&str>,
        params: &BTreeMap<String, String>,
    ) -> (Vec<String>, Vec<String>) {
        let mut strict = Vec::new();
        let mut literal = Vec::new();
        if let Some(tag) = mode_tag {
            strict.push(tag.to_owned());
            literal.push(tag.to_owned());
        }
        let mut locals: BTreeMap<String, String> = BTreeMap::new();
        let mut local_idx = 0usize;
        let mut i = start;
        while i < end {
            let t = &self.toks[i];
            // Skip `#[trigger]` / `#[allow(...)]` attributes inside bodies/specs.
            if t.is("#") && i + 1 < end && self.toks[i + 1].is("[") {
                i = self.skip_group(i + 1, end);
                continue;
            }
            // Bind `let [mut] [ghost|tracked] ident` and `for ident in`.
            if t.is_word("let") {
                let mut k = i + 1;
                while k < end
                    && (self.toks[k].is_word("mut")
                        || self.toks[k].is_word("ghost")
                        || self.toks[k].is_word("tracked"))
                {
                    k += 1;
                }
                if k < end
                    && self.toks[k].is_ident()
                    && !is_verus_keyword(&self.toks[k].text)
                    && self.toks[k].text != "_"
                {
                    let name = self.toks[k].text.clone();
                    locals.entry(name).or_insert_with(|| {
                        let id = format!("$l{local_idx}");
                        local_idx += 1;
                        id
                    });
                }
            } else if t.is_word("for")
                && i + 1 < end
                && self.toks[i + 1].is_ident()
                && !is_verus_keyword(&self.toks[i + 1].text)
                && self.toks[i + 1].text != "_"
            {
                let name = self.toks[i + 1].text.clone();
                locals.entry(name).or_insert_with(|| {
                    let id = format!("$l{local_idx}");
                    local_idx += 1;
                    id
                });
            } else if matches!(t.text.as_str(), "forall" | "exists" | "choose")
                && i + 1 < end
                && self.toks[i + 1].is("|")
            {
                // Quantifier binder `forall|x: int, y: nat| ...`
                let mut k = i + 2;
                while k < end && !self.toks[k].is("|") {
                    if self.toks[k].is_ident()
                        && !is_verus_keyword(&self.toks[k].text)
                        && self.toks[k].text != "_"
                        && k + 1 < end
                        && (self.toks[k + 1].is(":")
                            || self.toks[k + 1].is(",")
                            || self.toks[k + 1].is("|"))
                    {
                        let name = self.toks[k].text.clone();
                        locals.entry(name).or_insert_with(|| {
                            let id = format!("$l{local_idx}");
                            local_idx += 1;
                            id
                        });
                    }
                    k += 1;
                }
            }

            let after_dot = i > start && self.toks[i - 1].is(".");
            let after_colons = i > start && self.toks[i - 1].is("::");
            let before_colons = i + 1 < end && self.toks[i + 1].is("::");

            match t.kind {
                VTokKind::Literal => {
                    strict.push(format!("LIT:{}", t.text));
                    literal.push("$LIT".to_owned());
                }
                VTokKind::Ident => {
                    let tok_out = if t.text == fn_name && !after_dot && !after_colons {
                        "$SELF_FN".to_owned()
                    } else if is_verus_keyword(&t.text)
                        || after_dot
                        || after_colons
                        || before_colons
                    {
                        t.text.clone()
                    } else if let Some(l) = locals.get(&t.text) {
                        l.clone()
                    } else if let Some(p) = params.get(&t.text) {
                        p.clone()
                    } else {
                        t.text.clone()
                    };
                    strict.push(tok_out.clone());
                    literal.push(tok_out);
                }
                VTokKind::Punct | VTokKind::Open | VTokKind::Close => {
                    strict.push(t.text.clone());
                    literal.push(t.text.clone());
                }
            }
            i += 1;
        }
        (strict, literal)
    }

    fn parse_fn_params(&self, start: usize, end: usize) -> Vec<(String, Vec<String>)> {
        let mut out = Vec::new();
        for seg in self.split_top_level(start, end, ",") {
            if seg.is_empty() {
                continue;
            }
            let mut k = 0usize;
            while k < seg.len()
                && (seg[k].is("#")
                    || seg[k].is_word("mut")
                    || seg[k].is_word("ghost")
                    || seg[k].is_word("tracked")
                    || seg[k].is("&"))
            {
                if seg[k].is("#") && k + 1 < seg.len() && seg[k + 1].is("[") {
                    // skip attribute inside param
                    while k < seg.len() && !seg[k].is("]") {
                        k += 1;
                    }
                    k += 1;
                } else {
                    k += 1;
                }
            }
            if k >= seg.len() || !seg[k].is_ident() {
                continue;
            }
            let name = seg[k].text.clone();
            if name == "self" {
                continue;
            }
            if let Some(colon_pos) = seg.iter().position(|t| t.is(":")) {
                let ty: Vec<String> = seg[colon_pos + 1..]
                    .iter()
                    .map(|t| t.text.clone())
                    .collect();
                out.push((name, ty));
            }
        }
        out
    }

    fn parse_named_struct_fields(&self, start: usize, end: usize) -> Vec<(String, Vec<String>)> {
        let mut out = Vec::new();
        for seg in self.split_top_level(start, end, ",") {
            let mut k = 0usize;
            while k < seg.len() {
                if seg[k].is("#") && k + 1 < seg.len() && seg[k + 1].is("[") {
                    while k < seg.len() && !seg[k].is("]") {
                        k += 1;
                    }
                    k += 1;
                    continue;
                }
                if seg[k].is_word("pub") {
                    k += 1;
                    if k < seg.len() && seg[k].is("(") {
                        while k < seg.len() && !seg[k].is(")") {
                            k += 1;
                        }
                        k += 1;
                    }
                    continue;
                }
                if seg[k].is_word("ghost") || seg[k].is_word("tracked") {
                    k += 1;
                    continue;
                }
                break;
            }
            if k + 2 < seg.len() && seg[k].is_ident() && seg[k + 1].is(":") {
                let fname = seg[k].text.clone();
                let ty: Vec<String> = seg[k + 2..].iter().map(|t| t.text.clone()).collect();
                out.push((fname, ty));
            }
        }
        out
    }

    fn parse_enum_variants(&self, start: usize, end: usize) -> Vec<(String, Vec<Vec<String>>)> {
        let mut out = Vec::new();
        for seg in self.split_top_level(start, end, ",") {
            let mut k = 0usize;
            while k < seg.len() && seg[k].is("#") {
                while k < seg.len() && !seg[k].is("]") {
                    k += 1;
                }
                k += 1;
            }
            if k >= seg.len() || !seg[k].is_ident() {
                continue;
            }
            let vname = seg[k].text.clone();
            let mut payloads = Vec::new();
            if k + 1 < seg.len() && seg[k + 1].is("(") {
                let inner_end = seg.len().saturating_sub(1);
                let inner = &seg[k + 2..inner_end];
                for p in split_slice_top_level(inner, ",") {
                    let toks: Vec<String> = p.iter().map(|t| t.text.clone()).collect();
                    if !toks.is_empty() {
                        payloads.push(toks);
                    }
                }
            } else if k + 1 < seg.len() && seg[k + 1].is("{") {
                let inner_end = seg.len().saturating_sub(1);
                let inner = &seg[k + 2..inner_end];
                for f in split_slice_top_level(inner, ",") {
                    if let Some(colon) = f.iter().position(|t| t.is(":")) {
                        let toks: Vec<String> =
                            f[colon + 1..].iter().map(|t| t.text.clone()).collect();
                        if !toks.is_empty() {
                            payloads.push(toks);
                        }
                    }
                }
            }
            out.push((vname, payloads));
        }
        out
    }

    fn split_top_level(&self, start: usize, end: usize, sep: &str) -> Vec<&'a [VTok]> {
        split_slice_top_level(&self.toks[start..end], sep)
    }

    fn collect_schemas(
        &self,
        start: usize,
        end: usize,
        structs: &mut Vec<VerusStructRecord>,
        enums: &mut Vec<VerusEnumRecord>,
        spec_fns: &mut Vec<VerusSpecFnRecord>,
    ) {
        let mut i = start;
        while i < end {
            let (after_attrs, attr_test) = self.skip_attrs(i, end);
            if after_attrs >= end {
                break;
            }
            let (mut j, _) = self.parse_visibility(after_attrs, end);
            let mut is_spec_fn = false;
            while j < end && self.toks[j].is_ident() {
                match self.toks[j].text.as_str() {
                    "open" | "closed" | "uninterp" | "spec" => {
                        is_spec_fn = true;
                        j += 1;
                        if j < end && self.toks[j].is("(") {
                            j = self.skip_group(j, end);
                        }
                    }
                    "proof" | "broadcast" | "exec" | "const" | "async" | "unsafe" | "default"
                    | "tracked" | "ghost" => {
                        j += 1;
                    }
                    _ => break,
                }
            }
            if j >= end {
                break;
            }
            match self.toks[j].text.as_str() {
                "struct" if !attr_test => {
                    if let Some(name_tok) = self.toks.get(j + 1).filter(|t| t.is_ident()) {
                        let name = name_tok.text.clone();
                        let line = name_tok.line;
                        let mut k = j + 2;
                        if k < end && self.toks[k].is("<") {
                            k = self.skip_generics(k, end);
                        }
                        while k < end && !self.toks[k].is("{") && !self.toks[k].is(";") {
                            k = if self.toks[k].kind == VTokKind::Open {
                                self.skip_group(k, end)
                            } else {
                                k + 1
                            };
                        }
                        if k < end && self.toks[k].is("{") {
                            let close = self.links[k].unwrap_or(end.saturating_sub(1));
                            let fields = self.parse_named_struct_fields(k + 1, close);
                            if !fields.is_empty() {
                                structs.push(VerusStructRecord { name, line, fields });
                            }
                            i = (close + 1).min(end);
                            continue;
                        }
                    }
                    i = self.skip_to_item_end(j, end);
                }
                "enum" if !attr_test => {
                    if let Some(name_tok) = self.toks.get(j + 1).filter(|t| t.is_ident()) {
                        let name = name_tok.text.clone();
                        let line = name_tok.line;
                        let mut k = j + 2;
                        if k < end && self.toks[k].is("<") {
                            k = self.skip_generics(k, end);
                        }
                        while k < end && !self.toks[k].is("{") && !self.toks[k].is(";") {
                            k = if self.toks[k].kind == VTokKind::Open {
                                self.skip_group(k, end)
                            } else {
                                k + 1
                            };
                        }
                        if k < end && self.toks[k].is("{") {
                            let close = self.links[k].unwrap_or(end.saturating_sub(1));
                            let variants = self.parse_enum_variants(k + 1, close);
                            if !variants.is_empty() {
                                enums.push(VerusEnumRecord {
                                    name,
                                    line,
                                    variants,
                                });
                            }
                            i = (close + 1).min(end);
                            continue;
                        }
                    }
                    i = self.skip_to_item_end(j, end);
                }
                "fn" if is_spec_fn && !attr_test => {
                    if let Some(name_tok) = self.toks.get(j + 1).filter(|t| t.is_ident()) {
                        let name = name_tok.text.clone();
                        let line = name_tok.line;
                        let mut k = j + 2;
                        if k < end && self.toks[k].is("<") {
                            k = self.skip_generics(k, end);
                        }
                        if k < end && self.toks[k].is("(") {
                            let pclose = self.links[k].unwrap_or(end.saturating_sub(1));
                            let params = self.parse_fn_params(k + 1, pclose);
                            let mut rk = (pclose + 1).min(end);
                            let mut return_type = Vec::new();
                            if rk < end && self.toks[rk].is("->") {
                                rk += 1;
                                let rstart = rk;
                                while rk < end
                                    && !self.toks[rk].is("{")
                                    && !self.toks[rk].is(";")
                                    && !is_verus_clause_kw(&self.toks[rk])
                                    && !self.toks[rk].is_word("where")
                                {
                                    if self.toks[rk].kind == VTokKind::Open {
                                        rk = self.skip_group(rk, end);
                                    } else if self.toks[rk].is("<") {
                                        rk = self.skip_generics(rk, end);
                                    } else {
                                        rk += 1;
                                    }
                                }
                                return_type = self.toks[rstart..rk]
                                    .iter()
                                    .map(|t| t.text.clone())
                                    .collect();
                            }
                            if !params.is_empty() && !return_type.is_empty() {
                                spec_fns.push(VerusSpecFnRecord {
                                    name,
                                    line,
                                    params,
                                    return_type,
                                });
                            }
                        }
                    }
                    i = self.skip_to_item_end(j, end);
                }
                "mod" if !attr_test => {
                    let mut k = j + 2;
                    while k < end && !self.toks[k].is("{") && !self.toks[k].is(";") {
                        k += 1;
                    }
                    if k < end && self.toks[k].is("{") {
                        let close = self.links[k].unwrap_or(end.saturating_sub(1));
                        self.collect_schemas(k + 1, close, structs, enums, spec_fns);
                        i = (close + 1).min(end);
                    } else {
                        i = (k + 1).min(end);
                    }
                }
                _ => {
                    i = self.skip_to_item_end(j, end);
                }
            }
        }
    }
}

fn is_verus_clause_kw(t: &VTok) -> bool {
    t.is_ident()
        && matches!(
            t.text.as_str(),
            "requires" | "ensures" | "decreases" | "recommends" | "when" | "via" | "no_unwind"
        )
}

fn compact_type_name(toks: &[VTok]) -> String {
    let mut out = String::new();
    for t in toks {
        out.push_str(&t.text);
    }
    if out.is_empty() { "_".to_owned() } else { out }
}

fn split_slice_top_level<'a>(toks: &'a [VTok], sep: &str) -> Vec<&'a [VTok]> {
    let mut out = Vec::new();
    let mut start = 0usize;
    let mut depth = 0usize;
    let mut angle = 0usize;
    for (idx, t) in toks.iter().enumerate() {
        match t.kind {
            VTokKind::Open => depth += 1,
            VTokKind::Close => depth = depth.saturating_sub(1),
            VTokKind::Punct if depth == 0 && t.is("<") => angle += 1,
            VTokKind::Punct if depth == 0 && t.is(">") => angle = angle.saturating_sub(1),
            VTokKind::Punct if depth == 0 && t.is(">>") => angle = angle.saturating_sub(2),
            _ if depth == 0 && angle == 0 && t.is(sep) => {
                out.push(&toks[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    out.push(&toks[start..]);
    out
}

fn renumber_block(
    prefix: &str,
    strict: &[String],
    literal: &[String],
) -> (Vec<String>, Vec<String>) {
    let mut map: BTreeMap<String, String> = BTreeMap::new();
    let mut next_id = 0usize;
    let mut map_tok = |tok: &String| -> String {
        if tok.starts_with("$p") || tok.starts_with("$l") || tok == "$r" {
            map.entry(tok.clone())
                .or_insert_with(|| {
                    let s = format!("$b{next_id}");
                    next_id += 1;
                    s
                })
                .clone()
        } else {
            tok.clone()
        }
    };
    let mut out_s = Vec::with_capacity(strict.len() + 1);
    let mut out_l = Vec::with_capacity(literal.len() + 1);
    out_s.push(prefix.to_owned());
    out_l.push(prefix.to_owned());
    for t in strict {
        out_s.push(map_tok(t));
    }
    for t in literal {
        out_l.push(map_tok(t));
    }
    (out_s, out_l)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Analyzer;
    use crate::index::{AnalysisConfig, CrossRepoPolicy};

    #[test]
    fn extracts_verus_spec_proof_exec_and_splits_spec_vs_body() {
        let src_a = r#"
use vstd::prelude::*;

verus! {
    pub open spec fn limbs_bounded(limbs: Seq<u64>, limit: int) -> bool {
        forall|i: int| 0 <= i < limbs.len() ==> (limbs[i] as int) < limit
    }

    pub proof fn lemma_add_bound(a: u64, b: u64)
        requires a < 1000, b < 1000,
        ensures (a + b) < 2000,
    {
        let s = a + b;
        assert(s < 2000);
    }

    pub exec fn checked_scale(cap: u32, pct: u32) -> (out: u32)
        requires pct <= 100,
        ensures out <= cap,
    {
        let scaled = ((cap as u64) * (pct as u64)) / 100u64;
        scaled as u32
    }
}
"#;
        let src_b = r#"
use vstd::prelude::*;

verus! {
    pub open spec fn elems_below(xs: Seq<u64>, bound: int) -> bool {
        forall|k: int| 0 <= k < xs.len() ==> (xs[k] as int) < bound
    }

    pub proof fn lemma_sum_bound(x: u64, y: u64)
        requires x < 1000, y < 1000,
        ensures (x + y) < 2000,
    {
        // Different proof body, identical spec!
        assert(x < 1000 && y < 1000);
        let t = x + y;
        let _u = t + 0;
        assert(t < 2000);
    }
}
"#;
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 8,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..Default::default()
        });
        analyzer.ingest_source("demo", "src/a.rs", src_a);
        analyzer.ingest_source("demo", "src/b.rs", src_b);
        let report = analyzer.finish();

        assert!(
            report
                .matches
                .iter()
                .any(|m| m.left.symbol == "limbs_bounded" && m.right.symbol == "elems_below"),
            "expected exact Verus spec fn match across renamed vars: {:?}",
            report.matches
        );
        assert!(
            report
                .matches
                .iter()
                .any(|m| m.left.symbol == "lemma_add_bound#spec"
                    && m.right.symbol == "lemma_sum_bound#spec"),
            "expected #spec match when proofs differ: {:?}",
            report.matches
        );
    }

    #[test]
    fn extracts_verus_struct_enum_and_spec_fn_schemas() {
        let src = r#"
verus! {
    pub struct CacheBounds {
        pub capacity: u32,
        pub high_pct: u32,
        pub low_pct: u32,
    }

    pub enum EvictPolicy {
        Lru,
        Fifo,
        Lazy(u32),
    }

    pub open spec fn proportion_spec(cap: nat, pct: nat) -> nat {
        (cap * pct) / 100
    }
}
"#;
        let file = syn::parse_file(src).expect("valid rust+verus");
        let (structs, enums, specs) = extract_verus_schemas_from_syn(&file);
        assert_eq!(structs.len(), 1);
        assert_eq!(structs[0].name, "CacheBounds");
        assert_eq!(structs[0].fields.len(), 3);
        assert_eq!(enums.len(), 1);
        assert_eq!(enums[0].name, "EvictPolicy");
        assert_eq!(enums[0].variants.len(), 3);
        assert_eq!(specs.len(), 1);
        assert_eq!(specs[0].name, "proportion_spec");
        assert_eq!(specs[0].params.len(), 2);
    }
}
