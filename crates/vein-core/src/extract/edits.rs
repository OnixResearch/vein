//! Byte-addressed edit application and source slicing helpers.

use std::collections::BTreeSet;

use proc_macro2::{LineColumn, Span, TokenStream, TokenTree};
use quote::ToTokens;

use super::{FileEdit, FileEditKind};

/// Apply one or more non-overlapping [`FileEdit`]s for a single file to `original` source text.
pub fn apply_file_edits(original: Option<&str>, edits: &[&FileEdit]) -> Result<String, String> {
    let mut content = original.unwrap_or("").to_owned();
    let mut span_edits: Vec<&FileEdit> = Vec::new();
    let mut appends: Vec<&FileEdit> = Vec::new();
    let mut ensure_lines: Vec<&FileEdit> = Vec::new();

    for edit in edits {
        match edit.kind {
            FileEditKind::ReplaceSpan => span_edits.push(*edit),
            FileEditKind::CreateOrAppendFile => appends.push(*edit),
            FileEditKind::EnsureLine => ensure_lines.push(*edit),
        }
    }

    // Apply span edits in reverse byte order so earlier offsets stay valid.
    span_edits.sort_by_key(|a| std::cmp::Reverse(a.start_byte));
    let mut prev_start = usize::MAX;
    for edit in span_edits {
        if edit.end_byte > content.len()
            || edit.start_byte > edit.end_byte
            || !content.is_char_boundary(edit.start_byte)
            || !content.is_char_boundary(edit.end_byte)
        {
            return Err(format!(
                "invalid byte span {}..{} for {} (len {})",
                edit.start_byte,
                edit.end_byte,
                edit.path,
                content.len()
            ));
        }
        if edit.end_byte > prev_start {
            return Err(format!(
                "overlapping edits in {} ({}..{} overlaps next at {})",
                edit.path, edit.start_byte, edit.end_byte, prev_start
            ));
        }
        content.replace_range(edit.start_byte..edit.end_byte, &edit.replacement);
        prev_start = edit.start_byte;
    }

    for edit in appends {
        if !content.is_empty() && !content.ends_with('\n') {
            content.push('\n');
        }
        if !content.is_empty() {
            content.push('\n');
        }
        content.push_str(&edit.replacement);
    }

    for edit in ensure_lines {
        let needle = edit.replacement.trim();
        if !needle.is_empty() && !content.lines().any(|line| line.trim() == needle) {
            if !content.is_empty() && !content.ends_with('\n') {
                content.push('\n');
            }
            content.push_str(needle);
            content.push('\n');
        }
    }

    Ok(content)
}

/// Byte span `[open_brace, close_brace_end)` of a function body block in `src`.
pub(super) fn block_byte_span(src: &str, block: &syn::Block) -> Result<(usize, usize), String> {
    let start = span_start_byte(src, block.brace_token.span.open(), "block start")?;
    let end = line_col_to_byte_offset(src, block.brace_token.span.close().end())
        .ok_or_else(|| "unable to map block end offset".to_owned())?;
    if start >= end || end > src.len() {
        return Err("invalid block byte span".to_owned());
    }
    Ok((start, end))
}

fn span_start_byte(src: &str, span: Span, what: &str) -> Result<usize, String> {
    line_col_to_byte_offset(src, span.start()).ok_or_else(|| format!("unable to map {what} offset"))
}

/// Convert a 1-based line and 0-based char column (`proc_macro2::LineColumn`) to a byte offset.
pub(super) fn line_col_to_byte_offset(src: &str, lc: LineColumn) -> Option<usize> {
    if lc.line == 0 {
        return None;
    }
    let mut offset = 0usize;
    let mut current_line = 1usize;
    for line in src.split_inclusive('\n') {
        if current_line == lc.line {
            let line_no_nl = line.trim_end_matches(['\r', '\n']);
            let mut chars_seen = 0usize;
            for (byte_idx, _) in line_no_nl.char_indices() {
                if chars_seen == lc.column {
                    return Some(offset + byte_idx);
                }
                chars_seen += 1;
            }
            if chars_seen == lc.column {
                return Some(offset + line_no_nl.len());
            }
            return None;
        }
        offset += line.len();
        current_line += 1;
    }
    if current_line == lc.line && lc.column == 0 {
        return Some(src.len());
    }
    None
}

/// Leading whitespace of the line containing `byte_offset`.
pub(super) fn line_indent_at_offset(src: &str, byte_offset: usize) -> String {
    let prefix = src.get(..byte_offset).unwrap_or(src);
    let line_start = prefix.rfind('\n').map_or(0, |i| i + 1);
    prefix[line_start..]
        .chars()
        .take_while(|c| *c == ' ' || *c == '\t')
        .collect()
}

/// Span of the first token of a signature (`const`/`async`/`unsafe`/`extern`/`fn`).
fn first_sig_token_span(sig: &syn::Signature) -> Span {
    sig.constness
        .map(|t| t.span)
        .or(sig.asyncness.map(|t| t.span))
        .or(sig.unsafety.map(|t| t.span))
        .or(sig.abi.as_ref().map(|abi| abi.extern_token.span))
        .unwrap_or(sig.fn_token.span)
}

/// Slice the exact original source of `func` (including its outer attributes and doc
/// comments) with its visibility replaced by `pub(crate)`.
pub(super) fn extract_fn_source_as_pub_crate(
    src: &str,
    func: &syn::ItemFn,
) -> Result<String, String> {
    let sig_start = span_start_byte(src, first_sig_token_span(&func.sig), "function signature")?;
    let head_start = match &func.vis {
        syn::Visibility::Public(token) => span_start_byte(src, token.span, "visibility")?,
        syn::Visibility::Restricted(r) => span_start_byte(src, r.pub_token.span, "visibility")?,
        syn::Visibility::Inherited => sig_start,
    };
    let item_start = match func
        .attrs
        .iter()
        .find(|a| matches!(a.style, syn::AttrStyle::Outer))
    {
        Some(attr) => span_start_byte(src, attr.pound_token.span, "attribute")?,
        None => head_start,
    };
    let (_, block_end) = block_byte_span(src, &func.block)?;

    let attrs = src
        .get(item_start..head_start)
        .ok_or_else(|| "attribute span precedes function head inconsistently".to_owned())?;
    let rest = src
        .get(sig_start..block_end)
        .ok_or_else(|| "function signature span is inconsistent".to_owned())?;
    Ok(format!("{attrs}pub(crate) {rest}"))
}

/// Collect the `use` items from `canon_file` that the extracted `canon_fn` needs.
///
/// A `use` item is copied (filtered down to the needed leaves) when a leaf is a glob, an
/// `as _` trait import, or introduces an identifier referenced by `canon_fn`. Relative
/// `self::`/`super::` imports are skipped when unused and rejected when needed, because
/// they would resolve differently inside the target module.
pub(super) fn collect_needed_uses(
    canon_file: &syn::File,
    canon_fn: &syn::ItemFn,
    existing_target: Option<&str>,
) -> Result<Vec<String>, String> {
    let referenced = referenced_idents(canon_fn);
    let existing = existing_target.unwrap_or("");
    let mut seen = BTreeSet::new();
    let mut uses = Vec::new();
    for item in &canon_file.items {
        let syn::Item::Use(u) = item else {
            continue;
        };
        let Some(filtered) = filter_use_tree(&u.tree, None, &referenced) else {
            continue;
        };
        if use_tree_is_relative(&u.tree) {
            return Err(format!(
                "extracted function relies on relative `super::`/`self::` import `use {};`; rewrite it as a `crate::` path before extracting",
                render_use_tree(&u.tree)
            ));
        }
        let mut line = String::new();
        for attr in &u.attrs {
            line.push_str(&attr.to_token_stream().to_string());
            line.push('\n');
        }
        let leading = if u.leading_colon.is_some() { "::" } else { "" };
        line.push_str(&format!("use {leading}{filtered};"));
        if !existing.contains(&line) && seen.insert(line.clone()) {
            uses.push(line);
        }
    }
    Ok(uses)
}

fn referenced_idents(func: &syn::ItemFn) -> BTreeSet<String> {
    fn walk(stream: TokenStream, out: &mut BTreeSet<String>) {
        for tree in stream {
            match tree {
                TokenTree::Ident(id) => {
                    out.insert(id.to_string());
                }
                TokenTree::Group(g) => walk(g.stream(), out),
                TokenTree::Punct(_) | TokenTree::Literal(_) => {}
            }
        }
    }
    let mut out = BTreeSet::new();
    walk(func.to_token_stream(), &mut out);
    out
}

fn use_tree_is_relative(tree: &syn::UseTree) -> bool {
    match tree {
        syn::UseTree::Path(p) => p.ident == "self" || p.ident == "super",
        syn::UseTree::Group(g) => g.items.iter().any(use_tree_is_relative),
        syn::UseTree::Name(_) | syn::UseTree::Rename(_) | syn::UseTree::Glob(_) => false,
    }
}

/// Render only the needed leaves of `tree`, or `None` when nothing is needed.
fn filter_use_tree(
    tree: &syn::UseTree,
    parent: Option<&syn::Ident>,
    referenced: &BTreeSet<String>,
) -> Option<String> {
    match tree {
        syn::UseTree::Path(p) => filter_use_tree(&p.tree, Some(&p.ident), referenced).map(|rest| {
            // `a::{self}` reduced to a lone `self` leaf is spelled `a`.
            if rest == "self" {
                p.ident.to_string()
            } else {
                format!("{}::{rest}", p.ident)
            }
        }),
        syn::UseTree::Name(n) => {
            let introduced = if n.ident == "self" {
                parent
            } else {
                Some(&n.ident)
            };
            introduced
                .is_some_and(|ident| referenced.contains(&ident.to_string()))
                .then(|| n.ident.to_string())
        }
        syn::UseTree::Rename(r) => (r.rename == "_" || referenced.contains(&r.rename.to_string()))
            .then(|| format!("{} as {}", r.ident, r.rename)),
        syn::UseTree::Glob(_) => Some("*".to_owned()),
        syn::UseTree::Group(g) => {
            let kept: Vec<String> = g
                .items
                .iter()
                .filter_map(|t| filter_use_tree(t, parent, referenced))
                .collect();
            match kept.len() {
                0 => None,
                1 => kept.into_iter().next(),
                _ => Some(format!("{{{}}}", kept.join(", "))),
            }
        }
    }
}

fn render_use_tree(tree: &syn::UseTree) -> String {
    match tree {
        syn::UseTree::Path(p) => format!("{}::{}", p.ident, render_use_tree(&p.tree)),
        syn::UseTree::Name(n) => n.ident.to_string(),
        syn::UseTree::Rename(r) => format!("{} as {}", r.ident, r.rename),
        syn::UseTree::Glob(_) => "*".to_owned(),
        syn::UseTree::Group(g) => format!(
            "{{{}}}",
            g.items
                .iter()
                .map(render_use_tree)
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn first_fn(file: &syn::File) -> &syn::ItemFn {
        file.items
            .iter()
            .find_map(|i| match i {
                syn::Item::Fn(f) => Some(f),
                _ => None,
            })
            .unwrap()
    }

    #[test]
    fn extracted_source_keeps_doc_comments_and_attributes() {
        let src = "use std::fmt;\n\n/// Adds one.\n/// Twice documented.\n#[inline]\n#[cfg(feature = \"x\")]\npub const unsafe fn add_one(x: u8) -> u8 {\n    x + 1\n}\n";
        let file = syn::parse_file(src).unwrap();
        let out = extract_fn_source_as_pub_crate(src, first_fn(&file)).unwrap();
        assert_eq!(
            out,
            "/// Adds one.\n/// Twice documented.\n#[inline]\n#[cfg(feature = \"x\")]\npub(crate) const unsafe fn add_one(x: u8) -> u8 {\n    x + 1\n}"
        );
    }

    #[test]
    fn extracted_source_handles_restricted_and_private_visibility() {
        let src = "#[must_use]\npub(super) fn a() -> u8 { 1 }\n";
        let file = syn::parse_file(src).unwrap();
        let out = extract_fn_source_as_pub_crate(src, first_fn(&file)).unwrap();
        assert_eq!(out, "#[must_use]\npub(crate) fn a() -> u8 { 1 }");

        let src = "fn b() -> u8 {\n    #![allow(unused)]\n    2\n}\n";
        let file = syn::parse_file(src).unwrap();
        let out = extract_fn_source_as_pub_crate(src, first_fn(&file)).unwrap();
        assert_eq!(
            out,
            "pub(crate) fn b() -> u8 {\n    #![allow(unused)]\n    2\n}"
        );
    }

    #[test]
    fn needed_uses_are_filtered_to_referenced_leaves() {
        let src = "use std::collections::{BTreeMap, HashMap, hash_map::{self, Entry}};\nuse std::fmt::Display;\nuse std::io::Write as _;\nuse ::serde::Serialize as Ser;\n\nfn f(m: &mut HashMap<u8, u8>) -> Option<Ser> { let _ = hash_map::DefaultHasher::new(); None }\n";
        let file = syn::parse_file(src).unwrap();
        let uses = collect_needed_uses(&file, first_fn(&file), None).unwrap();
        assert_eq!(
            uses,
            vec![
                "use std::collections::{HashMap, hash_map};".to_owned(),
                "use std::io::Write as _;".to_owned(),
                "use ::serde::Serialize as Ser;".to_owned(),
            ]
        );
    }

    #[test]
    fn existing_target_uses_are_not_duplicated() {
        let src = "use std::collections::HashMap;\nfn f() -> HashMap<u8, u8> { HashMap::new() }\n";
        let file = syn::parse_file(src).unwrap();
        let uses = collect_needed_uses(
            &file,
            first_fn(&file),
            Some("use std::collections::HashMap;\n"),
        )
        .unwrap();
        assert!(uses.is_empty());
    }

    #[test]
    fn referenced_relative_import_is_rejected() {
        let src = "use super::Thing;\nfn f() -> Thing { Thing }\n";
        let file = syn::parse_file(src).unwrap();
        let err = collect_needed_uses(&file, first_fn(&file), None).unwrap_err();
        assert!(err.contains("`use super::Thing;`"), "{err}");
    }
}
