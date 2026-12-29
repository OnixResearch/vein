//! Pure, zero-I/O intraprocedural & transitive effect summary index for Rust sources.
//!
//! Computes compact bitmask summaries ([`EffectMask`]) per non-test Rust function or method
//! via `syn` and propagates them through local and external (e.g. [`crate::FleetLeafIndex`])
//! call graphs using a bounded deterministic fixed point that terminates safely on cycles
//! and emits shortest deterministic witness chains.

use std::collections::{BTreeMap, BTreeSet};

use syn::spanned::Spanned;
use syn::visit::{self, Visit};

use crate::fleet_index::normalize_rel_path;
use crate::scope::has_test_attr;

/// Bitflags representing observable effects and purity violations detected in a Rust function.
#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    serde::Serialize,
    serde::Deserialize,
)]
pub struct EffectMask(pub u32);

impl EffectMask {
    /// No detected side effects.
    pub const PURE: u32 = 0;
    /// Heap allocation (`Vec::new`, `String::from`, `Box::new`, `vec!`, `format!`, `.to_owned()`, ...).
    pub const ALLOC: u32 = 1 << 0;
    /// Filesystem I/O (`std::fs::*`, `tokio::fs::*`, ...).
    pub const FS: u32 = 1 << 1;
    /// Network I/O (`std::net::*`, `tokio::net::*`, `reqwest::*`, ...).
    pub const NET: u32 = 1 << 2;
    /// Wall-clock or monotonic clock reads (`SystemTime::now`, `Instant::now`, ...).
    pub const CLOCK: u32 = 1 << 3;
    /// Process spawning / exit (`std::process::*`, `tokio::process::*`).
    pub const PROCESS: u32 = 1 << 4;
    /// Ambient environment / CLI / CWD reads or mutation (`std::env::*`).
    pub const ENV: u32 = 1 << 5;
    /// Panicking constructs (`.unwrap()`, `.expect()`, `panic!`, `todo!`, `unimplemented!`, `unreachable!`).
    pub const PANIC: u32 = 1 << 6;
    /// Unbounded `loop { ... }` or `while true { ... }` without an obvious bounded counter break.
    pub const UNBOUNDED_LOOP: u32 = 1 << 7;
    /// Unsafe blocks or `unsafe fn` declarations.
    pub const UNSAFE: u32 = 1 << 8;

    /// Effects that violate FCIS pure-core boundaries (everything except pure heap `ALLOC`).
    pub const CORE_LEAK_MASK: u32 = Self::FS
        | Self::NET
        | Self::CLOCK
        | Self::PROCESS
        | Self::ENV
        | Self::PANIC
        | Self::UNBOUNDED_LOOP
        | Self::UNSAFE;

    /// Construct a new [`EffectMask`] from raw flag bits.
    pub const fn new(bits: u32) -> Self {
        Self(bits)
    }

    /// Return the raw `u32` bitmask.
    pub const fn bits(self) -> u32 {
        self.0
    }

    /// Return `true` when no effects are set.
    pub const fn is_pure(self) -> bool {
        self.0 == Self::PURE
    }

    /// Return `true` when any bit of `flag` is set.
    pub const fn contains(self, flag: u32) -> bool {
        (self.0 & flag) != 0
    }

    /// Return `true` when any pure-core leak effect bit is set.
    pub const fn has_core_leak(self) -> bool {
        (self.0 & Self::CORE_LEAK_MASK) != 0
    }

    /// Combine two effect masks via bitwise OR.
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Return a mask with `flag` added.
    pub const fn with(self, flag: u32) -> Self {
        Self(self.0 | flag)
    }
}

/// Canonical ordered effect flag names set in `mask`.
pub fn effect_names(mask: u32) -> Vec<&'static str> {
    const FLAGS: &[(u32, &str)] = &[
        (EffectMask::ALLOC, "ALLOC"),
        (EffectMask::FS, "FS"),
        (EffectMask::NET, "NET"),
        (EffectMask::CLOCK, "CLOCK"),
        (EffectMask::PROCESS, "PROCESS"),
        (EffectMask::ENV, "ENV"),
        (EffectMask::PANIC, "PANIC"),
        (EffectMask::UNBOUNDED_LOOP, "UNBOUNDED_LOOP"),
        (EffectMask::UNSAFE, "UNSAFE"),
    ];
    FLAGS
        .iter()
        .filter_map(|&(bit, name)| ((mask & bit) != 0).then_some(name))
        .collect()
}

/// Suggest an Onix ecosystem replacement or architectural boundary for the highest-priority
/// effect present in `mask`.
pub fn suggest_onix_replacement(mask: u32) -> Option<&'static str> {
    if mask == EffectMask::PURE {
        return None;
    }
    if (mask & EffectMask::PROCESS) != 0 {
        return Some(
            "Use `bounded-exec` (or return a typed `choregraph` ProcessIntent from pure core)",
        );
    }
    if (mask & EffectMask::NET) != 0 {
        return Some(
            "Use `bounded-http` (or return a typed `choregraph` HttpIntent from pure core)",
        );
    }
    if (mask & (EffectMask::FS | EffectMask::CLOCK | EffectMask::ENV)) != 0 {
        return Some("Use `choregraph` effect intents or an explicit injected trait boundary");
    }
    if (mask & EffectMask::PANIC) != 0 {
        return Some("Return `Result<T, E>` / `Option<T>` instead of panicking in pure core");
    }
    if (mask & EffectMask::UNBOUNDED_LOOP) != 0 {
        return Some(
            "Replace unbounded `loop` with an explicit step cap (`for _ in 0..MAX_STEPS`)",
        );
    }
    if (mask & EffectMask::UNSAFE) != 0 {
        return Some(
            "Isolate `unsafe` behind an audited boundary crate; keep pure core `#![forbid(unsafe_code)]`",
        );
    }
    if (mask & EffectMask::ALLOC) != 0 {
        return Some("Use `bounded-cache` / pre-allocated bounded buffers or `#![no_std]` slices");
    }
    None
}

/// Direct intraprocedural effect summary for one non-test Rust function or method.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct FnEffectSummary {
    pub file_path: String,
    /// Module/type-qualified local symbol name (e.g., `parse_header` or `Parser::parse_header`).
    pub symbol: String,
    /// Bare function or method identifier (e.g., `parse_header`).
    pub fn_name: String,
    pub start_line: usize,
    pub end_line: usize,
    pub direct_mask: u32,
    /// Deterministic witness leaf describing the highest-priority direct effect (e.g., `"std::fs::read"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub direct_witness: Option<String>,
    /// Local and qualified callee paths referenced in the function body.
    pub direct_callees: BTreeSet<String>,
}

/// Transitive effect summary after fixed-point closure over local and external callees.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TransitiveEffectResult {
    pub symbol: String,
    pub fn_name: String,
    pub start_line: usize,
    pub end_line: usize,
    pub direct_mask: u32,
    pub transitive_mask: u32,
    /// Shortest deterministic witness chain (e.g., `"parse_header -> load_default -> std::fs::read"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub witness_chain: Option<String>,
}

/// Parse `source` as Rust and extract direct intraprocedural effect summaries for every
/// non-test function and method in the file.
pub fn extract_file_effects(file_path: &str, source: &str) -> Result<Vec<FnEffectSummary>, String> {
    let file = syn::parse_file(source).map_err(|e| {
        format!("failed to parse Rust source `{file_path}` for effect analysis: {e}")
    })?;
    Ok(extract_syn_file_effects(file_path, &file))
}

/// Extract direct intraprocedural effect summaries from an already-parsed [`syn::File`].
pub fn extract_syn_file_effects(file_path: &str, file: &syn::File) -> Vec<FnEffectSummary> {
    let mut out = Vec::new();
    let mut mod_stack = Vec::new();
    let base_aliases = collect_use_aliases(&file.items, &BTreeMap::new());
    collect_items_effects(
        file_path,
        &file.items,
        &mut mod_stack,
        &base_aliases,
        &mut out,
    );
    out.sort_by(|a, b| {
        (
            a.start_line,
            a.end_line,
            a.symbol.as_str(),
            a.file_path.as_str(),
        )
            .cmp(&(
                b.start_line,
                b.end_line,
                b.symbol.as_str(),
                b.file_path.as_str(),
            ))
    });
    out
}

fn collect_items_effects(
    file_path: &str,
    items: &[syn::Item],
    mod_stack: &mut Vec<String>,
    aliases: &BTreeMap<String, String>,
    out: &mut Vec<FnEffectSummary>,
) {
    for item in items {
        match item {
            syn::Item::Fn(item_fn) => {
                if has_test_attr(&item_fn.attrs) {
                    continue;
                }
                let fn_name = item_fn.sig.ident.to_string();
                let symbol = qualify_symbol(mod_stack, None, &fn_name);
                let start_line = item_fn.span().start().line;
                let end_line = item_fn.span().end().line;
                let summary = analyze_fn_body(
                    FnBodyContext {
                        file_path,
                        symbol,
                        fn_name,
                        start_line,
                        end_line,
                        is_unsafe_fn: item_fn.sig.unsafety.is_some(),
                        mod_stack,
                        owner_type: None,
                        aliases,
                    },
                    &item_fn.block,
                );
                out.push(summary);
            }
            syn::Item::Impl(item_impl) => {
                if has_test_attr(&item_impl.attrs) {
                    continue;
                }
                let owner = impl_owner_name(&item_impl.self_ty);
                for impl_item in &item_impl.items {
                    if let syn::ImplItem::Fn(method) = impl_item {
                        if has_test_attr(&method.attrs) {
                            continue;
                        }
                        let fn_name = method.sig.ident.to_string();
                        let symbol = qualify_symbol(mod_stack, owner.as_deref(), &fn_name);
                        let start_line = method.span().start().line;
                        let end_line = method.span().end().line;
                        let summary = analyze_fn_body(
                            FnBodyContext {
                                file_path,
                                symbol,
                                fn_name,
                                start_line,
                                end_line,
                                is_unsafe_fn: method.sig.unsafety.is_some(),
                                mod_stack,
                                owner_type: owner.as_deref(),
                                aliases,
                            },
                            &method.block,
                        );
                        out.push(summary);
                    }
                }
            }
            syn::Item::Trait(item_trait) => {
                if has_test_attr(&item_trait.attrs) {
                    continue;
                }
                let trait_name = item_trait.ident.to_string();
                for trait_item in &item_trait.items {
                    if let syn::TraitItem::Fn(method) = trait_item
                        && let Some(block) = &method.default
                    {
                        if has_test_attr(&method.attrs) {
                            continue;
                        }
                        let fn_name = method.sig.ident.to_string();
                        let symbol = qualify_symbol(mod_stack, Some(&trait_name), &fn_name);
                        let start_line = method.span().start().line;
                        let end_line = method.span().end().line;
                        let summary = analyze_fn_body(
                            FnBodyContext {
                                file_path,
                                symbol,
                                fn_name,
                                start_line,
                                end_line,
                                is_unsafe_fn: method.sig.unsafety.is_some(),
                                mod_stack,
                                owner_type: Some(&trait_name),
                                aliases,
                            },
                            block,
                        );
                        out.push(summary);
                    }
                }
            }
            syn::Item::Mod(item_mod) => {
                if has_test_attr(&item_mod.attrs) {
                    continue;
                }
                if let Some((_, sub_items)) = &item_mod.content {
                    mod_stack.push(item_mod.ident.to_string());
                    let sub_aliases = collect_use_aliases(sub_items, aliases);
                    collect_items_effects(file_path, sub_items, mod_stack, &sub_aliases, out);
                    mod_stack.pop();
                }
            }
            _ => {}
        }
    }
}

struct FnBodyContext<'a> {
    file_path: &'a str,
    symbol: String,
    fn_name: String,
    start_line: usize,
    end_line: usize,
    is_unsafe_fn: bool,
    mod_stack: &'a [String],
    owner_type: Option<&'a str>,
    aliases: &'a BTreeMap<String, String>,
}

fn analyze_fn_body(ctx: FnBodyContext<'_>, block: &syn::Block) -> FnEffectSummary {
    let mut local_aliases = ctx.aliases.clone();
    for stmt in &block.stmts {
        if let syn::Stmt::Item(syn::Item::Use(item_use)) = stmt {
            let mut prefix = Vec::new();
            collect_use_tree(&item_use.tree, &mut prefix, &mut local_aliases);
        }
    }

    let mut visitor = BodyEffectVisitor {
        mod_stack: ctx.mod_stack,
        owner_type: ctx.owner_type,
        aliases: &local_aliases,
        direct_mask: EffectMask::PURE,
        best_witness: None,
        direct_callees: BTreeSet::new(),
    };
    if ctx.is_unsafe_fn {
        visitor.record_effect(EffectMask::UNSAFE, "unsafe fn");
    }
    visitor.visit_block(block);

    FnEffectSummary {
        file_path: ctx.file_path.to_owned(),
        symbol: ctx.symbol,
        fn_name: ctx.fn_name,
        start_line: ctx.start_line,
        end_line: ctx.end_line,
        direct_mask: visitor.direct_mask,
        direct_witness: visitor.best_witness.map(|(_, w)| w),
        direct_callees: visitor.direct_callees,
    }
}

fn qualify_symbol(mod_stack: &[String], owner_type: Option<&str>, fn_name: &str) -> String {
    let mut parts: Vec<&str> = mod_stack.iter().map(String::as_str).collect();
    if let Some(owner) = owner_type {
        parts.push(owner);
    }
    parts.push(fn_name);
    parts.join("::")
}

fn impl_owner_name(ty: &syn::Type) -> Option<String> {
    match ty {
        syn::Type::Path(tp) => tp.path.segments.last().map(|seg| seg.ident.to_string()),
        syn::Type::Reference(tr) => impl_owner_name(&tr.elem),
        syn::Type::Group(tg) => impl_owner_name(&tg.elem),
        syn::Type::Paren(tp) => impl_owner_name(&tp.elem),
        _ => None,
    }
}

fn collect_use_aliases(
    items: &[syn::Item],
    parent: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    let mut aliases = parent.clone();
    for item in items {
        if let syn::Item::Use(item_use) = item {
            let mut prefix = Vec::new();
            collect_use_tree(&item_use.tree, &mut prefix, &mut aliases);
        }
    }
    aliases
}

fn collect_use_tree(
    tree: &syn::UseTree,
    prefix: &mut Vec<String>,
    out: &mut BTreeMap<String, String>,
) {
    match tree {
        syn::UseTree::Path(up) => {
            prefix.push(up.ident.to_string());
            collect_use_tree(&up.tree, prefix, out);
            prefix.pop();
        }
        syn::UseTree::Name(un) => {
            let ident = un.ident.to_string();
            if ident == "self" {
                if let Some(last) = prefix.last().cloned() {
                    out.insert(last, prefix.join("::"));
                }
            } else {
                let mut full = prefix.clone();
                full.push(ident.clone());
                out.insert(ident, full.join("::"));
            }
        }
        syn::UseTree::Rename(ur) => {
            let orig = ur.ident.to_string();
            let alias = ur.rename.to_string();
            if orig == "self" {
                if !prefix.is_empty() {
                    out.insert(alias, prefix.join("::"));
                }
            } else {
                let mut full = prefix.clone();
                full.push(orig);
                out.insert(alias, full.join("::"));
            }
        }
        syn::UseTree::Group(ug) => {
            for item in &ug.items {
                collect_use_tree(item, prefix, out);
            }
        }
        syn::UseTree::Glob(_) => {}
    }
}

fn path_to_segments(path: &syn::Path) -> Vec<String> {
    path.segments
        .iter()
        .map(|seg| seg.ident.to_string())
        .collect()
}

fn resolve_path(
    segments: &[String],
    aliases: &BTreeMap<String, String>,
    mod_stack: &[String],
    owner_type: Option<&str>,
) -> String {
    if segments.is_empty() {
        return String::new();
    }
    let first = segments[0].as_str();
    if first == "Self"
        && let Some(owner) = owner_type
    {
        let mut resolved: Vec<String> = mod_stack.to_vec();
        resolved.push(owner.to_owned());
        resolved.extend(segments.iter().skip(1).cloned());
        return resolved.join("::");
    }
    if let Some(mapped) = aliases.get(first) {
        if segments.len() == 1 {
            return mapped.clone();
        }
        let mut out = mapped.clone();
        for seg in &segments[1..] {
            out.push_str("::");
            out.push_str(seg);
        }
        return out;
    }
    segments.join("::")
}

fn witness_priority(bit: u32) -> u8 {
    // Lower number = higher priority; core-leak effects always outrank ALLOC.
    if (bit & EffectMask::PROCESS) != 0 {
        0
    } else if (bit & EffectMask::NET) != 0 {
        1
    } else if (bit & EffectMask::FS) != 0 {
        2
    } else if (bit & EffectMask::CLOCK) != 0 {
        3
    } else if (bit & EffectMask::ENV) != 0 {
        4
    } else if (bit & EffectMask::UNSAFE) != 0 {
        5
    } else if (bit & EffectMask::PANIC) != 0 {
        6
    } else if (bit & EffectMask::UNBOUNDED_LOOP) != 0 {
        7
    } else {
        8
    }
}

fn classify_path_effect(resolved: &str) -> u32 {
    let clean = resolved.strip_prefix("::").unwrap_or(resolved);
    if clean.starts_with("std::fs::")
        || clean.starts_with("tokio::fs::")
        || clean.starts_with("async_fs::")
    {
        return EffectMask::FS;
    }
    if clean.starts_with("std::net::")
        || clean.starts_with("tokio::net::")
        || clean.starts_with("reqwest::")
        || clean.starts_with("hyper::")
        || clean.starts_with("ureq::")
    {
        return EffectMask::NET;
    }
    if clean.starts_with("std::process::") || clean.starts_with("tokio::process::") {
        return EffectMask::PROCESS;
    }
    if clean.starts_with("std::env::") {
        return EffectMask::ENV;
    }
    if matches!(
        clean,
        "std::time::SystemTime::now"
            | "std::time::Instant::now"
            | "tokio::time::Instant::now"
            | "SystemTime::now"
            | "Instant::now"
            | "chrono::Utc::now"
            | "chrono::Local::now"
            | "time::OffsetDateTime::now_utc"
    ) {
        return EffectMask::CLOCK;
    }
    if clean.starts_with("std::panic::panic_any")
        || clean.starts_with("core::panicking::")
        || clean.starts_with("std::panicking::")
    {
        return EffectMask::PANIC;
    }
    if is_alloc_path(clean) {
        return EffectMask::ALLOC;
    }
    EffectMask::PURE
}

fn is_alloc_path(clean: &str) -> bool {
    const ALLOC_PREFIXES: &[&str] = &[
        "Vec::new",
        "Vec::with_capacity",
        "std::vec::Vec::new",
        "std::vec::Vec::with_capacity",
        "alloc::vec::Vec::new",
        "alloc::vec::Vec::with_capacity",
        "String::new",
        "String::from",
        "String::with_capacity",
        "std::string::String::new",
        "std::string::String::from",
        "std::string::String::with_capacity",
        "alloc::string::String::new",
        "alloc::string::String::from",
        "alloc::string::String::with_capacity",
        "Box::new",
        "std::boxed::Box::new",
        "alloc::boxed::Box::new",
        "Rc::new",
        "std::rc::Rc::new",
        "alloc::rc::Rc::new",
        "Arc::new",
        "std::sync::Arc::new",
        "alloc::sync::Arc::new",
        "BTreeMap::new",
        "BTreeSet::new",
        "HashMap::new",
        "HashMap::with_capacity",
        "HashSet::new",
        "HashSet::with_capacity",
        "std::collections::BTreeMap::new",
        "std::collections::BTreeSet::new",
        "std::collections::HashMap::new",
        "std::collections::HashMap::with_capacity",
        "std::collections::HashSet::new",
        "std::collections::HashSet::with_capacity",
    ];
    ALLOC_PREFIXES.contains(&clean)
}

fn is_std_or_core_path(path: &str) -> bool {
    let clean = path.strip_prefix("::").unwrap_or(path);
    clean.starts_with("std::")
        || clean.starts_with("core::")
        || clean.starts_with("alloc::")
        || matches!(
            clean,
            "Some"
                | "None"
                | "Ok"
                | "Err"
                | "Option::Some"
                | "Option::None"
                | "Result::Ok"
                | "Result::Err"
        )
}

struct BodyEffectVisitor<'a> {
    mod_stack: &'a [String],
    owner_type: Option<&'a str>,
    aliases: &'a BTreeMap<String, String>,
    direct_mask: u32,
    best_witness: Option<(u8, String)>,
    direct_callees: BTreeSet<String>,
}

impl BodyEffectVisitor<'_> {
    fn record_effect(&mut self, bit: u32, witness: &str) {
        if bit == EffectMask::PURE {
            return;
        }
        self.direct_mask |= bit;
        let prio = witness_priority(bit);
        let candidate = (prio, witness.to_owned());
        let replace = match &self.best_witness {
            None => true,
            Some(current) => candidate < *current,
        };
        if replace {
            self.best_witness = Some(candidate);
        }
    }

    fn record_call_path(&mut self, path: &syn::Path) {
        let segments = path_to_segments(path);
        if segments.is_empty() {
            return;
        }
        let raw = segments.join("::");
        let resolved = resolve_path(&segments, self.aliases, self.mod_stack, self.owner_type);
        let eff = classify_path_effect(&resolved);
        if eff != EffectMask::PURE {
            self.record_effect(eff, &resolved);
            return;
        }
        if !is_std_or_core_path(&resolved) {
            self.direct_callees.insert(resolved.clone());
            if raw != resolved && !is_std_or_core_path(&raw) && !raw.starts_with("Self::") {
                self.direct_callees.insert(raw);
            }
        }
    }
}

impl<'ast> Visit<'ast> for BodyEffectVisitor<'_> {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        match item {
            syn::Item::Fn(f) if has_test_attr(&f.attrs) => {}
            syn::Item::Mod(m) if has_test_attr(&m.attrs) => {}
            syn::Item::Impl(i) if has_test_attr(&i.attrs) => {}
            _ => visit::visit_item(self, item),
        }
    }

    fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
        if let syn::Expr::Path(expr_path) = node.func.as_ref() {
            self.record_call_path(&expr_path.path);
            for arg in &node.args {
                self.visit_expr(arg);
            }
            return;
        }
        visit::visit_expr_call(self, node);
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        let segments = path_to_segments(&node.path);
        if !segments.is_empty() {
            let resolved = resolve_path(&segments, self.aliases, self.mod_stack, self.owner_type);
            let eff = classify_path_effect(&resolved);
            if eff != EffectMask::PURE {
                self.record_effect(eff, &resolved);
            }
        }
        visit::visit_expr_path(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        let method_name = node.method.to_string();
        match method_name.as_str() {
            "unwrap" => self.record_effect(EffectMask::PANIC, ".unwrap()"),
            "expect" => self.record_effect(EffectMask::PANIC, ".expect()"),
            "unwrap_err" => self.record_effect(EffectMask::PANIC, ".unwrap_err()"),
            "expect_err" => self.record_effect(EffectMask::PANIC, ".expect_err()"),
            "to_owned" => self.record_effect(EffectMask::ALLOC, ".to_owned()"),
            "to_string" => self.record_effect(EffectMask::ALLOC, ".to_string()"),
            "into_boxed_slice" => self.record_effect(EffectMask::ALLOC, ".into_boxed_slice()"),
            "into_boxed_str" => self.record_effect(EffectMask::ALLOC, ".into_boxed_str()"),
            _ => {
                if is_self_receiver(&node.receiver)
                    && let Some(owner) = self.owner_type
                {
                    let qualified = qualify_symbol(self.mod_stack, Some(owner), &method_name);
                    self.direct_callees.insert(qualified);
                }
            }
        }
        visit::visit_expr_method_call(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        if let Some(last) = node.path.segments.last() {
            let name = last.ident.to_string();
            match name.as_str() {
                "panic" => self.record_effect(EffectMask::PANIC, "panic!"),
                "todo" => self.record_effect(EffectMask::PANIC, "todo!"),
                "unimplemented" => self.record_effect(EffectMask::PANIC, "unimplemented!"),
                "unreachable" => self.record_effect(EffectMask::PANIC, "unreachable!"),
                "vec" => self.record_effect(EffectMask::ALLOC, "vec!"),
                "format" => self.record_effect(EffectMask::ALLOC, "format!"),
                _ => {}
            }
        }
        visit::visit_macro(self, node);
    }

    fn visit_expr_loop(&mut self, node: &'ast syn::ExprLoop) {
        if !loop_has_obvious_break_bound(&node.body) {
            self.record_effect(EffectMask::UNBOUNDED_LOOP, "loop");
        }
        visit::visit_expr_loop(self, node);
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        if is_literal_true(&node.cond) && !loop_has_obvious_break_bound(&node.body) {
            self.record_effect(EffectMask::UNBOUNDED_LOOP, "while true");
        }
        visit::visit_expr_while(self, node);
    }

    fn visit_expr_unsafe(&mut self, node: &'ast syn::ExprUnsafe) {
        self.record_effect(EffectMask::UNSAFE, "unsafe");
        visit::visit_expr_unsafe(self, node);
    }
}

fn is_self_receiver(expr: &syn::Expr) -> bool {
    matches!(
        expr,
        syn::Expr::Path(p) if p.path.is_ident("self")
    )
}

fn is_literal_true(expr: &syn::Expr) -> bool {
    matches!(
        expr,
        syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Bool(b),
            ..
        }) if b.value
    )
}

/// Conservative check for whether a `loop { ... }` body contains an obvious bounded counter
/// break (an `if` comparing an identifier against a bound literal/constant that breaks/returns,
/// paired with an update to that identifier inside the loop).
fn loop_has_obvious_break_bound(block: &syn::Block) -> bool {
    let mut probe = LoopBoundProbe {
        compared_vars_with_break: BTreeSet::new(),
        mutated_vars: BTreeSet::new(),
    };
    probe.visit_block(block);
    probe
        .compared_vars_with_break
        .iter()
        .any(|var| probe.mutated_vars.contains(var))
}

struct LoopBoundProbe {
    compared_vars_with_break: BTreeSet<String>,
    mutated_vars: BTreeSet<String>,
}

impl<'ast> Visit<'ast> for LoopBoundProbe {
    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        if block_contains_break_or_return(&node.then_branch)
            && let Some(var) = extract_bound_comparison_var(&node.cond)
        {
            self.compared_vars_with_break.insert(var);
        }
        visit::visit_expr_if(self, node);
    }

    fn visit_expr_binary(&mut self, node: &'ast syn::ExprBinary) {
        if matches!(node.op, syn::BinOp::AddAssign(_) | syn::BinOp::SubAssign(_))
            && let Some(var) = expr_ident(&node.left)
        {
            self.mutated_vars.insert(var);
        }
        visit::visit_expr_binary(self, node);
    }

    fn visit_expr_assign(&mut self, node: &'ast syn::ExprAssign) {
        if let Some(var) = expr_ident(&node.left) {
            self.mutated_vars.insert(var);
        }
        visit::visit_expr_assign(self, node);
    }
}

fn block_contains_break_or_return(block: &syn::Block) -> bool {
    struct BreakFinder {
        found: bool,
    }
    impl<'ast> Visit<'ast> for BreakFinder {
        fn visit_expr_break(&mut self, _: &'ast syn::ExprBreak) {
            self.found = true;
        }
        fn visit_expr_return(&mut self, _: &'ast syn::ExprReturn) {
            self.found = true;
        }
        fn visit_expr_loop(&mut self, _: &'ast syn::ExprLoop) {
            // Do not attribute an inner loop's `break` to the outer loop.
        }
        fn visit_expr_while(&mut self, _: &'ast syn::ExprWhile) {}
        fn visit_expr_for_loop(&mut self, _: &'ast syn::ExprForLoop) {}
    }
    let mut finder = BreakFinder { found: false };
    finder.visit_block(block);
    finder.found
}

fn expr_ident(expr: &syn::Expr) -> Option<String> {
    match expr {
        syn::Expr::Path(p) => p.path.get_ident().map(ToString::to_string),
        syn::Expr::Paren(p) => expr_ident(&p.expr),
        syn::Expr::Group(g) => expr_ident(&g.expr),
        _ => None,
    }
}

fn is_bound_operand(expr: &syn::Expr) -> bool {
    match expr {
        syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Int(_),
            ..
        }) => true,
        syn::Expr::Path(p) => p.path.segments.last().is_some_and(|seg| {
            let s = seg.ident.to_string();
            let upper = s.to_ascii_uppercase();
            upper.contains("MAX")
                || upper.contains("LIMIT")
                || upper.contains("BOUND")
                || upper.contains("CAP")
        }),
        syn::Expr::Paren(p) => is_bound_operand(&p.expr),
        syn::Expr::Group(g) => is_bound_operand(&g.expr),
        _ => false,
    }
}

fn extract_bound_comparison_var(cond: &syn::Expr) -> Option<String> {
    let syn::Expr::Binary(bin) = cond else {
        return None;
    };
    if !matches!(
        bin.op,
        syn::BinOp::Lt(_)
            | syn::BinOp::Le(_)
            | syn::BinOp::Gt(_)
            | syn::BinOp::Ge(_)
            | syn::BinOp::Eq(_)
            | syn::BinOp::Ne(_)
    ) {
        return None;
    }
    if let Some(var) = expr_ident(&bin.left)
        && is_bound_operand(&bin.right)
    {
        return Some(var);
    }
    if let Some(var) = expr_ident(&bin.right)
        && is_bound_operand(&bin.left)
    {
        return Some(var);
    }
    None
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct WitnessState {
    is_core_leak: bool,
    hops: usize,
    chain: String,
}

fn is_better_witness(candidate: &WitnessState, current: Option<&WitnessState>) -> bool {
    let Some(cur) = current else {
        return true;
    };
    // Core-leak witnesses strictly outrank ALLOC-only witnesses; within the same tier,
    // prefer strictly fewer hops, breaking ties lexicographically for total determinism.
    (
        !candidate.is_core_leak,
        candidate.hops,
        candidate.chain.as_str(),
    ) < (!cur.is_core_leak, cur.hops, cur.chain.as_str())
}

fn chain_contains_node(chain: &str, symbol: &str) -> bool {
    chain.split(" -> ").any(|seg| seg == symbol)
}

/// Deterministic fixed-point transitive closure over local `summaries` and external callee
/// effect summaries (`external_effects`: callee key -> `(effect_mask, optional_witness_chain)`).
///
/// Handles direct/mutual recursion cycles safely in bounded iterations and produces the
/// shortest deterministic `witness_chain` (e.g., `"parse_header -> load_default -> std::fs::read"`).
pub fn compute_transitive_effects(
    summaries: &[FnEffectSummary],
    external_effects: &BTreeMap<String, (u32, Option<String>)>,
) -> BTreeMap<String, TransitiveEffectResult> {
    if summaries.is_empty() {
        return BTreeMap::new();
    }

    // Canonicalize input order deterministically so results never depend on slice order.
    let mut ordered: Vec<&FnEffectSummary> = summaries.iter().collect();
    ordered.sort_by(|a, b| {
        (
            a.symbol.as_str(),
            a.file_path.as_str(),
            a.start_line,
            a.end_line,
        )
            .cmp(&(
                b.symbol.as_str(),
                b.file_path.as_str(),
                b.start_line,
                b.end_line,
            ))
    });

    let mut by_symbol: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut by_fn_name: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, summary) in ordered.iter().enumerate() {
        by_symbol
            .entry(summary.symbol.clone())
            .or_default()
            .push(idx);
        by_fn_name
            .entry(summary.fn_name.clone())
            .or_default()
            .push(idx);
    }

    let n = ordered.len();
    let mut masks: Vec<u32> = Vec::with_capacity(n);
    let mut witnesses: Vec<Option<WitnessState>> = Vec::with_capacity(n);

    for summary in &ordered {
        masks.push(summary.direct_mask);
        let witness = summary.direct_witness.as_ref().map(|leaf| WitnessState {
            is_core_leak: (summary.direct_mask & EffectMask::CORE_LEAK_MASK) != 0,
            hops: 1,
            chain: format!("{} -> {leaf}", summary.symbol),
        });
        witnesses.push(witness);
    }

    let max_iters = n.min(256).saturating_add(2);
    for _ in 0..max_iters {
        let mut changed = false;
        let prev_masks = masks.clone();
        let prev_witnesses = witnesses.clone();

        for (i, summary) in ordered.iter().enumerate() {
            let mut next_mask = prev_masks[i];
            let mut next_witness = prev_witnesses[i].clone();

            for callee in &summary.direct_callees {
                let local_targets = resolve_local_targets(callee, &by_symbol, &by_fn_name);
                if !local_targets.is_empty() {
                    for target_idx in local_targets {
                        let target_mask = prev_masks[target_idx];
                        if target_mask != EffectMask::PURE {
                            next_mask |= target_mask;
                            if let Some(target_w) = &prev_witnesses[target_idx]
                                && !chain_contains_node(&target_w.chain, &summary.symbol)
                            {
                                let cand = WitnessState {
                                    is_core_leak: target_w.is_core_leak,
                                    hops: target_w.hops.saturating_add(1),
                                    chain: format!("{} -> {}", summary.symbol, target_w.chain),
                                };
                                if is_better_witness(&cand, next_witness.as_ref()) {
                                    next_witness = Some(cand);
                                }
                            }
                        }
                    }
                    // Local definition shadows bare external names; still allow qualified
                    // `crate::fn` lookups if an external entry matches explicitly.
                    if !callee.contains("::") {
                        continue;
                    }
                }

                if let Some((ext_mask, ext_witness)) =
                    lookup_external_effect(callee, external_effects)
                    && *ext_mask != EffectMask::PURE
                {
                    next_mask |= *ext_mask;
                    let ext_tail = format_external_tail(callee, ext_witness.as_deref());
                    if !chain_contains_node(&ext_tail, &summary.symbol) {
                        let hops = ext_tail.split(" -> ").count();
                        let cand = WitnessState {
                            is_core_leak: (*ext_mask & EffectMask::CORE_LEAK_MASK) != 0,
                            hops,
                            chain: format!("{} -> {ext_tail}", summary.symbol),
                        };
                        if is_better_witness(&cand, next_witness.as_ref()) {
                            next_witness = Some(cand);
                        }
                    }
                }
            }

            if next_mask != masks[i] || next_witness != witnesses[i] {
                masks[i] = next_mask;
                witnesses[i] = next_witness;
                changed = true;
            }
        }

        if !changed {
            break;
        }
    }

    let mut results: BTreeMap<String, TransitiveEffectResult> = BTreeMap::new();
    for (i, summary) in ordered.iter().enumerate() {
        let candidate = TransitiveEffectResult {
            symbol: summary.symbol.clone(),
            fn_name: summary.fn_name.clone(),
            start_line: summary.start_line,
            end_line: summary.end_line,
            direct_mask: summary.direct_mask,
            transitive_mask: masks[i],
            witness_chain: witnesses[i].as_ref().map(|w| w.chain.clone()),
        };
        results
            .entry(summary.symbol.clone())
            .and_modify(|existing| {
                existing.direct_mask |= candidate.direct_mask;
                existing.transitive_mask |= candidate.transitive_mask;
                if let Some(cand_w) = &witnesses[i] {
                    let cur_w = existing.witness_chain.as_ref().map(|chain| WitnessState {
                        is_core_leak: (existing.transitive_mask & EffectMask::CORE_LEAK_MASK) != 0,
                        hops: chain.split(" -> ").count().saturating_sub(1).max(1),
                        chain: chain.clone(),
                    });
                    if is_better_witness(cand_w, cur_w.as_ref()) {
                        existing.witness_chain = Some(cand_w.chain.clone());
                    }
                }
            })
            .or_insert(candidate);
    }

    results
}

fn resolve_local_targets(
    callee: &str,
    by_symbol: &BTreeMap<String, Vec<usize>>,
    by_fn_name: &BTreeMap<String, Vec<usize>>,
) -> Vec<usize> {
    let stripped = callee
        .strip_prefix("crate::")
        .or_else(|| callee.strip_prefix("self::"))
        .or_else(|| callee.strip_prefix("super::"))
        .unwrap_or(callee);
    if let Some(indices) = by_symbol.get(stripped) {
        return indices.clone();
    }
    if !stripped.contains("::")
        && let Some(indices) = by_fn_name.get(stripped)
    {
        return indices.clone();
    }
    Vec::new()
}

fn lookup_external_effect<'a>(
    callee: &str,
    external_effects: &'a BTreeMap<String, (u32, Option<String>)>,
) -> Option<&'a (u32, Option<String>)> {
    let clean = callee.strip_prefix("::").unwrap_or(callee);
    external_effects.get(clean)
}

fn format_external_tail(callee: &str, ext_witness: Option<&str>) -> String {
    let clean = callee.strip_prefix("::").unwrap_or(callee);
    match ext_witness {
        Some(w) if !w.is_empty() => {
            if w == clean || w.starts_with(&format!("{clean} -> ")) {
                w.to_owned()
            } else if w.contains(" -> ") && w.rsplit_once("::").is_some() {
                // External witness already begins with a qualified function name (e.g., when
                // callee was bare `load_cfg` and witness is `leaf_crate::load_cfg -> std::fs::read`).
                w.to_owned()
            } else {
                format!("{clean} -> {w}")
            }
        }
        _ => clean.to_owned(),
    }
}

fn normalize_anchored_rel_path(raw: &str) -> Option<String> {
    let replaced = raw.trim().replace('\\', "/");
    let mut s = replaced.as_str();
    loop {
        let prev = s;
        s = s.trim_start_matches('/');
        while let Some(rest) = s.strip_prefix("./") {
            s = rest;
        }
        if s == prev {
            break;
        }
    }
    s = s.trim_end_matches('/');
    if s.is_empty() || s == "." {
        return None;
    }
    if s.split('/')
        .any(|seg| seg.is_empty() || seg == "." || seg == "..")
    {
        return None;
    }
    Some(s.to_owned())
}

fn clean_shell_scope_entry(scope: &str) -> Option<String> {
    let clean = normalize_anchored_rel_path(scope)?;
    if clean.contains('*') || clean.contains('?') {
        return None;
    }
    Some(clean)
}

/// Return `true` when repo-relative `rel_path` strictly matches any anchored
/// `shell_source_scopes` entry declared in `dylint.toml` (`[octet]`, `[slotcar]`, or
/// `[tigerstyle]`).
///
/// Entries are strictly repo-root anchored exact file or directory prefixes (zero suffix
/// matching, zero substring matching, zero globs, and zero `..` traversal segments).
pub fn is_shell_scope_path(rel_path: &str, shell_scopes: &[String]) -> bool {
    let Some(norm) = normalize_anchored_rel_path(rel_path) else {
        return false;
    };
    for scope in shell_scopes {
        let Some(clean) = clean_shell_scope_entry(scope) else {
            continue;
        };
        if norm == clean
            || norm
                .strip_prefix(clean.as_str())
                .is_some_and(|rest| rest.starts_with('/'))
        {
            return true;
        }
    }
    false
}

/// Pure parser for `shell_source_scopes` entries in `dylint.toml` text using single-winner
/// Octet section precedence (`[octet]`, else `[slotcar]`, else `[tigerstyle]`).
pub fn parse_dylint_shell_source_scopes(text: &str) -> Vec<String> {
    let Ok(doc) = text.parse::<toml::Table>() else {
        return Vec::new();
    };
    let Some(table) = ["octet", "slotcar", "tigerstyle"]
        .into_iter()
        .find_map(|section| doc.get(section).and_then(toml::Value::as_table))
    else {
        return Vec::new();
    };
    let Some(items) = table
        .get("shell_source_scopes")
        .and_then(toml::Value::as_array)
    else {
        return Vec::new();
    };
    items
        .iter()
        .filter_map(|v| v.as_str().map(str::to_owned))
        .collect()
}

/// Return `true` when `path` matches any caller-supplied `--pure-scope` prefix or glob pattern.
pub fn matches_explicit_pure_scope_path(path: &str, extra_scopes: &[String]) -> bool {
    let norm = normalize_rel_path(path);
    for scope in extra_scopes {
        let pat = normalize_rel_path(scope);
        if pat.is_empty() {
            continue;
        }
        if matches_scope_pattern(&norm, &pat) {
            return true;
        }
    }
    false
}

/// Return `true` when `path` falls inside an auto-detected `*-core/src/` (or `*_core/src/`)
/// pure scope OR matches any caller-supplied `--pure-scope` prefix or glob pattern.
pub fn is_pure_scope_path(path: &str, extra_scopes: &[String]) -> bool {
    let norm = normalize_rel_path(path);
    if is_auto_core_src_path(&norm) {
        return true;
    }
    matches_explicit_pure_scope_path(path, extra_scopes)
}

fn is_auto_core_src_path(norm: &str) -> bool {
    let segments: Vec<&str> = norm.split('/').filter(|s| !s.is_empty()).collect();
    for pair in segments.windows(2) {
        if (pair[0].ends_with("-core") || pair[0].ends_with("_core")) && pair[1] == "src" {
            return true;
        }
    }
    false
}

fn matches_scope_pattern(path: &str, pattern: &str) -> bool {
    let has_glob = pattern.contains('*') || pattern.contains('?');
    if !has_glob {
        let trimmed = pattern.trim_end_matches('/');
        if trimmed.is_empty() {
            return false;
        }
        let prefix = format!("{trimmed}/");
        return path == trimmed
            || path.starts_with(&prefix)
            || path.contains(&format!("/{prefix}"))
            || path.ends_with(&format!("/{trimmed}"));
    }
    // Match either the whole normalized path or any slash-aligned suffix so relative globs
    // like `*-core/src/**` match absolute paths like `/tmp/ws/foo-core/src/lib.rs`.
    if glob_match(pattern, path) {
        return true;
    }
    let mut cursor = path;
    while let Some(idx) = cursor.find('/') {
        cursor = &cursor[idx + 1..];
        if glob_match(pattern, cursor) {
            return true;
        }
    }
    false
}

/// Pure, bounded DP glob matcher supporting `*`, `**`, and `?` over ASCII/UTF-8 char slices.
fn glob_match(pattern: &str, text: &str) -> bool {
    let pat: Vec<char> = pattern.chars().collect();
    let txt: Vec<char> = text.chars().collect();
    let p_len = pat.len();
    let t_len = txt.len();
    if p_len == 0 {
        return t_len == 0;
    }

    let mut dp = vec![vec![false; t_len + 1]; p_len + 1];
    dp[0][0] = true;
    for i in 1..=p_len {
        if pat[i - 1] == '*' {
            dp[i][0] = dp[i - 1][0];
        }
    }

    for i in 1..=p_len {
        let pc = pat[i - 1];
        let is_double_star = pc == '*' && i >= 2 && pat[i - 2] == '*';
        for j in 1..=t_len {
            let tc = txt[j - 1];
            if is_double_star {
                // `**` matches any sequence including `/`.
                dp[i][j] = dp[i - 1][j] || dp[i][j - 1];
            } else if pc == '*' {
                if tc == '/' {
                    // Single `*` does not cross `/` unless followed by `*` (handled above).
                    dp[i][j] = dp[i - 1][j];
                } else {
                    dp[i][j] = dp[i - 1][j] || dp[i][j - 1];
                }
            } else if pc == '?' {
                dp[i][j] = tc != '/' && dp[i - 1][j - 1];
            } else {
                dp[i][j] = pc == tc && dp[i - 1][j - 1];
            }
        }
    }

    dp[p_len][t_len]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_effects_and_names_and_replacements() {
        let src = r#"
use std::fs;
use std::time::SystemTime;

pub fn pure_add(a: u32, b: u32) -> u32 {
    a.wrapping_add(b)
}

pub fn read_disk(p: &str) -> Vec<u8> {
    fs::read(p).unwrap_or_default()
}

pub fn net_and_proc(addr: &str) {
    let _ = std::net::TcpStream::connect(addr);
    let _ = std::process::Command::new("ls");
}

pub fn clock_and_env() -> u64 {
    let _ = std::env::var("HOME");
    let _ = SystemTime::now();
    0
}

pub fn panicky(x: Option<u32>) -> u32 {
    x.unwrap()
}

pub fn infinite_spin() {
    loop {
        let _ = 1 + 1;
    }
}

pub fn bounded_spin() -> u32 {
    let mut i = 0u32;
    loop {
        if i >= 16 {
            break;
        }
        i += 1;
    }
    i
}

pub fn raw_unsafe() {
    unsafe {
        let _ = 1;
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn ignored_test_fn() {
        let _ = std::fs::read("ignored").unwrap();
    }
}
"#;
        let summaries = extract_file_effects("src/lib.rs", src).expect("extract effects");
        let by_name: BTreeMap<&str, &FnEffectSummary> =
            summaries.iter().map(|s| (s.symbol.as_str(), s)).collect();

        assert!(!by_name.contains_key("tests::ignored_test_fn"));
        assert_eq!(by_name["pure_add"].direct_mask, EffectMask::PURE);
        assert_eq!(by_name["read_disk"].direct_mask, EffectMask::FS);
        assert_eq!(
            by_name["read_disk"].direct_witness.as_deref(),
            Some("std::fs::read")
        );
        assert_eq!(
            by_name["net_and_proc"].direct_mask,
            EffectMask::NET | EffectMask::PROCESS
        );
        assert_eq!(
            effect_names(by_name["net_and_proc"].direct_mask),
            vec!["NET", "PROCESS"]
        );
        assert!(
            suggest_onix_replacement(EffectMask::PROCESS)
                .unwrap()
                .contains("bounded-exec")
        );
        assert!(
            suggest_onix_replacement(EffectMask::NET)
                .unwrap()
                .contains("bounded-http")
        );
        assert!(
            suggest_onix_replacement(EffectMask::FS)
                .unwrap()
                .contains("choregraph")
        );
        assert!(
            suggest_onix_replacement(EffectMask::ALLOC)
                .unwrap()
                .contains("bounded-cache")
        );
        assert_eq!(suggest_onix_replacement(EffectMask::PURE), None);

        assert_eq!(
            by_name["clock_and_env"].direct_mask,
            EffectMask::CLOCK | EffectMask::ENV
        );
        assert_eq!(by_name["panicky"].direct_mask, EffectMask::PANIC);
        assert_eq!(
            by_name["infinite_spin"].direct_mask,
            EffectMask::UNBOUNDED_LOOP
        );
        assert_eq!(by_name["bounded_spin"].direct_mask, EffectMask::PURE);
        assert_eq!(by_name["raw_unsafe"].direct_mask, EffectMask::UNSAFE);
    }

    #[test]
    fn three_hop_transitive_closure_produces_shortest_deterministic_witness() {
        let src = r#"
pub fn entry_point(p: &str) -> Vec<u8> {
    let _ = Vec::<u8>::new();
    parse_header(p)
}

fn parse_header(p: &str) -> Vec<u8> {
    load_default(p)
}

fn load_default(p: &str) -> Vec<u8> {
    std::fs::read(p).unwrap_or_default()
}
"#;
        let summaries = extract_file_effects("foo-core/src/lib.rs", src).expect("extract");
        let results = compute_transitive_effects(&summaries, &BTreeMap::new());

        let ep = &results["entry_point"];
        assert_eq!(ep.direct_mask, EffectMask::ALLOC);
        assert_eq!(ep.transitive_mask, EffectMask::ALLOC | EffectMask::FS);
        assert_eq!(
            ep.witness_chain.as_deref(),
            Some("entry_point -> parse_header -> load_default -> std::fs::read")
        );

        let ph = &results["parse_header"];
        assert_eq!(ph.direct_mask, EffectMask::PURE);
        assert_eq!(ph.transitive_mask, EffectMask::FS);
        assert_eq!(
            ph.witness_chain.as_deref(),
            Some("parse_header -> load_default -> std::fs::read")
        );

        // Reversed input order produces identical output.
        let mut reversed = summaries;
        reversed.reverse();
        let rev_results = compute_transitive_effects(&reversed, &BTreeMap::new());
        assert_eq!(results, rev_results);
    }

    #[test]
    fn recursive_cycles_terminate_safely_with_cycle_free_witness() {
        let src = r#"
pub fn alpha(n: u32) -> u32 {
    if n == 0 { 0 } else { beta(n - 1) }
}

pub fn beta(n: u32) -> u32 {
    let _ = std::env::var("MODE");
    if n == 0 { 0 } else { alpha(n - 1) }
}

pub fn pure_cycle_a(n: u32) -> u32 {
    if n == 0 { 0 } else { pure_cycle_b(n - 1) }
}

pub fn pure_cycle_b(n: u32) -> u32 {
    if n == 0 { 0 } else { pure_cycle_a(n - 1) }
}
"#;
        let summaries = extract_file_effects("src/cycles.rs", src).expect("extract");
        let results = compute_transitive_effects(&summaries, &BTreeMap::new());

        assert_eq!(results["alpha"].transitive_mask, EffectMask::ENV);
        assert_eq!(
            results["alpha"].witness_chain.as_deref(),
            Some("alpha -> beta -> std::env::var")
        );
        assert_eq!(results["beta"].transitive_mask, EffectMask::ENV);
        assert_eq!(
            results["beta"].witness_chain.as_deref(),
            Some("beta -> std::env::var")
        );
        assert_eq!(results["pure_cycle_a"].transitive_mask, EffectMask::PURE);
        assert_eq!(results["pure_cycle_a"].witness_chain, None);
    }

    #[test]
    fn external_fleet_effects_propagate_through_local_helpers() {
        let src = r#"
use helper_crate::read_manifest;

pub fn parse_header(p: &str) -> String {
    load_default(p)
}

fn load_default(p: &str) -> String {
    read_manifest(p)
}
"#;
        let summaries = extract_file_effects("foo-core/src/lib.rs", src).expect("extract");
        let mut external = BTreeMap::new();
        external.insert(
            "helper_crate::read_manifest".to_owned(),
            (
                EffectMask::FS,
                Some("helper_crate::read_manifest -> std::fs::read_to_string".to_owned()),
            ),
        );
        let results = compute_transitive_effects(&summaries, &external);

        assert_eq!(results["parse_header"].transitive_mask, EffectMask::FS);
        assert_eq!(
            results["parse_header"].witness_chain.as_deref(),
            Some(
                "parse_header -> load_default -> helper_crate::read_manifest -> std::fs::read_to_string"
            )
        );
    }

    #[test]
    fn pure_scope_auto_detection_and_extra_globs() {
        assert!(is_pure_scope_path("crates/foo-core/src/lib.rs", &[]));
        assert!(is_pure_scope_path("foo-core/src/parser.rs", &[]));
        assert!(is_pure_scope_path("/tmp/ws/my_core/src/a/b.rs", &[]));
        assert!(!is_pure_scope_path("crates/foo-cli/src/main.rs", &[]));
        assert!(is_pure_scope_path(
            "crates/kernel/src/eval.rs",
            &["crates/kernel/src".to_owned()]
        ));
        assert!(is_pure_scope_path(
            "/repo/crates/kernel/src/eval.rs",
            &["crates/kernel/src/**".to_owned()]
        ));
    }

    #[test]
    fn dylint_shell_source_scopes_exempts_declared_adapters() {
        let toml_text = "[octet]\nshell_source_scopes = [\n  \"crates/store-core/src/local_disk.rs\",\n  \"tools/net/src/main.rs\",\n  \"./crates/store-core/src/adapters/\",\n]\n";
        let scopes = parse_dylint_shell_source_scopes(toml_text);
        assert_eq!(scopes.len(), 3);
        assert!(is_shell_scope_path(
            "crates/store-core/src/local_disk.rs",
            &scopes
        ));
        assert!(is_shell_scope_path(
            "./crates/store-core/src/local_disk.rs",
            &scopes
        ));
        assert!(!is_shell_scope_path(
            "crates/store-core/src/merkle_world.rs",
            &scopes
        ));
        assert!(is_shell_scope_path("tools/net/src/main.rs", &scopes));
        assert!(is_shell_scope_path(
            "crates/store-core/src/adapters/disk.rs",
            &scopes
        ));
        assert!(!is_shell_scope_path(
            "crates/store-core/src/adapters2/disk.rs",
            &scopes
        ));
        assert!(!is_shell_scope_path(
            "other/crates/store-core/src/adapters/disk.rs",
            &scopes
        ));
    }

    #[test]
    fn shell_scope_path_is_strictly_anchored_and_rejects_wildcards_dots_and_traversal() {
        // Anchored check: `"src/main.rs"` MUST NOT match nested `"crates/noble-pcc-core/src/main.rs"`.
        let anchored = vec!["src/main.rs".to_owned()];
        assert!(is_shell_scope_path("src/main.rs", &anchored));
        assert!(!is_shell_scope_path(
            "crates/noble-pcc-core/src/main.rs",
            &anchored
        ));
        assert!(!is_shell_scope_path("foo/src/main.rs", &anchored));

        // Globs, root dot, empty, and traversal entries MUST all fail closed.
        for bad in [
            "**",
            "*",
            "crates/*/src",
            "crates/foo?.rs",
            ".",
            "./",
            "/",
            "",
            "   ",
            "../foo",
            "crates/../crates/noble-pcc-core/src/main.rs",
            "..",
        ] {
            let bad_scopes = vec![bad.to_owned()];
            assert!(
                !is_shell_scope_path("crates/noble-pcc-core/src/main.rs", &bad_scopes),
                "shell scope `{bad}` must be rejected fail-closed"
            );
            assert!(
                !is_shell_scope_path("foo", &bad_scopes),
                "shell scope `{bad}` must be rejected fail-closed"
            );
        }
    }

    #[test]
    fn parse_dylint_shell_source_scopes_enforces_single_winning_section() {
        // `[octet]` present with omitted `shell_source_scopes` MUST NOT inherit `[slotcar]` or `[tigerstyle]`.
        let omitted_octet = r#"
[octet]
max_lines = 400

[slotcar]
shell_source_scopes = ["crates/store-core/src/local_disk.rs"]

[tigerstyle]
shell_source_scopes = ["crates/store-core/src/legacy.rs"]
"#;
        assert!(parse_dylint_shell_source_scopes(omitted_octet).is_empty());

        // `[octet]` present with explicit empty list MUST NOT fall through either.
        let empty_octet = r#"
[octet]
shell_source_scopes = []

[slotcar]
shell_source_scopes = ["crates/store-core/src/local_disk.rs"]
"#;
        assert!(parse_dylint_shell_source_scopes(empty_octet).is_empty());

        // `[slotcar]` winning section with omitted `shell_source_scopes` MUST NOT inherit `[tigerstyle]`.
        let omitted_slotcar = r#"
[slotcar]
max_lines = 400

[tigerstyle]
shell_source_scopes = ["crates/store-core/src/legacy.rs"]
"#;
        assert!(parse_dylint_shell_source_scopes(omitted_slotcar).is_empty());

        // When only `[slotcar]` is present, its scopes are returned.
        let slotcar_only = r#"
[slotcar]
shell_source_scopes = ["crates/store-core/src/local_disk.rs"]
"#;
        assert_eq!(
            parse_dylint_shell_source_scopes(slotcar_only),
            vec!["crates/store-core/src/local_disk.rs".to_owned()]
        );
    }
}
