//! Per-file name resolution environment used to prove that a function body means the
//! same thing in two files (and in the extraction target module).
//!
//! The environment is deliberately conservative: it only records what a `syn::File`
//! states syntactically (top-level items, `use` leaves, glob imports, trait-candidate
//! imports). Anything it cannot prove identical across files is reported as a reason to
//! fall back to a manual plan.

use std::collections::{BTreeMap, BTreeSet};

use quote::ToTokens;

use super::equivalence::{uses_method_calls, uses_potentially_ambiguous_trait_calls};
use crate::semantic;

/// Names a pattern may refer to as a constant rather than introduce as a fresh binding.
#[derive(Debug, Clone, Default)]
pub(super) struct PatternEnv {
    /// Visible constant-like names (file `const`/`static` items and lowercase imports).
    pub constants: BTreeSet<String>,
    /// Whether the file has a glob import, which may bring arbitrary constants into scope.
    pub has_glob: bool,
}

/// Syntactic import and item environment of one source file.
#[derive(Debug, Clone, Default)]
pub(super) struct FileImportEnv {
    /// Short imported name -> import path keys (attributes + path) introducing it.
    pub imports: BTreeMap<String, BTreeSet<String>>,
    /// Short names introduced by relative (`self::`/`super::`) imports.
    pub relative_names: BTreeSet<String>,
    /// Names of top-level items declared in the file.
    pub local_items: BTreeSet<String>,
    /// Names of top-level `const`/`static` items.
    pub local_consts: BTreeSet<String>,
    /// Glob import path keys (`std::io::*`).
    pub globs: BTreeSet<String>,
    /// Import path keys that may bring trait methods into scope: PascalCase leaves and
    /// `as _` imports.
    pub trait_candidates: BTreeSet<String>,
    /// Whether any glob import is relative (`use super::*;`).
    pub relative_glob: bool,
    /// Whether any trait-candidate import is relative.
    pub relative_trait_candidate: bool,
    /// Method names of top-level trait declarations and trait `impl` blocks, which may
    /// shadow same-named std methods.
    pub local_trait_methods: BTreeSet<String>,
}

fn is_relative_head(seg: &str) -> bool {
    crate::vein_shared::is_relative_head(seg)
}

fn starts_uppercase(name: &str) -> bool {
    name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
}

impl FileImportEnv {
    pub(super) fn from_file(file: &syn::File) -> Self {
        let mut env = Self::default();
        for item in &file.items {
            env.record_item(item);
        }
        env
    }

    fn record_item(&mut self, item: &syn::Item) {
        let name = match item {
            syn::Item::Use(u) => {
                let attrs: String = u
                    .attrs
                    .iter()
                    .map(|a| format!("{} ", a.to_token_stream()))
                    .collect();
                let mut prefix = Vec::new();
                if u.leading_colon.is_some() {
                    prefix.push(String::new());
                }
                self.record_use_tree(&u.tree, &mut prefix, &attrs);
                return;
            }
            syn::Item::Const(c) => {
                self.local_consts.insert(c.ident.to_string());
                Some(c.ident.to_string())
            }
            syn::Item::Static(s) => {
                self.local_consts.insert(s.ident.to_string());
                Some(s.ident.to_string())
            }
            syn::Item::Fn(f) => Some(f.sig.ident.to_string()),
            syn::Item::Struct(s) => Some(s.ident.to_string()),
            syn::Item::Enum(e) => Some(e.ident.to_string()),
            syn::Item::Union(u) => Some(u.ident.to_string()),
            syn::Item::Trait(t) => {
                self.local_trait_methods
                    .extend(t.items.iter().filter_map(|item| match item {
                        syn::TraitItem::Fn(f) => Some(f.sig.ident.to_string()),
                        _ => None,
                    }));
                Some(t.ident.to_string())
            }
            syn::Item::Impl(i) => {
                if i.trait_.is_some() {
                    self.local_trait_methods
                        .extend(i.items.iter().filter_map(|item| match item {
                            syn::ImplItem::Fn(f) => Some(f.sig.ident.to_string()),
                            _ => None,
                        }));
                }
                None
            }
            syn::Item::TraitAlias(t) => Some(t.ident.to_string()),
            syn::Item::Type(t) => Some(t.ident.to_string()),
            syn::Item::Mod(m) => Some(m.ident.to_string()),
            syn::Item::Macro(m) => m.ident.as_ref().map(ToString::to_string),
            syn::Item::ExternCrate(e) => Some(
                e.rename
                    .as_ref()
                    .map_or_else(|| e.ident.to_string(), |(_, r)| r.to_string()),
            ),
            syn::Item::ForeignMod(fm) => {
                for foreign in &fm.items {
                    match foreign {
                        syn::ForeignItem::Fn(f) => {
                            self.local_items.insert(f.sig.ident.to_string());
                        }
                        syn::ForeignItem::Static(s) => {
                            self.local_items.insert(s.ident.to_string());
                            self.local_consts.insert(s.ident.to_string());
                        }
                        syn::ForeignItem::Type(t) => {
                            self.local_items.insert(t.ident.to_string());
                        }
                        _ => {}
                    }
                }
                None
            }
            _ => None,
        };
        if let Some(name) = name {
            self.local_items.insert(name);
        }
    }

    fn record_use_tree(&mut self, tree: &syn::UseTree, prefix: &mut Vec<String>, attrs: &str) {
        let render = |prefix: &[String], leaf: &str| {
            let mut parts: Vec<&str> = prefix.iter().map(String::as_str).collect();
            parts.push(leaf);
            format!("{attrs}{}", parts.join("::"))
        };
        let relative = prefix
            .iter()
            .find(|s| !s.is_empty())
            .is_some_and(|s| is_relative_head(s));
        match tree {
            syn::UseTree::Path(p) => {
                prefix.push(p.ident.to_string());
                self.record_use_tree(&p.tree, prefix, attrs);
                prefix.pop();
            }
            syn::UseTree::Name(n) => {
                let leaf = n.ident.to_string();
                let (name, key) = if leaf == "self" {
                    let Some(parent) = prefix.last() else {
                        return;
                    };
                    (parent.clone(), format!("{attrs}{}", prefix.join("::")))
                } else {
                    let key = render(prefix, &leaf);
                    (leaf, key)
                };
                let relative = relative || is_relative_head(&name);
                self.record_import(name, key, relative);
            }
            syn::UseTree::Rename(r) => {
                let orig = r.ident.to_string();
                let rename = r.rename.to_string();
                let (target_path, relative) = if orig == "self" {
                    if prefix.iter().all(String::is_empty) {
                        (render(prefix, &orig), true)
                    } else {
                        (format!("{attrs}{}", prefix.join("::")), relative)
                    }
                } else {
                    let rel = relative
                        || (prefix.iter().all(String::is_empty) && is_relative_head(&orig));
                    (render(prefix, &orig), rel)
                };
                let key = format!("{target_path} as {rename}");
                if rename == "_" {
                    self.trait_candidates.insert(key);
                    self.relative_trait_candidate |= relative;
                    return;
                }
                self.record_import(rename, key, relative);
            }
            syn::UseTree::Glob(_) => {
                self.globs.insert(render(prefix, "*"));
                self.relative_glob |= relative;
            }
            syn::UseTree::Group(g) => {
                for item in &g.items {
                    self.record_use_tree(item, prefix, attrs);
                }
            }
        }
    }

    fn record_import(&mut self, name: String, key: String, relative: bool) {
        if relative {
            self.relative_names.insert(name.clone());
        }
        if starts_uppercase(&name) {
            self.trait_candidates.insert(key.clone());
            self.relative_trait_candidate |= relative;
        }
        self.imports.entry(name).or_default().insert(key);
    }

    /// Whether every leaf introduced by `u` is already imported in `self` with the exact same
    /// canonical path and attributes.
    pub(super) fn covers_use(&self, u: &syn::ItemUse) -> bool {
        let mut req = Self::default();
        req.record_item(&syn::Item::Use(u.clone()));
        let has_any =
            !req.imports.is_empty() || !req.trait_candidates.is_empty() || !req.globs.is_empty();
        if !has_any {
            return false;
        }
        req.imports.iter().all(|(name, keys)| {
            self.imports
                .get(name)
                .is_some_and(|have| keys.is_subset(have))
        }) && req.trait_candidates.is_subset(&self.trait_candidates)
            && req.globs.is_subset(&self.globs)
    }

    /// Pattern environment: file constants/statics plus every lowercase imported name
    /// (which may be an imported constant).
    pub(super) fn pattern_env(&self) -> PatternEnv {
        let mut constants = self.local_consts.clone();
        constants.extend(
            self.imports
                .keys()
                .filter(|name| !starts_uppercase(name))
                .cloned(),
        );
        PatternEnv {
            constants,
            has_glob: !self.globs.is_empty(),
        }
    }
}

/// What the extracted body needs from its environment.
pub(super) struct BodyNeeds<'a> {
    /// Free identifiers referenced by the function (signature + body).
    pub free_idents: &'a BTreeSet<String>,
    /// Whether the body calls methods (possibly provided by imported traits).
    pub uses_methods: bool,
    /// The body, when every call in it is a guaranteed std inherent/prelude method that
    /// needs no trait import; `None` when some call may depend on a trait import.
    pub prelude_only_body: Option<&'a syn::ItemFn>,
}

impl<'a> BodyNeeds<'a> {
    pub(super) fn for_fn(free_idents: &'a BTreeSet<String>, func: &'a syn::ItemFn) -> Self {
        Self {
            free_idents,
            uses_methods: uses_method_calls(func),
            prelude_only_body: (!uses_potentially_ambiguous_trait_calls(func)).then_some(func),
        }
    }
}

/// Prove that every free name of a cross-file clone pair resolves identically in both
/// files; otherwise return a human-readable reason.
pub(super) fn check_cross_file_resolution(
    canon: (&str, &FileImportEnv),
    dup: (&str, &FileImportEnv),
    needs: &BodyNeeds<'_>,
) -> Result<(), String> {
    let (canon_path, canon_env) = canon;
    let (dup_path, dup_env) = dup;
    for name in needs.free_idents {
        if is_relative_head(name) {
            return Err(format!(
                "function body uses a relative `{name}::` path that would resolve differently in the target module"
            ));
        }
        for (path, env) in [(canon_path, canon_env), (dup_path, dup_env)] {
            if env.local_items.contains(name) {
                return Err(format!(
                    "`{name}` refers to an item declared locally in `{path}`; move it to a shared module first"
                ));
            }
            if env.relative_names.contains(name) {
                let keys = env
                    .imports
                    .get(name)
                    .map(|set| set.iter().cloned().collect::<Vec<_>>().join(", "))
                    .unwrap_or_default();
                return Err(format!(
                    "`{name}` is imported through a relative `super::`/`self::` import (`use {keys};`) in `{path}`; rewrite it as a `crate::` path before extracting"
                ));
            }
        }
        let canon_res = canon_env.imports.get(name);
        let dup_res = dup_env.imports.get(name);
        if canon_res != dup_res {
            let show = |res: Option<&BTreeSet<String>>| {
                res.map_or_else(
                    || "<prelude/glob>".to_owned(),
                    |set| set.iter().cloned().collect::<Vec<_>>().join(" | "),
                )
            };
            return Err(format!(
                "`{name}` resolves to `{}` in `{canon_path}` but `{}` in `{dup_path}`",
                show(canon_res),
                show(dup_res)
            ));
        }
        if canon_res.is_none() {
            if canon_env.globs != dup_env.globs {
                return Err(format!(
                    "`{name}` may resolve through differing glob imports in `{canon_path}` and `{dup_path}`"
                ));
            }
            if canon_env.relative_glob {
                return Err(format!(
                    "`{name}` may resolve through a relative glob import in `{canon_path}`"
                ));
            }
        }
    }
    if needs.uses_methods {
        if canon_env.trait_candidates != dup_env.trait_candidates {
            check_prelude_only_methods((canon_path, canon_env), (dup_path, dup_env), needs)?;
        }
        if canon_env.globs != dup_env.globs {
            return Err(format!(
                "method calls may depend on glob imports that differ between `{canon_path}` and `{dup_path}`"
            ));
        }
        if canon_env.relative_trait_candidate || canon_env.relative_glob {
            return Err(format!(
                "method calls may depend on a relative `self::`/`super::` trait import in `{canon_path}`"
            ));
        }
    }
    Ok(())
}

/// Differing trait imports are harmless when every call is a guaranteed std inherent or
/// prelude method, no glob import can bring an unknown trait into scope, neither file
/// declares or implements a trait method with a called name, and every import in the
/// symmetric difference is an allowlisted std/core/alloc item whose method names are
/// disjoint from the called methods.
fn check_prelude_only_methods(
    canon: (&str, &FileImportEnv),
    dup: (&str, &FileImportEnv),
    needs: &BodyNeeds<'_>,
) -> Result<(), String> {
    let (canon_path, dup_path) = (canon.0, dup.0);
    let differ = || {
        format!(
            "method calls may depend on trait imports that differ between `{canon_path}` and `{dup_path}`"
        )
    };
    let Some(func) = needs.prelude_only_body else {
        return Err(differ());
    };
    for (path, env) in [canon, dup] {
        if !env.globs.is_empty() {
            return Err(format!(
                "method calls may depend on glob imports in `{path}` while trait imports differ between `{canon_path}` and `{dup_path}`"
            ));
        }
    }
    let called = semantic::call_profile(func).method_names;
    for (path, env) in [canon, dup] {
        if let Some(name) = called.intersection(&env.local_trait_methods).next() {
            return Err(format!(
                "method `{name}` may resolve to a trait method declared in `{path}`, and trait imports differ between `{canon_path}` and `{dup_path}`"
            ));
        }
    }
    let differing = canon
        .1
        .trait_candidates
        .symmetric_difference(&dup.1.trait_candidates);
    for key in differing {
        let Some(methods) = semantic::known_std_import_methods(trait_candidate_path(key)) else {
            return Err(format!(
                "{}: `{key}` is not an allowlisted std trait import",
                differ()
            ));
        };
        if let Some(name) = methods.iter().find(|m| called.contains(**m)) {
            return Err(format!(
                "{}: `{key}` provides called method `{name}`",
                differ()
            ));
        }
    }
    Ok(())
}

/// Import path of a trait-candidate key, without any `as` rename.
fn trait_candidate_path(key: &str) -> &str {
    key.split_once(" as ").map_or(key, |(path, _)| path)
}

/// Names and globs the extraction adds to a target module, accumulated across actions.
#[derive(Debug, Clone, Default)]
pub(super) struct TargetModuleState {
    /// Function names already planned into the target.
    pub fn_names: BTreeSet<String>,
    /// Short name -> import path keys planned into the target.
    pub imports: BTreeMap<String, BTreeSet<String>>,
    /// Glob imports planned into the target.
    pub globs: BTreeSet<String>,
    /// Free identifiers of planned functions that rely on prelude/glob resolution.
    pub unimported_free: BTreeSet<String>,
}

/// Existing (scanned) target module contents, if any.
pub(super) struct ExistingTarget<'a> {
    pub env: &'a FileImportEnv,
    /// Every identifier token in the existing target file.
    pub idents: &'a BTreeSet<String>,
}

/// Prove that adding the canonical function (with its needed imports) to the target
/// module neither changes what its names resolve to nor shadows anything already there.
pub(super) fn check_target_module(
    canon_env: &FileImportEnv,
    needs: &BodyNeeds<'_>,
    existing: Option<&ExistingTarget<'_>>,
    planned: &TargetModuleState,
) -> Result<TargetModuleState, String> {
    let empty = FileImportEnv::default();
    let target_env = existing.map_or(&empty, |e| e.env);
    let target_occupied = |name: &str| {
        existing.is_some_and(|e| e.idents.contains(name)) || planned.unimported_free.contains(name)
    };
    let target_resolution = |name: &str| -> BTreeSet<String> {
        let mut paths = target_env.imports.get(name).cloned().unwrap_or_default();
        if let Some(p) = planned.imports.get(name) {
            paths.extend(p.iter().cloned());
        }
        paths
    };

    let mut added = TargetModuleState::default();
    for name in needs.free_idents {
        if target_env.local_items.contains(name) || planned.fn_names.contains(name) {
            return Err(format!(
                "`{name}` would resolve to an item already defined in the target module"
            ));
        }
        let wanted = canon_env.imports.get(name).cloned().unwrap_or_default();
        let have = target_resolution(name);
        if wanted.is_empty() {
            if !have.is_empty() {
                return Err(format!(
                    "`{name}` would be shadowed by an import already present in the target module"
                ));
            }
            added.unimported_free.insert(name.clone());
            continue;
        }
        if !have.is_empty() && have != wanted {
            return Err(format!(
                "`{name}` is already imported from a different path in the target module"
            ));
        }
        if have.is_empty() && target_occupied(name) {
            return Err(format!(
                "importing `{name}` into the target module would shadow an existing use of that name"
            ));
        }
        added.imports.insert(name.clone(), wanted);
    }
    if needs.uses_methods {
        for (name, keys) in &canon_env.imports {
            if !keys.iter().any(|k| canon_env.trait_candidates.contains(k)) {
                continue;
            }
            let have = target_resolution(name);
            if !have.is_empty() && &have != keys {
                return Err(format!(
                    "trait import `{name}` conflicts with a different import in the target module"
                ));
            }
            if have.is_empty() && (target_env.local_items.contains(name) || target_occupied(name)) {
                return Err(format!(
                    "importing trait `{name}` into the target module would shadow an existing name"
                ));
            }
            added.imports.insert(name.clone(), keys.clone());
        }
    }

    let target_globs: BTreeSet<&String> = target_env.globs.iter().chain(&planned.globs).collect();
    let target_has_content = existing.is_some() || !planned.fn_names.is_empty();
    let canon_globs: BTreeSet<&String> = canon_env.globs.iter().collect();
    if target_has_content && target_globs != canon_globs {
        return Err(
            "glob imports of the source file differ from those already in the target module"
                .to_owned(),
        );
    }
    added.globs = canon_env.globs.clone();
    Ok(added)
}

impl TargetModuleState {
    pub(super) fn merge(&mut self, fn_name: String, other: TargetModuleState) {
        self.fn_names.insert(fn_name);
        for (name, keys) in other.imports {
            self.imports.entry(name).or_default().extend(keys);
        }
        self.globs.extend(other.globs);
        self.unimported_free.extend(other.unimported_free);
    }
}

/// Every identifier token of `file`.
pub(super) fn file_idents(file: &syn::File) -> BTreeSet<String> {
    fn walk(stream: proc_macro2::TokenStream, out: &mut BTreeSet<String>) {
        for tree in stream {
            match tree {
                proc_macro2::TokenTree::Ident(id) => {
                    out.insert(id.to_string());
                }
                proc_macro2::TokenTree::Group(g) => walk(g.stream(), out),
                proc_macro2::TokenTree::Punct(_) | proc_macro2::TokenTree::Literal(_) => {}
            }
        }
    }
    let mut out = BTreeSet::new();
    walk(file.to_token_stream(), &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn env(src: &str) -> FileImportEnv {
        FileImportEnv::from_file(&syn::parse_file(src).unwrap())
    }

    #[test]
    fn records_imports_items_globs_and_trait_candidates() {
        let e = env(
            "use std::io::{self, Read};\nuse std::fmt::Write as _;\nuse crate::a::N as M;\nuse super::helpers::scale;\nuse std::collections::*;\nconst one: u8 = 1;\nfn local() {}\nmod m {}\n",
        );
        assert_eq!(
            e.imports
                .get("io")
                .map(|s| s.iter().cloned().collect::<Vec<_>>()),
            Some(vec!["std::io".to_owned()])
        );
        assert!(e.imports.contains_key("Read"));
        assert!(e.imports.contains_key("M"));
        assert!(e.relative_names.contains("scale"));
        assert!(e.trait_candidates.contains("std::io::Read"));
        assert!(e.trait_candidates.contains("std::fmt::Write as _"));
        assert!(e.globs.contains("std::collections::*"));
        assert!(e.local_items.contains("one"));
        assert!(e.local_items.contains("local"));
        assert!(e.local_items.contains("m"));
        let pat = e.pattern_env();
        assert!(pat.constants.contains("one"));
        assert!(pat.constants.contains("scale"));
        assert!(pat.has_glob);
    }

    #[test]
    fn differing_import_paths_for_same_name_are_rejected() {
        let a = env("use crate::a::N;\n");
        let b = env("use crate::b::N;\n");
        let free = BTreeSet::from(["N".to_owned()]);
        let needs = BodyNeeds {
            free_idents: &free,
            uses_methods: false,
            prelude_only_body: None,
        };
        let err =
            check_cross_file_resolution(("src/x.rs", &a), ("src/y.rs", &b), &needs).unwrap_err();
        assert!(
            err.contains("crate::a::N") && err.contains("crate::b::N"),
            "{err}"
        );
        assert!(check_cross_file_resolution(("src/x.rs", &a), ("src/y.rs", &a), &needs).is_ok());
    }

    #[test]
    fn self_as_alias_matches_direct_module_alias() {
        let grouped = env("use std::collections::{self as col, HashMap};\n");
        let direct = env("use std::collections as col;\n");
        assert_eq!(grouped.imports.get("col"), direct.imports.get("col"));
        let item_use: syn::ItemUse = syn::parse_str("use std::collections as col;").unwrap();
        assert!(grouped.covers_use(&item_use));
    }

    fn check_methods(canon_src: &str, dup_src: &str, body: &str) -> Result<(), String> {
        let func: syn::ItemFn = syn::parse_str(body).unwrap();
        let free = BTreeSet::new();
        let needs = BodyNeeds::for_fn(&free, &func);
        check_cross_file_resolution(
            ("src/x.rs", &env(canon_src)),
            ("src/y.rs", &env(dup_src)),
            &needs,
        )
    }

    #[test]
    fn differing_trait_imports_allowed_for_prelude_only_method_calls() {
        let canon = "use std::io::Read;\n";
        let dup = "use std::fmt::Display;\n";
        let safe = "fn f(v: &[u8], s: &str) -> usize { let mut out = Vec::new(); out.push(s.to_owned()); if v.is_empty() { 0 } else { v.len().wrapping_add(out.len()) } }";
        assert_eq!(check_methods(canon, dup, safe), Ok(()));

        // Calls that may need a trait import stay rejected.
        for body in [
            "fn f(x: &S) { x.helper(); }",
            "fn f(o: &mut String) { let _ = write!(o, \"x\"); }",
            "fn f(x: &S) -> usize { Trait::helper(x).len() }",
        ] {
            let err = check_methods(canon, dup, body).unwrap_err();
            assert!(err.contains("trait imports that differ"), "{body}: {err}");
        }
    }

    #[test]
    fn prelude_only_relaxation_requires_no_globs_or_local_trait_shadowing() {
        let safe = "fn f(v: &[u8]) -> usize { v.len() }";
        let err = check_methods(
            "use std::io::Read;\nuse std::io::*;\n",
            "use std::io::*;\n",
            safe,
        )
        .unwrap_err();
        assert!(err.contains("glob imports"), "{err}");

        let shadowing = "use std::io::Read;\ntrait Ext { fn len(&self) -> usize; }\n";
        let err = check_methods(shadowing, "", safe).unwrap_err();
        assert!(
            err.contains("method `len`") && err.contains("src/x.rs"),
            "{err}"
        );

        let impl_shadow = "impl ext::Ext for [u8] { fn len(&self) -> usize { 0 } }\n";
        let err = check_methods("use std::io::Read;\n", impl_shadow, safe).unwrap_err();
        assert!(
            err.contains("method `len`") && err.contains("src/y.rs"),
            "{err}"
        );

        // Equal trait imports keep the pre-existing behavior.
        assert_eq!(check_methods(shadowing, shadowing, safe), Ok(()));
    }

    #[test]
    fn differing_user_trait_imports_are_rejected_even_for_prelude_only_calls() {
        // Both traits may define `len(&self) -> usize` for `[u8]` (e.g. on `&[u8]`, which
        // method probing reaches before the inherent `[u8]::len`).
        let safe = "fn f(v: &[u8]) -> usize { v.len() }";
        let err = check_methods(
            "use crate::trait_a::ExtA;\n",
            "use crate::trait_b::ExtB;\n",
            safe,
        )
        .unwrap_err();
        assert!(
            err.contains("trait imports that differ") && err.contains("crate::trait_a::ExtA"),
            "{err}"
        );
        let err = check_methods("", "use crate::ext::LenExt as _;\n", safe).unwrap_err();
        assert!(err.contains("crate::ext::LenExt as _"), "{err}");

        // Allowlisted std traits (any root, renamed or `as _`) stay waived when their
        // methods are disjoint from the calls...
        assert_eq!(
            check_methods(
                "use core::fmt::Write as _;\nuse ::std::hash::Hash;\n",
                "use std::io::BufRead as Br;\n",
                safe
            ),
            Ok(())
        );
        // ...but not when the body calls one of their methods.
        let bytes = "fn f(v: &[u8]) -> usize { v.bytes().len() }";
        let err = check_methods("use std::io::Read;\n", "", bytes).unwrap_err();
        assert!(
            err.contains("`std::io::Read` provides called method `bytes`"),
            "{err}"
        );
    }
}
