//! Workspace-aware cross-crate extraction.
//!
//! An exact clone pair living in two crates of one workspace is extracted as a `pub fn`
//! into `<target_root>src/vein_shared.rs` of the crate recommended by
//! [`WorkspaceGraph::recommend_shared_crate`]: `pub mod vein_shared;` is declared in the
//! target's `src/lib.rs`, every member crate lacking a direct dependency on the target
//! gets a path dependency in its `Cargo.toml`, and both functions delegate to the helper.
//! The helper must not depend on its source crate: no `crate::`/`self::`/`super::` paths,
//! only `std`/`core`/`alloc` imports, and only prelude names otherwise. Anything not
//! provably safe becomes a manual plan.

use std::collections::{BTreeMap, BTreeSet};

use quote::ToTokens;
use syn::visit::Visit;

use super::cluster_plan::{CallStyle, GroupMode, GroupTarget, HelperVis};
use super::edits::FlattenedUse;
use super::planner::{Planner, split_crate_src_prefix};
use super::resolve::FileImportEnv;
use super::{ExtractionActionKind, FileEdit, FileEditKind};
use crate::index::CodeUnitRef;
use crate::macro_ast::{FormatMacroArg, ParsedMacroBody, parse_known_macro};
use crate::workspace::{SharedCrateRecommendation, WorkspaceCrate, WorkspaceGraph};

/// Module the cross-crate helper is extracted into when `extract_to` names none.
const DEFAULT_MODULE: &str = "vein_shared";

/// Crates every target crate can name without a `Cargo.toml` dependency.
const STD_ROOTS: &[&str] = &["std", "core", "alloc"];

/// Unimported names guaranteed to resolve identically in every (`std`) crate: primitive
/// types and the Rust 2021 prelude.
const PRELUDE_NAMES: &[&str] = &[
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
    "Option",
    "Some",
    "None",
    "Result",
    "Ok",
    "Err",
    "Vec",
    "String",
    "Box",
    "ToString",
    "ToOwned",
    "Clone",
    "Copy",
    "Default",
    "Drop",
    "Eq",
    "PartialEq",
    "Ord",
    "PartialOrd",
    "Fn",
    "FnMut",
    "FnOnce",
    "Iterator",
    "IntoIterator",
    "DoubleEndedIterator",
    "ExactSizeIterator",
    "Extend",
    "FromIterator",
    "AsRef",
    "AsMut",
    "From",
    "Into",
    "TryFrom",
    "TryInto",
    "Send",
    "Sync",
    "Sized",
    "Unpin",
    "drop",
];

/// Extern-crate names a workspace crate can never be referred to by.
const RESERVED_CRATE_IDENTS: &[&str] = &[
    "std",
    "core",
    "alloc",
    "proc_macro",
    "test",
    "crate",
    "self",
    "super",
];

impl Planner<'_> {
    /// Extract the exact cross-crate pair `canonical`/`duplicate` into a shared crate.
    pub(super) fn plan_cross_crate_pair(
        &mut self,
        canonical: &CodeUnitRef,
        duplicate: &CodeUnitRef,
    ) -> Result<(), String> {
        let graph: &WorkspaceGraph = self
            .workspace
            .ok_or_else(|| "cross-crate extraction needs the workspace manifests".to_owned())?;
        let repo = canonical.repo.as_str();
        let (target_crate, target_root, mut needing) =
            match graph.recommend_shared_crate(repo, &canonical.path, &duplicate.path) {
                Some(SharedCrateRecommendation::ExistingCommonDependency {
                    target_crate,
                    target_root,
                }) => (target_crate, target_root, BTreeSet::new()),
                Some(SharedCrateRecommendation::SafeDependencyAddition {
                    target_crate,
                    target_root,
                    crates_needing_dep,
                }) => (
                    target_crate,
                    target_root,
                    crates_needing_dep.into_iter().collect::<BTreeSet<_>>(),
                ),
                Some(SharedCrateRecommendation::NewSharedCrateNeeded {
                    suggested_name,
                    reason,
                }) => {
                    return Err(format!(
                        "{reason}; create a shared crate such as `{suggested_name}` first"
                    ));
                }
                None => {
                    return Err(
                        "the workspace graph does not map both files to two distinct crates"
                            .to_owned(),
                    );
                }
            };
        let target = graph
            .get(repo, &target_crate)
            .ok_or_else(|| format!("crate `{target_crate}` is missing from the workspace graph"))?;
        self.check_target_is_rust_lib(target)?;
        let lib_path = format!("{target_root}src/lib.rs");
        let lib_src = self
            .sources
            .get(&(repo.to_owned(), lib_path.clone()))
            .ok_or_else(|| {
                format!(
                    "target crate `{target_crate}` has no `{lib_path}` among the scanned sources"
                )
            })?;
        let lib_file =
            syn::parse_file(lib_src).map_err(|e| format!("`{lib_path}` does not parse: {e}"))?;
        if lib_file.attrs.iter().any(|a| a.path().is_ident("no_std")) {
            return Err(format!(
                "target crate `{target_crate}` is `#![no_std]`; extract manually"
            ));
        }
        let target_ident = self.lib_ident(target)?;

        let mut dep_idents = BTreeMap::new();
        for unit in [canonical, duplicate] {
            let krate = graph
                .crate_for_file(repo, &unit.path)
                .ok_or_else(|| format!("no workspace crate owns `{}`", unit.path))?;
            let prefix = split_crate_src_prefix(&unit.path)
                .map(|(prefix, _)| prefix)
                .filter(|prefix| *prefix == krate.root_prefix)
                .ok_or_else(|| {
                    format!(
                        "`{}` is not under `{}src/` of its crate",
                        unit.path, krate.root_prefix
                    )
                })?;
            if krate.name == target_crate {
                self.check_target_crate_member(unit, prefix)?;
                continue;
            }
            self.check_edition_2018_plus(krate)?;
            let ident = match self.direct_dependency_key(krate, &target_crate)? {
                Some((key, renamed)) => {
                    needing.remove(&krate.name);
                    if renamed {
                        key.replace('-', "_")
                    } else {
                        target_ident.clone()
                    }
                }
                None => {
                    needing.insert(krate.name.clone());
                    target_ident.clone()
                }
            };
            if RESERVED_CRATE_IDENTS.contains(&ident.as_str()) {
                return Err(format!(
                    "crate `{target_crate}` would be named `{ident}`, which is reserved for a built-in crate"
                ));
            }
            dep_idents.insert(prefix.to_owned(), ident);
        }

        let mut extra_edits = Vec::new();
        for name in &needing {
            let krate = graph
                .get(repo, name)
                .ok_or_else(|| format!("crate `{name}` is missing from the workspace graph"))?;
            let manifest = self
                .manifests
                .get(&(repo.to_owned(), krate.manifest_path.clone()))
                .ok_or_else(|| format!("`{}` was not provided", krate.manifest_path))?;
            extra_edits.push(dependency_edit(
                repo,
                &krate.manifest_path,
                manifest,
                &target_crate,
                &relative_dir(&krate.root_prefix, &target_root),
            )?);
        }

        let module = self.cross_crate_module();
        let group_target = GroupTarget {
            repo: repo.to_owned(),
            crate_prefix: target_root.clone(),
            path: format!("{target_root}src/{module}.rs"),
            segments: vec![module],
            vis: HelperVis::Pub,
            calls: CallStyle::CrossCrate {
                target_prefix: target_root,
                dep_idents,
            },
            kind: ExtractionActionKind::CrossCrateExtract,
            extra_edits,
        };
        self.extract_group(
            &[canonical.clone(), duplicate.clone()],
            &group_target,
            GroupMode::Pair,
        )
    }

    /// Module name for cross-crate helpers: the file stem of `extract_to` when it is a
    /// plain module name, else `vein_shared`.
    fn cross_crate_module(&self) -> String {
        self.config
            .extract_to
            .as_deref()
            .and_then(|path| path.rsplit(['/', '\\']).next())
            .and_then(|file| file.strip_suffix(".rs"))
            .filter(|stem| {
                !stem.is_empty()
                    && !matches!(*stem, "lib" | "main" | "mod")
                    && !stem.starts_with(|c: char| c.is_ascii_digit())
                    && stem.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            })
            .unwrap_or(DEFAULT_MODULE)
            .to_owned()
    }

    /// Rust identifier of `krate`'s library: `[lib].name`, else its package name with `-`
    /// replaced by `_`.
    fn lib_ident(&self, krate: &WorkspaceCrate) -> Result<String, String> {
        let manifest = self.parsed_manifest(krate)?;
        Ok(manifest
            .get("lib")
            .and_then(|lib| lib.get("name"))
            .and_then(toml::Value::as_str)
            .map_or_else(|| krate.name.replace('-', "_"), str::to_owned))
    }

    fn parsed_manifest(&self, krate: &WorkspaceCrate) -> Result<toml::Table, String> {
        let text = self
            .manifests
            .get(&(krate.repo.clone(), krate.manifest_path.clone()))
            .ok_or_else(|| format!("`{}` was not provided", krate.manifest_path))?;
        text.parse::<toml::Table>()
            .map_err(|e| format!("`{}` is not valid TOML: {e}", krate.manifest_path))
    }

    /// Verify the target crate builds a regular Rust library (`lib` or `rlib`) rather than
    /// a `proc-macro` or C/foreign-only library (`cdylib`/`staticlib`/`dylib`).
    fn check_target_is_rust_lib(&self, target: &WorkspaceCrate) -> Result<(), String> {
        let manifest = self.parsed_manifest(target)?;
        let Some(lib) = manifest.get("lib").and_then(toml::Value::as_table) else {
            return Ok(());
        };
        let is_proc_macro = lib
            .get("proc-macro")
            .or_else(|| lib.get("proc_macro"))
            .and_then(toml::Value::as_bool)
            == Some(true);
        if is_proc_macro {
            return Err(format!(
                "target crate `{}` is a proc-macro crate (`[lib] proc-macro = true`), which cannot export regular library modules",
                target.name
            ));
        }
        if let Some(crate_type) = lib.get("crate-type").or_else(|| lib.get("crate_type")) {
            let valid = crate_type.as_array().is_some_and(|types| {
                types
                    .iter()
                    .filter_map(toml::Value::as_str)
                    .any(|ty| matches!(ty, "lib" | "rlib"))
            });
            if !valid {
                return Err(format!(
                    "target crate `{}` sets `[lib].crate-type` without `\"lib\"` or `\"rlib\"`",
                    target.name
                ));
            }
        }
        Ok(())
    }

    /// Verify a consumer crate compiles with Rust edition >= 2018 (explicit or inherited via
    /// `edition.workspace = true`), where leading-`::` paths (`::<dep>::...`) resolve strictly
    /// in the extern prelude and cannot be shadowed by local modules.
    fn check_edition_2018_plus(&self, krate: &WorkspaceCrate) -> Result<(), String> {
        let manifest = self.parsed_manifest(krate)?;
        let edition = match manifest.get("package").and_then(|p| p.get("edition")) {
            Some(toml::Value::String(s)) => Some(s.clone()),
            Some(toml::Value::Table(t))
                if t.get("workspace").and_then(toml::Value::as_bool) == Some(true) =>
            {
                self.workspace_package_edition(&krate.repo, &krate.root_prefix)?
            }
            Some(_) => {
                return Err(format!(
                    "`{}` has an unrecognized `package.edition` entry",
                    krate.manifest_path
                ));
            }
            None => None,
        };
        let Some(edition) = edition else {
            return Err(format!(
                "`{}` does not specify `package.edition` >= 2018 (defaults to Rust 2015, where `::crate_name::...` is crate-relative)",
                krate.manifest_path
            ));
        };
        let year: u32 = edition.parse().map_err(|_| {
            format!(
                "`{}` has unrecognized Rust edition `{edition}`",
                krate.manifest_path
            )
        })?;
        if year < 2018 {
            return Err(format!(
                "`{}` uses Rust edition `{edition}` (< 2018), where `::crate_name::...` is crate-relative",
                krate.manifest_path
            ));
        }
        Ok(())
    }

    /// Resolve `[workspace.package].edition` from the nearest enclosing workspace manifest.
    fn workspace_package_edition(
        &self,
        repo: &str,
        root_prefix: &str,
    ) -> Result<Option<String>, String> {
        let mut dir = root_prefix.trim_end_matches('/');
        loop {
            let path = if dir.is_empty() {
                "Cargo.toml".to_owned()
            } else {
                format!("{dir}/Cargo.toml")
            };
            if let Some(text) = self.manifests.get(&(repo.to_owned(), path.clone())) {
                let table: toml::Table = text
                    .parse()
                    .map_err(|e| format!("`{path}` is not valid TOML: {e}"))?;
                if let Some(workspace) = table.get("workspace").and_then(toml::Value::as_table) {
                    return Ok(workspace
                        .get("package")
                        .and_then(|p| p.get("edition"))
                        .and_then(toml::Value::as_str)
                        .map(str::to_owned));
                }
            }
            if dir.is_empty() {
                break;
            }
            dir = dir.rsplit_once('/').map_or("", |(parent, _)| parent);
        }
        Ok(None)
    }

    /// The `[dependencies]` key through which `krate` already depends on `target` directly,
    /// with whether it renames the package; `None` when there is no direct dependency.
    fn direct_dependency_key(
        &self,
        krate: &WorkspaceCrate,
        target: &str,
    ) -> Result<Option<(String, bool)>, String> {
        let manifest = self.parsed_manifest(krate)?;
        let found = manifest
            .get("dependencies")
            .and_then(toml::Value::as_table)
            .and_then(|deps| {
                deps.iter().find_map(|(key, spec)| {
                    let package = spec.get("package").and_then(toml::Value::as_str);
                    (package.unwrap_or(key) == target)
                        .then(|| (key.clone(), package.is_some(), spec))
                })
            });
        if let Some((key, renamed, spec)) = found {
            if spec.get("optional").and_then(toml::Value::as_bool) == Some(true) {
                return Err(format!(
                    "`{}` declares `{key}` as an optional dependency (`optional = true`), so `{target}` is not unconditionally available",
                    krate.manifest_path
                ));
            }
            return Ok(Some((key, renamed)));
        }
        if krate.local_deps.iter().any(|d| d == target) {
            return Err(format!(
                "`{}` depends on `{target}` only through a target-specific table",
                krate.manifest_path
            ));
        }
        Ok(None)
    }

    /// A member inside the target crate calls the helper through `crate::`, which is only
    /// the library root for files compiled into the library.
    fn check_target_crate_member(&self, unit: &CodeUnitRef, prefix: &str) -> Result<(), String> {
        let rel = unit
            .path
            .strip_prefix(&format!("{prefix}src/"))
            .unwrap_or_default();
        if rel == "main.rs" || rel.starts_with("bin/") {
            return Err(format!(
                "`{}` belongs to a binary target, where `crate::` is not the library root",
                unit.path
            ));
        }
        let top = rel
            .split('/')
            .next()
            .unwrap_or_default()
            .trim_end_matches(".rs");
        let main_key = (unit.repo.clone(), format!("{prefix}src/main.rs"));
        let in_bin = self.parsed_files.get(&main_key).is_some_and(|main| {
            main.items
                .iter()
                .any(|item| matches!(item, syn::Item::Mod(m) if m.ident == top))
        });
        if in_bin {
            return Err(format!(
                "`{}` is a module of the binary root `{}`, where `crate::` is not the library root",
                unit.path, main_key.1
            ));
        }
        Ok(())
    }
}

fn is_cfg_attr(attr: &syn::Attribute) -> bool {
    attr.path()
        .segments
        .last()
        .is_some_and(|seg| seg.ident == "cfg" || seg.ident == "cfg_attr")
}

/// First path segment of a single-leaf `use` tree.
fn extract_use_head(tree: &syn::UseTree) -> Option<String> {
    match tree {
        syn::UseTree::Path(p) => Some(p.ident.to_string()),
        syn::UseTree::Name(n) => Some(n.ident.to_string()),
        syn::UseTree::Rename(r) => Some(r.ident.to_string()),
        syn::UseTree::Glob(_) | syn::UseTree::Group(_) => None,
    }
}

/// Token-level fallback for unparsed macro bodies: catch any leading-`::` crate root outside
/// `STD_ROOTS`.
fn scan_leading_colon_tokens(stream: proc_macro2::TokenStream) -> Option<String> {
    let trees: Vec<proc_macro2::TokenTree> = stream.into_iter().collect();
    for (idx, tree) in trees.iter().enumerate() {
        match tree {
            proc_macro2::TokenTree::Group(g) => {
                if let Some(root) = scan_leading_colon_tokens(g.stream()) {
                    return Some(root);
                }
            }
            proc_macro2::TokenTree::Ident(id) => {
                let prev_is_path = idx >= 2
                    && matches!(trees.get(idx - 1), Some(proc_macro2::TokenTree::Punct(p)) if p.as_char() == ':')
                    && matches!(trees.get(idx - 2), Some(proc_macro2::TokenTree::Punct(p)) if p.as_char() == ':');
                if !prev_is_path {
                    continue;
                }
                let preceded_by_path_head = idx >= 3
                    && matches!(
                        trees.get(idx - 3),
                        Some(proc_macro2::TokenTree::Ident(_))
                            | Some(proc_macro2::TokenTree::Group(_))
                    );
                let preceded_by_angle = idx >= 3
                    && matches!(
                        trees.get(idx - 3),
                        Some(proc_macro2::TokenTree::Punct(p)) if p.as_char() == '>'
                    )
                    && !(idx >= 4
                        && matches!(
                            trees.get(idx - 4),
                            Some(proc_macro2::TokenTree::Punct(p))
                                if matches!(p.as_char(), '-' | '=' | '>')
                        ));
                if !preceded_by_path_head && !preceded_by_angle {
                    let name = id.to_string();
                    if !STD_ROOTS.contains(&name.as_str()) {
                        return Some(name);
                    }
                }
            }
            proc_macro2::TokenTree::Punct(_) | proc_macro2::TokenTree::Literal(_) => {}
        }
    }
    None
}

/// AST scan over a candidate cross-crate helper's attributes, signature, and body for:
/// 1. `#[cfg(...)]` / `#[cfg_attr(...)]` attributes (source-crate feature gates do not port).
/// 2. Leading-`::` absolute paths (`::other_crate::...`) whose root is outside `STD_ROOTS`.
#[derive(Default)]
struct CrossCrateAstScan {
    cfg_attr: Option<String>,
    bad_leading_root: Option<String>,
}

impl CrossCrateAstScan {
    fn visit_qpath(&mut self, qself: Option<&syn::QSelf>, path: &syn::Path) {
        if let Some(q) = qself {
            self.visit_qself(q);
            if q.position == 0 {
                // `<Ty>::item` sets `path.leading_colon = Some(::)` for the associated item;
                // inspect generic arguments on segments without treating `::item` as a crate root.
                for seg in &path.segments {
                    self.visit_path_arguments(&seg.arguments);
                }
                return;
            }
        }
        self.visit_path(path);
    }

    fn visit_parsed_macro(&mut self, body: &ParsedMacroBody) {
        match body {
            ParsedMacroBody::VecRepeat { elem, len } => {
                self.visit_expr(elem);
                self.visit_expr(len);
            }
            ParsedMacroBody::ExprList(exprs) => {
                for expr in exprs {
                    self.visit_expr(expr);
                }
            }
            ParsedMacroBody::Matches { expr, pat, guard } => {
                self.visit_expr(expr);
                self.visit_pat(pat);
                if let Some(g) = guard {
                    self.visit_expr(g);
                }
            }
            ParsedMacroBody::FormatCall { args, .. } => {
                for arg in args {
                    match arg {
                        FormatMacroArg::Positional(expr)
                        | FormatMacroArg::Named { value: expr, .. } => {
                            self.visit_expr(expr);
                        }
                    }
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for CrossCrateAstScan {
    fn visit_attribute(&mut self, node: &'ast syn::Attribute) {
        if self.cfg_attr.is_none() && is_cfg_attr(node) {
            self.cfg_attr = Some(node.to_token_stream().to_string());
        }
        self.visit_path(node.path());
    }

    fn visit_path(&mut self, node: &'ast syn::Path) {
        if self.bad_leading_root.is_none()
            && node.leading_colon.is_some()
            && let Some(first) = node.segments.first()
        {
            let head = first.ident.to_string();
            if !STD_ROOTS.contains(&head.as_str()) {
                self.bad_leading_root = Some(head);
            }
        }
        syn::visit::visit_path(self, node);
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        for attr in &node.attrs {
            self.visit_attribute(attr);
        }
        self.visit_qpath(node.qself.as_ref(), &node.path);
    }

    fn visit_type_path(&mut self, node: &'ast syn::TypePath) {
        self.visit_qpath(node.qself.as_ref(), &node.path);
    }

    fn visit_expr_struct(&mut self, node: &'ast syn::ExprStruct) {
        for attr in &node.attrs {
            self.visit_attribute(attr);
        }
        self.visit_qpath(node.qself.as_ref(), &node.path);
        for field in &node.fields {
            self.visit_field_value(field);
        }
        if let Some(rest) = &node.rest {
            self.visit_expr(rest);
        }
    }

    fn visit_pat_struct(&mut self, node: &'ast syn::PatStruct) {
        for attr in &node.attrs {
            self.visit_attribute(attr);
        }
        self.visit_qpath(node.qself.as_ref(), &node.path);
        for field in &node.fields {
            self.visit_field_pat(field);
        }
        if let Some(rest) = &node.rest {
            self.visit_pat_rest(rest);
        }
    }

    fn visit_pat_tuple_struct(&mut self, node: &'ast syn::PatTupleStruct) {
        for attr in &node.attrs {
            self.visit_attribute(attr);
        }
        self.visit_qpath(node.qself.as_ref(), &node.path);
        for elem in &node.elems {
            self.visit_pat(elem);
        }
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        self.visit_path(&node.path);
        match parse_known_macro(node) {
            Some(Ok(body)) => self.visit_parsed_macro(&body),
            Some(Err(_)) | None => {
                if self.bad_leading_root.is_none() {
                    self.bad_leading_root = scan_leading_colon_tokens(node.tokens.clone());
                }
            }
        }
    }
}

/// Prove the helper source `func` (with its `uses` and free names) means the same in any
/// crate: no paths into its own crate, no `#[cfg]`/`#[cfg_attr]` gates, no non-std
/// leading-`::` roots, imports only from `std`/`core`/`alloc`, and every other unimported
/// free name in the prelude.
pub(super) fn check_crate_independent(
    func: &syn::ItemFn,
    uses: &[FlattenedUse],
    free_idents: &BTreeSet<String>,
    env: &FileImportEnv,
) -> Result<(), String> {
    fn own_crate_path(stream: proc_macro2::TokenStream) -> Option<String> {
        stream.into_iter().find_map(|tree| match tree {
            proc_macro2::TokenTree::Group(g) => own_crate_path(g.stream()),
            proc_macro2::TokenTree::Ident(id) if id == "crate" || id == "self" || id == "super" => {
                Some(id.to_string())
            }
            _ => None,
        })
    }
    let name = &func.sig.ident;
    // Scan attrs, signature, and body — omitting `func.vis` (which is replaced with `pub`),
    // so `pub(crate) fn` and `pub(super) fn` are not falsely flagged as `crate::` references.
    for attr in &func.attrs {
        if let Some(head) = own_crate_path(attr.to_token_stream()) {
            return Err(format!(
                "`{name}` references `{head}::` items of its own crate, which do not resolve from another crate"
            ));
        }
    }
    for stream in [func.sig.to_token_stream(), func.block.to_token_stream()] {
        if let Some(head) = own_crate_path(stream) {
            return Err(format!(
                "`{name}` references `{head}::` items of its own crate, which do not resolve from another crate"
            ));
        }
    }
    let mut scan = CrossCrateAstScan::default();
    for attr in &func.attrs {
        scan.visit_attribute(attr);
    }
    scan.visit_signature(&func.sig);
    scan.visit_block(&func.block);
    if let Some(cfg) = scan.cfg_attr {
        return Err(format!(
            "`{name}` carries conditional compilation attribute `{cfg}`, which may depend on source-crate features"
        ));
    }
    if let Some(root) = scan.bad_leading_root {
        return Err(format!(
            "`{name}` references `::{root}::...`, which the shared crate may not depend on"
        ));
    }
    for leaf in uses {
        let item_use: syn::ItemUse = syn::parse_str(&leaf.statement).map_err(|_| {
            format!(
                "`{name}` needs `{}`, which could not be validated as a portable import",
                leaf.statement.trim()
            )
        })?;
        if let Some(cfg) = item_use.attrs.iter().find(|a| is_cfg_attr(a)) {
            return Err(format!(
                "`{name}` needs conditionally compiled import `{}` (`{}`), which may depend on source-crate features",
                leaf.statement.trim(),
                cfg.to_token_stream()
            ));
        }
        let head = extract_use_head(&item_use.tree);
        if !head
            .as_deref()
            .is_some_and(|h| STD_ROOTS.contains(&h))
        {
            return Err(format!(
                "`{name}` needs `{}`, which the shared crate may not be able to import",
                leaf.statement.trim()
            ));
        }
    }
    for ident in free_idents {
        if env.imports.contains_key(ident)
            || STD_ROOTS.contains(&ident.as_str())
            || PRELUDE_NAMES.contains(&ident.as_str())
        {
            continue;
        }
        return Err(format!(
            "`{name}` uses `{ident}`, which may resolve through its own crate's dependencies or globs"
        ));
    }
    Ok(())
}

/// Relative path from crate directory `from` to crate directory `to` (both `root_prefix`
/// shaped: `""` or ending in `/`).
fn relative_dir(from: &str, to: &str) -> String {
    let from: Vec<&str> = from.split('/').filter(|s| !s.is_empty()).collect();
    let to: Vec<&str> = to.split('/').filter(|s| !s.is_empty()).collect();
    let common = from.iter().zip(&to).take_while(|(a, b)| a == b).count();
    let parts: Vec<&str> = std::iter::repeat_n("..", from.len() - common)
        .chain(to[common..].iter().copied())
        .collect();
    if parts.is_empty() {
        ".".to_owned()
    } else {
        parts.join("/")
    }
}

/// End offset of the `[dependencies]` header line, and whether that line lacks a newline.
fn dependencies_header_end(src: &str) -> Option<(usize, bool)> {
    let mut offset = 0;
    for line in src.split_inclusive('\n') {
        let rest = line.trim().strip_prefix("[dependencies]");
        offset += line.len();
        if rest.is_some_and(|r| r.trim().is_empty() || r.trim_start().starts_with('#')) {
            return Some((offset, !line.ends_with('\n')));
        }
    }
    None
}

/// Insert `<dep_key> = { path = "<rel>" }` under `[dependencies]` of `manifest_path`
/// (creating the table at the end of the file if absent), proven to parse.
fn dependency_edit(
    repo: &str,
    manifest_path: &str,
    src: &str,
    dep_key: &str,
    rel: &str,
) -> Result<FileEdit, String> {
    let table: toml::Table = src
        .parse()
        .map_err(|e| format!("`{manifest_path}` is not valid TOML: {e}"))?;
    let deps = table.get("dependencies");
    if deps
        .and_then(toml::Value::as_table)
        .is_some_and(|d| d.contains_key(dep_key))
    {
        return Err(format!(
            "`{manifest_path}` already declares a `{dep_key}` dependency that is not the workspace crate"
        ));
    }
    let entry = format!(
        "{dep_key} = {{ path = {} }}\n",
        toml::Value::String(rel.to_owned())
    );
    let (offset, replacement) = match dependencies_header_end(src) {
        Some((offset, true)) => (offset, format!("\n{entry}")),
        Some((offset, false)) => (offset, entry),
        None if deps.is_some() => {
            return Err(format!(
                "`{manifest_path}` declares dependencies without a `[dependencies]` header"
            ));
        }
        None => {
            let sep = if src.is_empty() || src.ends_with("\n\n") {
                ""
            } else if src.ends_with('\n') {
                "\n"
            } else {
                "\n\n"
            };
            (src.len(), format!("{sep}[dependencies]\n{entry}"))
        }
    };
    let mut updated = src.to_owned();
    updated.insert_str(offset, &replacement);
    let parsed: toml::Value = toml::from_str(&updated)
        .map_err(|e| format!("adding `{dep_key}` to `{manifest_path}` breaks its TOML: {e}"))?;
    let written = parsed
        .get("dependencies")
        .and_then(|d| d.get(dep_key))
        .and_then(|d| d.get("path"))
        .and_then(toml::Value::as_str);
    if written != Some(rel) {
        return Err(format!(
            "adding `{dep_key}` under `[dependencies]` of `{manifest_path}` did not take effect"
        ));
    }
    Ok(FileEdit {
        repo: repo.to_owned(),
        path: manifest_path.to_owned(),
        kind: FileEditKind::ReplaceSpan,
        start_byte: offset,
        end_byte: offset,
        replacement,
        description: format!("Add `{dep_key}` path dependency to `{manifest_path}`"),
    })
}

#[cfg(test)]
mod tests {
    use super::super::{
        CrossCrateExtraction, ExtractConfig, ExtractionPlan, ManualPlanReason, SourceKey,
        apply_file_edits, plan_extractions, plan_extractions_with_workspace,
    };
    use super::*;
    use crate::Analyzer;
    use crate::index::{AnalysisConfig, CrossRepoPolicy};

    const ROOT_TOML: &str = "[workspace]\nmembers = [\"crates/*\"]\n";
    const CORE_TOML: &str =
        "[package]\nname = \"demo-core\"\nversion = \"0.1.0\"\nedition = \"2021\"\n";
    const APP_TOML: &str = "[package]\nname = \"demo-app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nserde = \"1\"\n";

    fn helper(name: &str, x: &str, acc: &str) -> String {
        format!(
            "use std::collections::HashMap;\n\npub fn {name}({x}: &[u8]) -> usize {{\n    let mut {acc}: HashMap<u8, usize> = HashMap::new();\n    for b in {x} {{\n        *{acc}.entry(*b).or_insert(0) += 1;\n    }}\n    {acc}.len()\n}}\n"
        )
    }

    struct Fixture {
        sources: BTreeMap<SourceKey, String>,
        manifests: BTreeMap<SourceKey, String>,
    }

    impl Fixture {
        fn new(files: &[(&str, String)], manifests: &[(&str, &str)]) -> Self {
            let key = |p: &str| ("demo".to_owned(), p.to_owned());
            Self {
                sources: files.iter().map(|(p, s)| (key(p), s.clone())).collect(),
                manifests: manifests
                    .iter()
                    .map(|(p, s)| (key(p), (*s).to_owned()))
                    .collect(),
            }
        }

        fn plan(&self, cross_crate: CrossCrateExtraction) -> ExtractionPlan {
            let mut analyzer = Analyzer::new(AnalysisConfig {
                min_fn_tokens: 15,
                min_shared_shingles: 4,
                cross_repo: CrossRepoPolicy::IncludeSameRepo,
                ..Default::default()
            });
            for ((repo, path), src) in &self.sources {
                analyzer.ingest_source(repo, path, src);
            }
            let report = analyzer.finish();
            let config = ExtractConfig {
                cross_crate,
                ..ExtractConfig::default()
            };
            plan_extractions_with_workspace(&report, &self.sources, &self.manifests, &config)
        }

        fn render(&self, plan: &ExtractionPlan, path: &str) -> String {
            let edits: Vec<&FileEdit> = plan
                .actions
                .iter()
                .flat_map(|a| a.edits.iter())
                .filter(|e| e.path == path)
                .collect();
            let key = ("demo".to_owned(), path.to_owned());
            let original = self
                .sources
                .get(&key)
                .or_else(|| self.manifests.get(&key))
                .map(String::as_str);
            apply_file_edits(original, &edits).unwrap()
        }
    }

    fn app_and_core(core_helper: &str, app_helper: &str) -> Fixture {
        Fixture::new(
            &[
                ("crates/core/src/lib.rs", "pub mod stats;\n".to_owned()),
                ("crates/core/src/stats.rs", core_helper.to_owned()),
                ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                ("crates/app/src/report.rs", app_helper.to_owned()),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/core/Cargo.toml", CORE_TOML),
                ("crates/app/Cargo.toml", APP_TOML),
            ],
        )
    }

    #[test]
    fn safe_dependency_addition_extracts_pub_helper_and_wires_the_path_dependency() {
        let fx = app_and_core(&helper("tally", "xs", "m"), &helper("count", "ys", "n"));
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        let action = &plan.actions[0];
        assert_eq!(action.kind, ExtractionActionKind::CrossCrateExtract);

        let shared = fx.render(&plan, "crates/core/src/vein_shared.rs");
        assert!(shared.contains("\npub fn "), "{shared}");
        assert!(!shared.contains("pub(crate)"), "{shared}");
        assert!(
            shared.contains("use std::collections::HashMap;"),
            "{shared}"
        );
        assert!(syn::parse_file(&shared).is_ok());
        let lib = fx.render(&plan, "crates/core/src/lib.rs");
        assert!(lib.contains("pub mod vein_shared;"), "{lib}");

        let cargo = fx.render(&plan, "crates/app/Cargo.toml");
        assert!(
            cargo.contains("[dependencies]\ndemo-core = { path = \"../core\" }\nserde = \"1\"\n"),
            "{cargo}"
        );
        assert!(toml::from_str::<toml::Value>(&cargo).is_ok());
        assert!(
            plan.actions[0]
                .edits
                .iter()
                .all(|e| e.path != "crates/core/Cargo.toml")
        );

        let canonical_fn = shared
            .split("pub fn ")
            .nth(1)
            .and_then(|rest| rest.split('(').next())
            .unwrap_or_default()
            .to_owned();
        let core_member = fx.render(&plan, "crates/core/src/stats.rs");
        let app_member = fx.render(&plan, "crates/app/src/report.rs");
        assert!(
            core_member.contains(&format!("crate::vein_shared::{canonical_fn}(")),
            "{core_member}"
        );
        assert!(
            app_member.contains(&format!("::demo_core::vein_shared::{canonical_fn}(ys)")),
            "{app_member}"
        );
        assert!(syn::parse_file(&app_member).is_ok());
    }

    #[test]
    fn existing_common_dependency_needs_no_manifest_edit_and_keeps_declared_module() {
        let fx = Fixture::new(
            &[
                (
                    "crates/core/src/lib.rs",
                    "pub mod vein_shared;\n".to_owned(),
                ),
                (
                    "crates/core/src/vein_shared.rs",
                    "pub fn keep() {}\n".to_owned(),
                ),
                ("crates/a/src/lib.rs", "pub mod x;\n".to_owned()),
                ("crates/a/src/x.rs", helper("tally", "xs", "m")),
                ("crates/b/src/lib.rs", "pub mod y;\n".to_owned()),
                ("crates/b/src/y.rs", helper("count", "ys", "n")),
            ],
            &[
                (
                    "crates/core/Cargo.toml",
                    "[package]\nname = \"demo-core\"\nedition = \"2021\"\n",
                ),
                (
                    "crates/a/Cargo.toml",
                    "[package]\nname = \"a\"\nedition = \"2021\"\n[dependencies]\nshared = { package = \"demo-core\", path = \"../core\" }\n",
                ),
                (
                    "crates/b/Cargo.toml",
                    "[package]\nname = \"b\"\nedition = \"2021\"\n[dependencies]\ndemo-core = { path = \"../core\" }\n",
                ),
            ],
        );
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        let edits = &plan.actions[0].edits;
        assert!(
            edits
                .iter()
                .all(|e| !e.path.ends_with("Cargo.toml") && !e.path.ends_with("lib.rs"))
        );
        let x = fx.render(&plan, "crates/a/src/x.rs");
        let y = fx.render(&plan, "crates/b/src/y.rs");
        assert!(x.contains("::shared::vein_shared::tally(xs)"), "{x}");
        assert!(y.contains("::demo_core::vein_shared::tally(ys)"), "{y}");
        let shared = fx.render(&plan, "crates/core/src/vein_shared.rs");
        assert!(
            shared.starts_with("use std::collections::HashMap;\n"),
            "{shared}"
        );
        assert!(shared.contains("pub fn keep() {}"));
    }

    #[test]
    fn helpers_tied_to_their_source_crate_are_refused() {
        let local = |name: &str, x: &str| {
            format!(
                "pub fn {name}({x}: &[u8]) -> usize {{\n    let mut acc = 0usize;\n    for b in {x} {{\n        acc = acc.wrapping_add(crate::SCALE * *b as usize);\n    }}\n    acc\n}}\n"
            )
        };
        let fx = app_and_core(&local("tally", "xs"), &local("count", "ys"));
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert_eq!(plan.manual_plans.len(), 1);
        let ManualPlanReason::NotAutoExtractable { detail } = &plan.manual_plans[0].reason else {
            panic!("{:?}", plan.manual_plans[0].reason);
        };
        assert!(detail.contains("`crate::`"), "{detail}");

        let external = |name: &str, x: &str| {
            format!(
                "use serde_json::Value;\n\npub fn {name}({x}: &[u8]) -> usize {{\n    let mut acc = 0usize;\n    for b in {x} {{\n        acc = acc.wrapping_add(*b as usize);\n    }}\n    let _v: Option<Value> = None;\n    acc\n}}\n"
            )
        };
        let fx = app_and_core(&external("tally", "xs"), &external("count", "ys"));
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(format!("{:?}", plan.manual_plans[0].reason).contains("serde_json"));
    }

    #[test]
    fn missing_lib_rs_or_disabled_policy_falls_back_to_manual_plans() {
        let mut fx = app_and_core(&helper("tally", "xs", "m"), &helper("count", "ys", "n"));
        let plan = fx.plan(CrossCrateExtraction::Disabled);
        assert!(plan.actions.is_empty());
        assert!(matches!(
            plan.manual_plans[0].reason,
            ManualPlanReason::CrossCrateOrCrossRepo
        ));

        fx.sources
            .remove(&("demo".to_owned(), "crates/core/src/lib.rs".to_owned()));
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert!(plan.actions.is_empty());
        assert!(format!("{:?}", plan.manual_plans[0].reason).contains("src/lib.rs"));

        // `plan_extractions` never sees manifests, so it never extracts across crates.
        let fx = app_and_core(&helper("tally", "xs", "m"), &helper("count", "ys", "n"));
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..Default::default()
        });
        for ((repo, path), src) in &fx.sources {
            analyzer.ingest_source(repo, path, src);
        }
        let config = ExtractConfig {
            cross_crate: CrossCrateExtraction::Enabled,
            ..ExtractConfig::default()
        };
        let plan = plan_extractions(&analyzer.finish(), &fx.sources, &config);
        assert!(plan.actions.is_empty());
    }

    #[test]
    fn dependency_edit_inserts_creates_and_refuses_deterministically() {
        let edit = dependency_edit("r", "a/Cargo.toml", APP_TOML, "demo-core", "../core").unwrap();
        let out = apply_file_edits(Some(APP_TOML), &[&edit]).unwrap();
        assert!(
            out.contains("[dependencies]\ndemo-core = { path = \"../core\" }\nserde"),
            "{out}"
        );

        let bare = "[package]\nname = \"x\"";
        let edit = dependency_edit("r", "x/Cargo.toml", bare, "demo-core", "../core").unwrap();
        let out = apply_file_edits(Some(bare), &[&edit]).unwrap();
        assert_eq!(
            out,
            "[package]\nname = \"x\"\n\n[dependencies]\ndemo-core = { path = \"../core\" }\n"
        );

        let dotted = "dependencies.serde = \"1\"\n[package]\nname = \"x\"\n";
        assert!(dependency_edit("r", "x/Cargo.toml", dotted, "demo-core", "../core").is_err());
        assert!(dependency_edit("r", "x/Cargo.toml", "[package", "demo-core", "..").is_err());
        let taken = "[dependencies]\ndemo-core = \"1\"\n";
        assert!(dependency_edit("r", "x/Cargo.toml", taken, "demo-core", "..").is_err());

        assert_eq!(relative_dir("crates/app/", "crates/core/"), "../core");
        assert_eq!(relative_dir("", "crates/core/"), "crates/core");
        assert_eq!(relative_dir("crates/app/", ""), "../..");
    }

    #[test]
    fn cross_crate_calls_use_leading_colons_and_enforce_edition_2018_plus() {
        // Explicit editions >= 2018 and `edition.workspace = true` are accepted; calls
        // always emit leading `::` so a local `mod demo_core` cannot shadow the crate.
        for (root, app) in [
            (
                ROOT_TOML,
                "[package]\nname = \"demo-app\"\nversion = \"0.1.0\"\nedition = \"2018\"\n",
            ),
            (
                ROOT_TOML,
                "[package]\nname = \"demo-app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
            ),
            (
                "[workspace]\nmembers = [\"crates/*\"]\n[workspace.package]\nedition = \"2021\"\n",
                "[package]\nname = \"demo-app\"\nversion = \"0.1.0\"\nedition.workspace = true\n",
            ),
        ] {
            let shadowed_app = format!(
                "mod demo_core {{ pub mod vein_shared {{ pub fn count(_: &[u8]) -> usize {{ 9999 }} }} }}\n{}",
                helper("count", "ys", "n")
            );
            let fx = Fixture::new(
                &[
                    ("crates/core/src/lib.rs", "pub mod stats;\n".to_owned()),
                    ("crates/core/src/stats.rs", helper("tally", "xs", "m")),
                    ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                    ("crates/app/src/report.rs", shadowed_app),
                ],
                &[
                    ("Cargo.toml", root),
                    ("crates/core/Cargo.toml", CORE_TOML),
                    ("crates/app/Cargo.toml", app),
                ],
            );
            let plan = fx.plan(CrossCrateExtraction::Enabled);
            assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
            let report_rs = fx.render(&plan, "crates/app/src/report.rs");
            assert!(
                report_rs.contains("::demo_core::vein_shared::count(ys)")
                    || report_rs.contains("::demo_core::vein_shared::tally(ys)"),
                "{report_rs}"
            );
        }

        // Edition 2015, absent edition (defaults to 2015), and unresolved workspace edition
        // must all be rejected.
        for (root, app) in [
            (
                ROOT_TOML,
                "[package]\nname = \"demo-app\"\nversion = \"0.1.0\"\nedition = \"2015\"\n",
            ),
            (
                ROOT_TOML,
                "[package]\nname = \"demo-app\"\nversion = \"0.1.0\"\n",
            ),
            (
                ROOT_TOML,
                "[package]\nname = \"demo-app\"\nversion = \"0.1.0\"\nedition.workspace = true\n",
            ),
        ] {
            let fx = Fixture::new(
                &[
                    ("crates/core/src/lib.rs", "pub mod stats;\n".to_owned()),
                    ("crates/core/src/stats.rs", helper("tally", "xs", "m")),
                    ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                    ("crates/app/src/report.rs", helper("count", "ys", "n")),
                ],
                &[
                    ("Cargo.toml", root),
                    ("crates/core/Cargo.toml", CORE_TOML),
                    ("crates/app/Cargo.toml", app),
                ],
            );
            let plan = fx.plan(CrossCrateExtraction::Enabled);
            assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
            assert_eq!(plan.manual_plans.len(), 1);
            assert!(
                format!("{:?}", plan.manual_plans[0].reason).contains("2018"),
                "{:?}",
                plan.manual_plans[0].reason
            );
        }
    }

    #[test]
    fn leading_colon_non_std_paths_are_rejected_and_restricted_vis_and_bare_std_use_are_accepted() {
        // Non-std leading-`::` root in body must be rejected.
        let bad_body = |name: &str, x: &str| {
            format!(
                "pub fn {name}({x}: &[u8]) -> usize {{\n    let mut acc = 0usize;\n    for b in {x} {{\n        acc = acc.wrapping_add(::extra_helper::scale(*b as usize));\n    }}\n    acc\n}}\n"
            )
        };
        let fx = app_and_core(&bad_body("tally", "xs"), &bad_body("count", "ys"));
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("::extra_helper::"),
            "{:?}",
            plan.manual_plans[0].reason
        );

        // Non-std leading-`::` root in signature (after `->`) must also be rejected.
        let bad_sig = |name: &str, x: &str| {
            format!(
                "pub fn {name}({x}: &[u8]) -> ::extra_helper::Out {{\n    let mut acc = 0usize;\n    for b in {x} {{\n        acc = acc.wrapping_add(*b as usize);\n    }}\n    ::extra_helper::Out(acc)\n}}\n"
            )
        };
        let fx = app_and_core(&bad_sig("tally", "xs"), &bad_sig("count", "ys"));
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("::extra_helper::"),
            "{:?}",
            plan.manual_plans[0].reason
        );

        // Non-std leading-`::` root inside a pure macro (`vec!`) must be rejected.
        let bad_macro = |name: &str, x: &str| {
            format!(
                "pub fn {name}({x}: &[u8]) -> Vec<usize> {{\n    let mut out = vec![::extra_helper::scale(1)];\n    for b in {x} {{\n        out.push(*b as usize);\n    }}\n    out\n}}\n"
            )
        };
        let fx = app_and_core(&bad_macro("tally", "xs"), &bad_macro("count", "ys"));
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("::extra_helper::"),
            "{:?}",
            plan.manual_plans[0].reason
        );

        // `pub(crate) fn` / `pub(super) fn`, `::std::...`, `<Vec<u8>>::new()`, `use std;`,
        // and `use std as s;` must all be accepted!
        let ok_restricted = |vis: &str, use_stmt: &str, mod_alias: &str, name: &str, x: &str| {
            format!(
                "{use_stmt}\n\n{vis} fn {name}({x}: &[u8]) -> usize {{\n    let mut v = <Vec<u8>>::new();\n    let mut m: ::std::collections::HashMap<u8, usize> = {mod_alias}::collections::HashMap::new();\n    for b in {x} {{\n        v.push(*b);\n        *m.entry(*b).or_insert(0) += 1;\n    }}\n    m.len() + v.len()\n}}\n"
            )
        };
        for (vis, use_stmt, alias) in [
            ("pub(crate)", "use std as s;", "s"),
            ("pub(super)", "use std;", "std"),
        ] {
            let fx = app_and_core(
                &ok_restricted(vis, use_stmt, alias, "tally", "xs"),
                &ok_restricted(vis, use_stmt, alias, "count", "ys"),
            );
            let plan = fx.plan(CrossCrateExtraction::Enabled);
            assert_eq!(plan.actions.len(), 1, "{vis}/{use_stmt}: {:#?}", plan.manual_plans);
            let shared = fx.render(&plan, "crates/core/src/vein_shared.rs");
            assert!(shared.contains("pub fn "), "{shared}");
            assert!(shared.contains(use_stmt), "{shared}");
        }
    }

    #[test]
    fn optional_deps_cfg_attributes_and_non_rust_lib_targets_are_rejected() {
        // (a) `optional = true` dependency must be rejected.
        let fx = Fixture::new(
            &[
                ("crates/core/src/lib.rs", "pub mod stats;\n".to_owned()),
                ("crates/core/src/stats.rs", helper("tally", "xs", "m")),
                ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                ("crates/app/src/report.rs", helper("count", "ys", "n")),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/core/Cargo.toml", CORE_TOML),
                (
                    "crates/app/Cargo.toml",
                    "[package]\nname = \"demo-app\"\nedition = \"2021\"\n[dependencies]\ndemo-core = { path = \"../core\", optional = true }\n",
                ),
            ],
        );
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("optional"),
            "{:?}",
            plan.manual_plans[0].reason
        );

        // (b) `#[cfg(...)]` on the function or on a carried-over `use` must be rejected.
        let cfg_fn = |name: &str, x: &str, acc: &str| {
            format!("#[cfg(feature = \"extra\")]\n{}", helper(name, x, acc))
        };
        let fx = app_and_core(&cfg_fn("tally", "xs", "m"), &cfg_fn("count", "ys", "n"));
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("cfg"),
            "{:?}",
            plan.manual_plans[0].reason
        );

        let cfg_use = |name: &str, x: &str, acc: &str| {
            helper(name, x, acc).replace(
                "use std::collections::HashMap;",
                "#[cfg(feature = \"extra\")]\nuse std::collections::HashMap;",
            )
        };
        let fx = app_and_core(&cfg_use("tally", "xs", "m"), &cfg_use("count", "ys", "n"));
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("cfg"),
            "{:?}",
            plan.manual_plans[0].reason
        );

        // (c) `[lib] proc-macro = true` and `crate-type = ["cdylib"]` must be rejected,
        // while `crate-type = ["rlib", "cdylib"]` is accepted.
        for bad_core in [
            "[package]\nname = \"demo-core\"\nedition = \"2021\"\n[lib]\nproc-macro = true\n",
            "[package]\nname = \"demo-core\"\nedition = \"2021\"\n[lib]\ncrate-type = [\"cdylib\"]\n",
        ] {
            let fx = Fixture::new(
                &[
                    ("crates/core/src/lib.rs", "pub mod stats;\n".to_owned()),
                    ("crates/core/src/stats.rs", helper("tally", "xs", "m")),
                    ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                    ("crates/app/src/report.rs", helper("count", "ys", "n")),
                ],
                &[
                    ("Cargo.toml", ROOT_TOML),
                    ("crates/core/Cargo.toml", bad_core),
                    ("crates/app/Cargo.toml", APP_TOML),
                ],
            );
            let plan = fx.plan(CrossCrateExtraction::Enabled);
            assert!(plan.actions.is_empty(), "{bad_core}: {:#?}", plan.actions);
            assert_eq!(plan.manual_plans.len(), 1);
        }

        let rlib_core = "[package]\nname = \"demo-core\"\nedition = \"2021\"\n[lib]\ncrate-type = [\"rlib\", \"cdylib\"]\n";
        let fx = Fixture::new(
            &[
                ("crates/core/src/lib.rs", "pub mod stats;\n".to_owned()),
                ("crates/core/src/stats.rs", helper("tally", "xs", "m")),
                ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                ("crates/app/src/report.rs", helper("count", "ys", "n")),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/core/Cargo.toml", rlib_core),
                ("crates/app/Cargo.toml", APP_TOML),
            ],
        );
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
    }

    #[test]
    fn three_crate_inline_cross_file_does_not_drop_third_crate() {
        let private = |name: &str, x: &str, acc: &str, caller: &str| {
            format!(
                "{}\npub fn {caller}(v: &[u8]) -> usize {{\n    {name}(v)\n}}\n",
                helper(name, x, acc).replace("pub fn", "fn")
            )
        };
        let fx = Fixture::new(
            &[
                ("crates/core/src/lib.rs", "pub mod stats;\n".to_owned()),
                (
                    "crates/core/src/stats.rs",
                    private("count_core", "xs", "m", "use_core"),
                ),
                ("crates/app1/src/lib.rs", "pub mod report;\n".to_owned()),
                (
                    "crates/app1/src/report.rs",
                    private("count_app1", "ys", "n", "use_app1"),
                ),
                ("crates/app2/src/lib.rs", "pub mod report;\n".to_owned()),
                (
                    "crates/app2/src/report.rs",
                    private("count_app2", "zs", "p", "use_app2"),
                ),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/core/Cargo.toml", CORE_TOML),
                (
                    "crates/app1/Cargo.toml",
                    "[package]\nname = \"app1\"\nedition = \"2021\"\n[dependencies]\ndemo-core = { path = \"../core\" }\n",
                ),
                (
                    "crates/app2/Cargo.toml",
                    "[package]\nname = \"app2\"\nedition = \"2021\"\n[dependencies]\ndemo-core = { path = \"../core\" }\n",
                ),
            ],
        );
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 25,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..Default::default()
        });
        for ((repo, path), src) in &fx.sources {
            analyzer.ingest_source(repo, path, src);
        }
        let report = analyzer.finish();
        let config = ExtractConfig {
            cross_crate: CrossCrateExtraction::Enabled,
            inline_private: super::super::PrivateInlinePolicy::InlineCrossFilePrivate,
            ..ExtractConfig::default()
        };
        let plan = plan_extractions_with_workspace(&report, &fx.sources, &fx.manifests, &config);
        assert!(plan.manual_plans.is_empty(), "{:#?}", plan.manual_plans);
        assert_eq!(plan.actions.len(), 2, "{:#?}", plan.actions);

        let core_rs = fx.render(&plan, "crates/core/src/stats.rs");
        let app1_rs = fx.render(&plan, "crates/app1/src/report.rs");
        let app2_rs = fx.render(&plan, "crates/app2/src/report.rs");
        assert!(!core_rs.contains("fn count_core"), "{core_rs}");
        assert!(!app1_rs.contains("fn count_app1"), "{app1_rs}");
        assert!(!app2_rs.contains("fn count_app2"), "{app2_rs}");
        assert!(core_rs.contains("crate::vein_shared::count_app1(v)"), "{core_rs}");
        assert!(app1_rs.contains("::demo_core::vein_shared::count_app1(v)"), "{app1_rs}");
        assert!(app2_rs.contains("::demo_core::vein_shared::count_app1(v)"), "{app2_rs}");
    }
}
