//! Tier 1 dependency delegation (`REUSE-DEP` -> mechanical rewrite).
//!
//! When a writable first-party function strictly matches an exported `pub fn` in an
//! already-direct dependency (and [`super::DepDelegationPolicy::Enabled`] is set), this
//! module proves:
//! 1. Direct dependency via [`crate::unit_graph::UnitGraph`] + unconditional normal
//!    `[dependencies]` entry and Rust edition >= 2018 in the first-party `Cargo.toml`.
//! 2. Unconditional public module-path reachability inside the dependency crate
//!    (`src/lib.rs` top-level `pub fn`, all-`pub mod` chain, or explicit `pub use`
//!    re-export in `src/lib.rs` without `#[cfg]`/`#[path]`/globs).
//! 3. Signature compatibility (no `impl Trait` inputs/outputs, only primitives / unshadowed
//!    stdlib prelude with verified arity / identically-resolved `std`/`core`/`alloc` types)
//!    and strict alpha-equivalence + crate-independent body resolution.
//!
//! Only ONE [`FileEdit`] is emitted, strictly targeting the first-party file. Dependency
//! repositories are never modified.

use std::collections::{BTreeMap, BTreeSet};

use quote::ToTokens;
use syn::visit::Visit;

use super::anti_unify::PRIMITIVE_TYPES;
use super::cross_crate::{RESERVED_CRATE_IDENTS, check_edition_2018_for_manifest, is_cfg_attr};
use super::edits::{block_byte_span, prune_unused_after_delegation};
use super::equivalence::{
    EquivalenceCheck, FixedIntLit, SemanticBodyTokens, attr_name, check_semantic_equivalence,
    check_signatures, extract_simple_params, free_identifiers, has_impl_trait_in_inputs,
    normalize_body_semantic, semantic_token_eq,
};
use super::planner::{
    FnSite, Planner, UnitIdentity, build_delegation_call_with_args, checked_preview,
    delegate_fn_edits, parse_dep_repo_id, site_primitive_consts, split_crate_src_prefix,
};
use super::resolve::{BodyNeeds, FileImportEnv, check_cross_file_resolution};
use super::{ExtractionAction, ExtractionActionKind, SourceKey};
use crate::index::CodeUnitRef;
use crate::unit_graph::{DepEdgeKind, UnitDepEdge, UnitGraph, UnitNode};

/// Attributes tolerated on the dependency function when proving delegation equivalence.
/// Deliberately excludes `cfg` and `cfg_attr` because dependency feature flags are not
/// guaranteed to match the consumer's compilation configuration.
const SAFE_DEP_FN_ATTRS: &[&str] = &[
    "doc",
    "inline",
    "cold",
    "must_use",
    "allow",
    "expect",
    "deprecated",
];

/// Attributes tolerated on the first-party function when delegating its body.
const SAFE_FP_FN_ATTRS: &[&str] = &[
    "doc",
    "inline",
    "cold",
    "must_use",
    "allow",
    "expect",
    "cfg",
    "deprecated",
];

/// Standard-library prelude types/traits and their valid type-argument arity `(min, max)`
/// when referenced as bare unimported identifiers in a function signature.
fn std_prelude_sig_arity(name: &str) -> Option<(usize, usize)> {
    match name {
        "String"
        | "Copy"
        | "Clone"
        | "Default"
        | "Drop"
        | "Eq"
        | "PartialEq"
        | "Ord"
        | "PartialOrd"
        | "Send"
        | "Sync"
        | "Sized"
        | "Unpin"
        | "ToString"
        | "ToOwned"
        | "Iterator"
        | "IntoIterator"
        | "DoubleEndedIterator"
        | "ExactSizeIterator" => Some((0, 0)),
        "Option" | "Extend" | "FromIterator" | "AsRef" | "AsMut" | "From" | "Into" | "TryFrom"
        | "TryInto" => Some((1, 1)),
        "Vec" | "Box" => Some((1, 2)),
        "Result" => Some((2, 2)),
        _ => None,
    }
}

/// Parenthesized-argument prelude traits (`Fn(...) -> ...`).
fn is_fn_trait_name(name: &str) -> bool {
    matches!(name, "Fn" | "FnMut" | "FnOnce")
}

/// Unimported prelude names allowed in a crate-independent body.
const BODY_PRELUDE_NAMES: &[&str] = &[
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

impl Planner<'_> {
    /// Attempt a Tier 1 `DelegateToDependency` rewrite of writable first-party function `fp`
    /// to read-only direct dependency function `dep`.
    ///
    /// Returns `Ok(())` on commit, or `Err(reason)` explaining why mechanical delegation
    /// could not be proven safe (caller falls back to Tier 2 `ReplaceWithDependency`).
    pub(super) fn try_delegate_to_dependency(
        &mut self,
        fp: &CodeUnitRef,
        dep: &CodeUnitRef,
    ) -> Result<(), String> {
        if self.is_read_only(fp) {
            return Err(format!(
                "first-party repository `{}` is marked read-only",
                fp.repo
            ));
        }
        if !dep.role.is_dependency() {
            return Err(format!("`{}` is not a dependency unit", dep.repo));
        }
        let fp_id = UnitIdentity::from_ref(fp);
        if self.rewritten.contains(&fp_id) || self.removed.contains(&fp_id) {
            return Err(format!(
                "first-party function `{}` was already rewritten by an earlier action",
                fp.symbol
            ));
        }

        // 1. Direct dependency proof via UnitGraph + unconditional normal dep + edition >= 2018.
        let ug = self.unit_graph.ok_or_else(|| {
            "UnitGraph is unavailable; cannot prove direct dependency and extern crate name"
                .to_owned()
        })?;
        let (extern_crate_name, dep_node) = self.prove_direct_dependency(ug, fp, dep)?;

        // Locate both parsed module-level functions.
        let fp_site = self.site(fp).ok_or_else(|| {
            format!(
                "first-party function `{}` in `{}` is unavailable or not a unique module-level item",
                fp.symbol, fp.path
            )
        })?;
        let dep_site = self.site(dep).ok_or_else(|| {
            format!(
                "dependency function `{}` in `{}` is unavailable or not a unique module-level item",
                dep.symbol, dep.path
            )
        })?;

        // 2. Public module-path reachability proof inside the dependency crate.
        let dep_pub_path =
            resolve_pub_dep_fn_path(self.parsed_files, &dep_site, dep_node, &extern_crate_name)?;

        // 3. Signature, nominal-type, and semantic/const-arg equivalence + body resolution proof.
        let ordered_args = check_dep_delegation_equivalence(&fp_site, &dep_site)?;

        // 4. Build first-party-only edits (stripping unused `mut` on forwarding params +
        //    conservatively pruning now-unused private `const`/`use` items) and verify parse.
        let call_expr =
            build_delegation_call_with_args(&dep_pub_path, &fp_site.func.sig, &ordered_args)?;
        let mut edits = delegate_fn_edits(
            fp_site.unit,
            fp_site.src,
            &fp_site.func.sig,
            &fp_site.func.block,
            &call_expr,
            format!("Delegate `{}` body to `{dep_pub_path}`", fp.symbol),
        )?;
        let body_span = block_byte_span(fp_site.src, &fp_site.func.block)?;
        edits.extend(prune_unused_after_delegation(
            &fp.repo,
            &fp.path,
            fp_site.src,
            &edits,
            &[body_span],
        ));
        if edits
            .iter()
            .any(|e| e.repo != fp.repo || e.repo == dep.repo)
        {
            return Err(
                "internal guard: delegation edit must target only the first-party repo".to_owned(),
            );
        }
        let preview_diff = checked_preview(&fp.path, fp_site.src, &edits)?;

        let action = ExtractionAction {
            id: format!("extract-{}", self.next_seq()),
            kind: ExtractionActionKind::DelegateToDependency,
            canonical: dep.clone(),
            duplicate: fp.clone(),
            summary: format!(
                "Delegate {}/{}::{} -> {dep_pub_path}",
                fp.repo, fp.path, fp.symbol
            ),
            edits,
            preview_diff,
        };
        self.commit(action)?;
        // Mark `fp` rewritten ONLY — never insert read-only `dep` into `delegated_to`.
        self.rewritten.insert(fp_id);
        Ok(())
    }

    /// Prove that `fp`'s unit directly depends on `dep`'s exact unit (non-workspace-local,
    /// linkable non-proc-macro library, unconditional normal `[dependencies]` entry, and
    /// Rust edition >= 2018), returning `(extern_crate_name, optional_dep_node)`.
    fn prove_direct_dependency<'g>(
        &self,
        ug: &'g UnitGraph,
        fp: &CodeUnitRef,
        dep: &CodeUnitRef,
    ) -> Result<(String, Option<&'g UnitNode>), String> {
        let fp_node = ug.unit_for_file(&fp.repo, &fp.path).ok_or_else(|| {
            format!(
                "first-party file `{}/{}` is not mapped to any unit in UnitGraph",
                fp.repo, fp.path
            )
        })?;
        let dep_node_by_file = ug.unit_for_file(&dep.repo, &dep.path);

        let matching_edges: Vec<&UnitDepEdge> = fp_node
            .direct_deps
            .iter()
            .filter(|edge| {
                if edge.kind == DepEdgeKind::WorkspaceLocal {
                    return false;
                }
                if let Some(dn) = dep_node_by_file {
                    edge.target == dn.id
                } else {
                    edge.target.repo == dep.repo
                }
            })
            .collect();

        if matching_edges.is_empty() {
            return Err(format!(
                "`{}` does not directly depend on `{}`",
                fp_node.id, dep.repo
            ));
        }

        let resolved_names: BTreeSet<String> = matching_edges
            .iter()
            .map(|e| {
                e.extern_crate_name
                    .clone()
                    .unwrap_or_else(|| e.dep_key.replace('-', "_"))
            })
            .collect();
        if resolved_names.len() != 1 {
            return Err(format!(
                "`{}` has ambiguous direct dependency edges to `{}`",
                fp_node.id, dep.repo
            ));
        }
        let edge = matching_edges[0];
        let extern_crate_name = edge
            .extern_crate_name
            .clone()
            .unwrap_or_else(|| edge.dep_key.replace('-', "_"));

        if !is_valid_crate_ident(&extern_crate_name) {
            return Err(format!(
                "dependency extern crate name `{extern_crate_name}` is reserved or not a valid Rust identifier"
            ));
        }

        let dep_node = dep_node_by_file.or_else(|| ug.get(&edge.target));
        if let Some(dn) = dep_node
            && (!dn.is_library || dn.is_proc_macro)
        {
            return Err(format!(
                "dependency `{}` is not a linkable regular library crate",
                dn.id
            ));
        }

        // Cross-check first-party Cargo.toml: require Rust edition >= 2018 AND verify the
        // dependency is an unconditional normal `[dependencies]` entry (not `optional = true`).
        let fp_manifest_path = self.resolve_fp_manifest_path(fp, fp_node)?;
        let fp_root_prefix = fp_manifest_path
            .strip_suffix("Cargo.toml")
            .unwrap_or(&fp_node.root_prefix);
        let fp_manifest_src = self
            .manifests
            .get(&(fp.repo.clone(), fp_manifest_path.clone()))
            .ok_or_else(|| {
                format!(
                    "first-party manifest `{fp_manifest_path}` is unavailable; cannot prove edition >= 2018 and unconditional dependency"
                )
            })?;
        check_edition_2018_for_manifest(
            self.manifests,
            &fp.repo,
            fp_root_prefix,
            &fp_manifest_path,
            fp_manifest_src,
        )?;
        check_unconditional_normal_dep(fp_manifest_src, &fp_manifest_path, edge, dep, dep_node)?;

        Ok((extern_crate_name, dep_node))
    }

    fn resolve_fp_manifest_path(
        &self,
        fp: &CodeUnitRef,
        fp_node: &UnitNode,
    ) -> Result<String, String> {
        if !fp_node.manifest_path.is_empty()
            && self
                .manifests
                .contains_key(&(fp.repo.clone(), fp_node.manifest_path.clone()))
        {
            return Ok(fp_node.manifest_path.clone());
        }
        if let Some((prefix, _)) = split_crate_src_prefix(&fp.path) {
            let candidate = format!("{prefix}Cargo.toml");
            if self
                .manifests
                .contains_key(&(fp.repo.clone(), candidate.clone()))
            {
                return Ok(candidate);
            }
            return Err(format!(
                "first-party manifest `{candidate}` is unavailable; cannot prove edition >= 2018 and unconditional dependency"
            ));
        }
        Err(format!(
            "first-party manifest for `{}/{}` is unavailable; cannot prove edition >= 2018",
            fp.repo, fp.path
        ))
    }
}

fn is_valid_crate_ident(ident: &str) -> bool {
    !ident.is_empty()
        && !RESERVED_CRATE_IDENTS.contains(&ident)
        && !ident.starts_with(|c: char| c.is_ascii_digit())
        && ident.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Verify `manifest_src` declares `edge.dep_key` as an unconditional normal `[dependencies]`
/// entry (not `optional = true`, and matching the dependency package name when renamed).
fn check_unconditional_normal_dep(
    manifest_src: &str,
    manifest_path: &str,
    edge: &UnitDepEdge,
    dep: &CodeUnitRef,
    dep_node: Option<&UnitNode>,
) -> Result<(), String> {
    let table: toml::Table = manifest_src
        .parse()
        .map_err(|e| format!("`{manifest_path}` is not valid TOML: {e}"))?;
    let deps = table
        .get("dependencies")
        .and_then(toml::Value::as_table)
        .ok_or_else(|| {
            format!(
                "`{manifest_path}` has no unconditional `[dependencies]` table declaring `{}`",
                edge.dep_key
            )
        })?;
    let spec = deps.get(&edge.dep_key).ok_or_else(|| {
        format!(
            "`{manifest_path}` does not declare `{}` in unconditional `[dependencies]` (it may be target-specific or a dev/build dependency)",
            edge.dep_key
        )
    })?;
    if spec.get("optional").and_then(toml::Value::as_bool) == Some(true) {
        return Err(format!(
            "`{manifest_path}` declares `{}` as `optional = true`, so it is not unconditionally available",
            edge.dep_key
        ));
    }
    let expected_pkg: Option<String> = dep_node
        .map(|n| n.id.unit.clone())
        .or_else(|| dep.package_name.clone())
        .or_else(|| parse_dep_repo_id(&dep.repo).0)
        .filter(|s| !s.is_empty());
    if let Some(pkg_override) = spec.get("package").and_then(toml::Value::as_str)
        && let Some(expected) = expected_pkg.as_deref()
        && pkg_override != expected
    {
        return Err(format!(
            "`{manifest_path}` maps `{}` to package `{pkg_override}` instead of `{expected}`",
            edge.dep_key
        ));
    }
    Ok(())
}

/// Prove unconditional public reachability of `dep_site` from the dependency's `src/lib.rs`,
/// returning the exact Rust path `::<extern_crate_name>::...`.
pub(super) fn resolve_pub_dep_fn_path(
    parsed_files: &BTreeMap<SourceKey, syn::File>,
    dep_site: &FnSite<'_>,
    dep_node: Option<&UnitNode>,
    extern_crate_name: &str,
) -> Result<String, String> {
    let dep = dep_site.unit;
    if !matches!(dep_site.func.vis, syn::Visibility::Public(_)) {
        return Err(format!(
            "dependency function `{}` is not `pub`",
            dep_site.func.sig.ident
        ));
    }
    if dep_site.func.attrs.iter().any(is_cfg_attr) {
        return Err(format!(
            "dependency function `{}` is conditionally compiled (`#[cfg]`/`#[cfg_attr]`)",
            dep_site.func.sig.ident
        ));
    }

    let (dep_prefix, rel_under_src) = split_crate_src_prefix(&dep.path).ok_or_else(|| {
        format!(
            "dependency file `{}` is not under a standard `src/` layout",
            dep.path
        )
    })?;
    if let Some(dn) = dep_node
        && !dn.root_prefix.is_empty()
        && dn.root_prefix != dep_prefix
    {
        return Err(format!(
            "dependency file `{}` does not match unit root `{}`",
            dep.path, dn.root_prefix
        ));
    }

    let lib_path = format!("{dep_prefix}src/lib.rs");
    let lib_file = parsed_files
        .get(&(dep.repo.clone(), lib_path.clone()))
        .ok_or_else(|| {
            format!(
                "dependency `{lib_path}` is missing from parsed sources; cannot prove public reachability"
            )
        })?;

    // Determine file-level module chain from `src/lib.rs` to `dep.path`.
    let file_segments = dep_file_module_segments(rel_under_src)?;

    // Walk external `mod <seg>;` declarations from `src/lib.rs` to `dep.path`.
    let mut chain_all_pub = true;
    let mut current_file = lib_file;
    let mut current_file_path = lib_path.clone();
    let mut current_dir = format!("{dep_prefix}src");
    let mut non_pub_reason: Option<String> = None;

    for (idx, seg) in file_segments.iter().enumerate() {
        let mod_decl = find_unique_external_mod(current_file, seg, &current_file_path)?;
        if !matches!(mod_decl.vis, syn::Visibility::Public(_)) {
            chain_all_pub = false;
            non_pub_reason.get_or_insert_with(|| {
                format!("module `{seg}` in `{current_file_path}` is not `pub mod`")
            });
        }

        let file_a = format!("{current_dir}/{seg}.rs");
        let file_b = format!("{current_dir}/{seg}/mod.rs");
        let has_a = parsed_files.contains_key(&(dep.repo.clone(), file_a.clone()));
        let has_b = parsed_files.contains_key(&(dep.repo.clone(), file_b.clone()));
        if has_a && has_b {
            return Err(format!(
                "ambiguous module files: both `{file_a}` and `{file_b}` exist in `{}`",
                dep.repo
            ));
        }

        let is_last = idx + 1 == file_segments.len();
        if is_last {
            if dep.path != file_a && dep.path != file_b {
                return Err(format!(
                    "dependency file `{}` does not match module `{seg}` under `{current_dir}`",
                    dep.path
                ));
            }
            current_file = dep_site.file;
            current_file_path = dep.path.clone();
        } else {
            let next_path = if has_a {
                file_a
            } else if has_b {
                file_b
            } else {
                return Err(format!(
                    "intermediate module file for `{seg}` (`{file_a}` or `{file_b}`) is missing from parsed sources"
                ));
            };
            current_file = parsed_files
                .get(&(dep.repo.clone(), next_path.clone()))
                .ok_or_else(|| {
                    format!("intermediate module `{next_path}` is missing from parsed sources")
                })?;
            current_file_path = next_path;
        }
        current_dir = format!("{current_dir}/{seg}");
    }

    // Walk inline `mod <seg> { ... }` chain inside `dep.path`.
    let mut inline_items: &[syn::Item] = &dep_site.file.items;
    for seg in &dep_site.module {
        let inline_mod = find_unique_inline_mod(inline_items, seg, &dep.path)?;
        if !matches!(inline_mod.vis, syn::Visibility::Public(_)) {
            chain_all_pub = false;
            non_pub_reason.get_or_insert_with(|| {
                format!("inline module `{seg}` in `{}` is not `pub mod`", dep.path)
            });
        }
        let Some((_, content)) = &inline_mod.content else {
            return Err(format!(
                "inline module `{seg}` in `{}` has no body",
                dep.path
            ));
        };
        inline_items = content;
    }

    let fn_name = dep_site.func.sig.ident.to_string();
    let mut all_mod_segments = file_segments;
    all_mod_segments.extend(dep_site.module.iter().cloned());

    // Case 1: Top-level `pub fn` directly in `src/lib.rs`.
    if all_mod_segments.is_empty() {
        return Ok(format!("::{extern_crate_name}::{fn_name}"));
    }

    // Case 3: Check explicit `pub use ...::<fn_name> [as <alias>];` in `src/lib.rs`
    // pointing strictly to `all_mod_segments + [fn_name]`.
    let mut full_internal_path = all_mod_segments.clone();
    full_internal_path.push(fn_name.clone());
    if let Some(exported_name) = find_lib_pub_reexport(lib_file, &full_internal_path) {
        return Ok(format!("::{extern_crate_name}::{exported_name}"));
    }

    // Case 2: Every module segment from `src/lib.rs` down to `dep_site.func` is `pub mod`.
    if chain_all_pub {
        return Ok(format!(
            "::{extern_crate_name}::{}::{fn_name}",
            all_mod_segments.join("::")
        ));
    }

    Err(format!(
        "{}, and `{lib_path}` contains no unconditional explicit `pub use` re-exporting `{}`",
        non_pub_reason.unwrap_or_else(|| "module chain is not publicly reachable".to_owned()),
        full_internal_path.join("::")
    ))
}

fn dep_file_module_segments(rel_under_src: &str) -> Result<Vec<String>, String> {
    if rel_under_src == "lib.rs" {
        return Ok(Vec::new());
    }
    if rel_under_src == "main.rs" || rel_under_src.starts_with("bin/") {
        return Err(format!(
            "dependency file `src/{rel_under_src}` belongs to a binary target, not the library"
        ));
    }
    let no_ext = rel_under_src.strip_suffix(".rs").ok_or_else(|| {
        format!("dependency file `src/{rel_under_src}` is not a `.rs` source file")
    })?;
    let mut parts: Vec<String> = no_ext
        .split('/')
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect();
    if parts.last().map(String::as_str) == Some("mod") {
        parts.pop();
    }
    if parts.is_empty()
        || parts.iter().any(|p| {
            p == "lib"
                || p == "main"
                || p.starts_with(|c: char| c.is_ascii_digit())
                || !p.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
    {
        return Err(format!(
            "dependency file `src/{rel_under_src}` does not map to a standard Rust module path"
        ));
    }
    Ok(parts)
}

fn has_path_attr(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| a.path().is_ident("path"))
}

fn find_unique_external_mod<'f>(
    file: &'f syn::File,
    seg: &str,
    file_path: &str,
) -> Result<&'f syn::ItemMod, String> {
    let matches: Vec<&syn::ItemMod> = file
        .items
        .iter()
        .filter_map(|item| match item {
            syn::Item::Mod(m) if m.ident == seg && m.content.is_none() => Some(m),
            _ => None,
        })
        .collect();
    let [found] = matches.as_slice() else {
        if matches.is_empty() {
            return Err(format!(
                "`{file_path}` has no `mod {seg};` declaration for the dependency module chain"
            ));
        }
        return Err(format!(
            "`{file_path}` has multiple `mod {seg};` declarations (ambiguous module chain)"
        ));
    };
    if has_path_attr(&found.attrs) {
        return Err(format!(
            "`mod {seg};` in `{file_path}` uses `#[path = ...]` which is excluded from reachability proof"
        ));
    }
    if found.attrs.iter().any(is_cfg_attr) {
        return Err(format!(
            "`mod {seg};` in `{file_path}` is conditionally compiled (`#[cfg]`/`#[cfg_attr]`)"
        ));
    }
    Ok(found)
}

fn find_unique_inline_mod<'f>(
    items: &'f [syn::Item],
    seg: &str,
    file_path: &str,
) -> Result<&'f syn::ItemMod, String> {
    let matches: Vec<&syn::ItemMod> = items
        .iter()
        .filter_map(|item| match item {
            syn::Item::Mod(m) if m.ident == seg && m.content.is_some() => Some(m),
            _ => None,
        })
        .collect();
    let [found] = matches.as_slice() else {
        return Err(format!(
            "inline module `{seg}` in `{file_path}` is not uniquely declared"
        ));
    };
    if has_path_attr(&found.attrs) {
        return Err(format!(
            "inline module `{seg}` in `{file_path}` uses `#[path = ...]`"
        ));
    }
    if found.attrs.iter().any(is_cfg_attr) {
        return Err(format!(
            "inline module `{seg}` in `{file_path}` is conditionally compiled (`#[cfg]`/`#[cfg_attr]`)"
        ));
    }
    Ok(found)
}

/// Find an unconditional, non-glob, collision-free `pub use` re-export in `lib_file`
/// pointing strictly to `target_path` inside the dependency crate, returning the exported
/// identifier at the crate root.
fn find_lib_pub_reexport(lib_file: &syn::File, target_path: &[String]) -> Option<String> {
    let first_mod = target_path.first()?;
    // Guard against `extern crate <first_mod>` or a `use` shadowing the local module name.
    let top_mod_declared = lib_file.items.iter().any(|item| {
        matches!(item, syn::Item::Mod(m) if m.ident == first_mod && !m.attrs.iter().any(is_cfg_attr))
    });
    if !top_mod_declared {
        return None;
    }

    // Collect top-level non-`use` item names in `lib_file` to reject name collisions.
    let mut top_item_names: BTreeSet<String> = BTreeSet::new();
    for item in &lib_file.items {
        match item {
            syn::Item::Fn(f) => {
                top_item_names.insert(f.sig.ident.to_string());
            }
            syn::Item::Struct(s) => {
                top_item_names.insert(s.ident.to_string());
            }
            syn::Item::Enum(e) => {
                top_item_names.insert(e.ident.to_string());
            }
            syn::Item::Const(c) => {
                top_item_names.insert(c.ident.to_string());
            }
            syn::Item::Static(s) => {
                top_item_names.insert(s.ident.to_string());
            }
            syn::Item::Type(t) => {
                top_item_names.insert(t.ident.to_string());
            }
            syn::Item::Trait(t) => {
                top_item_names.insert(t.ident.to_string());
            }
            syn::Item::Mod(m) => {
                top_item_names.insert(m.ident.to_string());
            }
            syn::Item::ExternCrate(e) => {
                let name = e
                    .rename
                    .as_ref()
                    .map_or_else(|| e.ident.to_string(), |(_, r)| r.to_string());
                top_item_names.insert(name);
            }
            _ => {}
        }
    }

    // Collect every explicit `pub use` leaf at crate root, mapped by exported name -> paths.
    let mut exports_by_name: BTreeMap<String, BTreeSet<Vec<String>>> = BTreeMap::new();
    for item in &lib_file.items {
        let syn::Item::Use(u) = item else {
            continue;
        };
        if !matches!(u.vis, syn::Visibility::Public(_))
            || u.attrs.iter().any(is_cfg_attr)
            || u.leading_colon.is_some()
        {
            continue;
        }
        let mut leaves = Vec::new();
        collect_explicit_use_leaves(&u.tree, &mut Vec::new(), &mut leaves);
        for (raw_path, exported_name) in leaves {
            let norm = normalize_lib_internal_path(&raw_path);
            exports_by_name
                .entry(exported_name)
                .or_default()
                .insert(norm.unwrap_or(raw_path));
        }
    }

    let mut matched_names: BTreeSet<String> = BTreeSet::new();
    for (exported_name, paths) in &exports_by_name {
        if paths.len() != 1 || top_item_names.contains(exported_name) {
            continue;
        }
        if paths.contains(target_path) {
            matched_names.insert(exported_name.clone());
        }
    }
    // Deterministically pick the shortest/lexicographically first matching exported name.
    matched_names.into_iter().next()
}

fn normalize_lib_internal_path(raw: &[String]) -> Option<Vec<String>> {
    let stripped = match raw.first().map(String::as_str) {
        Some("crate" | "self") => &raw[1..],
        _ => raw,
    };
    if stripped.is_empty()
        || stripped
            .iter()
            .any(|s| matches!(s.as_str(), "crate" | "self" | "super"))
    {
        return None;
    }
    Some(stripped.to_vec())
}

fn collect_explicit_use_leaves(
    tree: &syn::UseTree,
    prefix: &mut Vec<String>,
    out: &mut Vec<(Vec<String>, String)>,
) {
    match tree {
        syn::UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            collect_explicit_use_leaves(&p.tree, prefix, out);
            prefix.pop();
        }
        syn::UseTree::Name(n) => {
            let leaf = n.ident.to_string();
            if leaf == "self" {
                return;
            }
            let mut path = prefix.clone();
            path.push(leaf.clone());
            out.push((path, leaf));
        }
        syn::UseTree::Rename(r) => {
            let orig = r.ident.to_string();
            let alias = r.rename.to_string();
            if orig == "self" || alias == "_" {
                return;
            }
            let mut path = prefix.clone();
            path.push(orig);
            out.push((path, alias));
        }
        syn::UseTree::Group(g) => {
            for item in &g.items {
                collect_explicit_use_leaves(item, prefix, out);
            }
        }
        // Globs (`pub use foo::*;`) are never trusted for public reachability proofs.
        syn::UseTree::Glob(_) => {}
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExtraParamKind {
    Str,
    Char,
    Bool,
    Int(&'static str),
}

/// Classify a dependency parameter eligible for constant-argument binding
/// (`&str`, `&'static str`, `char`, `bool`, or integer primitives), rejecting `mut`
/// bindings because mutating a parameter inside the dependency diverges from repeated
/// constant/literal temporaries in the caller.
fn classify_extra_param_type(pat_ty: &syn::PatType) -> Option<ExtraParamKind> {
    let syn::Pat::Ident(pat_ident) = pat_ty.pat.as_ref() else {
        return None;
    };
    if pat_ident.mutability.is_some() || pat_ident.by_ref.is_some() || pat_ident.subpat.is_some() {
        return None;
    }
    match pat_ty.ty.as_ref() {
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
                    Some(ExtraParamKind::Str)
                }
                _ => None,
            }
        }
        syn::Type::Path(tp) if tp.qself.is_none() => {
            let ident = tp.path.get_ident()?.to_string();
            match ident.as_str() {
                "bool" => Some(ExtraParamKind::Bool),
                "char" => Some(ExtraParamKind::Char),
                "u8" => Some(ExtraParamKind::Int("u8")),
                "u16" => Some(ExtraParamKind::Int("u16")),
                "u32" => Some(ExtraParamKind::Int("u32")),
                "u64" => Some(ExtraParamKind::Int("u64")),
                "u128" => Some(ExtraParamKind::Int("u128")),
                "usize" => Some(ExtraParamKind::Int("usize")),
                "i8" => Some(ExtraParamKind::Int("i8")),
                "i16" => Some(ExtraParamKind::Int("i16")),
                "i32" => Some(ExtraParamKind::Int("i32")),
                "i64" => Some(ExtraParamKind::Int("i64")),
                "i128" => Some(ExtraParamKind::Int("i128")),
                "isize" => Some(ExtraParamKind::Int("isize")),
                _ => None,
            }
        }
        _ => None,
    }
}

fn int_fits_in_type(neg: bool, val: u128, ty: &str) -> bool {
    match ty {
        "u8" => !neg && val <= u128::from(u8::MAX),
        "u16" => !neg && val <= u128::from(u16::MAX),
        "u32" => !neg && val <= u128::from(u32::MAX),
        "u64" => !neg && val <= u128::from(u64::MAX),
        "u128" => !neg,
        "usize" => !neg && usize::try_from(val).is_ok(),
        "i8" => {
            if neg {
                val <= 128
            } else {
                val <= i8::MAX as u128
            }
        }
        "i16" => {
            if neg {
                val <= 32_768
            } else {
                val <= i16::MAX as u128
            }
        }
        "i32" => {
            if neg {
                val <= (i32::MAX as u128) + 1
            } else {
                val <= i32::MAX as u128
            }
        }
        "i64" => {
            if neg {
                val <= (i64::MAX as u128) + 1
            } else {
                val <= i64::MAX as u128
            }
        }
        "i128" => {
            if neg {
                val <= (i128::MAX as u128) + 1
            } else {
                val <= i128::MAX as u128
            }
        }
        "isize" => {
            if neg {
                val <= (isize::MAX as u128) + 1
            } else {
                val <= isize::MAX as u128
            }
        }
        _ => false,
    }
}

/// Validate that a candidate literal token (and optional declared type from an inlined
/// local `const` or proven type-fixing AST context) matches `expected` and return its
/// canonical Rust argument expression.
fn validate_const_arg_literal(
    raw_lit: &str,
    neg: bool,
    inlined_const_ty: Option<&'static str>,
    fixed_int_lit: Option<FixedIntLit>,
    expected: ExtraParamKind,
) -> Option<String> {
    match expected {
        ExtraParamKind::Str => {
            if neg || inlined_const_ty.is_some_and(|t| t != "&str") {
                return None;
            }
            let ls = syn::parse_str::<syn::LitStr>(raw_lit).ok()?;
            Some(proc_macro2::Literal::string(&ls.value()).to_string())
        }
        ExtraParamKind::Char => {
            if neg || inlined_const_ty.is_some_and(|t| t != "char") {
                return None;
            }
            let lc = syn::parse_str::<syn::LitChar>(raw_lit).ok()?;
            Some(proc_macro2::Literal::character(lc.value()).to_string())
        }
        ExtraParamKind::Bool => {
            if neg || inlined_const_ty.is_some_and(|t| t != "bool") {
                return None;
            }
            match raw_lit {
                "true" | "false" => Some(raw_lit.to_owned()),
                _ => None,
            }
        }
        ExtraParamKind::Int(target_ty) => {
            if inlined_const_ty.is_some_and(|t| t != target_ty) {
                return None;
            }
            if target_ty == "u8"
                && !neg
                && let Ok(lb) = syn::parse_str::<syn::LitByte>(raw_lit)
            {
                return Some(proc_macro2::Literal::byte_character(lb.value()).to_string());
            }
            let li = syn::parse_str::<syn::LitInt>(raw_lit).ok()?;
            let suffix = li.suffix();
            if !suffix.is_empty() {
                if suffix != target_ty {
                    return None;
                }
            } else if inlined_const_ty.is_none() {
                // Untyped integer literals may only bind to an integer extra parameter
                // when proven to sit in a type-fixing syntactic context matching
                // `target_ty` (never in casts, shifts, unary `!`/`-`, `let`, or `&lit`).
                let fixed = fixed_int_lit?;
                if fixed.ty != target_ty || fixed.negated != neg {
                    return None;
                }
            }
            let val = li.base10_parse::<u128>().ok()?;
            if !int_fits_in_type(neg, val, target_ty) {
                return None;
            }
            if neg {
                Some(format!("-{val}"))
            } else {
                Some(val.to_string())
            }
        }
    }
}

/// Align `dep_norm` (containing `$EXTRA0`..`$EXTRA{K-1}` placeholders) against `fp_norm`
/// in lockstep, proving every extra parameter binds consistently to a type-compatible
/// constant primitive literal and all other tokens (including inlined integer `const`
/// types) match identically.
fn align_const_args(
    dep_norm: &SemanticBodyTokens,
    fp_norm: &SemanticBodyTokens,
    extra_kinds: &[ExtraParamKind],
) -> Option<Vec<String>> {
    let dep_tokens = &dep_norm.tokens;
    let fp_tokens = &fp_norm.tokens;
    let mut bound: Vec<Option<String>> = vec![None; extra_kinds.len()];
    let mut di = 0usize;
    let mut fi = 0usize;
    while di < dep_tokens.len() {
        let dt = &dep_tokens[di];
        if let Some(extra_idx) = dt
            .strip_prefix("$EXTRA")
            .and_then(|rest| rest.parse::<usize>().ok())
            .filter(|&k| k < extra_kinds.len())
        {
            if fi >= fp_tokens.len() {
                return None;
            }
            let (raw_lit, neg, lit_idx, consumed) = if fp_tokens[fi] == "-"
                && let Some(next_raw) = fp_tokens.get(fi + 1).and_then(|t| t.strip_prefix("LIT:"))
            {
                (next_raw, true, fi + 1, 2)
            } else if let Some(raw) = fp_tokens[fi].strip_prefix("LIT:") {
                (raw, false, fi, 1)
            } else if fp_tokens[fi] == "ID:true" {
                ("true", false, fi, 1)
            } else if fp_tokens[fi] == "ID:false" {
                ("false", false, fi, 1)
            } else {
                return None;
            };
            let const_ty = fp_norm.const_types_by_idx.get(&lit_idx).copied();
            let fixed_int = fp_norm.fixed_int_types_by_idx.get(&lit_idx).copied();
            let canon_arg = validate_const_arg_literal(
                raw_lit,
                neg,
                const_ty,
                fixed_int,
                extra_kinds[extra_idx],
            )?;
            match &bound[extra_idx] {
                Some(prev) if prev != &canon_arg => return None,
                Some(_) => {}
                None => bound[extra_idx] = Some(canon_arg),
            }
            di += 1;
            fi += consumed;
            continue;
        }
        if fi >= fp_tokens.len()
            || !semantic_token_eq(
                dt,
                dep_norm.const_types_by_idx.get(&di).copied(),
                dep_norm.fixed_int_types_by_idx.get(&di).copied(),
                &fp_tokens[fi],
                fp_norm.const_types_by_idx.get(&fi).copied(),
                fp_norm.fixed_int_types_by_idx.get(&fi).copied(),
            )
        {
            return None;
        }
        di += 1;
        fi += 1;
    }
    if fi != fp_tokens.len() {
        return None;
    }
    bound.into_iter().collect()
}

/// Enumerate candidate index subsets of length `k` (`1` or `2`) from `0..total`, checking
/// trailing extra parameters first (most idiomatic) and remaining subsets deterministically.
fn candidate_extra_index_sets(total: usize, k: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    match k {
        1 if total >= 1 => {
            out.push(vec![total - 1]);
            for i in 0..(total - 1) {
                out.push(vec![i]);
            }
        }
        2 if total >= 2 => {
            out.push(vec![total - 2, total - 1]);
            for i in 0..total {
                for j in (i + 1)..total {
                    if !(i == total - 2 && j == total - 1) {
                        out.push(vec![i, j]);
                    }
                }
            }
        }
        _ => {}
    }
    out
}

/// Prove that `fp_site` can safely delegate its body to `dep_site`:
/// - allowed attributes (no `#[cfg]`/`#[cfg_attr]` on `dep`, no blocked attrs on either),
/// - no `impl Trait` in inputs or outputs,
/// - compatible signatures with nominal-type soundness (only primitives, unshadowed stdlib
///   prelude with exact arity, or identically-resolved `std`/`core`/`alloc` imports),
/// - semantic alpha-equivalence (same arity OR `dep` taking 1..=2 extra constant primitive
///   parameters whose literal bindings make the bodies semantically equivalent),
/// - crate-independent body resolution (no own-crate paths, local items, or differing imports).
///
/// On success, returns the ordered argument list to pass to `dep_site`.
fn check_dep_delegation_equivalence(
    fp_site: &FnSite<'_>,
    dep_site: &FnSite<'_>,
) -> Result<Vec<String>, String> {
    if let Some(attr) = fp_site
        .func
        .attrs
        .iter()
        .find(|a| attr_name(a).is_none_or(|n| !SAFE_FP_FN_ATTRS.contains(&n.as_str())))
    {
        return Err(format!(
            "first-party function `{}` carries unsupported attribute `{}`",
            fp_site.func.sig.ident,
            attr.to_token_stream()
        ));
    }
    if let Some(attr) = dep_site
        .func
        .attrs
        .iter()
        .find(|a| attr_name(a).is_none_or(|n| !SAFE_DEP_FN_ATTRS.contains(&n.as_str())))
    {
        return Err(format!(
            "dependency function `{}` carries unsupported or conditional attribute `{}`",
            dep_site.func.sig.ident,
            attr.to_token_stream()
        ));
    }
    if has_impl_trait_in_inputs(&fp_site.func.sig) || has_impl_trait_in_inputs(&dep_site.func.sig) {
        return Err("`impl Trait` parameters are excluded from dependency delegation".to_owned());
    }
    if has_impl_trait_in_output(&fp_site.func.sig) || has_impl_trait_in_output(&dep_site.func.sig) {
        return Err("`impl Trait` return types are excluded from dependency delegation".to_owned());
    }

    // Compare bodies and signatures via semantic equivalence (with harmless hint/doc
    // attributes stripped after validating them above).
    let mut fp_stripped = fp_site.func.clone();
    let mut dep_stripped = dep_site.func.clone();
    fp_stripped.attrs.clear();
    dep_stripped.attrs.clear();

    check_signatures(&fp_stripped, &dep_stripped)?;
    let fp_params = extract_simple_params(&fp_stripped.sig)?;
    let dep_params = extract_simple_params(&dep_stripped.sig)?;

    let fp_pat_env = fp_site.env.pattern_env();
    let dep_pat_env = dep_site.env.pattern_env();
    let fp_consts = site_primitive_consts(fp_site);
    let dep_consts = site_primitive_consts(dep_site);

    let (ordered_args, inlined_fp_consts, inlined_dep_consts) = if dep_params.len()
        == fp_params.len()
    {
        match check_semantic_equivalence(
            &fp_stripped,
            &fp_pat_env,
            &fp_consts,
            &dep_stripped,
            &dep_pat_env,
            &dep_consts,
        ) {
            EquivalenceCheck::StrictMatch => {}
            EquivalenceCheck::LiteralOnlyDivergence(_) => {
                return Err("bodies diverge in literal values".to_owned());
            }
            EquivalenceCheck::NotEquivalent(reason) => return Err(reason),
        }
        let fp_norm = normalize_body_semantic(&fp_stripped, &fp_pat_env, &fp_consts, &[])?;
        let dep_norm = normalize_body_semantic(&dep_stripped, &dep_pat_env, &dep_consts, &[])?;
        let args: Vec<String> = fp_params.into_iter().map(|(name, _)| name).collect();
        (
            args,
            fp_norm.inlined_const_names,
            dep_norm.inlined_const_names,
        )
    } else if dep_params.len() > fp_params.len()
        && dep_params.len() - fp_params.len() <= 2
        && dep_params.len() <= 10
    {
        let extra_count = dep_params.len() - fp_params.len();
        let dep_inputs: Vec<&syn::PatType> = dep_stripped
            .sig
            .inputs
            .iter()
            .filter_map(|arg| match arg {
                syn::FnArg::Typed(pt) => Some(pt),
                syn::FnArg::Receiver(_) => None,
            })
            .collect();
        if dep_inputs.len() != dep_params.len() {
            return Err("dependency function takes a `self` receiver".to_owned());
        }
        let fp_norm = normalize_body_semantic(&fp_stripped, &fp_pat_env, &fp_consts, &[])?;

        let mut matched: Option<(Vec<String>, BTreeSet<String>)> = None;
        for extra_indices in candidate_extra_index_sets(dep_params.len(), extra_count) {
            let Some(extra_kinds): Option<Vec<ExtraParamKind>> = extra_indices
                .iter()
                .map(|&idx| classify_extra_param_type(dep_inputs[idx]))
                .collect()
            else {
                continue;
            };
            // Verify remaining N parameters match `fp_params` types in order.
            let forwarded_dep_tys: Vec<&str> = dep_params
                .iter()
                .enumerate()
                .filter(|(idx, _)| !extra_indices.contains(idx))
                .map(|(_, (_, ty))| ty.as_str())
                .collect();
            if forwarded_dep_tys.len() != fp_params.len()
                || forwarded_dep_tys
                    .iter()
                    .zip(&fp_params)
                    .any(|(d_ty, (_, f_ty))| *d_ty != f_ty.as_str())
            {
                continue;
            }
            let Ok(dep_norm) =
                normalize_body_semantic(&dep_stripped, &dep_pat_env, &dep_consts, &extra_indices)
            else {
                continue;
            };
            if let Some(bound_consts) = align_const_args(&dep_norm, &fp_norm, &extra_kinds) {
                let mut args = Vec::with_capacity(dep_params.len());
                let mut next_fp = 0usize;
                for dep_idx in 0..dep_params.len() {
                    if let Some(pos) = extra_indices.iter().position(|&e| e == dep_idx) {
                        args.push(bound_consts[pos].clone());
                    } else {
                        args.push(fp_params[next_fp].0.clone());
                        next_fp += 1;
                    }
                }
                matched = Some((args, dep_norm.inlined_const_names));
                break;
            }
        }
        let Some((args, dep_inlined)) = matched else {
            return Err(format!(
                "parameter counts differ ({} vs {}) and no valid constant-argument binding proved equivalence",
                fp_params.len(),
                dep_params.len()
            ));
        };
        (args, fp_norm.inlined_const_names, dep_inlined)
    } else {
        return Err("parameter counts differ".to_owned());
    };

    // Nominal-type soundness on both signatures.
    check_signature_types_portable(&fp_site.func.sig, &fp_site.env, &dep_site.env)?;
    check_signature_types_portable(&dep_site.func.sig, &dep_site.env, &fp_site.env)?;

    // Crate-independent body resolution: neither side may refer to own-crate paths, local
    // items (other than proven-inlined local primitive `const`s), or non-stdlib imports
    // that could differ nominally/semantically across crates.
    check_body_portable(fp_site, dep_site, &inlined_fp_consts)?;
    check_body_portable(dep_site, fp_site, &inlined_dep_consts)?;

    for (label, env) in [("first-party", &fp_site.env), ("dependency", &dep_site.env)] {
        if let Some(glob) = env
            .globs
            .iter()
            .find(|g| canonical_stdlib_import_key(g).is_none())
        {
            return Err(format!(
                "{label} file contains non-stdlib glob import `use {glob};`, which may resolve differently across crates"
            ));
        }
    }

    let mut fp_free = free_identifiers(fp_site.func, &fp_pat_env);
    fp_free.retain(|ident| !inlined_fp_consts.contains(ident));
    let mut dep_free = free_identifiers(dep_site.func, &dep_pat_env);
    dep_free.retain(|ident| !inlined_dep_consts.contains(ident));
    let mut free_idents = fp_free;
    free_idents.extend(dep_free);

    let fp_needs = BodyNeeds::for_fn(&free_idents, fp_site.func);
    let dep_needs = BodyNeeds::for_fn(&free_idents, dep_site.func);
    if fp_needs.uses_methods || dep_needs.uses_methods {
        for (label, env) in [("first-party", &fp_site.env), ("dependency", &dep_site.env)] {
            if let Some(trait_cand) = env
                .trait_candidates
                .iter()
                .find(|t| canonical_stdlib_import_key(t).is_none())
            {
                return Err(format!(
                    "{label} file imports non-stdlib trait candidate `use {trait_cand};`, which may dispatch methods differently across crates"
                ));
            }
        }
        let mut called_methods = crate::semantic::call_profile(fp_site.func).method_names;
        called_methods.extend(crate::semantic::call_profile(dep_site.func).method_names);
        for (label, env) in [("first-party", &fp_site.env), ("dependency", &dep_site.env)] {
            if let Some(method) = called_methods.intersection(&env.local_trait_methods).next() {
                return Err(format!(
                    "method `{method}` may dispatch to a local trait method declared in the {label} file"
                ));
            }
        }
    }

    let fp_norm_env = normalize_stdlib_env(&fp_site.env);
    let dep_norm_env = normalize_stdlib_env(&dep_site.env);
    check_cross_file_resolution(
        (&fp_site.unit.path, &fp_norm_env),
        (&dep_site.unit.path, &dep_norm_env),
        &fp_needs,
    )?;
    if dep_needs.uses_methods {
        check_cross_file_resolution(
            (&fp_site.unit.path, &fp_norm_env),
            (&dep_site.unit.path, &dep_norm_env),
            &dep_needs,
        )?;
    }

    Ok(ordered_args)
}

fn has_impl_trait_in_output(sig: &syn::Signature) -> bool {
    struct ImplTraitFinder(bool);
    impl<'ast> Visit<'ast> for ImplTraitFinder {
        fn visit_type_impl_trait(&mut self, _: &'ast syn::TypeImplTrait) {
            self.0 = true;
        }
    }
    let mut finder = ImplTraitFinder(false);
    finder.visit_return_type(&sig.output);
    finder.0
}

fn canonical_stdlib_import_key(key: &str) -> Option<String> {
    let trimmed = key.trim();
    if trimmed.starts_with('#') {
        return None;
    }
    let no_leading = trimmed.strip_prefix("::").unwrap_or(trimmed);
    let (head, rest) = no_leading.split_once("::")?;
    if !matches!(head, "std" | "core" | "alloc") {
        return None;
    }
    Some(format!("$stdlib::{rest}"))
}

fn normalize_stdlib_env(env: &FileImportEnv) -> FileImportEnv {
    let mut out = env.clone();
    for keys in out.imports.values_mut() {
        *keys = keys
            .iter()
            .map(|k| canonical_stdlib_import_key(k).unwrap_or_else(|| k.clone()))
            .collect();
    }
    out.trait_candidates = out
        .trait_candidates
        .iter()
        .map(|k| canonical_stdlib_import_key(k).unwrap_or_else(|| k.clone()))
        .collect();
    out.globs = out
        .globs
        .iter()
        .map(|k| canonical_stdlib_import_key(k).unwrap_or_else(|| k.clone()))
        .collect();
    out
}

/// Verify every type/trait path in `sig` resolves to a provably identical nominal type
/// across `env` and `other_env`.
fn check_signature_types_portable(
    sig: &syn::Signature,
    env: &FileImportEnv,
    other_env: &FileImportEnv,
) -> Result<(), String> {
    let generic_params: BTreeSet<String> = sig
        .generics
        .params
        .iter()
        .filter_map(|p| match p {
            syn::GenericParam::Type(t) => Some(t.ident.to_string()),
            syn::GenericParam::Const(c) => Some(c.ident.to_string()),
            syn::GenericParam::Lifetime(_) => None,
        })
        .collect();

    struct SigTypeChecker<'a> {
        generic_params: &'a BTreeSet<String>,
        env: &'a FileImportEnv,
        other_env: &'a FileImportEnv,
        error: Option<String>,
    }

    impl SigTypeChecker<'_> {
        fn check_path(&mut self, path: &syn::Path) {
            if self.error.is_some() {
                return;
            }
            for seg in &path.segments {
                let s = seg.ident.to_string();
                if matches!(s.as_str(), "crate" | "self" | "super" | "Self") {
                    self.error = Some(format!(
                        "signature references crate-local or `Self` type `{}`",
                        path.to_token_stream()
                    ));
                    return;
                }
            }
            let Some(first) = path.segments.first() else {
                return;
            };
            let first_name = first.ident.to_string();
            if path.leading_colon.is_none() && path.segments.len() == 1 {
                if self.generic_params.contains(&first_name) {
                    if !matches!(first.arguments, syn::PathArguments::None) {
                        self.error = Some(format!(
                            "generic parameter `{first_name}` carries unexpected arguments"
                        ));
                    }
                    return;
                }
                if self.env.local_items.contains(&first_name)
                    || self.other_env.local_items.contains(&first_name)
                {
                    self.error = Some(format!(
                        "signature references local type or alias `{first_name}` which may differ nominally between crates"
                    ));
                    return;
                }
                if let Some(keys) = self.env.imports.get(&first_name) {
                    let norm_a: Option<BTreeSet<String>> = keys
                        .iter()
                        .map(|k| canonical_stdlib_import_key(k))
                        .collect();
                    let norm_b: Option<BTreeSet<String>> =
                        self.other_env.imports.get(&first_name).and_then(|ks| {
                            ks.iter().map(|k| canonical_stdlib_import_key(k)).collect()
                        });
                    if norm_a.is_none() || norm_a != norm_b {
                        self.error = Some(format!(
                            "signature type `{first_name}` is imported from a non-stdlib or differing path across crates"
                        ));
                        return;
                    }
                    self.check_path_args(&first.arguments);
                    return;
                }
                if self.other_env.imports.contains_key(&first_name) {
                    self.error = Some(format!(
                        "signature type `{first_name}` is imported in only one of the two crates"
                    ));
                    return;
                }
                if PRIMITIVE_TYPES.contains(&first_name.as_str()) {
                    if !matches!(first.arguments, syn::PathArguments::None) {
                        self.error = Some(format!(
                            "primitive type `{first_name}` carries unexpected generic arguments"
                        ));
                    }
                    return;
                }
                if is_fn_trait_name(&first_name)
                    && matches!(first.arguments, syn::PathArguments::Parenthesized(_))
                {
                    self.check_path_args(&first.arguments);
                    return;
                }
                if let Some((min_arity, max_arity)) = std_prelude_sig_arity(&first_name) {
                    let type_arity = match &first.arguments {
                        syn::PathArguments::None => 0,
                        syn::PathArguments::AngleBracketed(ab) => {
                            let mut count = 0usize;
                            for arg in &ab.args {
                                match arg {
                                    syn::GenericArgument::Type(ty) => {
                                        count += 1;
                                        self.visit_type(ty);
                                    }
                                    syn::GenericArgument::Lifetime(_)
                                    | syn::GenericArgument::Const(_) => {}
                                    syn::GenericArgument::AssocType(assoc) => {
                                        self.visit_type(&assoc.ty);
                                    }
                                    _ => {
                                        self.error = Some(format!(
                                            "unsupported generic argument on `{first_name}`"
                                        ));
                                        return;
                                    }
                                }
                            }
                            count
                        }
                        syn::PathArguments::Parenthesized(_) => {
                            self.error = Some(format!(
                                "unexpected parenthesized arguments on `{first_name}`"
                            ));
                            return;
                        }
                    };
                    if !(min_arity..=max_arity).contains(&type_arity) {
                        self.error = Some(format!(
                            "signature type `{first_name}` has {type_arity} type argument(s), which does not match stdlib prelude arity ({min_arity}..={max_arity}) and may be a local type alias"
                        ));
                    }
                    return;
                }
                self.error = Some(format!(
                    "signature references non-prelude type `{first_name}` which cannot be proven nominally identical across crates"
                ));
                return;
            }

            // Multi-segment path: must be rooted in `std`, `core`, or `alloc`.
            if !matches!(first_name.as_str(), "std" | "core" | "alloc") {
                self.error = Some(format!(
                    "signature references external or local path `{}` which cannot be proven identical across crates",
                    path.to_token_stream()
                ));
                return;
            }
            if path.leading_colon.is_none()
                && (self.env.local_items.contains(&first_name)
                    || self.env.imports.contains_key(&first_name)
                    || self.other_env.local_items.contains(&first_name)
                    || self.other_env.imports.contains_key(&first_name))
            {
                self.error = Some(format!(
                    "stdlib root `{first_name}` is shadowed by a local item or import"
                ));
                return;
            }
            for seg in &path.segments {
                self.check_path_args(&seg.arguments);
            }
        }

        fn check_path_args(&mut self, args: &syn::PathArguments) {
            if self.error.is_some() {
                return;
            }
            syn::visit::visit_path_arguments(self, args);
        }
    }

    impl<'ast> Visit<'ast> for SigTypeChecker<'_> {
        fn visit_type_impl_trait(&mut self, _: &'ast syn::TypeImplTrait) {
            self.error.get_or_insert_with(|| {
                "`impl Trait` in function signature is excluded from dependency delegation"
                    .to_owned()
            });
        }

        fn visit_type_path(&mut self, node: &'ast syn::TypePath) {
            if self.error.is_some() {
                return;
            }
            if node.qself.is_some() {
                self.error = Some(format!(
                    "qualified associated type `{}` is excluded from dependency delegation",
                    node.to_token_stream()
                ));
                return;
            }
            self.check_path(&node.path);
        }

        fn visit_trait_bound(&mut self, node: &'ast syn::TraitBound) {
            if self.error.is_some() {
                return;
            }
            self.check_path(&node.path);
        }
    }

    let mut checker = SigTypeChecker {
        generic_params: &generic_params,
        env,
        other_env,
        error: None,
    };
    checker.visit_signature(sig);
    match checker.error {
        Some(err) => Err(err),
        None => Ok(()),
    }
}

/// Verify `site`'s body does not depend on own-crate paths, local items (other than
/// proven-inlined local primitive `const`s), or non-stdlib imports (which could mean
/// different things in the first-party crate vs dependency).
fn check_body_portable(
    site: &FnSite<'_>,
    other: &FnSite<'_>,
    inlined_consts: &BTreeSet<String>,
) -> Result<(), String> {
    fn own_crate_token(stream: proc_macro2::TokenStream) -> Option<String> {
        stream.into_iter().find_map(|tree| match tree {
            proc_macro2::TokenTree::Group(g) => own_crate_token(g.stream()),
            proc_macro2::TokenTree::Ident(id)
                if id == "crate" || id == "self" || id == "super" || id == "Self" =>
            {
                Some(id.to_string())
            }
            _ => None,
        })
    }
    if let Some(tok) = own_crate_token(site.func.block.to_token_stream()) {
        return Err(format!(
            "`{}` body references crate-local `{tok}` which cannot be proven identical across crates",
            site.func.sig.ident
        ));
    }
    struct ExternalPathFinder(Option<String>);
    impl<'ast> Visit<'ast> for ExternalPathFinder {
        fn visit_path(&mut self, node: &'ast syn::Path) {
            if self.0.is_none()
                && node.leading_colon.is_some()
                && let Some(first) = node.segments.first()
            {
                let head = first.ident.to_string();
                if !matches!(head.as_str(), "std" | "core" | "alloc") {
                    self.0 = Some(head);
                }
            }
            syn::visit::visit_path(self, node);
        }
        fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
            if let Some(q) = &node.qself {
                self.visit_qself(q);
                if q.position == 0 {
                    for seg in &node.path.segments {
                        self.visit_path_arguments(&seg.arguments);
                    }
                    return;
                }
            }
            self.visit_path(&node.path);
        }
        fn visit_type_path(&mut self, node: &'ast syn::TypePath) {
            if let Some(q) = &node.qself {
                self.visit_qself(q);
                if q.position == 0 {
                    for seg in &node.path.segments {
                        self.visit_path_arguments(&seg.arguments);
                    }
                    return;
                }
            }
            self.visit_path(&node.path);
        }
    }
    let mut ext_finder = ExternalPathFinder(None);
    ext_finder.visit_block(&site.func.block);
    if let Some(ext) = ext_finder.0 {
        return Err(format!(
            "`{}` body references external crate `::{ext}::...`, which may resolve differently across crates",
            site.func.sig.ident
        ));
    }
    let free = free_identifiers(site.func, &site.env.pattern_env());
    for ident in &free {
        if inlined_consts.contains(ident) && site.env.local_consts.contains(ident) {
            continue;
        }
        if site.env.local_items.contains(ident) || other.env.local_items.contains(ident) {
            return Err(format!(
                "`{}` references local item `{ident}` which may differ between first-party and dependency crates",
                site.func.sig.ident
            ));
        }
        if let Some(keys) = site.env.imports.get(ident) {
            if !keys
                .iter()
                .all(|k| canonical_stdlib_import_key(k).is_some())
            {
                return Err(format!(
                    "`{}` relies on non-stdlib import for `{ident}`, which cannot be proven identical across crates",
                    site.func.sig.ident
                ));
            }
            continue;
        }
        if matches!(ident.as_str(), "std" | "core" | "alloc")
            || BODY_PRELUDE_NAMES.contains(&ident.as_str())
        {
            continue;
        }
        return Err(format!(
            "`{}` references unverified free identifier `{ident}`",
            site.func.sig.ident
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use crate::Analyzer;
    use crate::extract::{
        DepDelegationPolicy, ExtractConfig, ExtractionActionKind, ManualPlanReason, SourceKey,
        apply_file_edits, plan_extractions_with_unit_graph,
    };
    use crate::index::{AnalysisConfig, CrossRepoPolicy, SourceRole};
    use crate::unit_graph::UnitGraph;

    fn hash_fn(attrs: &str, vis: &str, name: &str, param: &str) -> String {
        format!(
            "{attrs}{vis}fn {name}({param}: &[u8]) -> usize {{\n    let mut acc = 0usize;\n    for b in {param} {{\n        acc = acc.wrapping_add(*b as usize);\n    }}\n    acc\n}}\n"
        )
    }

    fn build_unit_graph_json(
        fp_pkg: &str,
        dep_pkg: &str,
        dep_ver: &str,
        dep_rename: Option<&str>,
        direct: bool,
    ) -> UnitGraph {
        let dep_id =
            format!("{dep_pkg} {dep_ver} (registry+https://github.com/rust-lang/crates.io-index)");
        let mid_id = "midlib 0.1.0 (registry+https://github.com/rust-lang/crates.io-index)";
        let fp_id = format!("{fp_pkg} 0.1.0 (path+file:///ws/{fp_pkg})");
        let rename_json = match dep_rename {
            Some(r) => format!(r#""rename": "{r}""#),
            None => r#""rename": null"#.to_owned(),
        };
        let extern_name = dep_rename
            .map(|r| r.replace('-', "_"))
            .unwrap_or_else(|| dep_pkg.replace('-', "_"));

        let (fp_deps_pkg, fp_resolve_deps, extra_pkg, extra_node) = if direct {
            (
                format!(
                    r#"[{{"name": "{dep_pkg}", "req": "^{dep_ver}", "kind": null, "target": null, {rename_json}}}]"#
                ),
                format!(
                    r#"[{{"name": "{extern_name}", "pkg": "{dep_id}", "dep_kinds": [{{"kind": null, "target": null}}]}}]"#
                ),
                String::new(),
                String::new(),
            )
        } else {
            (
                r#"[{"name": "midlib", "req": "^0.1", "kind": null, "target": null, "rename": null}]"#
                    .to_owned(),
                format!(
                    r#"[{{"name": "midlib", "pkg": "{mid_id}", "dep_kinds": [{{"kind": null, "target": null}}]}}]"#
                ),
                format!(
                    r#",{{
                        "name": "midlib",
                        "version": "0.1.0",
                        "id": "{mid_id}",
                        "manifest_path": "/cargo/midlib-0.1.0/Cargo.toml",
                        "source": "registry+https://github.com/rust-lang/crates.io-index",
                        "targets": [{{"kind": ["lib"], "name": "midlib"}}],
                        "dependencies": [{{"name": "{dep_pkg}", "req": "^{dep_ver}", "kind": null, "target": null, "rename": null}}]
                    }}"#
                ),
                format!(
                    r#",{{
                        "id": "{mid_id}",
                        "features": [],
                        "deps": [{{"name": "{extern_name}", "pkg": "{dep_id}", "dep_kinds": [{{"kind": null, "target": null}}]}}]
                    }}"#
                ),
            )
        };

        let json = format!(
            r#"{{
                "workspace_root": "/ws/{fp_pkg}",
                "workspace_members": ["{fp_id}"],
                "packages": [
                    {{
                        "name": "{fp_pkg}",
                        "version": "0.1.0",
                        "id": "{fp_id}",
                        "manifest_path": "/ws/{fp_pkg}/Cargo.toml",
                        "source": null,
                        "targets": [{{"kind": ["lib"], "name": "{fp_pkg}"}}],
                        "dependencies": {fp_deps_pkg}
                    }},
                    {{
                        "name": "{dep_pkg}",
                        "version": "{dep_ver}",
                        "id": "{dep_id}",
                        "manifest_path": "/cargo/{dep_pkg}-{dep_ver}/Cargo.toml",
                        "source": "registry+https://github.com/rust-lang/crates.io-index",
                        "targets": [{{"kind": ["lib"], "name": "{dep_pkg}"}}],
                        "dependencies": []
                    }}{extra_pkg}
                ],
                "resolve": {{
                    "nodes": [
                        {{
                            "id": "{fp_id}",
                            "features": [],
                            "deps": {fp_resolve_deps}
                        }},
                        {{
                            "id": "{dep_id}",
                            "features": [],
                            "deps": []
                        }}{extra_node}
                    ]
                }}
            }}"#
        );
        UnitGraph::from_cargo_metadata_json(&[(fp_pkg, &json)], &BTreeMap::new()).unwrap()
    }

    struct DepPlanInput<'a> {
        fp_files: &'a [(&'a str, &'a str)],
        fp_manifest: Option<&'a str>,
        dep_repo: &'a str,
        dep_role: SourceRole,
        dep_pkg: &'a str,
        dep_files: &'a [(&'a str, &'a str)],
        ug: &'a UnitGraph,
        policy: DepDelegationPolicy,
    }

    fn run_dep_plan(
        input: &DepPlanInput<'_>,
    ) -> (crate::extract::ExtractionPlan, BTreeMap<SourceKey, String>) {
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..Default::default()
        });
        analyzer.set_repo_role("app", SourceRole::FirstParty, Some("app".to_owned()));
        analyzer.set_repo_role(
            input.dep_repo,
            input.dep_role,
            Some(input.dep_pkg.to_owned()),
        );
        let mut sources = BTreeMap::new();
        for (path, src) in input.fp_files {
            analyzer.ingest_source("app", path, src);
            sources.insert(("app".to_owned(), (*path).to_owned()), (*src).to_owned());
        }
        for (path, src) in input.dep_files {
            analyzer.ingest_source(input.dep_repo, path, src);
            sources.insert(
                (input.dep_repo.to_owned(), (*path).to_owned()),
                (*src).to_owned(),
            );
        }
        let mut manifests = BTreeMap::new();
        if let Some(m) = input.fp_manifest {
            manifests.insert(("app".to_owned(), "Cargo.toml".to_owned()), m.to_owned());
        }
        let report = analyzer.finish();
        let cfg = ExtractConfig {
            delegate_to_deps: input.policy,
            ..ExtractConfig::default()
        };
        let plan =
            plan_extractions_with_unit_graph(&report, &sources, &manifests, Some(input.ug), &cfg);
        (plan, sources)
    }

    #[test]
    fn direct_dep_top_level_lib_fn_delegates_with_zero_dep_edits() {
        let dep_repo = "dep:cargo:hashlib@1.2.3";
        let fp_src = hash_fn("", "pub ", "local_hash", "bytes");
        let dep_src = hash_fn("#[inline]\n#[must_use]\n", "pub ", "hash_slice", "data");
        let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nhashlib = \"1.2.3\"\n";
        let ug = build_unit_graph_json("app", "hashlib", "1.2.3", None, true);

        // Disabled by default -> Tier 2 ReplaceWithDependency.
        let (plan_off, _) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", &fp_src)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "hashlib",
            dep_files: &[("src/lib.rs", &dep_src)],
            ug: &ug,
            policy: DepDelegationPolicy::Disabled,
        });
        assert!(plan_off.actions.is_empty());
        assert_eq!(plan_off.manual_plans.len(), 1);
        assert!(matches!(
            &plan_off.manual_plans[0].reason,
            ManualPlanReason::ReplaceWithDependency {
                already_direct_dep: true,
                ..
            }
        ));

        // Enabled -> Tier 1 DelegateToDependency with strictly 1 edit on `app`.
        let (plan, sources) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", &fp_src)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "hashlib",
            dep_files: &[("src/lib.rs", &dep_src)],
            ug: &ug,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(plan.manual_plans.is_empty(), "{:#?}", plan.manual_plans);
        assert_eq!(plan.actions.len(), 1);
        let action = &plan.actions[0];
        assert_eq!(action.kind, ExtractionActionKind::DelegateToDependency);
        assert_eq!(action.edits.len(), 1);
        assert!(action.edits.iter().all(|e| e.repo == "app"));
        assert!(action.edits.iter().all(|e| e.repo != dep_repo));
        let refs: Vec<&_> = action.edits.iter().collect();
        let rewritten = apply_file_edits(
            sources
                .get(&("app".to_owned(), "src/lib.rs".to_owned()))
                .map(String::as_str),
            &refs,
        )
        .unwrap();
        syn::parse_file(&rewritten).unwrap();
        assert!(
            rewritten.contains("::hashlib::hash_slice(bytes)"),
            "unexpected rewritten source:\n{rewritten}"
        );
    }

    #[test]
    fn direct_dep_nested_pub_mod_and_renamed_dep_delegates() {
        let dep_repo = "dep:cargo:hashlib@1.2.3";
        let fp_src = hash_fn("", "pub ", "local_hash", "bytes");
        let dep_lib = "pub mod util;\n";
        let dep_util = "pub mod hash;\n";
        let dep_hash = format!(
            "pub mod inner {{\n    {}\n}}\n",
            hash_fn("", "pub ", "compute", "raw")
        );
        let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nmy_hash = { package = \"hashlib\", version = \"1.2.3\" }\n";
        let ug = build_unit_graph_json("app", "hashlib", "1.2.3", Some("my_hash"), true);

        let (plan, sources) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", &fp_src)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "hashlib",
            dep_files: &[
                ("src/lib.rs", dep_lib),
                ("src/util.rs", dep_util),
                ("src/util/hash.rs", &dep_hash),
            ],
            ug: &ug,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(plan.manual_plans.is_empty(), "{:#?}", plan.manual_plans);
        assert_eq!(plan.actions.len(), 1);
        assert_eq!(
            plan.actions[0].kind,
            ExtractionActionKind::DelegateToDependency
        );
        let refs: Vec<&_> = plan.actions[0].edits.iter().collect();
        let rewritten = apply_file_edits(
            sources
                .get(&("app".to_owned(), "src/lib.rs".to_owned()))
                .map(String::as_str),
            &refs,
        )
        .unwrap();
        syn::parse_file(&rewritten).unwrap();
        assert!(
            rewritten.contains("::my_hash::util::hash::inner::compute(bytes)"),
            "unexpected rewritten source:\n{rewritten}"
        );
    }

    #[test]
    fn direct_dep_pub_use_reexport_and_alias_in_lib_rs_delegates() {
        let dep_repo = "dep:cargo:hashlib@1.2.3";
        let fp_src = hash_fn("", "pub ", "local_hash", "bytes");
        let dep_lib = "mod internal;\npub use internal::compute as fast_compute;\n";
        let dep_internal = hash_fn("", "pub ", "compute", "raw");
        let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nhashlib = \"1.2.3\"\n";
        let ug = build_unit_graph_json("app", "hashlib", "1.2.3", None, true);

        let (plan, sources) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", &fp_src)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "hashlib",
            dep_files: &[("src/lib.rs", dep_lib), ("src/internal.rs", &dep_internal)],
            ug: &ug,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(plan.manual_plans.is_empty(), "{:#?}", plan.manual_plans);
        assert_eq!(plan.actions.len(), 1);
        let refs: Vec<&_> = plan.actions[0].edits.iter().collect();
        let rewritten = apply_file_edits(
            sources
                .get(&("app".to_owned(), "src/lib.rs".to_owned()))
                .map(String::as_str),
            &refs,
        )
        .unwrap();
        syn::parse_file(&rewritten).unwrap();
        assert!(
            rewritten.contains("::hashlib::fast_compute(bytes)"),
            "unexpected rewritten source:\n{rewritten}"
        );
    }

    #[test]
    fn rejects_non_pub_mod_cfg_mod_path_attr_glob_reexport_and_missing_lib_rs() {
        let dep_repo = "dep:cargo:hashlib@1.2.3";
        let fp_src = hash_fn("", "pub ", "local_hash", "bytes");
        let dep_internal = hash_fn("", "pub ", "compute", "raw");
        let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nhashlib = \"1.2.3\"\n";
        let ug = build_unit_graph_json("app", "hashlib", "1.2.3", None, true);

        struct RejectCase<'a> {
            label: &'a str,
            dep_files: Vec<(&'a str, &'a str)>,
            expected_substr: &'a str,
        }
        let cases = [
            RejectCase {
                label: "private mod without pub use",
                dep_files: vec![
                    ("src/lib.rs", "mod internal;\n"),
                    ("src/internal.rs", &dep_internal),
                ],
                expected_substr: "not `pub mod`",
            },
            RejectCase {
                label: "cfg-gated pub mod",
                dep_files: vec![
                    (
                        "src/lib.rs",
                        "#[cfg(feature = \"extra\")]\npub mod internal;\n",
                    ),
                    ("src/internal.rs", &dep_internal),
                ],
                expected_substr: "conditionally compiled",
            },
            RejectCase {
                label: "path-attr pub mod",
                dep_files: vec![
                    (
                        "src/lib.rs",
                        "#[path = \"internal.rs\"]\npub mod internal;\n",
                    ),
                    ("src/internal.rs", &dep_internal),
                ],
                expected_substr: "#[path = ...]",
            },
            RejectCase {
                label: "glob pub use",
                dep_files: vec![
                    ("src/lib.rs", "mod internal;\npub use internal::*;\n"),
                    ("src/internal.rs", &dep_internal),
                ],
                expected_substr: "no unconditional explicit `pub use`",
            },
            RejectCase {
                label: "missing src/lib.rs",
                dep_files: vec![("src/internal.rs", &dep_internal)],
                expected_substr: "src/lib.rs",
            },
        ];

        for case in &cases {
            let (plan, _) = run_dep_plan(&DepPlanInput {
                fp_files: &[("src/lib.rs", &fp_src)],
                fp_manifest: Some(manifest),
                dep_repo,
                dep_role: SourceRole::DirectDependency,
                dep_pkg: "hashlib",
                dep_files: &case.dep_files,
                ug: &ug,
                policy: DepDelegationPolicy::Enabled,
            });
            assert!(
                plan.actions.is_empty(),
                "case `{}` unexpectedly produced actions: {:#?}",
                case.label,
                plan.actions
            );
            assert_eq!(plan.manual_plans.len(), 1, "case `{}`", case.label);
            match &plan.manual_plans[0].reason {
                ManualPlanReason::ReplaceWithDependency { detail, .. } => {
                    assert!(
                        detail.contains(case.expected_substr),
                        "case `{}` detail missing `{}`: {detail}",
                        case.label,
                        case.expected_substr
                    );
                }
                other => panic!("case `{}` unexpected reason: {other:?}", case.label),
            }
        }
    }

    #[test]
    fn rejects_non_direct_dep_optional_dep_and_edition_2015() {
        let dep_repo = "dep:cargo:hashlib@1.2.3";
        let fp_src = hash_fn("", "pub ", "local_hash", "bytes");
        let dep_src = hash_fn("", "pub ", "hash_slice", "data");

        // 1. Transitive (not direct) dependency -> ReplaceWithDependency { already_direct_dep: false }.
        let ug_trans = build_unit_graph_json("app", "hashlib", "1.2.3", None, false);
        let manifest_trans = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nmidlib = \"0.1\"\n";
        let (plan, _) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", &fp_src)],
            fp_manifest: Some(manifest_trans),
            dep_repo,
            dep_role: SourceRole::TransitiveDependency,
            dep_pkg: "hashlib",
            dep_files: &[("src/lib.rs", &dep_src)],
            ug: &ug_trans,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(plan.actions.is_empty());
        assert!(matches!(
            &plan.manual_plans[0].reason,
            ManualPlanReason::ReplaceWithDependency {
                already_direct_dep: false,
                ..
            }
        ));

        // 2. Direct dep marked `optional = true` -> rejected.
        let ug_direct = build_unit_graph_json("app", "hashlib", "1.2.3", None, true);
        let manifest_opt = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nhashlib = { version = \"1.2.3\", optional = true }\n";
        let (plan_opt, _) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", &fp_src)],
            fp_manifest: Some(manifest_opt),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "hashlib",
            dep_files: &[("src/lib.rs", &dep_src)],
            ug: &ug_direct,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(plan_opt.actions.is_empty());
        assert!(format!("{:?}", plan_opt.manual_plans[0].reason).contains("optional = true"));

        // 3. Edition 2015 first-party crate -> rejected.
        let manifest_2015 = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2015\"\n\n[dependencies]\nhashlib = \"1.2.3\"\n";
        let (plan_2015, _) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", &fp_src)],
            fp_manifest: Some(manifest_2015),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "hashlib",
            dep_files: &[("src/lib.rs", &dep_src)],
            ug: &ug_direct,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(plan_2015.actions.is_empty());
        assert!(format!("{:?}", plan_2015.manual_plans[0].reason).contains("2015"));
    }

    #[test]
    fn rejects_crate_private_param_types_local_aliases_and_impl_trait() {
        let dep_repo = "dep:cargo:hashlib@1.2.3";
        let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nhashlib = \"1.2.3\"\n";
        let ug = build_unit_graph_json("app", "hashlib", "1.2.3", None, true);

        // 1. `crate::Config` parameter type.
        let fp_crate_ty = "pub struct Config { pub seed: usize }\npub fn local_hash(cfg: &crate::Config, bytes: &[u8]) -> usize {\n    let mut acc = cfg.seed;\n    for b in bytes {\n        acc = acc.wrapping_add(*b as usize);\n    }\n    acc\n}\n";
        let dep_crate_ty = "pub struct Config { pub seed: usize }\npub fn hash_slice(cfg: &crate::Config, data: &[u8]) -> usize {\n    let mut acc = cfg.seed;\n    for b in data {\n        acc = acc.wrapping_add(*b as usize);\n    }\n    acc\n}\n";
        let (plan, _) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", fp_crate_ty)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "hashlib",
            dep_files: &[("src/lib.rs", dep_crate_ty)],
            ug: &ug,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert_eq!(plan.manual_plans.len(), 1);

        // 2. Local 1-arg `Result<T>` alias (arity trap!).
        let fp_alias = "pub type Result<T> = std::result::Result<T, ()>;\npub fn local_hash(bytes: &[u8]) -> Result<usize> {\n    let mut acc = 0usize;\n    for b in bytes {\n        acc = acc.wrapping_add(*b as usize);\n    }\n    Ok(acc)\n}\n";
        let dep_alias = "pub type Result<T> = std::result::Result<T, u8>;\npub fn hash_slice(data: &[u8]) -> Result<usize> {\n    let mut acc = 0usize;\n    for b in data {\n        acc = acc.wrapping_add(*b as usize);\n    }\n    Ok(acc)\n}\n";
        let (plan_alias, _) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", fp_alias)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "hashlib",
            dep_files: &[("src/lib.rs", dep_alias)],
            ug: &ug,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(plan_alias.actions.is_empty(), "{:#?}", plan_alias.actions);
        assert_eq!(plan_alias.manual_plans.len(), 1);

        // 3. `impl Trait` input parameter.
        let fp_impl = "pub fn local_hash(bytes: impl AsRef<[u8]>) -> usize {\n    let mut acc = 0usize;\n    for b in bytes.as_ref() {\n        acc = acc.wrapping_add(*b as usize);\n    }\n    acc\n}\n";
        let dep_impl = "pub fn hash_slice(data: impl AsRef<[u8]>) -> usize {\n    let mut acc = 0usize;\n    for b in data.as_ref() {\n        acc = acc.wrapping_add(*b as usize);\n    }\n    acc\n}\n";
        let (plan_impl, _) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", fp_impl)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "hashlib",
            dep_files: &[("src/lib.rs", dep_impl)],
            ug: &ug,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(plan_impl.actions.is_empty(), "{:#?}", plan_impl.actions);
        assert_eq!(plan_impl.manual_plans.len(), 1);
    }

    #[test]
    fn dep_delegation_does_not_poison_delegated_to_for_other_first_party_clones() {
        let dep_repo = "dep:cargo:hashlib@1.2.3";
        let fp_src = format!(
            "{}\n{}",
            hash_fn("", "pub ", "local_a", "bytes"),
            hash_fn("", "pub ", "local_b", "raw")
        );
        let dep_src = hash_fn("", "pub ", "hash_slice", "data");
        let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nhashlib = \"1.2.3\"\n";
        let ug = build_unit_graph_json("app", "hashlib", "1.2.3", None, true);

        let (plan, sources) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", &fp_src)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "hashlib",
            dep_files: &[("src/lib.rs", &dep_src)],
            ug: &ug,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(!plan.actions.is_empty(), "{:#?}", plan.manual_plans);
        // Every emitted edit must target `app` ONLY and never touch `dep_repo`.
        for action in &plan.actions {
            assert!(
                action.edits.iter().all(|e| e.repo == "app"),
                "edit targeted non-first-party repo: {action:#?}"
            );
        }
        let all_edits: Vec<&_> = plan.actions.iter().flat_map(|a| a.edits.iter()).collect();
        let rewritten = apply_file_edits(
            sources
                .get(&("app".to_owned(), "src/lib.rs".to_owned()))
                .map(String::as_str),
            &all_edits,
        )
        .unwrap();
        syn::parse_file(&rewritten).unwrap();
    }

    #[test]
    fn rejects_matching_non_stdlib_glob_imports_across_crates() {
        let dep_repo = "dep:cargo:hashlib@1.2.3";
        let fp_src = format!(
            "use crate::prelude::*;\n{}",
            hash_fn("", "pub ", "local_hash", "bytes")
        );
        let dep_src = format!(
            "use crate::prelude::*;\n{}",
            hash_fn("", "pub ", "hash_slice", "data")
        );
        let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nhashlib = \"1.2.3\"\n";
        let ug = build_unit_graph_json("app", "hashlib", "1.2.3", None, true);

        let (plan, _) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", &fp_src)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "hashlib",
            dep_files: &[("src/lib.rs", &dep_src)],
            ug: &ug,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert_eq!(plan.manual_plans.len(), 1);
        match &plan.manual_plans[0].reason {
            ManualPlanReason::ReplaceWithDependency { detail, .. } => {
                assert!(
                    detail.contains("non-stdlib glob"),
                    "expected non-stdlib glob rejection detail, got: {detail}"
                );
            }
            other => panic!("unexpected reason: {other:?}"),
        }
    }

    #[test]
    fn rejects_matching_non_stdlib_trait_candidates_when_methods_called() {
        let dep_repo = "dep:cargo:hashlib@1.2.3";
        let fp_src = format!(
            "use crate::Ext;\n{}",
            hash_fn("", "pub ", "local_hash", "bytes")
        );
        let dep_src = format!(
            "use crate::Ext;\n{}",
            hash_fn("", "pub ", "hash_slice", "data")
        );
        let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nhashlib = \"1.2.3\"\n";
        let ug = build_unit_graph_json("app", "hashlib", "1.2.3", None, true);

        let (plan, _) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", &fp_src)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "hashlib",
            dep_files: &[("src/lib.rs", &dep_src)],
            ug: &ug,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert_eq!(plan.manual_plans.len(), 1);
        match &plan.manual_plans[0].reason {
            ManualPlanReason::ReplaceWithDependency { detail, .. } => {
                assert!(
                    detail.contains("non-stdlib trait candidate"),
                    "expected non-stdlib trait candidate rejection detail, got: {detail}"
                );
            }
            other => panic!("unexpected reason: {other:?}"),
        }
    }

    #[test]
    fn rejects_asymmetric_local_trait_methods_with_equal_trait_candidates() {
        let dep_repo = "dep:cargo:hashlib@1.2.3";
        let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nhashlib = \"1.2.3\"\n";
        let ug = build_unit_graph_json("app", "hashlib", "1.2.3", None, true);
        let len_fn = |name: &str, param: &str| {
            format!(
                "pub fn {name}({param}: &[u8]) -> usize {{\n    let mut acc = {param}.len();\n    for b in {param} {{\n        acc = acc.wrapping_add(*b as usize);\n    }}\n    acc\n}}\n"
            )
        };
        let local_trait = "trait Ext {\n    fn len(&self) -> usize;\n}\n";

        let cases = [
            (
                "local trait in first-party only",
                format!("{local_trait}{}", len_fn("local_len", "bytes")),
                len_fn("dep_len", "data"),
            ),
            (
                "local trait in dependency only",
                len_fn("local_len", "bytes"),
                format!("{local_trait}{}", len_fn("dep_len", "data")),
            ),
        ];

        for (label, fp_src, dep_src) in &cases {
            let (plan, _) = run_dep_plan(&DepPlanInput {
                fp_files: &[("src/lib.rs", fp_src)],
                fp_manifest: Some(manifest),
                dep_repo,
                dep_role: SourceRole::DirectDependency,
                dep_pkg: "hashlib",
                dep_files: &[("src/lib.rs", dep_src)],
                ug: &ug,
                policy: DepDelegationPolicy::Enabled,
            });
            assert!(
                plan.actions.is_empty(),
                "case `{label}` unexpectedly delegated: {:#?}",
                plan.actions
            );
            assert_eq!(plan.manual_plans.len(), 1, "case `{label}`");
            match &plan.manual_plans[0].reason {
                ManualPlanReason::ReplaceWithDependency { detail, .. } => {
                    assert!(
                        detail.contains("local trait method"),
                        "case `{label}` expected local trait method rejection, got: {detail}"
                    );
                }
                other => panic!("case `{label}` unexpected reason: {other:?}"),
            }
        }
    }

    #[test]
    fn const_arg_dep_delegation_handles_k1_k2_hex_idioms_local_consts_and_pruning() {
        let dep_repo = "dep:cargo:content-identity-core@0.1.0";
        let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\ncontent-identity-core = \"0.1.0\"\n";
        let ug = build_unit_graph_json("app", "content-identity-core", "0.1.0", None, true);

        // K = 2: first-party uses local `const PREFIX` & `const BLAKE3_HEX_LEN` + different hex idiom,
        // dep exports `is_prefixed_lower_hex(s: &str, prefix: &str, len: usize) -> bool`.
        let fp_src = concat!(
            "const BLAKE3_PREFIX: &str = \"blake3:\";\n",
            "const BLAKE3_HEX_LEN: usize = 64;\n",
            "\n",
            "pub fn is_blake3_ref(mut s: &str) -> bool {\n",
            "    s.strip_prefix(BLAKE3_PREFIX).is_some_and(|hex| {\n",
            "        hex.len() == BLAKE3_HEX_LEN\n",
            "            && hex.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))\n",
            "    })\n",
            "}\n",
        );
        let dep_src = concat!(
            "pub fn is_prefixed_lower_hex(input: &str, prefix: &str, len: usize) -> bool {\n",
            "    input.strip_prefix(prefix).is_some_and(|h| {\n",
            "        h.len() == len\n",
            "            && h.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))\n",
            "    })\n",
            "}\n",
        );

        let (plan, sources) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", fp_src)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "content-identity-core",
            dep_files: &[("src/lib.rs", dep_src)],
            ug: &ug,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(plan.manual_plans.is_empty(), "{:#?}", plan.manual_plans);
        assert_eq!(plan.actions.len(), 1);
        let action = &plan.actions[0];
        assert_eq!(action.kind, ExtractionActionKind::DelegateToDependency);
        assert!(action.edits.iter().all(|e| e.repo == "app"));

        let refs: Vec<&_> = action.edits.iter().collect();
        let rewritten = apply_file_edits(
            sources
                .get(&("app".to_owned(), "src/lib.rs".to_owned()))
                .map(String::as_str),
            &refs,
        )
        .unwrap();
        syn::parse_file(&rewritten).expect("rewritten file parses cleanly");
        assert!(
            rewritten
                .contains("::content_identity_core::is_prefixed_lower_hex(s, \"blake3:\", 64)"),
            "expected constant-arg delegation call, got:\n{rewritten}"
        );
        // Unused `mut` stripped from forwarding parameter `s`.
        assert!(
            rewritten.contains("pub fn is_blake3_ref(s: &str) -> bool"),
            "expected unused `mut` stripped, got:\n{rewritten}"
        );
        // Both dead private `const` items pruned cleanly!
        assert!(
            !rewritten.contains("BLAKE3_PREFIX") && !rewritten.contains("BLAKE3_HEX_LEN"),
            "expected dead private consts pruned, got:\n{rewritten}"
        );

        // K = 1 with leading extra param: `dep(prefix: &str, s: &str)` vs `fp(s: &str)`.
        let fp_k1 = concat!(
            "pub fn is_blake3_hex(s: &str) -> bool {\n",
            "    s.strip_prefix(\"blake3:\").is_some_and(|h| {\n",
            "        h.len() == 64 && h.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())\n",
            "    })\n",
            "}\n",
        );
        let dep_k1 = concat!(
            "pub fn check_prefixed(prefix: &str, s: &str) -> bool {\n",
            "    s.strip_prefix(prefix).is_some_and(|h| {\n",
            "        h.len() == 64 && h.bytes().all(|b| (b'0'..=b'9').contains(&b) || (b'a'..=b'f').contains(&b))\n",
            "    })\n",
            "}\n",
        );
        let (plan_k1, sources_k1) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", fp_k1)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "content-identity-core",
            dep_files: &[("src/lib.rs", dep_k1)],
            ug: &ug,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(
            plan_k1.manual_plans.is_empty(),
            "{:#?}",
            plan_k1.manual_plans
        );
        assert_eq!(plan_k1.actions.len(), 1);
        let refs_k1: Vec<&_> = plan_k1.actions[0].edits.iter().collect();
        let rewritten_k1 = apply_file_edits(
            sources_k1
                .get(&("app".to_owned(), "src/lib.rs".to_owned()))
                .map(String::as_str),
            &refs_k1,
        )
        .unwrap();
        syn::parse_file(&rewritten_k1).unwrap();
        assert!(
            rewritten_k1.contains("::content_identity_core::check_prefixed(\"blake3:\", s)"),
            "unexpected K=1 leading-param rewrite:\n{rewritten_k1}"
        );
    }

    #[test]
    fn const_arg_dep_delegation_rejects_mismatched_types_and_inconsistent_bindings() {
        let dep_repo = "dep:cargo:content-identity-core@0.1.0";
        let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\ncontent-identity-core = \"0.1.0\"\n";
        let ug = build_unit_graph_json("app", "content-identity-core", "0.1.0", None, true);

        // 1. Type mismatch: `const LEN: u32 = 64` vs dep taking `len: usize`.
        let fp_bad_ty = concat!(
            "const LEN: u32 = 64;\n",
            "pub fn check_len(n: u32) -> bool {\n",
            "    let mut acc = n;\n",
            "    acc = acc.wrapping_add(1);\n",
            "    acc == LEN\n",
            "}\n",
        );
        let dep_usize = concat!(
            "pub fn check_len_dep(n: u32, len: usize) -> bool {\n",
            "    let mut acc = n;\n",
            "    acc = acc.wrapping_add(1);\n",
            "    acc == len\n",
            "}\n",
        );
        let (plan_ty, _) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", fp_bad_ty)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "content-identity-core",
            dep_files: &[("src/lib.rs", dep_usize)],
            ug: &ug,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(plan_ty.actions.is_empty(), "{:#?}", plan_ty.actions);

        // 2. Inconsistent literal uses: dep uses `prefix` twice, fp uses `"a:"` and `"b:"`.
        let fp_inconsistent = concat!(
            "pub fn check_both(s: &str) -> bool {\n",
            "    let a = s.strip_prefix(\"a:\").is_some();\n",
            "    let b = s.strip_suffix(\"b:\").is_some();\n",
            "    a && b && s.len() > 2\n",
            "}\n",
        );
        let dep_consistent = concat!(
            "pub fn check_same(s: &str, tag: &str) -> bool {\n",
            "    let a = s.strip_prefix(tag).is_some();\n",
            "    let b = s.strip_suffix(tag).is_some();\n",
            "    a && b && s.len() > 2\n",
            "}\n",
        );
        let (plan_inc, _) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", fp_inconsistent)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "content-identity-core",
            dep_files: &[("src/lib.rs", dep_consistent)],
            ug: &ug,
            policy: DepDelegationPolicy::Enabled,
        });
        assert!(plan_inc.actions.is_empty(), "{:#?}", plan_inc.actions);
    }

    #[test]
    fn const_arg_dep_delegation_rejects_untyped_ints_const_type_mismatch_and_mut_extra_param() {
        let dep_repo = "dep:cargo:content-identity-core@0.1.0";
        let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\ncontent-identity-core = \"0.1.0\"\n";
        let ug = build_unit_graph_json("app", "content-identity-core", "0.1.0", None, true);

        let cases = [
            (
                "non-extra inlined int const type mismatch u8 vs u16",
                concat!(
                    "const A: u8 = 1;\n",
                    "pub fn f(s: &str) -> u32 {\n",
                    "    if s.strip_prefix(\"x:\").is_some() {\n",
                    "        (!A) as u32\n",
                    "    } else {\n",
                    "        0\n",
                    "    }\n",
                    "}\n",
                ),
                concat!(
                    "const B: u16 = 1;\n",
                    "pub fn g(s: &str, prefix: &str) -> u32 {\n",
                    "    if s.strip_prefix(prefix).is_some() {\n",
                    "        (!B) as u32\n",
                    "    } else {\n",
                    "        0\n",
                    "    }\n",
                    "}\n",
                ),
            ),
            (
                "non-extra inlined int const u8 vs untyped literal 1",
                concat!(
                    "const A: u8 = 1;\n",
                    "pub fn f(s: &str) -> u32 {\n",
                    "    if s.strip_prefix(\"x:\").is_some() {\n",
                    "        (!A) as u32\n",
                    "    } else {\n",
                    "        0\n",
                    "    }\n",
                    "}\n",
                ),
                concat!(
                    "pub fn g(s: &str, prefix: &str) -> u32 {\n",
                    "    if s.strip_prefix(prefix).is_some() {\n",
                    "        (!1) as u32\n",
                    "    } else {\n",
                    "        0\n",
                    "    }\n",
                    "}\n",
                ),
            ),
            (
                "untyped int literal in shift + cast bound to u8 extra param",
                concat!(
                    "pub fn f(shift: u32) -> u32 {\n",
                    "    let s = shift.min(7);\n",
                    "    let shifted = (1 << s) as u32;\n",
                    "    shifted.wrapping_add(s)\n",
                    "}\n",
                ),
                concat!(
                    "pub fn dep(shift: u32, base: u8) -> u32 {\n",
                    "    let s = shift.min(7);\n",
                    "    let shifted = (base << s) as u32;\n",
                    "    shifted.wrapping_add(s)\n",
                    "}\n",
                ),
            ),
            (
                "untyped int literal behind &1 (size_of_val) bound to u8 extra param",
                concat!(
                    "pub fn f(a: usize) -> usize {\n",
                    "    let sz = std::mem::size_of_val(&1);\n",
                    "    a.wrapping_add(sz).wrapping_add(1)\n",
                    "}\n",
                ),
                concat!(
                    "pub fn dep(a: usize, v: u8) -> usize {\n",
                    "    let sz = std::mem::size_of_val(&v);\n",
                    "    a.wrapping_add(sz).wrapping_add(1)\n",
                    "}\n",
                ),
            ),
            (
                "untyped int literal in unary ! + cast bound to u8 extra param",
                concat!(
                    "pub fn f(a: u32) -> u32 {\n",
                    "    let inv = (!1) as u32;\n",
                    "    a.wrapping_add(inv).wrapping_add(1)\n",
                    "}\n",
                ),
                concat!(
                    "pub fn dep(a: u32, v: u8) -> u32 {\n",
                    "    let inv = (!v) as u32;\n",
                    "    a.wrapping_add(inv).wrapping_add(1)\n",
                    "}\n",
                ),
            ),
            (
                "untyped int literal in untyped let bound to u8 extra param",
                concat!(
                    "pub fn f(a: u32) -> u32 {\n",
                    "    let x = 1;\n",
                    "    let y = x.wrapping_add(100) as u32;\n",
                    "    a.wrapping_add(y)\n",
                    "}\n",
                ),
                concat!(
                    "pub fn dep(a: u32, v: u8) -> u32 {\n",
                    "    let x = v;\n",
                    "    let y = x.wrapping_add(100) as u32;\n",
                    "    a.wrapping_add(y)\n",
                    "}\n",
                ),
            ),
            (
                "mut extra parameter in dep diverges from repeated literal temporaries",
                concat!(
                    "pub fn f(a: usize) -> usize {\n",
                    "    let prev = std::mem::replace(&mut 5usize, 0);\n",
                    "    a.wrapping_add(prev).wrapping_add(5usize)\n",
                    "}\n",
                ),
                concat!(
                    "pub fn dep(a: usize, mut n: usize) -> usize {\n",
                    "    let prev = std::mem::replace(&mut n, 0);\n",
                    "    a.wrapping_add(prev).wrapping_add(n)\n",
                    "}\n",
                ),
            ),
        ];

        for (label, fp_src, dep_src) in cases {
            let (plan, _) = run_dep_plan(&DepPlanInput {
                fp_files: &[("src/lib.rs", fp_src)],
                fp_manifest: Some(manifest),
                dep_repo,
                dep_role: SourceRole::DirectDependency,
                dep_pkg: "content-identity-core",
                dep_files: &[("src/lib.rs", dep_src)],
                ug: &ug,
                policy: DepDelegationPolicy::Enabled,
            });
            assert!(
                plan.actions.is_empty(),
                "case `{label}` unexpectedly delegated: {:#?}",
                plan.actions
            );
        }

        // Positive control: untyped `64` in `.len() == 64` STILL binds to `len: usize`.
        let fp_len_lit = concat!(
            "pub fn is_blake3_ref(s: &str) -> bool {\n",
            "    s.strip_prefix(\"blake3:\").is_some_and(|hex| {\n",
            "        hex.len() == 64\n",
            "            && hex.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))\n",
            "    })\n",
            "}\n",
        );
        let dep_len = concat!(
            "pub fn is_prefixed_lower_hex(input: &str, prefix: &str, len: usize) -> bool {\n",
            "    input.strip_prefix(prefix).is_some_and(|h| {\n",
            "        h.len() == len\n",
            "            && h.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))\n",
            "    })\n",
            "}\n",
        );
        let (plan_ok, _) = run_dep_plan(&DepPlanInput {
            fp_files: &[("src/lib.rs", fp_len_lit)],
            fp_manifest: Some(manifest),
            dep_repo,
            dep_role: SourceRole::DirectDependency,
            dep_pkg: "content-identity-core",
            dep_files: &[("src/lib.rs", dep_len)],
            ug: &ug,
            policy: DepDelegationPolicy::Enabled,
        });
        assert_eq!(plan_ok.actions.len(), 1, "{:#?}", plan_ok.manual_plans);
    }

    #[test]
    fn partial_local_const_inlining_does_not_bypass_body_portability() {
        let dep_repo = "dep:cargo:content-identity-core@0.1.0";
        let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\ncontent-identity-core = \"0.1.0\"\n";
        let ug = build_unit_graph_json("app", "content-identity-core", "0.1.0", None, true);

        let cases = [
            (
                "method receiver on partially inlined const",
                concat!(
                    "const X: u8 = 1;\n",
                    "pub fn f(n: u32) -> u32 {\n",
                    "    let a = X;\n",
                    "    let b = X.wrapping_add(255) as u32;\n",
                    "    n.wrapping_add(a as u32).wrapping_add(b)\n",
                    "}\n",
                ),
                concat!(
                    "const X: u32 = 1;\n",
                    "pub fn g(n: u32) -> u32 {\n",
                    "    let a = X;\n",
                    "    let b = X.wrapping_add(255) as u32;\n",
                    "    n.wrapping_add(a as u32).wrapping_add(b)\n",
                    "}\n",
                ),
            ),
            (
                "reference &X on partially inlined const",
                concat!(
                    "const X: u8 = 1;\n",
                    "pub fn f(n: usize) -> usize {\n",
                    "    let a = X;\n",
                    "    let sz = std::mem::size_of_val(&X);\n",
                    "    n.wrapping_add(a as usize).wrapping_add(sz)\n",
                    "}\n",
                ),
                concat!(
                    "const X: u32 = 1;\n",
                    "pub fn g(n: usize) -> usize {\n",
                    "    let a = X;\n",
                    "    let sz = std::mem::size_of_val(&X);\n",
                    "    n.wrapping_add(a as usize).wrapping_add(sz)\n",
                    "}\n",
                ),
            ),
            (
                "format capture {X} on partially inlined const",
                concat!(
                    "const X: u8 = 1;\n",
                    "pub fn f(s: &str) -> String {\n",
                    "    let a = X as u32;\n",
                    "    let mut out = format!(\"{s}:{X}:{a}\");\n",
                    "    out.push('!');\n",
                    "    out\n",
                    "}\n",
                ),
                concat!(
                    "const X: u8 = 2;\n",
                    "pub fn g(s: &str) -> String {\n",
                    "    let a = X as u32;\n",
                    "    let mut out = format!(\"{s}:{X}:{a}\");\n",
                    "    out.push('!');\n",
                    "    out\n",
                    "}\n",
                ),
            ),
            (
                "array length [u8; X] on partially inlined const",
                concat!(
                    "const X: usize = 4;\n",
                    "pub fn f(v: u8) -> usize {\n",
                    "    let _a = X;\n",
                    "    let buf: [u8; X] = [v; 4];\n",
                    "    buf.len().wrapping_add(1)\n",
                    "}\n",
                ),
                concat!(
                    "const X: usize = 4;\n",
                    "pub fn g(v: u8) -> usize {\n",
                    "    let _a = X;\n",
                    "    let buf: [u8; X] = [v; 4];\n",
                    "    buf.len().wrapping_add(1)\n",
                    "}\n",
                ),
            ),
        ];

        for (label, fp_src, dep_src) in cases {
            let (plan, _) = run_dep_plan(&DepPlanInput {
                fp_files: &[("src/lib.rs", fp_src)],
                fp_manifest: Some(manifest),
                dep_repo,
                dep_role: SourceRole::DirectDependency,
                dep_pkg: "content-identity-core",
                dep_files: &[("src/lib.rs", dep_src)],
                ug: &ug,
                policy: DepDelegationPolicy::Enabled,
            });
            assert!(
                plan.actions.is_empty(),
                "case `{label}` unexpectedly delegated: {:#?}",
                plan.actions
            );
        }
    }
}
