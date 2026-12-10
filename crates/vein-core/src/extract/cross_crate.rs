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

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use quote::ToTokens;
use syn::punctuated::Punctuated;
use syn::visit::Visit;

use super::anti_unify::AntiUnification;
use super::cluster_plan::{CallStyle, GroupMode, GroupTarget, HelperVis};
use super::edits::{
    FlattenedUse, FlattenedUseKind, apply_file_edits, collect_needed_uses, dependencies_header_end,
    line_col_to_byte_offset,
};
use super::equivalence::free_identifiers;
use super::planner::{FnSite, Planner, split_crate_src_prefix};
use super::resolve::{BodyNeeds, FileImportEnv};
use super::{
    CreateSharedCratePolicy, CrossCrateExtraction, ExtractionActionKind, FileEdit, FileEditKind,
    SourceKey,
};
use crate::index::CodeUnitRef;
use crate::macro_ast::{FormatMacroArg, ParsedMacroBody, parse_known_macro};
use crate::unit_graph::UnitNode;
use crate::workspace::{SharedCrateRecommendation, WorkspaceCrate, WorkspaceGraph};

/// Module the cross-crate helper is extracted into when `extract_to` names none.
const DEFAULT_MODULE: &str = "vein_shared";

/// Crates every target crate can name without a `Cargo.toml` dependency.
const STD_ROOTS: &[&str] = &["std", "core", "alloc"];

/// Unimported names guaranteed to resolve identically in every (`std`, Rust 2021+) crate:
/// primitive types and the Rust 2021 prelude.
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

/// Unimported names available in the `#![no_std]` (`core`) prelude (excluding `alloc`
/// types `Vec`, `String`, `Box`, `ToString`, `ToOwned`).
const CORE_PRELUDE_NAMES: &[&str] = &[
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
    "Copy",
    "Clone",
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

/// Prelude names introduced in Rust 2021 (not in the Rust 2018 prelude).
const EDITION_2021_PRELUDE_NAMES: &[&str] = &["TryFrom", "TryInto", "FromIterator"];

/// `std` prelude names that require `alloc` and are NOT in the `#![no_std]` prelude.
const ALLOC_PRELUDE_NAMES: &[&str] = &["Vec", "String", "Box", "ToString", "ToOwned"];

/// `std::` modules safely re-exported identically by `core::` (explicitly excluding `ffi`,
/// whose `OsStr`/`OsString`/`CString` do not exist in `core::ffi`, and `error` for MSRV).
const CORE_REEXPORTED_STD_MODULES: &[&str] = &[
    "array",
    "ascii",
    "cell",
    "char",
    "cmp",
    "convert",
    "default",
    "fmt",
    "hash",
    "hint",
    "iter",
    "marker",
    "mem",
    "num",
    "ops",
    "option",
    "pin",
    "primitive",
    "ptr",
    "result",
    "slice",
    "str",
    "task",
];

/// `std::` modules that exist in `core::` but also expose `std`/`alloc`-only items;
/// bare module imports (`use std::<mod>;`) and `std`/`alloc`-only items in these modules
/// must not be rewritten to `core::`.
const MIXED_CORE_STD_MODULES: &[&str] = &["fmt", "hash", "slice", "str", "task"];

/// Pure macros available directly in `core` without `std` or `alloc`.
const CORE_SAFE_MACROS: &[&str] = &[
    "write",
    "writeln",
    "assert",
    "assert_eq",
    "assert_ne",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
    "matches",
    "todo",
    "unimplemented",
    "unreachable",
    "panic",
];

/// Slice/`str` inherent methods that live in `alloc` and are unavailable in `#![no_std]`
/// without `extern crate alloc;`.
const ALLOC_ONLY_SLICE_STR_METHODS: &[&str] = &[
    "sort",
    "sort_by",
    "sort_by_key",
    "sort_by_cached_key",
    "replace",
    "replacen",
    "repeat",
    "to_vec",
    "to_lowercase",
    "to_uppercase",
    "to_ascii_lowercase",
    "to_ascii_uppercase",
    "join",
    "concat",
];

/// `f32`/`f64` math methods that exist only in `std` and are unavailable in `#![no_std]`
/// even when `extern crate alloc;` is present.
const STD_ONLY_FLOAT_METHODS: &[&str] = &[
    "sqrt",
    "cbrt",
    "floor",
    "ceil",
    "round",
    "round_ties_even",
    "trunc",
    "fract",
    "powi",
    "powf",
    "exp",
    "exp2",
    "exp_m1",
    "ln",
    "ln_1p",
    "log",
    "log2",
    "log10",
    "sin",
    "cos",
    "tan",
    "sin_cos",
    "asin",
    "acos",
    "atan",
    "atan2",
    "sinh",
    "cosh",
    "tanh",
    "asinh",
    "acosh",
    "atanh",
    "hypot",
    "mul_add",
];

/// Extern-crate names a workspace crate can never be referred to by.
pub(super) const RESERVED_CRATE_IDENTS: &[&str] = &[
    "std",
    "core",
    "alloc",
    "proc_macro",
    "test",
    "crate",
    "self",
    "super",
];

/// Standard-library environment of a cross-crate extraction target crate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum TargetStdEnv {
    /// Normal `std` crate (no `#![no_std]` or `#![cfg_attr(..., no_std)]`).
    Std { edition_year: u32 },
    /// `#![no_std]` or `#![cfg_attr(..., no_std)]` crate.
    /// `has_alloc` is `true` iff `src/lib.rs` unconditionally declares `extern crate alloc;`.
    NoStd { has_alloc: bool, edition_year: u32 },
}

/// Inputs for validating crate-independence and `#![no_std]` compatibility of a helper.
pub(super) struct CrateCheckCtx<'a> {
    pub(super) src: &'a str,
    pub(super) func: &'a syn::ItemFn,
    pub(super) uses: &'a [FlattenedUse],
    pub(super) free_idents: &'a BTreeSet<String>,
    pub(super) env: &'a FileImportEnv,
    pub(super) allowed_external_roots: &'a BTreeSet<String>,
    pub(super) std_env: TargetStdEnv,
}

/// Result of validating crate-independence and `#![no_std]` compatibility.
#[derive(Debug, Default)]
pub(super) struct CrateIndependenceResult {
    /// Non-overlapping `(start_byte, end_byte, replacement)` edits inside the canonical
    /// function's source (AST-verified `std` -> `core` path root rewrites).
    pub(super) fn_span_rewrites: Vec<(usize, usize, String)>,
    /// `FlattenedUse` items with `std::` rewritten to `core::` (and `env_key` normalized)
    /// when targeting `#![no_std]`.
    pub(super) rewritten_uses: Vec<FlattenedUse>,
}

/// Outcome of attempting to auto-extract a cross-crate pair.
pub(super) enum CrossCrateOutcome {
    /// Planned into an existing or newly synthesized shared crate.
    Planned,
    /// Cross-crate extraction into an existing crate is disabled by config.
    Disabled,
    /// Cross-crate extraction was attempted and rejected for safety/compatibility.
    Rejected(String),
}

/// Metadata for a newly synthesized workspace shared crate planned earlier in this run,
/// enabling subsequent seams in the same repository to reuse it cleanly.
#[derive(Debug, Clone)]
pub(super) struct PlannedSharedCrate {
    pub(super) crate_name: String,
    pub(super) target_root: String,
    pub(super) module: String,
    pub(super) base_cargo_toml_edit: FileEdit,
    pub(super) lib_rs_edit: FileEdit,
    pub(super) root_member_edit: Option<FileEdit>,
}

/// Resolved source kind of a dependency declared in a Cargo manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
enum ManifestDepSource {
    Registry {
        registry: Option<String>,
        version_req: String,
    },
    Git {
        url: String,
        branch: Option<String>,
        tag: Option<String>,
        rev: Option<String>,
    },
    Path {
        /// Repo-relative crate directory (`""` or ending in `/`).
        canonical_root: String,
    },
}

/// One unconditional normal `[dependencies]` entry resolved from a crate manifest
/// (including `[workspace.dependencies]` inheritance).
#[derive(Debug, Clone, PartialEq, Eq)]
struct ResolvedManifestDep {
    dep_key: String,
    extern_ident: String,
    package: String,
    from_workspace: bool,
    workspace_default_features: bool,
    features: BTreeSet<String>,
    default_features: bool,
    source_kind: ManifestDepSource,
}

/// One external dependency verified as compatible across both source crates.
#[derive(Debug, Clone)]
struct VerifiedExternalDep {
    dep_key: String,
    extern_ident: String,
    package: String,
    from_workspace: bool,
    workspace_default_features: bool,
    features: BTreeSet<String>,
    default_features: bool,
    source_kind: ManifestDepSource,
    /// Resolved features seen in `UnitGraph` across source crates (if available).
    unit_graph_features: BTreeSet<String>,
    /// Resolved version seen in `UnitGraph` across source crates (if available).
    unit_graph_version: Option<String>,
}

/// Cargo semver compatibility bucket: two version strings share a bucket iff Cargo
/// considers them semver-compatible (same major for `>= 1`, same minor for `0.x`, same
/// patch for `0.0.x`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SemverBucket {
    Major(u64),
    ZeroMinor(u64),
    ZeroZeroPatch(u64),
}

/// Prepared cross-crate extraction target plus optional newly synthesized crate metadata.
enum PreparedCrossCrate {
    Ready(Box<GroupTarget>, Option<Box<PlannedSharedCrate>>),
    Disabled,
    Rejected(String),
}

impl Planner<'_> {
    /// Extract the exact cross-crate pair `canonical`/`duplicate` into an existing shared
    /// crate or (when [`CreateSharedCratePolicy::Enabled`]) a newly synthesized crate.
    pub(super) fn plan_cross_crate_pair(
        &mut self,
        canonical: &CodeUnitRef,
        duplicate: &CodeUnitRef,
    ) -> CrossCrateOutcome {
        let (group_target, new_crate) = match self.prepare_cross_crate_pair(canonical, duplicate) {
            PreparedCrossCrate::Ready(target, new_crate) => (target, new_crate),
            PreparedCrossCrate::Disabled => return CrossCrateOutcome::Disabled,
            PreparedCrossCrate::Rejected(e) => return CrossCrateOutcome::Rejected(e),
        };
        match self.extract_group(
            &[canonical.clone(), duplicate.clone()],
            &group_target,
            GroupMode::Pair,
        ) {
            Ok(()) => {
                if let Some(planned) = new_crate {
                    self.created_crates
                        .entry((canonical.repo.clone(), planned.crate_name.clone()))
                        .or_insert(*planned);
                }
                CrossCrateOutcome::Planned
            }
            Err(e) => CrossCrateOutcome::Rejected(e),
        }
    }

    /// Extract a literal-parameterized cross-crate pair `canon`/`dup` into an existing
    /// shared crate or (when [`CreateSharedCratePolicy::Enabled`]) a newly synthesized crate.
    pub(super) fn plan_cross_crate_parameterized_pair(
        &mut self,
        canon: &FnSite<'_>,
        dup: &FnSite<'_>,
        au: &AntiUnification,
    ) -> CrossCrateOutcome {
        let (group_target, new_crate) = match self.prepare_cross_crate_pair(canon.unit, dup.unit) {
            PreparedCrossCrate::Ready(target, new_crate) => (target, new_crate),
            PreparedCrossCrate::Disabled => return CrossCrateOutcome::Disabled,
            PreparedCrossCrate::Rejected(e) => return CrossCrateOutcome::Rejected(e),
        };
        match self.extract_parameterized_to_target(canon, dup, au, &group_target) {
            Ok(()) => {
                if let Some(planned) = new_crate {
                    self.created_crates
                        .entry((canon.unit.repo.clone(), planned.crate_name.clone()))
                        .or_insert(*planned);
                }
                CrossCrateOutcome::Planned
            }
            Err(e) => CrossCrateOutcome::Rejected(e),
        }
    }

    fn prepare_cross_crate_pair(
        &self,
        canonical: &CodeUnitRef,
        duplicate: &CodeUnitRef,
    ) -> PreparedCrossCrate {
        let Some(graph) = self.workspace else {
            return PreparedCrossCrate::Rejected(
                "cross-crate extraction needs the workspace manifests".to_owned(),
            );
        };
        let repo = canonical.repo.as_str();
        let recommendation =
            match graph.recommend_shared_crate(repo, &canonical.path, &duplicate.path) {
                Some(rec) => rec,
                None => {
                    return PreparedCrossCrate::Rejected(
                        "the workspace graph does not map both files to two distinct crates"
                            .to_owned(),
                    );
                }
            };

        // If `WorkspaceGraph` recommended an existing crate that has no `src/lib.rs` (e.g.
        // implicit binary crates without an explicit `[[bin]]` table) AND neither source
        // crate has `src/lib.rs` AND `create_shared_crate == Enabled`, route to new-crate
        // synthesis.
        let effective_rec = match recommendation {
            SharedCrateRecommendation::SafeDependencyAddition {
                ref target_crate,
                ref target_root,
                ..
            } if self.config.create_shared_crate == CreateSharedCratePolicy::Enabled
                && !self.has_rust_lib_target(repo, target_crate, target_root)
                && self.both_consumers_lack_lib(graph, repo, canonical, duplicate) =>
            {
                SharedCrateRecommendation::NewSharedCrateNeeded {
                    suggested_name: format!("{repo}-shared"),
                    reason: format!(
                        "neither consumer crate has a linkable `src/lib.rs` target (recommended `{target_crate}` has no `src/lib.rs`)"
                    ),
                }
            }
            other => other,
        };

        match effective_rec {
            SharedCrateRecommendation::ExistingCommonDependency {
                target_crate,
                target_root,
            } => {
                if self.config.cross_crate != CrossCrateExtraction::Enabled {
                    return PreparedCrossCrate::Disabled;
                }
                match self.prepare_existing_target_pair(
                    graph,
                    canonical,
                    duplicate,
                    target_crate,
                    target_root,
                    BTreeSet::new(),
                ) {
                    Ok(target) => PreparedCrossCrate::Ready(Box::new(target), None),
                    Err(e) => PreparedCrossCrate::Rejected(e),
                }
            }
            SharedCrateRecommendation::SafeDependencyAddition {
                target_crate,
                target_root,
                crates_needing_dep,
            } => {
                if self.config.cross_crate != CrossCrateExtraction::Enabled {
                    return PreparedCrossCrate::Disabled;
                }
                match self.prepare_existing_target_pair(
                    graph,
                    canonical,
                    duplicate,
                    target_crate,
                    target_root,
                    crates_needing_dep.into_iter().collect(),
                ) {
                    Ok(target) => PreparedCrossCrate::Ready(Box::new(target), None),
                    Err(e) => PreparedCrossCrate::Rejected(e),
                }
            }
            SharedCrateRecommendation::NewSharedCrateNeeded {
                suggested_name,
                reason,
            } => {
                if self.config.create_shared_crate == CreateSharedCratePolicy::Enabled {
                    match self.prepare_new_shared_crate_pair(
                        graph,
                        canonical,
                        duplicate,
                        &suggested_name,
                    ) {
                        Ok((target, planned)) => {
                            PreparedCrossCrate::Ready(Box::new(target), Some(Box::new(planned)))
                        }
                        Err(e) => PreparedCrossCrate::Rejected(e),
                    }
                } else if self.config.cross_crate != CrossCrateExtraction::Enabled {
                    PreparedCrossCrate::Disabled
                } else {
                    PreparedCrossCrate::Rejected(format!(
                        "{reason}; create a shared crate such as `{suggested_name}` first"
                    ))
                }
            }
        }
    }

    fn has_rust_lib_target(&self, repo: &str, crate_name: &str, root_prefix: &str) -> bool {
        let lib_path = format!("{root_prefix}src/lib.rs");
        if !self.sources.contains_key(&(repo.to_owned(), lib_path)) {
            return false;
        }
        self.workspace
            .and_then(|g| g.get(repo, crate_name))
            .is_some_and(|krate| self.check_target_is_rust_lib(krate).is_ok())
    }

    fn both_consumers_lack_lib(
        &self,
        graph: &WorkspaceGraph,
        repo: &str,
        canonical: &CodeUnitRef,
        duplicate: &CodeUnitRef,
    ) -> bool {
        [canonical, duplicate].iter().all(|unit| {
            graph
                .crate_for_file(repo, &unit.path)
                .is_some_and(|k| !self.has_rust_lib_target(repo, &k.name, &k.root_prefix))
        })
    }

    /// Collect and verify all external crates referenced by the canonical/duplicate pair.
    fn collect_and_verify_pair_external_deps(
        &self,
        graph: &WorkspaceGraph,
        canonical: &CodeUnitRef,
        duplicate: &CodeUnitRef,
    ) -> Result<(Vec<VerifiedExternalDep>, BTreeSet<String>), String> {
        let repo = canonical.repo.as_str();
        let canon_crate = graph
            .crate_for_file(repo, &canonical.path)
            .ok_or_else(|| format!("no workspace crate owns `{}`", canonical.path))?;
        let dup_crate = graph
            .crate_for_file(repo, &duplicate.path)
            .ok_or_else(|| format!("no workspace crate owns `{}`", duplicate.path))?;
        let canon_site = self.site(canonical).ok_or_else(|| {
            format!(
                "`{}` in `{}` is unavailable or not a unique module-level function",
                canonical.symbol, canonical.path
            )
        })?;
        let dup_site = self.site(duplicate).ok_or_else(|| {
            format!(
                "`{}` in `{}` is unavailable or not a unique module-level function",
                duplicate.symbol, duplicate.path
            )
        })?;

        let mut free_idents = free_identifiers(canon_site.func, &canon_site.env.pattern_env());
        free_idents.extend(free_identifiers(dup_site.func, &dup_site.env.pattern_env()));
        let needs = BodyNeeds::for_fn(&free_idents, canon_site.func);
        let needed_uses =
            collect_needed_uses(canon_site.file, canon_site.func, needs.uses_methods)?;
        let external_roots = collect_referenced_external_crates(
            canon_site.func,
            &needed_uses,
            &free_idents,
            &canon_site.env,
        )?;
        if external_roots.is_empty() {
            return Ok((Vec::new(), BTreeSet::new()));
        }

        let verified = self.reconcile_external_deps(
            canon_crate,
            dup_crate,
            &canon_site,
            &dup_site,
            &external_roots,
        )?;
        Ok((verified, external_roots))
    }

    /// Prepare extraction into an existing workspace library crate.
    fn prepare_existing_target_pair(
        &self,
        graph: &WorkspaceGraph,
        canonical: &CodeUnitRef,
        duplicate: &CodeUnitRef,
        target_crate: String,
        target_root: String,
        mut needing: BTreeSet<String>,
    ) -> Result<GroupTarget, String> {
        let repo = canonical.repo.as_str();
        let target = graph
            .get(repo, &target_crate)
            .ok_or_else(|| format!("crate `{target_crate}` is missing from the workspace graph"))?;
        self.check_target_is_rust_lib(target)?;
        let target_edition_str = self.resolved_edition_2018_plus(target)?;
        let target_edition_year: u32 = target_edition_str.parse().unwrap_or(2018);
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
        let std_env = detect_target_std_env(&lib_file, target_edition_year);
        let target_ident = self.lib_ident(target)?;

        let (verified_ext_deps, allowed_external_roots) =
            self.collect_and_verify_pair_external_deps(graph, canonical, duplicate)?;
        let mut extra_edits =
            self.verify_or_add_target_external_deps(graph, target, &verified_ext_deps)?;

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
        Ok(GroupTarget {
            repo: repo.to_owned(),
            crate_prefix: target_root.clone(),
            path: format!("{target_root}src/{module}.rs"),
            segments: vec![module],
            vis: HelperVis::Pub,
            calls: CallStyle::CrossCrate {
                target_prefix: target_root,
                dep_idents,
                allowed_external_roots,
                std_env,
            },
            kind: ExtractionActionKind::CrossCrateExtract,
            extra_edits,
        })
    }

    /// Prepare scaffolding a new workspace shared library crate under `crates/<name>/`.
    fn prepare_new_shared_crate_pair(
        &self,
        graph: &WorkspaceGraph,
        canonical: &CodeUnitRef,
        duplicate: &CodeUnitRef,
        suggested_name: &str,
    ) -> Result<(GroupTarget, PlannedSharedCrate), String> {
        let repo = canonical.repo.as_str();
        let root_manifest_src = self
            .manifests
            .get(&(repo.to_owned(), "Cargo.toml".to_owned()))
            .ok_or_else(|| {
                format!(
                    "creating a shared crate in `{repo}` requires a workspace root `Cargo.toml`"
                )
            })?;
        let root_table: toml::Table = root_manifest_src
            .parse()
            .map_err(|e| format!("root `Cargo.toml` is not valid TOML: {e}"))?;
        let workspace_table = root_table
            .get("workspace")
            .and_then(toml::Value::as_table)
            .ok_or_else(|| {
                format!(
                    "root `Cargo.toml` in `{repo}` is not a Cargo `[workspace]`; cannot scaffold a new workspace crate"
                )
            })?;

        let canon_site = self.site(canonical).ok_or_else(|| {
            format!(
                "`{}` in `{}` is unavailable or not a unique module-level function",
                canonical.symbol, canonical.path
            )
        })?;
        if workspace_forbids_unsafe(workspace_table) && fn_contains_unsafe(canon_site.func) {
            return Err(format!(
                "workspace lints forbid/deny `unsafe_code`, refusing to extract unsafe function `{}` into a new shared crate",
                canon_site.func.sig.ident
            ));
        }

        let (verified_ext_deps, allowed_external_roots) =
            self.collect_and_verify_pair_external_deps(graph, canonical, duplicate)?;

        let crate_name = sanitize_crate_name(suggested_name);
        let crate_ident = crate_name.replace('-', "_");
        if RESERVED_CRATE_IDENTS.contains(&crate_ident.as_str()) {
            return Err(format!(
                "synthesized crate `{crate_name}` maps to reserved Rust crate identifier `{crate_ident}`"
            ));
        }
        let member_dir = format!("crates/{crate_name}");
        let target_root = format!("{member_dir}/");
        let module = self.cross_crate_module();

        // Check consumers first: both must be edition >= 2018, under `<root_prefix>src/`,
        // and not already declare a conflicting dependency named `crate_name`.
        let mut consumer_crates = Vec::new();
        let mut dep_idents = BTreeMap::new();
        let mut fallback_edition = None;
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
            let edition = self.resolved_edition_2018_plus(krate)?;
            if fallback_edition.is_none() {
                fallback_edition = Some(edition);
            }
            if self.direct_dependency_key(krate, &crate_name)?.is_some() {
                return Err(format!(
                    "`{}` already declares a `{crate_name}` dependency",
                    krate.manifest_path
                ));
            }
            dep_idents.insert(prefix.to_owned(), crate_ident.clone());
            consumer_crates.push(krate);
        }

        let ws_pkg = workspace_table
            .get("package")
            .and_then(toml::Value::as_table);
        let new_crate_edition_year: u32 = ws_pkg
            .and_then(|p| p.get("edition"))
            .and_then(toml::Value::as_str)
            .or(fallback_edition.as_deref())
            .and_then(|s| s.parse().ok())
            .unwrap_or(2021);

        let planned = if let Some(existing) = self
            .created_crates
            .get(&(repo.to_owned(), crate_name.clone()))
            .cloned()
        {
            existing
        } else {
            let exists_in_repo = self
                .manifests
                .keys()
                .chain(self.sources.keys())
                .any(|(r, p)| r == repo && (p == &member_dir || p.starts_with(&target_root)));
            if exists_in_repo {
                return Err(format!(
                    "target directory `{target_root}` already exists in `{repo}`; refusing to overwrite"
                ));
            }

            let version_line = if ws_pkg.is_some_and(|p| p.contains_key("version")) {
                "version.workspace = true".to_owned()
            } else {
                "version = \"0.1.0\"".to_owned()
            };
            let edition_line = if ws_pkg.is_some_and(|p| p.contains_key("edition")) {
                "edition.workspace = true".to_owned()
            } else {
                let ed = fallback_edition.as_deref().unwrap_or("2021");
                format!("edition = \"{ed}\"")
            };
            let base_cargo_toml =
                format!("[package]\nname = \"{crate_name}\"\n{version_line}\n{edition_line}\n");
            let cargo_toml_path = format!("{target_root}Cargo.toml");
            let base_cargo_toml_edit = FileEdit {
                repo: repo.to_owned(),
                path: cargo_toml_path.clone(),
                kind: FileEditKind::CreateFile,
                start_byte: 0,
                end_byte: 0,
                replacement: base_cargo_toml,
                description: format!(
                    "Create `{cargo_toml_path}` for new shared crate `{crate_name}`"
                ),
            };
            let lib_rs_path = format!("{target_root}src/lib.rs");
            let lib_rs_edit = FileEdit {
                repo: repo.to_owned(),
                path: lib_rs_path.clone(),
                kind: FileEditKind::CreateFile,
                start_byte: 0,
                end_byte: 0,
                replacement: format!("pub mod {module};\n"),
                description: format!("Create `{lib_rs_path}` exporting `pub mod {module};`"),
            };
            let root_member_edit =
                workspace_member_edit(repo, root_manifest_src, workspace_table, &member_dir)?;

            PlannedSharedCrate {
                crate_name: crate_name.clone(),
                target_root: target_root.clone(),
                module: module.clone(),
                base_cargo_toml_edit,
                lib_rs_edit,
                root_member_edit,
            }
        };

        let mut extra_edits = vec![
            planned.base_cargo_toml_edit.clone(),
            planned.lib_rs_edit.clone(),
        ];
        let new_cargo_path = format!("{}Cargo.toml", planned.target_root);
        for dep in &verified_ext_deps {
            let entry = render_dependency_entry(dep, &planned.target_root)?;
            extra_edits.push(FileEdit {
                repo: repo.to_owned(),
                path: new_cargo_path.clone(),
                kind: FileEditKind::EnsureDependency,
                start_byte: 0,
                end_byte: 0,
                replacement: entry,
                description: format!("Add `{}` dependency to `{new_cargo_path}`", dep.dep_key),
            });
        }
        if let Some(root_edit) = &planned.root_member_edit {
            extra_edits.push(root_edit.clone());
        }
        let mut seen_consumers = BTreeSet::new();
        for krate in consumer_crates {
            if !seen_consumers.insert(krate.manifest_path.clone()) {
                continue;
            }
            let manifest = self
                .manifests
                .get(&(repo.to_owned(), krate.manifest_path.clone()))
                .ok_or_else(|| format!("`{}` was not provided", krate.manifest_path))?;
            extra_edits.push(dependency_edit(
                repo,
                &krate.manifest_path,
                manifest,
                &planned.crate_name,
                &relative_dir(&krate.root_prefix, &planned.target_root),
            )?);
        }

        let group_target = GroupTarget {
            repo: repo.to_owned(),
            crate_prefix: planned.target_root.clone(),
            path: format!("{}src/{}.rs", planned.target_root, planned.module),
            segments: vec![planned.module.clone()],
            vis: HelperVis::Pub,
            calls: CallStyle::CrossCrate {
                target_prefix: planned.target_root.clone(),
                dep_idents,
                allowed_external_roots,
                std_env: TargetStdEnv::Std {
                    edition_year: new_crate_edition_year,
                },
            },
            kind: ExtractionActionKind::NewSharedCrateExtract,
            extra_edits,
        };
        Ok((group_target, planned))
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
        let _ = self.resolved_edition_2018_plus(krate)?;
        Ok(())
    }

    /// Resolve a crate's Rust edition (explicit or inherited via `edition.workspace = true`),
    /// verifying it is >= 2018.
    fn resolved_edition_2018_plus(&self, krate: &WorkspaceCrate) -> Result<String, String> {
        let text = self
            .manifests
            .get(&(krate.repo.clone(), krate.manifest_path.clone()))
            .ok_or_else(|| format!("`{}` was not provided", krate.manifest_path))?;
        check_edition_2018_for_manifest(
            self.manifests,
            &krate.repo,
            &krate.root_prefix,
            &krate.manifest_path,
            text,
        )
    }

    /// Find the nearest enclosing workspace manifest `(root_prefix, parsed_workspace_table)`.
    fn enclosing_workspace_table(
        &self,
        repo: &str,
        root_prefix: &str,
    ) -> Result<Option<(String, toml::Table)>, String> {
        find_enclosing_workspace_table(self.manifests, repo, root_prefix)
    }

    /// Resolve an unconditional normal `[dependencies]` entry in `krate` matching
    /// Rust crate identifier `extern_ident` (including `package = "..."` renames and
    /// `[workspace.dependencies]` inheritance).
    fn resolve_manifest_external_dep(
        &self,
        krate: &WorkspaceCrate,
        extern_ident: &str,
    ) -> Result<ResolvedManifestDep, String> {
        let manifest = self.parsed_manifest(krate)?;
        let found = manifest
            .get("dependencies")
            .and_then(toml::Value::as_table)
            .and_then(|deps| {
                deps.iter()
                    .find(|(key, _)| key.replace('-', "_") == extern_ident)
                    .map(|(key, spec)| (key.clone(), spec))
            });
        let Some((dep_key, spec)) = found else {
            return Err(format!(
                "crate `{}` references `::{extern_ident}::...` but does not declare `{extern_ident}` as an unconditional normal dependency in `{}`",
                krate.name, krate.manifest_path
            ));
        };
        if spec.get("optional").and_then(toml::Value::as_bool) == Some(true) {
            return Err(format!(
                "`{}` declares `{dep_key}` as an optional dependency (`optional = true`), so `{extern_ident}` is not unconditionally available",
                krate.manifest_path
            ));
        }

        let local_features = extract_toml_features(spec);
        let local_default_features = spec
            .get("default-features")
            .or_else(|| spec.get("default_features"))
            .and_then(toml::Value::as_bool);

        let is_workspace = spec.get("workspace").and_then(toml::Value::as_bool) == Some(true);
        if is_workspace {
            let Some((ws_prefix, ws_table)) =
                self.enclosing_workspace_table(&krate.repo, &krate.root_prefix)?
            else {
                return Err(format!(
                    "`{}` inherits `{dep_key}.workspace = true` but no enclosing `[workspace]` manifest was found",
                    krate.manifest_path
                ));
            };
            let ws_spec = ws_table
                .get("dependencies")
                .and_then(toml::Value::as_table)
                .and_then(|deps| deps.get(&dep_key))
                .ok_or_else(|| {
                    format!(
                        "`{}` inherits `{dep_key}.workspace = true` which is missing from `[workspace.dependencies]`",
                        krate.manifest_path
                    )
                })?;
            let mut features = extract_toml_features(ws_spec);
            features.extend(local_features);
            let ws_default = ws_spec
                .get("default-features")
                .or_else(|| ws_spec.get("default_features"))
                .and_then(toml::Value::as_bool)
                .unwrap_or(true);
            // In Cargo, a workspace member cannot disable `default-features = true` set on
            // `[workspace.dependencies]`, while `default-features = true` on the member
            // re-enables defaults when the workspace set `default-features = false`.
            let default_features = ws_default || local_default_features.unwrap_or(false);
            let package = ws_spec
                .get("package")
                .and_then(toml::Value::as_str)
                .unwrap_or(&dep_key)
                .to_owned();
            let source_kind =
                parse_manifest_dep_source(ws_spec, &ws_prefix, &krate.manifest_path, &dep_key)?;
            return Ok(ResolvedManifestDep {
                dep_key,
                extern_ident: extern_ident.to_owned(),
                package,
                from_workspace: true,
                workspace_default_features: ws_default,
                features,
                default_features,
                source_kind,
            });
        }

        let package = spec
            .get("package")
            .and_then(toml::Value::as_str)
            .unwrap_or(&dep_key)
            .to_owned();
        let source_kind =
            parse_manifest_dep_source(spec, &krate.root_prefix, &krate.manifest_path, &dep_key)?;
        Ok(ResolvedManifestDep {
            dep_key,
            extern_ident: extern_ident.to_owned(),
            package,
            from_workspace: false,
            workspace_default_features: false,
            features: local_features,
            default_features: local_default_features.unwrap_or(true),
            source_kind,
        })
    }

    /// Look up the resolved [`UnitNode`] that `krate` directly imports under `extern_ident`
    /// in `self.unit_graph`, if available.
    fn unit_graph_dep_node(&self, krate: &WorkspaceCrate, extern_ident: &str) -> Option<&UnitNode> {
        let ug = self.unit_graph?;
        let source_node = ug
            .get(&crate::unit_graph::UnitId {
                repo: krate.repo.clone(),
                unit: krate.name.clone(),
            })
            .or_else(|| ug.unit_for_file(&krate.repo, &format!("{}src/lib.rs", krate.root_prefix)))
            .or_else(|| {
                ug.unit_for_file(&krate.repo, &format!("{}src/main.rs", krate.root_prefix))
            })?;
        let edge = source_node.direct_deps.iter().find(|e| {
            e.extern_crate_name.as_deref() == Some(extern_ident)
                || e.dep_key.replace('-', "_") == extern_ident
        })?;
        ug.get(&edge.target)
    }

    /// Verify every external crate in `external_roots` is unconditionally declared with
    /// compatible package name, source, semver major version, and features in both source
    /// crates.
    fn reconcile_external_deps(
        &self,
        canon_crate: &WorkspaceCrate,
        dup_crate: &WorkspaceCrate,
        canon_site: &FnSite<'_>,
        dup_site: &FnSite<'_>,
        external_roots: &BTreeSet<String>,
    ) -> Result<Vec<VerifiedExternalDep>, String> {
        let _ = (canon_site, dup_site);
        let mut verified = Vec::new();
        for ident in external_roots {
            let dep_a = self.resolve_manifest_external_dep(canon_crate, ident)?;
            let dep_b = self.resolve_manifest_external_dep(dup_crate, ident)?;
            if dep_a.package != dep_b.package {
                return Err(format!(
                    "external crate `{ident}` maps to different packages (`{}` in `{}` vs `{}` in `{}`)",
                    dep_a.package, canon_crate.name, dep_b.package, dup_crate.name
                ));
            }
            let merged_source = merge_dep_sources(
                ident,
                &canon_crate.name,
                &dep_a.source_kind,
                &dup_crate.name,
                &dep_b.source_kind,
            )?;

            // Check UnitGraph resolved versions and collect resolved features when available.
            let mut unit_graph_features = BTreeSet::new();
            let mut unit_graph_version = None;
            if let (Some(node_a), Some(node_b)) = (
                self.unit_graph_dep_node(canon_crate, ident),
                self.unit_graph_dep_node(dup_crate, ident),
            ) {
                if let (Some(va), Some(vb)) = (&node_a.version, &node_b.version)
                    && !semver_compatible(va, vb)
                {
                    return Err(format!(
                        "external crate `{ident}` resolves to incompatible versions `{va}` in `{}` vs `{vb}` in `{}`",
                        canon_crate.name, dup_crate.name
                    ));
                }
                unit_graph_version = node_a.version.clone().or_else(|| node_b.version.clone());
                unit_graph_features.extend(node_a.features.iter().cloned());
                unit_graph_features.extend(node_b.features.iter().cloned());
            }

            let mut features = dep_a.features;
            features.extend(dep_b.features);
            let default_features = dep_a.default_features || dep_b.default_features;
            let from_workspace = dep_a.from_workspace && dep_b.from_workspace;
            let workspace_default_features = from_workspace
                && dep_a.workspace_default_features
                && dep_b.workspace_default_features;

            verified.push(VerifiedExternalDep {
                dep_key: dep_a.dep_key,
                extern_ident: ident.clone(),
                package: dep_a.package,
                from_workspace,
                workspace_default_features,
                features,
                default_features,
                source_kind: merged_source,
                unit_graph_features,
                unit_graph_version,
            });
        }
        Ok(verified)
    }

    /// For an existing `target` crate, verify each external dependency is already declared
    /// compatibly (including features and semver major) or safely addable without cycles.
    fn verify_or_add_target_external_deps(
        &self,
        graph: &WorkspaceGraph,
        target: &WorkspaceCrate,
        deps: &[VerifiedExternalDep],
    ) -> Result<Vec<FileEdit>, String> {
        let mut edits = Vec::new();
        for dep in deps {
            let manifest = self.parsed_manifest(target)?;
            let target_has_key = manifest
                .get("dependencies")
                .and_then(toml::Value::as_table)
                .is_some_and(|d| d.keys().any(|k| k.replace('-', "_") == dep.extern_ident));
            if target_has_key {
                let target_dep = self.resolve_manifest_external_dep(target, &dep.extern_ident)?;
                if target_dep.package != dep.package {
                    return Err(format!(
                        "target crate `{}` maps `{}` to package `{}` instead of `{}`",
                        target.name, dep.extern_ident, target_dep.package, dep.package
                    ));
                }
                let _ = merge_dep_sources(
                    &dep.extern_ident,
                    "source crates",
                    &dep.source_kind,
                    &target.name,
                    &target_dep.source_kind,
                )?;
                if dep.default_features && !target_dep.default_features {
                    return Err(format!(
                        "target crate `{}` disables default features on `{}`, which source crates enable",
                        target.name, dep.extern_ident
                    ));
                }
                let missing_manifest_features: Vec<&str> = dep
                    .features
                    .difference(&target_dep.features)
                    .map(String::as_str)
                    .collect();
                if !missing_manifest_features.is_empty() {
                    return Err(format!(
                        "target crate `{}` declares `{}` without required feature(s) `{}`",
                        target.name,
                        dep.extern_ident,
                        missing_manifest_features.join("`, `")
                    ));
                }
                if let Some(target_ug_node) = self.unit_graph_dep_node(target, &dep.extern_ident) {
                    if let (Some(src_v), Some(tgt_v)) =
                        (&dep.unit_graph_version, &target_ug_node.version)
                        && !semver_compatible(src_v, tgt_v)
                    {
                        return Err(format!(
                            "target crate `{}` resolves `{}` to incompatible version `{tgt_v}` (sources use `{src_v}`)",
                            target.name, dep.extern_ident
                        ));
                    }
                    let tgt_feats: BTreeSet<&str> =
                        target_ug_node.features.iter().map(String::as_str).collect();
                    let missing_ug: Vec<&str> = dep
                        .unit_graph_features
                        .iter()
                        .map(String::as_str)
                        .filter(|f| !tgt_feats.contains(*f))
                        .collect();
                    if !missing_ug.is_empty() {
                        return Err(format!(
                            "target crate `{}` resolves `{}` without required feature(s) `{}`",
                            target.name,
                            dep.extern_ident,
                            missing_ug.join("`, `")
                        ));
                    }
                }
                continue;
            }

            // Target does not yet declare this dependency: verify cycle safety for local path deps
            // and emit an `EnsureDependency` edit.
            if let ManifestDepSource::Path { .. } = &dep.source_kind
                && graph.would_create_cycle(&target.repo, &target.name, &dep.package)
            {
                return Err(format!(
                    "adding local dependency `{}` to `{}` would create a dependency cycle",
                    dep.package, target.name
                ));
            }
            if let Some(ug) = self.unit_graph {
                let target_id = crate::unit_graph::UnitId {
                    repo: target.repo.clone(),
                    unit: target.name.clone(),
                };
                let dep_id = crate::unit_graph::UnitId {
                    repo: target.repo.clone(),
                    unit: dep.package.clone(),
                };
                if ug.get(&dep_id).is_some() && ug.would_create_cycle(&target_id, &dep_id) {
                    return Err(format!(
                        "adding dependency `{}` to `{}` would create a unit-graph cycle",
                        dep.package, target.name
                    ));
                }
            }
            let target_src = self
                .manifests
                .get(&(target.repo.clone(), target.manifest_path.clone()))
                .ok_or_else(|| format!("`{}` was not provided", target.manifest_path))?;
            let entry = render_dependency_entry(dep, &target.root_prefix)?;
            edits.push(validated_dependency_edit(
                &target.repo,
                &target.manifest_path,
                target_src,
                &dep.dep_key,
                entry,
                format!(
                    "Add external dependency `{}` to `{}`",
                    dep.dep_key, target.manifest_path
                ),
            )?);
        }
        Ok(edits)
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

/// Find the nearest enclosing workspace manifest `(root_prefix, parsed_workspace_table)`.
fn find_enclosing_workspace_table(
    manifests: &BTreeMap<SourceKey, String>,
    repo: &str,
    root_prefix: &str,
) -> Result<Option<(String, toml::Table)>, String> {
    let mut dir = root_prefix.trim_end_matches('/');
    loop {
        let path = if dir.is_empty() {
            "Cargo.toml".to_owned()
        } else {
            format!("{dir}/Cargo.toml")
        };
        if let Some(text) = manifests.get(&(repo.to_owned(), path.clone())) {
            let table: toml::Table = text
                .parse()
                .map_err(|e| format!("`{path}` is not valid TOML: {e}"))?;
            if let Some(workspace) = table.get("workspace").and_then(toml::Value::as_table) {
                let ws_prefix = if dir.is_empty() {
                    String::new()
                } else {
                    format!("{dir}/")
                };
                return Ok(Some((ws_prefix, workspace.clone())));
            }
        }
        if dir.is_empty() {
            break;
        }
        dir = dir.rsplit_once('/').map_or("", |(parent, _)| parent);
    }
    Ok(None)
}

/// Resolve a crate's Rust edition from `manifest_src` (explicit or inherited via
/// `edition.workspace = true`), verifying it is >= 2018.
pub(super) fn check_edition_2018_for_manifest(
    manifests: &BTreeMap<SourceKey, String>,
    repo: &str,
    root_prefix: &str,
    manifest_path: &str,
    manifest_src: &str,
) -> Result<String, String> {
    let manifest: toml::Table = manifest_src
        .parse()
        .map_err(|e| format!("`{manifest_path}` is not valid TOML: {e}"))?;
    let edition = match manifest.get("package").and_then(|p| p.get("edition")) {
        Some(toml::Value::String(s)) => Some(s.clone()),
        Some(toml::Value::Table(t))
            if t.get("workspace").and_then(toml::Value::as_bool) == Some(true) =>
        {
            find_enclosing_workspace_table(manifests, repo, root_prefix)?.and_then(|(_, ws)| {
                ws.get("package")
                    .and_then(|p| p.get("edition"))
                    .and_then(toml::Value::as_str)
                    .map(str::to_owned)
            })
        }
        Some(_) => {
            return Err(format!(
                "`{manifest_path}` has an unrecognized `package.edition` entry"
            ));
        }
        None => None,
    };
    let Some(edition) = edition else {
        return Err(format!(
            "`{manifest_path}` does not specify `package.edition` >= 2018 (defaults to Rust 2015, where `::crate_name::...` is crate-relative)"
        ));
    };
    let year: u32 = edition
        .parse()
        .map_err(|_| format!("`{manifest_path}` has unrecognized Rust edition `{edition}`"))?;
    if year < 2018 {
        return Err(format!(
            "`{manifest_path}` uses Rust edition `{edition}` (< 2018), where `::crate_name::...` is crate-relative"
        ));
    }
    Ok(edition)
}

/// Detect whether a target crate's `src/lib.rs` is standard (`Std`) or `#![no_std]` /
/// `#![cfg_attr(..., no_std)]` (and whether it unconditionally declares `extern crate alloc;`).
fn detect_target_std_env(lib_file: &syn::File, edition_year: u32) -> TargetStdEnv {
    if !is_no_std_crate(lib_file) {
        return TargetStdEnv::Std { edition_year };
    }
    let has_alloc = lib_file.items.iter().any(|item| {
        matches!(
            item,
            syn::Item::ExternCrate(ec)
                if ec.ident == "alloc"
                    && ec.rename.is_none()
                    && !ec.attrs.iter().any(is_cfg_attr)
        )
    });
    TargetStdEnv::NoStd {
        has_alloc,
        edition_year,
    }
}

/// Whether `file` declares `#![no_std]` or `#![cfg_attr(..., no_std)]` (including nested
/// `cfg_attr`).
fn is_no_std_crate(file: &syn::File) -> bool {
    file.attrs.iter().any(attr_enables_no_std)
}

fn attr_enables_no_std(attr: &syn::Attribute) -> bool {
    meta_enables_no_std(&attr.meta)
}

fn meta_enables_no_std(meta: &syn::Meta) -> bool {
    if meta.path().is_ident("no_std") {
        return true;
    }
    if meta.path().is_ident("cfg_attr")
        && let syn::Meta::List(list) = meta
    {
        if let Ok(nested) =
            list.parse_args_with(Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated)
        {
            return nested.iter().skip(1).any(meta_enables_no_std);
        }
        // Conservative fallback if `cfg_attr` contains non-Meta syntax: reject if `no_std`
        // appears anywhere in the arguments.
        return token_stream_contains_ident(list.tokens.clone(), "no_std");
    }
    false
}

fn token_stream_contains_ident(stream: proc_macro2::TokenStream, needle: &str) -> bool {
    stream.into_iter().any(|tree| match tree {
        proc_macro2::TokenTree::Ident(id) => id == needle,
        proc_macro2::TokenTree::Group(g) => token_stream_contains_ident(g.stream(), needle),
        proc_macro2::TokenTree::Punct(_) | proc_macro2::TokenTree::Literal(_) => false,
    })
}

/// Whether `[workspace.lints.rust]` forbids or denies `unsafe_code`.
fn workspace_forbids_unsafe(workspace_table: &toml::Table) -> bool {
    let Some(val) = workspace_table
        .get("lints")
        .and_then(|l| l.get("rust"))
        .and_then(|r| r.get("unsafe_code"))
    else {
        return false;
    };
    let level = match val {
        toml::Value::String(s) => Some(s.as_str()),
        toml::Value::Table(t) => t.get("level").and_then(toml::Value::as_str),
        _ => None,
    };
    matches!(level, Some("forbid" | "deny"))
}

/// Whether `func` is `unsafe fn` or contains any `unsafe` block/item in its body.
fn fn_contains_unsafe(func: &syn::ItemFn) -> bool {
    if func.sig.unsafety.is_some() {
        return true;
    }
    #[derive(Default)]
    struct UnsafeFinder {
        found: bool,
    }
    impl<'ast> Visit<'ast> for UnsafeFinder {
        fn visit_expr_unsafe(&mut self, _: &'ast syn::ExprUnsafe) {
            self.found = true;
        }
        fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
            if node.sig.unsafety.is_some() {
                self.found = true;
            }
            syn::visit::visit_item_fn(self, node);
        }
        fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
            if node.unsafety.is_some() {
                self.found = true;
            }
            syn::visit::visit_item_trait(self, node);
        }
        fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
            if node.unsafety.is_some() {
                self.found = true;
            }
            syn::visit::visit_item_impl(self, node);
        }
    }
    let mut finder = UnsafeFinder::default();
    finder.visit_block(&func.block);
    finder.found
}

pub(super) fn is_cfg_attr(attr: &syn::Attribute) -> bool {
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

/// Token-level fallback for unparsed macro bodies: collect all leading-`::` crate roots
/// outside `STD_ROOTS`.
fn scan_leading_colon_tokens(stream: proc_macro2::TokenStream, out: &mut BTreeSet<String>) {
    let trees: Vec<proc_macro2::TokenTree> = stream.into_iter().collect();
    for (idx, tree) in trees.iter().enumerate() {
        match tree {
            proc_macro2::TokenTree::Group(g) => {
                scan_leading_colon_tokens(g.stream(), out);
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
                        out.insert(name);
                    }
                }
            }
            proc_macro2::TokenTree::Punct(_) | proc_macro2::TokenTree::Literal(_) => {}
        }
    }
}

/// AST scan over a candidate cross-crate helper's attributes, signature, and body for:
/// 1. `#[cfg(...)]` / `#[cfg_attr(...)]` attributes (source-crate feature gates do not port).
/// 2. Leading-`::` absolute paths (`::other_crate::...`) whose root is outside `STD_ROOTS`.
#[derive(Default)]
struct CrossCrateAstScan {
    cfg_attr: Option<String>,
    external_leading_roots: BTreeSet<String>,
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
        if node.leading_colon.is_some()
            && let Some(first) = node.segments.first()
        {
            let head = first.ident.to_string();
            if !STD_ROOTS.contains(&head.as_str()) {
                self.external_leading_roots.insert(head);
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
                scan_leading_colon_tokens(node.tokens.clone(), &mut self.external_leading_roots);
            }
        }
    }
}

/// Validate crate-portability invariants (no own-crate `crate::`/`self::`/`super::` paths,
/// no `#[cfg]`/`#[cfg_attr]` attributes, no unparseable imports) and return all external
/// crate root identifiers referenced by `func`, its `uses`, and its unimported `free_idents`.
fn collect_referenced_external_crates(
    func: &syn::ItemFn,
    uses: &[FlattenedUse],
    free_idents: &BTreeSet<String>,
    env: &FileImportEnv,
) -> Result<BTreeSet<String>, String> {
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

    let mut external_roots = BTreeSet::new();
    for root in scan.external_leading_roots {
        if RESERVED_CRATE_IDENTS.contains(&root.as_str()) {
            return Err(format!(
                "`{name}` references `::{root}::...`, which is not a portable external dependency"
            ));
        }
        external_roots.insert(root);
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
        let Some(head) = extract_use_head(&item_use.tree) else {
            return Err(format!(
                "`{name}` needs `{}`, which the shared crate may not be able to import",
                leaf.statement.trim()
            ));
        };
        if STD_ROOTS.contains(&head.as_str()) {
            continue;
        }
        if RESERVED_CRATE_IDENTS.contains(&head.as_str()) {
            return Err(format!(
                "`{name}` needs `{}`, which cannot be imported from another crate",
                leaf.statement.trim()
            ));
        }
        external_roots.insert(head);
    }

    for ident in free_idents {
        if env.imports.contains_key(ident)
            || STD_ROOTS.contains(&ident.as_str())
            || PRELUDE_NAMES.contains(&ident.as_str())
        {
            continue;
        }
        if env.local_items.contains(ident) || RESERVED_CRATE_IDENTS.contains(&ident.as_str()) {
            return Err(format!(
                "`{name}` uses `{ident}`, which is declared locally or reserved in its source crate"
            ));
        }
        external_roots.insert(ident.clone());
    }
    Ok(external_roots)
}

/// Normalize `std::<core_mod>::...` import/trait keys in `env` to `core::<core_mod>::...`
/// when targeting a `#![no_std]` crate so `TargetModuleState` deduplication composes cleanly
/// across extractions using `std::` and `core::`.
pub(super) fn normalize_env_for_std_env(
    env: &FileImportEnv,
    std_env: TargetStdEnv,
) -> Cow<'_, FileImportEnv> {
    let TargetStdEnv::NoStd { .. } = std_env else {
        return Cow::Borrowed(env);
    };
    let mut out = env.clone();
    for keys in out.imports.values_mut() {
        *keys = keys.iter().map(|k| rewrite_std_env_key(k)).collect();
    }
    out.trait_candidates = out
        .trait_candidates
        .iter()
        .map(|k| rewrite_std_env_key(k))
        .collect();
    out.globs = out.globs.iter().map(|k| rewrite_std_env_key(k)).collect();
    Cow::Owned(out)
}

fn rewrite_std_env_key(key: &str) -> String {
    let trimmed = key.trim_start();
    if trimmed.starts_with('#') {
        return key.to_owned();
    }
    let (leading, body) = match trimmed.strip_prefix("::") {
        Some(rest) => ("::", rest),
        None => ("", trimmed),
    };
    if let Some(after_std) = body.strip_prefix("std::") {
        let path_part = after_std.split_whitespace().next().unwrap_or("");
        let mut segs = path_part.split("::");
        let second = segs.next().unwrap_or("");
        let third = segs.next().filter(|s| !s.is_empty() && *s != "*");
        if is_core_reexported_std_path(second, third) {
            return format!("{leading}core::{after_std}");
        }
    }
    key.to_owned()
}

/// Prove the helper source `ctx.func` (with its `uses` and free names) means the same in
/// the target crate: no paths into its own crate, no `#[cfg]`/`#[cfg_attr]` gates, imports
/// and external crate references limited to `std`/`core`/`alloc` plus
/// `ctx.allowed_external_roots`, every other unimported free name in the target edition's
/// prelude, and full `#![no_std]` safety + AST-verified `std::` -> `core::` rewrites when
/// targeting a `#![no_std]` crate.
pub(super) fn check_crate_independent(
    ctx: &CrateCheckCtx<'_>,
) -> Result<CrateIndependenceResult, String> {
    let name = &ctx.func.sig.ident;
    let referenced =
        collect_referenced_external_crates(ctx.func, ctx.uses, ctx.free_idents, ctx.env)?;
    for root in referenced {
        if !ctx.allowed_external_roots.contains(&root) {
            return Err(format!(
                "`{name}` references external crate `::{root}::...`, which is not verified across the shared crate"
            ));
        }
    }

    match ctx.std_env {
        TargetStdEnv::Std { edition_year } => {
            if edition_year < 2021 {
                for ident in ctx.free_idents {
                    if !ctx.env.imports.contains_key(ident)
                        && EDITION_2021_PRELUDE_NAMES.contains(&ident.as_str())
                    {
                        return Err(format!(
                            "`{name}` uses `{ident}`, which is not in the Rust {edition_year} prelude of the target crate"
                        ));
                    }
                }
            }
            Ok(CrateIndependenceResult {
                fn_span_rewrites: Vec::new(),
                rewritten_uses: ctx.uses.to_vec(),
            })
        }
        TargetStdEnv::NoStd {
            has_alloc,
            edition_year,
        } => validate_and_rewrite_no_std(ctx, has_alloc, edition_year),
    }
}

/// Extract `(head, second, third)` path segments from a single-leaf `syn::UseTree`.
fn extract_use_leading_segments(
    tree: &syn::UseTree,
) -> (Option<String>, Option<String>, Option<String>) {
    let mut segs = Vec::new();
    let mut cur = tree;
    while segs.len() < 3 {
        match cur {
            syn::UseTree::Path(p) => {
                segs.push(p.ident.to_string());
                cur = &p.tree;
            }
            syn::UseTree::Name(n) => {
                segs.push(n.ident.to_string());
                break;
            }
            syn::UseTree::Rename(r) => {
                segs.push(r.ident.to_string());
                break;
            }
            syn::UseTree::Glob(_) | syn::UseTree::Group(_) => break,
        }
    }
    (
        segs.first().cloned(),
        segs.get(1).cloned(),
        segs.get(2).cloned(),
    )
}

fn is_core_reexported_std_path(second: &str, third: Option<&str>) -> bool {
    if !CORE_REEXPORTED_STD_MODULES.contains(&second) {
        return false;
    }
    if MIXED_CORE_STD_MODULES.contains(&second) {
        let Some(item) = third else {
            return false;
        };
        if item == "self"
            || matches!(
                (second, item),
                ("fmt", "format")
                    | ("hash", "DefaultHasher" | "RandomState" | "SipHasher")
                    | ("task", "Wake")
                    | ("slice", "Join" | "Concat")
                    | ("str", "from_boxed_utf8_unchecked")
            )
        {
            return false;
        }
    }
    true
}

/// Rewrite the root `std` ident of a parsed `syn::ItemUse` statement to `core` using its
/// exact AST token span (never raw string `.replace`).
fn rewrite_std_use_leaf(
    leaf: &FlattenedUse,
    item_use: &syn::ItemUse,
) -> Result<FlattenedUse, String> {
    let syn::UseTree::Path(ref p) = item_use.tree else {
        return Err(format!(
            "cannot rewrite non-path `std` import `{}` for `#![no_std]`",
            leaf.statement.trim()
        ));
    };
    let start = line_col_to_byte_offset(&leaf.statement, p.ident.span().start())
        .ok_or_else(|| "unable to map `std` import start offset".to_owned())?;
    let end = line_col_to_byte_offset(&leaf.statement, p.ident.span().end())
        .ok_or_else(|| "unable to map `std` import end offset".to_owned())?;
    if leaf.statement.get(start..end) != Some("std") {
        return Err(format!(
            "unexpected span while rewriting `{}` for `#![no_std]`",
            leaf.statement.trim()
        ));
    }
    let mut statement = leaf.statement.clone();
    statement.replace_range(start..end, "core");
    syn::parse_str::<syn::ItemUse>(&statement).map_err(|e| {
        format!(
            "rewritten `#![no_std]` import `{}` does not parse: {e}",
            statement.trim()
        )
    })?;
    Ok(FlattenedUse {
        binding: leaf.binding.clone(),
        env_key: rewrite_std_env_key(&leaf.env_key),
        kind: leaf.kind,
        statement,
    })
}

fn canonical_alloc_import_path(key: &str) -> Option<&str> {
    let trimmed = key.trim();
    if trimmed.starts_with('#') {
        return None;
    }
    let no_leading = trimmed.strip_prefix("::").unwrap_or(trimmed);
    let path = no_leading
        .split_once(" as ")
        .map_or(no_leading, |(p, _)| p)
        .trim();
    Some(path)
}

fn has_alloc_import_for(env: &FileImportEnv, name: &str, expected_path: &str) -> bool {
    env.imports.get(name).is_some_and(|keys| {
        keys.iter()
            .any(|k| canonical_alloc_import_path(k) == Some(expected_path))
    })
}

fn validate_and_rewrite_no_std(
    ctx: &CrateCheckCtx<'_>,
    has_alloc: bool,
    edition_year: u32,
) -> Result<CrateIndependenceResult, String> {
    let name = &ctx.func.sig.ident;

    // 1. Validate unimported free identifiers against the `#![no_std]` prelude.
    for ident in ctx.free_idents {
        if ctx.env.imports.contains_key(ident) {
            continue;
        }
        if ident == "core" || ident == "std" {
            continue;
        }
        if ident == "alloc" {
            if !has_alloc {
                return Err(format!(
                    "`{name}` references `alloc::...`, but `#![no_std]` target crate does not unconditionally declare `extern crate alloc;`"
                ));
            }
            continue;
        }
        if ALLOC_PRELUDE_NAMES.contains(&ident.as_str()) {
            return Err(format!(
                "`{name}` uses `{ident}`, which is not in the `#![no_std]` prelude (requires `std` or an explicit `alloc::` import)"
            ));
        }
        if edition_year < 2021 && EDITION_2021_PRELUDE_NAMES.contains(&ident.as_str()) {
            return Err(format!(
                "`{name}` uses `{ident}`, which is not in the Rust {edition_year} `#![no_std]` prelude"
            ));
        }
        if CORE_PRELUDE_NAMES.contains(&ident.as_str())
            || ctx.allowed_external_roots.contains(ident)
        {
            continue;
        }
        return Err(format!(
            "`{name}` uses `{ident}`, which is not available in a `#![no_std]` target crate"
        ));
    }

    // 2. Validate and rewrite `use` statements.
    let mut rewritten_uses = Vec::with_capacity(ctx.uses.len());
    for leaf in ctx.uses {
        let item_use: syn::ItemUse = syn::parse_str(&leaf.statement).map_err(|_| {
            format!(
                "`{name}` needs `{}`, which could not be validated for `#![no_std]`",
                leaf.statement.trim()
            )
        })?;
        let (head, second, third) = extract_use_leading_segments(&item_use.tree);
        match head.as_deref() {
            Some("core") => rewritten_uses.push(leaf.clone()),
            Some("alloc") => {
                if !has_alloc {
                    return Err(format!(
                        "`{name}` imports `{}`, but `#![no_std]` target crate does not unconditionally declare `extern crate alloc;`",
                        leaf.statement.trim()
                    ));
                }
                rewritten_uses.push(leaf.clone());
            }
            Some("std") => {
                if leaf.kind == FlattenedUseKind::Glob {
                    return Err(format!(
                        "`{name}` uses `std::` glob import `{}`, which is rejected for `#![no_std]` target crates",
                        leaf.statement.trim()
                    ));
                }
                let Some(second_seg) = second.as_deref() else {
                    return Err(format!(
                        "`{name}` imports `{}`, which is unavailable in `#![no_std]`",
                        leaf.statement.trim()
                    ));
                };
                if !is_core_reexported_std_path(second_seg, third.as_deref()) {
                    return Err(format!(
                        "`{name}` imports `std::{second_seg}` (`{}`), which is unavailable in `#![no_std]`",
                        leaf.statement.trim()
                    ));
                }
                rewritten_uses.push(rewrite_std_use_leaf(leaf, &item_use)?);
            }
            _ => rewritten_uses.push(leaf.clone()),
        }
    }

    // 3. AST-walk signature, attributes, body, and known macro arguments for inline `std::`,
    //    `alloc::`, macros, and alloc-only slice/str methods.
    struct NoStdAstScan<'a> {
        src: &'a str,
        fn_name: &'a str,
        has_alloc: bool,
        env: &'a FileImportEnv,
        span_rewrites: BTreeMap<(usize, usize), String>,
        error: Option<String>,
    }

    impl NoStdAstScan<'_> {
        fn record_std_to_core(&mut self, ident: &syn::Ident) {
            let start = line_col_to_byte_offset(self.src, ident.span().start());
            let end = line_col_to_byte_offset(self.src, ident.span().end());
            match (start, end) {
                (Some(s), Some(e)) if self.src.get(s..e) == Some("std") => {
                    self.span_rewrites.insert((s, e), "core".to_owned());
                }
                _ => {
                    self.error.get_or_insert_with(|| {
                        format!(
                            "`{}` contains a `std::` path whose byte span could not be rewritten safely for `#![no_std]`",
                            self.fn_name
                        )
                    });
                }
            }
        }

        fn visit_qpath(&mut self, qself: Option<&syn::QSelf>, path: &syn::Path) {
            if self.error.is_some() {
                return;
            }
            if let Some(q) = qself {
                self.visit_qself(q);
                if q.position == 0 {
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

    impl<'ast> Visit<'ast> for NoStdAstScan<'_> {
        fn visit_path(&mut self, node: &'ast syn::Path) {
            if self.error.is_some() {
                return;
            }
            if let Some(first) = node.segments.first() {
                let head = first.ident.to_string();
                if head == "alloc" && !self.has_alloc {
                    self.error = Some(format!(
                        "`{}` references `alloc::...`, but `#![no_std]` target crate does not unconditionally declare `extern crate alloc;`",
                        self.fn_name
                    ));
                    return;
                }
                if head == "std" {
                    let second = node.segments.get(1).map(|s| s.ident.to_string());
                    let third = node.segments.get(2).map(|s| s.ident.to_string());
                    match second.as_deref() {
                        Some(sec) if is_core_reexported_std_path(sec, third.as_deref()) => {
                            self.record_std_to_core(&first.ident);
                        }
                        Some(sec) => {
                            self.error = Some(format!(
                                "`{}` references `std::{sec}`, which is unavailable in `#![no_std]`",
                                self.fn_name
                            ));
                            return;
                        }
                        None => {
                            self.error = Some(format!(
                                "`{}` references bare `std`, which is unavailable in `#![no_std]`",
                                self.fn_name
                            ));
                            return;
                        }
                    }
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

        fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
            if self.error.is_some() {
                return;
            }
            let method = node.method.to_string();
            if STD_ONLY_FLOAT_METHODS.contains(&method.as_str()) {
                self.error = Some(format!(
                    "`{}` calls `.{method}()`, which is a `std`-only float math method unavailable in `#![no_std]`",
                    self.fn_name
                ));
                return;
            }
            if method == "to_owned" {
                if !(self.has_alloc
                    && has_alloc_import_for(self.env, "ToOwned", "alloc::borrow::ToOwned"))
                {
                    self.error = Some(format!(
                        "`{}` calls `.to_owned()`, which requires `ToOwned` (not in `#![no_std]` prelude)",
                        self.fn_name
                    ));
                    return;
                }
            } else if method == "to_string" {
                if !(self.has_alloc
                    && has_alloc_import_for(self.env, "ToString", "alloc::string::ToString"))
                {
                    self.error = Some(format!(
                        "`{}` calls `.to_string()`, which requires `ToString` (not in `#![no_std]` prelude)",
                        self.fn_name
                    ));
                    return;
                }
            } else if !self.has_alloc && ALLOC_ONLY_SLICE_STR_METHODS.contains(&method.as_str()) {
                self.error = Some(format!(
                    "`{}` calls `.{method}()`, which is an `alloc`-only slice/str method unavailable in `#![no_std]` without `extern crate alloc;`",
                    self.fn_name
                ));
                return;
            }
            syn::visit::visit_expr_method_call(self, node);
        }

        fn visit_macro(&mut self, node: &'ast syn::Macro) {
            if self.error.is_some() {
                return;
            }
            let segs: Vec<String> = node
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect();
            let seg_refs: Vec<&str> = segs.iter().map(String::as_str).collect();
            match seg_refs.as_slice() {
                [macro_name] if node.path.leading_colon.is_none() => {
                    if matches!(*macro_name, "print" | "println" | "eprint" | "eprintln") {
                        self.error = Some(format!(
                            "`{}` uses `std`-only macro `{macro_name}!`, which is unavailable in `#![no_std]`",
                            self.fn_name
                        ));
                        return;
                    }
                    if matches!(*macro_name, "vec" | "format") {
                        let expected_path = if *macro_name == "vec" {
                            "alloc::vec"
                        } else {
                            "alloc::format"
                        };
                        let explicitly_imported = self.has_alloc
                            && has_alloc_import_for(self.env, macro_name, expected_path);
                        if !explicitly_imported {
                            self.error = Some(format!(
                                "`{}` uses unqualified `{macro_name}!`, which is not in the `#![no_std]` prelude (use `alloc::{macro_name}!` or `use alloc::{macro_name};`)",
                                self.fn_name
                            ));
                            return;
                        }
                    } else if !CORE_SAFE_MACROS.contains(macro_name) {
                        self.error = Some(format!(
                            "`{}` uses macro `{macro_name}!`, which is not proven `#![no_std]`-safe",
                            self.fn_name
                        ));
                        return;
                    }
                }
                ["core", macro_name] if CORE_SAFE_MACROS.contains(macro_name) => {}
                ["alloc", macro_name] if matches!(*macro_name, "vec" | "format") => {
                    if !self.has_alloc {
                        self.error = Some(format!(
                            "`{}` uses `alloc::{macro_name}!`, but `#![no_std]` target crate does not unconditionally declare `extern crate alloc;`",
                            self.fn_name
                        ));
                        return;
                    }
                }
                ["std", macro_name] if CORE_SAFE_MACROS.contains(macro_name) => {
                    if let Some(first) = node.path.segments.first() {
                        self.record_std_to_core(&first.ident);
                    }
                }
                _ => {
                    self.error = Some(format!(
                        "`{}` uses macro `{}!`, which is unavailable in `#![no_std]`",
                        self.fn_name,
                        segs.join("::")
                    ));
                    return;
                }
            }
            match parse_known_macro(node) {
                Some(Ok(body)) => self.visit_parsed_macro(&body),
                Some(Err(e)) => {
                    self.error = Some(format!(
                        "`{}` macro could not be validated for `#![no_std]`: {e}",
                        self.fn_name
                    ));
                }
                None => {
                    // Pure core macros like `assert!`/`write!` whose tokens are not parsed by
                    // `parse_known_macro`: conservatively reject if `std` or `alloc` appears
                    // in their raw token stream (when `!has_alloc` for `alloc`).
                    if token_stream_contains_ident(node.tokens.clone(), "std") {
                        self.error = Some(format!(
                            "`{}` references `std` inside macro `{}!`, which cannot be safely rewritten for `#![no_std]`",
                            self.fn_name,
                            segs.join("::")
                        ));
                    } else if !self.has_alloc
                        && token_stream_contains_ident(node.tokens.clone(), "alloc")
                    {
                        self.error = Some(format!(
                            "`{}` references `alloc` inside macro `{}!`, but `#![no_std]` target crate has no unconditional `extern crate alloc;`",
                            self.fn_name,
                            segs.join("::")
                        ));
                    }
                }
            }
        }
    }

    let name_str = name.to_string();
    let mut scan = NoStdAstScan {
        src: ctx.src,
        fn_name: &name_str,
        has_alloc,
        env: ctx.env,
        span_rewrites: BTreeMap::new(),
        error: None,
    };
    for attr in &ctx.func.attrs {
        scan.visit_attribute(attr);
    }
    scan.visit_signature(&ctx.func.sig);
    scan.visit_block(&ctx.func.block);
    if let Some(err) = scan.error {
        return Err(err);
    }

    let fn_span_rewrites: Vec<(usize, usize, String)> = scan
        .span_rewrites
        .into_iter()
        .map(|((s, e), repl)| (s, e, repl))
        .collect();
    Ok(CrateIndependenceResult {
        fn_span_rewrites,
        rewritten_uses,
    })
}

fn extract_toml_features(spec: &toml::Value) -> BTreeSet<String> {
    spec.get("features")
        .and_then(toml::Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(toml::Value::as_str)
                .map(str::to_owned)
                .collect()
        })
        .unwrap_or_default()
}

fn parse_manifest_dep_source(
    spec: &toml::Value,
    base_root_prefix: &str,
    manifest_path: &str,
    dep_key: &str,
) -> Result<ManifestDepSource, String> {
    match spec {
        toml::Value::String(ver) => Ok(ManifestDepSource::Registry {
            registry: None,
            version_req: ver.clone(),
        }),
        toml::Value::Table(t) => {
            if let Some(path) = t.get("path").and_then(toml::Value::as_str) {
                let canonical_root = crate::workspace::join_relative(base_root_prefix, path)
                    .ok_or_else(
                    || {
                        format!(
                            "`{manifest_path}` declares `{dep_key}` with path `{path}` escaping the repository root"
                        )
                    },
                )?;
                return Ok(ManifestDepSource::Path { canonical_root });
            }
            if let Some(url) = t.get("git").and_then(toml::Value::as_str) {
                return Ok(ManifestDepSource::Git {
                    url: url.to_owned(),
                    branch: t
                        .get("branch")
                        .and_then(toml::Value::as_str)
                        .map(str::to_owned),
                    tag: t
                        .get("tag")
                        .and_then(toml::Value::as_str)
                        .map(str::to_owned),
                    rev: t
                        .get("rev")
                        .and_then(toml::Value::as_str)
                        .map(str::to_owned),
                });
            }
            if let Some(ver) = t.get("version").and_then(toml::Value::as_str) {
                return Ok(ManifestDepSource::Registry {
                    registry: t
                        .get("registry")
                        .and_then(toml::Value::as_str)
                        .map(str::to_owned),
                    version_req: ver.to_owned(),
                });
            }
            Err(format!(
                "`{manifest_path}` declares `{dep_key}` without a supported `version`, `path`, or `git` source"
            ))
        }
        _ => Err(format!(
            "`{manifest_path}` has an unsupported dependency specification for `{dep_key}`"
        )),
    }
}

fn parse_semver_tuple(raw: &str) -> Option<(u64, Option<u64>, Option<u64>)> {
    let first_clause = raw.split(',').next()?.trim();
    let trimmed = first_clause
        .trim_start_matches(">=")
        .trim_start_matches("<=")
        .trim_start_matches(['^', '~', '=', '>', '<'])
        .trim();
    if trimmed.is_empty() || trimmed == "*" {
        return None;
    }
    let core = trimmed.split(['-', '+']).next()?.trim();
    let mut parts = core.split('.');
    let major: u64 = parts.next()?.parse().ok()?;
    let minor = match parts.next() {
        Some("*") | None => None,
        Some(s) => Some(s.parse().ok()?),
    };
    let patch = match parts.next() {
        Some("*") | None => None,
        Some(s) => Some(s.parse().ok()?),
    };
    Some((major, minor, patch))
}

fn parse_semver_bucket(raw: &str) -> Option<SemverBucket> {
    let (major, minor, patch) = parse_semver_tuple(raw)?;
    if major > 0 {
        Some(SemverBucket::Major(major))
    } else if let Some(m) = minor {
        if m > 0 {
            Some(SemverBucket::ZeroMinor(m))
        } else {
            patch.map(SemverBucket::ZeroZeroPatch)
        }
    } else {
        None
    }
}

fn semver_compatible(a: &str, b: &str) -> bool {
    match (parse_semver_bucket(a), parse_semver_bucket(b)) {
        (Some(ba), Some(bb)) => ba == bb,
        _ => false,
    }
}

fn pick_preferred_version_req(a: &str, b: &str) -> String {
    let key = |s: &str| {
        let (maj, min, pat) = parse_semver_tuple(s).unwrap_or((0, None, None));
        (
            maj,
            min.unwrap_or(0),
            pat.unwrap_or(0),
            usize::from(min.is_some()) + usize::from(pat.is_some()),
        )
    };
    if key(b) > key(a) {
        b.to_owned()
    } else {
        a.to_owned()
    }
}

fn merge_dep_sources(
    ident: &str,
    name_a: &str,
    a: &ManifestDepSource,
    name_b: &str,
    b: &ManifestDepSource,
) -> Result<ManifestDepSource, String> {
    match (a, b) {
        (
            ManifestDepSource::Registry {
                registry: reg_a,
                version_req: ver_a,
            },
            ManifestDepSource::Registry {
                registry: reg_b,
                version_req: ver_b,
            },
        ) => {
            if reg_a != reg_b {
                return Err(format!(
                    "external crate `{ident}` comes from different registries in `{name_a}` and `{name_b}`"
                ));
            }
            if !semver_compatible(ver_a, ver_b) {
                return Err(format!(
                    "external crate `{ident}` has incompatible semver versions (`{ver_a}` in `{name_a}` vs `{ver_b}` in `{name_b}`)"
                ));
            }
            Ok(ManifestDepSource::Registry {
                registry: reg_a.clone(),
                version_req: pick_preferred_version_req(ver_a, ver_b),
            })
        }
        (
            ManifestDepSource::Git {
                url: u_a,
                branch: br_a,
                tag: t_a,
                rev: r_a,
            },
            ManifestDepSource::Git {
                url: u_b,
                branch: br_b,
                tag: t_b,
                rev: r_b,
            },
        ) if u_a == u_b && br_a == br_b && t_a == t_b && r_a == r_b => Ok(a.clone()),
        (
            ManifestDepSource::Path {
                canonical_root: p_a,
            },
            ManifestDepSource::Path {
                canonical_root: p_b,
            },
        ) if p_a == p_b => Ok(a.clone()),
        _ => Err(format!(
            "external crate `{ident}` has incompatible dependency sources in `{name_a}` and `{name_b}`"
        )),
    }
}

fn render_dependency_entry(
    dep: &VerifiedExternalDep,
    target_root_prefix: &str,
) -> Result<String, String> {
    let key = &dep.dep_key;
    let renamed = dep.package != dep.dep_key;
    let needs_table = dep.from_workspace
        || renamed
        || !dep.features.is_empty()
        || !dep.default_features
        || !matches!(
            dep.source_kind,
            ManifestDepSource::Registry { registry: None, .. }
        );
    if !needs_table && let ManifestDepSource::Registry { version_req, .. } = &dep.source_kind {
        return Ok(format!(
            "{key} = {}",
            toml::Value::String(version_req.clone())
        ));
    }

    let mut fields: Vec<String> = Vec::new();
    if dep.from_workspace {
        fields.push("workspace = true".to_owned());
    } else {
        if renamed {
            fields.push(format!(
                "package = {}",
                toml::Value::String(dep.package.clone())
            ));
        }
        match &dep.source_kind {
            ManifestDepSource::Registry {
                registry,
                version_req,
            } => {
                fields.push(format!(
                    "version = {}",
                    toml::Value::String(version_req.clone())
                ));
                if let Some(reg) = registry {
                    fields.push(format!("registry = {}", toml::Value::String(reg.clone())));
                }
            }
            ManifestDepSource::Git {
                url,
                branch,
                tag,
                rev,
            } => {
                fields.push(format!("git = {}", toml::Value::String(url.clone())));
                if let Some(b) = branch {
                    fields.push(format!("branch = {}", toml::Value::String(b.clone())));
                }
                if let Some(t) = tag {
                    fields.push(format!("tag = {}", toml::Value::String(t.clone())));
                }
                if let Some(r) = rev {
                    fields.push(format!("rev = {}", toml::Value::String(r.clone())));
                }
            }
            ManifestDepSource::Path { canonical_root } => {
                let rel = relative_dir(target_root_prefix, canonical_root);
                fields.push(format!("path = {}", toml::Value::String(rel)));
            }
        }
    }
    if dep.from_workspace {
        if dep.default_features && !dep.workspace_default_features {
            fields.push("default-features = true".to_owned());
        }
    } else if !dep.default_features {
        fields.push("default-features = false".to_owned());
    }
    if !dep.features.is_empty() {
        let rendered_feats: Vec<String> = dep
            .features
            .iter()
            .map(|f| toml::Value::String(f.clone()).to_string())
            .collect();
        fields.push(format!("features = [{}]", rendered_feats.join(", ")));
    }
    let line = format!("{key} = {{ {} }}", fields.join(", "));
    toml::from_str::<toml::Table>(&line)
        .map_err(|e| format!("rendered dependency entry `{line}` is not valid TOML: {e}"))?;
    Ok(line)
}

/// Sanitize a suggested Cargo package name to `[a-z0-9_-]`.
fn sanitize_crate_name(suggested: &str) -> String {
    let mut out = String::with_capacity(suggested.len());
    for ch in suggested.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else if ch == '-' || ch == '_' {
            if !out.is_empty() && !out.ends_with(['-', '_']) {
                out.push(ch);
            }
        } else if !out.is_empty() && !out.ends_with(['-', '_']) {
            out.push('-');
        }
    }
    while out.ends_with(['-', '_']) {
        out.pop();
    }
    while out.starts_with(['-', '_']) {
        out.remove(0);
    }
    if out.is_empty() || out.starts_with(|c: char| c.is_ascii_digit()) {
        out = format!("vein-shared-{out}");
        while out.ends_with('-') {
            out.pop();
        }
    }
    let ident = out.replace('-', "_");
    if RESERVED_CRATE_IDENTS.contains(&ident.as_str()) {
        format!("{out}-shared")
    } else {
        out
    }
}

/// Match a Cargo workspace member glob pattern (`"crates/*"`, `"crates/**"`, `"crates/a"`, etc.)
/// against a normalized repo-relative member path.
fn glob_matches_path(pattern: &str, path: &str) -> bool {
    let norm = |s: &str| {
        s.replace('\\', "/")
            .trim_start_matches("./")
            .trim_matches('/')
            .to_owned()
    };
    let pat_norm = norm(pattern);
    let path_norm = norm(path);
    let pat_segs: Vec<&str> = pat_norm.split('/').filter(|s| !s.is_empty()).collect();
    let path_segs: Vec<&str> = path_norm.split('/').filter(|s| !s.is_empty()).collect();
    glob_match_segments(&pat_segs, &path_segs)
}

fn glob_match_segments(pat: &[&str], path: &[&str]) -> bool {
    match (pat.first(), path.first()) {
        (None, None) => true,
        (Some(&"**"), _) => {
            glob_match_segments(&pat[1..], path)
                || (!path.is_empty() && glob_match_segments(pat, &path[1..]))
        }
        (Some(p), Some(s)) => {
            glob_match_segment(p.as_bytes(), s.as_bytes())
                && glob_match_segments(&pat[1..], &path[1..])
        }
        _ => false,
    }
}

fn glob_match_segment(pat: &[u8], text: &[u8]) -> bool {
    let (mut p, mut t) = (0usize, 0usize);
    let (mut star_p, mut star_t) = (None, 0usize);
    while t < text.len() {
        if p < pat.len() && (pat[p] == b'?' || pat[p] == text[t]) {
            p += 1;
            t += 1;
        } else if p < pat.len() && pat[p] == b'*' {
            star_p = Some(p);
            p += 1;
            star_t = t;
        } else if let Some(sp) = star_p {
            p = sp + 1;
            star_t += 1;
            t = star_t;
        } else {
            return false;
        }
    }
    while p < pat.len() && pat[p] == b'*' {
        p += 1;
    }
    p == pat.len()
}

/// Produce a root `Cargo.toml` edit adding `member_dir` to `[workspace].members`, or `Ok(None)`
/// if existing `[workspace].members` globs/entries already cover it.
fn workspace_member_edit(
    repo: &str,
    root_src: &str,
    workspace_table: &toml::Table,
    member_dir: &str,
) -> Result<Option<FileEdit>, String> {
    if let Some(excludes) = workspace_table
        .get("exclude")
        .and_then(toml::Value::as_array)
        && excludes
            .iter()
            .filter_map(toml::Value::as_str)
            .any(|pat| glob_matches_path(pat, member_dir))
    {
        return Err(format!(
            "`[workspace].exclude` in root `Cargo.toml` excludes `{member_dir}`"
        ));
    }
    if let Some(members) = workspace_table
        .get("members")
        .and_then(toml::Value::as_array)
        && members
            .iter()
            .filter_map(toml::Value::as_str)
            .any(|pat| glob_matches_path(pat, member_dir))
    {
        return Ok(None);
    }

    let (ws_body_start, ws_body_end) = find_table_section(root_src, "workspace")
        .ok_or_else(|| "could not locate `[workspace]` header in root `Cargo.toml`".to_owned())?;
    let section = &root_src[ws_body_start..ws_body_end];
    let encoded = toml::Value::String(member_dir.to_owned()).to_string();

    let (insert_offset, replacement) =
        if let Some((arr_open, arr_close)) = find_key_array_span(section, "members") {
            let inner = &section[arr_open + 1..arr_close];
            let abs_close = ws_body_start + arr_close;
            if inner.trim().is_empty() {
                (abs_close, encoded)
            } else if inner.contains('\n') {
                let trimmed = inner.trim_end();
                let has_trailing_comma = trimmed.ends_with(',');
                let elem_indent = inner
                    .lines()
                    .rev()
                    .find(|l| !l.trim().is_empty())
                    .map(|l| {
                        l.chars()
                            .take_while(|c| *c == ' ' || *c == '\t')
                            .collect::<String>()
                    })
                    .filter(|s| !s.is_empty())
                    .unwrap_or_else(|| "    ".to_owned());
                let close_line_start = section[..arr_close]
                    .rfind('\n')
                    .map_or(arr_close, |i| i + 1);
                if has_trailing_comma {
                    (
                        ws_body_start + close_line_start,
                        format!("{elem_indent}{encoded},\n"),
                    )
                } else {
                    let last_non_ws = arr_open + 1 + trimmed.len();
                    (
                        ws_body_start + last_non_ws,
                        format!(",\n{elem_indent}{encoded}"),
                    )
                }
            } else {
                let trimmed = inner.trim_end();
                if trimmed.ends_with(',') {
                    (abs_close, format!(" {encoded}"))
                } else {
                    (abs_close, format!(", {encoded}"))
                }
            }
        } else {
            let prefix = if ws_body_start > 0 && !root_src[..ws_body_start].ends_with('\n') {
                "\n"
            } else {
                ""
            };
            (ws_body_start, format!("{prefix}members = [{encoded}]\n"))
        };

    let edit = FileEdit {
        repo: repo.to_owned(),
        path: "Cargo.toml".to_owned(),
        kind: FileEditKind::ReplaceSpan,
        start_byte: insert_offset,
        end_byte: insert_offset,
        replacement,
        description: format!("Add `{member_dir}` to `[workspace].members` in `Cargo.toml`"),
    };
    let updated = apply_file_edits(Some(root_src), &[&edit])?;
    let parsed: toml::Table = updated.parse().map_err(|e| {
        format!("adding `{member_dir}` to `[workspace].members` broke root `Cargo.toml`: {e}")
    })?;
    let included = parsed
        .get("workspace")
        .and_then(|w| w.get("members"))
        .and_then(toml::Value::as_array)
        .is_some_and(|arr| {
            arr.iter()
                .filter_map(toml::Value::as_str)
                .any(|m| m == member_dir)
        });
    if !included {
        return Err(format!(
            "adding `{member_dir}` to `[workspace].members` in root `Cargo.toml` did not take effect"
        ));
    }
    Ok(Some(edit))
}

/// Find `(body_start, body_end)` byte offsets of `[<table_name>]` in TOML source.
fn find_table_section(src: &str, table_name: &str) -> Option<(usize, usize)> {
    let header = format!("[{table_name}]");
    let mut offset = 0usize;
    let mut found_start = None;
    for line in src.split_inclusive('\n') {
        let trimmed = line.trim();
        if let Some(start) = found_start {
            if trimmed.starts_with('[') && !trimmed.starts_with("[[") {
                return Some((start, offset));
            }
            if trimmed.starts_with("[[") {
                return Some((start, offset));
            }
        } else if let Some(rest) = trimmed.strip_prefix(&header)
            && (rest.trim().is_empty() || rest.trim_start().starts_with('#'))
        {
            found_start = Some(offset + line.len());
        }
        offset += line.len();
    }
    found_start.map(|start| (start, src.len()))
}

/// Find byte offsets `(open_bracket, close_bracket)` of `<key> = [...]` within a TOML table
/// section, skipping comments and quoted strings.
fn find_key_array_span(section: &str, key: &str) -> Option<(usize, usize)> {
    let mut offset = 0usize;
    let mut array_start = None;
    for line in section.split_inclusive('\n') {
        let trimmed_start = line.trim_start();
        if let Some(rest) = trimmed_start.strip_prefix(key) {
            let after_key = rest.trim_start();
            if let Some(after_eq) = after_key.strip_prefix('=') {
                let eq_ws = after_eq.trim_start();
                if eq_ws.starts_with('[') {
                    let line_prefix_len = line.len() - eq_ws.len();
                    array_start = Some(offset + line_prefix_len);
                    break;
                }
            }
        }
        offset += line.len();
    }
    let open = array_start?;
    let bytes = section.as_bytes();
    let mut idx = open + 1;
    let mut depth = 1usize;
    let mut in_double = false;
    let mut in_single = false;
    let mut in_comment = false;
    let mut escaped = false;
    while idx < bytes.len() {
        let b = bytes[idx];
        if in_comment {
            if b == b'\n' {
                in_comment = false;
            }
        } else if in_double {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_double = false;
            }
        } else if in_single {
            if b == b'\'' {
                in_single = false;
            }
        } else {
            match b {
                b'#' => in_comment = true,
                b'"' => in_double = true,
                b'\'' => in_single = true,
                b'[' => depth += 1,
                b']' => {
                    depth -= 1;
                    if depth == 0 {
                        return Some((open, idx));
                    }
                }
                _ => {}
            }
        }
        idx += 1;
    }
    None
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

/// Insert `<dep_key> = { path = "<rel>" }` under `[dependencies]` of `manifest_path`
/// (creating the table at the end of the file if absent), proven to parse.
fn dependency_edit(
    repo: &str,
    manifest_path: &str,
    src: &str,
    dep_key: &str,
    rel: &str,
) -> Result<FileEdit, String> {
    let entry = format!(
        "{dep_key} = {{ path = {} }}",
        toml::Value::String(rel.to_owned())
    );
    let edit = validated_dependency_edit(
        repo,
        manifest_path,
        src,
        dep_key,
        entry,
        format!("Add `{dep_key}` path dependency to `{manifest_path}`"),
    )?;
    let updated = apply_file_edits(Some(src), &[&edit])?;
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
    Ok(edit)
}

fn validated_dependency_edit(
    repo: &str,
    manifest_path: &str,
    src: &str,
    dep_key: &str,
    entry: String,
    description: String,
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
            "`{manifest_path}` already declares a `{dep_key}` dependency that is not the expected crate"
        ));
    }
    if dependencies_header_end(src).is_none() && deps.is_some() {
        return Err(format!(
            "`{manifest_path}` declares dependencies without a `[dependencies]` header"
        ));
    }
    let edit = FileEdit {
        repo: repo.to_owned(),
        path: manifest_path.to_owned(),
        kind: FileEditKind::EnsureDependency,
        start_byte: 0,
        end_byte: 0,
        replacement: entry,
        description,
    };
    let updated = apply_file_edits(Some(src), &[&edit])?;
    toml::from_str::<toml::Value>(&updated)
        .map_err(|e| format!("adding `{dep_key}` to `{manifest_path}` breaks its TOML: {e}"))?;
    Ok(edit)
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
            assert_eq!(
                plan.actions.len(),
                1,
                "{vis}/{use_stmt}: {:#?}",
                plan.manual_plans
            );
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
        assert!(
            core_rs.contains("crate::vein_shared::count_app1(v)"),
            "{core_rs}"
        );
        assert!(
            app1_rs.contains("::demo_core::vein_shared::count_app1(v)"),
            "{app1_rs}"
        );
        assert!(
            app2_rs.contains("::demo_core::vein_shared::count_app1(v)"),
            "{app2_rs}"
        );
    }

    #[test]
    fn cfg_attr_no_std_is_rejected_while_other_cfg_attrs_are_accepted() {
        let fx_no_std = Fixture::new(
            &[
                (
                    "crates/core/src/lib.rs",
                    "#![cfg_attr(not(feature = \"std\"), no_std)]\npub mod stats;\n".to_owned(),
                ),
                ("crates/core/src/stats.rs", helper("tally", "xs", "m")),
                ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                ("crates/app/src/report.rs", helper("count", "ys", "n")),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/core/Cargo.toml", CORE_TOML),
                ("crates/app/Cargo.toml", APP_TOML),
            ],
        );
        let plan = fx_no_std.plan(CrossCrateExtraction::Enabled);
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("no_std"),
            "{:?}",
            plan.manual_plans[0].reason
        );

        let fx_ok = Fixture::new(
            &[
                (
                    "crates/core/src/lib.rs",
                    "#![cfg_attr(feature = \"lints\", allow(dead_code))]\npub mod stats;\n"
                        .to_owned(),
                ),
                ("crates/core/src/stats.rs", helper("tally", "xs", "m")),
                ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                ("crates/app/src/report.rs", helper("count", "ys", "n")),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/core/Cargo.toml", CORE_TOML),
                ("crates/app/Cargo.toml", APP_TOML),
            ],
        );
        let plan = fx_ok.plan(CrossCrateExtraction::Enabled);
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
    }

    #[test]
    fn external_dep_extraction_handles_workspace_deps_renames_and_rejects_incompatible_majors() {
        let serde_fn = |use_root: &str, name: &str, x: &str| {
            format!(
                "use {use_root}::Serialize;\n\npub fn {name}<T: Serialize>({x}: &[u8]) -> usize {{\n    let mut acc = 0usize;\n    for b in {x} {{\n        acc = acc.wrapping_add(*b as usize);\n    }}\n    let _marker: Option<fn(&T)> = None;\n    acc\n}}\n"
            )
        };

        // (a) Compatible unconditional deps (including `[workspace.dependencies]` inheritance):
        // target `core` lacks `serde` and receives it in `Cargo.toml`.
        let root_ws =
            "[workspace]\nmembers = [\"crates/*\"]\n[workspace.dependencies]\nserde = \"1.0\"\n";
        let fx = Fixture::new(
            &[
                ("crates/core/src/lib.rs", "pub fn keep() {}\n".to_owned()),
                ("crates/a/src/lib.rs", "pub mod x;\n".to_owned()),
                ("crates/a/src/x.rs", serde_fn("serde", "encode_a", "xs")),
                ("crates/b/src/lib.rs", "pub mod y;\n".to_owned()),
                ("crates/b/src/y.rs", serde_fn("serde", "encode_b", "ys")),
            ],
            &[
                ("Cargo.toml", root_ws),
                ("crates/core/Cargo.toml", CORE_TOML),
                (
                    "crates/a/Cargo.toml",
                    "[package]\nname = \"a\"\nedition = \"2021\"\n[dependencies]\ndemo-core = { path = \"../core\" }\nserde = { workspace = true }\n",
                ),
                (
                    "crates/b/Cargo.toml",
                    "[package]\nname = \"b\"\nedition = \"2021\"\n[dependencies]\ndemo-core = { path = \"../core\" }\nserde = \"1.0.200\"\n",
                ),
            ],
        );
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        let core_toml = fx.render(&plan, "crates/core/Cargo.toml");
        assert!(core_toml.contains("serde = \"1.0.200\""), "{core_toml}");
        let shared = fx.render(&plan, "crates/core/src/vein_shared.rs");
        assert!(shared.contains("use serde::Serialize;"), "{shared}");

        // (b) Renamed dependency `my_serde = { package = "serde", version = "1" }` matching in both.
        let fx_rename = Fixture::new(
            &[
                ("crates/core/src/lib.rs", "pub fn keep() {}\n".to_owned()),
                ("crates/a/src/lib.rs", "pub mod x;\n".to_owned()),
                ("crates/a/src/x.rs", serde_fn("my_serde", "encode_a", "xs")),
                ("crates/b/src/lib.rs", "pub mod y;\n".to_owned()),
                ("crates/b/src/y.rs", serde_fn("my_serde", "encode_b", "ys")),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/core/Cargo.toml", CORE_TOML),
                (
                    "crates/a/Cargo.toml",
                    "[package]\nname = \"a\"\nedition = \"2021\"\n[dependencies]\ndemo-core = { path = \"../core\" }\nmy_serde = { package = \"serde\", version = \"1\" }\n",
                ),
                (
                    "crates/b/Cargo.toml",
                    "[package]\nname = \"b\"\nedition = \"2021\"\n[dependencies]\ndemo-core = { path = \"../core\" }\nmy_serde = { package = \"serde\", version = \"1.0.197\" }\n",
                ),
            ],
        );
        let plan = fx_rename.plan(CrossCrateExtraction::Enabled);
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        let core_toml = fx_rename.render(&plan, "crates/core/Cargo.toml");
        assert!(
            core_toml.contains("my_serde = { package = \"serde\", version = \"1.0.197\" }"),
            "{core_toml}"
        );

        // (c) Incompatible semver majors (`1` vs `2`) MUST be rejected.
        let fx_incompat = Fixture::new(
            &[
                ("crates/core/src/lib.rs", "pub fn keep() {}\n".to_owned()),
                ("crates/a/src/lib.rs", "pub mod x;\n".to_owned()),
                ("crates/a/src/x.rs", serde_fn("serde", "encode_a", "xs")),
                ("crates/b/src/lib.rs", "pub mod y;\n".to_owned()),
                ("crates/b/src/y.rs", serde_fn("serde", "encode_b", "ys")),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/core/Cargo.toml", CORE_TOML),
                (
                    "crates/a/Cargo.toml",
                    "[package]\nname = \"a\"\nedition = \"2021\"\n[dependencies]\ndemo-core = { path = \"../core\" }\nserde = \"1\"\n",
                ),
                (
                    "crates/b/Cargo.toml",
                    "[package]\nname = \"b\"\nedition = \"2021\"\n[dependencies]\ndemo-core = { path = \"../core\" }\nserde = \"2\"\n",
                ),
            ],
        );
        let plan = fx_incompat.plan(CrossCrateExtraction::Enabled);
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("incompatible semver"),
            "{:?}",
            plan.manual_plans[0].reason
        );

        // (d) Target already declaring `serde` without required feature `"derive"` MUST be rejected.
        let fx_missing_feat = Fixture::new(
            &[
                ("crates/core/src/lib.rs", "pub fn keep() {}\n".to_owned()),
                ("crates/a/src/lib.rs", "pub mod x;\n".to_owned()),
                ("crates/a/src/x.rs", serde_fn("serde", "encode_a", "xs")),
                ("crates/b/src/lib.rs", "pub mod y;\n".to_owned()),
                ("crates/b/src/y.rs", serde_fn("serde", "encode_b", "ys")),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                (
                    "crates/core/Cargo.toml",
                    "[package]\nname = \"demo-core\"\nedition = \"2021\"\n[dependencies]\nserde = \"1\"\n",
                ),
                (
                    "crates/a/Cargo.toml",
                    "[package]\nname = \"a\"\nedition = \"2021\"\n[dependencies]\ndemo-core = { path = \"../core\" }\nserde = { version = \"1\", features = [\"derive\"] }\n",
                ),
                (
                    "crates/b/Cargo.toml",
                    "[package]\nname = \"b\"\nedition = \"2021\"\n[dependencies]\ndemo-core = { path = \"../core\" }\nserde = { version = \"1\", features = [\"derive\"] }\n",
                ),
            ],
        );
        let plan = fx_missing_feat.plan(CrossCrateExtraction::Enabled);
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("derive"),
            "{:?}",
            plan.manual_plans[0].reason
        );
    }

    #[test]
    fn create_shared_crate_scaffolds_with_and_without_workspace_glob_and_respects_lints() {
        let bin_toml = |name: &str, extra_deps: &str| {
            format!(
                "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[[bin]]\nname = \"{name}\"\npath = \"src/main.rs\"\n{extra_deps}"
            )
        };
        let serde_helper = |name: &str, x: &str| {
            format!(
                "use serde::Serialize;\n\npub fn {name}<T: Serialize>({x}: &[u8]) -> usize {{\n    let mut acc = 0usize;\n    for b in {x} {{\n        acc = acc.wrapping_add(*b as usize);\n    }}\n    let _m: Option<fn(&T)> = None;\n    acc\n}}\n"
            )
        };

        let run_plan = |fx: &Fixture| {
            let mut analyzer = Analyzer::new(AnalysisConfig {
                min_fn_tokens: 15,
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
                create_shared_crate: CreateSharedCratePolicy::Enabled,
                ..ExtractConfig::default()
            };
            plan_extractions_with_workspace(&report, &fx.sources, &fx.manifests, &config)
        };

        // (a) Workspace glob `crates/*` already covers `crates/demo-shared` -> NO root Cargo.toml edit.
        let bin_a_toml = bin_toml("bin-a", "[dependencies]\nserde = \"1\"\n");
        let bin_b_toml = bin_toml("bin-b", "[dependencies]\nserde = \"1.0.200\"\n");
        let fx_glob = Fixture::new(
            &[
                (
                    "crates/bin-a/src/main.rs",
                    format!(
                        "{}\n{}\nfn main() {{}}\n",
                        serde_helper("encode_a", "xs"),
                        helper("tally_a", "bs", "m")
                    ),
                ),
                (
                    "crates/bin-b/src/main.rs",
                    format!(
                        "{}\n{}\nfn main() {{}}\n",
                        serde_helper("encode_b", "ys"),
                        helper("tally_b", "cs", "n")
                    ),
                ),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/bin-a/Cargo.toml", &bin_a_toml),
                ("crates/bin-b/Cargo.toml", &bin_b_toml),
            ],
        );
        let plan = run_plan(&fx_glob);
        assert!(plan.manual_plans.is_empty(), "{:#?}", plan.manual_plans);
        assert_eq!(plan.actions.len(), 2, "{:#?}", plan.actions);
        assert!(
            plan.actions
                .iter()
                .all(|a| a.kind == ExtractionActionKind::NewSharedCrateExtract)
        );
        // Must emit `CreateFile` for Cargo.toml, src/lib.rs, and src/vein_shared.rs,
        // and must NOT touch root `Cargo.toml`.
        assert!(plan.actions[0].edits.iter().all(|e| e.path != "Cargo.toml"));
        for created in [
            "crates/demo-shared/Cargo.toml",
            "crates/demo-shared/src/lib.rs",
            "crates/demo-shared/src/vein_shared.rs",
        ] {
            assert!(
                plan.actions[0]
                    .edits
                    .iter()
                    .any(|e| e.path == created && e.kind == FileEditKind::CreateFile),
                "missing CreateFile for {created}"
            );
        }
        // Both actions compose cleanly into the same synthesized crate!
        let new_cargo = fx_glob.render(&plan, "crates/demo-shared/Cargo.toml");
        assert!(new_cargo.contains("name = \"demo-shared\""), "{new_cargo}");
        assert!(new_cargo.contains("serde = \"1.0.200\""), "{new_cargo}");
        assert!(toml::from_str::<toml::Value>(&new_cargo).is_ok());

        let new_lib = fx_glob.render(&plan, "crates/demo-shared/src/lib.rs");
        assert_eq!(new_lib, "pub mod vein_shared;\n");

        let new_shared = fx_glob.render(&plan, "crates/demo-shared/src/vein_shared.rs");
        assert!(new_shared.contains("use serde::Serialize;"), "{new_shared}");
        assert!(
            new_shared.contains("use std::collections::HashMap;"),
            "{new_shared}"
        );
        assert!(syn::parse_file(&new_shared).is_ok(), "{new_shared}");

        let bin_a_cargo = fx_glob.render(&plan, "crates/bin-a/Cargo.toml");
        assert!(
            bin_a_cargo.contains("demo-shared = { path = \"../demo-shared\" }"),
            "{bin_a_cargo}"
        );
        let bin_a_main = fx_glob.render(&plan, "crates/bin-a/src/main.rs");
        assert!(
            bin_a_main.contains("::demo_shared::vein_shared::"),
            "{bin_a_main}"
        );
        assert!(syn::parse_file(&bin_a_main).is_ok());

        // (b) Explicit workspace members (no glob) -> root `Cargo.toml` IS updated.
        let explicit_root = "[workspace]\nmembers = [\"crates/bin-a\", \"crates/bin-b\"]\n[workspace.package]\nversion = \"0.2.0\"\nedition = \"2024\"\n";
        let fx_explicit = Fixture::new(
            &[
                (
                    "crates/bin-a/src/main.rs",
                    format!("{}\nfn main() {{}}\n", helper("tally_a", "xs", "m")),
                ),
                (
                    "crates/bin-b/src/main.rs",
                    format!("{}\nfn main() {{}}\n", helper("tally_b", "ys", "n")),
                ),
            ],
            &[
                ("Cargo.toml", explicit_root),
                ("crates/bin-a/Cargo.toml", &bin_a_toml),
                ("crates/bin-b/Cargo.toml", &bin_b_toml),
            ],
        );
        let plan = run_plan(&fx_explicit);
        assert_eq!(plan.actions.len(), 1, "{:#?}", plan.manual_plans);
        let root_updated = fx_explicit.render(&plan, "Cargo.toml");
        let parsed_root: toml::Table = root_updated.parse().unwrap();
        let members: Vec<&str> = parsed_root["workspace"]["members"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(toml::Value::as_str)
            .collect();
        assert_eq!(
            members,
            ["crates/bin-a", "crates/bin-b", "crates/demo-shared"]
        );
        let new_cargo = fx_explicit.render(&plan, "crates/demo-shared/Cargo.toml");
        assert!(
            new_cargo.contains("version.workspace = true"),
            "{new_cargo}"
        );
        assert!(
            new_cargo.contains("edition.workspace = true"),
            "{new_cargo}"
        );

        // (c) `[workspace.lints.rust] unsafe_code = "forbid"` rejects extracting `unsafe fn`.
        let forbid_root = "[workspace]\nmembers = [\"crates/*\"]\n[workspace.lints.rust]\nunsafe_code = \"forbid\"\n";
        let unsafe_fn = |name: &str, x: &str| {
            format!(
                "pub unsafe fn {name}({x}: &[u8]) -> usize {{\n    let mut acc = 0usize;\n    for b in {x} {{\n        acc = acc.wrapping_add(*b as usize);\n    }}\n    acc\n}}\n"
            )
        };
        let fx_unsafe = Fixture::new(
            &[
                (
                    "crates/bin-a/src/main.rs",
                    format!("{}\nfn main() {{}}\n", unsafe_fn("run_a", "xs")),
                ),
                (
                    "crates/bin-b/src/main.rs",
                    format!("{}\nfn main() {{}}\n", unsafe_fn("run_b", "ys")),
                ),
            ],
            &[
                ("Cargo.toml", forbid_root),
                ("crates/bin-a/Cargo.toml", &bin_a_toml),
                ("crates/bin-b/Cargo.toml", &bin_b_toml),
            ],
        );
        let plan = run_plan(&fx_unsafe);
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("unsafe_code"),
            "{:?}",
            plan.manual_plans[0].reason
        );

        // (d) Refuses if `crates/demo-shared/Cargo.toml` already exists in manifests.
        let fx_exists = Fixture::new(
            &[
                (
                    "crates/bin-a/src/main.rs",
                    format!("{}\nfn main() {{}}\n", helper("tally_a", "xs", "m")),
                ),
                (
                    "crates/bin-b/src/main.rs",
                    format!("{}\nfn main() {{}}\n", helper("tally_b", "ys", "n")),
                ),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/bin-a/Cargo.toml", &bin_a_toml),
                ("crates/bin-b/Cargo.toml", &bin_b_toml),
                (
                    "crates/demo-shared/Cargo.toml",
                    "[package]\nname = \"demo-shared\"\nedition = \"2021\"\n",
                ),
            ],
        );
        let plan = run_plan(&fx_exists);
        assert!(plan.actions.is_empty(), "{:#?}", plan.actions);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("already exists"),
            "{:?}",
            plan.manual_plans[0].reason
        );
    }

    #[test]
    fn workspace_dependency_default_features_override_is_preserved() {
        let root_toml = "\
[workspace]
members = [\"crates/*\"]

[workspace.dependencies]
myext = { version = \"1.2\", default-features = false }
ws-on = { version = \"1.0\", default-features = true }
";
        let bin_a_toml = "\
[package]
name = \"bin-a\"
version = \"0.1.0\"
edition = \"2021\"

[[bin]]
name = \"bin-a\"
path = \"src/main.rs\"

[dependencies]
myext = { workspace = true, default-features = true }
ws-on = { workspace = true, default-features = false }
";
        let bin_b_toml = "\
[package]
name = \"bin-b\"
version = \"0.1.0\"
edition = \"2021\"

[[bin]]
name = \"bin-b\"
path = \"src/main.rs\"

[dependencies]
myext = { workspace = true, default-features = true }
ws-on = { workspace = true, default-features = false }
";
        let fn_src = |name: &str, arg: &str| {
            format!(
                "pub fn {name}({arg}: &[u8]) -> usize {{\n\
                    let a = ::myext::count({arg});\n\
                    let b = ::ws_on::measure({arg});\n\
                    let c = a.wrapping_add(b);\n\
                    if c > 10 {{ c.wrapping_mul(3) }} else {{ c.wrapping_add(7) }}\n\
                }}\n"
            )
        };
        let fx = Fixture::new(
            &[
                (
                    "crates/bin-a/src/main.rs",
                    format!("{}\nfn main() {{}}\n", fn_src("calc_a", "xs")),
                ),
                (
                    "crates/bin-b/src/main.rs",
                    format!("{}\nfn main() {{}}\n", fn_src("calc_b", "ys")),
                ),
            ],
            &[
                ("Cargo.toml", root_toml),
                ("crates/bin-a/Cargo.toml", bin_a_toml),
                ("crates/bin-b/Cargo.toml", bin_b_toml),
            ],
        );
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..Default::default()
        });
        for ((repo, path), src) in &fx.sources {
            analyzer.ingest_source(repo, path, src);
        }
        let plan = plan_extractions_with_workspace(
            &analyzer.finish(),
            &fx.sources,
            &fx.manifests,
            &ExtractConfig {
                cross_crate: CrossCrateExtraction::Enabled,
                create_shared_crate: CreateSharedCratePolicy::Enabled,
                ..ExtractConfig::default()
            },
        );
        assert_eq!(plan.actions.len(), 1, "manual: {:#?}", plan.manual_plans);
        let rendered_toml = fx.render(&plan, "crates/demo-shared/Cargo.toml");
        assert!(
            rendered_toml.contains("myext = { workspace = true, default-features = true }"),
            "expected workspace default-features = true override to be preserved:\n{rendered_toml}"
        );
        assert!(
            rendered_toml.contains("ws-on = { workspace = true }")
                && !rendered_toml
                    .contains("ws-on = { workspace = true, default-features = false }"),
            "member cannot disable workspace default-features = true:\n{rendered_toml}"
        );
    }

    #[test]
    fn no_std_target_accepts_core_only_and_rewrites_std_to_core_safely() {
        let core_fn = |name: &str, a: &str, b: &str| {
            format!(
                "use std::cmp::Ordering;\n\npub fn {name}({a}: usize, {b}: usize) -> usize {{\n    // std::cmp comment stays untouched\n    let _tag = \"std::cmp::min\";\n    let small = std::cmp::min({a}, {b});\n    match {a}.cmp(&{b}) {{\n        Ordering::Less => small.wrapping_add(1),\n        Ordering::Equal => small,\n        Ordering::Greater => small.wrapping_add(2),\n    }}\n}}\n"
            )
        };
        let second_fn = |name: &str, x: &str, y: &str| {
            format!(
                "use core::cmp::Ordering;\n\npub fn {name}({x}: u64, {y}: u64) -> u64 {{\n    let mut out = {x};\n    if {x}.cmp(&{y}) == Ordering::Greater {{\n        out = {y};\n    }}\n    out.wrapping_mul(3)\n}}\n"
            )
        };

        for lib_header in [
            "#![no_std]\npub mod stats;\n",
            "#![cfg_attr(not(feature = \"std\"), no_std)]\npub mod stats;\n",
        ] {
            let fx = Fixture::new(
                &[
                    ("crates/core/src/lib.rs", lib_header.to_owned()),
                    (
                        "crates/core/src/stats.rs",
                        format!(
                            "{}\n{}",
                            core_fn("cmp_a", "x", "y"),
                            second_fn("pick_a", "m", "n")
                        ),
                    ),
                    ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                    (
                        "crates/app/src/report.rs",
                        format!(
                            "{}\n{}",
                            core_fn("cmp_b", "p", "q"),
                            second_fn("pick_b", "u", "v")
                        ),
                    ),
                ],
                &[
                    ("Cargo.toml", ROOT_TOML),
                    ("crates/core/Cargo.toml", CORE_TOML),
                    ("crates/app/Cargo.toml", APP_TOML),
                ],
            );
            let plan = fx.plan(CrossCrateExtraction::Enabled);
            assert_eq!(plan.actions.len(), 2, "manual: {:#?}", plan.manual_plans);
            let shared = fx.render(&plan, "crates/core/src/vein_shared.rs");
            syn::parse_file(&shared).unwrap();
            assert!(
                shared.contains("use core::cmp::Ordering;"),
                "expected `std::cmp::Ordering` rewritten to `core::cmp::Ordering`:\n{shared}"
            );
            assert!(
                shared.contains("core::cmp::min("),
                "expected inline `std::cmp::min` rewritten to `core::cmp::min`:\n{shared}"
            );
            assert!(
                shared.contains("\"std::cmp::min\""),
                "string literal must not be corrupted by std->core rewrite:\n{shared}"
            );
            assert!(
                !shared.contains("use std::"),
                "no `use std::` should remain in `#![no_std]` target:\n{shared}"
            );
        }
    }

    #[test]
    fn no_std_target_rejects_std_only_paths_alloc_prelude_macros_and_methods() {
        let cases: &[(&str, &str, &str)] = &[
            (
                "std::path::PathBuf",
                "#![no_std]\npub mod stats;\n",
                "use std::path::PathBuf;\npub fn FN_NAME(p: PathBuf) -> usize {\n    let mut n = 0usize;\n    for c in p.components() {\n        let _ = c;\n        n += 1;\n    }\n    n\n}\n",
            ),
            (
                "std::ffi::OsStr",
                "#![no_std]\npub mod stats;\n",
                "use std::ffi::OsStr;\npub fn FN_NAME(s: &OsStr) -> usize {\n    let bytes = s.as_encoded_bytes();\n    let mut acc = 0usize;\n    for b in bytes {\n        acc = acc.wrapping_add(*b as usize);\n    }\n    acc\n}\n",
            ),
            (
                "std::fmt::format",
                "#![no_std]\npub mod stats;\n",
                "pub fn FN_NAME(args: core::fmt::Arguments<'_>, bonus: usize) -> usize {\n    let rendered = std::fmt::format(args);\n    let mut acc = rendered.len();\n    acc = acc.wrapping_add(bonus).wrapping_mul(3);\n    acc\n}\n",
            ),
            (
                "unimported Vec without alloc",
                "#![no_std]\npub mod stats;\n",
                "pub fn FN_NAME(xs: &[u8]) -> Vec<u8> {\n    let mut out = Vec::new();\n    for b in xs {\n        out.push(*b);\n    }\n    out\n}\n",
            ),
            (
                "alloc::vec::Vec without extern crate alloc",
                "#![no_std]\npub mod stats;\n",
                "use alloc::vec::Vec;\npub fn FN_NAME(xs: &[u8]) -> Vec<u8> {\n    let mut out = Vec::new();\n    for b in xs {\n        out.push(*b);\n    }\n    out\n}\n",
            ),
            (
                "conditional #[cfg(feature = \"alloc\")] extern crate alloc",
                "#![no_std]\n#[cfg(feature = \"alloc\")]\nextern crate alloc;\npub mod stats;\n",
                "use alloc::vec::Vec;\npub fn FN_NAME(xs: &[u8]) -> Vec<u8> {\n    let mut out = Vec::new();\n    for b in xs {\n        out.push(*b);\n    }\n    out\n}\n",
            ),
            (
                "println! macro in no_std",
                "#![no_std]\nextern crate alloc;\npub mod stats;\n",
                "pub fn FN_NAME(xs: &[u8]) -> usize {\n    let mut acc = 0usize;\n    for b in xs {\n        acc = acc.wrapping_add(*b as usize);\n    }\n    println!(\"{acc}\");\n    acc\n}\n",
            ),
            (
                "alloc-only slice::to_vec without extern crate alloc",
                "#![no_std]\npub mod stats;\n",
                "pub fn FN_NAME(xs: &[u8]) -> usize {\n    let copy = xs.to_vec();\n    let mut acc = 0usize;\n    for b in &copy {\n        acc = acc.wrapping_add(*b as usize);\n    }\n    acc\n}\n",
            ),
            (
                "unimported .to_string() even with extern crate alloc",
                "#![no_std]\nextern crate alloc;\npub mod stats;\n",
                "pub fn FN_NAME(x: usize) -> usize {\n    let s = x.to_string();\n    let mut acc = s.len();\n    acc = acc.wrapping_add(x);\n    acc\n}\n",
            ),
        ];

        for (label, lib_rs, template) in cases {
            let fx = Fixture::new(
                &[
                    ("crates/core/src/lib.rs", (*lib_rs).to_owned()),
                    (
                        "crates/core/src/stats.rs",
                        template.replace("FN_NAME", "func_a"),
                    ),
                    ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                    (
                        "crates/app/src/report.rs",
                        template.replace("FN_NAME", "func_b"),
                    ),
                ],
                &[
                    ("Cargo.toml", ROOT_TOML),
                    ("crates/core/Cargo.toml", CORE_TOML),
                    ("crates/app/Cargo.toml", APP_TOML),
                ],
            );
            let plan = fx.plan(CrossCrateExtraction::Enabled);
            assert!(
                plan.actions.is_empty(),
                "case `{label}` unexpectedly extracted into `#![no_std]`: {:#?}",
                plan.actions
            );
            assert_eq!(plan.manual_plans.len(), 1, "case `{label}`");
            assert!(
                format!("{:?}", plan.manual_plans[0].reason).contains("no_std"),
                "case `{label}` expected no_std reason, got: {:?}",
                plan.manual_plans[0].reason
            );
        }
    }

    #[test]
    fn no_std_target_with_unconditional_extern_crate_alloc_allows_alloc_vec() {
        let alloc_fn = |name: &str, xs: &str| {
            format!(
                "use alloc::vec::Vec;\n\npub fn {name}({xs}: &[u8]) -> Vec<u8> {{\n    let mut out = alloc::vec![0u8; {xs}.len()];\n    for (i, b) in {xs}.iter().enumerate() {{\n        out[i] = b.wrapping_add(1);\n    }}\n    out\n}}\n"
            )
        };
        let fx = Fixture::new(
            &[
                (
                    "crates/core/src/lib.rs",
                    "#![no_std]\nextern crate alloc;\npub mod stats;\n".to_owned(),
                ),
                ("crates/core/src/stats.rs", alloc_fn("copy_a", "input")),
                ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                ("crates/app/src/report.rs", alloc_fn("copy_b", "bytes")),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/core/Cargo.toml", CORE_TOML),
                ("crates/app/Cargo.toml", APP_TOML),
            ],
        );
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert_eq!(plan.actions.len(), 1, "manual: {:#?}", plan.manual_plans);
        let shared = fx.render(&plan, "crates/core/src/vein_shared.rs");
        syn::parse_file(&shared).unwrap();
        assert!(shared.contains("use alloc::vec::Vec;"));
        assert!(shared.contains("alloc::vec!["));
    }

    #[test]
    fn cross_crate_parameterize_existing_no_std_target_with_semantic_inference() {
        let make_fn = |name: &str, xs: &str, limit: &str| {
            format!(
                "pub fn {name}({xs}: &[u8]) -> usize {{\n    let mut acc: usize = 0;\n    for b in {xs} {{\n        acc = acc.wrapping_mul({limit}).wrapping_add(*b as usize);\n    }}\n    std::cmp::min(acc, 1024usize)\n}}\n"
            )
        };
        let fx = Fixture::new(
            &[
                (
                    "crates/core/src/lib.rs",
                    "#![no_std]\npub mod stats;\n".to_owned(),
                ),
                (
                    "crates/core/src/stats.rs",
                    make_fn("clamp_a", "bytes", "64"),
                ),
                ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                ("crates/app/src/report.rs", make_fn("clamp_b", "raw", "40")),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/core/Cargo.toml", CORE_TOML),
                ("crates/app/Cargo.toml", APP_TOML),
            ],
        );
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..Default::default()
        });
        for ((repo, path), src) in &fx.sources {
            analyzer.ingest_source(repo, path, src);
        }
        let plan = plan_extractions_with_workspace(
            &analyzer.finish(),
            &fx.sources,
            &fx.manifests,
            &ExtractConfig {
                cross_crate: CrossCrateExtraction::Enabled,
                auto_parameterize: super::super::AutoParameterize::Enabled { max_params: 2 },
                semantic_inference: super::super::SemanticInferencePolicy::Enabled,
                ..ExtractConfig::default()
            },
        );
        assert_eq!(plan.actions.len(), 1, "manual: {:#?}", plan.manual_plans);
        assert_eq!(
            plan.actions[0].kind,
            ExtractionActionKind::CrossCrateExtract
        );

        let shared = fx.render(&plan, "crates/core/src/vein_shared.rs");
        syn::parse_file(&shared).unwrap();
        assert!(
            shared.contains("pub fn clamp_b_shared(")
                && shared.contains("param_0: usize")
                && shared.contains("core::cmp::min("),
            "unexpected shared helper:\n{shared}"
        );
        let core_stats = fx.render(&plan, "crates/core/src/stats.rs");
        let app_report = fx.render(&plan, "crates/app/src/report.rs");
        syn::parse_file(&core_stats).unwrap();
        syn::parse_file(&app_report).unwrap();
        assert!(
            core_stats.contains("crate::vein_shared::clamp_b_shared(bytes, 64)"),
            "unexpected core delegate:\n{core_stats}"
        );
        assert!(
            app_report.contains("::demo_core::vein_shared::clamp_b_shared(raw, 40)"),
            "unexpected app delegate:\n{app_report}"
        );
    }

    #[test]
    fn cross_crate_parameterize_with_create_shared_crate_scaffolds_new_crate() {
        let make_fn = |name: &str, xs: &str, tag: &str, limit: &str| {
            format!(
                "pub fn {name}({xs}: &[u8]) -> usize {{\n    let mut acc: usize = {tag}.len();\n    for b in {xs} {{\n        acc = acc.wrapping_mul({limit}).wrapping_add(*b as usize);\n    }}\n    acc\n}}\n"
            )
        };
        let bin_toml = |name: &str| {
            format!(
                "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[[bin]]\nname = \"{name}\"\npath = \"src/main.rs\"\n"
            )
        };
        let bin_a_toml = bin_toml("bin-a");
        let bin_b_toml = bin_toml("bin-b");
        let fx = Fixture::new(
            &[
                (
                    "crates/bin-a/src/main.rs",
                    format!(
                        "{}\nfn main() {{}}\n",
                        make_fn("score_a", "xs", "\"alpha\"", "64")
                    ),
                ),
                (
                    "crates/bin-b/src/main.rs",
                    format!(
                        "{}\nfn main() {{}}\n",
                        make_fn("score_b", "ys", "\"beta\"", "40")
                    ),
                ),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/bin-a/Cargo.toml", &bin_a_toml),
                ("crates/bin-b/Cargo.toml", &bin_b_toml),
            ],
        );
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..Default::default()
        });
        for ((repo, path), src) in &fx.sources {
            analyzer.ingest_source(repo, path, src);
        }
        let plan = plan_extractions_with_workspace(
            &analyzer.finish(),
            &fx.sources,
            &fx.manifests,
            &ExtractConfig {
                cross_crate: CrossCrateExtraction::Enabled,
                create_shared_crate: CreateSharedCratePolicy::Enabled,
                auto_parameterize: super::super::AutoParameterize::Enabled { max_params: 3 },
                semantic_inference: super::super::SemanticInferencePolicy::Enabled,
                ..ExtractConfig::default()
            },
        );
        assert_eq!(plan.actions.len(), 1, "manual: {:#?}", plan.manual_plans);
        assert_eq!(
            plan.actions[0].kind,
            ExtractionActionKind::NewSharedCrateExtract
        );

        let shared = fx.render(&plan, "crates/demo-shared/src/vein_shared.rs");
        let lib_rs = fx.render(&plan, "crates/demo-shared/src/lib.rs");
        let new_cargo = fx.render(&plan, "crates/demo-shared/Cargo.toml");
        let bin_a_rs = fx.render(&plan, "crates/bin-a/src/main.rs");
        let bin_b_rs = fx.render(&plan, "crates/bin-b/src/main.rs");
        syn::parse_file(&shared).unwrap();
        syn::parse_file(&lib_rs).unwrap();
        toml::from_str::<toml::Value>(&new_cargo).unwrap();
        syn::parse_file(&bin_a_rs).unwrap();
        syn::parse_file(&bin_b_rs).unwrap();

        assert!(
            shared.contains("pub fn score_a_shared(")
                && shared.contains("param_0: &'static str")
                && shared.contains("param_1: usize"),
            "unexpected shared helper:\n{shared}"
        );
        assert!(
            bin_a_rs.contains("::demo_shared::vein_shared::score_a_shared(xs, \"alpha\", 64)"),
            "unexpected bin-a delegate:\n{bin_a_rs}"
        );
        assert!(
            bin_b_rs.contains("::demo_shared::vein_shared::score_a_shared(ys, \"beta\", 40)"),
            "unexpected bin-b delegate:\n{bin_b_rs}"
        );
    }

    #[test]
    fn no_std_target_rejects_std_hash_default_hasher() {
        let template = "\
use std::hash::{DefaultHasher, Hasher};
pub fn FN_NAME(xs: &[u8], seed: u64) -> u64 {
    let mut hasher = DefaultHasher::new();
    hasher.write_u64(seed);
    for b in xs {
        hasher.write_u8(*b);
    }
    hasher.finish()
}
";
        let fx = Fixture::new(
            &[
                (
                    "crates/core/src/lib.rs",
                    "#![no_std]\npub mod stats;\n".to_owned(),
                ),
                (
                    "crates/core/src/stats.rs",
                    template.replace("FN_NAME", "hash_a"),
                ),
                ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                (
                    "crates/app/src/report.rs",
                    template.replace("FN_NAME", "hash_b"),
                ),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/core/Cargo.toml", CORE_TOML),
                ("crates/app/Cargo.toml", APP_TOML),
            ],
        );
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert!(
            plan.actions.is_empty(),
            "unexpected actions: {:#?}",
            plan.actions
        );
        assert_eq!(plan.manual_plans.len(), 1);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("no_std"),
            "expected no_std rejection, got: {:?}",
            plan.manual_plans[0].reason
        );
    }

    #[test]
    fn no_std_target_rejects_bare_std_fmt_import_with_fmt_format() {
        let template = "\
use std::fmt;
pub fn FN_NAME(args: core::fmt::Arguments<'_>, bonus: usize) -> usize {
    let rendered = fmt::format(args);
    let mut acc = rendered.len();
    acc = acc.wrapping_add(bonus).wrapping_mul(3);
    acc
}
";
        let fx = Fixture::new(
            &[
                (
                    "crates/core/src/lib.rs",
                    "#![no_std]\npub mod stats;\n".to_owned(),
                ),
                (
                    "crates/core/src/stats.rs",
                    template.replace("FN_NAME", "fmt_a"),
                ),
                ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                (
                    "crates/app/src/report.rs",
                    template.replace("FN_NAME", "fmt_b"),
                ),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/core/Cargo.toml", CORE_TOML),
                ("crates/app/Cargo.toml", APP_TOML),
            ],
        );
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert!(
            plan.actions.is_empty(),
            "unexpected actions: {:#?}",
            plan.actions
        );
        assert_eq!(plan.manual_plans.len(), 1);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("no_std"),
            "expected no_std rejection, got: {:?}",
            plan.manual_plans[0].reason
        );
    }

    #[test]
    fn no_std_target_rejects_alloc_fmt_format_for_unqualified_format_macro() {
        let template = "\
use alloc::fmt::format;
pub fn FN_NAME(x: usize, y: usize) -> usize {
    let rendered = format!(\"{x}:{y}\");
    let mut acc = rendered.len();
    acc = acc.wrapping_add(x).wrapping_add(y);
    acc
}
";
        let fx = Fixture::new(
            &[
                (
                    "crates/core/src/lib.rs",
                    "#![no_std]\nextern crate alloc;\npub mod stats;\n".to_owned(),
                ),
                (
                    "crates/core/src/stats.rs",
                    template.replace("FN_NAME", "render_a"),
                ),
                ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                (
                    "crates/app/src/report.rs",
                    template.replace("FN_NAME", "render_b"),
                ),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/core/Cargo.toml", CORE_TOML),
                ("crates/app/Cargo.toml", APP_TOML),
            ],
        );
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert!(
            plan.actions.is_empty(),
            "unexpected actions: {:#?}",
            plan.actions
        );
        assert_eq!(plan.manual_plans.len(), 1);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("no_std"),
            "expected no_std rejection, got: {:?}",
            plan.manual_plans[0].reason
        );
    }

    #[test]
    fn no_std_target_rejects_std_only_float_sqrt_even_with_alloc() {
        let template = "\
pub fn FN_NAME(x: f64, y: f64) -> f64 {
    let sum = x * x + y * y;
    let norm = sum.sqrt();
    if norm > 1.0 { norm + 1.0 } else { norm }
}
";
        let fx = Fixture::new(
            &[
                (
                    "crates/core/src/lib.rs",
                    "#![no_std]\nextern crate alloc;\npub mod stats;\n".to_owned(),
                ),
                (
                    "crates/core/src/stats.rs",
                    template.replace("FN_NAME", "norm_a"),
                ),
                ("crates/app/src/lib.rs", "pub mod report;\n".to_owned()),
                (
                    "crates/app/src/report.rs",
                    template.replace("FN_NAME", "norm_b"),
                ),
            ],
            &[
                ("Cargo.toml", ROOT_TOML),
                ("crates/core/Cargo.toml", CORE_TOML),
                ("crates/app/Cargo.toml", APP_TOML),
            ],
        );
        let plan = fx.plan(CrossCrateExtraction::Enabled);
        assert!(
            plan.actions.is_empty(),
            "unexpected actions: {:#?}",
            plan.actions
        );
        assert_eq!(plan.manual_plans.len(), 1);
        assert!(
            format!("{:?}", plan.manual_plans[0].reason).contains("no_std"),
            "expected no_std rejection, got: {:?}",
            plan.manual_plans[0].reason
        );
    }

    #[test]
    fn rewrite_std_env_key_respects_mixed_modules_and_std_only_items() {
        // Bare imports of the 5 mixed modules must not rewrite to `core::`.
        for m in ["fmt", "hash", "slice", "str", "task"] {
            let bare = format!("std::{m}");
            assert_eq!(rewrite_std_env_key(&bare), bare);
            let aliased = format!("std::{m} as my_mod");
            assert_eq!(rewrite_std_env_key(&aliased), aliased);
            let glob = format!("std::{m}::*");
            assert_eq!(rewrite_std_env_key(&glob), glob);
        }
        // Known std/alloc-only items inside mixed modules must not rewrite to `core::`.
        for blocked in [
            "std::fmt::format",
            "std::hash::DefaultHasher",
            "std::hash::RandomState",
            "std::hash::SipHasher",
            "std::task::Wake",
            "std::slice::Join",
            "std::slice::Concat",
            "std::str::from_boxed_utf8_unchecked",
            "::std::hash::DefaultHasher as H",
        ] {
            assert_eq!(rewrite_std_env_key(blocked), blocked);
        }
        // Core-reexported items inside mixed modules still rewrite cleanly.
        assert_eq!(
            rewrite_std_env_key("std::fmt::Display"),
            "core::fmt::Display"
        );
        assert_eq!(
            rewrite_std_env_key("::std::hash::Hasher as _"),
            "::core::hash::Hasher as _"
        );
        assert_eq!(
            rewrite_std_env_key("std::task::Context"),
            "core::task::Context"
        );
        assert_eq!(
            rewrite_std_env_key("std::slice::from_ref"),
            "core::slice::from_ref"
        );
        assert_eq!(
            rewrite_std_env_key("std::str::from_utf8"),
            "core::str::from_utf8"
        );
    }
}
