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

use super::cluster_plan::{CallStyle, GroupMode, GroupTarget, HelperVis};
use super::edits::FlattenedUse;
use super::planner::{Planner, split_crate_src_prefix};
use super::resolve::FileImportEnv;
use super::{ExtractionActionKind, FileEdit, FileEditKind};
use crate::index::CodeUnitRef;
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
                    (package.unwrap_or(key) == target).then(|| (key.clone(), package.is_some()))
                })
            });
        if found.is_none() && krate.local_deps.iter().any(|d| d == target) {
            return Err(format!(
                "`{}` depends on `{target}` only through a target-specific table",
                krate.manifest_path
            ));
        }
        Ok(found)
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

/// Prove the helper source `func` (with its `uses` and free names) means the same in any
/// crate: no paths into its own crate, imports only from `std`/`core`/`alloc`, and every
/// other unimported free name in the prelude.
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
    if let Some(head) = own_crate_path(func.to_token_stream()) {
        return Err(format!(
            "`{name}` references `{head}::` items of its own crate, which do not resolve from another crate"
        ));
    }
    for leaf in uses {
        let path = leaf
            .statement
            .lines()
            .last()
            .unwrap_or_default()
            .trim()
            .trim_start_matches("use ")
            .trim_start_matches("::");
        let head = path.split("::").next().unwrap_or_default();
        if !STD_ROOTS.contains(&head) {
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
    const CORE_TOML: &str = "[package]\nname = \"demo-core\"\nversion = \"0.1.0\"\n";
    const APP_TOML: &str =
        "[package]\nname = \"demo-app\"\nversion = \"0.1.0\"\n\n[dependencies]\nserde = \"1\"\n";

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
            app_member.contains(&format!("demo_core::vein_shared::{canonical_fn}(ys)")),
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
                    "[package]\nname = \"demo-core\"\n",
                ),
                (
                    "crates/a/Cargo.toml",
                    "[package]\nname = \"a\"\n[dependencies]\nshared = { package = \"demo-core\", path = \"../core\" }\n",
                ),
                (
                    "crates/b/Cargo.toml",
                    "[package]\nname = \"b\"\n[dependencies]\ndemo-core = { path = \"../core\" }\n",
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
        assert!(x.contains("shared::vein_shared::tally(xs)"), "{x}");
        assert!(y.contains("demo_core::vein_shared::tally(ys)"), "{y}");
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
}
