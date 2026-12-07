//! Pure, zero-I/O layered extraction and refactoring planner for `vein-core`.
//!
//! Tier 1 (Auto-applicable mechanical edits):
//! - Same-file exact alpha-equivalent module-level `Item::Fn` clones (file root or the
//!   same inline `mod`) -> delegate duplicate function body to the canonical function
//!   (preserving all external callers).
//! - Cross-file same-crate exact alpha-equivalent top-level `Item::Fn` clones when an
//!   explicit `extract_to` target module is configured -> extract shared `pub(crate) fn`
//!   into the target module, wire `mod <name>;` in the crate root if needed, and delegate
//!   every call site. Exact clusters are planned first so an N-file cluster yields ONE
//!   helper; an equivalent helper already in (or planned into) the target is reused.
//! - Opt-in ([`CrossCrateExtraction::Enabled`], via [`plan_extractions_with_workspace`]):
//!   exact clones in two crates of one workspace -> extract a `pub fn` into the
//!   recommended shared crate's `vein_shared` module, declare it, add the `Cargo.toml`
//!   path dependency where missing, and delegate both call sites.
//! - Opt-in ([`AutoParameterize::Enabled`]): same-file literal-only divergences ->
//!   private parameterized helper plus two delegating wrappers.
//! - Opt-in ([`MethodExtraction::SameImplDelegate`]): same inherent-`impl` method clones
//!   -> delegate the duplicate method to the canonical method.
//! - Opt-in ([`PrivateInlinePolicy::InlineSingleFilePrivate`]): a private same-file
//!   duplicate referenced only by direct calls -> redirect the calls and delete it.
//! - Opt-in ([`PrivateInlinePolicy::InlineCrossFilePrivate`]): additionally, a private
//!   function delegated to a cross-file shared helper -> redirect its direct calls to the
//!   helper path and delete it.
//!
//! Tier 2 (Structured manual plans & scaffolds):
//! - Literal-only divergences (suggesting concrete parameterization), near-clones,
//!   cross-file clones without `extract_to`, cross-crate/cross-repo seams, `impl` methods,
//!   and whole-file matches.
//!
//! Module layout:
//! - [`equivalence`]: scope-aware strict alpha-equivalence checking, body safety
//!   (pure-macro and nested-item allowlists), and free-identifier analysis.
//! - [`resolve`]: per-file import/item environments proving that free names resolve
//!   identically across files and in the extraction target module.
//! - [`edits`]: byte-addressed edit application and source slicing helpers.
//! - [`anti_unify`]: literal hole discovery, type inference, closure lifting, and helper
//!   synthesis.
//! - [`block_extract`]: sub-function block dataflow analysis and helper extraction.
//! - [`planner`]: match triage, canonical root selection, and action construction.
//! - [`cluster_plan`]: cluster-first shared-helper groups and helper reuse.
//! - [`cross_crate`]: workspace-aware cross-crate extraction and `Cargo.toml` wiring.
//! - [`cross_struct`]: same-module method clones on two structs -> shared field helper or
//!   shared trait with default methods.
//! - [`diff`]: unified diff previews.

mod anti_unify;
mod block_extract;
mod cluster_plan;
mod cross_crate;
mod cross_struct;
mod diff;
mod edits;
mod equivalence;
mod methods;
mod planner;
mod resolve;

use crate::index::{CodeUnitRef, ExactMatchKind};

pub use anti_unify::{ClosureUnification, LiftedOp, anti_unify_with_closures};
pub use block_extract::{
    BlockDataflow, BlockExtraction, CaptureMode, CapturedVar, analyze_block_dataflow,
    plan_same_file_block_extraction,
};
pub use cross_struct::{
    CrossStructPlan, CrossStructTarget, plan_cross_struct_field_helper,
    plan_cross_struct_trait_extract,
};
pub use diff::render_unified_diff;
pub use edits::apply_file_edits;
pub use planner::{plan_extractions, plan_extractions_with_workspace};

/// Whether literal-only divergent same-file clones are anti-unified into a parameterized
/// helper.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AutoParameterize {
    /// Emit a Tier 2 `LiteralDivergence` plan (default).
    #[default]
    Disabled,
    /// Synthesize a private helper taking at most `max_params` literal parameters.
    Enabled { max_params: usize },
}

/// Whether `impl` method clones are auto-delegated.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum MethodExtraction {
    /// Emit a Tier 2 `MethodWithReceiver` plan (default).
    #[default]
    Disabled,
    /// Delegate a duplicate method to its clone in the same file and inherent `impl` block.
    SameImplDelegate,
}

/// What to do with a private same-file duplicate once it is proven equivalent.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum PrivateInlinePolicy {
    /// Keep the duplicate as a delegating wrapper (default).
    #[default]
    KeepWrappers,
    /// Redirect direct calls to the canonical function and delete the duplicate when it is
    /// private and referenced only by direct calls in its own module.
    InlineSingleFilePrivate,
    /// [`Self::InlineSingleFilePrivate`], plus: when a cross-file extraction delegates a
    /// private function to the shared helper, redirect its direct same-module calls to
    /// the helper path and delete it (keeping the delegating stub when not provably safe).
    InlineCrossFilePrivate,
}

impl PrivateInlinePolicy {
    /// Whether private same-file duplicates are inlined.
    pub(super) fn inlines_same_file(self) -> bool {
        matches!(
            self,
            Self::InlineSingleFilePrivate | Self::InlineCrossFilePrivate
        )
    }

    /// Whether private functions delegated to a cross-file helper are inlined.
    pub(super) fn inlines_cross_file(self) -> bool {
        self == Self::InlineCrossFilePrivate
    }
}

/// Whether exact clones spanning two crates of one workspace are auto-extracted into a
/// shared crate (requires `Cargo.toml` manifests, see [`plan_extractions_with_workspace`]).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CrossCrateExtraction {
    /// Emit a Tier 2 plan for cross-crate clones (default).
    #[default]
    Disabled,
    /// Extract into the recommended shared crate and wire the path dependency.
    Enabled,
}

/// Configuration for the layered extraction planner (no bare booleans).
#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct ExtractConfig {
    /// Optional crate-relative target module path for cross-file same-crate extractions
    /// (e.g. `"src/vein_shared.rs"` or `"crates/foo/src/vein_shared.rs"`).
    pub extract_to: Option<String>,
    #[serde(default)]
    pub auto_parameterize: AutoParameterize,
    #[serde(default)]
    pub method_extraction: MethodExtraction,
    #[serde(default)]
    pub inline_private: PrivateInlinePolicy,
    #[serde(default)]
    pub cross_crate: CrossCrateExtraction,
}

/// Kind of automatic extraction action.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ExtractionActionKind {
    SameFileDelegate,
    SameCrateExtractToModule,
    /// Same-file literal anti-unification into a private parameterized helper.
    ParameterizedDelegate,
    /// Same-file, same inherent-`impl` method delegation.
    SameImplMethodDelegate,
    /// Private duplicate whose direct calls are redirected and whose definition is deleted.
    InlineAndRemovePrivate,
    /// Cross-crate extraction of a `pub fn` into a shared workspace crate.
    CrossCrateExtract,
}

/// How a single file edit should be applied.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FileEditKind {
    /// Replace `start_byte..end_byte` with `replacement`.
    ReplaceSpan,
    /// Append `replacement` (an item) to the end of the file, creating it if absent.
    CreateOrAppendFile,
    /// Append the line `replacement` unless the file already contains it.
    EnsureLine,
    /// Ensure the file starts with the `//!` header line `replacement` (deduplicated).
    EnsureHeader,
    /// Ensure the `use` item `replacement` is present directly below the module header
    /// (deduplicated and sorted across all edits of the file).
    EnsureImport,
}

/// A deterministic, byte-addressed file edit.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct FileEdit {
    pub repo: String,
    pub path: String,
    pub kind: FileEditKind,
    pub start_byte: usize,
    pub end_byte: usize,
    pub replacement: String,
    pub description: String,
}

/// One atomic group of edits for a single safe extraction.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ExtractionAction {
    pub id: String,
    pub kind: ExtractionActionKind,
    pub canonical: CodeUnitRef,
    pub duplicate: CodeUnitRef,
    pub edits: Vec<FileEdit>,
    pub summary: String,
    pub preview_diff: String,
}

/// Why a match was emitted as a Tier 2 manual plan rather than a Tier 1 auto-edit.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(tag = "reason", rename_all = "kebab-case")]
pub enum ManualPlanReason {
    LiteralDivergence {
        differing_literals: Vec<(String, String)>,
    },
    CrossFileNeedsTargetModule {
        suggested_extract_to: String,
    },
    CrossCrateOrCrossRepo,
    NearCloneDivergence,
    MethodWithReceiver,
    WholeFileMatch,
    NotAutoExtractable {
        detail: String,
    },
}

/// A structured Tier 2 refactoring plan and scaffold for non-mechanical seams.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ManualExtractionPlan {
    pub left: CodeUnitRef,
    pub right: CodeUnitRef,
    pub jaccard: f64,
    pub containment: f64,
    pub exact_ast_match: ExactMatchKind,
    pub reason: ManualPlanReason,
    pub suggested_signature: Option<String>,
    pub guidance: String,
}

/// Full deterministic output of [`plan_extractions`].
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ExtractionPlan {
    pub actions: Vec<ExtractionAction>,
    pub manual_plans: Vec<ManualExtractionPlan>,
}

/// Key uniquely identifying an indexed source file: `(repo_name, relative_path)`.
pub type SourceKey = (String, String);

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use crate::Analyzer;
    use crate::index::{AnalysisConfig, AnalysisReport, CrossRepoPolicy};

    fn analyze_and_plan(
        files: &[(&str, &str, &str)],
        extract_cfg: ExtractConfig,
    ) -> (AnalysisReport, ExtractionPlan, BTreeMap<SourceKey, String>) {
        let cfg = AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..Default::default()
        };
        let mut analyzer = Analyzer::new(cfg);
        let mut sources = BTreeMap::new();
        for (repo, path, src) in files {
            analyzer.ingest_source(repo, path, src);
            sources.insert(((*repo).to_owned(), (*path).to_owned()), (*src).to_owned());
        }
        let report = analyzer.finish();
        let plan = plan_extractions(&report, &sources, &extract_cfg);
        (report, plan, sources)
    }

    /// Render the full target module file of `action` (from an absent original).
    fn render_target(action: &ExtractionAction, target: &str) -> String {
        let edits: Vec<&FileEdit> = action.edits.iter().filter(|e| e.path == target).collect();
        apply_file_edits(None, &edits).unwrap()
    }

    fn target_module_chunk(plan: &ExtractionPlan) -> String {
        render_target(&plan.actions[0], "src/vein_shared.rs")
    }

    fn not_auto_detail(plan: &ExtractionPlan) -> &str {
        assert!(plan.actions.is_empty(), "{:?}", plan.actions);
        assert_eq!(plan.manual_plans.len(), 1, "{:?}", plan.manual_plans);
        match &plan.manual_plans[0].reason {
            ManualPlanReason::NotAutoExtractable { detail } => detail,
            other => panic!("unexpected reason: {other:?}"),
        }
    }

    fn shared_cfg() -> ExtractConfig {
        ExtractConfig {
            extract_to: Some("src/vein_shared.rs".to_owned()),
            ..ExtractConfig::default()
        }
    }

    #[test]
    fn same_file_strict_alpha_clone_produces_safe_delegate_edit() {
        let src = r#"pub fn sum_a(bytes: &[u8]) -> usize {
    let mut acc = 0usize;
    for b in bytes {
        acc = acc.wrapping_add(*b as usize);
    }
    acc
}

pub fn sum_b(raw: &[u8]) -> usize {
    let mut total = 0usize;
    for item in raw {
        total = total.wrapping_add(*item as usize);
    }
    total
}
"#;
        let (_, plan, sources) =
            analyze_and_plan(&[("demo", "src/lib.rs", src)], ExtractConfig::default());
        assert_eq!(plan.actions.len(), 1);
        assert!(plan.manual_plans.is_empty());
        assert_eq!(plan.actions[0].kind, ExtractionActionKind::SameFileDelegate);

        let refs: Vec<&FileEdit> = plan.actions[0].edits.iter().collect();
        let rewritten = apply_file_edits(
            sources
                .get(&("demo".to_owned(), "src/lib.rs".to_owned()))
                .map(String::as_str),
            &refs,
        )
        .unwrap();
        assert!(rewritten.contains("pub fn sum_b(raw: &[u8]) -> usize {\n    self::sum_a(raw)\n}"));
        assert!(syn::parse_file(&rewritten).is_ok());
    }

    #[test]
    fn literal_divergence_is_not_auto_rewritten_and_emits_manual_plan() {
        let src = r#"pub fn check_a(bytes: &[u8]) -> Result<usize, &'static str> {
    let mut acc = 0usize;
    for b in bytes {
        acc = acc.wrapping_add(*b as usize);
    }
    if acc == 0 { return Err("empty"); }
    Ok(acc)
}

pub fn check_b(raw: &[u8]) -> Result<usize, &'static str> {
    let mut total = 0usize;
    for item in raw {
        total = total.wrapping_add(*item as usize);
    }
    if total == 0 { return Err("missing"); }
    Ok(total)
}
"#;
        let (_, plan, _) =
            analyze_and_plan(&[("demo", "src/lib.rs", src)], ExtractConfig::default());
        assert!(plan.actions.is_empty());
        assert_eq!(plan.manual_plans.len(), 1);
        assert_eq!(
            plan.manual_plans[0].reason,
            ManualPlanReason::LiteralDivergence {
                differing_literals: vec![("\"empty\"".to_owned(), "\"missing\"".to_owned())]
            }
        );
    }

    #[test]
    fn different_method_calls_are_never_auto_delegated() {
        let src = r#"pub fn add_all(bytes: &[u8]) -> usize {
    let mut acc = 0usize;
    for b in bytes {
        acc = acc.wrapping_add(*b as usize);
    }
    acc
}

pub fn sub_all(raw: &[u8]) -> usize {
    let mut total = 0usize;
    for item in raw {
        total = total.wrapping_sub(*item as usize);
    }
    total
}
"#;
        let (_, plan, _) =
            analyze_and_plan(&[("demo", "src/lib.rs", src)], ExtractConfig::default());
        assert!(plan.actions.is_empty());
        assert_eq!(plan.manual_plans.len(), 1);
        assert!(matches!(
            plan.manual_plans[0].reason,
            ManualPlanReason::NearCloneDivergence
        ));
    }

    #[test]
    fn swapped_parameter_order_is_rejected_for_auto_delegation() {
        let src = r#"pub fn diff_ab(a: usize, b: usize) -> usize {
    let mut out = a.wrapping_sub(b);
    out = out.wrapping_add(a);
    out = out.wrapping_mul(b);
    out
}

pub fn diff_ba(a: usize, b: usize) -> usize {
    let mut out = b.wrapping_sub(a);
    out = out.wrapping_add(b);
    out = out.wrapping_mul(a);
    out
}
"#;
        let (_, plan, _) =
            analyze_and_plan(&[("demo", "src/lib.rs", src)], ExtractConfig::default());
        assert!(plan.actions.is_empty());
    }

    #[test]
    fn cluster_of_three_same_file_clones_delegates_cleanly_without_overlap() {
        let src = r#"pub fn f1(x: &[u8]) -> usize { let mut s = 0usize; for b in x { s += *b as usize; } s }
pub fn f2(y: &[u8]) -> usize { let mut t = 0usize; for c in y { t += *c as usize; } t }
pub fn f3(z: &[u8]) -> usize { let mut u = 0usize; for d in z { u += *d as usize; } u }
"#;
        let (_, plan, _) =
            analyze_and_plan(&[("demo", "src/lib.rs", src)], ExtractConfig::default());
        assert_eq!(plan.actions.len(), 2);
        let edits: Vec<&FileEdit> = plan.actions.iter().flat_map(|a| a.edits.iter()).collect();
        let rewritten = apply_file_edits(Some(src), &edits).unwrap();
        assert!(rewritten.contains("f1(y)"));
        assert!(rewritten.contains("f1(z)"));
        assert!(syn::parse_file(&rewritten).is_ok());
    }

    #[test]
    fn async_and_unsafe_functions_emit_valid_delegation() {
        let src = r#"pub async unsafe fn run_a(x: usize) -> usize {
    let mut acc = x;
    acc = acc.wrapping_add(1);
    acc = acc.wrapping_mul(2);
    acc
}

pub async unsafe fn run_b(y: usize) -> usize {
    let mut total = y;
    total = total.wrapping_add(1);
    total = total.wrapping_mul(2);
    total
}
"#;
        let (_, plan, _) =
            analyze_and_plan(&[("demo", "src/lib.rs", src)], ExtractConfig::default());
        assert_eq!(plan.actions.len(), 1);
        let edits: Vec<&FileEdit> = plan.actions[0].edits.iter().collect();
        let rewritten = apply_file_edits(Some(src), &edits).unwrap();
        assert!(rewritten.contains("unsafe { self::run_a(y) }.await"));
        assert!(syn::parse_file(&rewritten).is_ok());
    }

    #[test]
    fn cross_file_same_crate_extracts_to_target_module() {
        let lib_rs = "pub mod a;\npub mod b;\n";
        let a_rs = r#"pub fn sum_a(bytes: &[u8]) -> usize {
    let mut acc = 0usize;
    for b in bytes {
        acc = acc.wrapping_add(*b as usize);
    }
    acc
}
"#;
        let b_rs = r#"pub fn sum_b(raw: &[u8]) -> usize {
    let mut total = 0usize;
    for item in raw {
        total = total.wrapping_add(*item as usize);
    }
    total
}
"#;
        // Without extract_to -> Tier 2 plan recommending --extract-to
        let (_, plan_only, _) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", lib_rs),
                ("demo", "src/a.rs", a_rs),
                ("demo", "src/b.rs", b_rs),
            ],
            ExtractConfig::default(),
        );
        assert!(plan_only.actions.is_empty());
        assert_eq!(plan_only.manual_plans.len(), 1);
        assert!(matches!(
            plan_only.manual_plans[0].reason,
            ManualPlanReason::CrossFileNeedsTargetModule { .. }
        ));

        // With extract_to -> Tier 1 action creating src/vein_shared.rs + mod decl + 2 delegations
        let (_, plan_exec, _) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", lib_rs),
                ("demo", "src/a.rs", a_rs),
                ("demo", "src/b.rs", b_rs),
            ],
            ExtractConfig {
                extract_to: Some("src/vein_shared.rs".to_owned()),
                ..ExtractConfig::default()
            },
        );
        assert_eq!(plan_exec.actions.len(), 1);
        assert_eq!(
            plan_exec.actions[0].kind,
            ExtractionActionKind::SameCrateExtractToModule
        );
        // header + extracted fn + `mod` declaration + 2 delegations
        assert_eq!(plan_exec.actions[0].edits.len(), 5);
    }

    #[test]
    fn cross_file_extract_preserves_attributes_and_copies_only_referenced_uses() {
        let lib_rs = "pub mod a;\npub mod b;\n";
        let a_rs = r#"use std::collections::HashMap;
use std::mem;
use std::io::*;

/// Sums every byte into a keyed map.
#[inline]
#[cfg(not(any()))]
pub fn sum_a(bytes: &[u8]) -> usize {
    let mut acc: HashMap<u8, usize> = HashMap::new();
    for b in bytes {
        *acc.entry(*b).or_insert(0) += 1;
    }
    acc.len()
}
"#;
        let b_rs = r#"use std::collections::HashMap;
use std::mem;
use std::io::*;

/// Different docs are fine.
#[inline]
#[cfg(not(any()))]
pub fn sum_b(raw: &[u8]) -> usize {
    let mut total: HashMap<u8, usize> = HashMap::new();
    for item in raw {
        *total.entry(*item).or_insert(0) += 1;
    }
    total.len()
}
"#;
        let (_, plan, _) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", lib_rs),
                ("demo", "src/a.rs", a_rs),
                ("demo", "src/b.rs", b_rs),
            ],
            shared_cfg(),
        );
        assert_eq!(plan.actions.len(), 1, "{:?}", plan.manual_plans);
        let chunk = target_module_chunk(&plan);
        assert!(
            chunk.contains(
                "/// Sums every byte into a keyed map.\n#[inline]\n#[cfg(not(any()))]\npub(crate) fn sum_a("
            ),
            "{chunk}"
        );
        assert!(chunk.contains("use std::collections::HashMap;"), "{chunk}");
        assert!(!chunk.contains("mem"), "{chunk}");
        // Glob imports cannot be proven unused, so they are carried over.
        assert!(chunk.contains("use std::io::*;"), "{chunk}");
        assert!(syn::parse_file(&chunk).is_ok());
    }

    const SUM_WITH_N_A: &str = "pub fn sum_a(bytes: &[u8]) -> usize {\n    let mut acc = 0usize;\n    for b in bytes {\n        acc = acc.wrapping_add(*b as usize + N);\n    }\n    acc\n}\n";
    const SUM_WITH_N_B: &str = "pub fn sum_b(raw: &[u8]) -> usize {\n    let mut total = 0usize;\n    for item in raw {\n        total = total.wrapping_add(*item as usize + N);\n    }\n    total\n}\n";

    #[test]
    fn cross_file_names_imported_from_different_modules_are_rejected() {
        let lib_rs = "pub mod a;\npub mod b;\npub mod m1 { pub const N: usize = 1; }\npub mod m2 { pub const N: usize = 2; }\n";
        let a_rs = format!("use crate::m1::N;\n\n{SUM_WITH_N_A}");
        let b_rs = format!("use crate::m2::N;\n\n{SUM_WITH_N_B}");
        let (_, plan, _) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", lib_rs),
                ("demo", "src/a.rs", &a_rs),
                ("demo", "src/b.rs", &b_rs),
            ],
            shared_cfg(),
        );
        let detail = not_auto_detail(&plan);
        assert!(
            detail.contains("`N` resolves to `crate::m1::N`") && detail.contains("crate::m2::N"),
            "{detail}"
        );

        // Identical imports are fine and are carried into the target module.
        let b_same = format!("use crate::m1::N;\n\n{SUM_WITH_N_B}");
        let (_, plan, _) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", lib_rs),
                ("demo", "src/a.rs", &a_rs),
                ("demo", "src/b.rs", &b_same),
            ],
            shared_cfg(),
        );
        assert_eq!(plan.actions.len(), 1, "{:?}", plan.manual_plans);
        assert!(target_module_chunk(&plan).contains("use crate::m1::N;"));
    }

    #[test]
    fn cross_file_references_to_file_local_items_are_rejected() {
        let lib_rs = "pub mod a;\npub mod b;\n";
        let a_rs = format!("const N: usize = 1;\n\n{SUM_WITH_N_A}");
        let b_rs = format!("const N: usize = 1;\n\n{SUM_WITH_N_B}");
        let (_, plan, _) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", lib_rs),
                ("demo", "src/a.rs", &a_rs),
                ("demo", "src/b.rs", &b_rs),
            ],
            shared_cfg(),
        );
        assert!(not_auto_detail(&plan).contains("declared locally"));
    }

    #[test]
    fn cross_file_trait_imports_are_preserved_for_method_calls() {
        let lib_rs = "pub mod a;\npub mod b;\n";
        let body = |name: &str, r: &str, buf: &str| {
            format!(
                "use std::io::Read;\n\npub fn {name}({r}: &mut std::fs::File) -> usize {{\n    let mut {buf} = Vec::new();\n    let _ = {r}.read_to_end(&mut {buf});\n    {buf}.len().wrapping_add({buf}.capacity())\n}}\n"
            )
        };
        let a_rs = body("load_a", "file", "bytes");
        let b_rs = body("load_b", "handle", "data");
        let files = [
            ("demo", "src/lib.rs", lib_rs),
            ("demo", "src/a.rs", a_rs.as_str()),
            ("demo", "src/b.rs", b_rs.as_str()),
        ];
        let (_, plan, _) = analyze_and_plan(&files, shared_cfg());
        assert_eq!(plan.actions.len(), 1, "{:?}", plan.manual_plans);
        let chunk = target_module_chunk(&plan);
        assert!(chunk.contains("use std::io::Read;"), "{chunk}");
        assert!(syn::parse_file(&chunk).is_ok());

        // A trait import present in only one file may change method resolution.
        let b_without = b_rs.replace("use std::io::Read;\n", "use std::io::Write;\n");
        let files = [
            ("demo", "src/lib.rs", lib_rs),
            ("demo", "src/a.rs", a_rs.as_str()),
            ("demo", "src/b.rs", b_without.as_str()),
        ];
        let (_, plan, _) = analyze_and_plan(&files, shared_cfg());
        assert!(not_auto_detail(&plan).contains("trait imports that differ"));
    }

    #[test]
    fn parameter_shadowing_canonical_name_delegates_through_self_path() {
        let src = "pub fn a(x: u8) -> u8 {\n    let mut y = x;\n    y = y.wrapping_add(1);\n    y = y.wrapping_mul(3);\n    y\n}\n\npub fn b(a: u8) -> u8 {\n    let mut z = a;\n    z = z.wrapping_add(1);\n    z = z.wrapping_mul(3);\n    z\n}\n";
        let (_, plan, _) =
            analyze_and_plan(&[("demo", "src/lib.rs", src)], ExtractConfig::default());
        assert_eq!(plan.actions.len(), 1, "{:?}", plan.manual_plans);
        let edits: Vec<&FileEdit> = plan.actions[0].edits.iter().collect();
        let rewritten = apply_file_edits(Some(src), &edits).unwrap();
        assert!(rewritten.contains("pub fn b(a: u8) -> u8 {\n    self::a(a)\n}"), "{rewritten}");
        assert!(syn::parse_file(&rewritten).is_ok());
    }

    #[test]
    fn bom_prefixed_single_line_file_rewrites_cleanly() {
        let src = "\u{feff}pub fn f1(x: &[u8]) -> usize { let mut s = 0usize; for b in x { s += *b as usize; } s } pub fn f2(y: &[u8]) -> usize { let mut t = 0usize; for c in y { t += *c as usize; } t }\n";
        let (_, plan, _) =
            analyze_and_plan(&[("demo", "src/lib.rs", src)], ExtractConfig::default());
        assert_eq!(plan.actions.len(), 1, "{:?}", plan.manual_plans);
        let edits: Vec<&FileEdit> = plan.actions[0].edits.iter().collect();
        let rewritten = apply_file_edits(Some(src), &edits).unwrap();
        assert!(!rewritten.contains("}}"), "{rewritten}");
        assert!(rewritten.starts_with('\u{feff}'));
        assert!(rewritten.contains("self::f1(y)"), "{rewritten}");
        assert!(syn::parse_file(&rewritten).is_ok(), "{rewritten}");
    }

    #[test]
    fn unsafe_no_mangle_is_rejected_for_delegation_and_cross_file_extraction() {
        let fa = "#[unsafe(no_mangle)]\npub fn sum_a(bytes: &[u8]) -> usize {\n    let mut acc = 0usize;\n    for b in bytes {\n        acc = acc.wrapping_add(*b as usize);\n    }\n    acc\n}\n";
        let fb = fa.replace("sum_a", "sum_b").replace("bytes", "raw").replace("acc", "total");
        let same_file = format!("{fa}\n{fb}");
        let (_, plan, _) = analyze_and_plan(
            &[("demo", "src/lib.rs", same_file.as_str())],
            ExtractConfig::default(),
        );
        assert!(not_auto_detail(&plan).contains("allowlist"));

        let (_, plan, _) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", "pub mod a;\npub mod b;\n"),
                ("demo", "src/a.rs", fa),
                ("demo", "src/b.rs", fb.as_str()),
            ],
            shared_cfg(),
        );
        assert!(not_auto_detail(&plan).contains("allowlist"));
    }

    #[test]
    fn two_extractions_into_one_new_module_compose_for_every_subset() {
        let lib_rs = "pub mod a;\npub mod b;\npub mod c;\npub mod d;\n";
        let pair = |name: &str, x: &str, acc: &str, k: usize| {
            format!(
                "use std::collections::HashMap;\n\npub fn {name}({x}: &[u8]) -> usize {{\n    let mut {acc}: HashMap<u8, usize> = HashMap::new();\n    for b in {x} {{\n        *{acc}.entry(*b).or_insert({k}) += 1;\n    }}\n    {acc}.len()\n}}\n"
            )
        };
        let (a, b) = (pair("one_a", "xs", "m", 0), pair("one_b", "ys", "n", 0));
        let (c, d) = (pair("two_c", "zs", "p", 7), pair("two_d", "ws", "q", 7));
        let (_, plan, _) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", lib_rs),
                ("demo", "src/a.rs", &a),
                ("demo", "src/b.rs", &b),
                ("demo", "src/c.rs", &c),
                ("demo", "src/d.rs", &d),
            ],
            shared_cfg(),
        );
        assert_eq!(plan.actions.len(), 2, "{:?}", plan.manual_plans);
        let target = "src/vein_shared.rs";
        let subsets: [Vec<&ExtractionAction>; 3] = [
            vec![&plan.actions[0], &plan.actions[1]],
            vec![&plan.actions[0]],
            vec![&plan.actions[1]],
        ];
        for subset in subsets {
            let edits: Vec<&FileEdit> = subset
                .iter()
                .flat_map(|a| a.edits.iter())
                .filter(|e| e.path == target)
                .collect();
            let out = apply_file_edits(None, &edits).unwrap();
            assert!(out.starts_with("//! "), "{out}");
            assert_eq!(out.matches("//!").count(), 1, "{out}");
            assert_eq!(out.matches("use std::collections::HashMap;").count(), 1, "{out}");
            assert!(syn::parse_file(&out).is_ok(), "{out}");
        }
    }

    #[test]
    fn cross_file_extract_refuses_referenced_relative_import() {
        let lib_rs = "pub mod a;\npub mod b;\n";
        let a_rs = r#"use super::helpers::Scale;
use self::unused::Thing;

pub fn sum_a(bytes: &[u8]) -> usize {
    let mut acc = 0usize;
    for b in bytes {
        acc = acc.wrapping_add(Scale::apply(*b as usize));
    }
    acc
}
"#;
        let b_rs = r#"use crate::helpers::Scale;

pub fn sum_b(raw: &[u8]) -> usize {
    let mut total = 0usize;
    for item in raw {
        total = total.wrapping_add(Scale::apply(*item as usize));
    }
    total
}
"#;
        let (_, plan, _) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", lib_rs),
                ("demo", "src/a.rs", a_rs),
                ("demo", "src/b.rs", b_rs),
            ],
            ExtractConfig {
                extract_to: Some("src/vein_shared.rs".to_owned()),
                ..ExtractConfig::default()
            },
        );
        assert!(plan.actions.is_empty());
        assert_eq!(plan.manual_plans.len(), 1);
        let ManualPlanReason::NotAutoExtractable { detail } = &plan.manual_plans[0].reason else {
            panic!("unexpected reason: {:?}", plan.manual_plans[0].reason);
        };
        assert!(
            detail.contains("relative `super::`/`self::` import"),
            "{detail}"
        );
        assert!(detail.contains("super::helpers::Scale"), "{detail}");
    }

    #[test]
    fn cross_file_extract_skips_unreferenced_relative_import() {
        let lib_rs = "pub mod a;\npub mod b;\n";
        // A lowercase (module) import cannot provide trait methods; a PascalCase one may,
        // and is covered by `cross_file_trait_imports_are_preserved_for_method_calls`.
        let a_rs = r#"use super::helpers;

pub fn sum_a(bytes: &[u8]) -> usize {
    let mut acc = 0usize;
    for b in bytes {
        acc = acc.wrapping_add(*b as usize);
    }
    acc
}
"#;
        let b_rs = r#"pub fn sum_b(raw: &[u8]) -> usize {
    let mut total = 0usize;
    for item in raw {
        total = total.wrapping_add(*item as usize);
    }
    total
}
"#;
        let (_, plan, _) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", lib_rs),
                ("demo", "src/a.rs", a_rs),
                ("demo", "src/b.rs", b_rs),
            ],
            ExtractConfig {
                extract_to: Some("src/vein_shared.rs".to_owned()),
                ..ExtractConfig::default()
            },
        );
        assert_eq!(plan.actions.len(), 1, "{:?}", plan.manual_plans);
        let chunk = target_module_chunk(&plan);
        assert!(!chunk.contains("use "), "{chunk}");
    }

    #[test]
    fn overlapping_grouped_and_flat_uses_dedup_cleanly_across_actions_and_existing_target() {
        let lib_rs = "pub mod a;\npub mod b;\npub mod c;\npub mod d;\npub mod vein_shared;\n";
        let a_rs = r#"use std::collections::HashMap;
pub fn count_a(bytes: &[u8]) -> usize {
    let mut m: HashMap<u8, usize> = HashMap::new();
    for b in bytes { *m.entry(*b).or_insert(0) += 1; }
    m.len().wrapping_add(bytes.len())
}
"#;
        let b_rs = r#"use std::collections::HashMap;
pub fn count_b(raw: &[u8]) -> usize {
    let mut t: HashMap<u8, usize> = HashMap::new();
    for x in raw { *t.entry(*x).or_insert(0) += 1; }
    t.len().wrapping_add(raw.len())
}
"#;
        let c_rs = r#"use std::collections::{BTreeMap, HashMap};
pub fn both_a(bytes: &[u8]) -> usize {
    let mut h: HashMap<u8, usize> = HashMap::new();
    let mut b: BTreeMap<u8, usize> = BTreeMap::new();
    for x in bytes { *h.entry(*x).or_insert(0) += 1; *b.entry(*x).or_insert(0) += 1; }
    h.len().wrapping_add(b.len())
}
"#;
        let d_rs = r#"use std::collections::{BTreeMap, HashMap};
pub fn both_b(raw: &[u8]) -> usize {
    let mut m1: HashMap<u8, usize> = HashMap::new();
    let mut m2: BTreeMap<u8, usize> = BTreeMap::new();
    for y in raw { *m1.entry(*y).or_insert(0) += 1; *m2.entry(*y).or_insert(0) += 1; }
    m1.len().wrapping_add(m2.len())
}
"#;
        // 1. New target module: flattened single-leaf `use` lines deduplicate `HashMap`.
        let (_, plan_new, _) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", "pub mod a;\npub mod b;\npub mod c;\npub mod d;\n"),
                ("demo", "src/a.rs", a_rs),
                ("demo", "src/b.rs", b_rs),
                ("demo", "src/c.rs", c_rs),
                ("demo", "src/d.rs", d_rs),
            ],
            shared_cfg(),
        );
        assert_eq!(plan_new.actions.len(), 2, "{:?}", plan_new.manual_plans);
        let all_target_edits: Vec<&FileEdit> = plan_new
            .actions
            .iter()
            .flat_map(|a| a.edits.iter())
            .filter(|e| e.path == "src/vein_shared.rs")
            .collect();
        let rendered = apply_file_edits(None, &all_target_edits).unwrap();
        assert_eq!(rendered.matches("use std::collections::HashMap;").count(), 1, "{rendered}");
        assert_eq!(rendered.matches("use std::collections::BTreeMap;").count(), 1, "{rendered}");
        assert!(syn::parse_file(&rendered).is_ok(), "{rendered}");

        // 2. Existing target module with grouped `use` omits already-imported leaves.
        let existing_shared = "#![allow(\n    dead_code,\n)]\nuse std::collections::{BTreeMap, HashMap};\n\npub(crate) fn keep() {}\n";
        let (_, plan_existing, _) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", lib_rs),
                ("demo", "src/a.rs", a_rs),
                ("demo", "src/b.rs", b_rs),
                ("demo", "src/vein_shared.rs", existing_shared),
            ],
            shared_cfg(),
        );
        assert_eq!(plan_existing.actions.len(), 1, "{:?}", plan_existing.manual_plans);
        let edits: Vec<&FileEdit> = plan_existing.actions[0]
            .edits
            .iter()
            .filter(|e| e.path == "src/vein_shared.rs")
            .collect();
        let rendered = apply_file_edits(Some(existing_shared), &edits).unwrap();
        assert_eq!(rendered.matches("HashMap").count(), 3, "{rendered}"); // 1 in existing use, 2 in count_a body
        assert!(!rendered.contains("use std::collections::HashMap;"), "{rendered}");
        assert!(syn::parse_file(&rendered).is_ok(), "{rendered}");

        // 3. Conflicting import path in existing target falls back safely to a manual plan.
        let conflicting_shared = "use crate::custom::HashMap;\n\npub(crate) fn keep() {}\n";
        let (_, plan_conflict, _) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", lib_rs),
                ("demo", "src/a.rs", a_rs),
                ("demo", "src/b.rs", b_rs),
                ("demo", "src/vein_shared.rs", conflicting_shared),
            ],
            shared_cfg(),
        );
        let detail = not_auto_detail(&plan_conflict);
        assert!(detail.contains("HashMap"), "{detail}");
    }

    #[test]
    fn cross_file_where_clause_free_type_head_conflict_is_rejected() {
        let lib_rs = "pub mod m1;\npub mod m2;\npub mod a;\npub mod b;\n";
        let a_rs = r#"use crate::m1::Tag;
use crate::m1::Check;

pub fn check_a<T>(_x: T) -> usize
where
    Tag: Check<T>,
{
    let mut acc = 1usize;
    acc = acc + 2;
    acc = acc * 3;
    acc = acc + 4;
    acc = acc * 5;
    acc
}
"#;
        let b_rs = r#"use crate::m2::Tag;
use crate::m1::Check;

pub fn check_b<T>(_y: T) -> usize
where
    Tag: Check<T>,
{
    let mut total = 1usize;
    total = total + 2;
    total = total * 3;
    total = total + 4;
    total = total * 5;
    total
}
"#;
        let (_, plan, _) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", lib_rs),
                ("demo", "src/a.rs", a_rs),
                ("demo", "src/b.rs", b_rs),
            ],
            shared_cfg(),
        );
        let detail = not_auto_detail(&plan);
        assert!(detail.contains("`Tag`"), "{detail}");
    }

    #[test]
    fn legacy_extract_config_json_still_parses_and_new_policies_use_kebab_names() {
        let legacy: ExtractConfig =
            serde_json::from_str(r#"{"extract_to":"src/vein_shared.rs","inline_private":"inline-single-file-private"}"#)
                .unwrap();
        assert_eq!(legacy.cross_crate, CrossCrateExtraction::Disabled);
        assert_eq!(legacy.inline_private, PrivateInlinePolicy::InlineSingleFilePrivate);

        let opted_in: ExtractConfig = serde_json::from_str(
            r#"{"extract_to":null,"inline_private":"inline-cross-file-private","cross_crate":"enabled"}"#,
        )
        .unwrap();
        assert_eq!(opted_in.cross_crate, CrossCrateExtraction::Enabled);
        assert_eq!(opted_in.inline_private, PrivateInlinePolicy::InlineCrossFilePrivate);
    }

    #[test]
    fn cross_file_inline_policy_also_inlines_same_file_private_duplicates() {
        let src = "fn sum_a(bytes: &[u8]) -> usize {\n    let mut acc = 0usize;\n    for b in bytes {\n        acc = acc.wrapping_add(*b as usize);\n    }\n    acc\n}\n\nfn sum_b(raw: &[u8]) -> usize {\n    let mut total = 0usize;\n    for item in raw {\n        total = total.wrapping_add(*item as usize);\n    }\n    total\n}\n\npub fn caller() -> usize {\n    sum_b(&[1, 2, 3])\n}\n";
        let cfg = ExtractConfig {
            inline_private: PrivateInlinePolicy::InlineCrossFilePrivate,
            ..ExtractConfig::default()
        };
        let (_, plan, _) = analyze_and_plan(&[("demo", "src/lib.rs", src)], cfg);
        assert_eq!(plan.actions.len(), 1, "{:?}", plan.manual_plans);
        assert_eq!(plan.actions[0].kind, ExtractionActionKind::InlineAndRemovePrivate);
        let edits: Vec<&FileEdit> = plan.actions[0].edits.iter().collect();
        let rewritten = apply_file_edits(Some(src), &edits).unwrap();
        assert!(!rewritten.contains("fn sum_b"), "{rewritten}");
        assert!(rewritten.contains("sum_a(&[1, 2, 3])"), "{rewritten}");
    }

    #[test]
    fn cross_file_cluster_and_inline_policy_compose_through_the_public_entry_point() {
        let lib_rs = "pub mod a;\npub mod b;\npub mod c;\n";
        let file = |name: &str, x: &str, caller: &str| {
            format!(
                "fn {name}({x}: &[u8]) -> usize {{\n    let mut acc = 0usize;\n    for b in {x} {{\n        acc = acc.wrapping_add(*b as usize);\n    }}\n    acc\n}}\n\npub fn {caller}() -> usize {{\n    {name}(&[7])\n}}\n"
            )
        };
        let (a, b, c) = (file("sum_a", "xs", "ca"), file("sum_b", "ys", "cb"), file("sum_c", "zs", "cc"));
        let cfg = ExtractConfig {
            inline_private: PrivateInlinePolicy::InlineCrossFilePrivate,
            ..shared_cfg()
        };
        let (_, plan, sources) = analyze_and_plan(
            &[
                ("demo", "src/lib.rs", lib_rs),
                ("demo", "src/a.rs", &a),
                ("demo", "src/b.rs", &b),
                ("demo", "src/c.rs", &c),
            ],
            cfg,
        );
        assert_eq!(plan.actions.len(), 1, "{:?}", plan.manual_plans);
        assert!(
            plan.manual_plans.iter().all(|p| !p.left.symbol.starts_with("sum_")),
            "{:?}",
            plan.manual_plans
        );
        for path in ["src/a.rs", "src/b.rs", "src/c.rs"] {
            let edits: Vec<&FileEdit> =
                plan.actions[0].edits.iter().filter(|e| e.path == path).collect();
            let original = sources.get(&("demo".to_owned(), path.to_owned())).map(String::as_str);
            let out = apply_file_edits(original, &edits).unwrap();
            assert!(out.contains("crate::vein_shared::sum_a(&[7])"), "{out}");
            assert!(!out.contains("fn sum_"), "{out}");
            assert!(syn::parse_file(&out).is_ok());
        }
        assert_eq!(target_module_chunk(&plan).matches("fn ").count(), 1);
    }
}
