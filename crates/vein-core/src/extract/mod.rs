//! Pure, zero-I/O layered extraction and refactoring planner for `vein-core`.
//!
//! Tier 1 (Auto-applicable mechanical edits):
//! - Same-file exact alpha-equivalent top-level `Item::Fn` clones -> delegate duplicate
//!   function body to the canonical function (preserving all external callers).
//! - Cross-file same-crate exact alpha-equivalent top-level `Item::Fn` clones when an
//!   explicit `extract_to` target module is configured -> extract shared `pub(crate) fn`
//!   into the target module, wire `mod <name>;` in the crate root if needed, and delegate
//!   both call sites.
//!
//! Tier 2 (Structured manual plans & scaffolds):
//! - Literal-only divergences (suggesting concrete parameterization), near-clones,
//!   cross-file clones without `extract_to`, cross-crate/cross-repo seams, `impl` methods,
//!   and whole-file matches.
//!
//! Module layout:
//! - [`equivalence`]: scope-aware strict alpha-equivalence checking.
//! - [`edits`]: byte-addressed edit application and source slicing helpers.
//! - [`planner`]: match triage, canonical root selection, and action construction.
//! - [`diff`]: unified diff previews.

mod diff;
mod edits;
mod equivalence;
mod planner;

use crate::index::{CodeUnitRef, ExactMatchKind};

pub use diff::render_unified_diff;
pub use edits::apply_file_edits;
pub use planner::plan_extractions;

/// Configuration for the layered extraction planner (no bare booleans).
#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct ExtractConfig {
    /// Optional crate-relative target module path for cross-file same-crate extractions
    /// (e.g. `"src/vein_shared.rs"` or `"crates/foo/src/vein_shared.rs"`).
    pub extract_to: Option<String>,
}

/// Kind of automatic extraction action.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ExtractionActionKind {
    SameFileDelegate,
    SameCrateExtractToModule,
}

/// How a single file edit should be applied.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FileEditKind {
    ReplaceSpan,
    CreateOrAppendFile,
    EnsureLine,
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

    fn target_module_chunk(plan: &ExtractionPlan) -> &str {
        plan.actions[0]
            .edits
            .iter()
            .find(|e| e.kind == FileEditKind::CreateOrAppendFile)
            .map(|e| e.replacement.as_str())
            .expect("target module edit")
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
        assert!(rewritten.contains("pub fn sum_b(raw: &[u8]) -> usize {\n    sum_a(raw)\n}"));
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
            ManualPlanReason::NotAutoExtractable { .. }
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
        assert!(rewritten.contains("unsafe { run_a(y) }.await"));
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
            },
        );
        assert_eq!(plan_exec.actions.len(), 1);
        assert_eq!(
            plan_exec.actions[0].kind,
            ExtractionActionKind::SameCrateExtractToModule
        );
        assert_eq!(plan_exec.actions[0].edits.len(), 4);
    }

    #[test]
    fn cross_file_extract_preserves_attributes_and_copies_only_referenced_uses() {
        let lib_rs = "pub mod a;\npub mod b;\n";
        let a_rs = r#"use std::collections::{BTreeMap, HashMap};
use std::fmt::Display;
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
            ExtractConfig {
                extract_to: Some("src/vein_shared.rs".to_owned()),
            },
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
        assert!(!chunk.contains("BTreeMap"), "{chunk}");
        assert!(!chunk.contains("Display"), "{chunk}");
        // Glob imports cannot be proven unused, so they are carried over.
        assert!(chunk.contains("use std::io::*;"), "{chunk}");
        assert!(syn::parse_file(chunk).is_ok());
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
        let a_rs = r#"use super::helpers::Unused;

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
            },
        );
        assert_eq!(plan.actions.len(), 1, "{:?}", plan.manual_plans);
        let chunk = target_module_chunk(&plan);
        assert!(!chunk.contains("use "), "{chunk}");
    }
}
