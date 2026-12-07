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

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use proc_macro2::{LineColumn, TokenStream, TokenTree};
use quote::ToTokens;
use syn::visit::Visit;

use crate::index::{AnalysisReport, CloneMatch, CodeUnitRef, ExactMatchKind};
use crate::normalize::UnitKind;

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

/// Plan safe Tier 1 mechanical extractions and Tier 2 manual refactoring plans.
///
/// `sources` maps `(repo, relative_path)` to UTF-8 file contents.
pub fn plan_extractions(
    report: &AnalysisReport,
    sources: &BTreeMap<SourceKey, String>,
    config: &ExtractConfig,
) -> ExtractionPlan {
    let mut parsed_files: HashMap<SourceKey, syn::File> = HashMap::new();
    for (key, src) in sources {
        if let Ok(file) = syn::parse_file(src) {
            parsed_files.insert(key.clone(), file);
        }
    }

    let mut actions = Vec::new();
    let mut manual_plans = Vec::new();

    // Track units already rewritten to delegate to a canonical root so clusters
    // produce a clean star topology without overlapping byte spans.
    let mut delegated_to: HashMap<UnitIdentity, CodeUnitRef> = HashMap::new();
    // Track functions already extracted into a target module in this plan so we don't
    // emit duplicate definitions in the same target module.
    let mut planned_extracted_names: HashSet<(String, String, String)> = HashSet::new();

    // Process exact matches in deterministic earliest-site order so clusters naturally
    // form a flat star topology pointing to the earliest/most-visible canonical function.
    let mut match_indices: Vec<usize> = (0..report.matches.len()).collect();
    match_indices.sort_by(|&a, &b| {
        let ma = &report.matches[a];
        let mb = &report.matches[b];
        let key_a = (
            ma.exact_ast_match != ExactMatchKind::ExactNormalizedAst,
            ma.left.repo.as_str().min(ma.right.repo.as_str()),
            ma.left.path.as_str().min(ma.right.path.as_str()),
            ma.left.start_line.min(ma.right.start_line),
            ma.left.start_line.max(ma.right.start_line),
        );
        let key_b = (
            mb.exact_ast_match != ExactMatchKind::ExactNormalizedAst,
            mb.left.repo.as_str().min(mb.right.repo.as_str()),
            mb.left.path.as_str().min(mb.right.path.as_str()),
            mb.left.start_line.min(mb.right.start_line),
            mb.left.start_line.max(mb.right.start_line),
        );
        key_a.cmp(&key_b).then_with(|| a.cmp(&b))
    });

    for idx in match_indices {
        let m = &report.matches[idx];
        match m.kind {
            UnitKind::File => {
                manual_plans.push(build_manual_plan(
                    m,
                    ManualPlanReason::WholeFileMatch,
                    None,
                    "Consolidate duplicated module logic into a shared module or crate.".to_owned(),
                ));
                continue;
            }
            UnitKind::Method => {
                manual_plans.push(build_manual_plan(
                    m,
                    ManualPlanReason::MethodWithReceiver,
                    None,
                    "Extract shared method logic into a trait default method or free helper function taking shared fields.".to_owned(),
                ));
                continue;
            }
            UnitKind::Function | UnitKind::Block => {}
        }

        if m.exact_ast_match != ExactMatchKind::ExactNormalizedAst {
            let sig = lookup_fn_signature(&m.left, &parsed_files);
            manual_plans.push(build_manual_plan(
                m,
                ManualPlanReason::NearCloneDivergence,
                sig,
                format!(
                    "Near-clone (Jaccard={:.2}, Containment={:.2}): inspect diverging branches and parameterize differences before extracting a shared helper.",
                    m.jaccard, m.containment
                ),
            ));
            continue;
        }

        // Cross-repo seams are always Tier 2 plans (require shared crate / Cargo.toml wiring).
        if m.left.repo != m.right.repo {
            let sig = lookup_fn_signature(&m.left, &parsed_files);
            manual_plans.push(build_manual_plan(
                m,
                ManualPlanReason::CrossCrateOrCrossRepo,
                sig,
                format!(
                    "Cross-repo seam between `{}` and `{}`: extract into a shared crate (e.g. a common workspace/dependency crate) and replace both implementations with calls.",
                    m.left.repo, m.right.repo
                ),
            ));
            continue;
        }

        // Resolve transitive canonical roots; if both sides already belong to the
        // same equivalence component, skip to prevent cycles or overlapping edits.
        let left_root = resolve_root(&m.left, &delegated_to);
        let right_root = resolve_root(&m.right, &delegated_to);
        if UnitIdentity::from_ref(&left_root) == UnitIdentity::from_ref(&right_root) {
            continue;
        }

        let (canonical_ref, duplicate_ref) =
            choose_canonical_and_duplicate(&left_root, &right_root, &parsed_files);
        let dup_id = UnitIdentity::from_ref(&duplicate_ref);
        if delegated_to.contains_key(&dup_id) {
            continue;
        }

        let left_key = (canonical_ref.repo.clone(), canonical_ref.path.clone());
        let right_key = (duplicate_ref.repo.clone(), duplicate_ref.path.clone());
        let (Some(canon_file), Some(dup_file), Some(canon_src), Some(dup_src)) = (
            parsed_files.get(&left_key),
            parsed_files.get(&right_key),
            sources.get(&left_key),
            sources.get(&right_key),
        ) else {
            manual_plans.push(build_manual_plan(
                m,
                ManualPlanReason::NotAutoExtractable {
                    detail: "source file unavailable or failed to parse".to_owned(),
                },
                None,
                "Inspect and refactor manually.".to_owned(),
            ));
            continue;
        };

        let (Some(canon_fn), Some(dup_fn)) = (
            find_top_level_fn(canon_file, &canonical_ref),
            find_top_level_fn(dup_file, &duplicate_ref),
        ) else {
            manual_plans.push(build_manual_plan(
                m,
                ManualPlanReason::NotAutoExtractable {
                    detail: "one or both functions are nested inside a submodule or block rather than top-level items".to_owned(),
                },
                None,
                "Move nested helper to module scope before extracting.".to_owned(),
            ));
            continue;
        };

        match check_strict_alpha_equivalence(canon_fn, dup_fn) {
            EquivalenceCheck::StrictMatch => {}
            EquivalenceCheck::LiteralOnlyDivergence(diffs) => {
                let sig = Some(format_signature_scaffold(canon_fn));
                let diff_summary = diffs
                    .iter()
                    .take(4)
                    .map(|(l, r)| format!("{l} vs {r}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                manual_plans.push(build_manual_plan(
                    m,
                    ManualPlanReason::LiteralDivergence {
                        differing_literals: diffs,
                    },
                    sig,
                    format!(
                        "Identical AST except literals ({diff_summary}): extract a shared helper parameterized over the differing literal values."
                    ),
                ));
                continue;
            }
            EquivalenceCheck::NotEquivalent(reason) => {
                let sig = Some(format_signature_scaffold(canon_fn));
                manual_plans.push(build_manual_plan(
                    m,
                    ManualPlanReason::NotAutoExtractable { detail: reason.clone() },
                    sig,
                    format!("Skipped auto-rewrite ({reason}); review and extract manually."),
                ));
                continue;
            }
        }

        // Case 1: Same file -> rewrite duplicate body to delegate to canonical function.
        if canonical_ref.path == duplicate_ref.path {
            match build_same_file_delegate_action(
                actions.len() + 1,
                &canonical_ref,
                &duplicate_ref,
                canon_fn,
                dup_fn,
                dup_src,
            ) {
                Ok(action) => {
                    delegated_to.insert(dup_id, canonical_ref.clone());
                    actions.push(action);
                }
                Err(detail) => {
                    manual_plans.push(build_manual_plan(
                        m,
                        ManualPlanReason::NotAutoExtractable { detail: detail.clone() },
                        Some(format_signature_scaffold(canon_fn)),
                        format!("Skipped auto-rewrite ({detail})."),
                    ));
                }
            }
            continue;
        }

        // Case 2: Different files in the same repo.
        let Some((crate_prefix_a, _)) = split_crate_src_prefix(&canonical_ref.path) else {
            manual_plans.push(build_manual_plan(
                m,
                ManualPlanReason::CrossCrateOrCrossRepo,
                Some(format_signature_scaffold(canon_fn)),
                "Files do not share a standard `src/` crate layout; extract manually.".to_owned(),
            ));
            continue;
        };
        let Some((crate_prefix_b, _)) = split_crate_src_prefix(&duplicate_ref.path) else {
            manual_plans.push(build_manual_plan(
                m,
                ManualPlanReason::CrossCrateOrCrossRepo,
                Some(format_signature_scaffold(canon_fn)),
                "Files do not share a standard `src/` crate layout; extract manually.".to_owned(),
            ));
            continue;
        };

        if crate_prefix_a != crate_prefix_b {
            manual_plans.push(build_manual_plan(
                m,
                ManualPlanReason::CrossCrateOrCrossRepo,
                Some(format_signature_scaffold(canon_fn)),
                format!(
                    "Functions are in different workspace crates (`{crate_prefix_a}` vs `{crate_prefix_b}`): extract into a shared crate."
                ),
            ));
            continue;
        }

        let suggested_target = format!("{crate_prefix_a}src/vein_shared.rs");
        let Some(extract_to_raw) = config.extract_to.as_deref() else {
            manual_plans.push(build_manual_plan(
                m,
                ManualPlanReason::CrossFileNeedsTargetModule {
                    suggested_extract_to: suggested_target.clone(),
                },
                Some(format_signature_scaffold(canon_fn)),
                format!(
                    "Strict alpha-equivalent clone across files in the same crate; re-run with `--extract-to {suggested_target}` to auto-extract."
                ),
            ));
            continue;
        };

        let extract_to = resolve_extract_target(crate_prefix_a, extract_to_raw);
        match build_same_crate_module_action(
            actions.len() + 1,
            &canonical_ref,
            &duplicate_ref,
            canon_fn,
            dup_fn,
            canon_file,
            canon_src,
            dup_src,
            crate_prefix_a,
            &extract_to,
            sources,
            &mut planned_extracted_names,
        ) {
            Ok(action) => {
                delegated_to.insert(UnitIdentity::from_ref(&canonical_ref), canonical_ref.clone());
                delegated_to.insert(dup_id, canonical_ref.clone());
                actions.push(action);
            }
            Err(detail) => {
                manual_plans.push(build_manual_plan(
                    m,
                    ManualPlanReason::NotAutoExtractable { detail: detail.clone() },
                    Some(format_signature_scaffold(canon_fn)),
                    format!("Skipped cross-file auto-extract ({detail})."),
                ));
            }
        }
    }

    ExtractionPlan {
        actions,
        manual_plans,
    }
}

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
        if edit.end_byte > content.len() || edit.start_byte > edit.end_byte {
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

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct UnitIdentity {
    repo: String,
    path: String,
    symbol: String,
    start_line: usize,
}

impl UnitIdentity {
    fn from_ref(u: &CodeUnitRef) -> Self {
        Self {
            repo: u.repo.clone(),
            path: u.path.clone(),
            symbol: u.symbol.clone(),
            start_line: u.start_line,
        }
    }
}

fn resolve_root(
    unit: &CodeUnitRef,
    delegated_to: &HashMap<UnitIdentity, CodeUnitRef>,
) -> CodeUnitRef {
    let mut current = unit.clone();
    let mut visited = HashSet::new();
    while visited.insert(UnitIdentity::from_ref(&current)) {
        match delegated_to.get(&UnitIdentity::from_ref(&current)) {
            Some(parent) => current = parent.clone(),
            None => break,
        }
    }
    current
}

fn choose_canonical_and_duplicate(
    left: &CodeUnitRef,
    right: &CodeUnitRef,
    parsed_files: &HashMap<SourceKey, syn::File>,
) -> (CodeUnitRef, CodeUnitRef) {
    let left_vis = visibility_rank(left, parsed_files);
    let right_vis = visibility_rank(right, parsed_files);
    if right_vis > left_vis {
        return (right.clone(), left.clone());
    }
    if left_vis > right_vis {
        return (left.clone(), right.clone());
    }

    // Stable tie-breaker: earlier path, then earlier line.
    if (right.path.as_str(), right.start_line) < (left.path.as_str(), left.start_line) {
        (right.clone(), left.clone())
    } else {
        (left.clone(), right.clone())
    }
}

fn visibility_rank(u: &CodeUnitRef, parsed_files: &HashMap<SourceKey, syn::File>) -> u8 {
    let key = (u.repo.clone(), u.path.clone());
    let Some(file) = parsed_files.get(&key) else {
        return 0;
    };
    let Some(func) = find_top_level_fn(file, u) else {
        return 0;
    };
    match &func.vis {
        syn::Visibility::Public(_) => 2,
        syn::Visibility::Restricted(_) => 1,
        syn::Visibility::Inherited => 0,
    }
}

fn find_top_level_fn<'a>(file: &'a syn::File, u: &CodeUnitRef) -> Option<&'a syn::ItemFn> {
    for item in &file.items {
        if let syn::Item::Fn(f) = item
            && f.sig.ident == u.symbol
            && f.sig.ident.span().start().line == u.start_line
        {
            return Some(f);
        }
    }
    None
}

fn lookup_fn_signature(
    u: &CodeUnitRef,
    parsed_files: &HashMap<SourceKey, syn::File>,
) -> Option<String> {
    let file = parsed_files.get(&(u.repo.clone(), u.path.clone()))?;
    let func = find_top_level_fn(file, u)?;
    Some(format_signature_scaffold(func))
}

fn format_signature_scaffold(func: &syn::ItemFn) -> String {
    func.sig.to_token_stream().to_string()
}

fn build_manual_plan(
    m: &CloneMatch,
    reason: ManualPlanReason,
    suggested_signature: Option<String>,
    guidance: String,
) -> ManualExtractionPlan {
    ManualExtractionPlan {
        left: m.left.clone(),
        right: m.right.clone(),
        jaccard: m.jaccard,
        containment: m.containment,
        exact_ast_match: m.exact_ast_match,
        reason,
        suggested_signature,
        guidance,
    }
}

enum EquivalenceCheck {
    StrictMatch,
    LiteralOnlyDivergence(Vec<(String, String)>),
    NotEquivalent(String),
}

fn non_doc_attrs(attrs: &[syn::Attribute]) -> Vec<String> {
    attrs
        .iter()
        .filter(|a| !a.path().is_ident("doc"))
        .map(|a| a.to_token_stream().to_string())
        .collect()
}

fn has_blocked_attr(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("test")
            || a.path().is_ident("bench")
            || a.path().is_ident("no_mangle")
            || a.path().is_ident("export_name")
    })
}

fn extract_simple_params(sig: &syn::Signature) -> Result<Vec<(String, String)>, String> {
    let mut params = Vec::new();
    for input in &sig.inputs {
        match input {
            syn::FnArg::Receiver(_) => {
                return Err("function takes a `self` receiver".to_owned());
            }
            syn::FnArg::Typed(pat_ty) => {
                let syn::Pat::Ident(pat_ident) = pat_ty.pat.as_ref() else {
                    return Err("parameter uses a destructuring pattern".to_owned());
                };
                if pat_ident.by_ref.is_some() || pat_ident.subpat.is_some() {
                    return Err("parameter uses `ref` or `@` subpattern".to_owned());
                }
                params.push((
                    pat_ident.ident.to_string(),
                    pat_ty.ty.to_token_stream().to_string(),
                ));
            }
        }
    }
    Ok(params)
}

fn has_impl_trait_in_inputs(sig: &syn::Signature) -> bool {
    struct ImplTraitFinder(bool);
    impl<'ast> Visit<'ast> for ImplTraitFinder {
        fn visit_type_impl_trait(&mut self, _: &'ast syn::TypeImplTrait) {
            self.0 = true;
        }
    }
    let mut finder = ImplTraitFinder(false);
    for input in &sig.inputs {
        finder.visit_fn_arg(input);
    }
    finder.0
}

fn check_strict_alpha_equivalence(left: &syn::ItemFn, right: &syn::ItemFn) -> EquivalenceCheck {
    if has_blocked_attr(&left.attrs) || has_blocked_attr(&right.attrs) {
        return EquivalenceCheck::NotEquivalent(
            "test, bench, or FFI-exported functions are excluded from auto-delegation".to_owned(),
        );
    }
    if non_doc_attrs(&left.attrs) != non_doc_attrs(&right.attrs) {
        return EquivalenceCheck::NotEquivalent(
            "non-doc attributes differ between candidate functions".to_owned(),
        );
    }
    if left.sig.constness.is_some() != right.sig.constness.is_some()
        || left.sig.asyncness.is_some() != right.sig.asyncness.is_some()
        || left.sig.unsafety.is_some() != right.sig.unsafety.is_some()
        || left.sig.variadic.is_some() != right.sig.variadic.is_some()
        || left.sig.abi.to_token_stream().to_string() != right.sig.abi.to_token_stream().to_string()
    {
        return EquivalenceCheck::NotEquivalent(
            "function modifiers (`const`/`async`/`unsafe`/`extern`) differ".to_owned(),
        );
    }
    if left.sig.generics.to_token_stream().to_string()
        != right.sig.generics.to_token_stream().to_string()
        || left
            .sig
            .generics
            .where_clause
            .to_token_stream()
            .to_string()
            != right
                .sig
                .generics
                .where_clause
                .to_token_stream()
                .to_string()
    {
        return EquivalenceCheck::NotEquivalent(
            "generic parameters or `where` clauses differ".to_owned(),
        );
    }
    if left.sig.output.to_token_stream().to_string()
        != right.sig.output.to_token_stream().to_string()
    {
        return EquivalenceCheck::NotEquivalent("return types differ".to_owned());
    }

    let left_params = match extract_simple_params(&left.sig) {
        Ok(p) => p,
        Err(e) => return EquivalenceCheck::NotEquivalent(e),
    };
    let right_params = match extract_simple_params(&right.sig) {
        Ok(p) => p,
        Err(e) => return EquivalenceCheck::NotEquivalent(e),
    };
    if left_params.len() != right_params.len() {
        return EquivalenceCheck::NotEquivalent("parameter counts differ".to_owned());
    }
    for ((_, l_ty), (_, r_ty)) in left_params.iter().zip(&right_params) {
        if l_ty != r_ty {
            return EquivalenceCheck::NotEquivalent(format!(
                "parameter types differ (`{l_ty}` vs `{r_ty}`)"
            ));
        }
    }

    let left_norm = strict_normalize_body(left, &left_params);
    let right_norm = strict_normalize_body(right, &right_params);

    if left_norm.tokens_with_literals == right_norm.tokens_with_literals {
        return EquivalenceCheck::StrictMatch;
    }

    if left_norm.tokens_without_literals == right_norm.tokens_without_literals {
        let mut diffs = Vec::new();
        for (l, r) in left_norm.literals.iter().zip(&right_norm.literals) {
            if l != r {
                diffs.push((l.clone(), r.clone()));
            }
        }
        if !diffs.is_empty() {
            return EquivalenceCheck::LiteralOnlyDivergence(diffs);
        }
    }

    EquivalenceCheck::NotEquivalent(
        "free identifiers, method calls, or control flow differ under strict alpha-equivalence"
            .to_owned(),
    )
}

struct StrictNormalizedBody {
    tokens_with_literals: Vec<String>,
    tokens_without_literals: Vec<String>,
    literals: Vec<String>,
}

struct BoundLocalCollector {
    bound: HashSet<String>,
    pinned: HashSet<String>,
}

impl<'ast> Visit<'ast> for BoundLocalCollector {
    fn visit_pat_ident(&mut self, node: &'ast syn::PatIdent) {
        let name = node.ident.to_string();
        // Exclude PascalCase names (unit enum variants / constants in patterns).
        if !name.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
            self.bound.insert(name);
        }
        syn::visit::visit_pat_ident(self, node);
    }

    fn visit_field_value(&mut self, node: &'ast syn::FieldValue) {
        // Shorthand struct literal `Foo { x }` binds the field name to the local name,
        // so `x` cannot be alpha-renamed independently of the struct definition.
        if node.colon_token.is_none()
            && let syn::Member::Named(ident) = &node.member
        {
            self.pinned.insert(ident.to_string());
        }
        syn::visit::visit_field_value(self, node);
    }

    fn visit_field_pat(&mut self, node: &'ast syn::FieldPat) {
        // Shorthand struct pattern `Foo { x }` also ties the binding name to the field name.
        if node.colon_token.is_none()
            && let syn::Member::Named(ident) = &node.member
        {
            self.pinned.insert(ident.to_string());
        }
        syn::visit::visit_field_pat(self, node);
    }
}

fn strict_normalize_body(func: &syn::ItemFn, params: &[(String, String)]) -> StrictNormalizedBody {
    let mut collector = BoundLocalCollector {
        bound: HashSet::new(),
        pinned: HashSet::new(),
    };
    for (name, _) in params {
        collector.bound.insert(name.clone());
    }
    collector.visit_block(&func.block);

    let mut rename_map: HashMap<String, String> = HashMap::new();
    for (idx, (name, _)) in params.iter().enumerate() {
        if !collector.pinned.contains(name) {
            rename_map.insert(name.clone(), format!("$arg{idx}"));
        }
    }
    let mut next_local = 0usize;
    let self_fn_name = func.sig.ident.to_string();

    let mut tokens_with_literals = Vec::new();
    let mut tokens_without_literals = Vec::new();
    let mut literals = Vec::new();

    walk_strict_tokens(
        func.block.to_token_stream(),
        &self_fn_name,
        &collector.bound,
        &collector.pinned,
        &mut rename_map,
        &mut next_local,
        &mut tokens_with_literals,
        &mut tokens_without_literals,
        &mut literals,
    );

    StrictNormalizedBody {
        tokens_with_literals,
        tokens_without_literals,
        literals,
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_strict_tokens(
    stream: TokenStream,
    self_fn_name: &str,
    bound: &HashSet<String>,
    pinned: &HashSet<String>,
    rename_map: &mut HashMap<String, String>,
    next_local: &mut usize,
    with_lit: &mut Vec<String>,
    without_lit: &mut Vec<String>,
    literals: &mut Vec<String>,
) {
    let trees: Vec<TokenTree> = stream.into_iter().collect();
    for idx in 0..trees.len() {
        match &trees[idx] {
            TokenTree::Group(g) => {
                let (open, close) = match g.delimiter() {
                    proc_macro2::Delimiter::Parenthesis => ("(", ")"),
                    proc_macro2::Delimiter::Brace => ("{", "}"),
                    proc_macro2::Delimiter::Bracket => ("[", "]"),
                    proc_macro2::Delimiter::None => ("", ""),
                };
                if !open.is_empty() {
                    with_lit.push(open.to_owned());
                    without_lit.push(open.to_owned());
                }
                walk_strict_tokens(
                    g.stream(),
                    self_fn_name,
                    bound,
                    pinned,
                    rename_map,
                    next_local,
                    with_lit,
                    without_lit,
                    literals,
                );
                if !close.is_empty() {
                    with_lit.push(close.to_owned());
                    without_lit.push(close.to_owned());
                }
            }
            TokenTree::Punct(p) => {
                let s = p.as_char().to_string();
                with_lit.push(s.clone());
                without_lit.push(s);
            }
            TokenTree::Literal(lit) => {
                let s = lit.to_string();
                literals.push(s.clone());
                with_lit.push(format!("LIT:{s}"));
                without_lit.push("$LIT".to_owned());
            }
            TokenTree::Ident(id) => {
                let s = id.to_string();
                let prev_is_dot = idx > 0 && is_punct(&trees[idx - 1], '.');
                let prev_is_path = idx >= 2
                    && is_punct(&trees[idx - 2], ':')
                    && is_punct(&trees[idx - 1], ':');
                let next_is_path = idx + 2 < trees.len()
                    && is_punct(&trees[idx + 1], ':')
                    && is_punct(&trees[idx + 2], ':');
                let next_is_bang = idx + 1 < trees.len() && is_punct(&trees[idx + 1], '!');
                let next_is_single_colon =
                    idx + 1 < trees.len() && is_punct(&trees[idx + 1], ':') && !next_is_path;

                let normalized = if !prev_is_dot
                    && !prev_is_path
                    && !next_is_path
                    && !next_is_bang
                    && !next_is_single_colon
                    && bound.contains(&s)
                    && !pinned.contains(&s)
                {
                    rename_map
                        .entry(s)
                        .or_insert_with(|| {
                            let tag = format!("$local{}", *next_local);
                            *next_local += 1;
                            tag
                        })
                        .clone()
                } else if !prev_is_dot && !prev_is_path && !next_is_bang && s == self_fn_name {
                    "$SELF_FN".to_owned()
                } else {
                    format!("ID:{s}")
                };
                with_lit.push(normalized.clone());
                without_lit.push(normalized);
            }
        }
    }
}

fn is_punct(tt: &TokenTree, ch: char) -> bool {
    matches!(tt, TokenTree::Punct(p) if p.as_char() == ch)
}

fn build_delegation_call(target_path: &str, sig: &syn::Signature) -> Result<String, String> {
    let params = extract_simple_params(sig)?;
    let args = params
        .iter()
        .map(|(name, _)| name.as_str())
        .collect::<Vec<_>>()
        .join(", ");

    let type_or_const_generics: Vec<String> = sig
        .generics
        .params
        .iter()
        .filter_map(|p| match p {
            syn::GenericParam::Type(t) => Some(t.ident.to_string()),
            syn::GenericParam::Const(c) => Some(c.ident.to_string()),
            syn::GenericParam::Lifetime(_) => None,
        })
        .collect();

    let turbofish = if type_or_const_generics.is_empty() {
        String::new()
    } else if has_impl_trait_in_inputs(sig) {
        return Err(
            "function combines explicit generic parameters with `impl Trait` parameters".to_owned(),
        );
    } else {
        format!("::<{}>", type_or_const_generics.join(", "))
    };

    let mut expr = format!("{target_path}{turbofish}({args})");
    if sig.unsafety.is_some() {
        expr = format!("unsafe {{ {expr} }}");
    }
    if sig.asyncness.is_some() {
        expr = format!("{expr}.await");
    }
    Ok(expr)
}

fn build_same_file_delegate_action(
    seq: usize,
    canonical: &CodeUnitRef,
    duplicate: &CodeUnitRef,
    canon_fn: &syn::ItemFn,
    dup_fn: &syn::ItemFn,
    dup_src: &str,
) -> Result<ExtractionAction, String> {
    let call_expr = build_delegation_call(&canon_fn.sig.ident.to_string(), &dup_fn.sig)?;
    let (start_byte, end_byte) = block_byte_span(dup_src, &dup_fn.block)?;
    let indent = line_indent_at_offset(dup_src, start_byte);
    let replacement = format!("{{\n{indent}    {call_expr}\n{indent}}}");

    let edit = FileEdit {
        repo: duplicate.repo.clone(),
        path: duplicate.path.clone(),
        kind: FileEditKind::ReplaceSpan,
        start_byte,
        end_byte,
        replacement,
        description: format!(
            "Delegate `{}` body to `{}`",
            duplicate.symbol, canonical.symbol
        ),
    };

    let new_src = apply_file_edits(Some(dup_src), &[&edit])?;
    let preview_diff = render_unified_diff(&duplicate.path, dup_src, &new_src);

    Ok(ExtractionAction {
        id: format!("extract-{seq}"),
        kind: ExtractionActionKind::SameFileDelegate,
        canonical: canonical.clone(),
        duplicate: duplicate.clone(),
        summary: format!(
            "Delegate {}/{}::{} -> {}",
            duplicate.repo, duplicate.path, duplicate.symbol, canonical.symbol
        ),
        edits: vec![edit],
        preview_diff,
    })
}

#[allow(clippy::too_many_arguments)]
fn build_same_crate_module_action(
    seq: usize,
    canonical: &CodeUnitRef,
    duplicate: &CodeUnitRef,
    canon_fn: &syn::ItemFn,
    dup_fn: &syn::ItemFn,
    canon_file: &syn::File,
    canon_src: &str,
    dup_src: &str,
    crate_prefix: &str,
    extract_to: &str,
    sources: &BTreeMap<SourceKey, String>,
    planned_extracted_names: &mut HashSet<(String, String, String)>,
) -> Result<ExtractionAction, String> {
    if extract_to == canonical.path || extract_to == duplicate.path {
        return Err("target module path matches one of the source files".to_owned());
    }

    let Some(module_segments) = module_path_from_crate_file(crate_prefix, extract_to) else {
        return Err(format!(
            "target `{extract_to}` is not a valid `.rs` module under `{crate_prefix}src/`"
        ));
    };

    let shared_fn_name = canonical.symbol.clone();
    let target_key = (canonical.repo.clone(), extract_to.to_owned());
    let existing_target_src = sources.get(&target_key).map(String::as_str);

    // Avoid name collisions in the target module.
    let fn_key = (
        canonical.repo.clone(),
        extract_to.to_owned(),
        shared_fn_name.clone(),
    );
    if planned_extracted_names.contains(&fn_key)
        || existing_target_src.is_some_and(|s| s.contains(&format!("fn {shared_fn_name}(")))
    {
        return Err(format!(
            "target module `{extract_to}` already defines `fn {shared_fn_name}`"
        ));
    }

    let target_call_path = format!("crate::{}::{shared_fn_name}", module_segments.join("::"));
    let canon_call = build_delegation_call(&target_call_path, &canon_fn.sig)?;
    let dup_call = build_delegation_call(&target_call_path, &dup_fn.sig)?;

    // Slice exact original source of canonical function and promote visibility to `pub(crate)`.
    let fn_source = extract_fn_source_as_pub_crate(canon_src, canon_fn)?;
    let needed_uses = collect_missing_uses(canon_file, canon_src, existing_target_src);

    let mut module_chunk = String::new();
    if existing_target_src.is_none() {
        module_chunk.push_str("//! Extracted shared helpers generated by `vein --extract`.\n\n");
    }
    if !needed_uses.is_empty() {
        for u in &needed_uses {
            module_chunk.push_str(u);
            module_chunk.push('\n');
        }
        module_chunk.push('\n');
    }
    module_chunk.push_str(&fn_source);
    if !module_chunk.ends_with('\n') {
        module_chunk.push('\n');
    }

    let mut edits = Vec::new();
    let mut diffs = Vec::new();

    // 1. Create or append to the target module file.
    let target_edit = FileEdit {
        repo: canonical.repo.clone(),
        path: extract_to.to_owned(),
        kind: FileEditKind::CreateOrAppendFile,
        start_byte: 0,
        end_byte: 0,
        replacement: module_chunk,
        description: format!("Extract `pub(crate) fn {shared_fn_name}` into `{extract_to}`"),
    };
    let new_target_src = apply_file_edits(existing_target_src, &[&target_edit])?;
    diffs.push(render_unified_diff(
        extract_to,
        existing_target_src.unwrap_or(""),
        &new_target_src,
    ));
    edits.push(target_edit);

    // 2. Wire `pub(crate) mod <top_mod>;` in crate root if this is a single-level module
    //    under `<crate_prefix>src/<name>.rs` and not already declared.
    if module_segments.len() == 1 {
        let top_mod = &module_segments[0];
        if let Some((root_path, root_src)) = find_crate_root_file(&canonical.repo, crate_prefix, sources)
            && !file_declares_mod(root_src, top_mod)
        {
            let decl_edit = FileEdit {
                repo: canonical.repo.clone(),
                path: root_path.clone(),
                kind: FileEditKind::EnsureLine,
                start_byte: 0,
                end_byte: 0,
                replacement: format!("pub(crate) mod {top_mod};\n"),
                description: format!("Declare `pub(crate) mod {top_mod};` in `{root_path}`"),
            };
            let new_root = apply_file_edits(Some(root_src), &[&decl_edit])?;
            diffs.push(render_unified_diff(&root_path, root_src, &new_root));
            edits.push(decl_edit);
        }
    }

    // 3. Rewrite canonical function body to delegate.
    let (canon_start, canon_end) = block_byte_span(canon_src, &canon_fn.block)?;
    let canon_indent = line_indent_at_offset(canon_src, canon_start);
    let canon_edit = FileEdit {
        repo: canonical.repo.clone(),
        path: canonical.path.clone(),
        kind: FileEditKind::ReplaceSpan,
        start_byte: canon_start,
        end_byte: canon_end,
        replacement: format!("{{\n{canon_indent}    {canon_call}\n{canon_indent}}}"),
        description: format!("Delegate `{}` to `{target_call_path}`", canonical.symbol),
    };
    let new_canon_src = apply_file_edits(Some(canon_src), &[&canon_edit])?;
    diffs.push(render_unified_diff(&canonical.path, canon_src, &new_canon_src));
    edits.push(canon_edit);

    // 4. Rewrite duplicate function body to delegate.
    let (dup_start, dup_end) = block_byte_span(dup_src, &dup_fn.block)?;
    let dup_indent = line_indent_at_offset(dup_src, dup_start);
    let dup_edit = FileEdit {
        repo: duplicate.repo.clone(),
        path: duplicate.path.clone(),
        kind: FileEditKind::ReplaceSpan,
        start_byte: dup_start,
        end_byte: dup_end,
        replacement: format!("{{\n{dup_indent}    {dup_call}\n{dup_indent}}}"),
        description: format!("Delegate `{}` to `{target_call_path}`", duplicate.symbol),
    };
    let new_dup_src = apply_file_edits(Some(dup_src), &[&dup_edit])?;
    diffs.push(render_unified_diff(&duplicate.path, dup_src, &new_dup_src));
    edits.push(dup_edit);

    planned_extracted_names.insert(fn_key);

    Ok(ExtractionAction {
        id: format!("extract-{seq}"),
        kind: ExtractionActionKind::SameCrateExtractToModule,
        canonical: canonical.clone(),
        duplicate: duplicate.clone(),
        summary: format!(
            "Extract {}::{} & {}::{} -> {target_call_path}",
            canonical.path, canonical.symbol, duplicate.path, duplicate.symbol
        ),
        edits,
        preview_diff: diffs.join("\n"),
    })
}

fn split_crate_src_prefix(rel_path: &str) -> Option<(&str, &str)> {
    if let Some(rest) = rel_path.strip_prefix("src/") {
        return Some(("", rest));
    }
    let idx = rel_path.find("/src/")?;
    Some((&rel_path[..=idx], &rel_path[idx + 5..]))
}

fn resolve_extract_target(crate_prefix: &str, extract_to: &str) -> String {
    let cleaned = extract_to.trim_start_matches("./").replace('\\', "/");
    if cleaned.starts_with(crate_prefix) {
        cleaned
    } else if cleaned.starts_with("src/") {
        format!("{crate_prefix}{cleaned}")
    } else {
        format!("{crate_prefix}src/{cleaned}")
    }
}

fn module_path_from_crate_file(crate_prefix: &str, target_path: &str) -> Option<Vec<String>> {
    let expected_src = format!("{crate_prefix}src/");
    let rel = target_path.strip_prefix(&expected_src)?;
    let no_ext = rel.strip_suffix(".rs")?;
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
                || !p.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
    {
        return None;
    }
    Some(parts)
}

fn find_crate_root_file<'a>(
    repo: &str,
    crate_prefix: &str,
    sources: &'a BTreeMap<SourceKey, String>,
) -> Option<(String, &'a str)> {
    for candidate in ["src/lib.rs", "src/main.rs"] {
        let path = format!("{crate_prefix}{candidate}");
        if let Some(src) = sources.get(&(repo.to_owned(), path.clone())) {
            return Some((path, src.as_str()));
        }
    }
    None
}

fn file_declares_mod(src: &str, mod_name: &str) -> bool {
    let Ok(parsed) = syn::parse_file(src) else {
        return false;
    };
    parsed.items.iter().any(|item| {
        matches!(item, syn::Item::Mod(m) if m.ident == mod_name)
    })
}

fn collect_missing_uses(
    canon_file: &syn::File,
    canon_src: &str,
    existing_target: Option<&str>,
) -> Vec<String> {
    let existing = existing_target.unwrap_or("");
    let mut seen = BTreeSet::new();
    let mut uses = Vec::new();
    for item in &canon_file.items {
        if let syn::Item::Use(u) = item {
            let start = u.use_token.span.start();
            let end = u.semi_token.span.end();
            let raw = line_col_to_byte_offset(canon_src, start)
                .zip(line_col_to_byte_offset(canon_src, end))
                .and_then(|(s, e)| canon_src.get(s..e))
                .map(|s| s.trim().to_owned())
                .unwrap_or_else(|| u.to_token_stream().to_string());
            if !existing.contains(&raw) && seen.insert(raw.clone()) {
                uses.push(raw);
            }
        }
    }
    uses
}

fn extract_fn_source_as_pub_crate(src: &str, func: &syn::ItemFn) -> Result<String, String> {
    let fn_start_lc = func.sig.fn_token.span.start();
    let fn_start = line_col_to_byte_offset(src, fn_start_lc)
        .ok_or_else(|| "unable to map function start span".to_owned())?;
    let (_, block_end) = block_byte_span(src, &func.block)?;

    // Walk back to the start of the line for clean modifiers (`const`/`async`/`unsafe`).
    let line_start = src[..fn_start].rfind('\n').map_or(0, |i| i + 1);
    let prefix = src[line_start..fn_start].trim_start();
    let rest = &src[fn_start..block_end];

    let modifiers = strip_visibility_prefix(prefix);
    Ok(format!("pub(crate) {modifiers}{rest}"))
}

fn strip_visibility_prefix(prefix: &str) -> &str {
    let trimmed = prefix.trim_start();
    if let Some(after_pub) = trimmed.strip_prefix("pub") {
        let after_pub = after_pub.trim_start();
        if let Some(rest) = after_pub.strip_prefix('(')
            && let Some(close) = rest.find(')')
        {
            return rest[close + 1..].trim_start();
        }
        return after_pub;
    }
    trimmed
}

fn block_byte_span(src: &str, block: &syn::Block) -> Result<(usize, usize), String> {
    let start_lc = block.brace_token.span.open().start();
    let end_lc = block.brace_token.span.close().end();
    let start = line_col_to_byte_offset(src, start_lc)
        .ok_or_else(|| "unable to map block start offset".to_owned())?;
    let end = line_col_to_byte_offset(src, end_lc)
        .ok_or_else(|| "unable to map block end offset".to_owned())?;
    if start >= end || end > src.len() {
        return Err("invalid block byte span".to_owned());
    }
    Ok((start, end))
}

/// Convert a 1-based line and 0-based char column (`proc_macro2::LineColumn`) to a byte offset.
fn line_col_to_byte_offset(src: &str, lc: LineColumn) -> Option<usize> {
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

fn line_indent_at_offset(src: &str, byte_offset: usize) -> String {
    let line_start = src[..byte_offset].rfind('\n').map_or(0, |i| i + 1);
    src[line_start..byte_offset]
        .chars()
        .take_while(|c| *c == ' ' || *c == '\t')
        .collect()
}

/// Render a clean unified diff preview between `old` and `new` file contents.
pub fn render_unified_diff(path: &str, old: &str, new: &str) -> String {
    let old_lines: Vec<&str> = old.lines().collect();
    let new_lines: Vec<&str> = new.lines().collect();

    let mut prefix = 0usize;
    while prefix < old_lines.len()
        && prefix < new_lines.len()
        && old_lines[prefix] == new_lines[prefix]
    {
        prefix += 1;
    }

    let mut suffix = 0usize;
    while suffix < old_lines.len().saturating_sub(prefix)
        && suffix < new_lines.len().saturating_sub(prefix)
        && old_lines[old_lines.len() - 1 - suffix] == new_lines[new_lines.len() - 1 - suffix]
    {
        suffix += 1;
    }

    let old_end = old_lines.len().saturating_sub(suffix);
    let new_end = new_lines.len().saturating_sub(suffix);

    let ctx_before = prefix.saturating_sub(2);
    let ctx_after_old = (old_end + 2).min(old_lines.len());
    let ctx_after_new = (new_end + 2).min(new_lines.len());

    let old_count = ctx_after_old.saturating_sub(ctx_before);
    let new_count = ctx_after_new.saturating_sub(ctx_before);

    let mut out = String::new();
    out.push_str(&format!("--- a/{path}\n+++ b/{path}\n"));
    out.push_str(&format!(
        "@@ -{},{} +{},{} @@\n",
        ctx_before + 1,
        old_count,
        ctx_before + 1,
        new_count
    ));
    for line in &old_lines[ctx_before..prefix] {
        out.push_str(&format!(" {line}\n"));
    }
    for line in &old_lines[prefix..old_end] {
        out.push_str(&format!("-{line}\n"));
    }
    for line in &new_lines[prefix..new_end] {
        out.push_str(&format!("+{line}\n"));
    }
    for line in &old_lines[old_end..ctx_after_old] {
        out.push_str(&format!(" {line}\n"));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::index::{AnalysisConfig, CrossRepoPolicy};
    use crate::Analyzer;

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
        let (_, plan, sources) = analyze_and_plan(
            &[("demo", "src/lib.rs", src)],
            ExtractConfig::default(),
        );
        assert_eq!(plan.actions.len(), 1);
        assert!(plan.manual_plans.is_empty());
        assert_eq!(plan.actions[0].kind, ExtractionActionKind::SameFileDelegate);

        let refs: Vec<&FileEdit> = plan.actions[0].edits.iter().collect();
        let rewritten = apply_file_edits(
            sources.get(&("demo".to_owned(), "src/lib.rs".to_owned())).map(String::as_str),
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
        let (_, plan, _) = analyze_and_plan(
            &[("demo", "src/lib.rs", src)],
            ExtractConfig::default(),
        );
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
        let (_, plan, _) = analyze_and_plan(
            &[("demo", "src/lib.rs", src)],
            ExtractConfig::default(),
        );
        assert!(plan.actions.is_empty());
        assert_eq!(plan.manual_plans.len(), 1);
        // Scope-aware normalization keeps method names, so these are near-clones,
        // not exact matches.
        assert_eq!(plan.manual_plans[0].reason, ManualPlanReason::NearCloneDivergence);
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
        let (_, plan, _) = analyze_and_plan(
            &[("demo", "src/lib.rs", src)],
            ExtractConfig::default(),
        );
        assert!(plan.actions.is_empty());
    }

    #[test]
    fn cluster_of_three_same_file_clones_delegates_cleanly_without_overlap() {
        let src = r#"pub fn f1(x: &[u8]) -> usize { let mut s = 0usize; for b in x { s += *b as usize; } s }
pub fn f2(y: &[u8]) -> usize { let mut t = 0usize; for c in y { t += *c as usize; } t }
pub fn f3(z: &[u8]) -> usize { let mut u = 0usize; for d in z { u += *d as usize; } u }
"#;
        let (_, plan, _) = analyze_and_plan(
            &[("demo", "src/lib.rs", src)],
            ExtractConfig::default(),
        );
        assert_eq!(plan.actions.len(), 2);
        let edits: Vec<&FileEdit> = plan
            .actions
            .iter()
            .flat_map(|a| a.edits.iter())
            .collect();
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
        let (_, plan, _) = analyze_and_plan(
            &[("demo", "src/lib.rs", src)],
            ExtractConfig::default(),
        );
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
}
