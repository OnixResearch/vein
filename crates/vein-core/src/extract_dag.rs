//! Pure, zero-I/O mechanical synthesis of shared library crates, per-consumer
//! delegation patches, and typed Lattice Nickel DAGs (`extract-plan.ncl`) from
//! [`UnitGraph`] + [`SharedLibBundle`]s.
//!
//! Given an [`AnalysisReport`], in-memory source texts, a [`UnitGraph`], and ranked
//! [`SharedLibBundle`]s, [`build_extract_dag`] emits:
//! - ready-to-compile `libs/<slug>/Cargo.toml` + `libs/<slug>/src/lib.rs` crates
//!   (validated internally via `toml::from_str` and `syn::parse_file`) for
//!   [`UnitPlacementRecommendation::SynthesizeNewSharedLib`] bundles, including
//!   co-extracted `pub struct`/`pub enum` types and a `#[cfg(test)]` smoke test;
//! - per-consumer `consumers/<slug>/<repo>/edits.json` (`Vec<FileEdit>`) and
//!   `consumers/<slug>/<repo>/changes.diff` unified diffs, routing any non-provably-safe
//!   site to `manual_sites` with an explicit diagnostic reason instead of emitting
//!   broken code;
//! - `manifest.json` summarizing the synthesized bundles; and
//! - `extract-plan.ncl`, a typed Lattice Nickel `Workflow` DAG ordered strictly
//!   topologically (`build-test-<slug>` -> upstream consumer repos -> downstream
//!   consumer repos) that validates under `lattice import --check`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use proc_macro2::{LineColumn, Span, TokenStream, TokenTree};
use quote::ToTokens;
use syn::punctuated::Punctuated;
use syn::visit::Visit;

use crate::cluster::{SeamCluster, StructuralTypeCluster, TypeMemberRef};
use crate::extract::{
    FileEdit, FileEditKind, apply_file_edits, render_unified_diff, strip_unused_mut_param_edits,
};
use crate::index::{AnalysisReport, CodeUnitRef};
use crate::lang::SourceLanguage;
use crate::macro_ast::{FormatMacroArg, ParsedMacroBody, parse_known_macro};
use crate::normalize::{TypeDeclKind, UnitKind, extract_syn_file};
use crate::scope::{self, ConstScope, LexicalEnv, LexicalHost, collect_block_const_names};
use crate::unit_graph::{
    ResolvedExternalDep, SharedLibBundle, UnitGraph, UnitId, UnitPlacementRecommendation,
};

/// Crates every Rust library can reference without a `Cargo.toml` dependency.
const STD_CRATE_ROOTS: &[&str] = &["std", "core", "alloc"];

/// Built-in / prelude names guaranteed to resolve in any Rust `std` crate.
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
    "Self",
    "drop",
    "true",
    "false",
];

/// Standard library derive macros available without external dependencies.
const STD_DERIVES: &[&str] = &[
    "Debug",
    "Clone",
    "Copy",
    "PartialEq",
    "Eq",
    "PartialOrd",
    "Ord",
    "Hash",
    "Default",
];

/// Outer function attributes whose semantics are preserved when copied to an extracted helper.
const COPYABLE_FN_ATTRS: &[&str] = &["doc", "inline", "cold", "must_use", "allow", "expect"];

/// Outer function attributes allowed on a candidate function (including `deprecated`).
const SAFE_FN_ATTRS: &[&str] = &[
    "doc",
    "inline",
    "cold",
    "must_use",
    "allow",
    "expect",
    "deprecated",
];

/// Safe container attributes on co-extracted structs/enums (excluding `derive` and `serde`,
/// which are handled explicitly).
const SAFE_TYPE_ATTRS: &[&str] = &[
    "doc",
    "allow",
    "expect",
    "repr",
    "non_exhaustive",
    "default",
    "must_use",
];

/// Pure standard macros whose expansion depends only on their token inputs.
const PURE_STD_MACROS: &[&str] = &[
    "vec",
    "format",
    "write",
    "writeln",
    "print",
    "println",
    "eprint",
    "eprintln",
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
    "stringify",
    "module_path",
    "concat",
    "file",
    "line",
    "column",
    "compile_error",
];

/// Prelude / `alloc` / `std` type and trait names unavailable in pure `core`-only `#![no_std]`.
const NON_CORE_PRELUDE_OR_ALLOC_NAMES: &[&str] = &[
    "String",
    "Vec",
    "Box",
    "ToString",
    "ToOwned",
    "BTreeMap",
    "BTreeSet",
    "HashMap",
    "HashSet",
    "Cow",
    "Arc",
    "Rc",
    "CString",
    "OsString",
    "OsStr",
    "Path",
    "PathBuf",
    "VecDeque",
    "LinkedList",
    "BinaryHeap",
];

/// Slice / `str` inherent methods that require `alloc` and are unavailable in pure `#![no_std]`.
const ALLOC_ONLY_SLICE_STR_METHODS: &[&str] = &[
    "to_owned",
    "to_string",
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
    "into_boxed_slice",
    "into_boxed_str",
    "into_vec",
];

/// `f32` / `f64` math methods available only in `std` (unavailable in `#![no_std]`).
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
    "rem_euclid",
    "div_euclid",
];

/// Crate identifiers reserved by Rust or Cargo that cannot be used verbatim as a new crate slug.
const RESERVED_CRATE_SLUGS: &[&str] = &[
    "std",
    "core",
    "alloc",
    "proc-macro",
    "test",
    "crate",
    "self",
    "super",
    "as",
    "async",
    "await",
    "break",
    "const",
    "continue",
    "dyn",
    "else",
    "enum",
    "extern",
    "false",
    "fn",
    "for",
    "if",
    "impl",
    "in",
    "let",
    "loop",
    "match",
    "mod",
    "move",
    "mut",
    "pub",
    "ref",
    "return",
    "static",
    "struct",
    "trait",
    "true",
    "type",
    "unsafe",
    "use",
    "where",
    "while",
];

/// Fixed deterministic timestamp emitted in Lattice `Meta` (zero-I/O, no ambient clock).
const DETERMINISTIC_META_TIMESTAMP: &str = "2026-12-10T00:00:00Z";

/// Configuration for [`build_extract_dag`].
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ExtractDagConfig {
    pub max_bundles: usize,
    pub workflow_name: String,
    pub edition: String,
    pub verify_cmd: String,
}

impl Default for ExtractDagConfig {
    fn default() -> Self {
        Self {
            max_bundles: 5,
            workflow_name: "vein-extract-plan".to_owned(),
            edition: "2024".to_owned(),
            verify_cmd: "cargo check --all-targets".to_owned(),
        }
    }
}

/// One mechanically delegated consumer function site.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct DelegatedConsumerSite {
    pub path: String,
    pub symbol: String,
    pub start_line: usize,
    pub end_line: usize,
    pub delegation_call: String,
    pub unified_diff: String,
}

/// Synthesized patch summary for one first-party consumer unit.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SynthesizedConsumerPatch {
    pub repo: String,
    pub unit: String,
    pub manifest_path: String,
    pub dependency_entry: String,
    pub delegated_sites: Vec<DelegatedConsumerSite>,
    pub manual_sites: Vec<String>,
}

/// Leaf-crate hygiene diagnostic emitted while synthesizing a shared library bundle.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct LeafHygieneWarning {
    pub code: String,
    pub target: String,
    pub message: String,
}

/// Widen exact semver patch pins (`=X.Y.Z` / `=0.Y.Z` where `Y > 0`) into caret-compatible
/// minor requirements (`"X.Y"` / `"0.Y"`), returning `(requirement, was_widened)`.
///
/// Non-exact requirements, `=0.0.Z` pins (where every patch version is SemVer-breaking in
/// Cargo), and pre-release exact pins are preserved unchanged.
pub fn widen_exact_version_req(req: &str) -> (String, bool) {
    let trimmed = req.trim();
    let Some(rest) = trimmed.strip_prefix('=') else {
        return (req.to_owned(), false);
    };
    let body = rest.trim();
    let core = body.split('+').next().unwrap_or(body);
    if core.contains('-') {
        return (req.to_owned(), false);
    }
    let mut parts = core.split('.');
    let (Some(major_s), Some(minor_s)) = (parts.next(), parts.next()) else {
        return (req.to_owned(), false);
    };
    let patch_ok = match parts.next() {
        Some(p) => !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()),
        None => true,
    };
    if parts.next().is_some()
        || major_s.is_empty()
        || minor_s.is_empty()
        || !major_s.bytes().all(|b| b.is_ascii_digit())
        || !minor_s.bytes().all(|b| b.is_ascii_digit())
        || !patch_ok
    {
        return (req.to_owned(), false);
    }
    let Ok(major) = major_s.parse::<u64>() else {
        return (req.to_owned(), false);
    };
    let Ok(minor) = minor_s.parse::<u64>() else {
        return (req.to_owned(), false);
    };
    if major == 0 && minor == 0 {
        return (req.to_owned(), false);
    }
    (format!("{major}.{minor}"), true)
}

/// Complete synthesized extraction plan for one [`SharedLibBundle`].
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SynthesizedBundlePlan {
    pub id: String,
    pub slug: String,
    pub crate_ident: String,
    pub placement: UnitPlacementRecommendation,
    pub lib_dir: Option<String>,
    pub extracted_functions: Vec<String>,
    pub co_extracted_types: Vec<String>,
    pub minimal_external_deps: Vec<ResolvedExternalDep>,
    pub consumers: Vec<SynthesizedConsumerPatch>,
    pub topological_consumer_repos: Vec<String>,
    #[serde(default)]
    pub no_std: bool,
    #[serde(default)]
    pub hygiene_warnings: Vec<LeafHygieneWarning>,
}

/// Output of [`build_extract_dag`]: structured plans plus all relative output files
/// to materialize under `--emit-extract-dag <DIR>`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ExtractDagPlan {
    pub bundles: Vec<SynthesizedBundlePlan>,
    pub files: BTreeMap<String, String>,
}

#[derive(Debug, serde::Serialize)]
struct DagManifest<'a> {
    workflow_name: &'a str,
    edition: &'a str,
    verify_cmd: &'a str,
    bundles: &'a [SynthesizedBundlePlan],
    hygiene_warnings: Vec<LeafHygieneWarning>,
}

/// Synthesize shared library crates, per-consumer delegation patches, `manifest.json`,
/// and a typed Lattice Nickel DAG (`extract-plan.ncl`) from `unit_graph` and `bundles`.
pub fn build_extract_dag(
    report: &AnalysisReport,
    sources: &BTreeMap<(String, String), String>,
    unit_graph: &UnitGraph,
    bundles: &[SharedLibBundle],
    repo_roots: &BTreeMap<String, String>,
    config: &ExtractDagConfig,
) -> ExtractDagPlan {
    let clusters_by_id: BTreeMap<&str, &SeamCluster> =
        report.clusters.iter().map(|c| (c.id.as_str(), c)).collect();
    let types_by_hash: BTreeMap<&str, &StructuralTypeCluster> = report
        .structural_type_clusters
        .iter()
        .map(|t| (t.shape_blake3.as_str(), t))
        .collect();

    let mut ranked: Vec<&SharedLibBundle> = bundles.iter().collect();
    ranked.sort_by(|a, b| {
        b.total_roi_score
            .total_cmp(&a.total_roi_score)
            .then_with(|| b.total_duplicated_lines.cmp(&a.total_duplicated_lines))
            .then_with(|| a.id.cmp(&b.id))
    });
    ranked.truncate(config.max_bundles);

    let parsed_sources = parse_all_rust_sources(sources);
    let mut used_slugs = BTreeSet::new();
    let mut files: BTreeMap<String, String> = BTreeMap::new();
    let mut plan_bundles: Vec<SynthesizedBundlePlan> = Vec::new();
    let mut bundle_repo_edges: BTreeMap<String, BTreeSet<(String, String)>> = BTreeMap::new();

    for bundle in ranked {
        let slug = sanitize_crate_slug(&bundle.suggested_name, &bundle.id, &mut used_slugs);
        let crate_ident = slug.replace('-', "_");
        let (topo_repos, dep_edges) = topological_consumer_repos(bundle, unit_graph);
        bundle_repo_edges.insert(slug.clone(), dep_edges);

        let ctx = BundleSynthCtx {
            bundle,
            slug: &slug,
            crate_ident: &crate_ident,
            topo_repos,
            clusters_by_id: &clusters_by_id,
            types_by_hash: &types_by_hash,
            sources,
            parsed_sources: &parsed_sources,
            unit_graph,
            config,
        };

        let synthesized = match &bundle.placement {
            UnitPlacementRecommendation::SynthesizeNewSharedLib { .. } => {
                synthesize_new_lib_bundle(&ctx, &mut files)
            }
            UnitPlacementRecommendation::ExtractToExistingUnit { .. } => {
                synthesize_existing_unit_bundle(&ctx, &mut files)
            }
            UnitPlacementRecommendation::ReuseExistingDependency { .. } => {
                synthesize_reuse_dep_bundle(&ctx, &mut files)
            }
        };
        plan_bundles.push(synthesized);
    }

    let dag_ncl = render_lattice_dag(&plan_bundles, &bundle_repo_edges, repo_roots, config);
    files.insert("extract-plan.ncl".to_owned(), dag_ncl);

    let mut all_hygiene_warnings: Vec<LeafHygieneWarning> = plan_bundles
        .iter()
        .flat_map(|b| b.hygiene_warnings.iter().cloned())
        .collect();
    all_hygiene_warnings.sort();
    all_hygiene_warnings.dedup();

    let manifest = DagManifest {
        workflow_name: &config.workflow_name,
        edition: &config.edition,
        verify_cmd: &config.verify_cmd,
        bundles: &plan_bundles,
        hygiene_warnings: all_hygiene_warnings,
    };
    let manifest_json = serde_json::to_string_pretty(&manifest)
        .map(|mut s| {
            s.push('\n');
            s
        })
        .unwrap_or_else(|_| "{}\n".to_owned());
    files.insert("manifest.json".to_owned(), manifest_json);

    ExtractDagPlan {
        bundles: plan_bundles,
        files,
    }
}

// ---------------------------------------------------------------------------
// Slug, path segment, env var, Nickel, and shell escaping helpers
// ---------------------------------------------------------------------------

fn kebab_case(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut prev_lower_or_digit = false;
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            if ch.is_ascii_uppercase() && prev_lower_or_digit && !out.ends_with('-') {
                out.push('-');
            }
            prev_lower_or_digit = ch.is_ascii_lowercase() || ch.is_ascii_digit();
            out.push(ch.to_ascii_lowercase());
        } else {
            prev_lower_or_digit = false;
            if !out.is_empty() && !out.ends_with('-') {
                out.push('-');
            }
        }
    }
    while out.ends_with('-') {
        out.pop();
    }
    out
}

fn sanitize_crate_slug(raw: &str, bundle_id: &str, used: &mut BTreeSet<String>) -> String {
    const MAX_SLUG_LEN: usize = 64;
    const BASE_CAP: usize = 55;
    let mut base = kebab_case(raw);
    if base.is_empty() {
        base = "vein-shared".to_owned();
    }
    if !base.chars().next().is_some_and(|c| c.is_ascii_lowercase()) {
        base = format!("vein-{base}");
    }
    if RESERVED_CRATE_SLUGS.contains(&base.as_str()) {
        base.push_str("-shared");
    }
    if base.len() > BASE_CAP {
        base.truncate(BASE_CAP);
        while base.ends_with('-') {
            base.pop();
        }
        if base.is_empty() {
            base = "vein-shared".to_owned();
        }
    }
    if used.insert(base.clone()) {
        return base;
    }
    let short_id: String = bundle_id
        .chars()
        .filter(char::is_ascii_alphanumeric)
        .map(|c| c.to_ascii_lowercase())
        .take(6)
        .collect();
    if !short_id.is_empty() {
        let mut candidate = format!("{base}-{short_id}");
        if candidate.len() > MAX_SLUG_LEN {
            candidate.truncate(MAX_SLUG_LEN);
            while candidate.ends_with('-') {
                candidate.pop();
            }
        }
        if used.insert(candidate.clone()) {
            return candidate;
        }
    }
    let mut counter = 2usize;
    loop {
        let suffix = format!("-{counter}");
        let mut prefix = base.clone();
        prefix.truncate(MAX_SLUG_LEN.saturating_sub(suffix.len()));
        while prefix.ends_with('-') {
            prefix.pop();
        }
        let candidate = format!("{prefix}{suffix}");
        if used.insert(candidate.clone()) {
            return candidate;
        }
        counter += 1;
    }
}

fn sanitize_node_label(raw: &str) -> String {
    let mut label = kebab_case(raw);
    if label.len() > 128 {
        label.truncate(128);
        while label.ends_with('-') {
            label.pop();
        }
    }
    if label.is_empty() {
        "node".to_owned()
    } else {
        label
    }
}

fn sanitize_path_segment(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || matches!(ch, '-' | '_' | '.') {
            out.push(ch);
        } else if !out.ends_with('-') {
            out.push('-');
        }
    }
    let trimmed = out.trim_matches(['-', '.']);
    if trimmed.is_empty() || trimmed == "." || trimmed == ".." {
        "repo".to_owned()
    } else if trimmed.len() > 64 {
        trimmed[..64].trim_matches(['-', '.']).to_owned()
    } else {
        trimmed.to_owned()
    }
}

fn allocate_repo_path_segments(repos: &[String]) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut used = BTreeSet::new();
    let sorted: BTreeSet<&str> = repos.iter().map(String::as_str).collect();
    for repo in sorted {
        let base = sanitize_path_segment(repo);
        let seg = if used.insert(base.clone()) {
            base
        } else {
            let hash: String = blake3::hash(repo.as_bytes())
                .to_hex()
                .chars()
                .take(8)
                .collect();
            let mut cand = format!("{base}-{hash}");
            let mut n = 2usize;
            while !used.insert(cand.clone()) {
                cand = format!("{base}-{hash}-{n}");
                n += 1;
            }
            cand
        };
        out.insert(repo.to_owned(), seg);
    }
    out
}

fn sanitize_env_var_key(prefix: &str, raw: &str) -> String {
    let mut out = String::from(prefix);
    let mut prev_underscore = out.ends_with('_');
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_uppercase());
            prev_underscore = false;
        } else if !prev_underscore {
            out.push('_');
            prev_underscore = true;
        }
    }
    while out.ends_with('_') {
        out.pop();
    }
    if out.len() <= prefix.trim_end_matches('_').len() {
        format!("{prefix}REPO")
    } else {
        out
    }
}

/// Neutralize NUL bytes and Lattice `{{`/`}}` expression delimiters in env var values.
fn sanitize_lattice_env_value(s: &str) -> String {
    let mut out = s.replace('\0', "");
    while out.contains("{{") {
        out = out.replace("{{", "{ {");
    }
    while out.contains("}}") {
        out = out.replace("}}", "} }");
    }
    out
}

/// POSIX single-quote literal, stripping NUL bytes and splitting any `{{`/`}}` across
/// adjacent single-quoted segments (`'{''{'` / `'}''}'`) so Lattice never interprets
/// them as expression templates while POSIX `sh` concatenates them back identically.
fn shell_single_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('\'');
    let mut prev: Option<char> = None;
    for ch in s.chars() {
        if ch == '\0' {
            continue;
        }
        if ch == '\'' {
            out.push_str("'\\''");
            prev = Some('\'');
        } else if (ch == '{' && prev == Some('{')) || (ch == '}' && prev == Some('}')) {
            out.push_str("''");
            out.push(ch);
            prev = Some(ch);
        } else {
            out.push(ch);
            prev = Some(ch);
        }
    }
    out.push('\'');
    out
}

fn nickel_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    let mut chars = s.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\0' {
            continue;
        }
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '%' if chars.peek() == Some(&'{') => out.push_str("\\%"),
            c if c.is_control() => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn max_consecutive_percents(s: &str) -> usize {
    let mut max_run = 0usize;
    let mut run = 0usize;
    for ch in s.chars() {
        if ch == '%' {
            run += 1;
            max_run = max_run.max(run);
        } else {
            run = 0;
        }
    }
    max_run
}

fn nickel_multiline(script: &str, indent: &str) -> String {
    let cleaned = script.replace('\0', "");
    let percents = max_consecutive_percents(&cleaned) + 1;
    let delim = "%".repeat(percents);
    let mut out = String::new();
    let _ = writeln!(out, "m{delim}\"");
    for line in cleaned.lines() {
        if line.is_empty() {
            out.push('\n');
        } else {
            let _ = writeln!(out, "{indent}  {line}");
        }
    }
    let _ = write!(out, "{indent}\"{delim}");
    out
}

// ---------------------------------------------------------------------------
// Topological consumer repo ordering
// ---------------------------------------------------------------------------

/// Return `(topological_consumer_repos, directed_edges)` ordered upstream-first using
/// `unit_graph.transitive_deps`. `directed_edges` contains `(upstream, downstream)` pairs
/// guaranteed to follow the topological order (strictly acyclic).
fn topological_consumer_repos(
    bundle: &SharedLibBundle,
    unit_graph: &UnitGraph,
) -> (Vec<String>, BTreeSet<(String, String)>) {
    let consumer_repos: BTreeSet<String> = bundle
        .consumers
        .iter()
        .filter(|u| {
            unit_graph
                .get(u)
                .is_none_or(|node| node.role.is_first_party())
        })
        .map(|u| u.repo.clone())
        .collect();

    if consumer_repos.len() <= 1 {
        return (consumer_repos.into_iter().collect(), BTreeSet::new());
    }

    // Collect every UnitId belonging to each consumer repo so cross-repo dependency edges
    // between any units of the two repos establish the repo-level dependency order.
    let mut repo_units: BTreeMap<String, BTreeSet<UnitId>> = BTreeMap::new();
    for c in &bundle.consumers {
        if consumer_repos.contains(&c.repo) {
            repo_units
                .entry(c.repo.clone())
                .or_default()
                .insert(c.clone());
        }
    }
    for node in unit_graph.nodes() {
        if node.role.is_first_party() && consumer_repos.contains(&node.id.repo) {
            repo_units
                .entry(node.id.repo.clone())
                .or_default()
                .insert(node.id.clone());
        }
    }

    // If any unit in `downstream` transitively depends on any unit in `upstream`,
    // then `upstream` must precede `downstream`.
    let mut raw_edges: BTreeSet<(String, String)> = BTreeSet::new();
    for (downstream, units) in &repo_units {
        for unit in units {
            for dep in unit_graph.transitive_deps(unit) {
                if dep.repo != *downstream && consumer_repos.contains(&dep.repo) {
                    raw_edges.insert((dep.repo, downstream.clone()));
                }
            }
        }
    }

    let mut in_degree: BTreeMap<String, usize> =
        consumer_repos.iter().map(|r| (r.clone(), 0usize)).collect();
    let mut dependents: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (up, down) in &raw_edges {
        if dependents
            .entry(up.clone())
            .or_default()
            .insert(down.clone())
        {
            *in_degree.entry(down.clone()).or_insert(0) += 1;
        }
    }

    let mut ready: BTreeSet<String> = in_degree
        .iter()
        .filter(|(_, deg)| **deg == 0)
        .map(|(r, _)| r.clone())
        .collect();
    let mut ordered = Vec::with_capacity(consumer_repos.len());
    while let Some(next) = ready.pop_first() {
        ordered.push(next.clone());
        if let Some(children) = dependents.get(&next) {
            for child in children {
                if let Some(deg) = in_degree.get_mut(child) {
                    *deg = deg.saturating_sub(1);
                    if *deg == 0 {
                        ready.insert(child.clone());
                    }
                }
            }
        }
    }
    for repo in &consumer_repos {
        if !ordered.contains(repo) {
            ordered.push(repo.clone());
        }
    }

    let pos: BTreeMap<&str, usize> = ordered
        .iter()
        .enumerate()
        .map(|(idx, r)| (r.as_str(), idx))
        .collect();
    let acyclic_edges: BTreeSet<(String, String)> = raw_edges
        .into_iter()
        .filter(|(up, down)| {
            pos.get(up.as_str())
                .zip(pos.get(down.as_str()))
                .is_some_and(|(u, d)| u < d)
        })
        .collect();

    (ordered, acyclic_edges)
}

// ---------------------------------------------------------------------------
// Source parsing, span slicing, and item lookup
// ---------------------------------------------------------------------------

struct ParsedSource {
    file: syn::File,
    strict_by_site: BTreeMap<(String, usize), Vec<String>>,
    use_map: FileUseMap,
}

fn parse_all_rust_sources(
    sources: &BTreeMap<(String, String), String>,
) -> BTreeMap<(String, String), ParsedSource> {
    let mut out = BTreeMap::new();
    for (key, src) in sources {
        if SourceLanguage::from_path(&key.1) != Some(SourceLanguage::Rust) {
            continue;
        }
        let Ok(file) = syn::parse_file(src) else {
            continue;
        };
        let extracted = extract_syn_file(&file, src.lines().count(), 0, usize::MAX);
        let mut strict_by_site = BTreeMap::new();
        for u in extracted.units {
            if u.kind == UnitKind::Function {
                strict_by_site.insert((u.symbol_name, u.start_line), u.strict_tokens);
            }
        }
        let use_map = FileUseMap::from_file(&file);
        out.insert(
            key.clone(),
            ParsedSource {
                file,
                strict_by_site,
                use_map,
            },
        );
    }
    out
}

fn qualify_mod(module: &[String], name: &str) -> String {
    if module.is_empty() {
        name.to_owned()
    } else {
        format!("{}::{name}", module.join("::"))
    }
}

fn walk_modules<'a>(
    items: &'a [syn::Item],
    module: &mut Vec<String>,
    f: &mut impl FnMut(&'a syn::Item, &[String]),
) {
    for item in items {
        f(item, module);
        if let syn::Item::Mod(m) = item
            && let Some((_, inner)) = &m.content
        {
            module.push(m.ident.to_string());
            walk_modules(inner, module, f);
            module.pop();
        }
    }
}

fn find_module_fn<'a>(file: &'a syn::File, unit: &CodeUnitRef) -> Option<&'a syn::ItemFn> {
    let mut exact = Vec::new();
    let mut by_name = Vec::new();
    let leaf = unit.symbol.rsplit("::").next().unwrap_or(&unit.symbol);
    walk_modules(&file.items, &mut Vec::new(), &mut |item, module| {
        if let syn::Item::Fn(f) = item {
            let qual = qualify_mod(module, &f.sig.ident.to_string());
            if qual == unit.symbol && f.sig.ident.span().start().line == unit.start_line {
                exact.push(f);
            } else if qual == unit.symbol || (module.is_empty() && f.sig.ident == leaf) {
                by_name.push(f);
            }
        }
    });
    if exact.len() == 1 {
        exact.pop()
    } else if exact.is_empty() && by_name.len() == 1 {
        by_name.pop()
    } else {
        None
    }
}

enum FoundType<'a> {
    Struct(&'a syn::ItemStruct),
    Enum(&'a syn::ItemEnum),
}

impl<'a> FoundType<'a> {
    fn ident(&self) -> &'a syn::Ident {
        match self {
            Self::Struct(s) => &s.ident,
            Self::Enum(e) => &e.ident,
        }
    }

    fn attrs(&self) -> &'a [syn::Attribute] {
        match self {
            Self::Struct(s) => &s.attrs,
            Self::Enum(e) => &e.attrs,
        }
    }
}

fn find_module_type_with_items<'a>(
    file: &'a syn::File,
    member: &TypeMemberRef,
) -> Option<(FoundType<'a>, &'a [syn::Item])> {
    fn walk<'a>(
        items: &'a [syn::Item],
        module: &mut Vec<String>,
        member: &TypeMemberRef,
        leaf: &str,
        exact: &mut Vec<(FoundType<'a>, &'a [syn::Item])>,
        by_name: &mut Vec<(FoundType<'a>, &'a [syn::Item])>,
    ) {
        for item in items {
            match item {
                syn::Item::Struct(s) => {
                    let qual = qualify_mod(module, &s.ident.to_string());
                    if (qual == member.name || s.ident == leaf)
                        && s.ident.span().start().line == member.line
                    {
                        exact.push((FoundType::Struct(s), items));
                    } else if qual == member.name || (module.is_empty() && s.ident == leaf) {
                        by_name.push((FoundType::Struct(s), items));
                    }
                }
                syn::Item::Enum(e) => {
                    let qual = qualify_mod(module, &e.ident.to_string());
                    if (qual == member.name || e.ident == leaf)
                        && e.ident.span().start().line == member.line
                    {
                        exact.push((FoundType::Enum(e), items));
                    } else if qual == member.name || (module.is_empty() && e.ident == leaf) {
                        by_name.push((FoundType::Enum(e), items));
                    }
                }
                syn::Item::Mod(m) => {
                    if let Some((_, sub)) = &m.content {
                        module.push(m.ident.to_string());
                        walk(sub, module, member, leaf, exact, by_name);
                        module.pop();
                    }
                }
                _ => {}
            }
        }
    }

    let mut exact = Vec::new();
    let mut by_name = Vec::new();
    let leaf = member.name.rsplit("::").next().unwrap_or(&member.name);
    walk(
        &file.items,
        &mut Vec::new(),
        member,
        leaf,
        &mut exact,
        &mut by_name,
    );
    if exact.len() == 1 {
        exact.pop()
    } else if exact.is_empty() && by_name.len() == 1 {
        by_name.pop()
    } else {
        None
    }
}

fn line_col_to_byte_offset(src: &str, lc: LineColumn) -> Option<usize> {
    const BOM: char = '\u{feff}';
    match src.strip_prefix(BOM) {
        Some(rest) => line_col_to_byte_offset_raw(rest, lc).map(|o| o + BOM.len_utf8()),
        None => line_col_to_byte_offset_raw(src, lc),
    }
}

fn line_col_to_byte_offset_raw(src: &str, lc: LineColumn) -> Option<usize> {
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

fn span_start_byte(src: &str, span: Span, what: &str) -> Result<usize, String> {
    line_col_to_byte_offset(src, span.start()).ok_or_else(|| format!("unable to map {what} start"))
}

fn span_end_byte(src: &str, span: Span, what: &str) -> Result<usize, String> {
    line_col_to_byte_offset(src, span.end()).ok_or_else(|| format!("unable to map {what} end"))
}

fn block_byte_span(src: &str, block: &syn::Block) -> Result<(usize, usize), String> {
    let start = span_start_byte(src, block.brace_token.span.open(), "block start")?;
    let end = span_end_byte(src, block.brace_token.span.close(), "block end")?;
    if start >= end || end > src.len() {
        return Err("invalid block byte span".to_owned());
    }
    let bytes = src.as_bytes();
    if bytes.get(start) != Some(&b'{') || bytes.get(end - 1) != Some(&b'}') {
        return Err(format!(
            "block span {start}..{end} does not delimit `{{...}}`"
        ));
    }
    Ok((start, end))
}

fn line_indent_at_offset(src: &str, byte_offset: usize) -> String {
    let prefix = src.get(..byte_offset).unwrap_or(src);
    let line_start = prefix.rfind('\n').map_or(0, |i| i + 1);
    prefix[line_start..]
        .chars()
        .take_while(|c| *c == ' ' || *c == '\t')
        .collect()
}

fn first_sig_token_span(sig: &syn::Signature) -> Span {
    sig.constness
        .map(|t| t.span)
        .or(sig.asyncness.map(|t| t.span))
        .or(sig.unsafety.map(|t| t.span))
        .or(sig.abi.as_ref().map(|abi| abi.extern_token.span))
        .unwrap_or(sig.fn_token.span)
}

fn attr_ident_name(attr: &syn::Attribute) -> Option<String> {
    attr.path().get_ident().map(ToString::to_string)
}

/// Slice the exact source of `func` with visibility normalized to `pub`, carrying over
/// only `COPYABLE_FN_ATTRS` and optionally renaming the function identifier to `helper_name`.
fn extract_fn_source_as_pub(
    src: &str,
    func: &syn::ItemFn,
    helper_name: &str,
) -> Result<String, String> {
    let sig_start = span_start_byte(src, first_sig_token_span(&func.sig), "function signature")?;
    let head_start = match &func.vis {
        syn::Visibility::Public(token) => span_start_byte(src, token.span, "visibility")?,
        syn::Visibility::Restricted(r) => span_start_byte(src, r.pub_token.span, "visibility")?,
        syn::Visibility::Inherited => sig_start,
    };
    let outer: Vec<&syn::Attribute> = func
        .attrs
        .iter()
        .filter(|a| matches!(a.style, syn::AttrStyle::Outer))
        .collect();
    let starts = outer
        .iter()
        .map(|a| span_start_byte(src, a.pound_token.span, "attribute"))
        .collect::<Result<Vec<usize>, String>>()?;
    let mut attrs = String::new();
    for (idx, (attr, start)) in outer.iter().zip(&starts).enumerate() {
        let end = starts.get(idx + 1).copied().unwrap_or(head_start);
        let chunk = src
            .get(*start..end)
            .ok_or_else(|| "attribute span precedes function head inconsistently".to_owned())?;
        if attr_ident_name(attr).is_some_and(|n| COPYABLE_FN_ATTRS.contains(&n.as_str())) {
            attrs.push_str(chunk);
        }
    }
    let (_, block_end) = block_byte_span(src, &func.block)?;
    let mut rest = src
        .get(sig_start..block_end)
        .ok_or_else(|| "function signature span is inconsistent".to_owned())?
        .to_owned();

    if func.sig.ident != helper_name {
        let id_start = span_start_byte(src, func.sig.ident.span(), "fn ident")?
            .checked_sub(sig_start)
            .ok_or_else(|| "fn ident precedes signature start".to_owned())?;
        let id_end = span_end_byte(src, func.sig.ident.span(), "fn ident")?
            .checked_sub(sig_start)
            .ok_or_else(|| "fn ident end precedes signature start".to_owned())?;
        if id_end > rest.len() || !rest.is_char_boundary(id_start) || !rest.is_char_boundary(id_end)
        {
            return Err("invalid fn ident byte range for rename".to_owned());
        }
        rest.replace_range(id_start..id_end, helper_name);
    }

    let rendered = dedent_item(&format!("{attrs}pub {rest}"));
    syn::parse_file(&rendered)
        .map_err(|e| format!("rendered pub fn `{helper_name}` failed syn::parse_file: {e}"))?;
    Ok(rendered)
}

fn dedent_item(text: &str) -> String {
    let min_indent = text
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.bytes().take_while(|b| *b == b' ' || *b == b'\t').count())
        .min()
        .unwrap_or(0);
    if min_indent == 0 {
        return text.to_owned();
    }
    text.lines()
        .map(|l| {
            if l.len() >= min_indent && l.is_char_boundary(min_indent) {
                &l[min_indent..]
            } else {
                l.trim_start()
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

// ---------------------------------------------------------------------------
// File import inspection & canonical single-leaf `use` flattening
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct ImportedLeaf {
    /// Local binding name, or `None` for `as _` / glob `*`.
    binding: Option<String>,
    /// Original imported identifier before any `as` rename (or `"*"` for globs).
    orig_ident: String,
    /// Full import path without leading `use ` or ` as ...` alias (e.g. `std::fmt::Write`).
    path: String,
    /// Root segment (`std`, `serde`, `crate`, `super`, ...).
    root_segment: String,
    /// Single-leaf `use ...;` statement.
    statement: String,
    is_glob: bool,
    is_anon_trait: bool,
}

#[derive(Debug, Clone, Default)]
struct FileUseMap {
    /// Local binding name -> all matching leaves declared at file root.
    by_binding: BTreeMap<String, Vec<ImportedLeaf>>,
    /// Anonymous trait imports (`use foo::Trait as _;`).
    anon_traits: Vec<ImportedLeaf>,
    /// Glob imports (`use foo::*;`).
    globs: Vec<ImportedLeaf>,
    /// Locally declared item names at file root (all namespaces).
    local_decls: BTreeSet<String>,
    /// Locally declared type/module-namespace item names at file root
    /// (structs, enums, unions, traits, trait aliases, type aliases, mods, extern crates).
    local_type_decls: BTreeSet<String>,
    /// Method names declared by top-level `trait` items and trait `impl` blocks.
    local_trait_methods: BTreeSet<String>,
}

impl FileUseMap {
    fn from_file(file: &syn::File) -> Self {
        let mut map = Self::default();
        for item in &file.items {
            match item {
                syn::Item::Use(u) => {
                    let mut prefix = Vec::new();
                    if u.leading_colon.is_some() {
                        prefix.push(String::new());
                    }
                    let mut leaves = Vec::new();
                    flatten_use_tree(&u.tree, &mut prefix, &mut leaves);
                    for leaf in leaves {
                        if leaf.is_glob {
                            map.globs.push(leaf);
                        } else if leaf.is_anon_trait {
                            map.anon_traits.push(leaf);
                        } else if let Some(binding) = &leaf.binding {
                            map.by_binding
                                .entry(binding.clone())
                                .or_default()
                                .push(leaf);
                        }
                    }
                }
                syn::Item::Mod(m) => {
                    let name = m.ident.to_string();
                    map.local_type_decls.insert(name.clone());
                    map.local_decls.insert(name);
                }
                syn::Item::Struct(s) => {
                    let name = s.ident.to_string();
                    map.local_type_decls.insert(name.clone());
                    map.local_decls.insert(name);
                }
                syn::Item::Enum(e) => {
                    let name = e.ident.to_string();
                    map.local_type_decls.insert(name.clone());
                    map.local_decls.insert(name);
                }
                syn::Item::Union(u) => {
                    let name = u.ident.to_string();
                    map.local_type_decls.insert(name.clone());
                    map.local_decls.insert(name);
                }
                syn::Item::Trait(t) => {
                    let name = t.ident.to_string();
                    map.local_type_decls.insert(name.clone());
                    map.local_decls.insert(name);
                    for ti in &t.items {
                        if let syn::TraitItem::Fn(f) = ti {
                            map.local_trait_methods.insert(f.sig.ident.to_string());
                        }
                    }
                }
                syn::Item::TraitAlias(t) => {
                    let name = t.ident.to_string();
                    map.local_type_decls.insert(name.clone());
                    map.local_decls.insert(name);
                }
                syn::Item::Impl(i) => {
                    if i.trait_.is_some() {
                        for ii in &i.items {
                            if let syn::ImplItem::Fn(f) = ii {
                                map.local_trait_methods.insert(f.sig.ident.to_string());
                            }
                        }
                    }
                }
                syn::Item::Type(t) => {
                    let name = t.ident.to_string();
                    map.local_type_decls.insert(name.clone());
                    map.local_decls.insert(name);
                }
                syn::Item::ExternCrate(e) => {
                    let name = e
                        .rename
                        .as_ref()
                        .map_or_else(|| e.ident.to_string(), |(_, r)| r.to_string());
                    map.local_type_decls.insert(name.clone());
                    map.local_decls.insert(name);
                }
                syn::Item::Const(c) => {
                    map.local_decls.insert(c.ident.to_string());
                }
                syn::Item::Static(s) => {
                    map.local_decls.insert(s.ident.to_string());
                }
                syn::Item::Fn(f) => {
                    map.local_decls.insert(f.sig.ident.to_string());
                }
                _ => {}
            }
        }
        map
    }

    fn lookup_binding(&self, ident: &str) -> Option<&ImportedLeaf> {
        self.by_binding.get(ident).and_then(|v| v.first())
    }

    fn lookup_bindings(&self, ident: &str) -> Option<&[ImportedLeaf]> {
        self.by_binding
            .get(ident)
            .filter(|v| !v.is_empty())
            .map(Vec::as_slice)
    }
}

fn is_cfg_attr_name(name: &str) -> bool {
    matches!(name, "cfg" | "cfg_attr")
}

fn find_cfg_attr(attrs: &[syn::Attribute]) -> Option<&syn::Attribute> {
    attrs
        .iter()
        .find(|a| attr_ident_name(a).is_some_and(|n| is_cfg_attr_name(&n)))
}

fn canonical_import_path(path: &str) -> String {
    path.strip_prefix("::").unwrap_or(path).to_owned()
}

fn is_pascal_case_trait_ident(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !first.is_ascii_uppercase() {
        return false;
    }
    // Exclude multi-character ALL_CAPS constants such as `MAX_LEN` or `FACTOR`.
    !(name.len() > 1
        && name
            .chars()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_'))
}

fn known_import_methods(path: &str) -> Option<&'static [&'static str]> {
    let canonical = path.strip_prefix("::").unwrap_or(path);
    if let Some(methods) = crate::semantic::known_std_import_methods(canonical) {
        return Some(methods);
    }
    match canonical {
        "serde::Serialize" => Some(&["serialize"]),
        "serde::Deserialize" => Some(&["deserialize"]),
        _ => None,
    }
}

fn first_nonempty_segment<'a>(prefix: &'a [String], leaf: Option<&'a str>) -> Option<&'a str> {
    prefix
        .iter()
        .map(String::as_str)
        .find(|s| !s.is_empty())
        .or(leaf)
}

fn join_use_path(prefix: &[String], leaf: &str) -> String {
    let mut parts: Vec<&str> = prefix.iter().map(String::as_str).collect();
    if !leaf.is_empty() {
        parts.push(leaf);
    }
    parts.join("::")
}

fn flatten_use_tree(tree: &syn::UseTree, prefix: &mut Vec<String>, out: &mut Vec<ImportedLeaf>) {
    match tree {
        syn::UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            flatten_use_tree(&p.tree, prefix, out);
            prefix.pop();
        }
        syn::UseTree::Name(n) => {
            let leaf = n.ident.to_string();
            let (path_str, binding, orig_ident) = if leaf == "self" {
                let Some(last) = prefix.last().cloned() else {
                    return;
                };
                (join_use_path(prefix, ""), last.clone(), last)
            } else {
                (join_use_path(prefix, &leaf), leaf.clone(), leaf.clone())
            };
            let root = first_nonempty_segment(prefix, Some(leaf.as_str()))
                .unwrap_or("")
                .to_owned();
            out.push(ImportedLeaf {
                binding: Some(binding),
                orig_ident,
                path: path_str.clone(),
                root_segment: root,
                statement: format!("use {path_str};"),
                is_glob: false,
                is_anon_trait: false,
            });
        }
        syn::UseTree::Rename(r) => {
            let orig = r.ident.to_string();
            let alias = r.rename.to_string();
            let (path_str, orig_ident) = if orig == "self" {
                let last = prefix.last().cloned().unwrap_or_default();
                (join_use_path(prefix, ""), last)
            } else {
                (join_use_path(prefix, &orig), orig.clone())
            };
            let root = first_nonempty_segment(prefix, Some(orig.as_str()))
                .unwrap_or("")
                .to_owned();
            let is_anon_trait = alias == "_";
            out.push(ImportedLeaf {
                binding: (!is_anon_trait).then_some(alias.clone()),
                orig_ident,
                path: path_str.clone(),
                root_segment: root,
                statement: format!("use {path_str} as {alias};"),
                is_glob: false,
                is_anon_trait,
            });
        }
        syn::UseTree::Glob(_) => {
            let path_str = join_use_path(prefix, "*");
            let root = first_nonempty_segment(prefix, None)
                .unwrap_or("")
                .to_owned();
            out.push(ImportedLeaf {
                binding: None,
                orig_ident: "*".to_owned(),
                path: path_str.clone(),
                root_segment: root,
                statement: format!("use {path_str};"),
                is_glob: true,
                is_anon_trait: false,
            });
        }
        syn::UseTree::Group(g) => {
            for item in &g.items {
                flatten_use_tree(item, prefix, out);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Co-extracted structural types (`pub struct` / `pub enum`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct CandidateConst {
    rendered: String,
    normalized_tokens: String,
    uses: BTreeSet<String>,
    referenced_types: BTreeSet<String>,
}

#[derive(Debug, Clone)]
struct CandidateImpl {
    rendered: String,
    uses: BTreeSet<String>,
    referenced_types: BTreeSet<String>,
    referenced_consts: BTreeMap<String, CandidateConst>,
    assoc_items: BTreeSet<String>,
}

#[derive(Debug, Clone)]
struct CandidateType {
    name: String,
    rendered: String,
    uses: BTreeSet<String>,
    referenced_types: BTreeSet<String>,
    uses_serde_derive: bool,
    is_generic: bool,
    is_enum: bool,
    has_non_exhaustive: bool,
    variants: BTreeSet<String>,
    derived_traits: BTreeSet<String>,
    inherent_impls: Vec<CandidateImpl>,
    assoc_items: BTreeSet<String>,
    unextracted_inherent_methods: BTreeSet<String>,
}

impl CandidateType {
    fn allows_assoc_item(&self, item: &str) -> bool {
        self.variants.contains(item)
            || self.assoc_items.contains(item)
            || (item == "default" && self.derived_traits.contains("Default"))
            || (item == "clone" && self.derived_traits.contains("Clone"))
    }
}

fn is_allowed_root(root: &str, allowed_crates: &BTreeSet<String>) -> bool {
    STD_CRATE_ROOTS.contains(&root) || allowed_crates.contains(root)
}

fn collect_candidate_types(
    bundle: &SharedLibBundle,
    types_by_hash: &BTreeMap<&str, &StructuralTypeCluster>,
    sources: &BTreeMap<(String, String), String>,
    parsed_sources: &BTreeMap<(String, String), ParsedSource>,
    allowed_crates: &BTreeSet<String>,
    allow_serde: bool,
) -> BTreeMap<String, CandidateType> {
    // First pass: collect every FirstParty Rust struct/enum member in bundle.type_cluster_hashes
    // so types referencing sibling bundle types can be validated together.
    let mut raw_entries: Vec<(&TypeMemberRef, &ParsedSource, &str)> = Vec::new();
    let mut all_candidate_names: BTreeSet<String> = BTreeSet::new();

    for hash in &bundle.type_cluster_hashes {
        let Some(tc) = types_by_hash.get(hash.as_str()) else {
            continue;
        };
        if tc.language.is_some_and(|l| l != SourceLanguage::Rust) {
            continue;
        }
        if !matches!(tc.kind, TypeDeclKind::Struct | TypeDeclKind::Enum) {
            continue;
        }
        let mut members: Vec<&TypeMemberRef> = tc
            .members
            .iter()
            .filter(|m| m.role.is_first_party())
            .collect();
        members.sort_by(|a, b| {
            a.repo
                .cmp(&b.repo)
                .then_with(|| a.path.cmp(&b.path))
                .then_with(|| a.line.cmp(&b.line))
                .then_with(|| a.name.cmp(&b.name))
        });
        for m in members {
            let key = (m.repo.clone(), m.path.clone());
            if let (Some(parsed), Some(src)) = (parsed_sources.get(&key), sources.get(&key))
                && let Some((found, _)) = find_module_type_with_items(&parsed.file, m)
            {
                all_candidate_names.insert(found.ident().to_string());
                raw_entries.push((m, parsed, src.as_str()));
            }
        }
    }

    let mut candidates: BTreeMap<String, CandidateType> = BTreeMap::new();
    let mut type_origins: BTreeMap<String, (&ParsedSource, &str, &[syn::Item])> = BTreeMap::new();
    for (m, parsed, src) in raw_entries {
        let Some((found, module_items)) = find_module_type_with_items(&parsed.file, m) else {
            continue;
        };
        let name = found.ident().to_string();
        if candidates.contains_key(&name) {
            continue;
        }
        if let Ok(cand) = validate_and_render_type(
            &found,
            &parsed.use_map,
            allowed_crates,
            &all_candidate_names,
            allow_serde,
        ) {
            candidates.insert(name.clone(), cand);
            type_origins.insert(name, (parsed, src, module_items));
        }
    }

    // Fixed-point prune: drop any candidate referencing a sibling type name that failed validation.
    loop {
        let valid_names: BTreeSet<String> = candidates.keys().cloned().collect();
        let before = candidates.len();
        candidates.retain(|name, c| {
            c.referenced_types
                .iter()
                .all(|dep| dep == name || valid_names.contains(dep))
        });
        if candidates.len() == before {
            break;
        }
    }

    // Second pass: co-extract safe inherent `impl` blocks (and pure same-module `const`s
    // referenced by them) for every surviving candidate type.
    let snapshot = candidates.clone();
    let mut collected_impls: BTreeMap<String, (Vec<CandidateImpl>, BTreeSet<String>)> =
        BTreeMap::new();
    for name in snapshot.keys() {
        let Some(&(parsed, src, module_items)) = type_origins.get(name) else {
            continue;
        };
        let (impls, unextracted) = collect_inherent_impls_for_type(
            name,
            src,
            module_items,
            &parsed.use_map,
            allowed_crates,
            &snapshot,
        );
        collected_impls.insert(name.clone(), (impls, unextracted));
    }

    // Detect conflicting module `const` definitions (same name, different token streams) across
    // different candidate types and drop any `impl` block referencing a conflicting const.
    let mut const_tokens_by_name: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (impls, _) in collected_impls.values() {
        for imp in impls {
            for (cname, cval) in &imp.referenced_consts {
                const_tokens_by_name
                    .entry(cname.clone())
                    .or_default()
                    .insert(cval.normalized_tokens.clone());
            }
        }
    }
    let conflicting_consts: BTreeSet<String> = const_tokens_by_name
        .into_iter()
        .filter(|(_, variants)| variants.len() > 1)
        .map(|(name, _)| name)
        .collect();

    for (name, (impls, mut unextracted)) in collected_impls {
        let Some(cand) = candidates.get_mut(&name) else {
            continue;
        };
        let mut kept_impls = Vec::new();
        for imp in impls {
            if imp
                .referenced_consts
                .keys()
                .any(|c| conflicting_consts.contains(c))
            {
                unextracted.extend(imp.assoc_items);
                continue;
            }
            cand.assoc_items.extend(imp.assoc_items.iter().cloned());
            cand.referenced_types
                .extend(imp.referenced_types.iter().cloned());
            for c in imp.referenced_consts.values() {
                cand.referenced_types
                    .extend(c.referenced_types.iter().cloned());
            }
            kept_impls.push(imp);
        }
        cand.inherent_impls = kept_impls;
        cand.unextracted_inherent_methods = unextracted;
    }

    candidates
}

struct PendingImplBlock {
    header: String,
    uses: BTreeSet<String>,
    referenced_types: BTreeSet<String>,
    items: Vec<ValidatedImplItem>,
}

struct ValidatedImplItem {
    name: String,
    rendered: String,
    uses: BTreeSet<String>,
    referenced_types: BTreeSet<String>,
    referenced_consts: BTreeMap<String, CandidateConst>,
    called_self_assocs: BTreeSet<String>,
    called_methods: BTreeSet<String>,
}

fn impl_self_type_name(ty: &syn::Type) -> Option<String> {
    let syn::Type::Path(tp) = ty else {
        return None;
    };
    if tp.qself.is_some() || tp.path.leading_colon.is_some() || tp.path.segments.len() != 1 {
        return None;
    }
    tp.path.segments.first().map(|s| s.ident.to_string())
}

fn collect_inherent_impls_for_type(
    type_name: &str,
    src: &str,
    module_items: &[syn::Item],
    use_map: &FileUseMap,
    allowed_crates: &BTreeSet<String>,
    candidate_types: &BTreeMap<String, CandidateType>,
) -> (Vec<CandidateImpl>, BTreeSet<String>) {
    let mut module_consts: BTreeMap<String, &syn::ItemConst> = BTreeMap::new();
    for item in module_items {
        if let syn::Item::Const(c) = item {
            module_consts.insert(c.ident.to_string(), c);
        }
    }

    let sibling_names: BTreeSet<String> = candidate_types.keys().cloned().collect();
    let type_variants: BTreeSet<String> = candidate_types
        .get(type_name)
        .map(|ct| ct.variants.clone())
        .unwrap_or_default();
    let type_derives: BTreeSet<String> = candidate_types
        .get(type_name)
        .map(|ct| ct.derived_traits.clone())
        .unwrap_or_default();

    let mut per_block_items: Vec<PendingImplBlock> = Vec::new();
    let mut unextracted: BTreeSet<String> = BTreeSet::new();

    for item in module_items {
        let syn::Item::Impl(imp) = item else {
            continue;
        };
        if imp.trait_.is_some() || impl_self_type_name(&imp.self_ty).as_deref() != Some(type_name) {
            continue;
        }
        let all_method_names: Vec<String> = imp
            .items
            .iter()
            .filter_map(|ii| match ii {
                syn::ImplItem::Fn(f) => Some(f.sig.ident.to_string()),
                syn::ImplItem::Const(c) => Some(c.ident.to_string()),
                _ => None,
            })
            .collect();

        if imp.unsafety.is_some()
            || find_cfg_attr(&imp.attrs).is_some()
            || imp.attrs.iter().any(|a| {
                matches!(a.style, syn::AttrStyle::Outer)
                    && attr_ident_name(a).is_none_or(|n| !SAFE_FN_ATTRS.contains(&n.as_str()))
            })
        {
            unextracted.extend(all_method_names);
            continue;
        }

        let mut impl_generics = BTreeSet::new();
        for p in imp.generics.type_params() {
            impl_generics.insert(p.ident.to_string());
        }
        for p in imp.generics.const_params() {
            impl_generics.insert(p.ident.to_string());
        }
        let mut header_checker = TypePathChecker {
            own_name: type_name,
            generic_params: &impl_generics,
            use_map,
            allowed_crates,
            sibling_types: &sibling_names,
            needed_uses: BTreeSet::new(),
            referenced_siblings: BTreeSet::new(),
            error: None,
        };
        header_checker.visit_generics(&imp.generics);
        header_checker.visit_type(&imp.self_ty);
        if header_checker.error.is_some() {
            unextracted.extend(all_method_names);
            continue;
        }

        let header = render_impl_header(imp);
        let mut validated = Vec::new();
        for ii in &imp.items {
            match ii {
                syn::ImplItem::Fn(method) => {
                    let mname = method.sig.ident.to_string();
                    match validate_inherent_method(
                        type_name,
                        &impl_generics,
                        method,
                        src,
                        &ImplCheckCtx {
                            use_map,
                            allowed_crates,
                            candidate_types,
                            module_consts: &module_consts,
                        },
                    ) {
                        Ok(item) => validated.push(item),
                        Err(_) => {
                            unextracted.insert(mname);
                        }
                    }
                }
                syn::ImplItem::Const(c) => {
                    let cname = c.ident.to_string();
                    match validate_inherent_const(
                        type_name,
                        &impl_generics,
                        c,
                        src,
                        &ImplCheckCtx {
                            use_map,
                            allowed_crates,
                            candidate_types,
                            module_consts: &module_consts,
                        },
                    ) {
                        Ok(item) => validated.push(item),
                        Err(_) => {
                            unextracted.insert(cname);
                        }
                    }
                }
                _ => {}
            }
        }
        if !validated.is_empty() {
            per_block_items.push(PendingImplBlock {
                header,
                uses: header_checker.needed_uses,
                referenced_types: header_checker.referenced_siblings,
                items: validated,
            });
        }
    }

    // Fixed-point prune: drop any inherent item calling an unextracted `Self::assoc` or
    // unextracted inherent method on `Self`.
    loop {
        let surviving: BTreeSet<String> = per_block_items
            .iter()
            .flat_map(|b| b.items.iter().map(|i| i.name.clone()))
            .collect();
        let before = surviving.len();
        for block in &mut per_block_items {
            block.items.retain(|item| {
                let self_assocs_ok = item.called_self_assocs.iter().all(|a| {
                    surviving.contains(a)
                        || type_variants.contains(a)
                        || (a == "default" && type_derives.contains("Default"))
                        || (a == "clone" && type_derives.contains("Clone"))
                });
                let methods_ok = item.called_methods.iter().all(|m| !unextracted.contains(m));
                if self_assocs_ok && methods_ok {
                    true
                } else {
                    unextracted.insert(item.name.clone());
                    false
                }
            });
        }
        let after = per_block_items.iter().flat_map(|b| b.items.iter()).count();
        if after == before {
            break;
        }
    }

    let mut out_impls = Vec::new();
    for block in per_block_items {
        if block.items.is_empty() {
            continue;
        }
        let mut uses = block.uses;
        let mut referenced_types = block.referenced_types;
        let mut referenced_consts = BTreeMap::new();
        let mut assoc_items = BTreeSet::new();
        let mut body = String::new();
        for (idx, item) in block.items.iter().enumerate() {
            if idx > 0 {
                body.push('\n');
            }
            for line in item.rendered.lines() {
                if line.is_empty() {
                    body.push('\n');
                } else {
                    let _ = writeln!(body, "    {line}");
                }
            }
            uses.extend(item.uses.iter().cloned());
            referenced_types.extend(item.referenced_types.iter().cloned());
            for (k, v) in &item.referenced_consts {
                referenced_consts.insert(k.clone(), v.clone());
            }
            assoc_items.insert(item.name.clone());
        }
        let rendered = format!("{} {{\n{body}}}", block.header);
        if syn::parse_str::<syn::ItemImpl>(&rendered).is_err() {
            unextracted.extend(assoc_items);
            continue;
        }
        out_impls.push(CandidateImpl {
            rendered,
            uses,
            referenced_types,
            referenced_consts,
            assoc_items,
        });
    }

    (out_impls, unextracted)
}

struct ImplCheckCtx<'a> {
    use_map: &'a FileUseMap,
    allowed_crates: &'a BTreeSet<String>,
    candidate_types: &'a BTreeMap<String, CandidateType>,
    module_consts: &'a BTreeMap<String, &'a syn::ItemConst>,
}

fn render_impl_header(imp: &syn::ItemImpl) -> String {
    let mut out = String::from("impl");
    if !imp.generics.params.is_empty() {
        let _ = write!(out, "{}", imp.generics.to_token_stream());
    }
    let _ = write!(out, " {}", imp.self_ty.to_token_stream());
    if let Some(wc) = &imp.generics.where_clause {
        let _ = write!(out, " {}", wc.to_token_stream());
    }
    out
}

fn validate_inherent_method(
    type_name: &str,
    impl_generics: &BTreeSet<String>,
    method: &syn::ImplItemFn,
    src: &str,
    ctx: &ImplCheckCtx<'_>,
) -> Result<ValidatedImplItem, String> {
    if method.sig.unsafety.is_some() || has_unsafe_in_block(&method.block) {
        return Err("inherent method contains `unsafe` code".to_owned());
    }
    if ctx
        .use_map
        .globs
        .iter()
        .any(|g| !is_allowed_root(&g.root_segment, ctx.allowed_crates))
    {
        return Err("source file contains disallowed glob import".to_owned());
    }
    for attr in &method.attrs {
        if attr_ident_name(attr).is_some_and(|n| is_cfg_attr_name(&n)) {
            return Err("inherent method has conditional compilation attribute".to_owned());
        }
        if matches!(attr.style, syn::AttrStyle::Outer)
            && attr_ident_name(attr).is_none_or(|n| !SAFE_FN_ATTRS.contains(&n.as_str()))
        {
            return Err("inherent method has non-extractable attribute".to_owned());
        }
    }

    let mut generic_params = impl_generics.clone();
    for p in method.sig.generics.type_params() {
        generic_params.insert(p.ident.to_string());
    }
    for p in method.sig.generics.const_params() {
        generic_params.insert(p.ident.to_string());
    }

    let mut checker = FnSafetyChecker {
        fn_name: method.sig.ident.to_string(),
        self_type_name: Some(type_name),
        generic_params,
        use_map: ctx.use_map,
        allowed_crates: ctx.allowed_crates,
        candidate_types: ctx.candidate_types,
        module_consts: Some(ctx.module_consts),
        env: LexicalEnv::new(ConstScope::default()),
        in_signature: false,
        sig_uses_co_extracted_type: false,
        uses_methods: false,
        uses_write_macro: false,
        called_methods: BTreeSet::new(),
        called_self_assocs: BTreeSet::new(),
        needed_uses: BTreeSet::new(),
        referenced_types: BTreeSet::new(),
        referenced_consts: BTreeSet::new(),
        visiting_consts: BTreeSet::new(),
        error: None,
    };

    checker.env.scopes.push();
    for input in &method.sig.inputs {
        match input {
            syn::FnArg::Receiver(_) => {
                checker
                    .env
                    .scopes
                    .insert_all(BTreeMap::from([("self".to_owned(), ())]));
            }
            syn::FnArg::Typed(pt) => {
                checker.bind_pattern(&pt.pat);
            }
        }
    }
    checker.in_signature = true;
    checker.visit_signature(&method.sig);
    checker.in_signature = false;
    checker.visit_block(&method.block);
    checker.env.scopes.pop();

    if let Some(err) = checker.error {
        return Err(err);
    }

    if checker.uses_methods {
        let mut method_names = checker.called_methods.clone();
        if checker.uses_write_macro {
            method_names.insert("write_fmt".to_owned());
        }
        if method_names
            .iter()
            .any(|m| ctx.use_map.local_trait_methods.contains(m.as_str()))
        {
            return Err("inherent method calls local trait method".to_owned());
        }
        check_method_trait_imports(
            ctx.use_map,
            ctx.allowed_crates,
            ctx.candidate_types,
            &method_names,
            checker.uses_write_macro,
            &mut checker.needed_uses,
        )?;
    }

    let referenced_consts = render_referenced_consts(
        &checker.referenced_consts,
        ctx.module_consts,
        src,
        ctx.use_map,
        ctx.allowed_crates,
        ctx.candidate_types,
    )?;

    let rendered = extract_impl_fn_source_as_pub(src, method)?;
    Ok(ValidatedImplItem {
        name: method.sig.ident.to_string(),
        rendered,
        uses: checker.needed_uses,
        referenced_types: checker.referenced_types,
        referenced_consts,
        called_self_assocs: checker.called_self_assocs,
        called_methods: checker.called_methods,
    })
}

fn validate_inherent_const(
    type_name: &str,
    impl_generics: &BTreeSet<String>,
    item_const: &syn::ImplItemConst,
    src: &str,
    ctx: &ImplCheckCtx<'_>,
) -> Result<ValidatedImplItem, String> {
    if has_unsafe_in_expr(&item_const.expr) {
        return Err("inherent const contains `unsafe` code".to_owned());
    }
    if find_cfg_attr(&item_const.attrs).is_some() {
        return Err("inherent const has conditional compilation attribute".to_owned());
    }

    let mut checker = FnSafetyChecker {
        fn_name: item_const.ident.to_string(),
        self_type_name: Some(type_name),
        generic_params: impl_generics.clone(),
        use_map: ctx.use_map,
        allowed_crates: ctx.allowed_crates,
        candidate_types: ctx.candidate_types,
        module_consts: Some(ctx.module_consts),
        env: LexicalEnv::new(ConstScope::default()),
        in_signature: false,
        sig_uses_co_extracted_type: false,
        uses_methods: false,
        uses_write_macro: false,
        called_methods: BTreeSet::new(),
        called_self_assocs: BTreeSet::new(),
        needed_uses: BTreeSet::new(),
        referenced_types: BTreeSet::new(),
        referenced_consts: BTreeSet::new(),
        visiting_consts: BTreeSet::new(),
        error: None,
    };
    checker.visit_type(&item_const.ty);
    checker.visit_expr(&item_const.expr);
    if let Some(err) = checker.error {
        return Err(err);
    }

    let referenced_consts = render_referenced_consts(
        &checker.referenced_consts,
        ctx.module_consts,
        src,
        ctx.use_map,
        ctx.allowed_crates,
        ctx.candidate_types,
    )?;

    let rendered = format!(
        "pub const {}: {} = {};",
        item_const.ident,
        item_const.ty.to_token_stream(),
        item_const.expr.to_token_stream()
    );
    Ok(ValidatedImplItem {
        name: item_const.ident.to_string(),
        rendered,
        uses: checker.needed_uses,
        referenced_types: checker.referenced_types,
        referenced_consts,
        called_self_assocs: checker.called_self_assocs,
        called_methods: checker.called_methods,
    })
}

fn render_referenced_consts(
    const_names: &BTreeSet<String>,
    module_consts: &BTreeMap<String, &syn::ItemConst>,
    src: &str,
    use_map: &FileUseMap,
    allowed_crates: &BTreeSet<String>,
    candidate_types: &BTreeMap<String, CandidateType>,
) -> Result<BTreeMap<String, CandidateConst>, String> {
    let mut out = BTreeMap::new();
    for name in const_names {
        let item = module_consts
            .get(name)
            .ok_or_else(|| format!("referenced const `{name}` missing from module"))?;
        let mut checker = FnSafetyChecker {
            fn_name: name.clone(),
            self_type_name: None,
            generic_params: BTreeSet::new(),
            use_map,
            allowed_crates,
            candidate_types,
            module_consts: Some(module_consts),
            env: LexicalEnv::new(ConstScope::default()),
            in_signature: false,
            sig_uses_co_extracted_type: false,
            uses_methods: false,
            uses_write_macro: false,
            called_methods: BTreeSet::new(),
            called_self_assocs: BTreeSet::new(),
            needed_uses: BTreeSet::new(),
            referenced_types: BTreeSet::new(),
            referenced_consts: BTreeSet::new(),
            visiting_consts: BTreeSet::from([name.clone()]),
            error: None,
        };
        checker.visit_type(&item.ty);
        checker.visit_expr(&item.expr);
        if let Some(err) = checker.error {
            return Err(err);
        }
        let rendered = extract_const_source(src, item)?;
        let normalized_tokens = format!(
            "{} = {}",
            item.ty.to_token_stream(),
            item.expr.to_token_stream()
        );
        out.insert(
            name.clone(),
            CandidateConst {
                rendered,
                normalized_tokens,
                uses: checker.needed_uses,
                referenced_types: checker.referenced_types,
            },
        );
    }
    Ok(out)
}

fn extract_impl_fn_source_as_pub(src: &str, method: &syn::ImplItemFn) -> Result<String, String> {
    let sig_start = span_start_byte(src, first_sig_token_span(&method.sig), "method signature")?;
    let head_start = match &method.vis {
        syn::Visibility::Public(token) => span_start_byte(src, token.span, "visibility")?,
        syn::Visibility::Restricted(r) => span_start_byte(src, r.pub_token.span, "visibility")?,
        syn::Visibility::Inherited => sig_start,
    };
    let outer: Vec<&syn::Attribute> = method
        .attrs
        .iter()
        .filter(|a| matches!(a.style, syn::AttrStyle::Outer))
        .collect();
    let starts = outer
        .iter()
        .map(|a| span_start_byte(src, a.pound_token.span, "attribute"))
        .collect::<Result<Vec<usize>, String>>()?;
    let mut attrs = String::new();
    for (idx, (attr, start)) in outer.iter().zip(&starts).enumerate() {
        let end = starts.get(idx + 1).copied().unwrap_or(head_start);
        let chunk = src
            .get(*start..end)
            .ok_or_else(|| "attribute span precedes method head inconsistently".to_owned())?;
        if attr_ident_name(attr).is_some_and(|n| COPYABLE_FN_ATTRS.contains(&n.as_str())) {
            attrs.push_str(chunk);
        }
    }
    let (_, block_end) = block_byte_span(src, &method.block)?;
    let rest = src
        .get(sig_start..block_end)
        .ok_or_else(|| "method signature span is inconsistent".to_owned())?;
    let rendered = dedent_item(&format!("{attrs}pub {rest}"));
    syn::parse_str::<syn::ImplItemFn>(&rendered).map_err(|e| {
        format!(
            "rendered pub method `{}` failed parse: {e}",
            method.sig.ident
        )
    })?;
    Ok(rendered)
}

fn extract_const_source(src: &str, item_const: &syn::ItemConst) -> Result<String, String> {
    let start = span_start_byte(src, item_const.const_token.span, "const start")?;
    let end = span_end_byte(src, item_const.semi_token.span, "const end")?;
    let slice = src
        .get(start..end)
        .ok_or_else(|| "const byte span is inconsistent".to_owned())?;
    let rendered = dedent_item(slice);
    syn::parse_file(&rendered).map_err(|e| {
        format!(
            "rendered const `{}` failed syn::parse_file: {e}",
            item_const.ident
        )
    })?;
    Ok(rendered)
}

fn check_method_trait_imports(
    use_map: &FileUseMap,
    allowed_crates: &BTreeSet<String>,
    candidate_types: &BTreeMap<String, CandidateType>,
    method_names: &BTreeSet<String>,
    uses_write_macro: bool,
    needed_uses: &mut BTreeSet<String>,
) -> Result<(), String> {
    let needs_trait_import = uses_write_macro
        || method_names
            .iter()
            .any(|m| !crate::semantic::is_safe_inherent_or_prelude_method(m));

    for leaf in &use_map.anon_traits {
        if is_allowed_root(&leaf.root_segment, allowed_crates) {
            if known_import_methods(&leaf.path) != Some(&[]) {
                needed_uses.insert(leaf.statement.clone());
            }
        } else if known_import_methods(&leaf.path)
            .is_none_or(|methods| methods.iter().any(|m| method_names.contains(*m)))
        {
            return Err(format!(
                "method calls while source file imports disallowed anonymous trait `{}`",
                leaf.statement
            ));
        }
    }

    for g in &use_map.globs {
        needed_uses.insert(g.statement.clone());
    }

    for leaves in use_map.by_binding.values() {
        for leaf in leaves {
            if !is_pascal_case_trait_ident(&leaf.orig_ident)
                || candidate_types.contains_key(&leaf.orig_ident)
            {
                continue;
            }
            match known_import_methods(&leaf.path) {
                Some(&[]) => {}
                Some(methods) => {
                    if methods.iter().any(|m| method_names.contains(*m)) {
                        if is_allowed_root(&leaf.root_segment, allowed_crates) {
                            needed_uses.insert(leaf.statement.clone());
                        } else {
                            return Err(format!(
                                "calls method provided by disallowed trait `{}`",
                                leaf.statement
                            ));
                        }
                    }
                }
                None => {
                    if is_allowed_root(&leaf.root_segment, allowed_crates) {
                        if needs_trait_import {
                            needed_uses.insert(leaf.statement.clone());
                        }
                    } else {
                        return Err(format!(
                            "calls methods while source file imports disallowed PascalCase trait candidate `{}`",
                            leaf.statement
                        ));
                    }
                }
            }
        }
    }
    Ok(())
}

fn validate_and_render_type(
    found: &FoundType<'_>,
    use_map: &FileUseMap,
    allowed_crates: &BTreeSet<String>,
    sibling_types: &BTreeSet<String>,
    allow_serde: bool,
) -> Result<CandidateType, String> {
    let type_name = found.ident().to_string();

    if let Some(bad_glob) = use_map
        .globs
        .iter()
        .find(|g| !is_allowed_root(&g.root_segment, allowed_crates))
    {
        return Err(format!(
            "source file for type `{type_name}` contains disallowed glob import `{}`",
            bad_glob.statement
        ));
    }

    if let Some(cfg) = find_cfg_attr(found.attrs()) {
        return Err(format!(
            "type `{type_name}` has conditional attribute `{}`",
            cfg.to_token_stream()
        ));
    }
    match found {
        FoundType::Struct(s) => {
            for field in &s.fields {
                if let Some(cfg) = find_cfg_attr(&field.attrs) {
                    return Err(format!(
                        "type `{type_name}` field has conditional attribute `{}`",
                        cfg.to_token_stream()
                    ));
                }
            }
        }
        FoundType::Enum(e) => {
            for variant in &e.variants {
                if let Some(cfg) = find_cfg_attr(&variant.attrs) {
                    return Err(format!(
                        "type `{type_name}` variant has conditional attribute `{}`",
                        cfg.to_token_stream()
                    ));
                }
                for field in &variant.fields {
                    if let Some(cfg) = find_cfg_attr(&field.attrs) {
                        return Err(format!(
                            "type `{type_name}` variant field has conditional attribute `{}`",
                            cfg.to_token_stream()
                        ));
                    }
                }
            }
        }
    }

    let generics = match found {
        FoundType::Struct(s) => &s.generics,
        FoundType::Enum(e) => &e.generics,
    };
    let mut generics_params = BTreeSet::new();
    for p in generics.type_params() {
        generics_params.insert(p.ident.to_string());
    }
    for p in generics.const_params() {
        generics_params.insert(p.ident.to_string());
    }
    // Any lifetime, type, or const generic parameter makes `type_name::<super::T>()` invalid.
    let is_generic = !generics.params.is_empty();

    // Check every type path inside fields/variants/generics.
    let mut checker = TypePathChecker {
        own_name: &type_name,
        generic_params: &generics_params,
        use_map,
        allowed_crates,
        sibling_types,
        needed_uses: BTreeSet::new(),
        referenced_siblings: BTreeSet::new(),
        error: None,
    };
    match found {
        FoundType::Struct(s) => {
            checker.visit_generics(&s.generics);
            checker.visit_fields(&s.fields);
        }
        FoundType::Enum(e) => {
            checker.visit_generics(&e.generics);
            for v in &e.variants {
                checker.visit_fields(&v.fields);
            }
        }
    }
    if let Some(err) = checker.error {
        return Err(err);
    }

    let mut needed_uses = checker.needed_uses;
    let referenced_siblings = checker.referenced_siblings;
    let mut attr_effects = TypeAttrEffects::default();
    let filtered_attrs = filter_type_attrs(
        found.attrs(),
        use_map,
        allowed_crates,
        allow_serde,
        &mut needed_uses,
        &mut attr_effects,
    );
    let is_enum = matches!(found, FoundType::Enum(_));
    let has_non_exhaustive = filtered_attrs
        .iter()
        .any(|a| attr_ident_name(a).as_deref() == Some("non_exhaustive"));
    let variants: BTreeSet<String> = match found {
        FoundType::Struct(_) => BTreeSet::new(),
        FoundType::Enum(e) => e.variants.iter().map(|v| v.ident.to_string()).collect(),
    };

    let pub_vis: syn::Visibility =
        syn::parse_str("pub").map_err(|e| format!("failed to construct `pub` visibility: {e}"))?;

    let rendered = match found {
        FoundType::Struct(s) => {
            let mut cloned = (*s).clone();
            cloned.vis = pub_vis.clone();
            cloned.attrs = filtered_attrs;
            for field in &mut cloned.fields {
                if !matches!(field.vis, syn::Visibility::Inherited) {
                    field.vis = pub_vis.clone();
                }
                field.attrs = filter_member_attrs(&field.attrs, allow_serde);
            }
            format_syn_type_item(&syn::Item::Struct(cloned))?
        }
        FoundType::Enum(e) => {
            let mut cloned = (*e).clone();
            cloned.vis = pub_vis;
            cloned.attrs = filtered_attrs;
            for variant in &mut cloned.variants {
                variant.attrs = filter_member_attrs(&variant.attrs, allow_serde);
                for field in &mut variant.fields {
                    field.attrs = filter_member_attrs(&field.attrs, allow_serde);
                }
            }
            format_syn_type_item(&syn::Item::Enum(cloned))?
        }
    };

    Ok(CandidateType {
        name: type_name,
        rendered,
        uses: needed_uses,
        referenced_types: referenced_siblings,
        uses_serde_derive: attr_effects.uses_serde_derive,
        is_generic,
        is_enum,
        has_non_exhaustive,
        variants,
        derived_traits: attr_effects.derived_traits,
        inherent_impls: Vec::new(),
        assoc_items: BTreeSet::new(),
        unextracted_inherent_methods: BTreeSet::new(),
    })
}

fn format_syn_type_item(item: &syn::Item) -> Result<String, String> {
    let mut out = String::new();
    match item {
        syn::Item::Struct(s) => {
            for attr in &s.attrs {
                let _ = writeln!(out, "{}", attr.to_token_stream());
            }
            let _ = write!(
                out,
                "pub struct {}{}",
                s.ident,
                s.generics.to_token_stream()
            );
            if let Some(wc) = &s.generics.where_clause {
                let _ = write!(out, " {}", wc.to_token_stream());
            }
            match &s.fields {
                syn::Fields::Named(named) => {
                    out.push_str(" {\n");
                    for f in &named.named {
                        for attr in &f.attrs {
                            let _ = writeln!(out, "    {}", attr.to_token_stream());
                        }
                        let vis_prefix = match &f.vis {
                            syn::Visibility::Inherited => "",
                            _ => "pub ",
                        };
                        if let Some(ident) = &f.ident {
                            let _ = writeln!(
                                out,
                                "    {vis_prefix}{ident}: {},",
                                f.ty.to_token_stream()
                            );
                        }
                    }
                    out.push('}');
                }
                syn::Fields::Unnamed(unnamed) => {
                    out.push('(');
                    let parts: Vec<String> = unnamed
                        .unnamed
                        .iter()
                        .map(|f| {
                            let vis_prefix = match &f.vis {
                                syn::Visibility::Inherited => "",
                                _ => "pub ",
                            };
                            format!("{vis_prefix}{}", f.ty.to_token_stream())
                        })
                        .collect();
                    out.push_str(&parts.join(", "));
                    out.push_str(");");
                }
                syn::Fields::Unit => out.push(';'),
            }
        }
        syn::Item::Enum(e) => {
            for attr in &e.attrs {
                let _ = writeln!(out, "{}", attr.to_token_stream());
            }
            let _ = write!(out, "pub enum {}{}", e.ident, e.generics.to_token_stream());
            if let Some(wc) = &e.generics.where_clause {
                let _ = write!(out, " {}", wc.to_token_stream());
            }
            out.push_str(" {\n");
            for v in &e.variants {
                for attr in &v.attrs {
                    let _ = writeln!(out, "    {}", attr.to_token_stream());
                }
                let _ = write!(out, "    {}", v.ident);
                match &v.fields {
                    syn::Fields::Unit => {}
                    syn::Fields::Unnamed(u) => {
                        let parts: Vec<String> = u
                            .unnamed
                            .iter()
                            .map(|f| f.ty.to_token_stream().to_string())
                            .collect();
                        let _ = write!(out, "({})", parts.join(", "));
                    }
                    syn::Fields::Named(n) => {
                        out.push_str(" {\n");
                        for f in &n.named {
                            for attr in &f.attrs {
                                let _ = writeln!(out, "        {}", attr.to_token_stream());
                            }
                            if let Some(ident) = &f.ident {
                                let _ =
                                    writeln!(out, "        {ident}: {},", f.ty.to_token_stream());
                            }
                        }
                        out.push_str("    }");
                    }
                }
                out.push_str(",\n");
            }
            out.push('}');
        }
        _ => return Err("unexpected non-struct/enum item".to_owned()),
    }
    syn::parse_file(&out)
        .map_err(|e| format!("rendered co-extracted type failed syn::parse_file: {e}"))?;
    Ok(out)
}

fn filter_member_attrs(attrs: &[syn::Attribute], allow_serde: bool) -> Vec<syn::Attribute> {
    attrs
        .iter()
        .filter(|a| {
            matches!(a.style, syn::AttrStyle::Outer)
                && attr_ident_name(a).is_some_and(|n| {
                    SAFE_TYPE_ATTRS.contains(&n.as_str()) || (allow_serde && n == "serde")
                })
        })
        .cloned()
        .collect()
}

#[derive(Default)]
struct TypeAttrEffects {
    uses_serde_derive: bool,
    derived_traits: BTreeSet<String>,
}

fn filter_type_attrs(
    attrs: &[syn::Attribute],
    use_map: &FileUseMap,
    allowed_crates: &BTreeSet<String>,
    allow_serde: bool,
    needed_uses: &mut BTreeSet<String>,
    effects: &mut TypeAttrEffects,
) -> Vec<syn::Attribute> {
    let mut out = Vec::new();
    for attr in attrs {
        if !matches!(attr.style, syn::AttrStyle::Outer) {
            continue;
        }
        let Some(name) = attr_ident_name(attr) else {
            continue;
        };
        if SAFE_TYPE_ATTRS.contains(&name.as_str()) || (name == "serde" && allow_serde) {
            out.push(attr.clone());
        } else if name == "derive"
            && let Ok(paths) =
                attr.parse_args_with(Punctuated::<syn::Path, syn::Token![,]>::parse_terminated)
        {
            let mut kept = Vec::new();
            for p in paths {
                let segs: Vec<String> = p.segments.iter().map(|s| s.ident.to_string()).collect();
                match segs.as_slice() {
                    [single] if STD_DERIVES.contains(&single.as_str()) => {
                        effects.derived_traits.insert(single.clone());
                        kept.push(p.to_token_stream().to_string());
                    }
                    [single]
                        if allow_serde
                            && matches!(single.as_str(), "Serialize" | "Deserialize") =>
                    {
                        effects.uses_serde_derive = true;
                        effects.derived_traits.insert(single.clone());
                        if let Some(leaf) = use_map.lookup_binding(single)
                            && is_allowed_root(&leaf.root_segment, allowed_crates)
                        {
                            needed_uses.insert(leaf.statement.clone());
                        } else {
                            needed_uses.insert(format!("use serde::{single};"));
                        }
                        kept.push(single.clone());
                    }
                    [root, tail] if root == "serde" && allow_serde => {
                        if matches!(tail.as_str(), "Serialize" | "Deserialize") {
                            effects.uses_serde_derive = true;
                            effects.derived_traits.insert(tail.clone());
                        }
                        kept.push(p.to_token_stream().to_string());
                    }
                    [root, ..] if is_allowed_root(root, allowed_crates) => {
                        if let Some(last) = segs.last() {
                            effects.derived_traits.insert(last.clone());
                        }
                        kept.push(p.to_token_stream().to_string());
                    }
                    _ => {}
                }
            }
            if !kept.is_empty()
                && let Ok(parsed) = syn::parse_str::<syn::File>(&format!(
                    "#[derive({})]\nstruct _X;",
                    kept.join(", ")
                ))
                && let Some(syn::Item::Struct(s)) = parsed.items.first()
                && let Some(derive_attr) = s.attrs.first()
            {
                out.push(derive_attr.clone());
            }
        }
    }
    out
}

struct TypePathChecker<'a> {
    own_name: &'a str,
    generic_params: &'a BTreeSet<String>,
    use_map: &'a FileUseMap,
    allowed_crates: &'a BTreeSet<String>,
    sibling_types: &'a BTreeSet<String>,
    needed_uses: BTreeSet<String>,
    referenced_siblings: BTreeSet<String>,
    error: Option<String>,
}

impl<'ast> Visit<'ast> for TypePathChecker<'_> {
    fn visit_type_path(&mut self, node: &'ast syn::TypePath) {
        if self.error.is_some() {
            return;
        }
        if (node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0))
            && let Some(first_seg) = node.path.segments.first()
        {
            let first = first_seg.ident.to_string();
            if first == "crate" || first == "self" || first == "super" {
                self.error = Some(format!(
                    "type references internal path `{}`",
                    node.path.to_token_stream()
                ));
                return;
            }
            if node.path.leading_colon.is_some() {
                if !is_allowed_root(&first, self.allowed_crates) {
                    self.error = Some(format!(
                        "type field uses external crate `{first}` not in minimal_external_deps"
                    ));
                    return;
                }
            } else if first == self.own_name
                || first == "Self"
                || self.generic_params.contains(&first)
            {
                // Always valid.
            } else if let Some(leaves) = self.use_map.lookup_bindings(&first) {
                // Check explicit imports BEFORE `PRELUDE_NAMES` so shadowed prelude names
                // (e.g. `use anyhow::Result;`) are never treated as stdlib prelude items.
                if leaves.len() == 1
                    && matches!(leaves[0].root_segment.as_str(), "crate" | "self" | "super")
                    && self.sibling_types.contains(&first)
                {
                    self.referenced_siblings.insert(first);
                } else if leaves
                    .iter()
                    .all(|leaf| is_allowed_root(&leaf.root_segment, self.allowed_crates))
                {
                    for leaf in leaves {
                        self.needed_uses.insert(leaf.statement.clone());
                    }
                } else {
                    let bad_root = leaves
                        .iter()
                        .find(|leaf| !is_allowed_root(&leaf.root_segment, self.allowed_crates))
                        .map_or("", |leaf| leaf.root_segment.as_str());
                    self.error = Some(format!(
                        "type field uses `{first}` imported from disallowed root `{bad_root}`"
                    ));
                    return;
                }
            } else if self.sibling_types.contains(&first) {
                self.referenced_siblings.insert(first);
            } else if self.use_map.local_type_decls.contains(&first) {
                // Reject local type declarations (e.g. `type Result<T> = ...;`) BEFORE
                // `PRELUDE_NAMES` so shadowed prelude names are never silently re-bound.
                self.error = Some(format!(
                    "type field references local declaration `{first}` not available in synthesized shared library"
                ));
                return;
            } else if PRELUDE_NAMES.contains(&first.as_str()) {
                // Guaranteed unshadowed std prelude name.
            } else if is_allowed_root(&first, self.allowed_crates) {
                // Qualified std/external path.
            } else {
                self.error = Some(format!(
                    "type field references unresolvable type `{}`",
                    node.path.to_token_stream()
                ));
                return;
            }
        }
        syn::visit::visit_type_path(self, node);
    }
}

// ---------------------------------------------------------------------------
// Function extractability, safety guards, and signature compatibility
// ---------------------------------------------------------------------------

struct FnExtractInfo {
    needed_uses: BTreeSet<String>,
    referenced_types: BTreeSet<String>,
    sig_uses_co_extracted_type: bool,
    has_unsafe: bool,
    is_generic: bool,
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
    struct Finder(bool);
    impl<'ast> Visit<'ast> for Finder {
        fn visit_type_impl_trait(&mut self, _: &'ast syn::TypeImplTrait) {
            self.0 = true;
        }
    }
    let mut finder = Finder(false);
    for input in &sig.inputs {
        finder.visit_fn_arg(input);
    }
    finder.0
}

struct UnsafeFinder(bool);

impl<'ast> Visit<'ast> for UnsafeFinder {
    fn visit_expr_unsafe(&mut self, _: &'ast syn::ExprUnsafe) {
        self.0 = true;
    }
    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if node.sig.unsafety.is_some() {
            self.0 = true;
        }
        syn::visit::visit_item_fn(self, node);
    }
    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        if node.unsafety.is_some() {
            self.0 = true;
        }
        syn::visit::visit_item_impl(self, node);
    }
    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        if node.unsafety.is_some() {
            self.0 = true;
        }
        syn::visit::visit_item_trait(self, node);
    }
}

fn has_unsafe_in_block(block: &syn::Block) -> bool {
    let mut finder = UnsafeFinder(false);
    finder.visit_block(block);
    finder.0
}

fn has_unsafe_in_expr(expr: &syn::Expr) -> bool {
    let mut finder = UnsafeFinder(false);
    finder.visit_expr(expr);
    finder.0
}

fn has_unsafe_code(func: &syn::ItemFn) -> bool {
    func.sig.unsafety.is_some() || has_unsafe_in_block(&func.block)
}

fn check_fn_extractable(
    func: &syn::ItemFn,
    use_map: &FileUseMap,
    allowed_crates: &BTreeSet<String>,
    candidate_types: &BTreeMap<String, CandidateType>,
) -> Result<FnExtractInfo, String> {
    if has_unsafe_code(func) {
        return Err("function contains `unsafe` code and requires manual review".to_owned());
    }
    if let Some(bad_glob) = use_map
        .globs
        .iter()
        .find(|g| !is_allowed_root(&g.root_segment, allowed_crates))
    {
        return Err(format!(
            "source file contains disallowed glob import `{}`",
            bad_glob.statement
        ));
    }
    let params = extract_simple_params(&func.sig)?;
    if has_impl_trait_in_inputs(&func.sig) {
        return Err("function signature uses `impl Trait` in parameter position".to_owned());
    }
    for attr in &func.attrs {
        if attr_ident_name(attr).is_some_and(|n| is_cfg_attr_name(&n)) {
            return Err(format!(
                "function has conditional compilation attribute `{}`",
                attr.to_token_stream()
            ));
        }
        if matches!(attr.style, syn::AttrStyle::Outer)
            && attr_ident_name(attr).is_none_or(|n| !SAFE_FN_ATTRS.contains(&n.as_str()))
        {
            return Err(format!(
                "function has non-extractable attribute `{}`",
                attr.to_token_stream()
            ));
        }
    }

    let mut generic_params = BTreeSet::new();
    for p in func.sig.generics.type_params() {
        generic_params.insert(p.ident.to_string());
    }
    for p in func.sig.generics.const_params() {
        generic_params.insert(p.ident.to_string());
    }
    // Include lifetime, type, and const generic params so smoke tests stay compile-safe.
    let is_generic = !func.sig.generics.params.is_empty();

    let mut checker = FnSafetyChecker {
        fn_name: func.sig.ident.to_string(),
        self_type_name: None,
        generic_params,
        use_map,
        allowed_crates,
        candidate_types,
        module_consts: None,
        env: LexicalEnv::new(ConstScope::default()),
        in_signature: false,
        sig_uses_co_extracted_type: false,
        uses_methods: false,
        uses_write_macro: false,
        called_methods: BTreeSet::new(),
        called_self_assocs: BTreeSet::new(),
        needed_uses: BTreeSet::new(),
        referenced_types: BTreeSet::new(),
        referenced_consts: BTreeSet::new(),
        visiting_consts: BTreeSet::new(),
        error: None,
    };

    checker.env.scopes.push();
    checker
        .env
        .scopes
        .insert_all(params.iter().map(|(n, _)| (n.clone(), ())).collect());
    checker.in_signature = true;
    checker.visit_signature(&func.sig);
    checker.in_signature = false;
    checker.visit_block(&func.block);
    checker.env.scopes.pop();

    if let Some(err) = checker.error {
        return Err(err);
    }

    if checker.uses_methods {
        let profile = crate::semantic::call_profile(func);
        let mut method_names = checker.called_methods;
        method_names.extend(profile.method_names);
        if checker.uses_write_macro {
            method_names.insert("write_fmt".to_owned());
        }

        if let Some(local_method) = method_names
            .iter()
            .find(|m| use_map.local_trait_methods.contains(m.as_str()))
        {
            return Err(format!(
                "function calls method `.{local_method}()` which may dispatch to a local trait in the source file"
            ));
        }

        for type_name in &checker.referenced_types {
            if let Some(ct) = candidate_types.get(type_name)
                && let Some(missing_method) = method_names
                    .iter()
                    .find(|m| ct.unextracted_inherent_methods.contains(m.as_str()))
            {
                return Err(format!(
                    "function calls inherent method `.{missing_method}()` on `{type_name}` which could not be co-extracted"
                ));
            }
        }

        let needs_trait_import = profile.needs_trait_import
            || checker.uses_write_macro
            || method_names
                .iter()
                .any(|m| !crate::semantic::is_safe_inherent_or_prelude_method(m));

        // Carry over allowed anonymous trait imports (`use std::fmt::Write as _;`), and
        // fail closed if a disallowed anonymous trait import could supply a called method.
        for leaf in &use_map.anon_traits {
            if is_allowed_root(&leaf.root_segment, allowed_crates) {
                if known_import_methods(&leaf.path) != Some(&[]) {
                    checker.needed_uses.insert(leaf.statement.clone());
                }
            } else if known_import_methods(&leaf.path)
                .is_none_or(|methods| methods.iter().any(|m| method_names.contains(*m)))
            {
                return Err(format!(
                    "function calls methods while source file imports disallowed anonymous trait `{}`",
                    leaf.statement
                ));
            }
        }

        // Carry over allowed globs (disallowed globs were already rejected above).
        for g in &use_map.globs {
            checker.needed_uses.insert(g.statement.clone());
        }

        // Carry over allowed named PascalCase trait imports (e.g. `use std::io::Read;`,
        // `use std::fmt::Write;`) when methods are called, and fail closed if a disallowed
        // PascalCase trait candidate is in scope.
        for leaves in use_map.by_binding.values() {
            for leaf in leaves {
                if !is_pascal_case_trait_ident(&leaf.orig_ident)
                    || candidate_types.contains_key(&leaf.orig_ident)
                {
                    continue;
                }
                match known_import_methods(&leaf.path) {
                    Some(&[]) => {}
                    Some(methods) => {
                        if methods.iter().any(|m| method_names.contains(*m)) {
                            if is_allowed_root(&leaf.root_segment, allowed_crates) {
                                checker.needed_uses.insert(leaf.statement.clone());
                            } else {
                                return Err(format!(
                                    "function calls method provided by disallowed trait `{}`",
                                    leaf.statement
                                ));
                            }
                        }
                    }
                    None => {
                        if is_allowed_root(&leaf.root_segment, allowed_crates) {
                            if needs_trait_import {
                                checker.needed_uses.insert(leaf.statement.clone());
                            }
                        } else {
                            return Err(format!(
                                "function calls methods while source file imports disallowed PascalCase trait candidate `{}`",
                                leaf.statement
                            ));
                        }
                    }
                }
            }
        }
    }

    Ok(FnExtractInfo {
        needed_uses: checker.needed_uses,
        referenced_types: checker.referenced_types,
        sig_uses_co_extracted_type: checker.sig_uses_co_extracted_type,
        has_unsafe: false,
        is_generic,
    })
}

struct FnSafetyChecker<'a> {
    fn_name: String,
    self_type_name: Option<&'a str>,
    generic_params: BTreeSet<String>,
    use_map: &'a FileUseMap,
    allowed_crates: &'a BTreeSet<String>,
    candidate_types: &'a BTreeMap<String, CandidateType>,
    module_consts: Option<&'a BTreeMap<String, &'a syn::ItemConst>>,
    env: LexicalEnv<()>,
    in_signature: bool,
    sig_uses_co_extracted_type: bool,
    uses_methods: bool,
    uses_write_macro: bool,
    called_methods: BTreeSet<String>,
    called_self_assocs: BTreeSet<String>,
    needed_uses: BTreeSet<String>,
    referenced_types: BTreeSet<String>,
    referenced_consts: BTreeSet<String>,
    visiting_consts: BTreeSet<String>,
    error: Option<String>,
}

impl LexicalHost for FnSafetyChecker<'_> {
    type Binding = ();

    fn env(&mut self) -> &mut LexicalEnv<()> {
        &mut self.env
    }

    fn bind_pattern(&mut self, pat: &syn::Pat) {
        let bound: BTreeMap<String, ()> = self
            .env
            .pattern_bindings(pat)
            .into_iter()
            .map(|b| (b.ident.to_string(), ()))
            .collect();
        self.env.scopes.insert_all(bound);
    }
}

impl FnSafetyChecker<'_> {
    fn fail(&mut self, msg: String) {
        if self.error.is_none() {
            self.error = Some(msg);
        }
    }

    fn check_candidate_type_assoc(&mut self, ct: &CandidateType, assoc: Option<&syn::PathSegment>) {
        if let Some(seg) = assoc {
            let assoc_name = seg.ident.to_string();
            if !ct.allows_assoc_item(&assoc_name) {
                self.fail(format!(
                    "references associated item `{}::{assoc_name}` not available on co-extracted type `{}`",
                    ct.name, ct.name
                ));
            }
        }
    }

    fn check_path(&mut self, path: &syn::Path, is_value_pos: bool) {
        if self.error.is_some() {
            return;
        }
        let Some(first_seg) = path.segments.first() else {
            return;
        };
        let first = first_seg.ident.to_string();

        // Allow `Self` and `Self::assoc` inside inherent `impl` methods on a co-extracted type.
        if first == "Self" && path.leading_colon.is_none() {
            if self.self_type_name.is_some() {
                if let Some(second) = path.segments.get(1) {
                    self.called_self_assocs.insert(second.ident.to_string());
                }
                return;
            }
            self.fail("references `Self` outside an inherent `impl`".to_owned());
            return;
        }

        // Handle internal crate/self/super paths.
        if first == "crate" || first == "self" || first == "super" {
            // Allow `self` local binding when checking an inherent method with a receiver.
            if first == "self"
                && is_value_pos
                && path.segments.len() == 1
                && self.env.scopes.lookup("self").is_some()
            {
                return;
            }
            // Allow `crate::<CoExtractedType>` (or `crate::<CoExtractedType>::Variant/Assoc`)
            // only when the type will live at the root of the synthesized crate.
            if first == "crate"
                && path.segments.len() >= 2
                && let Some(second) = path.segments.get(1)
            {
                let second_name = second.ident.to_string();
                if let Some(ct) = self.candidate_types.get(&second_name) {
                    if self.self_type_name != Some(second_name.as_str()) {
                        self.check_candidate_type_assoc(ct, path.segments.get(2));
                    } else if let Some(third) = path.segments.get(2) {
                        self.called_self_assocs.insert(third.ident.to_string());
                    }
                    self.referenced_types.insert(second_name);
                    if self.in_signature {
                        self.sig_uses_co_extracted_type = true;
                    }
                    return;
                }
            }
            self.fail(format!(
                "references internal path `{}` not available in synthesized shared library",
                path.to_token_stream()
            ));
            return;
        }

        if path.leading_colon.is_some() {
            if is_allowed_root(&first, self.allowed_crates) {
                return;
            }
            self.fail(format!(
                "references external crate `{first}` not in minimal_external_deps"
            ));
            return;
        }

        if is_value_pos
            && path.segments.len() == 1
            && (self.env.scopes.lookup(&first).is_some() || first == self.fn_name)
        {
            return;
        }

        if self.generic_params.contains(&first) || self.env.consts.contains(&first) {
            return;
        }

        // Check explicit file-level `use` bindings BEFORE `PRELUDE_NAMES` so shadowed prelude
        // names (e.g. `use anyhow::Result;`) are never treated as stdlib prelude items.
        if let Some(leaves) = self.use_map.lookup_bindings(&first) {
            if leaves.len() == 1
                && matches!(leaves[0].root_segment.as_str(), "crate" | "self" | "super")
                && let Some(ct) = self.candidate_types.get(&first)
            {
                if self.self_type_name != Some(first.as_str()) {
                    self.check_candidate_type_assoc(ct, path.segments.get(1));
                } else if let Some(second) = path.segments.get(1) {
                    self.called_self_assocs.insert(second.ident.to_string());
                }
                self.referenced_types.insert(first);
                if self.in_signature {
                    self.sig_uses_co_extracted_type = true;
                }
                return;
            }
            if leaves
                .iter()
                .all(|leaf| is_allowed_root(&leaf.root_segment, self.allowed_crates))
            {
                for leaf in leaves {
                    self.needed_uses.insert(leaf.statement.clone());
                }
                return;
            }
            let bad_root = leaves
                .iter()
                .find(|leaf| !is_allowed_root(&leaf.root_segment, self.allowed_crates))
                .map_or("", |leaf| leaf.root_segment.as_str());
            self.fail(format!(
                "references `{first}` imported from internal/unlisted root `{bad_root}`"
            ));
            return;
        }

        if let Some(ct) = self.candidate_types.get(&first) {
            if self.self_type_name != Some(first.as_str()) {
                self.check_candidate_type_assoc(ct, path.segments.get(1));
            } else if let Some(second) = path.segments.get(1) {
                self.called_self_assocs.insert(second.ident.to_string());
            }
            self.referenced_types.insert(first);
            if self.in_signature {
                self.sig_uses_co_extracted_type = true;
            }
            return;
        }

        // Allow pure same-module `const` items when validating inherent `impl` blocks.
        if is_value_pos
            && path.segments.len() == 1
            && let Some(consts) = self.module_consts
            && let Some(item_const) = consts.get(&first)
        {
            if find_cfg_attr(&item_const.attrs).is_some() || has_unsafe_in_expr(&item_const.expr) {
                self.fail(format!("references non-extractable module const `{first}`"));
                return;
            }
            if self.referenced_consts.insert(first.clone())
                && self.visiting_consts.insert(first.clone())
            {
                self.visit_type(&item_const.ty);
                self.visit_expr(&item_const.expr);
                self.visiting_consts.remove(&first);
            }
            return;
        }

        // Check local file declarations BEFORE `PRELUDE_NAMES` so local aliases such as
        // `type Result<T> = std::result::Result<T, MyErr>;` are rejected instead of falling
        // through to the stdlib prelude.
        let shadowed_by_local = if !is_value_pos || path.segments.len() > 1 {
            self.use_map.local_type_decls.contains(&first)
        } else {
            self.use_map.local_decls.contains(&first)
        };
        if shadowed_by_local {
            self.fail(format!(
                "references local declaration `{first}` not available in synthesized shared library"
            ));
            return;
        }

        if PRELUDE_NAMES.contains(&first.as_str()) {
            return;
        }

        if is_allowed_root(&first, self.allowed_crates) {
            return;
        }

        // Only allow glob fallback when EVERY glob in the file comes from an allowed root.
        let all_globs_allowed = !self.use_map.globs.is_empty()
            && self
                .use_map
                .globs
                .iter()
                .all(|g| is_allowed_root(&g.root_segment, self.allowed_crates));
        if all_globs_allowed && !self.use_map.local_decls.contains(&first) {
            for g in &self.use_map.globs {
                self.needed_uses.insert(g.statement.clone());
            }
            return;
        }

        self.fail(format!(
            "references local or unresolvable path `{}` not available in synthesized shared library",
            path.to_token_stream()
        ));
    }

    fn check_macro_allowed(&mut self, mac: &syn::Macro) {
        if self.error.is_some() {
            return;
        }
        let segs: Vec<String> = mac
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect();
        let last = segs.last().map(String::as_str).unwrap_or("");
        let is_pure_std = match segs.as_slice() {
            [_] if mac.path.leading_colon.is_none() => PURE_STD_MACROS.contains(&last),
            [root, _] => {
                STD_CRATE_ROOTS.contains(&root.as_str()) && PURE_STD_MACROS.contains(&last)
            }
            _ => false,
        };
        if is_pure_std {
            if matches!(last, "write" | "writeln") {
                self.uses_methods = true;
                self.uses_write_macro = true;
            }
            match parse_known_macro(mac) {
                Some(Ok(parsed)) => self.visit_parsed_macro(&parsed),
                Some(Err(err)) => self.fail(format!("unparseable macro body: {err}")),
                None => {}
            }
            return;
        }
        // Check if the macro is qualified or imported from an allowed external crate.
        if let Some(first) = segs.first() {
            if self.allowed_crates.contains(first.as_str()) {
                return;
            }
            if segs.len() == 1
                && let Some(leaf) = self.use_map.lookup_binding(first)
                && self.allowed_crates.contains(leaf.root_segment.as_str())
            {
                self.needed_uses.insert(leaf.statement.clone());
                return;
            }
        }
        self.fail(format!(
            "uses macro `{}!` which is not on the pure-macro or bundle-dependency allowlist",
            segs.join("::")
        ));
    }

    fn visit_parsed_macro(&mut self, parsed: &ParsedMacroBody) {
        match parsed {
            ParsedMacroBody::VecRepeat { elem, len } => {
                self.visit_expr(elem);
                self.visit_expr(len);
            }
            ParsedMacroBody::ExprList(exprs) => {
                for e in exprs {
                    self.visit_expr(e);
                }
            }
            ParsedMacroBody::Matches { expr, pat, guard } => {
                self.visit_expr(expr);
                self.env.scopes.push();
                self.bind_pattern(pat);
                if let Some(g) = guard {
                    self.visit_expr(g);
                }
                self.env.scopes.pop();
            }
            ParsedMacroBody::FormatCall {
                fmt_arg_index,
                args,
            } => {
                let mut named_args = BTreeSet::new();
                for arg in args {
                    match arg {
                        FormatMacroArg::Positional(e) => self.visit_expr(e),
                        FormatMacroArg::Named { name, value } => {
                            named_args.insert(name.to_string());
                            self.visit_expr(value);
                        }
                    }
                }
                if let Some(FormatMacroArg::Positional(syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(lit_str),
                    ..
                }))) = args.get(*fmt_arg_index)
                {
                    for cap in format_string_captures(&lit_str.value()) {
                        if !named_args.contains(&cap)
                            && self.env.scopes.lookup(&cap).is_none()
                            && !self.env.consts.contains(&cap)
                        {
                            self.fail(format!("format string captures unbound identifier `{cap}`"));
                            return;
                        }
                    }
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for FnSafetyChecker<'_> {
    fn visit_attribute(&mut self, node: &'ast syn::Attribute) {
        if attr_ident_name(node).is_some_and(|n| is_cfg_attr_name(&n)) {
            self.fail(format!(
                "function contains conditional compilation attribute `{}`",
                node.to_token_stream()
            ));
            return;
        }
        syn::visit::visit_attribute(self, node);
    }

    fn visit_block(&mut self, node: &'ast syn::Block) {
        if self.error.is_some() {
            return;
        }
        let mut extra = collect_block_const_names(&node.stmts);
        for stmt in &node.stmts {
            if let syn::Stmt::Item(item) = stmt {
                match item {
                    syn::Item::Fn(f) => {
                        extra.insert(f.sig.ident.to_string(), f.sig.ident.clone());
                    }
                    syn::Item::Struct(s) => {
                        extra.insert(s.ident.to_string(), s.ident.clone());
                    }
                    syn::Item::Enum(e) => {
                        extra.insert(e.ident.to_string(), e.ident.clone());
                    }
                    syn::Item::Type(t) => {
                        extra.insert(t.ident.to_string(), t.ident.clone());
                    }
                    _ => {}
                }
            }
        }
        self.env.consts.push(extra);
        scope::walk_block(self, node);
        self.env.consts.pop();
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        scope::walk_local(self, node);
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        scope::walk_expr_closure(self, node);
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        scope::walk_expr_for_loop(self, node);
    }

    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        scope::walk_expr_if(self, node);
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        scope::walk_expr_while(self, node);
    }

    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        scope::walk_expr_let(self, node);
    }

    fn visit_expr_match(&mut self, node: &'ast syn::ExprMatch) {
        scope::walk_expr_match(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        self.uses_methods = true;
        self.called_methods.insert(node.method.to_string());
        syn::visit::visit_expr_method_call(self, node);
    }

    fn visit_type_path(&mut self, node: &'ast syn::TypePath) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.check_path(&node.path, false);
        }
        syn::visit::visit_type_path(self, node);
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.check_path(&node.path, node.qself.is_none());
        }
        syn::visit::visit_expr_path(self, node);
    }

    fn visit_expr_struct(&mut self, node: &'ast syn::ExprStruct) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.check_path(&node.path, false);
        }
        syn::visit::visit_expr_struct(self, node);
    }

    fn visit_pat_struct(&mut self, node: &'ast syn::PatStruct) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.check_path(&node.path, false);
        }
        syn::visit::visit_pat_struct(self, node);
    }

    fn visit_pat_tuple_struct(&mut self, node: &'ast syn::PatTupleStruct) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.check_path(&node.path, false);
        }
        syn::visit::visit_pat_tuple_struct(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        self.check_macro_allowed(node);
    }
}

/// Extract identifier names captured inline inside a Rust format string (`"{foo}"`,
/// `"{foo:?}"`, `"{:width$}"`, `"{:.prec$}"`), skipping escaped `{{` / `}}` braces.
fn format_string_captures(fmt: &str) -> Vec<String> {
    let bytes = fmt.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            if bytes.get(i + 1) == Some(&b'{') {
                i += 2;
                continue;
            }
            let start = i + 1;
            let mut end = start;
            while end < bytes.len() && bytes[end] != b'}' {
                end += 1;
            }
            if end < bytes.len() {
                let inner = &fmt[start..end];
                let (arg_part, spec_part) = inner.split_once(':').unwrap_or((inner, ""));
                if is_rust_ident(arg_part) {
                    out.push(arg_part.to_owned());
                }
                for seg in spec_part.split('$') {
                    let tail: String = seg
                        .chars()
                        .rev()
                        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                        .collect::<String>()
                        .chars()
                        .rev()
                        .collect();
                    if spec_part.contains(&format!("{tail}$")) && is_rust_ident(&tail) {
                        out.push(tail);
                    }
                }
                i = end + 1;
                continue;
            }
        } else if bytes[i] == b'}' && bytes.get(i + 1) == Some(&b'}') {
            i += 2;
            continue;
        }
        i += 1;
    }
    out
}

fn is_rust_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Strip leading visibility tokens (`pub`, `pub ( crate )`, etc.) from a function's
/// `strict_tokens` so `pub fn` and `fn` clones compare equal.
fn strip_leading_vis_tokens(tokens: &[String]) -> &[String] {
    if tokens.first().map(String::as_str) != Some("pub") {
        return tokens;
    }
    if tokens.get(1).map(String::as_str) == Some("(") {
        let mut depth = 0usize;
        for (idx, tok) in tokens.iter().enumerate().skip(1) {
            if tok == "(" {
                depth += 1;
            } else if tok == ")" {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return tokens.get(idx + 1..).unwrap_or(&[]);
                }
            }
        }
    }
    tokens.get(1..).unwrap_or(&[])
}

fn canonicalize_generic_tokens(stream: TokenStream, map: &BTreeMap<String, String>) -> Vec<String> {
    let mut out = Vec::new();
    for tt in stream {
        match tt {
            TokenTree::Group(g) => {
                out.push(format!("{:?}", g.delimiter()));
                out.extend(canonicalize_generic_tokens(g.stream(), map));
            }
            TokenTree::Ident(id) => {
                let s = id.to_string();
                out.push(map.get(&s).cloned().unwrap_or(s));
            }
            TokenTree::Punct(p) => out.push(p.as_char().to_string()),
            TokenTree::Literal(l) => out.push(l.to_string()),
        }
    }
    out
}

fn generic_param_map(generics: &syn::Generics) -> (usize, usize, usize, BTreeMap<String, String>) {
    let mut map = BTreeMap::new();
    let mut lt = 0usize;
    let mut ty = 0usize;
    let mut cn = 0usize;
    for p in &generics.params {
        match p {
            syn::GenericParam::Lifetime(l) => {
                map.insert(l.lifetime.ident.to_string(), format!("__L{lt}"));
                lt += 1;
            }
            syn::GenericParam::Type(t) => {
                map.insert(t.ident.to_string(), format!("__T{ty}"));
                ty += 1;
            }
            syn::GenericParam::Const(c) => {
                map.insert(c.ident.to_string(), format!("__C{cn}"));
                cn += 1;
            }
        }
    }
    (lt, ty, cn, map)
}

fn signatures_compatible(canon: &syn::Signature, cand: &syn::Signature) -> Result<(), String> {
    if canon.constness.is_some() != cand.constness.is_some()
        || canon.asyncness.is_some() != cand.asyncness.is_some()
        || canon.unsafety.is_some() != cand.unsafety.is_some()
        || canon.variadic.is_some() != cand.variadic.is_some()
        || canon.abi.to_token_stream().to_string() != cand.abi.to_token_stream().to_string()
    {
        return Err("function qualifiers (async/const/unsafe/abi) differ".to_owned());
    }
    if canon.inputs.len() != cand.inputs.len() {
        return Err(format!(
            "parameter count differs ({} vs {})",
            cand.inputs.len(),
            canon.inputs.len()
        ));
    }
    let (lt_a, ty_a, cn_a, map_a) = generic_param_map(&canon.generics);
    let (lt_b, ty_b, cn_b, map_b) = generic_param_map(&cand.generics);
    if (lt_a, ty_a, cn_a) != (lt_b, ty_b, cn_b) {
        return Err("generic parameter lists differ".to_owned());
    }

    for (in_a, in_b) in canon.inputs.iter().zip(&cand.inputs) {
        let (syn::FnArg::Typed(ta), syn::FnArg::Typed(tb)) = (in_a, in_b) else {
            return Err("receiver parameter mismatch".to_owned());
        };
        let toks_a = canonicalize_generic_tokens(ta.ty.to_token_stream(), &map_a);
        let toks_b = canonicalize_generic_tokens(tb.ty.to_token_stream(), &map_b);
        if toks_a != toks_b {
            return Err(format!(
                "parameter type mismatch (`{}` vs `{}`)",
                tb.ty.to_token_stream(),
                ta.ty.to_token_stream()
            ));
        }
    }

    let ret_a = canonicalize_generic_tokens(canon.output.to_token_stream(), &map_a);
    let ret_b = canonicalize_generic_tokens(cand.output.to_token_stream(), &map_b);
    if ret_a != ret_b {
        return Err(format!(
            "return type mismatch (`{}` vs `{}`)",
            cand.output.to_token_stream(),
            canon.output.to_token_stream()
        ));
    }
    Ok(())
}

fn turbofish_args(sig: &syn::Signature) -> String {
    let mut args = Vec::new();
    for p in &sig.generics.params {
        match p {
            syn::GenericParam::Type(t) => args.push(t.ident.to_string()),
            syn::GenericParam::Const(c) => args.push(c.ident.to_string()),
            syn::GenericParam::Lifetime(_) => {}
        }
    }
    if args.is_empty() {
        String::new()
    } else {
        format!("::<{}>", args.join(", "))
    }
}

// ---------------------------------------------------------------------------
// Bundle synthesis
// ---------------------------------------------------------------------------

struct BundleSynthCtx<'a> {
    bundle: &'a SharedLibBundle,
    slug: &'a str,
    crate_ident: &'a str,
    topo_repos: Vec<String>,
    clusters_by_id: &'a BTreeMap<&'a str, &'a SeamCluster>,
    types_by_hash: &'a BTreeMap<&'a str, &'a StructuralTypeCluster>,
    sources: &'a BTreeMap<(String, String), String>,
    parsed_sources: &'a BTreeMap<(String, String), ParsedSource>,
    unit_graph: &'a UnitGraph,
    config: &'a ExtractDagConfig,
}

struct ExtractedFnRecord<'a> {
    helper_name: String,
    rendered: String,
    canon_fn: &'a syn::ItemFn,
    canon_use_map: &'a FileUseMap,
    canon_strict: Vec<String>,
    needed_uses: BTreeSet<String>,
    referenced_types: BTreeSet<String>,
    sig_uses_co_extracted_type: bool,
    has_unsafe: bool,
    is_generic: bool,
}

fn allowed_ext_idents(bundle: &SharedLibBundle, unit_graph: &UnitGraph) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for dep in &bundle.minimal_external_deps {
        out.insert(dep.name.replace('-', "_"));
        for consumer in &bundle.consumers {
            if let Some(node) = unit_graph.get(consumer) {
                for edge in &node.direct_deps {
                    if edge.target.unit == dep.name {
                        if let Some(ext) = &edge.extern_crate_name {
                            out.insert(ext.clone());
                        }
                        out.insert(edge.dep_key.replace('-', "_"));
                    }
                }
            }
        }
    }
    out
}

fn synthesize_new_lib_bundle(
    ctx: &BundleSynthCtx<'_>,
    files: &mut BTreeMap<String, String>,
) -> SynthesizedBundlePlan {
    let allowed_crates = allowed_ext_idents(ctx.bundle, ctx.unit_graph);
    let allow_serde = ctx
        .bundle
        .minimal_external_deps
        .iter()
        .any(|d| d.name == "serde");
    let candidate_types = collect_candidate_types(
        ctx.bundle,
        ctx.types_by_hash,
        ctx.sources,
        ctx.parsed_sources,
        &allowed_crates,
        allow_serde,
    );

    let mut used_names: BTreeSet<String> = candidate_types.keys().cloned().collect();
    let mut extracted_by_cluster: BTreeMap<String, ExtractedFnRecord<'_>> = BTreeMap::new();
    let mut rejected_clusters: BTreeMap<String, String> = BTreeMap::new();
    let mut binding_sources: BTreeMap<String, String> = BTreeMap::new();

    for cid in &ctx.bundle.seam_cluster_ids {
        let Some(cluster) = ctx.clusters_by_id.get(cid.as_str()) else {
            continue;
        };
        if cluster.kind != UnitKind::Function {
            rejected_clusters.insert(
                cid.clone(),
                format!(
                    "unit kind `{:?}` cannot be extracted as a standalone function",
                    cluster.kind
                ),
            );
            continue;
        }
        let mut first_party: Vec<&CodeUnitRef> = cluster
            .members
            .iter()
            .filter(|m| m.role.is_first_party())
            .collect();
        first_party.sort_by(|a, b| {
            a.repo
                .cmp(&b.repo)
                .then_with(|| a.path.cmp(&b.path))
                .then_with(|| a.start_line.cmp(&b.start_line))
                .then_with(|| a.symbol.cmp(&b.symbol))
        });

        let mut last_err = "no first-party Rust function source found".to_owned();
        let mut chosen: Option<ExtractedFnRecord<'_>> = None;

        for member in &first_party {
            let key = (member.repo.clone(), member.path.clone());
            let (Some(src), Some(parsed)) = (ctx.sources.get(&key), ctx.parsed_sources.get(&key))
            else {
                last_err = format!(
                    "source `{}/{}` not available or unparseable",
                    member.repo, member.path
                );
                continue;
            };
            let Some(func) = find_module_fn(&parsed.file, member) else {
                last_err = format!(
                    "function `{}` at {}:{} not uniquely located in AST",
                    member.symbol, member.path, member.start_line
                );
                continue;
            };
            let info = match check_fn_extractable(
                func,
                &parsed.use_map,
                &allowed_crates,
                &candidate_types,
            ) {
                Ok(info) => info,
                Err(reason) => {
                    last_err = reason;
                    continue;
                }
            };
            let Some(strict_toks) = lookup_strict_tokens(parsed, member, func) else {
                last_err = format!(
                    "unable to compute normalized token stream for `{}`",
                    member.symbol
                );
                continue;
            };

            let base_name = func.sig.ident.to_string();
            let helper_name = allocate_unique_fn_name(&base_name, &used_names);
            // If renamed, ensure the body does not recursively invoke the original name.
            if helper_name != base_name && body_calls_ident(&func.block, &base_name) {
                last_err = format!(
                    "function `{base_name}` collides with another symbol and is self-recursive"
                );
                continue;
            }
            // Check for `use` binding conflicts across extracted functions in the same crate.
            if let Err(conflict) = check_use_conflicts(&info.needed_uses, &binding_sources) {
                last_err = conflict;
                continue;
            }
            let rendered = match extract_fn_source_as_pub(src, func, &helper_name) {
                Ok(r) => r,
                Err(e) => {
                    last_err = e;
                    continue;
                }
            };

            chosen = Some(ExtractedFnRecord {
                helper_name,
                rendered,
                canon_fn: func,
                canon_use_map: &parsed.use_map,
                canon_strict: strip_leading_vis_tokens(&strict_toks).to_vec(),
                needed_uses: info.needed_uses,
                referenced_types: info.referenced_types,
                sig_uses_co_extracted_type: info.sig_uses_co_extracted_type,
                has_unsafe: info.has_unsafe,
                is_generic: info.is_generic,
            });
            break;
        }

        if let Some(record) = chosen {
            used_names.insert(record.helper_name.clone());
            record_use_bindings(&record.needed_uses, &mut binding_sources);
            extracted_by_cluster.insert(cid.clone(), record);
        } else {
            rejected_clusters.insert(cid.clone(), last_err);
        }
    }

    // Collect transitive closure of co-extracted types referenced by extracted functions.
    let mut needed_type_names: BTreeSet<String> = BTreeSet::new();
    for rec in extracted_by_cluster.values() {
        needed_type_names.extend(rec.referenced_types.iter().cloned());
    }
    loop {
        let mut added = false;
        let snapshot: Vec<String> = needed_type_names.iter().cloned().collect();
        for name in snapshot {
            if let Some(ct) = candidate_types.get(&name) {
                for dep in &ct.referenced_types {
                    if needed_type_names.insert(dep.clone()) {
                        added = true;
                    }
                }
            }
        }
        if !added {
            break;
        }
    }

    let mut co_types: Vec<&CandidateType> = needed_type_names
        .iter()
        .filter_map(|n| candidate_types.get(n))
        .collect();
    co_types.sort_by(|a, b| a.name.cmp(&b.name));

    let mut fn_records: Vec<&ExtractedFnRecord<'_>> = extracted_by_cluster.values().collect();
    fn_records.sort_by(|a, b| a.helper_name.cmp(&b.helper_name));

    // Assemble `libs/<slug>/src/lib.rs` and verify with `syn::parse_file`.
    let mut all_uses: BTreeSet<String> = BTreeSet::new();
    let mut co_consts: BTreeMap<String, &CandidateConst> = BTreeMap::new();
    for ct in &co_types {
        all_uses.extend(ct.uses.iter().cloned());
        for imp in &ct.inherent_impls {
            all_uses.extend(imp.uses.iter().cloned());
            for (cname, cval) in &imp.referenced_consts {
                all_uses.extend(cval.uses.iter().cloned());
                co_consts.entry(cname.clone()).or_insert(cval);
            }
        }
    }
    for f in &fn_records {
        all_uses.extend(f.needed_uses.iter().cloned());
    }
    let co_const_list: Vec<&CandidateConst> = co_consts.into_values().collect();

    let lib_dir = format!("libs/{}", ctx.slug);
    let any_unsafe = fn_records.iter().any(|f| f.has_unsafe);
    let needs_serde_derive = co_types.iter().any(|t| t.uses_serde_derive);

    let mut minimal_deps = ctx.bundle.minimal_external_deps.clone();
    minimal_deps.sort();
    minimal_deps.dedup();

    let mut hygiene_warnings: Vec<LeafHygieneWarning> = Vec::new();
    for dep in &mut minimal_deps {
        let (widened, was_exact) = widen_exact_version_req(&dep.version_req);
        if was_exact {
            let original = std::mem::replace(&mut dep.version_req, widened.clone());
            hygiene_warnings.push(LeafHygieneWarning {
                code: "exact-version-pin-widened".to_owned(),
                target: format!("{lib_dir}/Cargo.toml:{}", dep.name),
                message: format!(
                    "widened exact patch pin `{} = \"{original}\"` to `\"{widened}\"` to avoid downstream Cargo version unification conflicts",
                    dep.name
                ),
            });
        }
    }
    for ct in &co_types {
        if ct.is_enum && ct.name.ends_with("Error") && !ct.has_non_exhaustive {
            hygiene_warnings.push(LeafHygieneWarning {
                code: "missing-non-exhaustive-error".to_owned(),
                target: format!("{lib_dir}/src/lib.rs:{}", ct.name),
                message: format!(
                    "co-extracted public error enum `{}` does not carry `#[non_exhaustive]`; adding error variants in a shared leaf crate would otherwise break downstream exhaustive matches",
                    ct.name
                ),
            });
        }
    }
    hygiene_warnings.sort();

    let is_pure_core = is_bundle_pure_core(
        &minimal_deps,
        &all_uses,
        &co_const_list,
        &co_types,
        &fn_records,
    );

    let (lib_rs, used_fallback) = render_shared_lib_rs(
        ctx.slug,
        &ctx.bundle.id,
        is_pure_core,
        &all_uses,
        &co_const_list,
        &co_types,
        &fn_records,
    );
    let no_std = is_pure_core && !used_fallback;

    let dep_features = collect_dep_features(ctx.unit_graph, &ctx.bundle.consumers, &minimal_deps);

    let cargo_toml = render_shared_cargo_toml(
        ctx.slug,
        &ctx.config.edition,
        &minimal_deps,
        &dep_features,
        any_unsafe,
        needs_serde_derive,
    );

    files.insert(format!("{lib_dir}/Cargo.toml"), cargo_toml);
    files.insert(format!("{lib_dir}/src/lib.rs"), lib_rs);
    if no_std
        && let Ok(boundary_rs) =
            render_boundary_test_rs(ctx.slug, ctx.crate_ident, &co_types, &fn_records)
    {
        files.insert(format!("{lib_dir}/tests/boundary.rs"), boundary_rs);
    }

    // Synthesize per-consumer delegation patches and repo-level edits.json / changes.diff.
    let mut consumers_out: Vec<SynthesizedConsumerPatch> = Vec::new();
    let mut repo_edits: BTreeMap<String, Vec<FileEdit>> = BTreeMap::new();
    let mut repo_manuals: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut claimed_spans: BTreeMap<(String, String), Vec<(usize, usize)>> = BTreeMap::new();

    let sorted_consumers = sorted_first_party_consumers(&ctx.bundle.consumers, ctx.unit_graph);
    let dep_entry = format!("{} = {{ path = \"{lib_dir}\" }}", ctx.slug);

    for consumer in &sorted_consumers {
        let manifest_path = ctx
            .unit_graph
            .get(consumer)
            .map(|n| n.manifest_path.clone())
            .filter(|p| !p.is_empty())
            .unwrap_or_else(|| "Cargo.toml".to_owned());

        let mut delegated_sites = Vec::new();
        let mut manual_sites = Vec::new();

        for cid in &ctx.bundle.seam_cluster_ids {
            let Some(cluster) = ctx.clusters_by_id.get(cid.as_str()) else {
                continue;
            };
            let members =
                consumer_cluster_members(cluster, consumer, &sorted_consumers, ctx.unit_graph);
            for member in members {
                let Some(extracted) = extracted_by_cluster.get(cid.as_str()) else {
                    let reason = rejected_clusters
                        .get(cid.as_str())
                        .map(String::as_str)
                        .unwrap_or("cluster could not be safely extracted");
                    manual_sites.push(format!(
                        "{}:{} (`{}`): {reason}",
                        member.path, member.start_line, member.symbol
                    ));
                    continue;
                };

                if extracted.sig_uses_co_extracted_type {
                    let types_list: Vec<&str> = extracted
                        .referenced_types
                        .iter()
                        .map(String::as_str)
                        .collect();
                    manual_sites.push(format!(
                        "{}:{} (`{}`): signature references co-extracted type(s) `{}`; import them from `::{}` before delegating to `::{}::{}`",
                        member.path,
                        member.start_line,
                        member.symbol,
                        types_list.join("`, `"),
                        ctx.crate_ident,
                        ctx.crate_ident,
                        extracted.helper_name
                    ));
                    continue;
                }

                let dctx = DelegationCtx {
                    crate_ident: ctx.crate_ident,
                    manifest_path: &manifest_path,
                    allowed_crates: &allowed_crates,
                    sources: ctx.sources,
                    parsed_sources: ctx.parsed_sources,
                };
                match plan_member_delegation(member, extracted, &dctx, &mut claimed_spans) {
                    Ok((site, member_edits)) => {
                        delegated_sites.push(site);
                        repo_edits
                            .entry(consumer.repo.clone())
                            .or_default()
                            .extend(member_edits);
                    }
                    Err(reason) => {
                        manual_sites.push(format!(
                            "{}:{} (`{}`): {reason}",
                            member.path, member.start_line, member.symbol
                        ));
                    }
                }
            }
        }

        if !delegated_sites.is_empty() {
            repo_edits
                .entry(consumer.repo.clone())
                .or_default()
                .push(FileEdit {
                    repo: consumer.repo.clone(),
                    path: manifest_path.clone(),
                    kind: FileEditKind::EnsureDependency,
                    start_byte: 0,
                    end_byte: 0,
                    replacement: dep_entry.clone(),
                    description: format!(
                        "add path dependency on synthesized shared crate `{}`",
                        ctx.slug
                    ),
                });
        }
        repo_manuals
            .entry(consumer.repo.clone())
            .or_default()
            .extend(manual_sites.iter().cloned());

        consumers_out.push(SynthesizedConsumerPatch {
            repo: consumer.repo.clone(),
            unit: consumer.unit.clone(),
            manifest_path,
            dependency_entry: dep_entry.clone(),
            delegated_sites,
            manual_sites,
        });
    }

    let repo_segments = allocate_repo_path_segments(&ctx.topo_repos);
    for repo in &ctx.topo_repos {
        let edits = repo_edits.remove(repo).unwrap_or_default();
        let manuals = repo_manuals.remove(repo).unwrap_or_default();
        let repo_seg = repo_segments
            .get(repo)
            .map(String::as_str)
            .unwrap_or("repo");
        emit_consumer_files(
            ctx.slug,
            repo,
            repo_seg,
            &edits,
            &manuals,
            ctx.sources,
            files,
        );
    }

    SynthesizedBundlePlan {
        id: ctx.bundle.id.clone(),
        slug: ctx.slug.to_owned(),
        crate_ident: ctx.crate_ident.to_owned(),
        placement: ctx.bundle.placement.clone(),
        lib_dir: Some(lib_dir),
        extracted_functions: fn_records.iter().map(|f| f.helper_name.clone()).collect(),
        co_extracted_types: co_types.iter().map(|t| t.name.clone()).collect(),
        minimal_external_deps: minimal_deps,
        consumers: consumers_out,
        topological_consumer_repos: ctx.topo_repos.clone(),
        no_std,
        hygiene_warnings,
    }
}

fn synthesize_existing_unit_bundle(
    ctx: &BundleSynthCtx<'_>,
    files: &mut BTreeMap<String, String>,
) -> SynthesizedBundlePlan {
    let UnitPlacementRecommendation::ExtractToExistingUnit {
        target,
        units_needing_dep,
        external_deps_to_add,
    } = &ctx.bundle.placement
    else {
        return empty_bundle_plan(ctx);
    };

    let default_target_ident = target.unit.replace('-', "_");
    let allowed_crates = allowed_ext_idents(ctx.bundle, ctx.unit_graph);
    let needing_dep: BTreeSet<&UnitId> = units_needing_dep.iter().collect();
    let sorted_consumers = sorted_first_party_consumers(&ctx.bundle.consumers, ctx.unit_graph);

    let mut consumers_out = Vec::new();
    let mut repo_edits: BTreeMap<String, Vec<FileEdit>> = BTreeMap::new();
    let mut repo_manuals: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut claimed_spans: BTreeMap<(String, String), Vec<(usize, usize)>> = BTreeMap::new();
    let mut extracted_functions = BTreeSet::new();

    for consumer in &sorted_consumers {
        let manifest_path = ctx
            .unit_graph
            .get(consumer)
            .map(|n| n.manifest_path.clone())
            .filter(|p| !p.is_empty())
            .unwrap_or_else(|| "Cargo.toml".to_owned());

        let needs_new_dep = needing_dep.contains(consumer);
        let dep_entry = if needs_new_dep {
            existing_unit_dep_entry(consumer, target, ctx.unit_graph)
        } else {
            String::new()
        };

        let mut delegated_sites = Vec::new();
        let mut manual_sites = Vec::new();

        for cid in &ctx.bundle.seam_cluster_ids {
            let Some(cluster) = ctx.clusters_by_id.get(cid.as_str()) else {
                continue;
            };
            let members =
                consumer_cluster_members(cluster, consumer, &sorted_consumers, ctx.unit_graph);

            // Check if the target unit already exposes a root-level `pub fn` for this cluster.
            let target_pub_fn =
                find_target_root_pub_fn(cluster, target, ctx.parsed_sources, ctx.unit_graph);

            for member in members {
                if consumer == target {
                    let ext_note = if external_deps_to_add.is_empty() {
                        String::new()
                    } else {
                        let names: Vec<String> = external_deps_to_add
                            .iter()
                            .map(|d| format!("{} = \"{}\"", d.name, d.version_req))
                            .collect();
                        format!(" (add deps: {})", names.join(", "))
                    };
                    manual_sites.push(format!(
                        "{}:{} (`{}`): host canonical helper in existing unit `{}`{ext_note}",
                        member.path, member.start_line, member.symbol, target
                    ));
                    continue;
                }

                if let Some((canon_fn, canon_use_map, canon_strict, fn_name)) = &target_pub_fn {
                    if has_unsafe_code(canon_fn) {
                        manual_sites.push(format!(
                            "{}:{} (`{}`): canonical target function `{fn_name}` in `{target}` contains `unsafe` code and requires manual review",
                            member.path, member.start_line, member.symbol
                        ));
                        continue;
                    }
                    if let Some(cfg) = find_cfg_attr(&canon_fn.attrs) {
                        manual_sites.push(format!(
                            "{}:{} (`{}`): canonical target function `{fn_name}` in `{target}` has conditional attribute `{}`",
                            member.path,
                            member.start_line,
                            member.symbol,
                            cfg.to_token_stream()
                        ));
                        continue;
                    }
                    let consumer_target_ident = match resolve_consumer_target_ident(
                        consumer,
                        target,
                        needs_new_dep,
                        ctx.unit_graph,
                    ) {
                        Ok(ident) => ident,
                        Err(reason) => {
                            manual_sites.push(format!(
                                "{}:{} (`{}`): {reason}",
                                member.path, member.start_line, member.symbol
                            ));
                            continue;
                        }
                    };
                    let rec = ExtractedFnRecord {
                        helper_name: fn_name.clone(),
                        rendered: String::new(),
                        canon_fn,
                        canon_use_map,
                        canon_strict: canon_strict.clone(),
                        needed_uses: BTreeSet::new(),
                        referenced_types: BTreeSet::new(),
                        sig_uses_co_extracted_type: false,
                        has_unsafe: false,
                        is_generic: !canon_fn.sig.generics.params.is_empty(),
                    };
                    let dctx = DelegationCtx {
                        crate_ident: &consumer_target_ident,
                        manifest_path: &manifest_path,
                        allowed_crates: &allowed_crates,
                        sources: ctx.sources,
                        parsed_sources: ctx.parsed_sources,
                    };
                    match plan_member_delegation(member, &rec, &dctx, &mut claimed_spans) {
                        Ok((site, member_edits)) => {
                            extracted_functions.insert(fn_name.clone());
                            delegated_sites.push(site);
                            repo_edits
                                .entry(consumer.repo.clone())
                                .or_default()
                                .extend(member_edits);
                            continue;
                        }
                        Err(reason) => {
                            manual_sites.push(format!(
                                "{}:{} (`{}`): {reason}",
                                member.path, member.start_line, member.symbol
                            ));
                            continue;
                        }
                    }
                }

                manual_sites.push(format!(
                    "{}:{} (`{}`): extract canonical helper into `{}` before delegating to `::{default_target_ident}::...`",
                    member.path, member.start_line, member.symbol, target
                ));
            }
        }

        if !dep_entry.is_empty() && !delegated_sites.is_empty() {
            repo_edits
                .entry(consumer.repo.clone())
                .or_default()
                .push(FileEdit {
                    repo: consumer.repo.clone(),
                    path: manifest_path.clone(),
                    kind: FileEditKind::EnsureDependency,
                    start_byte: 0,
                    end_byte: 0,
                    replacement: dep_entry.clone(),
                    description: format!("add dependency on existing library unit `{target}`"),
                });
        }
        repo_manuals
            .entry(consumer.repo.clone())
            .or_default()
            .extend(manual_sites.iter().cloned());

        consumers_out.push(SynthesizedConsumerPatch {
            repo: consumer.repo.clone(),
            unit: consumer.unit.clone(),
            manifest_path,
            dependency_entry: dep_entry,
            delegated_sites,
            manual_sites,
        });
    }

    let repo_segments = allocate_repo_path_segments(&ctx.topo_repos);
    for repo in &ctx.topo_repos {
        let edits = repo_edits.remove(repo).unwrap_or_default();
        let manuals = repo_manuals.remove(repo).unwrap_or_default();
        let repo_seg = repo_segments
            .get(repo)
            .map(String::as_str)
            .unwrap_or("repo");
        emit_consumer_files(
            ctx.slug,
            repo,
            repo_seg,
            &edits,
            &manuals,
            ctx.sources,
            files,
        );
    }

    let mut minimal_deps = ctx.bundle.minimal_external_deps.clone();
    minimal_deps.sort();
    minimal_deps.dedup();

    SynthesizedBundlePlan {
        id: ctx.bundle.id.clone(),
        slug: ctx.slug.to_owned(),
        crate_ident: default_target_ident,
        placement: ctx.bundle.placement.clone(),
        lib_dir: None,
        extracted_functions: extracted_functions.into_iter().collect(),
        co_extracted_types: Vec::new(),
        minimal_external_deps: minimal_deps,
        consumers: consumers_out,
        topological_consumer_repos: ctx.topo_repos.clone(),
        no_std: false,
        hygiene_warnings: Vec::new(),
    }
}

fn synthesize_reuse_dep_bundle(
    ctx: &BundleSynthCtx<'_>,
    files: &mut BTreeMap<String, String>,
) -> SynthesizedBundlePlan {
    let UnitPlacementRecommendation::ReuseExistingDependency {
        dep,
        dep_version,
        needs_dep_in,
        ..
    } = &ctx.bundle.placement
    else {
        return empty_bundle_plan(ctx);
    };

    let dep_ident = dep.unit.replace('-', "_");
    let needing: BTreeSet<&UnitId> = needs_dep_in.iter().collect();
    let sorted_consumers = sorted_first_party_consumers(&ctx.bundle.consumers, ctx.unit_graph);

    let mut consumers_out = Vec::new();
    let mut repo_edits: BTreeMap<String, Vec<FileEdit>> = BTreeMap::new();
    let mut repo_manuals: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for consumer in &sorted_consumers {
        // Never emit edits against a read-only dependency repo.
        if consumer.repo == dep.repo {
            continue;
        }
        let manifest_path = ctx
            .unit_graph
            .get(consumer)
            .map(|n| n.manifest_path.clone())
            .filter(|p| !p.is_empty())
            .unwrap_or_else(|| "Cargo.toml".to_owned());

        let version_str = dep_version.as_deref().unwrap_or("*");
        let dep_entry = if needing.contains(consumer) {
            format!(
                "{} = {}",
                dep.unit,
                toml::Value::String(version_str.to_owned())
            )
        } else {
            String::new()
        };

        let mut manual_sites = Vec::new();
        for cid in &ctx.bundle.seam_cluster_ids {
            let Some(cluster) = ctx.clusters_by_id.get(cid.as_str()) else {
                continue;
            };
            let dep_symbol = cluster
                .members
                .iter()
                .find(|m| m.role.is_dependency())
                .map_or("symbol", |m| m.symbol.as_str());
            let members =
                consumer_cluster_members(cluster, consumer, &sorted_consumers, ctx.unit_graph);
            for member in members {
                manual_sites.push(format!(
                    "{}:{} (`{}`): reuse read-only dependency `{}` (`::{dep_ident}::{dep_symbol}`; verify exported module path)",
                    member.path, member.start_line, member.symbol, dep.unit
                ));
            }
        }

        if !dep_entry.is_empty() && !manual_sites.is_empty() {
            repo_edits
                .entry(consumer.repo.clone())
                .or_default()
                .push(FileEdit {
                    repo: consumer.repo.clone(),
                    path: manifest_path.clone(),
                    kind: FileEditKind::EnsureDependency,
                    start_byte: 0,
                    end_byte: 0,
                    replacement: dep_entry.clone(),
                    description: format!("add direct dependency on `{}`", dep.unit),
                });
        }
        repo_manuals
            .entry(consumer.repo.clone())
            .or_default()
            .extend(manual_sites.iter().cloned());

        consumers_out.push(SynthesizedConsumerPatch {
            repo: consumer.repo.clone(),
            unit: consumer.unit.clone(),
            manifest_path,
            dependency_entry: dep_entry,
            delegated_sites: Vec::new(),
            manual_sites,
        });
    }

    let repo_segments = allocate_repo_path_segments(&ctx.topo_repos);
    for repo in &ctx.topo_repos {
        if repo == &dep.repo {
            continue;
        }
        let edits = repo_edits.remove(repo).unwrap_or_default();
        let manuals = repo_manuals.remove(repo).unwrap_or_default();
        let repo_seg = repo_segments
            .get(repo)
            .map(String::as_str)
            .unwrap_or("repo");
        emit_consumer_files(
            ctx.slug,
            repo,
            repo_seg,
            &edits,
            &manuals,
            ctx.sources,
            files,
        );
    }

    SynthesizedBundlePlan {
        id: ctx.bundle.id.clone(),
        slug: ctx.slug.to_owned(),
        crate_ident: dep_ident,
        placement: ctx.bundle.placement.clone(),
        lib_dir: None,
        extracted_functions: Vec::new(),
        co_extracted_types: Vec::new(),
        minimal_external_deps: Vec::new(),
        consumers: consumers_out,
        topological_consumer_repos: ctx.topo_repos.clone(),
        no_std: false,
        hygiene_warnings: Vec::new(),
    }
}

fn empty_bundle_plan(ctx: &BundleSynthCtx<'_>) -> SynthesizedBundlePlan {
    SynthesizedBundlePlan {
        id: ctx.bundle.id.clone(),
        slug: ctx.slug.to_owned(),
        crate_ident: ctx.crate_ident.to_owned(),
        placement: ctx.bundle.placement.clone(),
        lib_dir: None,
        extracted_functions: Vec::new(),
        co_extracted_types: Vec::new(),
        minimal_external_deps: Vec::new(),
        consumers: Vec::new(),
        topological_consumer_repos: ctx.topo_repos.clone(),
        no_std: false,
        hygiene_warnings: Vec::new(),
    }
}

fn sorted_first_party_consumers(consumers: &[UnitId], unit_graph: &UnitGraph) -> Vec<UnitId> {
    let mut set: BTreeSet<UnitId> = consumers
        .iter()
        .filter(|u| {
            unit_graph
                .get(u)
                .is_none_or(|node| node.role.is_first_party())
        })
        .cloned()
        .collect();
    if set.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(set.len());
    while let Some(u) = set.pop_first() {
        out.push(u);
    }
    out
}

fn consumer_cluster_members<'a>(
    cluster: &'a SeamCluster,
    consumer: &UnitId,
    all_consumers: &[UnitId],
    unit_graph: &UnitGraph,
) -> Vec<&'a CodeUnitRef> {
    let repo_unit_count = all_consumers
        .iter()
        .filter(|c| c.repo == consumer.repo)
        .count();
    let mut members: Vec<&CodeUnitRef> = cluster
        .members
        .iter()
        .filter(|m| m.role.is_first_party() && m.repo == consumer.repo)
        .filter(|m| match unit_graph.unit_for_file(&m.repo, &m.path) {
            Some(node) => node.id == *consumer,
            None => repo_unit_count == 1,
        })
        .collect();
    members.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.start_line.cmp(&b.start_line))
            .then_with(|| a.symbol.cmp(&b.symbol))
    });
    members
}

fn resolve_consumer_target_ident(
    consumer: &UnitId,
    target: &UnitId,
    needs_new_dep: bool,
    unit_graph: &UnitGraph,
) -> Result<String, String> {
    let matching_edges: Vec<&crate::unit_graph::UnitDepEdge> = unit_graph
        .get(consumer)
        .map(|node| {
            node.direct_deps
                .iter()
                .filter(|edge| edge.target == *target)
                .collect()
        })
        .unwrap_or_default();

    if matching_edges.is_empty() {
        if needs_new_dep {
            return Ok(target.unit.replace('-', "_"));
        }
        return Err(format!(
            "consumer unit `{consumer}` lacks a direct dependency edge to `{target}` in UnitGraph; cannot prove extern crate name"
        ));
    }

    let mut idents = BTreeSet::new();
    for edge in matching_edges {
        let Some(ext) = edge
            .extern_crate_name
            .as_deref()
            .filter(|s| !s.is_empty() && is_rust_ident(s))
        else {
            return Err(format!(
                "consumer dependency edge `{consumer}` -> `{target}` has missing or invalid `extern_crate_name` in UnitGraph"
            ));
        };
        idents.insert(ext.to_owned());
    }
    if idents.len() != 1 {
        return Err(format!(
            "consumer unit `{consumer}` has ambiguous `extern_crate_name`s for `{target}`"
        ));
    }
    idents.into_iter().next().ok_or_else(|| {
        format!("unable to resolve `extern_crate_name` for `{consumer}` -> `{target}`")
    })
}

fn find_target_root_pub_fn<'a>(
    cluster: &SeamCluster,
    target: &UnitId,
    parsed_sources: &'a BTreeMap<(String, String), ParsedSource>,
    unit_graph: &UnitGraph,
) -> Option<(&'a syn::ItemFn, &'a FileUseMap, Vec<String>, String)> {
    let target_node = unit_graph.get(target)?;
    let lib_rs_path = format!("{}src/lib.rs", target_node.root_prefix);
    for m in cluster
        .members
        .iter()
        .filter(|m| m.role.is_first_party() && m.repo == target.repo && m.path == lib_rs_path)
    {
        let parsed = parsed_sources.get(&(m.repo.clone(), m.path.clone()))?;
        let func = find_module_fn(&parsed.file, m)?;
        if matches!(func.vis, syn::Visibility::Public(_)) && !m.symbol.contains("::") {
            let strict = lookup_strict_tokens(parsed, m, func)?;
            return Some((
                func,
                &parsed.use_map,
                strip_leading_vis_tokens(&strict).to_vec(),
                func.sig.ident.to_string(),
            ));
        }
    }
    None
}

fn existing_unit_dep_entry(consumer: &UnitId, target: &UnitId, unit_graph: &UnitGraph) -> String {
    let target_root = unit_graph
        .get(target)
        .map_or("", |n| n.root_prefix.trim_end_matches('/'));
    if consumer.repo == target.repo {
        let consumer_root = unit_graph
            .get(consumer)
            .map_or("", |n| n.root_prefix.trim_end_matches('/'));
        let rel = relative_dir_path(consumer_root, target_root);
        format!(
            "{} = {{ path = {} }}",
            target.unit,
            toml::Value::String(rel)
        )
    } else {
        let path = if target_root.is_empty() {
            format!("../{}", target.repo)
        } else {
            format!("../{}/{target_root}", target.repo)
        };
        format!(
            "{} = {{ path = {} }}",
            target.unit,
            toml::Value::String(path)
        )
    }
}

fn relative_dir_path(from: &str, to: &str) -> String {
    let from_parts: Vec<&str> = from.split('/').filter(|s| !s.is_empty()).collect();
    let to_parts: Vec<&str> = to.split('/').filter(|s| !s.is_empty()).collect();
    let common = from_parts
        .iter()
        .zip(&to_parts)
        .take_while(|(a, b)| a == b)
        .count();
    let mut parts = vec![".."; from_parts.len().saturating_sub(common)];
    parts.extend_from_slice(&to_parts[common..]);
    if parts.is_empty() {
        ".".to_owned()
    } else {
        parts.join("/")
    }
}

fn lookup_strict_tokens(
    parsed: &ParsedSource,
    member: &CodeUnitRef,
    func: &syn::ItemFn,
) -> Option<Vec<String>> {
    let line = func.sig.ident.span().start().line;
    if let Some(toks) = parsed.strict_by_site.get(&(member.symbol.clone(), line)) {
        return Some(toks.clone());
    }
    let name = func.sig.ident.to_string();
    parsed
        .strict_by_site
        .get(&(name, line))
        .cloned()
        .or_else(|| {
            parsed
                .strict_by_site
                .iter()
                .find(|((_, l), _)| *l == line)
                .map(|(_, toks)| toks.clone())
        })
}

fn allocate_unique_fn_name(base: &str, used: &BTreeSet<String>) -> String {
    if !used.contains(base) {
        return base.to_owned();
    }
    let mut n = 2usize;
    loop {
        let cand = format!("{base}_{n}");
        if !used.contains(&cand) {
            return cand;
        }
        n += 1;
    }
}

fn body_calls_ident(block: &syn::Block, target: &str) -> bool {
    struct CallFinder<'a> {
        target: &'a str,
        found: bool,
    }
    impl<'ast> Visit<'ast> for CallFinder<'_> {
        fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
            if node.qself.is_none()
                && node.path.leading_colon.is_none()
                && node.path.is_ident(self.target)
            {
                self.found = true;
            }
            syn::visit::visit_expr_path(self, node);
        }
    }
    let mut finder = CallFinder {
        target,
        found: false,
    };
    finder.visit_block(block);
    finder.found
}

fn extract_use_binding_name(stmt: &str) -> Option<String> {
    let parsed = syn::parse_str::<syn::ItemUse>(stmt).ok()?;
    fn leaf_name(tree: &syn::UseTree) -> Option<String> {
        match tree {
            syn::UseTree::Path(p) => leaf_name(&p.tree),
            syn::UseTree::Name(n) => Some(n.ident.to_string()),
            syn::UseTree::Rename(r) => {
                let alias = r.rename.to_string();
                (alias != "_").then_some(alias)
            }
            syn::UseTree::Glob(_) | syn::UseTree::Group(_) => None,
        }
    }
    leaf_name(&parsed.tree)
}

fn check_use_conflicts(
    needed: &BTreeSet<String>,
    existing: &BTreeMap<String, String>,
) -> Result<(), String> {
    for stmt in needed {
        if let Some(binding) = extract_use_binding_name(stmt)
            && let Some(prev) = existing.get(&binding)
            && prev != stmt
        {
            return Err(format!(
                "import binding `{binding}` conflicts between `{prev}` and `{stmt}`"
            ));
        }
    }
    Ok(())
}

fn record_use_bindings(needed: &BTreeSet<String>, existing: &mut BTreeMap<String, String>) {
    for stmt in needed {
        if let Some(binding) = extract_use_binding_name(stmt) {
            existing.entry(binding).or_insert_with(|| stmt.clone());
        }
    }
}

struct DelegationCtx<'a> {
    crate_ident: &'a str,
    manifest_path: &'a str,
    allowed_crates: &'a BTreeSet<String>,
    sources: &'a BTreeMap<(String, String), String>,
    parsed_sources: &'a BTreeMap<(String, String), ParsedSource>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum IdentOrigin {
    Prelude,
    AllowedCrateRoot(String),
    AllowedImport(BTreeSet<String>),
    AllowedGlob,
}

struct FreePathRef {
    first: String,
    path_display: String,
    is_value_pos: bool,
    has_leading_colon: bool,
    multi_seg: bool,
}

struct FnFreeRefs {
    paths: Vec<FreePathRef>,
    called_methods: BTreeSet<String>,
    uses_write_macro: bool,
    cfg_attr_error: Option<String>,
}

struct FreePathCollector {
    fn_name: String,
    generic_params: BTreeSet<String>,
    env: LexicalEnv<()>,
    paths: Vec<FreePathRef>,
    called_methods: BTreeSet<String>,
    uses_write_macro: bool,
    cfg_attr_error: Option<String>,
}

impl LexicalHost for FreePathCollector {
    type Binding = ();

    fn env(&mut self) -> &mut LexicalEnv<()> {
        &mut self.env
    }

    fn bind_pattern(&mut self, pat: &syn::Pat) {
        let bound: BTreeMap<String, ()> = self
            .env
            .pattern_bindings(pat)
            .into_iter()
            .map(|b| (b.ident.to_string(), ()))
            .collect();
        self.env.scopes.insert_all(bound);
    }
}

impl FreePathCollector {
    fn record_path(&mut self, path: &syn::Path, is_value_pos: bool) {
        let Some(first_seg) = path.segments.first() else {
            return;
        };
        let first = first_seg.ident.to_string();
        let multi_seg = path.segments.len() > 1;
        let has_leading_colon = path.leading_colon.is_some();

        if !has_leading_colon {
            if is_value_pos
                && !multi_seg
                && (self.env.scopes.lookup(&first).is_some() || first == self.fn_name)
            {
                return;
            }
            if self.generic_params.contains(&first) || self.env.consts.contains(&first) {
                return;
            }
        }

        self.paths.push(FreePathRef {
            first,
            path_display: path.to_token_stream().to_string(),
            is_value_pos,
            has_leading_colon,
            multi_seg,
        });
    }

    fn visit_parsed_macro(&mut self, parsed: &ParsedMacroBody) {
        match parsed {
            ParsedMacroBody::VecRepeat { elem, len } => {
                self.visit_expr(elem);
                self.visit_expr(len);
            }
            ParsedMacroBody::ExprList(exprs) => {
                for e in exprs {
                    self.visit_expr(e);
                }
            }
            ParsedMacroBody::Matches { expr, pat, guard } => {
                self.visit_expr(expr);
                self.env.scopes.push();
                self.bind_pattern(pat);
                if let Some(g) = guard {
                    self.visit_expr(g);
                }
                self.env.scopes.pop();
            }
            ParsedMacroBody::FormatCall { args, .. } => {
                for arg in args {
                    match arg {
                        FormatMacroArg::Positional(e) => self.visit_expr(e),
                        FormatMacroArg::Named { value, .. } => self.visit_expr(value),
                    }
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for FreePathCollector {
    fn visit_attribute(&mut self, node: &'ast syn::Attribute) {
        if self.cfg_attr_error.is_none()
            && attr_ident_name(node).is_some_and(|n| is_cfg_attr_name(&n))
        {
            self.cfg_attr_error = Some(format!(
                "function contains conditional compilation attribute `{}`",
                node.to_token_stream()
            ));
        }
        syn::visit::visit_attribute(self, node);
    }

    fn visit_block(&mut self, node: &'ast syn::Block) {
        let mut extra = collect_block_const_names(&node.stmts);
        for stmt in &node.stmts {
            if let syn::Stmt::Item(item) = stmt {
                match item {
                    syn::Item::Fn(f) => {
                        extra.insert(f.sig.ident.to_string(), f.sig.ident.clone());
                    }
                    syn::Item::Struct(s) => {
                        extra.insert(s.ident.to_string(), s.ident.clone());
                    }
                    syn::Item::Enum(e) => {
                        extra.insert(e.ident.to_string(), e.ident.clone());
                    }
                    syn::Item::Type(t) => {
                        extra.insert(t.ident.to_string(), t.ident.clone());
                    }
                    _ => {}
                }
            }
        }
        self.env.consts.push(extra);
        scope::walk_block(self, node);
        self.env.consts.pop();
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        scope::walk_local(self, node);
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        scope::walk_expr_closure(self, node);
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        scope::walk_expr_for_loop(self, node);
    }

    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        scope::walk_expr_if(self, node);
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        scope::walk_expr_while(self, node);
    }

    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        scope::walk_expr_let(self, node);
    }

    fn visit_expr_match(&mut self, node: &'ast syn::ExprMatch) {
        scope::walk_expr_match(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        self.called_methods.insert(node.method.to_string());
        syn::visit::visit_expr_method_call(self, node);
    }

    fn visit_type_path(&mut self, node: &'ast syn::TypePath) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.record_path(&node.path, false);
        }
        syn::visit::visit_type_path(self, node);
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.record_path(&node.path, node.qself.is_none());
        }
        syn::visit::visit_expr_path(self, node);
    }

    fn visit_expr_struct(&mut self, node: &'ast syn::ExprStruct) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.record_path(&node.path, false);
        }
        syn::visit::visit_expr_struct(self, node);
    }

    fn visit_pat_struct(&mut self, node: &'ast syn::PatStruct) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.record_path(&node.path, false);
        }
        syn::visit::visit_pat_struct(self, node);
    }

    fn visit_pat_tuple_struct(&mut self, node: &'ast syn::PatTupleStruct) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.record_path(&node.path, false);
        }
        syn::visit::visit_pat_tuple_struct(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        let segs: Vec<String> = node
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect();
        let last = segs.last().map(String::as_str).unwrap_or("");
        let is_pure_std = match segs.as_slice() {
            [_] if node.path.leading_colon.is_none() => PURE_STD_MACROS.contains(&last),
            [root, _] => {
                STD_CRATE_ROOTS.contains(&root.as_str()) && PURE_STD_MACROS.contains(&last)
            }
            _ => false,
        };
        if is_pure_std {
            if matches!(last, "write" | "writeln") {
                self.uses_write_macro = true;
            }
            if let Some(Ok(parsed)) = parse_known_macro(node) {
                self.visit_parsed_macro(&parsed);
            }
        } else {
            self.record_path(&node.path, false);
        }
    }
}

fn collect_fn_free_refs(func: &syn::ItemFn, params: &[(String, String)]) -> FnFreeRefs {
    let mut generic_params = BTreeSet::new();
    for p in func.sig.generics.type_params() {
        generic_params.insert(p.ident.to_string());
    }
    for p in func.sig.generics.const_params() {
        generic_params.insert(p.ident.to_string());
    }

    let mut collector = FreePathCollector {
        fn_name: func.sig.ident.to_string(),
        generic_params,
        env: LexicalEnv::new(ConstScope::default()),
        paths: Vec::new(),
        called_methods: BTreeSet::new(),
        uses_write_macro: false,
        cfg_attr_error: None,
    };
    collector.env.scopes.push();
    collector
        .env
        .scopes
        .insert_all(params.iter().map(|(n, _)| (n.clone(), ())).collect());
    collector.visit_signature(&func.sig);
    collector.visit_block(&func.block);
    collector.env.scopes.pop();

    FnFreeRefs {
        paths: collector.paths,
        called_methods: collector.called_methods,
        uses_write_macro: collector.uses_write_macro,
        cfg_attr_error: collector.cfg_attr_error,
    }
}

fn resolve_ident_origin(
    use_map: &FileUseMap,
    path_ref: &FreePathRef,
    allowed_crates: &BTreeSet<String>,
    side: &str,
) -> Result<IdentOrigin, String> {
    let first = path_ref.first.as_str();
    if first == "crate" || first == "self" || first == "super" {
        return Err(format!(
            "{side} function references internal path `{}` which is not portable across crates",
            path_ref.path_display
        ));
    }
    if path_ref.has_leading_colon {
        if is_allowed_root(first, allowed_crates) {
            return Ok(IdentOrigin::AllowedCrateRoot(first.to_owned()));
        }
        return Err(format!(
            "{side} function references unlisted external crate `{first}`"
        ));
    }

    // Check explicit imports BEFORE `PRELUDE_NAMES` so shadowed prelude names are caught.
    if let Some(leaves) = use_map.lookup_bindings(first) {
        if let Some(bad) = leaves
            .iter()
            .find(|l| !is_allowed_root(&l.root_segment, allowed_crates))
        {
            return Err(format!(
                "{side} identifier `{first}` resolves to non-portable import root `{}`",
                bad.root_segment
            ));
        }
        let paths: BTreeSet<String> = leaves
            .iter()
            .map(|l| canonical_import_path(&l.path))
            .collect();
        return Ok(IdentOrigin::AllowedImport(paths));
    }

    // Check local file declarations BEFORE `PRELUDE_NAMES` so local aliases such as
    // `type Result<T> = ...;` are rejected.
    let shadowed_by_local = if !path_ref.is_value_pos || path_ref.multi_seg {
        use_map.local_type_decls.contains(first)
    } else {
        use_map.local_decls.contains(first)
    };
    if shadowed_by_local {
        return Err(format!(
            "{side} identifier `{first}` is shadowed by a local declaration in source file"
        ));
    }

    if PRELUDE_NAMES.contains(&first) {
        return Ok(IdentOrigin::Prelude);
    }

    if is_allowed_root(first, allowed_crates) {
        return Ok(IdentOrigin::AllowedCrateRoot(first.to_owned()));
    }

    if !use_map.globs.is_empty()
        && use_map
            .globs
            .iter()
            .all(|g| is_allowed_root(&g.root_segment, allowed_crates))
    {
        return Ok(IdentOrigin::AllowedGlob);
    }

    Err(format!(
        "{side} identifier `{}` is unresolvable or local",
        path_ref.path_display
    ))
}

fn collect_active_trait_imports(
    use_map: &FileUseMap,
    method_names: &BTreeSet<String>,
    needs_trait_import: bool,
    allowed_crates: &BTreeSet<String>,
    side: &str,
) -> Result<BTreeSet<String>, String> {
    if let Some(local_method) = method_names
        .iter()
        .find(|m| use_map.local_trait_methods.contains(m.as_str()))
    {
        return Err(format!(
            "{side} function calls method `.{local_method}()` which may dispatch to a local trait"
        ));
    }

    let mut active = BTreeSet::new();
    for leaf in &use_map.anon_traits {
        if is_allowed_root(&leaf.root_segment, allowed_crates) {
            if known_import_methods(&leaf.path) != Some(&[]) {
                active.insert(canonical_import_path(&leaf.path));
            }
        } else if known_import_methods(&leaf.path)
            .is_none_or(|methods| methods.iter().any(|m| method_names.contains(*m)))
        {
            return Err(format!(
                "{side} file imports disallowed anonymous trait `{}` while function calls methods",
                leaf.statement
            ));
        }
    }

    for leaves in use_map.by_binding.values() {
        for leaf in leaves {
            if !is_pascal_case_trait_ident(&leaf.orig_ident) {
                continue;
            }
            match known_import_methods(&leaf.path) {
                Some(&[]) => {}
                Some(methods) => {
                    if methods.iter().any(|m| method_names.contains(*m)) {
                        if is_allowed_root(&leaf.root_segment, allowed_crates) {
                            active.insert(canonical_import_path(&leaf.path));
                        } else {
                            return Err(format!(
                                "{side} file imports disallowed trait `{}` matching called method(s)",
                                leaf.statement
                            ));
                        }
                    }
                }
                None => {
                    if is_allowed_root(&leaf.root_segment, allowed_crates) {
                        if needs_trait_import {
                            active.insert(canonical_import_path(&leaf.path));
                        }
                    } else {
                        return Err(format!(
                            "{side} file imports disallowed PascalCase trait candidate `{}` while function calls methods",
                            leaf.statement
                        ));
                    }
                }
            }
        }
    }

    Ok(active)
}

fn check_consumer_edition_2018_plus(
    repo: &str,
    manifest_path: &str,
    sources: &BTreeMap<(String, String), String>,
) -> Result<(), String> {
    let Some(raw) = sources.get(&(repo.to_owned(), manifest_path.to_owned())) else {
        return Ok(());
    };
    let table: toml::Table = toml::from_str(raw).map_err(|e| {
        format!("consumer manifest `{manifest_path}` failed to parse while verifying edition: {e}")
    })?;
    let Some(pkg) = table.get("package").and_then(toml::Value::as_table) else {
        return Ok(());
    };
    let edition_str: Option<String> = match pkg.get("edition") {
        Some(toml::Value::String(s)) => Some(s.clone()),
        Some(toml::Value::Table(ed_tbl))
            if ed_tbl.get("workspace").and_then(toml::Value::as_bool) == Some(true) =>
        {
            if let Some(root_raw) = sources.get(&(repo.to_owned(), "Cargo.toml".to_owned()))
                && let Ok(root_tbl) = toml::from_str::<toml::Table>(root_raw)
            {
                root_tbl
                    .get("workspace")
                    .and_then(toml::Value::as_table)
                    .and_then(|w| w.get("package"))
                    .and_then(toml::Value::as_table)
                    .and_then(|wp| wp.get("edition"))
                    .and_then(toml::Value::as_str)
                    .map(str::to_owned)
            } else {
                // Workspace root manifest not present in `sources`; cannot disprove >= 2018.
                return Ok(());
            }
        }
        Some(_) => {
            return Err(format!(
                "consumer manifest `{manifest_path}` has non-string `package.edition`; cannot verify edition >= 2018"
            ));
        }
        None => None,
    };

    let Some(ed) = edition_str else {
        return Err(format!(
            "consumer manifest `{manifest_path}` omits `package.edition` (defaults to Rust 2015); leading `::crate::` delegation requires edition >= 2018"
        ));
    };
    let year: u32 = ed.parse().map_err(|_| {
        format!(
            "consumer manifest `{manifest_path}` has unrecognized Rust edition `{ed}`; requires edition >= 2018"
        )
    })?;
    if year < 2018 {
        return Err(format!(
            "consumer manifest `{manifest_path}` uses Rust edition `{ed}` (< 2018); leading `::crate::` delegation requires edition >= 2018"
        ));
    }
    Ok(())
}

fn verify_consumer_delegation_portability(
    canon_fn: &syn::ItemFn,
    canon_use_map: &FileUseMap,
    consumer_fn: &syn::ItemFn,
    consumer_use_map: &FileUseMap,
    allowed_crates: &BTreeSet<String>,
) -> Result<(), String> {
    if has_unsafe_code(canon_fn) || has_unsafe_code(consumer_fn) {
        return Err("function contains `unsafe` code and requires manual review".to_owned());
    }
    if let Some(cfg) = find_cfg_attr(&canon_fn.attrs) {
        return Err(format!(
            "canonical function has conditional compilation attribute `{}`",
            cfg.to_token_stream()
        ));
    }

    // Reject disallowed globs on either side, and require matching allowed glob sets so a
    // std glob (e.g. `use std::io::*;`) on one side cannot silently shadow `Result` or bring
    // different trait methods into scope.
    for (side, umap) in [("canonical", canon_use_map), ("consumer", consumer_use_map)] {
        if let Some(bad) = umap
            .globs
            .iter()
            .find(|g| !is_allowed_root(&g.root_segment, allowed_crates))
        {
            return Err(format!(
                "{side} file contains disallowed glob import `{}`",
                bad.statement
            ));
        }
    }
    let canon_globs: BTreeSet<String> = canon_use_map
        .globs
        .iter()
        .map(|g| canonical_import_path(&g.path))
        .collect();
    let consumer_globs: BTreeSet<String> = consumer_use_map
        .globs
        .iter()
        .map(|g| canonical_import_path(&g.path))
        .collect();
    if canon_globs != consumer_globs {
        return Err(
            "consumer and canonical files have differing glob imports; cannot prove identical resolution"
                .to_owned(),
        );
    }

    let canon_params = extract_simple_params(&canon_fn.sig)?;
    let consumer_params = extract_simple_params(&consumer_fn.sig)?;
    let canon_refs = collect_fn_free_refs(canon_fn, &canon_params);
    let consumer_refs = collect_fn_free_refs(consumer_fn, &consumer_params);

    if let Some(err) = canon_refs.cfg_attr_error {
        return Err(format!("canonical {err}"));
    }
    if let Some(err) = consumer_refs.cfg_attr_error {
        return Err(format!("consumer {err}"));
    }

    for r in &consumer_refs.paths {
        let consumer_origin =
            resolve_ident_origin(consumer_use_map, r, allowed_crates, "consumer")?;
        let canon_origin = resolve_ident_origin(canon_use_map, r, allowed_crates, "canonical")?;
        if consumer_origin != canon_origin {
            return Err(format!(
                "consumer identifier `{}` resolves differently from canonical source",
                r.first
            ));
        }
    }
    for r in &canon_refs.paths {
        let canon_origin = resolve_ident_origin(canon_use_map, r, allowed_crates, "canonical")?;
        let consumer_origin =
            resolve_ident_origin(consumer_use_map, r, allowed_crates, "consumer")?;
        if canon_origin != consumer_origin {
            return Err(format!(
                "canonical identifier `{}` resolves differently in consumer source",
                r.first
            ));
        }
    }

    let canon_profile = crate::semantic::call_profile(canon_fn);
    let consumer_profile = crate::semantic::call_profile(consumer_fn);
    let mut canon_methods = canon_refs.called_methods;
    canon_methods.extend(canon_profile.method_names);
    if canon_refs.uses_write_macro {
        canon_methods.insert("write_fmt".to_owned());
    }
    let mut consumer_methods = consumer_refs.called_methods;
    consumer_methods.extend(consumer_profile.method_names);
    if consumer_refs.uses_write_macro {
        consumer_methods.insert("write_fmt".to_owned());
    }

    if !canon_methods.is_empty() || !consumer_methods.is_empty() {
        let canon_needs_trait = canon_profile.needs_trait_import
            || canon_refs.uses_write_macro
            || canon_methods
                .iter()
                .any(|m| !crate::semantic::is_safe_inherent_or_prelude_method(m));
        let consumer_needs_trait = consumer_profile.needs_trait_import
            || consumer_refs.uses_write_macro
            || consumer_methods
                .iter()
                .any(|m| !crate::semantic::is_safe_inherent_or_prelude_method(m));

        let canon_traits = collect_active_trait_imports(
            canon_use_map,
            &canon_methods,
            canon_needs_trait,
            allowed_crates,
            "canonical",
        )?;
        let consumer_traits = collect_active_trait_imports(
            consumer_use_map,
            &consumer_methods,
            consumer_needs_trait,
            allowed_crates,
            "consumer",
        )?;
        if canon_traits != consumer_traits {
            return Err(
                "consumer and canonical files resolve method calls under different trait imports"
                    .to_owned(),
            );
        }
    }

    Ok(())
}

fn plan_member_delegation(
    member: &CodeUnitRef,
    extracted: &ExtractedFnRecord<'_>,
    dctx: &DelegationCtx<'_>,
    claimed_spans: &mut BTreeMap<(String, String), Vec<(usize, usize)>>,
) -> Result<(DelegatedConsumerSite, Vec<FileEdit>), String> {
    let key = (member.repo.clone(), member.path.clone());
    let src = dctx
        .sources
        .get(&key)
        .ok_or_else(|| format!("source `{}/{}` missing", member.repo, member.path))?;
    let parsed = dctx
        .parsed_sources
        .get(&key)
        .ok_or_else(|| format!("source `{}/{}` failed to parse", member.repo, member.path))?;
    let func = find_module_fn(&parsed.file, member)
        .ok_or_else(|| format!("function `{}` not uniquely located in AST", member.symbol))?;

    check_consumer_edition_2018_plus(&member.repo, dctx.manifest_path, dctx.sources)?;

    let params = extract_simple_params(&func.sig)?;
    if has_impl_trait_in_inputs(&func.sig) {
        return Err("consumer function uses `impl Trait` in inputs".to_owned());
    }
    signatures_compatible(&extracted.canon_fn.sig, &func.sig)?;

    let cand_strict = lookup_strict_tokens(parsed, member, func)
        .ok_or_else(|| "unable to normalize consumer function".to_owned())?;
    if strip_leading_vis_tokens(&cand_strict) != extracted.canon_strict.as_slice() {
        return Err(
            "member differs in literals or AST structure from canonical function; manual parameterization required"
                .to_owned(),
        );
    }

    verify_consumer_delegation_portability(
        extracted.canon_fn,
        extracted.canon_use_map,
        func,
        &parsed.use_map,
        dctx.allowed_crates,
    )?;

    let mut edits = strip_unused_mut_param_edits(&member.repo, &member.path, src, &func.sig, false);
    let (start_byte, end_byte) = block_byte_span(src, &func.block)?;
    let existing = claimed_spans.entry(key).or_default();
    let new_spans: Vec<(usize, usize)> = edits
        .iter()
        .map(|e| (e.start_byte, e.end_byte))
        .chain(std::iter::once((start_byte, end_byte)))
        .collect();
    if new_spans
        .iter()
        .any(|&(ns, ne)| existing.iter().any(|&(s, e)| !(ne <= s || ns >= e)))
    {
        return Err("overlapping delegation span in consumer file".to_owned());
    }

    let arg_names: Vec<&str> = params.iter().map(|(n, _)| n.as_str()).collect();
    let tf = turbofish_args(&func.sig);
    let await_suffix = if func.sig.asyncness.is_some() {
        ".await"
    } else {
        ""
    };
    let crate_ident = dctx.crate_ident;
    let delegation_call = format!(
        "::{crate_ident}::{}{tf}({}){await_suffix}",
        extracted.helper_name,
        arg_names.join(", ")
    );
    let fn_start = span_start_byte(src, first_sig_token_span(&func.sig), "consumer fn")?;
    let indent = line_indent_at_offset(src, fn_start);
    let replacement = format!("{{\n{indent}    {delegation_call}\n{indent}}}");

    edits.push(FileEdit {
        repo: member.repo.clone(),
        path: member.path.clone(),
        kind: FileEditKind::ReplaceSpan,
        start_byte,
        end_byte,
        replacement,
        description: format!(
            "delegate `{}` to `::{crate_ident}::{}`",
            member.symbol, extracted.helper_name
        ),
    });

    let edit_refs: Vec<&FileEdit> = edits.iter().collect();
    let patched = apply_file_edits(Some(src), &edit_refs)?;
    syn::parse_file(&patched)
        .map_err(|e| format!("delegated consumer file failed syn::parse_file: {e}"))?;

    existing.extend(new_spans);
    let unified_diff = render_unified_diff(&member.path, src, &patched);

    Ok((
        DelegatedConsumerSite {
            path: member.path.clone(),
            symbol: member.symbol.clone(),
            start_line: member.start_line,
            end_line: member.end_line,
            delegation_call,
            unified_diff,
        },
        edits,
    ))
}

fn emit_consumer_files(
    slug: &str,
    repo: &str,
    repo_seg: &str,
    edits: &[FileEdit],
    manual_sites: &[String],
    sources: &BTreeMap<(String, String), String>,
    files: &mut BTreeMap<String, String>,
) {
    let prefix = format!("consumers/{slug}/{repo_seg}");

    // Deduplicate edits deterministically while preserving order by (path, kind, start_byte).
    let mut deduped: Vec<FileEdit> = Vec::new();
    let mut seen: BTreeSet<(String, u8, usize, usize, String)> = BTreeSet::new();
    let mut sorted_edits: Vec<&FileEdit> = edits.iter().collect();
    sorted_edits.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.start_byte.cmp(&b.start_byte))
            .then_with(|| a.end_byte.cmp(&b.end_byte))
            .then_with(|| a.replacement.cmp(&b.replacement))
    });
    for e in sorted_edits {
        let kind_tag = match e.kind {
            FileEditKind::ReplaceSpan => 0,
            FileEditKind::CreateFile => 1,
            FileEditKind::CreateOrAppendFile => 2,
            FileEditKind::EnsureLine => 3,
            FileEditKind::EnsureHeader => 4,
            FileEditKind::EnsureImport => 5,
            FileEditKind::EnsureDependency => 6,
        };
        if seen.insert((
            e.path.clone(),
            kind_tag,
            e.start_byte,
            e.end_byte,
            e.replacement.clone(),
        )) {
            deduped.push(e.clone());
        }
    }

    let edits_json = serde_json::to_string_pretty(&deduped)
        .map(|mut s| {
            s.push('\n');
            s
        })
        .unwrap_or_else(|_| "[]\n".to_owned());
    files.insert(format!("{prefix}/edits.json"), edits_json);

    // Group edits by path to render one clean unified diff per modified file.
    let mut by_path: BTreeMap<&str, Vec<&FileEdit>> = BTreeMap::new();
    for e in &deduped {
        by_path.entry(e.path.as_str()).or_default().push(e);
    }

    let mut diff_out = String::new();
    for (path, path_edits) in by_path {
        let key = (repo.to_owned(), path.to_owned());
        if let Some(orig) = sources.get(&key) {
            if let Ok(updated) = apply_file_edits(Some(orig), &path_edits) {
                diff_out.push_str(&render_unified_diff(path, orig, &updated));
            }
        } else {
            let dep_lines: Vec<&str> = path_edits
                .iter()
                .filter(|e| e.kind == FileEditKind::EnsureDependency)
                .map(|e| e.replacement.as_str())
                .collect();
            if !dep_lines.is_empty() {
                let added = format!("[dependencies]\n{}\n", dep_lines.join("\n"));
                diff_out.push_str(&render_unified_diff(path, "", &added));
            }
        }
    }
    if diff_out.is_empty() && !manual_sites.is_empty() {
        let _ = writeln!(
            diff_out,
            "# No automatic edits emitted for `{repo}`; {} manual site(s) require review.",
            manual_sites.len()
        );
    }
    files.insert(format!("{prefix}/changes.diff"), diff_out);
}

// ---------------------------------------------------------------------------
// Synthesized crate rendering (`Cargo.toml` and `src/lib.rs`)
// ---------------------------------------------------------------------------

fn collect_dep_features(
    unit_graph: &UnitGraph,
    consumers: &[UnitId],
    deps: &[ResolvedExternalDep],
) -> BTreeMap<String, BTreeSet<String>> {
    let wanted: BTreeSet<&str> = deps.iter().map(|d| d.name.as_str()).collect();
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for consumer in consumers {
        for dep_id in unit_graph.transitive_deps(consumer) {
            if wanted.contains(dep_id.unit.as_str())
                && let Some(node) = unit_graph.get(&dep_id)
                && !node.features.is_empty()
            {
                out.entry(dep_id.unit.clone())
                    .or_default()
                    .extend(node.features.iter().cloned());
            }
        }
    }
    out
}

fn format_cargo_dep_entry(
    key: &str,
    dep: &ResolvedExternalDep,
    dep_features: &BTreeMap<String, BTreeSet<String>>,
    needs_serde_derive: bool,
) -> String {
    let (widened_req, _) = widen_exact_version_req(&dep.version_req);
    let ver = toml::Value::String(widened_req);
    let mut features: BTreeSet<String> = dep_features.get(&dep.name).cloned().unwrap_or_default();
    if dep.name == "serde" && needs_serde_derive {
        features.insert("derive".to_owned());
    }
    if !features.is_empty() {
        let feat_list: Vec<String> = features
            .into_iter()
            .map(|f| toml::Value::String(f).to_string())
            .collect();
        format!(
            "{key} = {{ version = {ver}, features = [{}] }}",
            feat_list.join(", ")
        )
    } else {
        format!("{key} = {ver}")
    }
}

struct CoreOnlyAstChecker {
    is_core_only: bool,
}

impl CoreOnlyAstChecker {
    fn reject(&mut self) {
        self.is_core_only = false;
    }

    fn check_path_root(&mut self, path: &syn::Path) {
        if !self.is_core_only {
            return;
        }
        let Some(first_seg) = path.segments.first() else {
            return;
        };
        let first = first_seg.ident.to_string();
        if first == "std" || first == "alloc" {
            self.reject();
            return;
        }
        if path.leading_colon.is_none() && NON_CORE_PRELUDE_OR_ALLOC_NAMES.contains(&first.as_str())
        {
            self.reject();
        }
    }

    fn visit_parsed_macro(&mut self, parsed: &ParsedMacroBody) {
        match parsed {
            ParsedMacroBody::VecRepeat { elem, len } => {
                self.visit_expr(elem);
                self.visit_expr(len);
            }
            ParsedMacroBody::ExprList(exprs) => {
                for e in exprs {
                    self.visit_expr(e);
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
                        FormatMacroArg::Positional(e) => self.visit_expr(e),
                        FormatMacroArg::Named { value, .. } => self.visit_expr(value),
                    }
                }
            }
        }
    }

    fn scan_raw_macro_tokens(&mut self, tokens: TokenStream) {
        let trees: Vec<TokenTree> = tokens.into_iter().collect();
        for (idx, tt) in trees.iter().enumerate() {
            if !self.is_core_only {
                return;
            }
            match tt {
                TokenTree::Group(group) => {
                    self.scan_raw_macro_tokens(group.stream());
                }
                TokenTree::Ident(ident) => {
                    let raw = ident.to_string();
                    let name = raw.strip_prefix("r#").unwrap_or(&raw);
                    let prev_is_dot =
                        idx.checked_sub(1).and_then(|p| trees.get(p)).is_some_and(
                            |t| matches!(t, TokenTree::Punct(p) if p.as_char() == '.'),
                        ) && !idx.checked_sub(2).and_then(|p| trees.get(p)).is_some_and(
                            |t| matches!(t, TokenTree::Punct(p) if p.as_char() == '.'),
                        );
                    if prev_is_dot {
                        if ALLOC_ONLY_SLICE_STR_METHODS.contains(&name)
                            || STD_ONLY_FLOAT_METHODS.contains(&name)
                        {
                            self.reject();
                            return;
                        }
                    } else {
                        if name == "std"
                            || name == "alloc"
                            || NON_CORE_PRELUDE_OR_ALLOC_NAMES.contains(&name)
                        {
                            self.reject();
                            return;
                        }
                        let is_nested_macro = trees.get(idx + 1).is_some_and(
                            |t| matches!(t, TokenTree::Punct(p) if p.as_char() == '!'),
                        ) && trees
                            .get(idx + 2)
                            .is_some_and(|t| matches!(t, TokenTree::Group(_)));
                        if is_nested_macro && !CORE_SAFE_MACROS.contains(&name) {
                            self.reject();
                            return;
                        }
                    }
                }
                TokenTree::Punct(_) | TokenTree::Literal(_) => {}
            }
        }
    }
}

impl<'ast> Visit<'ast> for CoreOnlyAstChecker {
    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        if !self.is_core_only {
            return;
        }
        let mut prefix = Vec::new();
        if node.leading_colon.is_some() {
            prefix.push(String::new());
        }
        let mut leaves = Vec::new();
        flatten_use_tree(&node.tree, &mut prefix, &mut leaves);
        if leaves.is_empty() || leaves.iter().any(|l| l.root_segment != "core") {
            self.reject();
        }
    }

    fn visit_item_extern_crate(&mut self, node: &'ast syn::ItemExternCrate) {
        if node.ident != "core" {
            self.reject();
        }
    }

    fn visit_attribute(&mut self, node: &'ast syn::Attribute) {
        if !self.is_core_only {
            return;
        }
        if attr_ident_name(node).as_deref() == Some("derive") {
            let Ok(paths) =
                node.parse_args_with(Punctuated::<syn::Path, syn::Token![,]>::parse_terminated)
            else {
                self.reject();
                return;
            };
            for p in paths {
                let segs: Vec<String> = p.segments.iter().map(|s| s.ident.to_string()).collect();
                let allowed = match segs.as_slice() {
                    [single] if p.leading_colon.is_none() => STD_DERIVES.contains(&single.as_str()),
                    [root, ..] => root == "core",
                    _ => false,
                };
                if !allowed {
                    self.reject();
                    return;
                }
            }
        }
    }

    fn visit_trait_bound(&mut self, node: &'ast syn::TraitBound) {
        self.check_path_root(&node.path);
        syn::visit::visit_trait_bound(self, node);
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        if let Some((_, trait_path, _)) = &node.trait_ {
            self.check_path_root(trait_path);
        }
        syn::visit::visit_item_impl(self, node);
    }

    fn visit_type_path(&mut self, node: &'ast syn::TypePath) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.check_path_root(&node.path);
        }
        syn::visit::visit_type_path(self, node);
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.check_path_root(&node.path);
        }
        syn::visit::visit_expr_path(self, node);
    }

    fn visit_expr_struct(&mut self, node: &'ast syn::ExprStruct) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.check_path_root(&node.path);
        }
        syn::visit::visit_expr_struct(self, node);
    }

    fn visit_pat_struct(&mut self, node: &'ast syn::PatStruct) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.check_path_root(&node.path);
        }
        syn::visit::visit_pat_struct(self, node);
    }

    fn visit_pat_tuple_struct(&mut self, node: &'ast syn::PatTupleStruct) {
        if node.qself.is_none() || node.qself.as_ref().is_some_and(|q| q.position > 0) {
            self.check_path_root(&node.path);
        }
        syn::visit::visit_pat_tuple_struct(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        if !self.is_core_only {
            return;
        }
        let method = node.method.to_string();
        if ALLOC_ONLY_SLICE_STR_METHODS.contains(&method.as_str())
            || STD_ONLY_FLOAT_METHODS.contains(&method.as_str())
        {
            self.reject();
            return;
        }
        syn::visit::visit_expr_method_call(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        if !self.is_core_only {
            return;
        }
        let segs: Vec<String> = node
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect();
        let seg_refs: Vec<&str> = segs.iter().map(String::as_str).collect();
        let allowed = match seg_refs.as_slice() {
            [name] if node.path.leading_colon.is_none() => CORE_SAFE_MACROS.contains(name),
            ["core", name] => CORE_SAFE_MACROS.contains(name),
            _ => false,
        };
        if !allowed {
            self.reject();
            return;
        }
        match parse_known_macro(node) {
            Some(Ok(parsed)) => self.visit_parsed_macro(&parsed),
            Some(Err(_)) => self.reject(),
            None => self.scan_raw_macro_tokens(node.tokens.clone()),
        }
    }
}

fn is_bundle_pure_core(
    minimal_deps: &[ResolvedExternalDep],
    uses: &BTreeSet<String>,
    co_consts: &[&CandidateConst],
    co_types: &[&CandidateType],
    fns: &[&ExtractedFnRecord<'_>],
) -> bool {
    if !minimal_deps.is_empty() {
        return false;
    }
    if co_consts.is_empty() && co_types.is_empty() && fns.is_empty() {
        return false;
    }
    let mut body = String::new();
    for u in uses {
        let _ = writeln!(body, "{u}");
    }
    for c in co_consts {
        body.push_str(c.rendered.trim_end());
        body.push('\n');
    }
    for ct in co_types {
        body.push_str(ct.rendered.trim_end());
        body.push('\n');
        for imp in &ct.inherent_impls {
            body.push_str(imp.rendered.trim_end());
            body.push('\n');
        }
    }
    for f in fns {
        body.push_str(f.rendered.trim_end());
        body.push('\n');
    }
    let Ok(parsed) = syn::parse_file(&body) else {
        return false;
    };
    let mut checker = CoreOnlyAstChecker { is_core_only: true };
    checker.visit_file(&parsed);
    checker.is_core_only
}

fn render_shared_cargo_toml(
    slug: &str,
    edition: &str,
    deps: &[ResolvedExternalDep],
    dep_features: &BTreeMap<String, BTreeSet<String>>,
    has_unsafe: bool,
    needs_serde_derive: bool,
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "[package]");
    let _ = writeln!(out, "name = {}", toml::Value::String(slug.to_owned()));
    let _ = writeln!(out, "version = \"0.1.0\"");
    let _ = writeln!(out, "edition = {}", toml::Value::String(edition.to_owned()));
    if !has_unsafe {
        let _ = writeln!(out, "\n[lints.rust]");
        let _ = writeln!(out, "unsafe_code = \"forbid\"");
    }
    let _ = writeln!(out, "\n[dependencies]");
    for dep in deps {
        let line = format_cargo_dep_entry(&dep.name, dep, dep_features, needs_serde_derive);
        let _ = writeln!(out, "{line}");
    }

    // Validate generated TOML internally; fallback to quoted dependency keys if a dep name
    // contains invalid bare TOML key characters, while preserving all dependency features.
    if toml::from_str::<toml::Table>(&out).is_err() {
        let mut fallback = String::new();
        let _ = writeln!(fallback, "[package]");
        let _ = writeln!(fallback, "name = {}", toml::Value::String(slug.to_owned()));
        let _ = writeln!(fallback, "version = \"0.1.0\"");
        let _ = writeln!(
            fallback,
            "edition = {}",
            toml::Value::String(edition.to_owned())
        );
        if !has_unsafe {
            let _ = writeln!(fallback, "\n[lints.rust]");
            let _ = writeln!(fallback, "unsafe_code = \"forbid\"");
        }
        let _ = writeln!(fallback, "\n[dependencies]");
        for dep in deps {
            let quoted_key = toml::Value::String(dep.name.clone()).to_string();
            let line = format_cargo_dep_entry(&quoted_key, dep, dep_features, needs_serde_derive);
            let _ = writeln!(fallback, "{line}");
        }
        return fallback;
    }

    out
}

fn render_shared_lib_rs(
    slug: &str,
    bundle_id: &str,
    no_std: bool,
    uses: &BTreeSet<String>,
    co_consts: &[&CandidateConst],
    co_types: &[&CandidateType],
    fns: &[&ExtractedFnRecord<'_>],
) -> (String, bool) {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "//! Auto-synthesized shared library crate `{slug}` generated by `vein --emit-extract-dag`."
    );
    let _ = writeln!(out, "//!");
    let _ = writeln!(out, "//! Bundle ID: `{bundle_id}`");
    if no_std {
        let _ = writeln!(out, "#![no_std]");
    }
    let _ = writeln!(out, "#![forbid(unsafe_code)]");

    if !uses.is_empty() {
        out.push('\n');
        for u in uses {
            let _ = writeln!(out, "{u}");
        }
    }

    if !co_consts.is_empty() {
        out.push('\n');
        for c in co_consts {
            out.push_str(c.rendered.trim_end());
            out.push('\n');
        }
    }

    for ct in co_types {
        out.push('\n');
        out.push_str(ct.rendered.trim_end());
        out.push('\n');
        for imp in &ct.inherent_impls {
            out.push('\n');
            out.push_str(imp.rendered.trim_end());
            out.push('\n');
        }
    }

    for f in fns {
        out.push('\n');
        out.push_str(f.rendered.trim_end());
        out.push('\n');
    }

    out.push_str(
        "\n#[cfg(test)]\nmod tests {\n    #[test]\n    fn extracted_symbols_compile() {\n",
    );
    if co_types.is_empty() && fns.is_empty() {
        out.push_str("        assert!(!module_path!().is_empty());\n");
    } else {
        for ct in co_types {
            if ct.is_generic {
                let _ = writeln!(out, "        assert!(!stringify!({}).is_empty());", ct.name);
            } else {
                let _ = writeln!(
                    out,
                    "        assert!(!core::any::type_name::<super::{}>().is_empty());",
                    ct.name
                );
            }
        }
        for f in fns {
            if f.is_generic {
                let _ = writeln!(
                    out,
                    "        assert!(!stringify!({}).is_empty());",
                    f.helper_name
                );
            } else {
                let _ = writeln!(
                    out,
                    "        assert!(!core::any::type_name_of_val(&super::{}).is_empty());",
                    f.helper_name
                );
            }
        }
    }
    out.push_str("    }\n}\n");

    // Final parse guard: guarantee `src/lib.rs` always parses cleanly with `syn::parse_file`.
    if syn::parse_file(&out).is_err() {
        return (
            format!(
                "//! Auto-synthesized shared library crate `{slug}` generated by `vein --emit-extract-dag`.\n\
                 //!\n\
                 //! Bundle ID: `{bundle_id}`\n\
                 //! All candidate items required manual review.\n\
                 #![forbid(unsafe_code)]\n\
                 \n\
                 #[cfg(test)]\n\
                 mod tests {{\n\
                     #[test]\n\
                     fn crate_compiles() {{\n\
                         assert!(!module_path!().is_empty());\n\
                     }}\n\
                 }}\n"
            ),
            true,
        );
    }

    (out, false)
}

fn render_boundary_test_rs(
    slug: &str,
    crate_ident: &str,
    co_types: &[&CandidateType],
    fns: &[&ExtractedFnRecord<'_>],
) -> Result<String, String> {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "//! Public boundary verification test for `#![no_std]` shared library crate `{slug}`."
    );
    let _ = writeln!(out, "#![forbid(unsafe_code)]");
    let _ = writeln!(out);
    let _ = writeln!(out, "use {crate_ident} as _;");
    let _ = writeln!(out);
    let _ = writeln!(out, "#[test]");
    let _ = writeln!(
        out,
        "fn public_boundary_compiles_under_forbid_unsafe_code() {{"
    );
    if co_types.is_empty() && fns.is_empty() {
        let _ = writeln!(out, "    assert!(!module_path!().is_empty());");
    } else {
        for ct in co_types {
            if ct.is_generic {
                let _ = writeln!(
                    out,
                    "    assert!(!stringify!({crate_ident}::{}).is_empty());",
                    ct.name
                );
            } else {
                let _ = writeln!(
                    out,
                    "    assert!(!core::any::type_name::<{crate_ident}::{}>().is_empty());",
                    ct.name
                );
            }
        }
        for f in fns {
            if f.is_generic {
                let _ = writeln!(
                    out,
                    "    assert!(!stringify!({crate_ident}::{}).is_empty());",
                    f.helper_name
                );
            } else {
                let _ = writeln!(
                    out,
                    "    assert!(!core::any::type_name_of_val(&{crate_ident}::{}).is_empty());",
                    f.helper_name
                );
            }
        }
    }
    let _ = writeln!(out, "}}");

    syn::parse_file(&out).map_err(|e| {
        format!("rendered `tests/boundary.rs` for `{slug}` failed syn::parse_file: {e}")
    })?;
    Ok(out)
}

// ---------------------------------------------------------------------------
// Typed Lattice Nickel DAG (`extract-plan.ncl`) renderer
// ---------------------------------------------------------------------------

struct LatticeNodeSpec {
    id: usize,
    label: String,
    timeout_secs: usize,
    script: String,
}

fn collect_consumer_kiln_units(bundle: &SynthesizedBundlePlan, repo: &str) -> Vec<String> {
    let mut units = BTreeSet::new();
    for c in &bundle.consumers {
        if c.repo != repo {
            continue;
        }
        if let Some((dir, _)) = c.manifest_path.rsplit_once('/') {
            let trimmed = dir.trim_matches('/');
            if !trimmed.is_empty() && trimmed != "." {
                units.insert(trimmed.to_owned());
                continue;
            }
        }
        if !c.manifest_path.is_empty() && c.manifest_path != "." {
            units.insert(c.manifest_path.clone());
        }
        let mut added_site = false;
        for site in &c.delegated_sites {
            if let Some((dir, _)) = site.path.rsplit_once('/') {
                let trimmed = dir.trim_matches('/');
                if !trimmed.is_empty() && trimmed != "." {
                    units.insert(trimmed.to_owned());
                    added_site = true;
                }
            }
        }
        if !added_site {
            units.insert("src".to_owned());
        }
    }
    if units.is_empty() {
        units.insert("src".to_owned());
    }
    units.into_iter().collect()
}

fn render_lattice_dag(
    bundles: &[SynthesizedBundlePlan],
    bundle_repo_edges: &BTreeMap<String, BTreeSet<(String, String)>>,
    repo_roots: &BTreeMap<String, String>,
    config: &ExtractDagConfig,
) -> String {
    let mut nodes: Vec<LatticeNodeSpec> = Vec::new();
    let mut edges: Vec<(usize, usize)> = Vec::new();
    let mut repo_env_vars: BTreeMap<String, String> = BTreeMap::new();
    let mut repo_to_env_key: BTreeMap<String, String> = BTreeMap::new();

    for bundle in bundles {
        let mut next_lib_id: Option<usize> = None;

        if let Some(lib_dir) = &bundle.lib_dir {
            let id = nodes.len() + 1;
            let label = sanitize_node_label(&format!("build-test-{}", bundle.slug));
            let lib_dir_q = shell_single_quote(lib_dir);
            let slug_q = shell_single_quote(&bundle.slug);
            let script = format!(
                "set -eu\n\
                 VEIN_DAG_DIR=\"${{VEIN_DAG_DIR:-.}}\"\n\
                 LIB_DIR=\"$VEIN_DAG_DIR/\"{lib_dir_q}\n\
                 cd \"$LIB_DIR\"\n\
                 export CARGO_INCREMENTAL=0\n\
                 export CARGO_TARGET_DIR=\"${{CARGO_TARGET_DIR:-$HOME/.cache/vein-extract-target-{slug}}}\"\n\
                 cargo test --all-targets\n\
                 cargo clippy --all-targets -- -D warnings\n\
                 printf 'built=%s slug=%s\\n' \"$LIB_DIR\" {slug_q}",
                slug = bundle.slug,
            );
            nodes.push(LatticeNodeSpec {
                id,
                label,
                timeout_secs: 1800,
                script,
            });
            next_lib_id = Some(id);
        }

        let repo_segments = allocate_repo_path_segments(&bundle.topological_consumer_repos);
        let mut repo_node_ids: BTreeMap<String, usize> = BTreeMap::new();
        for repo in &bundle.topological_consumer_repos {
            let id = nodes.len() + 1;
            let repo_seg = repo_segments
                .get(repo)
                .map(String::as_str)
                .unwrap_or("repo");
            let label = sanitize_node_label(&format!("verify-{}-{repo_seg}", bundle.slug));
            let env_key = repo_to_env_key
                .entry(repo.clone())
                .or_insert_with(|| {
                    let base = sanitize_env_var_key("VEIN_REPO_", repo);
                    let mut candidate = base.clone();
                    let mut n = 2usize;
                    while repo_env_vars.contains_key(&candidate) {
                        candidate = format!("{base}_{n}");
                        n += 1;
                    }
                    let default_root = repo_roots
                        .get(repo)
                        .cloned()
                        .unwrap_or_else(|| repo.clone());
                    repo_env_vars
                        .insert(candidate.clone(), sanitize_lattice_env_value(&default_root));
                    candidate
                })
                .clone();

            let repo_q = shell_single_quote(repo);
            let slug_q = shell_single_quote(&bundle.slug);
            let edits_rel_q =
                shell_single_quote(&format!("consumers/{}/{repo_seg}/edits.json", bundle.slug));
            let diff_rel_q = shell_single_quote(&format!(
                "consumers/{}/{repo_seg}/changes.diff",
                bundle.slug
            ));
            let default_root_q = shell_single_quote(
                repo_roots
                    .get(repo)
                    .map(String::as_str)
                    .unwrap_or(repo.as_str()),
            );
            let claim_scopes = collect_consumer_kiln_units(bundle, repo)
                .into_iter()
                .map(|unit| {
                    let scope_q = shell_single_quote(&format!("{repo} {unit}"));
                    format!("--scope {scope_q}")
                })
                .collect::<Vec<_>>()
                .join(" ");
            let purpose_q = shell_single_quote(&format!(
                "vein extract-plan {} consumer {repo}",
                bundle.slug
            ));
            let wt_slug_q = shell_single_quote(&format!("vein-extract-{}-{repo_seg}", bundle.slug));

            let script = format!(
                "set -eu\n\
                 VEIN_BIN=\"${{VEIN_BIN:-vein}}\"\n\
                 KILN_FLEET_BIN=\"${{KILN_FLEET_BIN:-kiln-fleet}}\"\n\
                 WORKTREE_GC_BIN=\"${{WORKTREE_GC_BIN:-onix-worktree-gc}}\"\n\
                 FLEET_ROOT=\"${{FLEET_ROOT:-$HOME/git}}\"\n\
                 VEIN_DAG_DIR=\"${{VEIN_DAG_DIR:-.}}\"\n\
                 VEIN_APPLY_MODE=\"${{VEIN_APPLY_MODE:-dry-run}}\"\n\
                 REPO_SLUG={repo_q}\n\
                 if [ -z \"${{{env_key}:-}}\" ]; then\n\
                   REPO_DIR={default_root_q}\n\
                 else\n\
                   REPO_DIR=\"${env_key}\"\n\
                 fi\n\
                 if [ ! -d \"$REPO_DIR\" ] && [ -d \"$FLEET_ROOT/$REPO_SLUG\" ]; then\n\
                   REPO_DIR=\"$FLEET_ROOT/$REPO_SLUG\"\n\
                 fi\n\
                 EDITS_JSON=\"$VEIN_DAG_DIR/\"{edits_rel_q}\n\
                 DIFF_FILE=\"$VEIN_DAG_DIR/\"{diff_rel_q}\n\
                 if [ ! -d \"$REPO_DIR\" ]; then\n\
                   printf 'missing consumer repo dir: %s\\n' \"$REPO_DIR\" >&2\n\
                   exit 1\n\
                 fi\n\
                 if [ \"$VEIN_APPLY_MODE\" != \"apply\" ]; then\n\
                   printf 'dry_run=1 repo=%s edits=%s diff=%s\\n' \"$REPO_DIR\" \"$EDITS_JSON\" \"$DIFF_FILE\"\n\
                   if [ -n \"${{VEIN_VERIFY_CMD:-}}\" ]; then\n\
                     (cd \"$REPO_DIR\" && sh -c \"$VEIN_VERIFY_CMD\")\n\
                   fi\n\
                   printf 'verified=%s diff=%s\\n' \"$REPO_DIR\" \"$DIFF_FILE\"\n\
                   exit 0\n\
                 fi\n\
                 CLAIM_SESSION=\"vein-extract-{slug}-{repo_seg}-$$\"\n\
                 CLAIM_HELD=0\n\
                 WORKTREE_DIR=\"\"\n\
                 APPLIED_KEEP_WT=0\n\
                 cleanup() {{\n\
                   if [ \"$APPLIED_KEEP_WT\" -eq 0 ] && [ -n \"$WORKTREE_DIR\" ] && [ -d \"$WORKTREE_DIR\" ]; then\n\
                     git -C \"$REPO_DIR\" worktree remove --force \"$WORKTREE_DIR\" 2>/dev/null || rm -rf \"$WORKTREE_DIR\" 2>/dev/null || true\n\
                     WORKTREE_DIR=\"\"\n\
                   fi\n\
                   if [ \"$CLAIM_HELD\" -eq 1 ]; then\n\
                     CLAIM_HELD=0\n\
                     \"$KILN_FLEET_BIN\" release --session \"$CLAIM_SESSION\" --tool vein --note 'extract-plan cleanup' >/dev/null 2>&1 || true\n\
                   fi\n\
                 }}\n\
                 trap 'cleanup; exit 130' INT\n\
                 trap 'cleanup; exit 143' TERM\n\
                 trap cleanup EXIT\n\
                 CLAIM_OUT=\"\"\n\
                 if ! CLAIM_OUT=$(\"$KILN_FLEET_BIN\" claim {claim_scopes} --tool vein --session \"$CLAIM_SESSION\" --purpose {purpose_q} --lease-minutes 30 2>&1); then\n\
                   case \"$CLAIM_OUT\" in\n\
                     *409*|*[Cc]onflict*|*'already claimed'*|*overlap*)\n\
                       printf 'DEFERRED_CLAIM_CONFLICT repo=%s slug=%s detail=%s\\n' \"$REPO_SLUG\" {slug_q} \"$CLAIM_OUT\"\n\
                       exit 0\n\
                       ;;\n\
                     *)\n\
                       printf 'kiln claim failed for %s: %s\\n' \"$REPO_SLUG\" \"$CLAIM_OUT\" >&2\n\
                       exit 1\n\
                       ;;\n\
                   esac\n\
                 fi\n\
                 CLAIM_HELD=1\n\
                 WT_SLUG={wt_slug_q}\n\
                 WORKTREE_DIR=$(\"$WORKTREE_GC_BIN\" new \"$WT_SLUG\" --root \"$REPO_DIR\" 2>/dev/null | tail -n 1)\n\
                 if [ -z \"$WORKTREE_DIR\" ] || [ ! -d \"$WORKTREE_DIR\" ]; then\n\
                   WORKTREE_DIR=\"${{ONIX_WORKTREE_ROOT:-$HOME/.local/state/worktrees}}/$REPO_SLUG/$WT_SLUG\"\n\
                   if [ ! -d \"$WORKTREE_DIR\" ]; then\n\
                     printf 'failed to create ephemeral worktree for %s\\n' \"$REPO_SLUG\" >&2\n\
                     exit 1\n\
                   fi\n\
                 fi\n\
                 \"$VEIN_BIN\" --apply-edits \"$EDITS_JSON\" --verify-auto \"$WORKTREE_DIR\"\n\
                 if [ -n \"${{VEIN_VERIFY_CMD:-}}\" ]; then\n\
                   (cd \"$WORKTREE_DIR\" && sh -c \"$VEIN_VERIFY_CMD\")\n\
                 fi\n\
                 if [ -n \"${{VEIN_COMMIT_HOOK:-}}\" ]; then\n\
                   (cd \"$WORKTREE_DIR\" && sh -c \"$VEIN_COMMIT_HOOK\")\n\
                 else\n\
                   APPLIED_KEEP_WT=1\n\
                 fi\n\
                 printf 'applied=%s worktree=%s diff=%s\\n' \"$REPO_SLUG\" \"$WORKTREE_DIR\" \"$DIFF_FILE\"",
                slug = bundle.slug,
            );

            nodes.push(LatticeNodeSpec {
                id,
                label,
                timeout_secs: 1800,
                script,
            });
            repo_node_ids.insert(repo.clone(), id);

            if let Some(lib_id) = next_lib_id {
                edges.push((lib_id, id));
            }
        }

        if let Some(dep_edges) = bundle_repo_edges.get(&bundle.slug) {
            for (up_repo, down_repo) in dep_edges {
                if let (Some(&up_id), Some(&down_id)) =
                    (repo_node_ids.get(up_repo), repo_node_ids.get(down_repo))
                    && up_id < down_id
                {
                    edges.push((up_id, down_id));
                }
            }
        }
    }

    if nodes.is_empty() {
        nodes.push(LatticeNodeSpec {
            id: 1,
            label: "noop-summary".to_owned(),
            timeout_secs: 60,
            script: "set -eu\nprintf 'noop=0 executable extraction bundles\\n'".to_owned(),
        });
    }

    // Deduplicate edges deterministically and forbid self-loops.
    let edge_set: BTreeSet<(usize, usize)> =
        edges.into_iter().filter(|(from, to)| from != to).collect();

    let workflow_name = {
        let s = sanitize_node_label(&config.workflow_name);
        if s == "node" && config.workflow_name.trim().is_empty() {
            "vein-extract-plan".to_owned()
        } else {
            s
        }
    };
    let description = sanitize_lattice_env_value(&if bundles.is_empty() {
        "No-op extraction DAG emitted by vein (0 executable bundles).".to_owned()
    } else {
        format!(
            "Topological shared-library build and consumer verification DAG for {} bundle(s) generated by vein.",
            bundles.len()
        )
    });

    let mut out = String::new();
    out.push_str(
        "# Auto-generated Lattice extraction & verification DAG (`vein --emit-extract-dag`).\n\
         #\n\
         # Validate:  lattice import --check extract-plan.ncl\n\
         # Import:    lattice import extract-plan.ncl\n\
         # Run:       lattice run ",
    );
    let _ = writeln!(
        out,
        "{workflow_name} --allow-local-effects --env VEIN_DAG_DIR=."
    );
    out.push_str(
        "let Port = { id | Number, label | String, type_tag | String } in\n\
         let Node = {\n\
         \x20\x20id | Number,\n\
         \x20\x20label | String,\n\
         \x20\x20x | Number,\n\
         \x20\x20y | Number,\n\
         \x20\x20input_ports | Array Port,\n\
         \x20\x20output_ports | Array Port,\n\
         } in\n\
         let Edge = { source | Number, target | Number } in\n\
         let EnvVar = { key | String, value | String } in\n\
         let SecretEnvVar = {\n\
         \x20\x20name | String,\n\
         \x20\x20provider | String,\n\
         \x20\x20key | String,\n\
         \x20\x20field | Array String,\n\
         } in\n\
         let NodeConfig = {\n\
         \x20\x20node_id | Number,\n\
         \x20\x20kind | String,\n\
         \x20\x20command | String,\n\
         \x20\x20cwd | Array String,\n\
         \x20\x20env | Array EnvVar,\n\
         \x20\x20secret_env | Array SecretEnvVar,\n\
         \x20\x20http_method | String,\n\
         \x20\x20url | String,\n\
         \x20\x20headers | Array EnvVar,\n\
         \x20\x20body | Array String,\n\
         \x20\x20file_operation | String,\n\
         \x20\x20file_path | String,\n\
         \x20\x20file_content | Array String,\n\
         \x20\x20overwrite | Bool,\n\
         \x20\x20allowed_roots | Array String,\n\
         \x20\x20timeout_secs | Number,\n\
         \x20\x20pipe_stdin | Bool,\n\
         } in\n\
         let Meta = {\n\
         \x20\x20name | String,\n\
         \x20\x20description | String,\n\
         \x20\x20created | String,\n\
         \x20\x20modified | String,\n\
         } in\n\
         let Workflow = {\n\
         \x20\x20meta | Meta,\n\
         \x20\x20nodes | Array Node,\n\
         \x20\x20edges | Array Edge,\n\
         \x20\x20configs | Array NodeConfig,\n\
         } in\n\n\
         let dag_env = [\n",
    );

    let _ = writeln!(out, "  {{ key = \"VEIN_BIN\", value = \"vein\" }},");
    let _ = writeln!(
        out,
        "  {{ key = \"KILN_FLEET_BIN\", value = \"kiln-fleet\" }},"
    );
    let _ = writeln!(
        out,
        "  {{ key = \"WORKTREE_GC_BIN\", value = \"onix-worktree-gc\" }},"
    );
    let _ = writeln!(out, "  {{ key = \"FLEET_ROOT\", value = \"\" }},");
    let _ = writeln!(out, "  {{ key = \"VEIN_DAG_DIR\", value = \".\" }},");
    let _ = writeln!(
        out,
        "  {{ key = \"VEIN_APPLY_MODE\", value = \"dry-run\" }},"
    );
    let _ = writeln!(
        out,
        "  {{ key = \"VEIN_VERIFY_CMD\", value = {} }},",
        nickel_string(&sanitize_lattice_env_value(&config.verify_cmd))
    );
    let _ = writeln!(out, "  {{ key = \"VEIN_COMMIT_HOOK\", value = \"\" }},");
    for (k, v) in &repo_env_vars {
        let _ = writeln!(
            out,
            "  {{ key = {}, value = {} }},",
            nickel_string(k),
            nickel_string(v)
        );
    }
    out.push_str(
        "] in\n\n\
         let shell_node = fun n name =>\n\
         \x20\x20{\n\
         \x20\x20\x20\x20id = n,\n\
         \x20\x20\x20\x20label = name,\n\
         \x20\x20\x20\x20x = (n - 1) * 240,\n\
         \x20\x20\x20\x20y = 0,\n\
         \x20\x20\x20\x20input_ports = [{ id = 10 * n, label = \"stdin\", type_tag = \"string\" }],\n\
         \x20\x20\x20\x20output_ports = [\n\
         \x20\x20\x20\x20\x20\x20{ id = 10 * n + 1, label = \"stdout\", type_tag = \"string\" },\n\
         \x20\x20\x20\x20\x20\x20{ id = 10 * n + 2, label = \"stderr\", type_tag = \"string\" },\n\
         \x20\x20\x20\x20\x20\x20{ id = 10 * n + 3, label = \"exit\", type_tag = \"exitcode\" },\n\
         \x20\x20\x20\x20],\n\
         \x20\x20}\n\
         in\n\
         let chain = fun from to => { source = 10 * from + 1, target = 10 * to } in\n\
         let shell_config = fun n timeout script =>\n\
         \x20\x20{\n\
         \x20\x20\x20\x20node_id = n,\n\
         \x20\x20\x20\x20kind = \"shell\",\n\
         \x20\x20\x20\x20command = script,\n\
         \x20\x20\x20\x20cwd = [],\n\
         \x20\x20\x20\x20env = dag_env,\n\
         \x20\x20\x20\x20secret_env = [],\n\
         \x20\x20\x20\x20http_method = \"\",\n\
         \x20\x20\x20\x20url = \"\",\n\
         \x20\x20\x20\x20headers = [],\n\
         \x20\x20\x20\x20body = [],\n\
         \x20\x20\x20\x20file_operation = \"\",\n\
         \x20\x20\x20\x20file_path = \"\",\n\
         \x20\x20\x20\x20file_content = [],\n\
         \x20\x20\x20\x20overwrite = false,\n\
         \x20\x20\x20\x20allowed_roots = [],\n\
         \x20\x20\x20\x20timeout_secs = timeout,\n\
         \x20\x20\x20\x20pipe_stdin = true,\n\
         \x20\x20}\n\
         in\n\n\
         (\n\
         \x20\x20{\n\
         \x20\x20\x20\x20meta = {\n",
    );

    let _ = writeln!(out, "      name = {},", nickel_string(&workflow_name));
    let _ = writeln!(out, "      description = {},", nickel_string(&description));
    let _ = writeln!(out, "      created = \"{DETERMINISTIC_META_TIMESTAMP}\",");
    let _ = writeln!(out, "      modified = \"{DETERMINISTIC_META_TIMESTAMP}\",");
    out.push_str("    },\n    nodes = [\n");
    for node in &nodes {
        let _ = writeln!(
            out,
            "      shell_node {} {},",
            node.id,
            nickel_string(&node.label)
        );
    }
    out.push_str("    ],\n    edges = [\n");
    for (from, to) in &edge_set {
        let _ = writeln!(out, "      chain {from} {to},");
    }
    out.push_str("    ],\n    configs = [\n");
    for node in &nodes {
        let ml = nickel_multiline(&node.script, "      ");
        let _ = writeln!(
            out,
            "      shell_config {} {} {ml},",
            node.id, node.timeout_secs
        );
    }
    out.push_str("    ],\n  }\n) | Workflow\n");

    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Analyzer;
    use crate::index::{AnalysisConfig, CrossRepoPolicy, SourceRole};
    use crate::unit_graph::plan_shared_lib_bundles;

    fn cargo_metadata_single_crate(
        repo: &str,
        pkg_name: &str,
        root: &str,
        ext_deps: &[(&str, &str)],
        owned_dep: Option<(&str, &str, &str)>,
    ) -> String {
        let mut packages = vec![serde_json::json!({
            "name": pkg_name,
            "version": "0.1.0",
            "id": format!("{pkg_name} 0.1.0 (path+file://{root})"),
            "source": null,
            "manifest_path": format!("{root}/Cargo.toml"),
            "dependencies": ext_deps.iter().map(|(n, v)| serde_json::json!({
                "name": n,
                "req": v,
                "kind": null,
                "target": null,
                "rename": null
            })).chain(owned_dep.map(|(n, _, _)| serde_json::json!({
                "name": n,
                "req": "*",
                "kind": null,
                "target": null,
                "rename": null
            }))).collect::<Vec<_>>(),
            "targets": [{ "kind": ["lib"] }]
        })];

        let mut resolve_deps = Vec::new();
        let mut resolve_nodes = Vec::new();

        for (n, v) in ext_deps {
            let pid = format!("{n} {v} (registry+https://github.com/rust-lang/crates.io-index)");
            packages.push(serde_json::json!({
                "name": n,
                "version": v,
                "id": pid,
                "source": "registry+https://github.com/rust-lang/crates.io-index",
                "manifest_path": format!("/cargo/{n}-{v}/Cargo.toml"),
                "dependencies": [],
                "targets": [{ "kind": ["lib"] }]
            }));
            resolve_deps.push(serde_json::json!({
                "name": n.replace('-', "_"),
                "pkg": pid,
                "dep_kinds": [{ "kind": null, "target": null }]
            }));
            resolve_nodes.push(serde_json::json!({
                "id": pid,
                "dependencies": [],
                "deps": [],
                "features": []
            }));
        }

        if let Some((dep_name, _dep_repo, dep_root)) = owned_dep {
            let pid = format!("{dep_name} 0.1.0 (path+file://{dep_root})");
            packages.push(serde_json::json!({
                "name": dep_name,
                "version": "0.1.0",
                "id": pid,
                "source": null,
                "manifest_path": format!("{dep_root}/Cargo.toml"),
                "dependencies": [],
                "targets": [{ "kind": ["lib"] }]
            }));
            resolve_deps.push(serde_json::json!({
                "name": dep_name.replace('-', "_"),
                "pkg": pid,
                "dep_kinds": [{ "kind": null, "target": null }]
            }));
            resolve_nodes.push(serde_json::json!({
                "id": pid,
                "dependencies": [],
                "deps": [],
                "features": []
            }));
        }

        let ws_id = format!("{pkg_name} 0.1.0 (path+file://{root})");
        resolve_nodes.push(serde_json::json!({
            "id": ws_id,
            "dependencies": [],
            "deps": resolve_deps,
            "features": []
        }));

        let _ = repo;
        serde_json::json!({
            "packages": packages,
            "workspace_members": [ws_id],
            "workspace_root": root,
            "resolve": { "nodes": resolve_nodes }
        })
        .to_string()
    }

    #[test]
    fn synthesizes_valid_cargo_toml_lib_rs_co_extracted_type_and_delegations() {
        let src_a = r#"
use std::collections::BTreeMap;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct WireJob {
    pub id: String,
    pub retries: u32,
}

pub fn format_job(job: &WireJob) -> String {
    let mut parts = BTreeMap::new();
    parts.insert("id", job.id.clone());
    parts.insert("retries", job.retries.to_string());
    format!("{}:{}", parts["id"], parts["retries"])
}

pub fn hash_bytes(input: &[u8], seed: u64) -> u64 {
    let mut acc = seed;
    for byte in input {
        acc = acc.wrapping_mul(31).wrapping_add(*byte as u64);
    }
    acc
}
"#;
        let src_b = r#"
use std::collections::BTreeMap;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct WireJob {
    pub retries: u32,
    pub id: String,
}

pub fn render_job(item: &WireJob) -> String {
    let mut map = BTreeMap::new();
    map.insert("id", item.id.clone());
    map.insert("retries", item.retries.to_string());
    format!("{}:{}", map["id"], map["retries"])
}

pub fn digest_slice(raw: &[u8], init: u64) -> u64 {
    let mut total = init;
    for b in raw {
        total = total.wrapping_mul(31).wrapping_add(*b as u64);
    }
    total
}
"#;

        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            min_type_repos: 2,
            cross_repo: CrossRepoPolicy::CrossRepoOnly,
            ..Default::default()
        });
        analyzer.ingest_source("repo-a", "src/lib.rs", src_a);
        analyzer.ingest_source("repo-b", "src/lib.rs", src_b);
        let report = analyzer.finish();

        let mut sources = BTreeMap::new();
        sources.insert(
            ("repo-a".to_owned(), "src/lib.rs".to_owned()),
            src_a.to_owned(),
        );
        sources.insert(
            ("repo-b".to_owned(), "src/lib.rs".to_owned()),
            src_b.to_owned(),
        );

        let mut repo_roots = BTreeMap::new();
        repo_roots.insert("repo-a".to_owned(), "/work/repo-a".to_owned());
        repo_roots.insert("repo-b".to_owned(), "/work/repo-b".to_owned());

        let meta_a = cargo_metadata_single_crate(
            "repo-a",
            "alpha",
            "/work/repo-a",
            &[("serde", "1.0")],
            None,
        );
        let meta_b = cargo_metadata_single_crate(
            "repo-b",
            "beta",
            "/work/repo-b",
            &[("serde", "1.0")],
            None,
        );
        let unit_graph = UnitGraph::from_cargo_metadata_json(
            &[("repo-a", &meta_a), ("repo-b", &meta_b)],
            &repo_roots,
        )
        .expect("unit graph");

        let bundles = plan_shared_lib_bundles(&report, &sources, &unit_graph);
        assert!(
            !bundles.is_empty(),
            "expected synthesized shared lib bundle"
        );

        let plan = build_extract_dag(
            &report,
            &sources,
            &unit_graph,
            &bundles,
            &repo_roots,
            &ExtractDagConfig::default(),
        );

        assert!(!plan.bundles.is_empty());
        let b = &plan.bundles[0];
        let lib_dir = b.lib_dir.as_deref().expect("lib_dir");

        // 1. Cargo.toml parses via toml::from_str with exact minimal deps & forbid unsafe.
        let cargo_toml_str = plan
            .files
            .get(&format!("{lib_dir}/Cargo.toml"))
            .expect("Cargo.toml");
        let parsed_toml: toml::Table = toml::from_str(cargo_toml_str).expect("valid Cargo.toml");
        assert_eq!(
            parsed_toml["package"]["name"].as_str(),
            Some(b.slug.as_str())
        );
        assert_eq!(parsed_toml["package"]["edition"].as_str(), Some("2024"));
        assert_eq!(
            parsed_toml["lints"]["rust"]["unsafe_code"].as_str(),
            Some("forbid")
        );

        // 2. src/lib.rs parses via syn::parse_file with pub struct + pub fn + #[cfg(test)] smoke test.
        let lib_rs_str = plan
            .files
            .get(&format!("{lib_dir}/src/lib.rs"))
            .expect("src/lib.rs");
        let parsed_lib = syn::parse_file(lib_rs_str).expect("valid src/lib.rs");
        assert!(
            parsed_lib.items.iter().any(
                |i| matches!(i, syn::Item::Fn(f) if matches!(f.vis, syn::Visibility::Public(_)))
            ),
            "expected at least one pub fn in lib.rs:\n{lib_rs_str}"
        );
        assert!(
            lib_rs_str.contains("#[cfg(test)]"),
            "expected smoke test in lib.rs"
        );

        // Check if serde-bearing bundle co-extracted WireJob (when serde dep is present on that bundle).
        let any_co_extracted_wire_job = plan
            .bundles
            .iter()
            .any(|bp| bp.co_extracted_types.iter().any(|t| t == "WireJob"));
        assert!(
            any_co_extracted_wire_job,
            "expected WireJob co-extracted across bundles: {:?}",
            plan.bundles
        );

        // 3. Pure-std function `hash_bytes`/`digest_slice` produces mechanical edits.json that
        // deserializes as Vec<FileEdit> and applies cleanly.
        let pure_bundle = plan
            .bundles
            .iter()
            .find(|bp| {
                bp.extracted_functions
                    .iter()
                    .any(|f| f == "hash_bytes" || f == "digest_slice")
            })
            .expect("pure std bundle");
        let edits_json = plan
            .files
            .get(&format!("consumers/{}/repo-b/edits.json", pure_bundle.slug))
            .expect("repo-b edits.json");
        let edits: Vec<FileEdit> = serde_json::from_str(edits_json).expect("valid FileEdit array");
        assert!(
            edits.iter().any(|e| e.kind == FileEditKind::ReplaceSpan),
            "expected ReplaceSpan edit for consumer delegation"
        );
        assert!(
            edits
                .iter()
                .any(|e| e.kind == FileEditKind::EnsureDependency),
            "expected EnsureDependency edit for consumer Cargo.toml"
        );
        let rs_edits: Vec<&FileEdit> = edits.iter().filter(|e| e.path == "src/lib.rs").collect();
        let patched = apply_file_edits(Some(src_b), &rs_edits).expect("apply edits");
        syn::parse_file(&patched).expect("patched consumer compiles syntactically");
        assert!(
            patched.contains(&format!("::{}::", pure_bundle.crate_ident)),
            "expected delegation call to crate ident in patched consumer:\n{patched}"
        );

        // 4. manifest.json and extract-plan.ncl are present.
        assert!(plan.files.contains_key("manifest.json"));
        assert!(plan.files.contains_key("extract-plan.ncl"));
    }

    #[test]
    fn excludes_unsafe_and_internal_path_functions_into_manual_sites() {
        let src_a = r#"
mod internal {
    pub const FACTOR: u64 = 3;
}

pub unsafe fn raw_ptr_sum(ptr: *const u64, len: usize) -> u64 {
    let mut acc = 0u64;
    for i in 0..len {
        acc = acc.wrapping_add(unsafe { *ptr.add(i) });
    }
    acc
}

pub fn calls_internal(xs: &[u64]) -> u64 {
    let mut acc = 0u64;
    for x in xs {
        acc = acc.wrapping_add((*x).wrapping_mul(crate::internal::FACTOR));
    }
    acc
}
"#;
        let src_b = r#"
mod internal {
    pub const FACTOR: u64 = 5;
}

pub unsafe fn ptr_total(base: *const u64, count: usize) -> u64 {
    let mut sum = 0u64;
    for idx in 0..count {
        sum = sum.wrapping_add(unsafe { *base.add(idx) });
    }
    sum
}

pub fn uses_internal(vals: &[u64]) -> u64 {
    let mut sum = 0u64;
    for v in vals {
        sum = sum.wrapping_add((*v).wrapping_mul(crate::internal::FACTOR));
    }
    sum
}
"#;
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::CrossRepoOnly,
            ..Default::default()
        });
        analyzer.ingest_source("repo-a", "src/lib.rs", src_a);
        analyzer.ingest_source("repo-b", "src/lib.rs", src_b);
        let report = analyzer.finish();

        let mut sources = BTreeMap::new();
        sources.insert(
            ("repo-a".to_owned(), "src/lib.rs".to_owned()),
            src_a.to_owned(),
        );
        sources.insert(
            ("repo-b".to_owned(), "src/lib.rs".to_owned()),
            src_b.to_owned(),
        );

        let mut repo_roots = BTreeMap::new();
        repo_roots.insert("repo-a".to_owned(), "/work/repo-a".to_owned());
        repo_roots.insert("repo-b".to_owned(), "/work/repo-b".to_owned());

        let meta_a = cargo_metadata_single_crate("repo-a", "alpha", "/work/repo-a", &[], None);
        let meta_b = cargo_metadata_single_crate("repo-b", "beta", "/work/repo-b", &[], None);
        let unit_graph = UnitGraph::from_cargo_metadata_json(
            &[("repo-a", &meta_a), ("repo-b", &meta_b)],
            &repo_roots,
        )
        .expect("unit graph");

        let bundles = plan_shared_lib_bundles(&report, &sources, &unit_graph);
        assert!(!bundles.is_empty());

        let plan = build_extract_dag(
            &report,
            &sources,
            &unit_graph,
            &bundles,
            &repo_roots,
            &ExtractDagConfig::default(),
        );
        let b = &plan.bundles[0];
        assert!(
            b.extracted_functions.is_empty(),
            "unsafe and crate::internal functions must not be extracted: {:?}",
            b.extracted_functions
        );
        for c in &b.consumers {
            assert!(c.delegated_sites.is_empty());
            assert!(
                c.manual_sites.len() >= 2,
                "expected manual_sites for both unsafe and internal-path functions: {:?}",
                c.manual_sites
            );
            assert!(
                c.manual_sites.iter().any(|m| m.contains("unsafe")),
                "expected unsafe diagnostic: {:?}",
                c.manual_sites
            );
            assert!(
                c.manual_sites.iter().any(|m| m.contains("internal path")),
                "expected internal-path diagnostic: {:?}",
                c.manual_sites
            );
        }
        // Generated lib.rs must still parse cleanly.
        let lib_rs = plan
            .files
            .get(&format!("libs/{}/src/lib.rs", b.slug))
            .expect("lib.rs");
        syn::parse_file(lib_rs).expect("valid fallback lib.rs");
    }

    #[test]
    fn topological_ordering_places_lib_before_upstream_before_downstream_in_ncl() {
        // z-upstream has no deps; a-downstream depends on z-upstream (reverse alphabetical
        // order so topological sort MUST override lexicographical order!).
        let shared_fn = r#"
pub fn compute_crc(bytes: &[u8], init: u64) -> u64 {
    let mut acc = init;
    for b in bytes {
        acc = acc.wrapping_mul(131).wrapping_add(*b as u64);
    }
    acc
}
"#;
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::CrossRepoOnly,
            ..Default::default()
        });
        analyzer.ingest_source("z-upstream", "src/lib.rs", shared_fn);
        analyzer.ingest_source("a-downstream", "src/lib.rs", shared_fn);
        analyzer.ingest_source("m-independent", "src/lib.rs", shared_fn);
        let report = analyzer.finish();

        let mut sources = BTreeMap::new();
        for r in ["z-upstream", "a-downstream", "m-independent"] {
            sources.insert(
                (r.to_owned(), "src/lib.rs".to_owned()),
                shared_fn.to_owned(),
            );
        }

        let mut repo_roots = BTreeMap::new();
        repo_roots.insert("z-upstream".to_owned(), "/work/z-upstream".to_owned());
        repo_roots.insert("a-downstream".to_owned(), "/work/a-downstream".to_owned());
        repo_roots.insert("m-independent".to_owned(), "/work/m-independent".to_owned());

        let meta_up =
            cargo_metadata_single_crate("z-upstream", "z-up", "/work/z-upstream", &[], None);
        let meta_down = cargo_metadata_single_crate(
            "a-downstream",
            "a-down",
            "/work/a-downstream",
            &[],
            Some(("z-up", "z-upstream", "/work/z-upstream")),
        );
        let meta_ind =
            cargo_metadata_single_crate("m-independent", "m-ind", "/work/m-independent", &[], None);
        let unit_graph = UnitGraph::from_cargo_metadata_json(
            &[
                ("z-upstream", &meta_up),
                ("a-downstream", &meta_down),
                ("m-independent", &meta_ind),
            ],
            &repo_roots,
        )
        .expect("unit graph");

        let bundles = plan_shared_lib_bundles(&report, &sources, &unit_graph);
        assert_eq!(bundles.len(), 1);
        let plan = build_extract_dag(
            &report,
            &sources,
            &unit_graph,
            &bundles,
            &repo_roots,
            &ExtractDagConfig::default(),
        );

        let b = &plan.bundles[0];
        let pos_up = b
            .topological_consumer_repos
            .iter()
            .position(|r| r == "z-upstream")
            .expect("z-upstream");
        let pos_down = b
            .topological_consumer_repos
            .iter()
            .position(|r| r == "a-downstream")
            .expect("a-downstream");
        assert!(
            pos_up < pos_down,
            "expected z-upstream before a-downstream, got {:?}",
            b.topological_consumer_repos
        );

        let ncl = plan
            .files
            .get("extract-plan.ncl")
            .expect("extract-plan.ncl");
        assert!(
            ncl.contains(
                "input_ports = [{ id = 10 * n, label = \"stdin\", type_tag = \"string\" }]"
            )
        );
        assert!(ncl.contains("{ id = 10 * n + 1, label = \"stdout\", type_tag = \"string\" }"));
        assert!(ncl.contains("{ id = 10 * n + 2, label = \"stderr\", type_tag = \"string\" }"));
        assert!(ncl.contains("{ id = 10 * n + 3, label = \"exit\", type_tag = \"exitcode\" }"));
        assert!(ncl.contains(") | Workflow"));

        let idx_build = ncl
            .find(&format!("shell_node 1 \"build-test-{}\"", b.slug))
            .expect("build-test node 1");
        let idx_up = ncl
            .find(&format!("verify-{}-z-upstream", b.slug))
            .expect("upstream verify node");
        let idx_down = ncl
            .find(&format!("verify-{}-a-downstream", b.slug))
            .expect("downstream verify node");
        assert!(idx_build < idx_up && idx_up < idx_down);

        // Build node (1) chains to all consumers (2, 3, 4), and z-upstream (3) chains to a-downstream (4).
        assert!(ncl.contains("chain 1 2,"));
        assert!(ncl.contains("chain 1 3,"));
        assert!(ncl.contains("chain 1 4,"));
        assert!(ncl.contains("chain 3 4,"));
    }

    #[test]
    fn empty_bundles_emit_valid_single_node_noop_workflow() {
        let report = Analyzer::new(AnalysisConfig::default()).finish();
        let plan = build_extract_dag(
            &report,
            &BTreeMap::new(),
            &UnitGraph::default(),
            &[],
            &BTreeMap::new(),
            &ExtractDagConfig::default(),
        );
        assert!(plan.bundles.is_empty());
        let ncl = plan.files.get("extract-plan.ncl").expect("ncl");
        assert!(ncl.contains("shell_node 1 \"noop-summary\""));
        assert!(ncl.contains(") | Workflow"));
    }

    #[test]
    fn reuse_dep_never_emits_edits_against_read_only_dependency_repo() {
        let fn_src = r#"
pub fn fold_bytes(bytes: &[u8], seed: u64) -> u64 {
    let mut acc = seed;
    for b in bytes {
        acc = acc.wrapping_mul(31).wrapping_add(*b as u64);
    }
    acc
}
"#;
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            dep_public_only: true,
            ..Default::default()
        });
        analyzer.set_repo_role(
            "dep:cargo:hashlib@1.2.3",
            SourceRole::DirectDependency,
            Some("hashlib".to_owned()),
        );
        analyzer.ingest_source("dep:cargo:hashlib@1.2.3", "src/lib.rs", fn_src);
        analyzer.ingest_source("my-app", "src/lib.rs", fn_src);
        let report = analyzer.finish();

        let mut sources = BTreeMap::new();
        sources.insert(
            (
                "dep:cargo:hashlib@1.2.3".to_owned(),
                "src/lib.rs".to_owned(),
            ),
            fn_src.to_owned(),
        );
        sources.insert(
            ("my-app".to_owned(), "src/lib.rs".to_owned()),
            fn_src.to_owned(),
        );

        let mut repo_roots = BTreeMap::new();
        repo_roots.insert("my-app".to_owned(), "/work/my-app".to_owned());
        let meta = cargo_metadata_single_crate(
            "my-app",
            "my-app",
            "/work/my-app",
            &[("hashlib", "1.2.3")],
            None,
        );
        let unit_graph =
            UnitGraph::from_cargo_metadata_json(&[("my-app", &meta)], &repo_roots).expect("graph");
        let bundles = plan_shared_lib_bundles(&report, &sources, &unit_graph);
        assert_eq!(bundles.len(), 1);
        assert!(matches!(
            bundles[0].placement,
            UnitPlacementRecommendation::ReuseExistingDependency { .. }
        ));

        let plan = build_extract_dag(
            &report,
            &sources,
            &unit_graph,
            &bundles,
            &repo_roots,
            &ExtractDagConfig::default(),
        );
        assert!(plan.bundles[0].lib_dir.is_none());
        assert!(
            plan.files.keys().all(|k| !k.contains("dep:cargo:hashlib")),
            "must never emit files for read-only dep repo: {:?}",
            plan.files.keys().collect::<Vec<_>>()
        );
        assert!(
            plan.bundles[0]
                .consumers
                .iter()
                .all(|c| c.repo == "my-app" && !c.manual_sites.is_empty())
        );
    }

    #[test]
    fn output_is_deterministic_across_repeated_runs_and_escapes_special_chars() {
        let fn_src = r#"
pub fn mix_values(xs: &[u64], salt: u64) -> u64 {
    let mut acc = salt;
    for x in xs {
        acc = acc.wrapping_mul(17).wrapping_add(*x);
    }
    acc
}
"#;
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            ..Default::default()
        });
        analyzer.ingest_source("repo-a", "src/lib.rs", fn_src);
        analyzer.ingest_source("repo-b", "src/lib.rs", fn_src);
        let report = analyzer.finish();

        let mut sources = BTreeMap::new();
        sources.insert(
            ("repo-a".to_owned(), "src/lib.rs".to_owned()),
            fn_src.to_owned(),
        );
        sources.insert(
            ("repo-b".to_owned(), "src/lib.rs".to_owned()),
            fn_src.to_owned(),
        );

        let mut repo_roots = BTreeMap::new();
        repo_roots.insert("repo-a".to_owned(), "/work/it's %{a} \"%".to_owned());
        repo_roots.insert("repo-b".to_owned(), "/work/repo-b".to_owned());

        let meta_a = cargo_metadata_single_crate("repo-a", "alpha", "/work/repo-a", &[], None);
        let meta_b = cargo_metadata_single_crate("repo-b", "beta", "/work/repo-b", &[], None);
        let unit_graph = UnitGraph::from_cargo_metadata_json(
            &[("repo-a", &meta_a), ("repo-b", &meta_b)],
            &BTreeMap::from([
                ("repo-a".to_owned(), "/work/repo-a".to_owned()),
                ("repo-b".to_owned(), "/work/repo-b".to_owned()),
            ]),
        )
        .expect("graph");
        let bundles = plan_shared_lib_bundles(&report, &sources, &unit_graph);
        let cfg = ExtractDagConfig {
            workflow_name: "My Special \"Plan\" %{x}".to_owned(),
            verify_cmd: "cargo check --all-targets && printf '%{ok}' \"%".to_owned(),
            ..Default::default()
        };

        let run1 = build_extract_dag(&report, &sources, &unit_graph, &bundles, &repo_roots, &cfg);
        let mut reversed_bundles = bundles.clone();
        reversed_bundles.reverse();
        let run2 = build_extract_dag(
            &report,
            &sources,
            &unit_graph,
            &reversed_bundles,
            &repo_roots,
            &cfg,
        );
        assert_eq!(run1, run2);

        let ncl = run1.files.get("extract-plan.ncl").expect("ncl");
        assert!(ncl.contains("m%%\""));
        assert!(ncl.contains("\\%{ok}"));
    }

    #[test]
    fn hostile_inputs_produce_normal_paths_and_no_lattice_template_injection() {
        let fn_src = r#"
pub fn checksum(xs: &[u8], seed: u64) -> u64 {
    let mut acc = seed;
    for x in xs {
        acc = acc.wrapping_mul(37).wrapping_add(*x as u64);
    }
    acc
}
"#;
        let repo_a = "../org/repo-a";
        let repo_b = "org-repo-a";
        let repo_c = "evil{{node:1}}repo";

        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            ..Default::default()
        });
        for r in [repo_a, repo_b, repo_c] {
            analyzer.ingest_source(r, "src/lib.rs", fn_src);
        }
        let report = analyzer.finish();

        let mut sources = BTreeMap::new();
        for r in [repo_a, repo_b, repo_c] {
            sources.insert((r.to_owned(), "src/lib.rs".to_owned()), fn_src.to_owned());
        }

        let mut repo_roots = BTreeMap::new();
        repo_roots.insert(repo_a.to_owned(), "/work/a/{{node:1}}/\"%".to_owned());
        repo_roots.insert(repo_b.to_owned(), "/work/b/'quoted'/%{interp}".to_owned());
        repo_roots.insert(repo_c.to_owned(), "/work/c/\0null".to_owned());

        let meta_a = cargo_metadata_single_crate(repo_a, "crate-a", "/work/a", &[], None);
        let meta_b = cargo_metadata_single_crate(repo_b, "crate-b", "/work/b", &[], None);
        let meta_c = cargo_metadata_single_crate(repo_c, "crate-c", "/work/c", &[], None);
        let unit_graph = UnitGraph::from_cargo_metadata_json(
            &[(repo_a, &meta_a), (repo_b, &meta_b), (repo_c, &meta_c)],
            &BTreeMap::from([
                (repo_a.to_owned(), "/work/a".to_owned()),
                (repo_b.to_owned(), "/work/b".to_owned()),
                (repo_c.to_owned(), "/work/c".to_owned()),
            ]),
        )
        .expect("graph");

        let bundles = plan_shared_lib_bundles(&report, &sources, &unit_graph);
        let long_name = "a".repeat(200);
        let cfg = ExtractDagConfig {
            workflow_name: long_name,
            verify_cmd: "echo '{{node:1}}' && cargo check\0".to_owned(),
            ..Default::default()
        };
        let plan = build_extract_dag(&report, &sources, &unit_graph, &bundles, &repo_roots, &cfg);

        // Every generated file path must contain only Component::Normal segments.
        for key in plan.files.keys() {
            let p = std::path::Path::new(key);
            assert!(
                !key.contains('\0')
                    && p.components()
                        .all(|c| matches!(c, std::path::Component::Normal(_))),
                "non-normal path key emitted: `{key}`"
            );
        }

        // Slug length <= 64 and consumer path segments are collision-free (3 distinct dirs).
        let b = &plan.bundles[0];
        assert!(b.slug.len() <= 64);
        let edit_files: Vec<&String> = plan
            .files
            .keys()
            .filter(|k| k.ends_with("/edits.json"))
            .collect();
        assert_eq!(
            edit_files.len(),
            3,
            "expected 3 distinct consumer edits.json: {edit_files:?}"
        );

        // Generated extract-plan.ncl must contain no NUL bytes and no raw `{{` or `}}`.
        let ncl = plan.files.get("extract-plan.ncl").expect("ncl");
        assert!(!ncl.contains('\0'));
        assert!(!ncl.contains("{{"), "unescaped `{{{{` found in ncl:\n{ncl}");
        assert!(!ncl.contains("}}"), "unescaped `}}}}` found in ncl:\n{ncl}");
    }

    #[test]
    fn breaks_repo_level_cycles_deterministically_into_acyclic_dag() {
        let fn_src = r#"
pub fn mix_u64(xs: &[u64], seed: u64) -> u64 {
    let mut acc = seed;
    for x in xs {
        acc = acc.wrapping_mul(13).wrapping_add(*x);
    }
    acc
}
"#;
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            ..Default::default()
        });
        analyzer.ingest_source("repo-a", "c1/src/lib.rs", fn_src);
        analyzer.ingest_source("repo-b", "c2/src/lib.rs", fn_src);
        let report = analyzer.finish();

        let mut sources = BTreeMap::new();
        sources.insert(
            ("repo-a".to_owned(), "c1/src/lib.rs".to_owned()),
            fn_src.to_owned(),
        );
        sources.insert(
            ("repo-b".to_owned(), "c2/src/lib.rs".to_owned()),
            fn_src.to_owned(),
        );

        // Construct an acyclic crate DAG that projects to a repo-level cycle:
        // repo-a/c1 -> repo-b/c2-dep, and repo-b/c2 -> repo-a/c1-dep.
        let meta_a = serde_json::json!({
            "packages": [
                {
                    "name": "a-top", "version": "0.1.0",
                    "id": "a-top 0.1.0 (path+file:///work/repo-a/c1)",
                    "source": null, "manifest_path": "/work/repo-a/c1/Cargo.toml",
                    "dependencies": [{ "name": "b-base", "req": "*", "kind": null, "target": null, "rename": null }],
                    "targets": [{ "kind": ["lib"] }]
                },
                {
                    "name": "a-base", "version": "0.1.0",
                    "id": "a-base 0.1.0 (path+file:///work/repo-a/base)",
                    "source": null, "manifest_path": "/work/repo-a/base/Cargo.toml",
                    "dependencies": [],
                    "targets": [{ "kind": ["lib"] }]
                },
                {
                    "name": "b-base", "version": "0.1.0",
                    "id": "b-base 0.1.0 (path+file:///work/repo-b/base)",
                    "source": null, "manifest_path": "/work/repo-b/base/Cargo.toml",
                    "dependencies": [],
                    "targets": [{ "kind": ["lib"] }]
                }
            ],
            "workspace_members": [
                "a-top 0.1.0 (path+file:///work/repo-a/c1)",
                "a-base 0.1.0 (path+file:///work/repo-a/base)"
            ],
            "workspace_root": "/work/repo-a",
            "resolve": {
                "nodes": [
                    {
                        "id": "a-top 0.1.0 (path+file:///work/repo-a/c1)",
                        "dependencies": [],
                        "deps": [{ "name": "b_base", "pkg": "b-base 0.1.0 (path+file:///work/repo-b/base)", "dep_kinds": [{ "kind": null, "target": null }] }],
                        "features": []
                    },
                    { "id": "a-base 0.1.0 (path+file:///work/repo-a/base)", "dependencies": [], "deps": [], "features": [] },
                    { "id": "b-base 0.1.0 (path+file:///work/repo-b/base)", "dependencies": [], "deps": [], "features": [] }
                ]
            }
        }).to_string();

        let meta_b = serde_json::json!({
            "packages": [
                {
                    "name": "b-top", "version": "0.1.0",
                    "id": "b-top 0.1.0 (path+file:///work/repo-b/c2)",
                    "source": null, "manifest_path": "/work/repo-b/c2/Cargo.toml",
                    "dependencies": [{ "name": "a-base", "req": "*", "kind": null, "target": null, "rename": null }],
                    "targets": [{ "kind": ["lib"] }]
                },
                {
                    "name": "b-base", "version": "0.1.0",
                    "id": "b-base 0.1.0 (path+file:///work/repo-b/base)",
                    "source": null, "manifest_path": "/work/repo-b/base/Cargo.toml",
                    "dependencies": [],
                    "targets": [{ "kind": ["lib"] }]
                },
                {
                    "name": "a-base", "version": "0.1.0",
                    "id": "a-base 0.1.0 (path+file:///work/repo-a/base)",
                    "source": null, "manifest_path": "/work/repo-a/base/Cargo.toml",
                    "dependencies": [],
                    "targets": [{ "kind": ["lib"] }]
                }
            ],
            "workspace_members": [
                "b-top 0.1.0 (path+file:///work/repo-b/c2)",
                "b-base 0.1.0 (path+file:///work/repo-b/base)"
            ],
            "workspace_root": "/work/repo-b",
            "resolve": {
                "nodes": [
                    {
                        "id": "b-top 0.1.0 (path+file:///work/repo-b/c2)",
                        "dependencies": [],
                        "deps": [{ "name": "a_base", "pkg": "a-base 0.1.0 (path+file:///work/repo-a/base)", "dep_kinds": [{ "kind": null, "target": null }] }],
                        "features": []
                    },
                    { "id": "b-base 0.1.0 (path+file:///work/repo-b/base)", "dependencies": [], "deps": [], "features": [] },
                    { "id": "a-base 0.1.0 (path+file:///work/repo-a/base)", "dependencies": [], "deps": [], "features": [] }
                ]
            }
        }).to_string();

        let repo_roots = BTreeMap::from([
            ("repo-a".to_owned(), "/work/repo-a".to_owned()),
            ("repo-b".to_owned(), "/work/repo-b".to_owned()),
        ]);
        let unit_graph = UnitGraph::from_cargo_metadata_json(
            &[("repo-a", &meta_a), ("repo-b", &meta_b)],
            &repo_roots,
        )
        .expect("graph");
        let bundles = plan_shared_lib_bundles(&report, &sources, &unit_graph);
        let plan = build_extract_dag(
            &report,
            &sources,
            &unit_graph,
            &bundles,
            &repo_roots,
            &ExtractDagConfig::default(),
        );
        let ncl = plan.files.get("extract-plan.ncl").expect("ncl");
        // Verify every `chain A B` strictly satisfies A < B (acyclic!).
        for line in ncl.lines() {
            if let Some(rest) = line.trim().strip_prefix("chain ") {
                let parts: Vec<usize> = rest
                    .trim_end_matches(',')
                    .split_whitespace()
                    .filter_map(|s| s.parse().ok())
                    .collect();
                assert_eq!(parts.len(), 2);
                assert!(
                    parts[0] < parts[1],
                    "non-topological edge found in ncl: {line}"
                );
            }
        }
    }

    #[test]
    fn deduplicates_colliding_fn_names_handles_generics_and_rejects_literal_divergence() {
        let src_a = r#"
pub fn helper(xs: &[u8]) -> u64 {
    let mut acc = 1u64;
    for b in xs {
        acc = acc.wrapping_mul(31).wrapping_add(*b as u64);
    }
    acc
}

pub fn generic_sum<T: Copy + Into<u64>>(items: &[T], init: u64) -> u64 {
    let mut acc = init;
    for item in items {
        acc = acc.wrapping_add((*item).into());
    }
    acc
}

pub fn tagged_msg(x: usize) -> String {
    let mut out = String::from("alpha");
    for idx in 0..x {
        out.push_str(&idx.to_string());
    }
    out
}
"#;
        let src_a2 = r#"
pub fn helper(text: &str, sep: char) -> Vec<String> {
    let mut parts = Vec::new();
    for piece in text.split(sep) {
        let trimmed = piece.trim();
        if !trimmed.is_empty() {
            parts.push(trimmed.to_ascii_lowercase());
        }
    }
    parts
}
"#;
        let src_b = r#"
pub fn helper(bytes: &[u8]) -> u64 {
    let mut total = 1u64;
    for byte in bytes {
        total = total.wrapping_mul(31).wrapping_add(*byte as u64);
    }
    total
}

pub fn generic_sum<U: Copy + Into<u64>>(vals: &[U], seed: u64) -> u64 {
    let mut total = seed;
    for v in vals {
        total = total.wrapping_add((*v).into());
    }
    total
}

pub fn tagged_msg(n: usize) -> String {
    let mut buf = String::from("beta");
    for i in 0..n {
        buf.push_str(&i.to_string());
    }
    buf
}
"#;
        let src_b2 = r#"
pub fn helper(raw: &str, delim: char) -> Vec<String> {
    let mut out = Vec::new();
    for seg in raw.split(delim) {
        let clean = seg.trim();
        if !clean.is_empty() {
            out.push(clean.to_ascii_lowercase());
        }
    }
    out
}
"#;
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            ..Default::default()
        });
        analyzer.ingest_source("repo-a", "src/lib.rs", src_a);
        analyzer.ingest_source("repo-a", "src/extra.rs", src_a2);
        analyzer.ingest_source("repo-b", "src/lib.rs", src_b);
        analyzer.ingest_source("repo-b", "src/extra.rs", src_b2);
        let report = analyzer.finish();

        let mut sources = BTreeMap::new();
        sources.insert(
            ("repo-a".to_owned(), "src/lib.rs".to_owned()),
            src_a.to_owned(),
        );
        sources.insert(
            ("repo-a".to_owned(), "src/extra.rs".to_owned()),
            src_a2.to_owned(),
        );
        sources.insert(
            ("repo-b".to_owned(), "src/lib.rs".to_owned()),
            src_b.to_owned(),
        );
        sources.insert(
            ("repo-b".to_owned(), "src/extra.rs".to_owned()),
            src_b2.to_owned(),
        );

        let repo_roots = BTreeMap::from([
            ("repo-a".to_owned(), "/work/repo-a".to_owned()),
            ("repo-b".to_owned(), "/work/repo-b".to_owned()),
        ]);
        let meta_a = cargo_metadata_single_crate("repo-a", "alpha", "/work/repo-a", &[], None);
        let meta_b = cargo_metadata_single_crate("repo-b", "beta", "/work/repo-b", &[], None);
        let unit_graph = UnitGraph::from_cargo_metadata_json(
            &[("repo-a", &meta_a), ("repo-b", &meta_b)],
            &repo_roots,
        )
        .expect("graph");
        let bundles = plan_shared_lib_bundles(&report, &sources, &unit_graph);
        let plan = build_extract_dag(
            &report,
            &sources,
            &unit_graph,
            &bundles,
            &repo_roots,
            &ExtractDagConfig::default(),
        );
        let b = &plan.bundles[0];
        assert!(b.extracted_functions.contains(&"helper".to_owned()));
        assert!(b.extracted_functions.contains(&"helper_2".to_owned()));
        assert!(b.extracted_functions.contains(&"generic_sum".to_owned()));

        let lib_rs = plan
            .files
            .get(&format!("libs/{}/src/lib.rs", b.slug))
            .expect("lib.rs");
        syn::parse_file(lib_rs).expect("valid lib.rs");
        // Generic fn must NOT emit bare `&super::generic_sum` without turbofish in smoke test.
        assert!(!lib_rs.contains("&super::generic_sum"));
        assert!(lib_rs.contains("stringify!(generic_sum)"));

        // `tagged_msg` in repo-b has literal `"beta"` vs `"alpha"` -> must go to manual_sites!
        let consumer_b = b
            .consumers
            .iter()
            .find(|c| c.repo == "repo-b")
            .expect("repo-b consumer");
        assert!(
            consumer_b
                .manual_sites
                .iter()
                .any(|m| m.contains("tagged_msg") && m.contains("differs in literals")),
            "expected literal-divergent tagged_msg in manual_sites: {:?}",
            consumer_b.manual_sites
        );
    }

    #[test]
    fn extract_to_existing_unit_delegates_when_target_already_exports_pub_fn() {
        let shared_fn = r#"
pub fn checksum_words(words: &[u64], init: u64) -> u64 {
    let mut acc = init;
    for w in words {
        acc = acc.wrapping_mul(6364136223846793005).wrapping_add(*w);
    }
    acc
}
"#;
        let consumer_fn = r#"
pub fn hash_nums(nums: &[u64], seed: u64) -> u64 {
    let mut total = seed;
    for n in nums {
        total = total.wrapping_mul(6364136223846793005).wrapping_add(*n);
    }
    total
}
"#;
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            ..Default::default()
        });
        analyzer.ingest_source("shared-core", "src/lib.rs", shared_fn);
        analyzer.ingest_source("app-service", "src/lib.rs", consumer_fn);
        let report = analyzer.finish();

        let sources = BTreeMap::from([
            (
                ("shared-core".to_owned(), "src/lib.rs".to_owned()),
                shared_fn.to_owned(),
            ),
            (
                ("app-service".to_owned(), "src/lib.rs".to_owned()),
                consumer_fn.to_owned(),
            ),
        ]);
        let repo_roots = BTreeMap::from([
            ("shared-core".to_owned(), "/work/shared-core".to_owned()),
            ("app-service".to_owned(), "/work/app-service".to_owned()),
        ]);
        let meta_core = cargo_metadata_single_crate(
            "shared-core",
            "shared-core",
            "/work/shared-core",
            &[],
            None,
        );
        let meta_app = cargo_metadata_single_crate(
            "app-service",
            "app-service",
            "/work/app-service",
            &[],
            Some(("shared-core", "shared-core", "/work/shared-core")),
        );
        let unit_graph = UnitGraph::from_cargo_metadata_json(
            &[("shared-core", &meta_core), ("app-service", &meta_app)],
            &repo_roots,
        )
        .expect("graph");
        let bundles = plan_shared_lib_bundles(&report, &sources, &unit_graph);
        assert_eq!(bundles.len(), 1);
        assert!(matches!(
            bundles[0].placement,
            UnitPlacementRecommendation::ExtractToExistingUnit { .. }
        ));

        let plan = build_extract_dag(
            &report,
            &sources,
            &unit_graph,
            &bundles,
            &repo_roots,
            &ExtractDagConfig::default(),
        );
        let b = &plan.bundles[0];
        assert!(b.lib_dir.is_none());
        assert_eq!(
            b.topological_consumer_repos,
            vec!["shared-core".to_owned(), "app-service".to_owned()]
        );
        let app_patch = b
            .consumers
            .iter()
            .find(|c| c.repo == "app-service")
            .expect("app-service patch");
        assert_eq!(app_patch.delegated_sites.len(), 1);
        assert_eq!(
            app_patch.delegated_sites[0].delegation_call,
            "::shared_core::checksum_words(nums, seed)"
        );
    }

    fn build_two_repo_plan(src_a: &str, src_b: &str) -> ExtractDagPlan {
        build_two_repo_plan_with_manifests(src_a, src_b, None, None)
    }

    fn build_two_repo_plan_with_manifests(
        src_a: &str,
        src_b: &str,
        manifest_a: Option<&str>,
        manifest_b: Option<&str>,
    ) -> ExtractDagPlan {
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            min_type_repos: 2,
            cross_repo: CrossRepoPolicy::CrossRepoOnly,
            ..Default::default()
        });
        analyzer.ingest_source("repo-a", "src/lib.rs", src_a);
        analyzer.ingest_source("repo-b", "src/lib.rs", src_b);
        let report = analyzer.finish();

        let mut sources = BTreeMap::new();
        sources.insert(
            ("repo-a".to_owned(), "src/lib.rs".to_owned()),
            src_a.to_owned(),
        );
        sources.insert(
            ("repo-b".to_owned(), "src/lib.rs".to_owned()),
            src_b.to_owned(),
        );
        if let Some(m) = manifest_a {
            sources.insert(("repo-a".to_owned(), "Cargo.toml".to_owned()), m.to_owned());
        }
        if let Some(m) = manifest_b {
            sources.insert(("repo-b".to_owned(), "Cargo.toml".to_owned()), m.to_owned());
        }

        let repo_roots = BTreeMap::from([
            ("repo-a".to_owned(), "/work/repo-a".to_owned()),
            ("repo-b".to_owned(), "/work/repo-b".to_owned()),
        ]);
        let meta_a = cargo_metadata_single_crate("repo-a", "alpha", "/work/repo-a", &[], None);
        let meta_b = cargo_metadata_single_crate("repo-b", "beta", "/work/repo-b", &[], None);
        let unit_graph = UnitGraph::from_cargo_metadata_json(
            &[("repo-a", &meta_a), ("repo-b", &meta_b)],
            &repo_roots,
        )
        .expect("graph");
        let bundles = plan_shared_lib_bundles(&report, &sources, &unit_graph);
        assert!(
            !bundles.is_empty(),
            "expected at least one shared lib bundle"
        );
        build_extract_dag(
            &report,
            &sources,
            &unit_graph,
            &bundles,
            &repo_roots,
            &ExtractDagConfig::default(),
        )
    }

    #[test]
    fn rejects_cfg_and_cfg_attr_functions_and_types_into_manual_sites() {
        let src = r#"
#[cfg(feature = "extra")]
pub struct GatedPayload {
    pub id: u64,
    pub tag: String,
}

#[cfg(feature = "extra")]
pub fn gated_hash(xs: &[u8], seed: u64) -> u64 {
    let mut acc = seed;
    for x in xs {
        acc = acc.wrapping_mul(31).wrapping_add(*x as u64);
    }
    acc
}

#[cfg_attr(feature = "extra", inline)]
pub fn gated_attr_hash(xs: &[u8], seed: u64) -> u64 {
    let mut acc = seed;
    for x in xs {
        acc = acc.wrapping_mul(37).wrapping_add(*x as u64);
    }
    acc
}

pub fn use_gated_type(p: &GatedPayload) -> u64 {
    let mut acc = p.id;
    for b in p.tag.as_bytes() {
        acc = acc.wrapping_mul(17).wrapping_add(*b as u64);
    }
    acc
}
"#;
        let plan = build_two_repo_plan(src, src);
        for b in &plan.bundles {
            assert!(
                b.extracted_functions.is_empty(),
                "#[cfg]/#[cfg_attr] fns and fns referencing #[cfg] types must not extract: {:?}",
                b.extracted_functions
            );
            assert!(
                b.co_extracted_types.is_empty(),
                "#[cfg] type must not be co-extracted: {:?}",
                b.co_extracted_types
            );
            if let Some(lib_dir) = &b.lib_dir {
                let lib_rs = plan
                    .files
                    .get(&format!("{lib_dir}/src/lib.rs"))
                    .expect("lib.rs");
                assert!(
                    !lib_rs.contains("cfg(feature"),
                    "synthesized lib.rs must never copy #[cfg(feature = ...)]:\n{lib_rs}"
                );
            }
            for c in &b.consumers {
                assert!(c.delegated_sites.is_empty());
                assert!(
                    c.manual_sites.len() >= 3,
                    "expected all 3 sites in manual_sites: {:?}",
                    c.manual_sites
                );
            }
        }
    }

    #[test]
    fn rejects_shadowed_prelude_result_via_local_type_alias_and_external_import() {
        let local_alias_src = r#"
pub struct MyErr(pub String);
pub type Result<T> = std::result::Result<T, MyErr>;

pub struct WrappedVal {
    pub outcome: Result<u64>,
}

pub fn compute_local(xs: &[u8], seed: u64) -> Result<u64> {
    let mut acc = seed;
    for x in xs {
        acc = acc.wrapping_mul(31).wrapping_add(*x as u64);
    }
    Ok(acc)
}
"#;
        let plan_alias = build_two_repo_plan(local_alias_src, local_alias_src);
        for b in &plan_alias.bundles {
            assert!(
                b.extracted_functions.is_empty(),
                "local `type Result<T>` must block extraction: {:?}",
                b.extracted_functions
            );
            assert!(
                b.co_extracted_types.is_empty(),
                "struct using shadowed local `Result<T>` must not co-extract: {:?}",
                b.co_extracted_types
            );
            for c in &b.consumers {
                assert!(c.delegated_sites.is_empty());
                assert!(
                    c.manual_sites
                        .iter()
                        .any(|m| m.contains("local declaration `Result`")),
                    "expected shadowed local Result diagnostic: {:?}",
                    c.manual_sites
                );
            }
        }

        let anyhow_src = r#"
use anyhow::Result;

pub fn compute_anyhow(xs: &[u8], seed: u64) -> Result<u64> {
    let mut acc = seed;
    for x in xs {
        acc = acc.wrapping_mul(31).wrapping_add(*x as u64);
    }
    Ok(acc)
}
"#;
        let plan_anyhow = build_two_repo_plan(anyhow_src, anyhow_src);
        for b in &plan_anyhow.bundles {
            assert!(
                b.extracted_functions.is_empty(),
                "`use anyhow::Result;` must block extraction when anyhow is not allowed: {:?}",
                b.extracted_functions
            );
            for c in &b.consumers {
                assert!(c.delegated_sites.is_empty());
                assert!(
                    c.manual_sites
                        .iter()
                        .any(|m| m
                            .contains("`Result` imported from internal/unlisted root `anyhow`")),
                    "expected anyhow::Result rejection diagnostic: {:?}",
                    c.manual_sites
                );
            }
        }
    }

    #[test]
    fn rejects_mixed_std_and_internal_glob_imports() {
        let src = r#"
use std::io::*;
use crate::internal::*;

mod internal {
    pub const SECRET_MUL: u64 = 41;
}

pub fn mixed_glob_hash(xs: &[u8], seed: u64) -> u64 {
    let mut acc = seed;
    for x in xs {
        acc = acc.wrapping_mul(SECRET_MUL).wrapping_add(*x as u64);
    }
    acc
}
"#;
        let plan = build_two_repo_plan(src, src);
        for b in &plan.bundles {
            assert!(
                b.extracted_functions.is_empty(),
                "mixed std + internal glob must fail closed: {:?}",
                b.extracted_functions
            );
            for c in &b.consumers {
                assert!(c.delegated_sites.is_empty());
                assert!(
                    c.manual_sites
                        .iter()
                        .any(|m| m.contains("disallowed glob import")),
                    "expected disallowed glob diagnostic: {:?}",
                    c.manual_sites
                );
            }
        }
    }

    #[test]
    fn carries_over_named_std_trait_imports_and_rejects_disallowed_trait_candidates() {
        let std_trait_src = r#"
use std::fmt::Write;

pub fn format_hex_words(words: &[u32]) -> String {
    let mut out = String::new();
    for (idx, w) in words.iter().enumerate() {
        if idx > 0 {
            let _ = out.write_str("-");
        }
        let _ = write!(&mut out, "{w:08x}");
    }
    out
}
"#;
        let plan_ok = build_two_repo_plan(std_trait_src, std_trait_src);
        let b = &plan_ok.bundles[0];
        assert!(
            b.extracted_functions
                .contains(&"format_hex_words".to_owned()),
            "expected format_hex_words to extract: {:?}",
            b.extracted_functions
        );
        let lib_dir = b.lib_dir.as_deref().expect("lib_dir");
        let lib_rs = plan_ok
            .files
            .get(&format!("{lib_dir}/src/lib.rs"))
            .expect("lib.rs");
        assert!(
            lib_rs.contains("use std::fmt::Write;"),
            "expected named trait `use std::fmt::Write;` to be carried over:\n{lib_rs}"
        );
        syn::parse_file(lib_rs).expect("valid lib.rs");

        let disallowed_trait_src = r#"
use crate::ext::MyExt;

mod ext {
    pub trait MyExt {
        fn custom_mix(&self) -> u64;
    }
    impl MyExt for u64 {
        fn custom_mix(&self) -> u64 {
            self.wrapping_mul(19)
        }
    }
}

pub fn mix_with_ext(xs: &[u64], seed: u64) -> u64 {
    let mut acc = seed;
    for x in xs {
        acc = acc.wrapping_add(x.custom_mix());
    }
    acc
}
"#;
        let plan_bad = build_two_repo_plan(disallowed_trait_src, disallowed_trait_src);
        for bp in &plan_bad.bundles {
            assert!(
                bp.extracted_functions.is_empty(),
                "disallowed PascalCase trait import must block extraction when methods are called: {:?}",
                bp.extracted_functions
            );
            for c in &bp.consumers {
                assert!(c.delegated_sites.is_empty());
                assert!(
                    c.manual_sites
                        .iter()
                        .any(|m| m.contains("disallowed PascalCase trait candidate")),
                    "expected disallowed PascalCase trait diagnostic: {:?}",
                    c.manual_sites
                );
            }
        }
    }

    #[test]
    fn lifetime_generic_struct_and_fn_emit_compile_safe_smoke_test() {
        let src = r#"
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Slice<'a> {
    pub s: &'a str,
    pub offset: usize,
}

pub fn slice_checksum<'a>(slice: &Slice<'a>, seed: u64) -> u64 {
    let mut acc = seed.wrapping_add(slice.offset as u64);
    for b in slice.s.as_bytes() {
        acc = acc.wrapping_mul(31).wrapping_add(*b as u64);
    }
    acc
}
"#;
        let plan = build_two_repo_plan(src, src);
        let b = &plan.bundles[0];
        assert!(
            b.co_extracted_types.contains(&"Slice".to_owned()),
            "expected Slice<'a> to be co-extracted: {:?}",
            b.co_extracted_types
        );
        assert!(
            b.extracted_functions.contains(&"slice_checksum".to_owned()),
            "expected slice_checksum<'a> to be extracted: {:?}",
            b.extracted_functions
        );
        let lib_dir = b.lib_dir.as_deref().expect("lib_dir");
        let lib_rs = plan
            .files
            .get(&format!("{lib_dir}/src/lib.rs"))
            .expect("lib.rs");
        syn::parse_file(lib_rs).expect("valid lib.rs");
        assert!(
            !lib_rs.contains("type_name::<super::Slice>()"),
            "must NOT emit bare type_name::<super::Slice>() (E0106):\n{lib_rs}"
        );
        assert!(
            lib_rs.contains("stringify!(Slice)"),
            "expected lifetime-generic Slice<'a> smoke check to use stringify!:\n{lib_rs}"
        );
        assert!(
            !lib_rs.contains("type_name_of_val(&super::slice_checksum)"),
            "must NOT emit bare &super::slice_checksum for lifetime-generic fn:\n{lib_rs}"
        );
        assert!(
            lib_rs.contains("stringify!(slice_checksum)"),
            "expected lifetime-generic fn smoke check to use stringify!:\n{lib_rs}"
        );
    }

    #[test]
    fn plan_member_delegation_rejects_shadowed_consumer_result_and_rust_2015_edition() {
        // repo-a uses unshadowed std prelude Result<u64, String> (extractable).
        // repo-b shadows Result<T, E> with a local type alias (same token shape, different nominal type).
        let src_a = r#"
pub fn parse_sum(bytes: &[u8], seed: u64) -> Result<u64, String> {
    if bytes.is_empty() {
        return Err("empty".to_owned());
    }
    let mut acc = seed;
    for b in bytes {
        acc = acc.wrapping_mul(31).wrapping_add(*b as u64);
    }
    Ok(acc)
}
"#;
        let src_b_shadowed = r#"
pub enum LocalResult<T, E> {
    Ok(T),
    Err(E),
}
pub type Result<T, E> = LocalResult<T, E>;
use LocalResult::{Err, Ok};

pub fn parse_sum(bytes: &[u8], seed: u64) -> Result<u64, String> {
    if bytes.is_empty() {
        return Err("empty".to_owned());
    }
    let mut acc = seed;
    for b in bytes {
        acc = acc.wrapping_mul(31).wrapping_add(*b as u64);
    }
    Ok(acc)
}
"#;
        let plan = build_two_repo_plan(src_a, src_b_shadowed);
        let b = &plan.bundles[0];
        assert!(b.extracted_functions.contains(&"parse_sum".to_owned()));

        let consumer_a = b
            .consumers
            .iter()
            .find(|c| c.repo == "repo-a")
            .expect("repo-a");
        assert_eq!(consumer_a.delegated_sites.len(), 1);

        let consumer_b = b
            .consumers
            .iter()
            .find(|c| c.repo == "repo-b")
            .expect("repo-b");
        assert!(
            consumer_b.delegated_sites.is_empty(),
            "shadowed consumer Result must NOT delegate: {:?}",
            consumer_b.delegated_sites
        );
        assert!(
            consumer_b
                .manual_sites
                .iter()
                .any(|m| m.contains("shadowed by a local declaration")),
            "expected shadowed consumer Result diagnostic: {:?}",
            consumer_b.manual_sites
        );

        // Also test Rust 2015 manifest rejection in plan_member_delegation.
        let manifest_2024 =
            "[package]\nname = \"alpha\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        let manifest_2015 = "[package]\nname = \"beta\"\nversion = \"0.1.0\"\nedition = \"2015\"\n";
        let plan_ed = build_two_repo_plan_with_manifests(
            src_a,
            src_a,
            Some(manifest_2024),
            Some(manifest_2015),
        );
        let bp = &plan_ed.bundles[0];
        let ca = bp
            .consumers
            .iter()
            .find(|c| c.repo == "repo-a")
            .expect("repo-a");
        let cb = bp
            .consumers
            .iter()
            .find(|c| c.repo == "repo-b")
            .expect("repo-b");
        assert_eq!(ca.delegated_sites.len(), 1);
        assert!(cb.delegated_sites.is_empty());
        assert!(
            cb.manual_sites
                .iter()
                .any(|m| m.contains("Rust edition `2015`")),
            "expected Rust 2015 edition diagnostic: {:?}",
            cb.manual_sites
        );
    }

    #[test]
    fn existing_unit_bundle_rejects_unsafe_fn_into_manual_sites() {
        let unsafe_fn = r#"
pub unsafe fn sum_raw_words(ptr: *const u64, len: usize) -> u64 {
    let mut acc = 0u64;
    for i in 0..len {
        acc = acc.wrapping_add(unsafe { *ptr.add(i) });
    }
    acc
}
"#;
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            ..Default::default()
        });
        analyzer.ingest_source("shared-core", "src/lib.rs", unsafe_fn);
        analyzer.ingest_source("app-service", "src/lib.rs", unsafe_fn);
        let report = analyzer.finish();

        let sources = BTreeMap::from([
            (
                ("shared-core".to_owned(), "src/lib.rs".to_owned()),
                unsafe_fn.to_owned(),
            ),
            (
                ("app-service".to_owned(), "src/lib.rs".to_owned()),
                unsafe_fn.to_owned(),
            ),
        ]);
        let repo_roots = BTreeMap::from([
            ("shared-core".to_owned(), "/work/shared-core".to_owned()),
            ("app-service".to_owned(), "/work/app-service".to_owned()),
        ]);
        let meta_core = cargo_metadata_single_crate(
            "shared-core",
            "shared-core",
            "/work/shared-core",
            &[],
            None,
        );
        let meta_app = cargo_metadata_single_crate(
            "app-service",
            "app-service",
            "/work/app-service",
            &[],
            Some(("shared-core", "shared-core", "/work/shared-core")),
        );
        let unit_graph = UnitGraph::from_cargo_metadata_json(
            &[("shared-core", &meta_core), ("app-service", &meta_app)],
            &repo_roots,
        )
        .expect("graph");
        let bundles = plan_shared_lib_bundles(&report, &sources, &unit_graph);
        assert_eq!(bundles.len(), 1);
        assert!(matches!(
            bundles[0].placement,
            UnitPlacementRecommendation::ExtractToExistingUnit { .. }
        ));

        let plan = build_extract_dag(
            &report,
            &sources,
            &unit_graph,
            &bundles,
            &repo_roots,
            &ExtractDagConfig::default(),
        );
        let app_patch = plan.bundles[0]
            .consumers
            .iter()
            .find(|c| c.repo == "app-service")
            .expect("app-service");
        assert!(
            app_patch.delegated_sites.is_empty(),
            "unsafe fn in existing unit must NOT be mechanically delegated without unsafe block: {:?}",
            app_patch.delegated_sites
        );
        assert!(
            app_patch.manual_sites.iter().any(|m| m.contains("unsafe")),
            "expected unsafe diagnostic in manual_sites: {:?}",
            app_patch.manual_sites
        );
    }

    #[test]
    fn existing_unit_bundle_honors_renamed_extern_crate_name_and_rejects_missing_extern_name() {
        let shared_fn = r#"
pub fn checksum_words(words: &[u64], init: u64) -> u64 {
    let mut acc = init;
    for w in words {
        acc = acc.wrapping_mul(6364136223846793005).wrapping_add(*w);
    }
    acc
}
"#;
        let consumer_fn = r#"
pub fn hash_nums(nums: &[u64], seed: u64) -> u64 {
    let mut total = seed;
    for n in nums {
        total = total.wrapping_mul(6364136223846793005).wrapping_add(*n);
    }
    total
}
"#;
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            ..Default::default()
        });
        analyzer.ingest_source("shared-core", "src/lib.rs", shared_fn);
        analyzer.ingest_source("app-service", "src/lib.rs", consumer_fn);
        let report = analyzer.finish();

        let sources = BTreeMap::from([
            (
                ("shared-core".to_owned(), "src/lib.rs".to_owned()),
                shared_fn.to_owned(),
            ),
            (
                ("app-service".to_owned(), "src/lib.rs".to_owned()),
                consumer_fn.to_owned(),
            ),
        ]);
        let repo_roots = BTreeMap::from([
            ("shared-core".to_owned(), "/work/shared-core".to_owned()),
            ("app-service".to_owned(), "/work/app-service".to_owned()),
        ]);

        // Build cargo metadata where app-service renames `shared-core` to `my_core_alias`.
        let meta_core = cargo_metadata_single_crate(
            "shared-core",
            "shared-core",
            "/work/shared-core",
            &[],
            None,
        );
        let meta_app_renamed = serde_json::json!({
            "packages": [
                {
                    "name": "app-service",
                    "version": "0.1.0",
                    "id": "app-service 0.1.0 (path+file:///work/app-service)",
                    "source": null,
                    "manifest_path": "/work/app-service/Cargo.toml",
                    "dependencies": [{
                        "name": "shared-core",
                        "req": "*",
                        "kind": null,
                        "target": null,
                        "rename": "my-core-alias"
                    }],
                    "targets": [{ "kind": ["lib"] }]
                },
                {
                    "name": "shared-core",
                    "version": "0.1.0",
                    "id": "shared-core 0.1.0 (path+file:///work/shared-core)",
                    "source": null,
                    "manifest_path": "/work/shared-core/Cargo.toml",
                    "dependencies": [],
                    "targets": [{ "kind": ["lib"] }]
                }
            ],
            "workspace_members": ["app-service 0.1.0 (path+file:///work/app-service)"],
            "workspace_root": "/work/app-service",
            "resolve": {
                "nodes": [
                    {
                        "id": "app-service 0.1.0 (path+file:///work/app-service)",
                        "dependencies": [],
                        "deps": [{
                            "name": "my_core_alias",
                            "pkg": "shared-core 0.1.0 (path+file:///work/shared-core)",
                            "dep_kinds": [{ "kind": null, "target": null }]
                        }],
                        "features": []
                    },
                    {
                        "id": "shared-core 0.1.0 (path+file:///work/shared-core)",
                        "dependencies": [],
                        "deps": [],
                        "features": []
                    }
                ]
            }
        })
        .to_string();

        let unit_graph = UnitGraph::from_cargo_metadata_json(
            &[
                ("shared-core", &meta_core),
                ("app-service", &meta_app_renamed),
            ],
            &repo_roots,
        )
        .expect("graph");
        let bundles = plan_shared_lib_bundles(&report, &sources, &unit_graph);
        assert_eq!(bundles.len(), 1);
        assert!(matches!(
            bundles[0].placement,
            UnitPlacementRecommendation::ExtractToExistingUnit { .. }
        ));

        let plan = build_extract_dag(
            &report,
            &sources,
            &unit_graph,
            &bundles,
            &repo_roots,
            &ExtractDagConfig::default(),
        );
        let app_patch = plan.bundles[0]
            .consumers
            .iter()
            .find(|c| c.repo == "app-service")
            .expect("app-service");
        assert_eq!(app_patch.delegated_sites.len(), 1);
        assert_eq!(
            app_patch.delegated_sites[0].delegation_call,
            "::my_core_alias::checksum_words(nums, seed)"
        );

        // Verify that an existing dep edge with ambiguous `extern_crate_name`s fails closed.
        let meta_app_ambiguous = serde_json::json!({
            "packages": [
                {
                    "name": "app-service",
                    "version": "0.1.0",
                    "id": "app-service 0.1.0 (path+file:///work/app-service)",
                    "source": null,
                    "manifest_path": "/work/app-service/Cargo.toml",
                    "dependencies": [
                        {
                            "name": "shared-core",
                            "req": "*",
                            "kind": null,
                            "target": null,
                            "rename": "alias-one"
                        },
                        {
                            "name": "shared-core",
                            "req": "*",
                            "kind": null,
                            "target": null,
                            "rename": "alias-two"
                        }
                    ],
                    "targets": [{ "kind": ["lib"] }]
                },
                {
                    "name": "shared-core",
                    "version": "0.1.0",
                    "id": "shared-core 0.1.0 (path+file:///work/shared-core)",
                    "source": null,
                    "manifest_path": "/work/shared-core/Cargo.toml",
                    "dependencies": [],
                    "targets": [{ "kind": ["lib"] }]
                }
            ],
            "workspace_members": ["app-service 0.1.0 (path+file:///work/app-service)"],
            "workspace_root": "/work/app-service",
            "resolve": {
                "nodes": [
                    {
                        "id": "app-service 0.1.0 (path+file:///work/app-service)",
                        "dependencies": [],
                        "deps": [
                            {
                                "name": "alias_one",
                                "pkg": "shared-core 0.1.0 (path+file:///work/shared-core)",
                                "dep_kinds": [{ "kind": null, "target": null }]
                            },
                            {
                                "name": "alias_two",
                                "pkg": "shared-core 0.1.0 (path+file:///work/shared-core)",
                                "dep_kinds": [{ "kind": null, "target": null }]
                            }
                        ],
                        "features": []
                    },
                    {
                        "id": "shared-core 0.1.0 (path+file:///work/shared-core)",
                        "dependencies": [],
                        "deps": [],
                        "features": []
                    }
                ]
            }
        })
        .to_string();
        let ambiguous_graph = UnitGraph::from_cargo_metadata_json(
            &[
                ("shared-core", &meta_core),
                ("app-service", &meta_app_ambiguous),
            ],
            &repo_roots,
        )
        .expect("ambiguous graph");
        let plan_ambiguous = build_extract_dag(
            &report,
            &sources,
            &ambiguous_graph,
            &bundles,
            &repo_roots,
            &ExtractDagConfig::default(),
        );
        let app_ambiguous = plan_ambiguous.bundles[0]
            .consumers
            .iter()
            .find(|c| c.repo == "app-service")
            .expect("app-service");
        assert!(app_ambiguous.delegated_sites.is_empty());
        assert!(
            app_ambiguous
                .manual_sites
                .iter()
                .any(|m| m.contains("ambiguous `extern_crate_name`")),
            "expected ambiguous extern_crate_name diagnostic: {:?}",
            app_ambiguous.manual_sites
        );

        // Verify that an existing dep edge with missing `extern_crate_name` fails closed.
        let unit2nix_plan = serde_json::json!({
            "version": 2,
            "workspaceMembers": {
                "shared-core": "shared-core-0.1.0",
                "app-service": "app-service-0.1.0"
            },
            "crates": {
                "shared-core-0.1.0": {
                    "crateName": "shared-core",
                    "version": "0.1.0",
                    "edition": "2024",
                    "manifestPath": "crates/shared-core/Cargo.toml",
                    "libName": "shared_core",
                    "procMacro": false,
                    "testOnly": false,
                    "features": [],
                    "dependencies": []
                },
                "app-service-0.1.0": {
                    "crateName": "app-service",
                    "version": "0.1.0",
                    "edition": "2024",
                    "manifestPath": "crates/app-service/Cargo.toml",
                    "libName": "app_service",
                    "procMacro": false,
                    "testOnly": false,
                    "features": [],
                    "dependencies": [
                        {
                            "packageId": "shared-core-0.1.0",
                            "externCrateName": ""
                        }
                    ]
                }
            }
        })
        .to_string();
        let u2n_graph = UnitGraph::from_unit2nix_build_plan_json(&[("ws", &unit2nix_plan)])
            .expect("unit2nix graph");
        let u2n_consumer = UnitId {
            repo: "ws".to_owned(),
            unit: "app-service".to_owned(),
        };
        let u2n_target = UnitId {
            repo: "ws".to_owned(),
            unit: "shared-core".to_owned(),
        };
        let err = resolve_consumer_target_ident(&u2n_consumer, &u2n_target, false, &u2n_graph)
            .expect_err("missing extern_crate_name must fail closed");
        assert!(
            err.contains("missing or invalid `extern_crate_name`"),
            "unexpected error: {err}"
        );
    }

    #[test]
    fn render_shared_cargo_toml_fallback_preserves_dependency_features() {
        let deps = vec![
            ResolvedExternalDep {
                name: "bad/key".to_owned(),
                version_req: "0.2".to_owned(),
            },
            ResolvedExternalDep {
                name: "serde".to_owned(),
                version_req: "1.0".to_owned(),
            },
        ];
        let mut dep_features = BTreeMap::new();
        dep_features.insert(
            "bad/key".to_owned(),
            BTreeSet::from(["alloc".to_owned(), "std".to_owned()]),
        );
        dep_features.insert("serde".to_owned(), BTreeSet::from(["rc".to_owned()]));

        let rendered =
            render_shared_cargo_toml("shared-lib", "2024", &deps, &dep_features, false, true);
        let parsed: toml::Table =
            toml::from_str(&rendered).expect("fallback Cargo.toml must be valid TOML");
        let deps_tbl = parsed["dependencies"].as_table().expect("dependencies");

        let serde_tbl = deps_tbl["serde"].as_table().expect("serde table");
        assert_eq!(serde_tbl["version"].as_str(), Some("1.0"));
        let serde_feats: BTreeSet<&str> = serde_tbl["features"]
            .as_array()
            .expect("serde features")
            .iter()
            .filter_map(toml::Value::as_str)
            .collect();
        assert_eq!(serde_feats, BTreeSet::from(["derive", "rc"]));

        let bad_tbl = deps_tbl["bad/key"].as_table().expect("bad/key table");
        assert_eq!(bad_tbl["version"].as_str(), Some("0.2"));
        let bad_feats: BTreeSet<&str> = bad_tbl["features"]
            .as_array()
            .expect("bad/key features")
            .iter()
            .filter_map(toml::Value::as_str)
            .collect();
        assert_eq!(bad_feats, BTreeSet::from(["alloc", "std"]));
    }

    #[test]
    fn co_extracts_inherent_impl_and_pure_module_consts_for_bundle_type() {
        let src = r#"
const TOKEN_RUN_MIN_BYTES: usize = 20;
const WORD_RUN_MEAN_BYTES: usize = 3;

struct RunShape {
    length_bytes: usize,
    uppercase_bytes: usize,
    lowercase_bytes: usize,
    digit_bytes: usize,
    lowercase_runs: usize,
    is_after_lowercase: bool,
}

impl RunShape {
    const fn new() -> Self {
        Self {
            length_bytes: 0,
            uppercase_bytes: 0,
            lowercase_bytes: 0,
            digit_bytes: 0,
            lowercase_runs: 0,
            is_after_lowercase: false,
        }
    }

    fn push(&mut self, byte: u8) -> bool {
        let is_lowercase = byte.is_ascii_lowercase();
        if is_lowercase && !self.is_after_lowercase {
            self.lowercase_runs = self.lowercase_runs.saturating_add(1);
        }
        self.is_after_lowercase = is_lowercase;
        self.length_bytes = self.length_bytes.saturating_add(1);
        if byte.is_ascii_uppercase() {
            self.uppercase_bytes = self.uppercase_bytes.saturating_add(1);
            true
        } else if is_lowercase {
            self.lowercase_bytes = self.lowercase_bytes.saturating_add(1);
            true
        } else if byte.is_ascii_digit() {
            self.digit_bytes = self.digit_bytes.saturating_add(1);
            true
        } else {
            false
        }
    }

    fn is_token_shaped(&self) -> bool {
        let has_mixed_classes =
            self.uppercase_bytes > 0 && self.lowercase_bytes > 0 && self.digit_bytes > 0;
        let is_word_free =
            self.lowercase_bytes < self.lowercase_runs.saturating_mul(WORD_RUN_MEAN_BYTES);
        self.length_bytes >= TOKEN_RUN_MIN_BYTES && has_mixed_classes && is_word_free
    }
}

pub fn has_token_shaped_run(component: &str) -> bool {
    component.split('.').any(|piece| {
        let mut shape = RunShape::new();
        let is_alphanumeric = piece
            .bytes()
            .filter(|byte| !matches!(byte, b'-' | b'_'))
            .all(|byte| shape.push(byte));
        is_alphanumeric && shape.is_token_shaped()
    })
}
"#;
        let plan = build_two_repo_plan(src, src);
        assert_eq!(plan.bundles.len(), 1);
        let b = &plan.bundles[0];
        assert!(
            b.extracted_functions
                .iter()
                .any(|f| f == "has_token_shaped_run"),
            "expected has_token_shaped_run to extract: {:?}",
            b.extracted_functions
        );
        let lib_dir = b.lib_dir.as_ref().expect("lib_dir");
        let lib_rs = plan
            .files
            .get(&format!("{lib_dir}/src/lib.rs"))
            .expect("lib.rs");
        syn::parse_file(lib_rs).expect("synthesized lib.rs must parse");
        assert!(
            lib_rs.contains("const TOKEN_RUN_MIN_BYTES: usize = 20;"),
            "missing const TOKEN_RUN_MIN_BYTES:\n{lib_rs}"
        );
        assert!(
            lib_rs.contains("const WORD_RUN_MEAN_BYTES: usize = 3;"),
            "missing const WORD_RUN_MEAN_BYTES:\n{lib_rs}"
        );
        assert!(
            lib_rs.contains("impl RunShape {"),
            "missing inherent impl RunShape:\n{lib_rs}"
        );
        assert!(
            lib_rs.contains("pub const fn new() -> Self"),
            "missing pub const fn new:\n{lib_rs}"
        );
        assert!(
            lib_rs.contains("pub fn push(&mut self, byte: u8) -> bool"),
            "missing pub fn push:\n{lib_rs}"
        );
        assert!(
            lib_rs.contains("pub fn is_token_shaped(&self) -> bool"),
            "missing pub fn is_token_shaped:\n{lib_rs}"
        );
    }

    #[test]
    fn fails_closed_when_function_calls_unextracted_inherent_assoc_or_method() {
        let src = r#"
mod internal {
    pub fn secret_seed() -> u64 {
        42
    }
}

struct SecretBox {
    value: u64,
}

impl SecretBox {
    fn new() -> Self {
        Self {
            value: crate::internal::secret_seed(),
        }
    }

    fn verify(&self, x: u64) -> bool {
        self.value == x.wrapping_add(crate::internal::secret_seed())
    }
}

pub fn check_secret_box(values: &[u64]) -> bool {
    let bx = SecretBox::new();
    let mut matched = false;
    for &v in values {
        if bx.verify(v) {
            matched = true;
        }
    }
    matched
}
"#;
        let plan = build_two_repo_plan(src, src);
        for b in &plan.bundles {
            assert!(
                !b.extracted_functions
                    .iter()
                    .any(|f| f == "check_secret_box"),
                "function calling unextracted SecretBox::new must fail closed: {:?}",
                b.extracted_functions
            );
        }
    }

    #[test]
    fn consumer_delegation_strips_unused_mut_on_forwarding_parameter() {
        let src = r#"
pub fn append_framed(mut out: String, label: &str, count: usize) -> String {
    for idx in 0..count {
        out.push_str(label);
        if idx > 0 {
            out.push(':');
        }
    }
    out
}
"#;
        let plan = build_two_repo_plan(src, src);
        assert_eq!(plan.bundles.len(), 1);
        let b = &plan.bundles[0];
        let lib_dir = b.lib_dir.as_ref().expect("lib_dir");
        let lib_rs = plan
            .files
            .get(&format!("{lib_dir}/src/lib.rs"))
            .expect("lib.rs");
        assert!(
            lib_rs.contains("pub fn append_framed(mut out: String, label: &str, count: usize)"),
            "shared library must keep `mut out`:\n{lib_rs}"
        );
        for consumer in &b.consumers {
            assert_eq!(consumer.delegated_sites.len(), 1);
            let diff = &consumer.delegated_sites[0].unified_diff;
            assert!(
                diff.contains("-pub fn append_framed(mut out: String")
                    && diff.contains("+pub fn append_framed(out: String"),
                "consumer delegation diff must strip unused `mut` on `out`:\n{diff}"
            );
        }
    }

    #[test]
    fn pure_core_bundle_emits_no_std_forbid_unsafe_and_boundary_test_while_std_bundle_does_not() {
        // Pure core-only crate (zero alloc, zero std, zero external deps).
        let core_src = r#"
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChecksumState {
    pub acc: u64,
    pub count: usize,
}

pub fn fold_core_bytes(bytes: &[u8], seed: u64) -> ChecksumState {
    let mut acc = seed;
    let mut count = 0usize;
    for &b in bytes {
        acc = acc.wrapping_mul(31).wrapping_add(b as u64);
        count = count.saturating_add(1);
    }
    ChecksumState { acc, count }
}
"#;
        let core_plan = build_two_repo_plan(core_src, core_src);
        assert_eq!(core_plan.bundles.len(), 1);
        let cb = &core_plan.bundles[0];
        assert!(cb.no_std, "pure core bundle should set no_std=true: {cb:?}");
        let core_dir = cb.lib_dir.as_deref().expect("lib_dir");
        let core_lib = core_plan
            .files
            .get(&format!("{core_dir}/src/lib.rs"))
            .expect("lib.rs");
        syn::parse_file(core_lib).expect("core lib.rs parses");
        assert!(core_lib.contains("#![no_std]"), "{core_lib}");
        assert!(core_lib.contains("#![forbid(unsafe_code)]"), "{core_lib}");

        let boundary_rs = core_plan
            .files
            .get(&format!("{core_dir}/tests/boundary.rs"))
            .expect("pure core bundle must emit tests/boundary.rs");
        syn::parse_file(boundary_rs).expect("boundary.rs must parse via syn::parse_file");
        assert!(
            boundary_rs.contains("#![forbid(unsafe_code)]"),
            "{boundary_rs}"
        );
        assert!(
            boundary_rs.contains(&format!("use {} as _;", cb.crate_ident)),
            "{boundary_rs}"
        );
        assert!(
            boundary_rs.contains("fold_core_bytes") && boundary_rs.contains("ChecksumState"),
            "{boundary_rs}"
        );

        let manifest: serde_json::Value =
            serde_json::from_str(core_plan.files.get("manifest.json").expect("manifest.json"))
                .expect("valid manifest.json");
        assert_eq!(manifest["bundles"][0]["no_std"], serde_json::json!(true));

        // Std/alloc bundle (uses String + format!) must NOT set no_std or emit tests/boundary.rs,
        // but MUST still emit `#![forbid(unsafe_code)]`.
        let std_src = r#"
pub fn format_label(prefix: &str, count: usize) -> String {
    let mut out = String::new();
    for idx in 0..count {
        out.push_str(&format!("{prefix}-{idx};"));
    }
    out
}
"#;
        let std_plan = build_two_repo_plan(std_src, std_src);
        assert_eq!(std_plan.bundles.len(), 1);
        let sb = &std_plan.bundles[0];
        assert!(!sb.no_std, "alloc/std bundle must set no_std=false");
        let std_dir = sb.lib_dir.as_deref().expect("lib_dir");
        let std_lib = std_plan
            .files
            .get(&format!("{std_dir}/src/lib.rs"))
            .expect("lib.rs");
        syn::parse_file(std_lib).expect("std lib.rs parses");
        assert!(!std_lib.contains("#![no_std]"), "{std_lib}");
        assert!(std_lib.contains("#![forbid(unsafe_code)]"), "{std_lib}");
        assert!(
            !std_plan
                .files
                .contains_key(&format!("{std_dir}/tests/boundary.rs")),
            "std bundle should not emit no_std boundary.rs"
        );

        // Float std-only method (.sqrt()) must also disqualify no_std.
        let float_src = r#"
pub fn rms_slice(values: &[f64]) -> f64 {
    if values.is_empty() {
        return 0.0;
    }
    let mut sum = 0.0f64;
    for &v in values {
        sum += v * v;
    }
    (sum / values.len() as f64).sqrt()
}
"#;
        let float_plan = build_two_repo_plan(float_src, float_src);
        assert_eq!(float_plan.bundles.len(), 1);
        assert!(
            !float_plan.bundles[0].no_std,
            "std-only float `.sqrt()` must disqualify no_std"
        );
    }

    #[test]
    fn widen_exact_version_req_and_leaf_hygiene_warnings_for_exact_pins_and_error_enums() {
        assert_eq!(widen_exact_version_req("=1.8.6"), ("1.8".to_owned(), true));
        assert_eq!(
            widen_exact_version_req("=0.12.3"),
            ("0.12".to_owned(), true)
        );
        assert_eq!(
            widen_exact_version_req("=0.0.5"),
            ("=0.0.5".to_owned(), false)
        );
        assert_eq!(
            widen_exact_version_req("= 2.14.0"),
            ("2.14".to_owned(), true)
        );
        assert_eq!(widen_exact_version_req("1.8"), ("1.8".to_owned(), false));
        assert_eq!(
            widen_exact_version_req("^0.12.3"),
            ("^0.12.3".to_owned(), false)
        );
        assert_eq!(
            widen_exact_version_req(">=1.0, <2.0"),
            (">=1.0, <2.0".to_owned(), false)
        );
        assert_eq!(
            widen_exact_version_req("=1.0.0-alpha.1"),
            ("=1.0.0-alpha.1".to_owned(), false)
        );

        let src = r#"
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ParseError {
    Empty,
    InvalidByte(u8),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub enum CheckedError {
    Empty,
    InvalidByte(u8),
}

pub fn validate_frame(bytes: &[u8]) -> Result<CheckedError, ParseError> {
    if bytes.is_empty() {
        return Err(ParseError::Empty);
    }
    for &b in bytes {
        if b == 0 {
            return Err(ParseError::InvalidByte(b));
        }
    }
    Ok(CheckedError::Empty)
}
"#;
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            min_type_repos: 2,
            cross_repo: CrossRepoPolicy::CrossRepoOnly,
            ..Default::default()
        });
        analyzer.ingest_source("repo-a", "src/lib.rs", src);
        analyzer.ingest_source("repo-b", "src/lib.rs", src);
        let report = analyzer.finish();

        let sources = BTreeMap::from([
            (
                ("repo-a".to_owned(), "src/lib.rs".to_owned()),
                src.to_owned(),
            ),
            (
                ("repo-b".to_owned(), "src/lib.rs".to_owned()),
                src.to_owned(),
            ),
        ]);
        let repo_roots = BTreeMap::from([
            ("repo-a".to_owned(), "/work/repo-a".to_owned()),
            ("repo-b".to_owned(), "/work/repo-b".to_owned()),
        ]);
        // Supply exact patch pin `=1.0.219` in Cargo metadata.
        let meta_a = cargo_metadata_single_crate(
            "repo-a",
            "alpha",
            "/work/repo-a",
            &[("serde", "=1.0.219")],
            None,
        );
        let meta_b = cargo_metadata_single_crate(
            "repo-b",
            "beta",
            "/work/repo-b",
            &[("serde", "=1.0.219")],
            None,
        );
        let unit_graph = UnitGraph::from_cargo_metadata_json(
            &[("repo-a", &meta_a), ("repo-b", &meta_b)],
            &repo_roots,
        )
        .expect("unit graph");
        let mut bundles = plan_shared_lib_bundles(&report, &sources, &unit_graph);
        assert_eq!(bundles.len(), 1);
        // Supply exact patch pins on `minimal_external_deps` (both `=1.X.Y` and `=0.Y.Z`)
        // to verify widening and `exact-version-pin-widened` diagnostics end-to-end.
        bundles[0].minimal_external_deps = vec![
            ResolvedExternalDep {
                name: "serde".to_owned(),
                version_req: "=1.0.219".to_owned(),
            },
            ResolvedExternalDep {
                name: "blake3".to_owned(),
                version_req: "=0.12.3".to_owned(),
            },
        ];

        let plan = build_extract_dag(
            &report,
            &sources,
            &unit_graph,
            &bundles,
            &repo_roots,
            &ExtractDagConfig::default(),
        );
        let b = &plan.bundles[0];
        let lib_dir = b.lib_dir.as_deref().expect("lib_dir");
        let cargo_toml = plan
            .files
            .get(&format!("{lib_dir}/Cargo.toml"))
            .expect("Cargo.toml");
        assert!(
            !cargo_toml.contains("=1.0.219") && !cargo_toml.contains("=0.12.3"),
            "exact patch pins must never be emitted in Cargo.toml:\n{cargo_toml}"
        );
        assert!(
            cargo_toml.contains("version = \"1.0\"") || cargo_toml.contains("serde = \"1.0\""),
            "expected widened serde version 1.0:\n{cargo_toml}"
        );
        assert!(
            cargo_toml.contains("blake3 = \"0.12\""),
            "expected widened blake3 version 0.12:\n{cargo_toml}"
        );

        assert!(
            b.hygiene_warnings
                .iter()
                .any(|w| w.code == "exact-version-pin-widened" && w.target.contains("serde")),
            "expected exact-version-pin-widened warning for serde: {:?}",
            b.hygiene_warnings
        );
        assert!(
            b.hygiene_warnings
                .iter()
                .any(|w| w.code == "exact-version-pin-widened" && w.target.contains("blake3")),
            "expected exact-version-pin-widened warning for blake3: {:?}",
            b.hygiene_warnings
        );
        assert!(
            b.hygiene_warnings.iter().any(
                |w| w.code == "missing-non-exhaustive-error" && w.target.contains("ParseError")
            ),
            "expected missing-non-exhaustive-error warning for ParseError: {:?}",
            b.hygiene_warnings
        );
        assert!(
            !b.hygiene_warnings
                .iter()
                .any(|w| w.code == "missing-non-exhaustive-error"
                    && w.target.contains("CheckedError")),
            "#[non_exhaustive] CheckedError must not warn: {:?}",
            b.hygiene_warnings
        );

        let manifest: serde_json::Value =
            serde_json::from_str(plan.files.get("manifest.json").expect("manifest.json"))
                .expect("valid manifest.json");
        let root_warnings = manifest["hygiene_warnings"]
            .as_array()
            .expect("manifest.json root hygiene_warnings");
        assert!(root_warnings.len() >= 2, "{root_warnings:?}");
    }

    #[test]
    fn executable_extract_plan_ncl_has_kiln_claim_409_deferral_trap_worktree_and_apply_edits() {
        let src = r#"
pub fn compute_tag(bytes: &[u8], init: u64) -> u64 {
    let mut acc = init;
    for &b in bytes {
        acc = acc.wrapping_mul(131).wrapping_add(b as u64);
    }
    acc
}
"#;
        let plan = build_two_repo_plan(src, src);
        let ncl = plan
            .files
            .get("extract-plan.ncl")
            .expect("extract-plan.ncl");

        for env_key in [
            "VEIN_BIN",
            "KILN_FLEET_BIN",
            "WORKTREE_GC_BIN",
            "FLEET_ROOT",
            "VEIN_DAG_DIR",
            "VEIN_APPLY_MODE",
            "VEIN_VERIFY_CMD",
            "VEIN_COMMIT_HOOK",
        ] {
            assert!(
                ncl.contains(&format!("key = \"{env_key}\"")),
                "missing env var `{env_key}` in extract-plan.ncl:\n{ncl}"
            );
        }
        assert!(ncl.contains("key = \"VEIN_APPLY_MODE\", value = \"dry-run\""));
        assert!(ncl.contains("\"$KILN_FLEET_BIN\" claim --scope "));
        assert!(ncl.contains("DEFERRED_CLAIM_CONFLICT"));
        assert!(ncl.contains("trap 'cleanup; exit 130' INT"));
        assert!(ncl.contains("trap 'cleanup; exit 143' TERM"));
        assert!(ncl.contains("trap cleanup EXIT"));
        assert!(ncl.contains("\"$KILN_FLEET_BIN\" release --session \"$CLAIM_SESSION\""));
        assert!(ncl.contains("\"$WORKTREE_GC_BIN\" new \"$WT_SLUG\" --root \"$REPO_DIR\""));
        assert!(ncl.contains(
            "\"$VEIN_BIN\" --apply-edits \"$EDITS_JSON\" --verify-auto \"$WORKTREE_DIR\""
        ));
        assert!(!ncl.contains("{{"));
        assert!(!ncl.contains("}}"));
        assert!(ncl.ends_with(") | Workflow\n"));
    }

    #[test]
    fn widen_exact_version_req_preserves_zero_zero_z_semver() {
        assert_eq!(
            widen_exact_version_req("=0.0.5"),
            ("=0.0.5".to_owned(), false)
        );
        assert_eq!(
            widen_exact_version_req("=0.0.0"),
            ("=0.0.0".to_owned(), false)
        );
        assert_eq!(
            widen_exact_version_req("= 0.0.12"),
            ("= 0.0.12".to_owned(), false)
        );
        assert_eq!(widen_exact_version_req("=0.1.0"), ("0.1".to_owned(), true));

        let src = r#"
pub fn compute_crc(bytes: &[u8], seed: u32) -> u32 {
    let mut acc = seed;
    for &b in bytes {
        acc = acc.wrapping_mul(33).wrapping_add(b as u32);
    }
    acc
}
"#;
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::CrossRepoOnly,
            ..Default::default()
        });
        analyzer.ingest_source("repo-a", "src/lib.rs", src);
        analyzer.ingest_source("repo-b", "src/lib.rs", src);
        let report = analyzer.finish();
        let sources = BTreeMap::from([
            (
                ("repo-a".to_owned(), "src/lib.rs".to_owned()),
                src.to_owned(),
            ),
            (
                ("repo-b".to_owned(), "src/lib.rs".to_owned()),
                src.to_owned(),
            ),
        ]);
        let repo_roots = BTreeMap::from([
            ("repo-a".to_owned(), "/work/repo-a".to_owned()),
            ("repo-b".to_owned(), "/work/repo-b".to_owned()),
        ]);
        let meta_a = cargo_metadata_single_crate("repo-a", "alpha", "/work/repo-a", &[], None);
        let meta_b = cargo_metadata_single_crate("repo-b", "beta", "/work/repo-b", &[], None);
        let unit_graph = UnitGraph::from_cargo_metadata_json(
            &[("repo-a", &meta_a), ("repo-b", &meta_b)],
            &repo_roots,
        )
        .expect("unit graph");
        let mut bundles = plan_shared_lib_bundles(&report, &sources, &unit_graph);
        assert_eq!(bundles.len(), 1);
        bundles[0].minimal_external_deps = vec![ResolvedExternalDep {
            name: "tiny-proto".to_owned(),
            version_req: "=0.0.5".to_owned(),
        }];

        let plan = build_extract_dag(
            &report,
            &sources,
            &unit_graph,
            &bundles,
            &repo_roots,
            &ExtractDagConfig::default(),
        );
        let b = &plan.bundles[0];
        let lib_dir = b.lib_dir.as_deref().expect("lib_dir");
        let cargo_toml = plan
            .files
            .get(&format!("{lib_dir}/Cargo.toml"))
            .expect("Cargo.toml");
        assert!(
            cargo_toml.contains("tiny-proto = \"=0.0.5\""),
            "=0.0.5 must be preserved verbatim in Cargo.toml:\n{cargo_toml}"
        );
        assert!(
            !b.hygiene_warnings
                .iter()
                .any(|w| w.code == "exact-version-pin-widened" && w.target.contains("tiny-proto")),
            "=0.0.5 must not emit exact-version-pin-widened: {:?}",
            b.hygiene_warnings
        );
    }

    #[test]
    fn core_only_ast_checker_rejects_trait_bounds_raw_macros_and_std_alloc_methods() {
        let check_src = |src: &str| -> bool {
            let parsed = syn::parse_file(src).expect("valid Rust snippet");
            let mut checker = CoreOnlyAstChecker { is_core_only: true };
            checker.visit_file(&parsed);
            checker.is_core_only
        };

        // Trait bounds and trait impls referencing non-core / std / alloc traits.
        assert!(
            !check_src("pub fn f<T: ToString>(x: &T) -> usize { core::mem::size_of_val(x) }"),
            "<T: ToString> must fail core-only check"
        );
        assert!(
            !check_src("pub fn f<T: ToOwned>(x: &T) -> usize { core::mem::size_of_val(x) }"),
            "<T: ToOwned> must fail core-only check"
        );
        assert!(
            !check_src(
                "pub fn f<T: std::fmt::Display>(x: &T) -> usize { core::mem::size_of_val(x) }"
            ),
            "<T: std::fmt::Display> must fail core-only check"
        );
        assert!(
            !check_src("pub fn f(_r: &mut dyn std::io::Read) {}"),
            "dyn std::io::Read must fail core-only check"
        );
        assert!(
            !check_src(
                "pub struct S; impl std::fmt::Display for S { fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { Ok(()) } }"
            ),
            "impl std::fmt::Display must fail core-only check"
        );
        assert!(
            check_src(
                "pub fn f<T: core::fmt::Display>(x: &T) -> usize { core::mem::size_of_val(x) }"
            ),
            "<T: core::fmt::Display> must remain core-only"
        );

        // Macros: parsed (assert_eq!/assert!) AND raw TokenStream fallback (stringify!/concat!).
        assert!(
            !check_src("pub fn f(x: u32) { assert_eq!(x.to_string(), \"1\"); }"),
            "assert_eq!(x.to_string(), \"1\") must fail core-only check"
        );
        assert!(
            !check_src("pub fn f() { assert!(std::env::consts::OS == \"linux\"); }"),
            "assert!(std::env::...) must fail core-only check"
        );
        assert!(
            !check_src("pub fn f() -> &'static str { concat!(std::env::consts::OS) }"),
            "raw macro referencing std must fail core-only check"
        );
        assert!(
            !check_src("pub fn f() -> &'static str { stringify!(x.to_string()) }"),
            "raw macro referencing .to_string must fail core-only check"
        );
        assert!(
            !check_src("pub fn f() -> &'static str { stringify!(x.rem_euclid(2.0)) }"),
            "raw macro referencing .rem_euclid must fail core-only check"
        );
        assert!(
            !check_src("pub fn f() -> &'static str { concat!(env!(\"HOME\")) }"),
            "raw macro invoking non-core nested macro env! must fail core-only check"
        );
        assert!(
            check_src("pub fn f(a: u32, b: u32) { assert_eq!(a, b); }"),
            "pure core assert_eq!(a, b) must remain core-only"
        );

        // Newly added std-only float & alloc-only slice/str methods.
        assert!(
            !check_src("pub fn f(x: f64) -> f64 { x.rem_euclid(2.0) }"),
            "f64::rem_euclid must fail core-only check"
        );
        assert!(
            !check_src("pub fn f(x: f64) -> f64 { x.div_euclid(2.0) }"),
            "f64::div_euclid must fail core-only check"
        );
        assert!(
            !check_src("pub fn f(s: &str) { let _ = s.into_boxed_str(); }"),
            "into_boxed_str must fail core-only check"
        );
        assert!(
            !check_src("pub fn f(xs: &[u8]) { let _ = xs.into_boxed_slice(); }"),
            "into_boxed_slice must fail core-only check"
        );
        assert!(
            !check_src("pub fn f(xs: &[u8]) { let _ = xs.into_vec(); }"),
            "into_vec must fail core-only check"
        );

        // End-to-end build_two_repo_plan regression checks for all 3 required patterns.
        let trait_bound_src = r#"
pub fn measure_displayable<T: ToString>(items: &[T]) -> usize {
    let mut total = 0usize;
    for item in items {
        total = total.saturating_add(core::mem::size_of_val(item));
    }
    total
}
"#;
        let trait_plan = build_two_repo_plan(trait_bound_src, trait_bound_src);
        assert_eq!(trait_plan.bundles.len(), 1);
        assert!(
            !trait_plan.bundles[0].no_std,
            "<T: ToString> bundle must not emit #![no_std]"
        );

        let assert_to_string_src = r#"
pub fn check_code(x: u32, limit: u32) -> u32 {
    if x == 1 {
        assert_eq!(x.to_string(), "1");
    }
    if x > limit {
        limit
    } else {
        x.wrapping_add(1)
    }
}
"#;
        let assert_plan = build_two_repo_plan(assert_to_string_src, assert_to_string_src);
        assert_eq!(assert_plan.bundles.len(), 1);
        assert!(
            !assert_plan.bundles[0].no_std,
            "assert_eq!(x.to_string(), \"1\") bundle must not emit #![no_std]"
        );

        let rem_euclid_src = r#"
pub fn wrap_angle(values: &[f64], period: f64) -> f64 {
    let mut acc = 0.0f64;
    for &v in values {
        acc += v.rem_euclid(period);
    }
    acc.rem_euclid(2.0)
}
"#;
        let rem_plan = build_two_repo_plan(rem_euclid_src, rem_euclid_src);
        assert_eq!(rem_plan.bundles.len(), 1);
        assert!(
            !rem_plan.bundles[0].no_std,
            "f64::rem_euclid bundle must not emit #![no_std]"
        );
    }

    #[test]
    fn extract_plan_ncl_shell_quoting_unique_session_posix_traps_and_worktree_hygiene() {
        let src = r#"
pub fn compute_digest(bytes: &[u8], init: u64) -> u64 {
    let mut acc = init;
    for &b in bytes {
        acc = acc.wrapping_mul(131).wrapping_add(b as u64);
    }
    acc
}
"#;
        let plan = build_two_repo_plan(src, src);
        let slug = &plan.bundles[0].slug;
        let ncl = plan
            .files
            .get("extract-plan.ncl")
            .expect("extract-plan.ncl");

        // Extract every multiline Nickel shell command block `m%+" ... "%+`.
        let mut scripts = Vec::new();
        let mut rest = ncl.as_str();
        while let Some(pos) = rest.find("m%") {
            let after_m = &rest[pos + 1..];
            let percents = after_m.bytes().take_while(|b| *b == b'%').count();
            if percents > 0 && after_m[percents..].starts_with("\"\n") {
                let body_start = percents + 2;
                let close = format!("\"{}", "%".repeat(percents));
                let end = after_m[body_start..]
                    .find(&close)
                    .expect("unterminated Nickel multiline string");
                scripts.push(&after_m[body_start..body_start + end]);
                rest = &after_m[body_start + end + close.len()..];
            } else {
                rest = &rest[pos + 2..];
            }
        }
        assert!(
            scripts.len() >= 3,
            "expected build-test + 2 consumer scripts, got {}",
            scripts.len()
        );

        // No generated shell line may embed single quotes inside double quotes.
        for script in &scripts {
            for line in script.lines() {
                let mut in_double = false;
                let mut in_single = false;
                let mut escaped = false;
                for ch in line.chars() {
                    if escaped {
                        escaped = false;
                        continue;
                    }
                    if ch == '\\' && in_double {
                        escaped = true;
                        continue;
                    }
                    if ch == '\'' && in_double {
                        panic!("single quote embedded inside double quotes in shell line: {line}");
                    }
                    if ch == '"' && !in_single {
                        in_double = !in_double;
                    } else if ch == '\'' && !in_double {
                        in_single = !in_single;
                    }
                }
            }
        }

        // Build-test node sets CARGO_TARGET_DIR without embedded single quotes.
        let expected_target_dir = format!(
            "export CARGO_TARGET_DIR=\"${{CARGO_TARGET_DIR:-$HOME/.cache/vein-extract-target-{slug}}}\""
        );
        assert!(
            ncl.contains(&expected_target_dir),
            "expected `{expected_target_dir}` in extract-plan.ncl:\n{ncl}"
        );

        // Consumer nodes use POSIX `if [ -z "${ENV_KEY:-}" ]` fallback instead of `REPO_DIR="${ENV:-'...'}"`.
        assert!(
            ncl.contains("if [ -z \"${VEIN_REPO_REPO_A:-}\" ]; then")
                && ncl.contains("REPO_DIR='/work/repo-a'")
                && ncl.contains("REPO_DIR=\"$VEIN_REPO_REPO_A\""),
            "expected POSIX REPO_DIR fallback for repo-a:\n{ncl}"
        );
        assert!(
            !ncl.contains("REPO_DIR=\"${"),
            "must never interpolate single-quoted default inside double quotes:\n{ncl}"
        );

        // Every consumer node derives a unique per-node CLAIM_SESSION and never shares SWARM_SESSION.
        let sessions: Vec<&str> = scripts
            .iter()
            .flat_map(|s| s.lines())
            .map(str::trim)
            .filter(|l| l.starts_with("CLAIM_SESSION="))
            .collect();
        assert_eq!(
            sessions.len(),
            2,
            "expected 2 consumer CLAIM_SESSION lines: {sessions:?}"
        );
        assert_ne!(
            sessions[0], sessions[1],
            "concurrent consumer nodes must have distinct CLAIM_SESSION templates: {sessions:?}"
        );
        assert!(
            !ncl.contains("SWARM_SESSION"),
            "consumer nodes must never share SWARM_SESSION across concurrent DAG nodes:\n{ncl}"
        );

        // POSIX signal traps + idempotent CLAIM_HELD reset + APPLIED_KEEP_WT guard.
        assert!(ncl.contains("trap 'cleanup; exit 130' INT"));
        assert!(ncl.contains("trap 'cleanup; exit 143' TERM"));
        assert!(ncl.contains("trap cleanup EXIT"));
        assert!(!ncl.contains("trap cleanup EXIT INT TERM"));
        assert!(ncl.contains("APPLIED_KEEP_WT=0"));
        assert!(ncl.contains("APPLIED_KEEP_WT=1"));
        assert!(ncl.contains("if [ \"$APPLIED_KEEP_WT\" -eq 0 ] && [ -n \"$WORKTREE_DIR\" ]"));
        assert!(
            ncl.matches("CLAIM_HELD=0").count() >= 4,
            "expected CLAIM_HELD=0 initialization and idempotent reset in each consumer cleanup"
        );

        // P2 worktree hygiene: `--root "$REPO_DIR"` and no global `scan --apply` inside cleanup.
        assert!(ncl.contains("\"$WORKTREE_GC_BIN\" new \"$WT_SLUG\" --root \"$REPO_DIR\""));
        assert!(
            !ncl.contains("scan --apply"),
            "per-node cleanup must never run global worktree `scan --apply`:\n{ncl}"
        );
    }
}
