//! Pure, zero-I/O fleet leaf-crate index for live duplicate-prevention gates.
//!
//! [`FleetLeafIndex`] indexes public, non-test functions, inherent methods, and
//! structural type shapes exported by owned leaf crates (such as
//! `content-identity-core` or `secret-screen-core`). Once built or loaded from
//! JSON bytes, it supports fast O(log N) exact/literal AST hash lookup and
//! inverted-shingle near-clone lookup without re-scanning leaf crate sources.
//!
//! All operations are pure and deterministic: index construction, serialization,
//! and querying depend only on the *set* of inputs, never on input ordering or
//! ambient I/O.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use quote::ToTokens;
use syn::visit::Visit;

use crate::cluster::type_kind_rank;
use crate::effect_index::{FnEffectSummary, compute_transitive_effects, extract_syn_file_effects};
use crate::index::{AnalysisConfig, ExactMatchKind, TestPolicy};
use crate::intern::compute_shingles_tokens;
use crate::lang::SourceLanguage;
use crate::normalize::{
    ExtractedUnit, FileExtraction, TypeDeclKind, UnitKind, Visibility, extract_syn_file,
    hash_tokens,
};
use crate::scope::{ItemPathContext, ItemPathHost, compact_tokens, has_test_attr};
use crate::types::TypeShape;
use crate::vein_shared::kind_strength;

/// Current [`FleetLeafIndex`] JSON schema version.
pub const FLEET_INDEX_SCHEMA_VERSION: u32 = 1;

/// Minimum normalized token count floor used for leaf-crate free functions so tiny
/// 3-line public helpers (such as `hex_nibble` or `is_blake3_hex`) are always
/// indexed and detected even under default `AnalysisConfig` thresholds.
pub const DEFAULT_MIN_LEAF_FN_TOKENS: usize = 8;

/// Minimum normalized token count floor used for leaf-crate inherent methods so
/// trivial 1-line `&self` newtype accessors (such as `fn as_str(&self) -> &str`)
/// do not produce false positives across unrelated newtypes while substantial
/// methods (such as `SuffixRequirement::is_met`) remain indexed.
pub const DEFAULT_MIN_LEAF_METHOD_TOKENS: usize = 20;

/// Minimum normalized token count required for near-clone (non-exact) matches
/// against the fleet index so short signatures alone never trigger noise.
const MIN_NEAR_CLONE_TOKENS: usize = 20;

/// Minimum Jaccard similarity required for near-clone matches when either unit
/// is smaller than `config.min_fn_tokens`.
const SMALL_UNIT_MIN_NEAR_JACCARD: f64 = 0.50;

fn default_shingle_width() -> usize {
    AnalysisConfig::default().shingle_width
}

/// Parsed `[lib]` target metadata from a `Cargo.toml` manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CargoLibTarget {
    /// Normalized Rust crate identifier (`-` replaced with `_`).
    pub crate_name: String,
    /// Crate-relative normalized path to the library root file (default `"src/lib.rs"`).
    pub lib_path: String,
    /// Whether `[lib]` was explicitly declared in `Cargo.toml`.
    pub explicit_lib: bool,
}

/// Parse `[lib]` `name` and `path` (plus `[package].autolib`) from a `Cargo.toml` manifest.
///
/// Returns `None` when `manifest_toml` is not valid TOML, when `[lib]` is not a table, or
/// when `[package].autolib = false` without an explicit `[lib]` section.
pub fn parse_lib_target(manifest_toml: &str, package_name: &str) -> Option<CargoLibTarget> {
    let table: toml::Table = manifest_toml.parse().ok()?;
    let default_crate_name = package_name.replace('-', "_");
    if let Some(lib_val) = table.get("lib") {
        let lib_table = lib_val.as_table()?;
        let crate_name = lib_table
            .get("name")
            .and_then(toml::Value::as_str)
            .filter(|s| !s.is_empty())
            .map(|s| s.replace('-', "_"))
            .unwrap_or(default_crate_name);
        let lib_path = lib_table
            .get("path")
            .and_then(toml::Value::as_str)
            .filter(|s| !s.is_empty())
            .map(normalize_rel_path)
            .unwrap_or_else(|| "src/lib.rs".to_owned());
        return Some(CargoLibTarget {
            crate_name,
            lib_path,
            explicit_lib: true,
        });
    }
    let autolib = table
        .get("package")
        .and_then(toml::Value::as_table)
        .and_then(|pkg| pkg.get("autolib"))
        .and_then(toml::Value::as_bool)
        .unwrap_or(true);
    if !autolib {
        return None;
    }
    Some(CargoLibTarget {
        crate_name: default_crate_name,
        lib_path: "src/lib.rs".to_owned(),
        explicit_lib: false,
    })
}

/// Pure in-memory description of one owned leaf crate to index.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LeafCrateInput {
    /// Rust crate identifier (e.g., `"content_identity_core"`).
    pub crate_name: String,
    /// Cargo package name (e.g., `"content-identity-core"`).
    pub package_name: String,
    /// Repository name or slug (e.g., `"content-identity-core"`).
    pub repo: String,
    /// `(relative_path, rust_source)` pairs belonging to this crate.
    pub files: Vec<(String, String)>,
}

/// Summary metadata for one indexed leaf crate.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct FleetCrateSummary {
    pub name: String,
    pub package_name: String,
    pub repo: String,
    pub exported_fn_count: usize,
    pub exported_type_count: usize,
}

/// One indexed public function or method exported by an owned leaf crate.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct FleetLeafEntry {
    pub crate_name: String,
    pub package_name: String,
    pub repo: String,
    pub qualified_path: String,
    pub fn_name: String,
    pub signature: String,
    pub param_count: usize,
    pub source_path: String,
    pub start_line: usize,
    pub end_line: usize,
    pub token_count: usize,
    /// Exact normalized AST BLAKE3 hex (visibility-stripped).
    pub ast_hash: String,
    /// Literal-blind normalized AST BLAKE3 hex (visibility-stripped).
    pub literal_blind_hash: String,
    /// Sorted, deduplicated 64-bit shingles over the visibility-stripped literal-blind tokens.
    pub shingles: Vec<u64>,
    pub unit_kind: UnitKind,
    /// Canonical algorithmic e-graph hash (BLAKE3 hex) when the function lowers to pure `AlgoExpr`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub algo_hash: Option<String>,
    /// Canonical e-graph S-expression IR when the function lowers to pure `AlgoExpr`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub canonical_ir: Option<String>,
    /// Pure Lean-translatable signature key (e.g. `(&str) -> bool`) when applicable.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub signature_key: Option<String>,
    /// Alpha-normalized MIR BLAKE3 hash when enriched from a `compiler-lab --emit-mir-manifest` JSON.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mir_hash: Option<String>,
    /// Compact deterministic MIR signature + op summary when enriched from a MIR manifest.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mir_summary: Option<String>,
    /// Bitmask of direct and transitive effects (`EffectMask` flags; `0` = pure).
    #[serde(default)]
    pub effect_mask: u32,
    /// Shortest deterministic transitive effect witness chain when `effect_mask != 0`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub effect_witness: Option<String>,
}

/// One indexed public structural type exported by an owned leaf crate.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct FleetTypeEntry {
    pub crate_name: String,
    pub package_name: String,
    pub repo: String,
    pub qualified_path: String,
    pub name: String,
    pub kind: TypeDeclKind,
    pub canonical_signature: String,
    pub shape_hash: String,
    pub source_path: String,
    pub line: usize,
}

/// Ranked match between a candidate code unit and an indexed leaf crate helper.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct FleetLeafMatch {
    pub match_kind: ExactMatchKind,
    pub jaccard: f64,
    pub containment: f64,
    pub shared_shingles: usize,
    pub entry: FleetLeafEntry,
}

/// Match between a candidate type shape and an indexed leaf crate type.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct FleetTypeMatch {
    pub entry: FleetTypeEntry,
}

/// Best leaf-crate match for one candidate unit inside a [`FileExtraction`].
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct FleetExtractionMatch {
    pub candidate_symbol: String,
    pub candidate_kind: UnitKind,
    pub candidate_start_line: usize,
    pub candidate_end_line: usize,
    pub best_match: FleetLeafMatch,
}

/// Wire representation used to deserialize [`FleetLeafIndex`] and automatically
/// rebuild its in-memory lookup tables.
#[derive(serde::Deserialize)]
struct FleetLeafIndexWire {
    schema_version: u32,
    #[serde(default = "default_shingle_width")]
    shingle_width: usize,
    crates: Vec<FleetCrateSummary>,
    entries: Vec<FleetLeafEntry>,
    type_entries: Vec<FleetTypeEntry>,
}

/// Pre-computed, serializable index of public helpers and types exported by
/// owned fleet leaf crates.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(from = "FleetLeafIndexWire")]
pub struct FleetLeafIndex {
    pub schema_version: u32,
    #[serde(default = "default_shingle_width")]
    pub shingle_width: usize,
    pub crates: Vec<FleetCrateSummary>,
    pub entries: Vec<FleetLeafEntry>,
    pub type_entries: Vec<FleetTypeEntry>,
    #[serde(skip)]
    exact_index: BTreeMap<(UnitKind, String), Vec<usize>>,
    #[serde(skip)]
    literal_index: BTreeMap<(UnitKind, String), Vec<usize>>,
    #[serde(skip)]
    shingle_index: BTreeMap<u64, Vec<usize>>,
    #[serde(skip)]
    type_shape_index: BTreeMap<(u8, String), Vec<usize>>,
}

impl From<FleetLeafIndexWire> for FleetLeafIndex {
    fn from(wire: FleetLeafIndexWire) -> Self {
        let mut index = Self {
            schema_version: wire.schema_version,
            shingle_width: wire.shingle_width,
            crates: wire.crates,
            entries: wire.entries,
            type_entries: wire.type_entries,
            exact_index: BTreeMap::new(),
            literal_index: BTreeMap::new(),
            shingle_index: BTreeMap::new(),
            type_shape_index: BTreeMap::new(),
        };
        index.rebuild_lookup_tables();
        index
    }
}

impl FleetLeafIndex {
    /// Build a deterministic [`FleetLeafIndex`] from owned leaf crate sources.
    ///
    /// Only publicly reachable, non-test functions, inherent/trait-default methods,
    /// and non-trivial structural types are indexed. Output is independent of input
    /// crate or file ordering.
    pub fn build(inputs: &[LeafCrateInput], config: &AnalysisConfig) -> Self {
        let with_roots: Vec<(&LeafCrateInput, Option<&str>)> =
            inputs.iter().map(|input| (input, None)).collect();
        Self::build_with_lib_paths(&with_roots, config)
    }

    /// Like [`FleetLeafIndex::build`], but allows each crate to specify a custom
    /// crate-relative `[lib].path` (e.g., `Some("src/custom_lib.rs")`). Passing `None`
    /// defaults to Cargo's standard `src/lib.rs` (or top-level `lib.rs`).
    pub fn build_with_lib_paths(
        inputs: &[(&LeafCrateInput, Option<&str>)],
        config: &AnalysisConfig,
    ) -> Self {
        let empty = BTreeMap::new();
        Self::build_with_preindexed_rust(inputs, config, &empty)
    }

    /// Like [`FleetLeafIndex::build_with_lib_paths`], but reuses pre-indexed per-file
    /// Rust summaries keyed by `blake3(source)` hex when present. Any Rust library file
    /// absent from `preindexed` is pre-indexed on demand. Output is bit-for-bit identical
    /// to [`FleetLeafIndex::build_with_lib_paths`].
    pub fn build_with_preindexed_rust(
        inputs: &[(&LeafCrateInput, Option<&str>)],
        config: &AnalysisConfig,
        preindexed: &BTreeMap<String, PreindexedRustFile>,
    ) -> Self {
        let mut sorted_inputs: Vec<(&LeafCrateInput, Option<&str>)> = inputs.to_vec();
        sorted_inputs.sort_by(|(a, a_root), (b, b_root)| {
            (
                a.package_name.as_str(),
                a.crate_name.as_str(),
                a.repo.as_str(),
                *a_root,
            )
                .cmp(&(
                    b.package_name.as_str(),
                    b.crate_name.as_str(),
                    b.repo.as_str(),
                    *b_root,
                ))
        });

        let min_fn_tokens = effective_leaf_min_tokens(config);
        let min_method_tokens = effective_leaf_min_tokens_for_kind(config, UnitKind::Method);
        let shingle_width = config.shingle_width;

        let mut crates = Vec::new();
        let mut entries = Vec::new();
        let mut type_entries = Vec::new();

        for (input, lib_root) in sorted_inputs {
            let (crate_entries, crate_types) = index_single_crate(
                input,
                lib_root,
                min_fn_tokens,
                min_method_tokens,
                shingle_width,
                preindexed,
            );
            crates.push(FleetCrateSummary {
                name: input.crate_name.clone(),
                package_name: input.package_name.clone(),
                repo: input.repo.clone(),
                exported_fn_count: crate_entries.len(),
                exported_type_count: crate_types.len(),
            });
            entries.extend(crate_entries);
            type_entries.extend(crate_types);
        }

        entries.sort_by(entry_sort_order);
        type_entries.sort_by(type_entry_sort_order);

        let mut index = Self {
            schema_version: FLEET_INDEX_SCHEMA_VERSION,
            shingle_width,
            crates,
            entries,
            type_entries,
            exact_index: BTreeMap::new(),
            literal_index: BTreeMap::new(),
            shingle_index: BTreeMap::new(),
            type_shape_index: BTreeMap::new(),
        };
        index.rebuild_lookup_tables();
        index
    }

    /// Rebuild internal O(log N) exact/literal/type hash maps and inverted shingle index.
    pub fn rebuild_lookup_tables(&mut self) {
        self.exact_index.clear();
        self.literal_index.clear();
        self.shingle_index.clear();
        self.type_shape_index.clear();

        for (idx, entry) in self.entries.iter_mut().enumerate() {
            entry.shingles.sort_unstable();
            entry.shingles.dedup();
            if !entry.ast_hash.is_empty() {
                self.exact_index
                    .entry((entry.unit_kind, entry.ast_hash.clone()))
                    .or_default()
                    .push(idx);
            }
            if !entry.literal_blind_hash.is_empty() {
                self.literal_index
                    .entry((entry.unit_kind, entry.literal_blind_hash.clone()))
                    .or_default()
                    .push(idx);
            }
            for &shingle in &entry.shingles {
                self.shingle_index.entry(shingle).or_default().push(idx);
            }
        }

        for (idx, entry) in self.type_entries.iter().enumerate() {
            if !entry.shape_hash.is_empty() {
                self.type_shape_index
                    .entry((type_kind_rank(entry.kind), entry.shape_hash.clone()))
                    .or_default()
                    .push(idx);
            }
        }
    }

    /// Serialize this index to deterministic JSON bytes.
    pub fn to_json_bytes(&self) -> Result<Vec<u8>, String> {
        serde_json::to_vec_pretty(self)
            .map_err(|e| format!("failed to serialize FleetLeafIndex to JSON: {e}"))
    }

    /// Deserialize a [`FleetLeafIndex`] from JSON bytes, validating `schema_version`
    /// and rebuilding in-memory lookup tables.
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, String> {
        let index: Self = serde_json::from_slice(bytes)
            .map_err(|e| format!("failed to parse FleetLeafIndex JSON: {e}"))?;
        if index.schema_version != FLEET_INDEX_SCHEMA_VERSION {
            return Err(format!(
                "unsupported FleetLeafIndex schema_version {} (expected {})",
                index.schema_version, FLEET_INDEX_SCHEMA_VERSION
            ));
        }
        Ok(index)
    }

    /// Query the index for leaf-crate helpers matching one extracted candidate unit.
    ///
    /// Matches from the same crate/repository as `candidate_repo` are excluded.
    /// Results are ranked deterministically (`ExactNormalizedAst`, then
    /// `LiteralParameterized`, then `NearClone`), followed by Jaccard descending,
    /// containment descending, and `qualified_path` ascending.
    pub fn query_unit(
        &self,
        candidate_repo: &str,
        unit: &ExtractedUnit,
        config: &AnalysisConfig,
    ) -> Vec<FleetLeafMatch> {
        let is_template_block = unit.kind == UnitKind::Block
            && (unit.symbol_name.ends_with("#statement")
                || unit.symbol_name.ends_with("#spec")
                || unit.symbol_name.contains("#inv@"));
        if !matches!(unit.kind, UnitKind::Function | UnitKind::Method) && !is_template_block {
            return Vec::new();
        }
        let strict_tokens = strip_leading_visibility_tokens(&unit.strict_tokens);
        let literal_tokens = strip_leading_visibility_tokens(&unit.normalized_tokens);
        let min_tokens = effective_leaf_min_tokens_for_kind(config, unit.kind);
        if literal_tokens.len() < min_tokens {
            return Vec::new();
        }

        let cand_ast_hash = hash_tokens(strict_tokens);
        let cand_literal_hash = hash_tokens(literal_tokens);
        let cand_shingles = compute_shingles_tokens(literal_tokens, self.shingle_width);

        let mut matched_indices: BTreeSet<usize> = BTreeSet::new();
        let mut results: Vec<FleetLeafMatch> = Vec::new();

        // 1. Exact AST matches (no min_shared_shingles floor so tiny helpers match cleanly).
        if let Some(indices) = self.exact_index.get(&(unit.kind, cand_ast_hash)) {
            for &idx in indices {
                let entry = &self.entries[idx];
                if is_same_leaf_crate(
                    candidate_repo,
                    &entry.repo,
                    &entry.package_name,
                    &entry.crate_name,
                ) {
                    continue;
                }
                matched_indices.insert(idx);
                results.push(FleetLeafMatch {
                    match_kind: ExactMatchKind::ExactNormalizedAst,
                    jaccard: 1.0,
                    containment: 1.0,
                    shared_shingles: cand_shingles.len(),
                    entry: entry.clone(),
                });
            }
        }

        // 2. Literal-blind AST matches.
        if let Some(indices) = self.literal_index.get(&(unit.kind, cand_literal_hash)) {
            for &idx in indices {
                if matched_indices.contains(&idx) {
                    continue;
                }
                let entry = &self.entries[idx];
                if is_same_leaf_crate(
                    candidate_repo,
                    &entry.repo,
                    &entry.package_name,
                    &entry.crate_name,
                ) {
                    continue;
                }
                matched_indices.insert(idx);
                results.push(FleetLeafMatch {
                    match_kind: ExactMatchKind::LiteralParameterized,
                    jaccard: 1.0,
                    containment: 1.0,
                    shared_shingles: cand_shingles.len(),
                    entry: entry.clone(),
                });
            }
        }

        // 3. Inverted-shingle near-clone matches.
        let near_min_tokens = config.min_fn_tokens.min(MIN_NEAR_CLONE_TOKENS);
        let min_shared = config.min_shared_shingles.max(1);
        if literal_tokens.len() >= near_min_tokens && cand_shingles.len() >= min_shared {
            let mut shared_counts: BTreeMap<usize, usize> = BTreeMap::new();
            for shingle in &cand_shingles {
                if let Some(postings) = self.shingle_index.get(shingle) {
                    for &idx in postings {
                        if !matched_indices.contains(&idx) {
                            *shared_counts.entry(idx).or_default() += 1;
                        }
                    }
                }
            }

            for (idx, shared) in shared_counts {
                if shared < min_shared {
                    continue;
                }
                let entry = &self.entries[idx];
                if entry.unit_kind != unit.kind || entry.token_count < near_min_tokens {
                    continue;
                }
                if is_same_leaf_crate(
                    candidate_repo,
                    &entry.repo,
                    &entry.package_name,
                    &entry.crate_name,
                ) {
                    continue;
                }
                let union = (cand_shingles.len() + entry.shingles.len()).saturating_sub(shared);
                let jaccard = (shared as f64 / union.max(1) as f64).min(1.0);
                let containment = (shared as f64
                    / cand_shingles.len().min(entry.shingles.len()).max(1) as f64)
                    .min(1.0);
                let is_small_pair = literal_tokens.len() < config.min_fn_tokens
                    || entry.token_count < config.min_fn_tokens;
                let passes = if is_small_pair {
                    jaccard >= config.min_jaccard.max(SMALL_UNIT_MIN_NEAR_JACCARD)
                } else {
                    jaccard >= config.min_jaccard || containment >= config.min_containment
                };
                if !passes {
                    continue;
                }
                results.push(FleetLeafMatch {
                    match_kind: ExactMatchKind::NearClone,
                    jaccard,
                    containment,
                    shared_shingles: shared,
                    entry: entry.clone(),
                });
            }
        }

        results.sort_by(match_sort_order);
        results
    }

    /// Query all admitted function/method units in `extracted`, returning the best
    /// ranked leaf-crate match per matching candidate unit.
    pub fn query_extraction(
        &self,
        candidate_repo: &str,
        extracted: &FileExtraction,
        config: &AnalysisConfig,
    ) -> Vec<FleetExtractionMatch> {
        let mut out = Vec::new();
        for unit in &extracted.units {
            if !admits_test_policy(config.test_policy, unit.is_test) {
                continue;
            }
            if let Some(best_match) = self
                .query_unit(candidate_repo, unit, config)
                .into_iter()
                .next()
            {
                out.push(FleetExtractionMatch {
                    candidate_symbol: unit.symbol_name.clone(),
                    candidate_kind: unit.kind,
                    candidate_start_line: unit.start_line,
                    candidate_end_line: unit.end_line,
                    best_match,
                });
            }
        }
        out.sort_by(|a, b| {
            (
                a.candidate_start_line,
                a.candidate_end_line,
                a.candidate_symbol.as_str(),
                a.best_match.entry.qualified_path.as_str(),
            )
                .cmp(&(
                    b.candidate_start_line,
                    b.candidate_end_line,
                    b.candidate_symbol.as_str(),
                    b.best_match.entry.qualified_path.as_str(),
                ))
        });
        out
    }

    /// Query the index for owned leaf-crate types matching a candidate [`TypeShape`].
    ///
    /// Self-repo matches and trivial shapes (`member_count < 2` with no `serde` attrs)
    /// are excluded.
    pub fn query_type_shape(&self, candidate_repo: &str, shape: &TypeShape) -> Vec<FleetTypeMatch> {
        if !is_nontrivial_shape(shape) {
            return Vec::new();
        }
        let key = (type_kind_rank(shape.kind), shape.shape_blake3.clone());
        let Some(indices) = self.type_shape_index.get(&key) else {
            return Vec::new();
        };
        let mut matches: Vec<FleetTypeMatch> = indices
            .iter()
            .filter_map(|&idx| {
                let entry = &self.type_entries[idx];
                if is_same_leaf_crate(
                    candidate_repo,
                    &entry.repo,
                    &entry.package_name,
                    &entry.crate_name,
                ) {
                    None
                } else {
                    Some(FleetTypeMatch {
                        entry: entry.clone(),
                    })
                }
            })
            .collect();
        matches.sort_by(|a, b| type_entry_sort_order(&a.entry, &b.entry));
        matches
    }

    /// Build a deterministic callee -> `(effect_mask, effect_witness)` lookup table from all
    /// indexed impure entries in this [`FleetLeafIndex`] for transitive effect propagation.
    pub fn effect_map(&self) -> BTreeMap<String, (u32, Option<String>)> {
        let mut fn_name_counts: BTreeMap<&str, usize> = BTreeMap::new();
        for entry in &self.entries {
            *fn_name_counts.entry(entry.fn_name.as_str()).or_default() += 1;
        }

        let mut map: BTreeMap<String, (u32, Option<String>)> = BTreeMap::new();
        for entry in &self.entries {
            if entry.effect_mask == 0 {
                continue;
            }
            let val = (entry.effect_mask, entry.effect_witness.clone());
            map.entry(entry.qualified_path.clone())
                .or_insert_with(|| val.clone());
            let crate_short = format!("{}::{}", entry.crate_name, entry.fn_name);
            map.entry(crate_short).or_insert_with(|| val.clone());
            if fn_name_counts.get(entry.fn_name.as_str()).copied() == Some(1) {
                map.entry(entry.fn_name.clone()).or_insert(val);
            }
        }
        map
    }
}

/// Extract a candidate Rust source file using the leaf-index token floor so tiny
/// public helpers (e.g., 10-token helpers) are extracted and checked accurately.
pub fn extract_source_for_fleet_query(
    source: &str,
    config: &AnalysisConfig,
) -> Option<FileExtraction> {
    extract_source_for_fleet_query_for_language(SourceLanguage::Rust, source, config)
}

/// Language-aware variant of [`extract_source_for_fleet_query`].
pub fn extract_source_for_fleet_query_for_language(
    lang: SourceLanguage,
    source: &str,
    config: &AnalysisConfig,
) -> Option<FileExtraction> {
    let min_tokens = effective_leaf_min_tokens(config);
    match lang {
        SourceLanguage::Rust => {
            let file = syn::parse_file(source).ok()?;
            Some(extract_syn_file(
                &file,
                source.lines().count(),
                min_tokens,
                usize::MAX,
            ))
        }
        SourceLanguage::Nssa => {
            let mut ext = crate::lang::nssa::extract_nssa(source, min_tokens, usize::MAX);
            ext.units.extend(
                crate::lang::nssa::extract_nssa_sub_blocks(source, min_tokens.min(4))
                    .into_iter()
                    .filter(|u| u.symbol_name.contains("#inv@")),
            );
            Some(ext)
        }
        other => crate::lang::extract_source_for_language(other, source, min_tokens, usize::MAX),
    }
}

/// Effective minimum normalized token count for free functions indexed in a [`FleetLeafIndex`].
pub fn effective_leaf_min_fn_tokens(config: &AnalysisConfig) -> usize {
    effective_leaf_min_tokens(config)
}

/// Effective minimum normalized token count for inherent methods indexed in a [`FleetLeafIndex`].
pub fn effective_leaf_min_method_tokens(config: &AnalysisConfig) -> usize {
    effective_leaf_min_tokens_for_kind(config, UnitKind::Method)
}

/// Return `true` when `path` is a Rust library source file under `lib_root` (i.e. eligible
/// for [`preindex_rust_file`] during [`FleetLeafIndex`] construction).
pub fn is_library_rust_path(path: &str, lib_root: Option<&str>) -> bool {
    let normalized = normalize_rel_path(path);
    let normalized_root = lib_root.map(normalize_rel_path);
    library_module_segments_for_root(&normalized, normalized_root.as_deref()).is_some()
}

/// Enrich a [`FleetLeafIndex`] with `compiler-lab --emit-mir-manifest` JSON (native Vein MIR
/// wrapper/array or Charon LLBC JSON), attaching `mir_hash` and `mir_summary` to matching
/// [`FleetLeafEntry`] items by `(crate_name/package_name, qualified_path/fn_name)`.
///
/// Pure, zero-I/O, deterministic, and fail-closed on impure MIR entries. Returns the number
/// of [`FleetLeafEntry`] items enriched.
pub fn enrich_fleet_index_with_mir_manifest(
    index: &mut FleetLeafIndex,
    manifest_json: &str,
) -> Result<usize, String> {
    let summaries = crate::extract::parse_mir_json(manifest_json)?;
    let mut exact_by_crate_qpath: BTreeMap<(String, String), (String, String)> = BTreeMap::new();
    let mut by_crate_fn: BTreeMap<(String, String), (String, String)> = BTreeMap::new();

    for summary in &summaries {
        let Some((mir_hash, mir_summary)) = crate::extract::compute_mir_entry_fingerprint(summary)
        else {
            continue;
        };
        let norm_crate = if summary.crate_name.is_empty() {
            summary.repo.replace('-', "_")
        } else {
            summary.crate_name.replace('-', "_")
        };
        if norm_crate.is_empty() || summary.symbol.is_empty() {
            continue;
        }
        let val = (mir_hash, mir_summary);
        exact_by_crate_qpath
            .entry((norm_crate.clone(), summary.symbol.clone()))
            .or_insert_with(|| val.clone());
        let crate_prefix = format!("{norm_crate}::");
        if !summary.symbol.starts_with(&crate_prefix) {
            exact_by_crate_qpath
                .entry((
                    norm_crate.clone(),
                    format!("{crate_prefix}{}", summary.symbol),
                ))
                .or_insert_with(|| val.clone());
        }
        let short_name = summary
            .symbol
            .rsplit("::")
            .next()
            .unwrap_or(&summary.symbol)
            .to_owned();
        by_crate_fn.entry((norm_crate, short_name)).or_insert(val);
    }

    let mut enriched = 0usize;
    for entry in &mut index.entries {
        let norm_crate = entry.crate_name.replace('-', "_");
        let norm_pkg = entry.package_name.replace('-', "_");
        let matched = exact_by_crate_qpath
            .get(&(norm_crate.clone(), entry.qualified_path.clone()))
            .or_else(|| exact_by_crate_qpath.get(&(norm_pkg.clone(), entry.qualified_path.clone())))
            .or_else(|| by_crate_fn.get(&(norm_crate, entry.fn_name.clone())))
            .or_else(|| by_crate_fn.get(&(norm_pkg, entry.fn_name.clone())));
        if let Some((hash, summary)) = matched {
            entry.mir_hash = Some(hash.clone());
            entry.mir_summary = Some(summary.clone());
            enriched += 1;
        }
    }

    Ok(enriched)
}

fn effective_leaf_min_tokens(config: &AnalysisConfig) -> usize {
    config.min_fn_tokens.min(DEFAULT_MIN_LEAF_FN_TOKENS)
}

fn effective_leaf_min_tokens_for_kind(config: &AnalysisConfig, kind: UnitKind) -> usize {
    match kind {
        UnitKind::Method => config.min_fn_tokens.min(DEFAULT_MIN_LEAF_METHOD_TOKENS),
        _ => effective_leaf_min_tokens(config),
    }
}

pub(crate) fn admits_test_policy(policy: TestPolicy, is_test: bool) -> bool {
    match policy {
        TestPolicy::ExcludeTests => !is_test,
        TestPolicy::IncludeTests => true,
        TestPolicy::TestsOnly => is_test,
    }
}

fn is_nontrivial_shape(shape: &TypeShape) -> bool {
    !shape.shape_blake3.is_empty() && (shape.member_count >= 2 || !shape.serde_attrs.is_empty())
}

fn normalize_repo_slug(s: &str) -> &str {
    s.rsplit('/').next().unwrap_or(s)
}

pub(crate) fn is_same_leaf_crate(
    candidate_repo: &str,
    entry_repo: &str,
    entry_package_name: &str,
    entry_crate_name: &str,
) -> bool {
    if candidate_repo.is_empty() {
        return false;
    }
    let cand_slug = normalize_repo_slug(candidate_repo);
    let entry_slug = normalize_repo_slug(entry_repo);
    candidate_repo == entry_repo
        || cand_slug == entry_slug
        || cand_slug == entry_package_name
        || cand_slug == entry_crate_name
        || cand_slug.replace('-', "_") == entry_crate_name
}

/// Strip leading Rust visibility tokens (`pub` or `pub(...)`) from a normalized
/// function/method token stream so private consumer duplicates exact-match public
/// leaf-crate functions.
pub(crate) fn strip_leading_visibility_tokens(tokens: &[String]) -> &[String] {
    if tokens.first().map(String::as_str) != Some("pub") {
        return tokens;
    }
    if tokens.get(1).map(String::as_str) == Some("(") {
        let mut depth = 0usize;
        for (idx, tok) in tokens.iter().enumerate().skip(1) {
            match tok.as_str() {
                "(" => depth += 1,
                ")" => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return &tokens[idx + 1..];
                    }
                }
                _ => {}
            }
        }
    }
    &tokens[1..]
}

fn entry_sort_order(a: &FleetLeafEntry, b: &FleetLeafEntry) -> Ordering {
    (
        a.qualified_path.as_str(),
        a.package_name.as_str(),
        a.source_path.as_str(),
        a.start_line,
        a.end_line,
        a.ast_hash.as_str(),
    )
        .cmp(&(
            b.qualified_path.as_str(),
            b.package_name.as_str(),
            b.source_path.as_str(),
            b.start_line,
            b.end_line,
            b.ast_hash.as_str(),
        ))
}

fn type_entry_sort_order(a: &FleetTypeEntry, b: &FleetTypeEntry) -> Ordering {
    (
        a.qualified_path.as_str(),
        a.package_name.as_str(),
        a.source_path.as_str(),
        a.line,
        a.shape_hash.as_str(),
    )
        .cmp(&(
            b.qualified_path.as_str(),
            b.package_name.as_str(),
            b.source_path.as_str(),
            b.line,
            b.shape_hash.as_str(),
        ))
}

fn match_sort_order(a: &FleetLeafMatch, b: &FleetLeafMatch) -> Ordering {
    kind_strength(b.match_kind)
        .cmp(&kind_strength(a.match_kind))
        .then_with(|| b.jaccard.total_cmp(&a.jaccard))
        .then_with(|| b.containment.total_cmp(&a.containment))
        .then_with(|| entry_sort_order(&a.entry, &b.entry))
}

// ---------------------------------------------------------------------------
// Single-crate indexing, module visibility & `pub use` re-export resolution
// ---------------------------------------------------------------------------

/// Cached per-file Rust indexing summary produced by [`preindex_rust_file`].
///
/// Pure function of `(source, min_fn_tokens, min_method_tokens, shingle_width)` — independent
/// of crate name, package name, repo name, or file path — so callers can compute it in
/// parallel and cache it content-addressed by `blake3(source)`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct PreindexedRustFile {
    root_reexports: RootReexports,
    external_mod_decls: BTreeMap<String, bool>,
    type_decls: Vec<PreindexedTypeDecl>,
    pub_fns: Vec<PreindexedFn>,
    pub_types: Vec<PreindexedTypeShape>,
    #[serde(default)]
    fn_effects: Vec<FnEffectSummary>,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct PreindexedTypeDecl {
    name: String,
    is_public: bool,
    inline_mods: Vec<String>,
    inline_mods_all_pub: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct PreindexedFn {
    unit_kind: UnitKind,
    fn_name: String,
    signature: String,
    param_count: usize,
    start_line: usize,
    end_line: usize,
    token_count: usize,
    ast_hash: String,
    literal_blind_hash: String,
    shingles: Vec<u64>,
    inline_mods: Vec<String>,
    inline_mods_all_pub: bool,
    owner_type: Option<String>,
    owner_is_public: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    algo_hash: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    canonical_ir: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    signature_key: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct PreindexedTypeShape {
    name: String,
    kind: TypeDeclKind,
    canonical_signature: String,
    shape_hash: String,
    line: usize,
    inline_mods: Vec<String>,
    inline_mods_all_pub: bool,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct RootReexports {
    /// Exact internal path (`seg1::seg2`) -> sorted exported root names.
    /// Uses a `String` key (rather than `Vec<String>`) so `PreindexedRustFile`
    /// serializes cleanly to JSON in `FleetIndexCache`.
    exact: BTreeMap<String, BTreeSet<String>>,
    /// Module paths glob-re-exported at crate root (`pub use foo::bar::*;`).
    globs: BTreeSet<Vec<String>>,
}

impl RootReexports {
    fn key_for(path: &[String]) -> String {
        path.join("::")
    }

    fn resolve(&self, internal_path: &[String]) -> Option<String> {
        let key = Self::key_for(internal_path);
        if let Some(names) = self.exact.get(&key)
            && let Some(first) = names.iter().next()
        {
            return Some(first.clone());
        }
        if internal_path.len() >= 2 {
            let parent = &internal_path[..internal_path.len() - 1];
            if self.globs.contains(parent) {
                return internal_path.last().cloned();
            }
        }
        None
    }
}

/// Parse, normalize, shingle, and algo-index a single Rust library source file into a
/// cacheable [`PreindexedRustFile`]. Returns `None` when `source` fails to parse.
pub fn preindex_rust_file(
    source: &str,
    min_fn_tokens: usize,
    min_method_tokens: usize,
    shingle_width: usize,
) -> Option<PreindexedRustFile> {
    let file = syn::parse_file(source).ok()?;
    let total_lines = source.lines().count();
    let root_reexports = collect_root_reexports(&file);
    let external_mod_decls = collect_external_mod_decls(&file);
    let meta = collect_file_meta(&file);
    let extracted = extract_syn_file(&file, total_lines, min_fn_tokens, usize::MAX);

    let algo_entries = crate::algo_equiv::index_algo_functions_in_file("", "", source, 3);
    let mut algo_by_name_line: BTreeMap<(String, usize), (String, String, Option<String>)> =
        BTreeMap::new();
    for algo in algo_entries {
        let short_name = algo
            .symbol
            .rsplit("::")
            .next()
            .unwrap_or(&algo.symbol)
            .to_owned();
        let sig_key = syn::parse_str::<syn::ItemFn>(&algo.item_fn_tokens)
            .ok()
            .and_then(|item_fn| crate::extract::lean_proof::extract_lean_sig_key(&item_fn));
        algo_by_name_line.entry((short_name, algo.line)).or_insert((
            algo.algo_hash,
            algo.canonical_ir,
            sig_key,
        ));
    }

    let type_decls: Vec<PreindexedTypeDecl> = meta
        .types
        .iter()
        .map(|((_, type_name, _), type_meta)| PreindexedTypeDecl {
            name: type_name.clone(),
            is_public: type_meta.is_public,
            inline_mods: type_meta.inline_mods.clone(),
            inline_mods_all_pub: type_meta.inline_mods_all_pub,
        })
        .collect();

    let mut pub_fns = Vec::new();
    for unit in &extracted.units {
        if unit.is_test
            || unit.visibility != Visibility::Public
            || !matches!(unit.kind, UnitKind::Function | UnitKind::Method)
        {
            continue;
        }
        let key = (
            unit.kind,
            unit.symbol_name.clone(),
            unit.start_line,
            unit.end_line,
        );
        let Some(fn_meta) = meta.fns.get(&key) else {
            continue;
        };
        if fn_meta.is_trait_impl {
            continue;
        }
        let strict_tokens = strip_leading_visibility_tokens(&unit.strict_tokens);
        let literal_tokens = strip_leading_visibility_tokens(&unit.normalized_tokens);
        let unit_min_tokens = match unit.kind {
            UnitKind::Method => min_method_tokens,
            _ => min_fn_tokens,
        };
        if literal_tokens.len() < unit_min_tokens {
            continue;
        }
        let ast_hash = hash_tokens(strict_tokens);
        let literal_blind_hash = hash_tokens(literal_tokens);
        let shingles = compute_shingles_tokens(literal_tokens, shingle_width);
        let algo_meta = algo_by_name_line
            .get(&(fn_meta.fn_name.clone(), unit.start_line))
            .or_else(|| {
                algo_by_name_line
                    .iter()
                    .find(|((name, line), _)| {
                        name == &fn_meta.fn_name
                            && *line >= unit.start_line
                            && *line <= unit.end_line
                    })
                    .map(|(_, val)| val)
            });
        let (algo_hash, canonical_ir, signature_key) = match algo_meta {
            Some((h, ir, sig)) => (Some(h.clone()), Some(ir.clone()), sig.clone()),
            None => (None, None, None),
        };
        pub_fns.push(PreindexedFn {
            unit_kind: unit.kind,
            fn_name: fn_meta.fn_name.clone(),
            signature: fn_meta.signature.clone(),
            param_count: fn_meta.param_count,
            start_line: unit.start_line,
            end_line: unit.end_line,
            token_count: literal_tokens.len(),
            ast_hash,
            literal_blind_hash,
            shingles,
            inline_mods: fn_meta.inline_mods.clone(),
            inline_mods_all_pub: fn_meta.inline_mods_all_pub,
            owner_type: fn_meta.owner_type.clone(),
            owner_is_public: fn_meta.owner_is_public,
            algo_hash,
            canonical_ir,
            signature_key,
        });
    }

    let mut pub_types = Vec::new();
    for shape in &extracted.type_shapes {
        if shape.is_test || !is_nontrivial_shape(shape) {
            continue;
        }
        let key = (type_kind_rank(shape.kind), shape.name.clone(), shape.line);
        let Some(type_meta) = meta.types.get(&key) else {
            continue;
        };
        if !type_meta.is_public {
            continue;
        }
        pub_types.push(PreindexedTypeShape {
            name: shape.name.clone(),
            kind: shape.kind,
            canonical_signature: shape.canonical_signature.clone(),
            shape_hash: shape.shape_blake3.clone(),
            line: shape.line,
            inline_mods: type_meta.inline_mods.clone(),
            inline_mods_all_pub: type_meta.inline_mods_all_pub,
        });
    }

    let fn_effects = extract_syn_file_effects("", &file);

    Some(PreindexedRustFile {
        root_reexports,
        external_mod_decls,
        type_decls,
        pub_fns,
        pub_types,
        fn_effects,
    })
}

struct CrateRustFile<'a> {
    source_path: String,
    mod_segments: Vec<String>,
    preindexed: std::borrow::Cow<'a, PreindexedRustFile>,
}

fn index_single_crate(
    input: &LeafCrateInput,
    lib_root: Option<&str>,
    min_fn_tokens: usize,
    min_method_tokens: usize,
    shingle_width: usize,
    preindexed_cache: &BTreeMap<String, PreindexedRustFile>,
) -> (Vec<FleetLeafEntry>, Vec<FleetTypeEntry>) {
    let normalized_lib_root = lib_root.map(normalize_rel_path);
    let mut normalized_files: Vec<(String, &str)> = input
        .files
        .iter()
        .map(|(path, src)| (normalize_rel_path(path), src.as_str()))
        .collect();
    normalized_files.sort();
    normalized_files.dedup_by(|later, first| later.0 == first.0);

    let mut rust_files: Vec<CrateRustFile<'_>> = Vec::new();
    let mut lean_files: Vec<(String, &str)> = Vec::new();
    let mut extra_lang_files: Vec<(SourceLanguage, String, &str)> = Vec::new();
    for (source_path, source) in normalized_files {
        match SourceLanguage::from_path(&source_path) {
            Some(SourceLanguage::Lean) => {
                if !SourceLanguage::Lean.is_test_path(&source_path) {
                    lean_files.push((source_path, source));
                }
                continue;
            }
            Some(lang @ (SourceLanguage::Nssa | SourceLanguage::C | SourceLanguage::Go)) => {
                if !lang.is_test_path(&source_path) {
                    extra_lang_files.push((lang, source_path, source));
                }
                continue;
            }
            _ => {}
        }
        let Some(mod_segments) =
            library_module_segments_for_root(&source_path, normalized_lib_root.as_deref())
        else {
            continue;
        };
        let preindexed = if !preindexed_cache.is_empty() {
            let hash = blake3::hash(source.as_bytes()).to_hex().to_string();
            if let Some(cached) = preindexed_cache.get(&hash) {
                std::borrow::Cow::Borrowed(cached)
            } else {
                let Some(fresh) =
                    preindex_rust_file(source, min_fn_tokens, min_method_tokens, shingle_width)
                else {
                    continue;
                };
                std::borrow::Cow::Owned(fresh)
            }
        } else {
            let Some(fresh) =
                preindex_rust_file(source, min_fn_tokens, min_method_tokens, shingle_width)
            else {
                continue;
            };
            std::borrow::Cow::Owned(fresh)
        };
        rust_files.push(CrateRustFile {
            source_path,
            mod_segments,
            preindexed,
        });
    }

    let lib_file = rust_files.iter().find(|f| f.mod_segments.is_empty());
    let has_lib_root = lib_file.is_some();
    let empty_reexports = RootReexports::default();
    let reexports = lib_file
        .map(|f| &f.preindexed.root_reexports)
        .unwrap_or(&empty_reexports);

    // Map each parsed file's module path -> declared external child `mod <name>;` visibility.
    let mut external_mod_vis: BTreeMap<Vec<String>, BTreeMap<String, bool>> = BTreeMap::new();
    for rf in &rust_files {
        external_mod_vis.insert(
            rf.mod_segments.clone(),
            rf.preindexed.external_mod_decls.clone(),
        );
    }

    // First pass: collect crate-wide public type visibility so cross-file inherent `impl`
    // blocks can verify their owner type is genuinely public.
    let mut file_states: Vec<(&CrateRustFile<'_>, bool)> = Vec::with_capacity(rust_files.len());
    let mut crate_type_decl_count: BTreeMap<String, usize> = BTreeMap::new();
    let mut crate_pub_type_paths: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for rf in &rust_files {
        let file_chain_pub =
            is_file_mod_chain_pub(&rf.mod_segments, &external_mod_vis, has_lib_root);
        for td in &rf.preindexed.type_decls {
            *crate_type_decl_count.entry(td.name.clone()).or_default() += 1;
            if td.is_public {
                let all_mods_pub = file_chain_pub && td.inline_mods_all_pub;
                if let Some(qpath) = resolve_item_qualified_path(
                    &input.crate_name,
                    &rf.mod_segments,
                    &td.inline_mods,
                    &td.name,
                    all_mods_pub,
                    reexports,
                ) {
                    crate_pub_type_paths
                        .entry(td.name.clone())
                        .or_default()
                        .insert(qpath);
                }
            }
        }
        file_states.push((rf, file_chain_pub));
    }

    let mut fn_entries = Vec::new();
    let mut type_entries = Vec::new();

    // Compute crate-wide transitive effect summaries across all Rust files (including private
    // helpers) so public leaf entries inherit effects from internal callees deterministically.
    let mut crate_effect_summaries: Vec<FnEffectSummary> = Vec::new();
    let mut crate_effect_key_to_sym: BTreeMap<(String, usize, usize, String), String> =
        BTreeMap::new();
    for (rf, _) in &file_states {
        let mod_prefix = rf.mod_segments.join("::");
        for ef in &rf.preindexed.fn_effects {
            let crate_sym = if mod_prefix.is_empty() {
                ef.symbol.clone()
            } else {
                format!("{mod_prefix}::{}", ef.symbol)
            };
            let mut callees = ef.direct_callees.clone();
            if !mod_prefix.is_empty() {
                for c in &ef.direct_callees {
                    if !c.contains("::") {
                        callees.insert(format!("{mod_prefix}::{c}"));
                    }
                }
            }
            crate_effect_key_to_sym.insert(
                (
                    rf.source_path.clone(),
                    ef.start_line,
                    ef.end_line,
                    ef.fn_name.clone(),
                ),
                crate_sym.clone(),
            );
            crate_effect_summaries.push(FnEffectSummary {
                file_path: rf.source_path.clone(),
                symbol: crate_sym,
                fn_name: ef.fn_name.clone(),
                start_line: ef.start_line,
                end_line: ef.end_line,
                direct_mask: ef.direct_mask,
                direct_witness: ef.direct_witness.clone(),
                direct_callees: callees,
            });
        }
    }
    let crate_transitive_effects =
        compute_transitive_effects(&crate_effect_summaries, &BTreeMap::new());

    for (rf, file_chain_pub) in file_states {
        for pfn in &rf.preindexed.pub_fns {
            let all_mods_pub = file_chain_pub && pfn.inline_mods_all_pub;
            let Some(qualified_path) = resolve_preindexed_fn_qualified_path(
                &input.crate_name,
                &rf.mod_segments,
                pfn,
                all_mods_pub,
                reexports,
                &crate_type_decl_count,
                &crate_pub_type_paths,
            ) else {
                continue;
            };

            let effect_res = crate_effect_key_to_sym
                .get(&(
                    rf.source_path.clone(),
                    pfn.start_line,
                    pfn.end_line,
                    pfn.fn_name.clone(),
                ))
                .and_then(|sym| crate_transitive_effects.get(sym));
            let effect_mask = effect_res.map_or(0, |r| r.transitive_mask);
            let effect_witness = effect_res.and_then(|r| {
                r.witness_chain
                    .as_deref()
                    .map(|chain| rewrite_witness_root(chain, &r.symbol, &qualified_path))
            });

            fn_entries.push(FleetLeafEntry {
                crate_name: input.crate_name.clone(),
                package_name: input.package_name.clone(),
                repo: input.repo.clone(),
                qualified_path,
                fn_name: pfn.fn_name.clone(),
                signature: pfn.signature.clone(),
                param_count: pfn.param_count,
                source_path: rf.source_path.clone(),
                start_line: pfn.start_line,
                end_line: pfn.end_line,
                token_count: pfn.token_count,
                ast_hash: pfn.ast_hash.clone(),
                literal_blind_hash: pfn.literal_blind_hash.clone(),
                shingles: pfn.shingles.clone(),
                unit_kind: pfn.unit_kind,
                algo_hash: pfn.algo_hash.clone(),
                canonical_ir: pfn.canonical_ir.clone(),
                signature_key: pfn.signature_key.clone(),
                mir_hash: None,
                mir_summary: None,
                effect_mask,
                effect_witness,
            });
        }

        for shape in &rf.preindexed.pub_types {
            let all_mods_pub = file_chain_pub && shape.inline_mods_all_pub;
            let Some(qualified_path) = resolve_item_qualified_path(
                &input.crate_name,
                &rf.mod_segments,
                &shape.inline_mods,
                &shape.name,
                all_mods_pub,
                reexports,
            ) else {
                continue;
            };
            type_entries.push(FleetTypeEntry {
                crate_name: input.crate_name.clone(),
                package_name: input.package_name.clone(),
                repo: input.repo.clone(),
                qualified_path,
                name: shape.name.clone(),
                kind: shape.kind,
                canonical_signature: shape.canonical_signature.clone(),
                shape_hash: shape.shape_hash.clone(),
                source_path: rf.source_path.clone(),
                line: shape.line,
            });
        }
    }

    const MAX_LEAN_SIG_TEMPLATE_BYTES: usize = 4096;

    for (source_path, source) in lean_files {
        let extracted = crate::lang::lean::extract_lean(source, min_fn_tokens, usize::MAX);
        let full_decl_spans: BTreeMap<(&str, usize), usize> = extracted
            .units
            .iter()
            .filter(|u| matches!(u.kind, UnitKind::Function | UnitKind::Method))
            .map(|u| ((u.symbol_name.as_str(), u.start_line), u.end_line))
            .collect();
        for unit in &extracted.units {
            let is_stmt = unit.kind == UnitKind::Block && unit.symbol_name.ends_with("#statement");
            if unit.is_test
                || unit.visibility != Visibility::Public
                || (!matches!(unit.kind, UnitKind::Function | UnitKind::Method) && !is_stmt)
            {
                continue;
            }
            if unit.normalized_tokens.len() < min_fn_tokens {
                continue;
            }
            let mut shingles = compute_shingles_tokens(&unit.normalized_tokens, shingle_width);
            shingles.sort_unstable();
            shingles.dedup();
            let fn_name = unit
                .symbol_name
                .rsplit("::")
                .next()
                .unwrap_or(&unit.symbol_name)
                .to_owned();
            let qualified_path = format!("{}::{}", input.crate_name, unit.symbol_name);
            let param_count = unit
                .normalized_tokens
                .iter()
                .filter_map(|t| t.strip_prefix("$p")?.parse::<usize>().ok())
                .max()
                .map_or(0, |m| m + 1);
            let signature = if is_stmt
                && let Some(base_symbol) = unit.symbol_name.strip_suffix("#statement")
                && let Some(&full_end_line) = full_decl_spans.get(&(base_symbol, unit.start_line))
                && let Some(template) = slice_lean_decl_template(
                    source,
                    unit.start_line,
                    full_end_line,
                    MAX_LEAN_SIG_TEMPLATE_BYTES,
                ) {
                format!("lean {} := {template}", unit.symbol_name)
            } else {
                format!("lean {} ({source_path})", unit.symbol_name)
            };
            fn_entries.push(FleetLeafEntry {
                crate_name: input.crate_name.clone(),
                package_name: input.package_name.clone(),
                repo: input.repo.clone(),
                qualified_path,
                fn_name,
                signature,
                param_count,
                source_path: source_path.clone(),
                start_line: unit.start_line,
                end_line: unit.end_line,
                token_count: unit.normalized_tokens.len(),
                ast_hash: unit.strict_blake3.clone(),
                literal_blind_hash: unit.literal_blake3.clone(),
                shingles,
                unit_kind: unit.kind,
                algo_hash: None,
                canonical_ir: None,
                signature_key: None,
                mir_hash: None,
                mir_summary: None,
                effect_mask: 0,
                effect_witness: None,
            });
        }
        for shape in &extracted.type_shapes {
            if shape.is_test || !is_nontrivial_shape(shape) {
                continue;
            }
            type_entries.push(FleetTypeEntry {
                crate_name: input.crate_name.clone(),
                package_name: input.package_name.clone(),
                repo: input.repo.clone(),
                qualified_path: format!("{}::{}", input.crate_name, shape.name),
                name: shape.name.clone(),
                kind: shape.kind,
                canonical_signature: shape.canonical_signature.clone(),
                shape_hash: shape.shape_blake3.clone(),
                source_path: source_path.clone(),
                line: shape.line,
            });
        }
    }

    for (lang, source_path, source) in extra_lang_files {
        let Some(mut extracted) =
            crate::lang::extract_source_for_language(lang, source, min_fn_tokens, usize::MAX)
        else {
            continue;
        };
        if lang == SourceLanguage::Nssa {
            extracted.units.extend(
                crate::lang::nssa::extract_nssa_sub_blocks(source, min_fn_tokens.min(4))
                    .into_iter()
                    .filter(|u| u.symbol_name.contains("#inv@")),
            );
        }
        for unit in &extracted.units {
            let is_nssa_template = lang == SourceLanguage::Nssa
                && unit.kind == UnitKind::Block
                && (unit.symbol_name.contains("#inv@") || unit.symbol_name.ends_with("#spec"));
            if unit.is_test
                || unit.visibility != Visibility::Public
                || (!matches!(unit.kind, UnitKind::Function | UnitKind::Method)
                    && !is_nssa_template)
            {
                continue;
            }
            let min_req = if is_nssa_template {
                min_fn_tokens.min(4)
            } else {
                min_fn_tokens
            };
            if unit.normalized_tokens.len() < min_req {
                continue;
            }
            let mut shingles = compute_shingles_tokens(&unit.normalized_tokens, shingle_width);
            shingles.sort_unstable();
            shingles.dedup();
            let fn_name = unit
                .symbol_name
                .rsplit("::")
                .next()
                .unwrap_or(&unit.symbol_name)
                .to_owned();
            let qualified_path = format!("{}::{}", input.crate_name, unit.symbol_name);
            let param_count = unit
                .normalized_tokens
                .iter()
                .filter_map(|t| t.strip_prefix("$p")?.parse::<usize>().ok())
                .max()
                .map_or(0, |m| m + 1);
            let signature = if is_nssa_template
                && let Some(template) = slice_lean_decl_template(
                    source,
                    unit.start_line,
                    unit.end_line,
                    MAX_LEAN_SIG_TEMPLATE_BYTES,
                ) {
                format!("nssa {} := {template}", unit.symbol_name)
            } else {
                format!("{} {} ({source_path})", lang.name(), unit.symbol_name)
            };
            fn_entries.push(FleetLeafEntry {
                crate_name: input.crate_name.clone(),
                package_name: input.package_name.clone(),
                repo: input.repo.clone(),
                qualified_path,
                fn_name,
                signature,
                param_count,
                source_path: source_path.clone(),
                start_line: unit.start_line,
                end_line: unit.end_line,
                token_count: unit.normalized_tokens.len(),
                ast_hash: unit.strict_blake3.clone(),
                literal_blind_hash: unit.literal_blake3.clone(),
                shingles,
                unit_kind: unit.kind,
                algo_hash: None,
                canonical_ir: None,
                signature_key: None,
                mir_hash: None,
                mir_summary: None,
                effect_mask: 0,
                effect_witness: None,
            });
        }
        for shape in &extracted.type_shapes {
            if shape.is_test || !is_nontrivial_shape(shape) {
                continue;
            }
            type_entries.push(FleetTypeEntry {
                crate_name: input.crate_name.clone(),
                package_name: input.package_name.clone(),
                repo: input.repo.clone(),
                qualified_path: format!("{}::{}", input.crate_name, shape.name),
                name: shape.name.clone(),
                kind: shape.kind,
                canonical_signature: shape.canonical_signature.clone(),
                shape_hash: shape.shape_blake3.clone(),
                source_path: source_path.clone(),
                line: shape.line,
            });
        }
    }

    fn_entries.sort_by(entry_sort_order);
    type_entries.sort_by(type_entry_sort_order);
    (fn_entries, type_entries)
}

fn rewrite_witness_root(chain: &str, local_root: &str, qualified_root: &str) -> String {
    if chain == local_root {
        return qualified_root.to_owned();
    }
    let prefix = format!("{local_root} -> ");
    if let Some(rest) = chain.strip_prefix(&prefix) {
        format!("{qualified_root} -> {rest}")
    } else {
        chain.to_owned()
    }
}

/// Normalize a repo- or crate-relative path to forward slashes with no leading `./`.
pub fn normalize_rel_path(path: &str) -> String {
    let mut normalized = path.replace('\\', "/");
    while let Some(stripped) = normalized.strip_prefix("./") {
        normalized = stripped.to_owned();
    }
    normalized
}

fn floor_utf8_boundary(s: &str, limit: usize) -> usize {
    let mut cut = limit.min(s.len());
    while cut > 0 && !s.is_char_boundary(cut) {
        cut -= 1;
    }
    cut
}

/// Truncate `s` to at most `max_bytes` UTF-8 bytes without splitting a character.
///
/// When `s` exceeds `max_bytes`, appends `"\n... [truncated]"` whenever `max_bytes`
/// is large enough to hold the suffix, keeping the total byte length `<= max_bytes`.
pub fn truncate_utf8_bytes(s: &str, max_bytes: usize) -> String {
    if s.len() <= max_bytes {
        return s.to_owned();
    }
    const SUFFIX: &str = "\n... [truncated]";
    if max_bytes <= SUFFIX.len() {
        return s[..floor_utf8_boundary(s, max_bytes)].to_owned();
    }
    let cut = floor_utf8_boundary(s, max_bytes - SUFFIX.len());
    let mut out = String::with_capacity(cut + SUFFIX.len());
    out.push_str(&s[..cut]);
    out.push_str(SUFFIX);
    out
}

/// Slice 1-based inclusive lines `[start_line..=end_line]` from Lean `source`, trimmed and
/// bounded to at most `max_bytes` UTF-8 bytes.
fn slice_lean_decl_template(
    source: &str,
    start_line: usize,
    end_line: usize,
    max_bytes: usize,
) -> Option<String> {
    let start_idx = start_line.saturating_sub(1);
    let end_idx = end_line.max(start_line);
    let count = end_idx.saturating_sub(start_idx);
    if count == 0 || max_bytes == 0 {
        return None;
    }
    let sliced: String = source
        .lines()
        .skip(start_idx)
        .take(count)
        .collect::<Vec<_>>()
        .join("\n");
    let trimmed = sliced.trim();
    if trimmed.is_empty() {
        return None;
    }
    Some(truncate_utf8_bytes(trimmed, max_bytes))
}

/// Derive crate-internal module segments for a Rust library source file, returning
/// `None` for non-library targets (`tests/`, `benches/`, `examples/`, `src/bin/`,
/// `main.rs`, `build.rs`, or non-`.rs` files).
///
/// When `lib_root` is `Some(custom_root)` (normalized crate-relative `[lib].path`),
/// `custom_root` maps to `Some([])` and sibling modules under its parent directory map
/// to their crate-internal module paths.
fn library_module_segments_for_root(path: &str, lib_root: Option<&str>) -> Option<Vec<String>> {
    if !path.ends_with(".rs") {
        return None;
    }
    if let Some(root) = lib_root {
        if path == root {
            return Some(Vec::new());
        }
        let rel = if let Some((dir, _)) = root.rsplit_once('/') {
            let prefix = format!("{dir}/");
            path.strip_prefix(&prefix)?
        } else {
            if is_non_lib_top_level_path(path) {
                return None;
            }
            path
        };
        if rel == "main.rs" || rel.starts_with("bin/") {
            return None;
        }
        return rel_rs_to_mod_segments(rel);
    }

    let rel = if let Some(idx) = path.rfind("/src/") {
        &path[idx + "/src/".len()..]
    } else if let Some(rest) = path.strip_prefix("src/") {
        rest
    } else {
        if is_non_lib_top_level_path(path) {
            return None;
        }
        path
    };

    if rel == "main.rs" || rel.starts_with("bin/") {
        return None;
    }
    if rel == "lib.rs" {
        return Some(Vec::new());
    }
    rel_rs_to_mod_segments(rel)
}

fn is_non_lib_top_level_path(path: &str) -> bool {
    path.starts_with("tests/")
        || path.starts_with("benches/")
        || path.starts_with("examples/")
        || path.starts_with("bin/")
        || path == "build.rs"
        || path == "main.rs"
        || path.ends_with("/build.rs")
        || path.ends_with("/main.rs")
}

fn rel_rs_to_mod_segments(rel: &str) -> Option<Vec<String>> {
    let without_ext = rel.strip_suffix(".rs")?;
    let mut parts: Vec<String> = without_ext
        .split('/')
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect();
    if parts.last().map(String::as_str) == Some("mod") {
        parts.pop();
    }
    Some(parts)
}

fn collect_external_mod_decls(file: &syn::File) -> BTreeMap<String, bool> {
    let mut out = BTreeMap::new();
    for item in &file.items {
        if let syn::Item::Mod(m) = item
            && m.content.is_none()
            && !has_test_attr(&m.attrs)
        {
            let is_pub = matches!(m.vis, syn::Visibility::Public(_));
            out.insert(m.ident.to_string(), is_pub);
        }
    }
    out
}

fn is_file_mod_chain_pub(
    mod_segments: &[String],
    external_mod_vis: &BTreeMap<Vec<String>, BTreeMap<String, bool>>,
    has_lib_root: bool,
) -> bool {
    if mod_segments.is_empty() {
        return true;
    }
    if !has_lib_root {
        return false;
    }
    let mut prefix = Vec::new();
    for seg in mod_segments {
        let Some(children) = external_mod_vis.get(&prefix) else {
            return false;
        };
        if children.get(seg).copied() != Some(true) {
            return false;
        }
        prefix.push(seg.clone());
    }
    true
}

fn collect_root_reexports(lib_file: &syn::File) -> RootReexports {
    let mut out = RootReexports::default();
    for item in &lib_file.items {
        if let syn::Item::Use(u) = item
            && matches!(u.vis, syn::Visibility::Public(_))
            && !has_test_attr(&u.attrs)
        {
            let mut prefix = Vec::new();
            collect_use_tree(&u.tree, &mut prefix, &mut out);
        }
    }
    out
}

fn collect_use_tree(tree: &syn::UseTree, prefix: &mut Vec<String>, out: &mut RootReexports) {
    match tree {
        syn::UseTree::Path(p) => {
            let seg = p.ident.to_string();
            let skip = prefix.is_empty() && (seg == "crate" || seg == "self");
            if !skip {
                prefix.push(seg);
            }
            collect_use_tree(&p.tree, prefix, out);
            if !skip {
                prefix.pop();
            }
        }
        syn::UseTree::Name(n) => {
            let name = n.ident.to_string();
            if name == "self" {
                if let Some(last) = prefix.last().cloned() {
                    out.exact
                        .entry(RootReexports::key_for(prefix))
                        .or_default()
                        .insert(last);
                }
            } else {
                let mut full = prefix.clone();
                full.push(name.clone());
                out.exact
                    .entry(RootReexports::key_for(&full))
                    .or_default()
                    .insert(name);
            }
        }
        syn::UseTree::Rename(r) => {
            let orig = r.ident.to_string();
            let alias = r.rename.to_string();
            if alias == "_" {
                return;
            }
            if orig == "self" {
                if !prefix.is_empty() {
                    out.exact
                        .entry(RootReexports::key_for(prefix))
                        .or_default()
                        .insert(alias);
                }
            } else {
                let mut full = prefix.clone();
                full.push(orig);
                out.exact
                    .entry(RootReexports::key_for(&full))
                    .or_default()
                    .insert(alias);
            }
        }
        syn::UseTree::Glob(_) => {
            if !prefix.is_empty() {
                out.globs.insert(prefix.clone());
            }
        }
        syn::UseTree::Group(g) => {
            for item in &g.items {
                collect_use_tree(item, prefix, out);
            }
        }
    }
}

fn resolve_item_qualified_path(
    crate_name: &str,
    file_mods: &[String],
    inline_mods: &[String],
    item_name: &str,
    all_mods_pub: bool,
    reexports: &RootReexports,
) -> Option<String> {
    let mut mod_chain: Vec<String> = file_mods.to_vec();
    mod_chain.extend(inline_mods.iter().cloned());

    if mod_chain.is_empty() {
        return Some(format!("{crate_name}::{item_name}"));
    }

    let mut internal_path = mod_chain.clone();
    internal_path.push(item_name.to_owned());
    if let Some(exported) = reexports.resolve(&internal_path) {
        return Some(format!("{crate_name}::{exported}"));
    }

    if all_mods_pub {
        return Some(format!(
            "{crate_name}::{}::{item_name}",
            mod_chain.join("::")
        ));
    }

    None
}

fn resolve_preindexed_fn_qualified_path(
    crate_name: &str,
    file_mods: &[String],
    meta: &PreindexedFn,
    all_mods_pub: bool,
    reexports: &RootReexports,
    crate_type_decl_count: &BTreeMap<String, usize>,
    crate_pub_type_paths: &BTreeMap<String, BTreeSet<String>>,
) -> Option<String> {
    match &meta.owner_type {
        None => {
            if meta.owner_is_public != Some(true) {
                return None;
            }
            resolve_item_qualified_path(
                crate_name,
                file_mods,
                &meta.inline_mods,
                &meta.fn_name,
                all_mods_pub,
                reexports,
            )
        }
        Some(owner) => match meta.owner_is_public {
            Some(false) => None,
            Some(true) => {
                let owner_path = resolve_item_qualified_path(
                    crate_name,
                    file_mods,
                    &meta.inline_mods,
                    owner,
                    all_mods_pub,
                    reexports,
                )?;
                Some(format!("{owner_path}::{}", meta.fn_name))
            }
            None => {
                // Cross-file inherent `impl`: only emit when the crate defines this type
                // uniquely and that definition is proven publicly reachable.
                if crate_type_decl_count.get(owner).copied() != Some(1) {
                    return None;
                }
                let paths = crate_pub_type_paths.get(owner)?;
                if paths.len() != 1 {
                    return None;
                }
                let owner_path = paths.iter().next()?;
                Some(format!("{owner_path}::{}", meta.fn_name))
            }
        },
    }
}

// ---------------------------------------------------------------------------
// Per-file AST metadata collector (signatures, param counts, visibility)
// ---------------------------------------------------------------------------

struct FnMeta {
    fn_name: String,
    signature: String,
    param_count: usize,
    inline_mods: Vec<String>,
    inline_mods_all_pub: bool,
    owner_type: Option<String>,
    is_trait_impl: bool,
    /// `Some(true)` / `Some(false)` when owner visibility was resolved in the same file;
    /// `None` for cross-file inherent `impl`s resolved against the crate-wide type map.
    owner_is_public: Option<bool>,
}

struct TypeMeta {
    is_public: bool,
    inline_mods: Vec<String>,
    inline_mods_all_pub: bool,
}

#[derive(Default)]
struct FileMeta {
    fns: BTreeMap<(UnitKind, String, usize, usize), FnMeta>,
    types: BTreeMap<(u8, String, usize), TypeMeta>,
}

fn collect_file_meta(file: &syn::File) -> FileMeta {
    let mut collector = FileMetaVisitor {
        ctx: ItemPathContext::default(),
        inline_mods: Vec::new(),
        inline_mod_vis: Vec::new(),
        fn_depth: 0,
        impl_stack: Vec::new(),
        trait_stack: Vec::new(),
        local_type_vis: Vec::new(),
        meta: FileMeta::default(),
    };
    collector
        .local_type_vis
        .push(collect_scope_type_vis(&file.items));
    collector.visit_file(file);
    collector.meta
}

fn collect_scope_type_vis(items: &[syn::Item]) -> BTreeMap<String, bool> {
    let mut map = BTreeMap::new();
    for item in items {
        match item {
            syn::Item::Struct(s) if !has_test_attr(&s.attrs) => {
                map.insert(
                    s.ident.to_string(),
                    matches!(s.vis, syn::Visibility::Public(_)),
                );
            }
            syn::Item::Enum(e) if !has_test_attr(&e.attrs) => {
                map.insert(
                    e.ident.to_string(),
                    matches!(e.vis, syn::Visibility::Public(_)),
                );
            }
            syn::Item::Trait(t) if !has_test_attr(&t.attrs) => {
                map.insert(
                    t.ident.to_string(),
                    matches!(t.vis, syn::Visibility::Public(_)),
                );
            }
            _ => {}
        }
    }
    map
}

struct ImplFrame {
    is_trait_impl: bool,
    owner_type: String,
    owner_is_public: Option<bool>,
}

struct TraitFrame {
    name: String,
    is_public: bool,
}

struct FileMetaVisitor {
    ctx: ItemPathContext,
    inline_mods: Vec<String>,
    inline_mod_vis: Vec<bool>,
    fn_depth: usize,
    impl_stack: Vec<ImplFrame>,
    trait_stack: Vec<TraitFrame>,
    local_type_vis: Vec<BTreeMap<String, bool>>,
    meta: FileMeta,
}

impl ItemPathHost for FileMetaVisitor {
    fn item_path(&mut self) -> &mut ItemPathContext {
        &mut self.ctx
    }
}

impl FileMetaVisitor {
    fn inline_mods_all_pub(&self) -> bool {
        self.inline_mod_vis.iter().all(|&v| v)
    }

    fn owner_is_public_in_scope(&self, owner: &str) -> Option<bool> {
        for scope in self.local_type_vis.iter().rev() {
            if let Some(&is_pub) = scope.get(owner) {
                return Some(is_pub);
            }
        }
        None
    }
}

fn clean_impl_owner_name(ty: &syn::Type) -> String {
    if let syn::Type::Path(tp) = ty
        && tp.qself.is_none()
        && let Some(last) = tp.path.segments.last()
    {
        return last.ident.to_string();
    }
    compact_tokens(ty)
}

impl<'ast> Visit<'ast> for FileMetaVisitor {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        self.inline_mods.push(node.ident.to_string());
        self.inline_mod_vis
            .push(matches!(node.vis, syn::Visibility::Public(_)));
        let scope_types = node
            .content
            .as_ref()
            .map(|(_, items)| collect_scope_type_vis(items))
            .unwrap_or_default();
        self.local_type_vis.push(scope_types);
        self.with_mod(node, |v| syn::visit::visit_item_mod(v, node));
        self.local_type_vis.pop();
        self.inline_mod_vis.pop();
        self.inline_mods.pop();
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        let site = self.ctx.fn_site(&node.attrs, &node.sig.ident);
        let start_line = node.sig.ident.span().start().line;
        let end_line = node
            .block
            .brace_token
            .span
            .close()
            .end()
            .line
            .max(start_line);
        if self.fn_depth == 0 {
            self.meta.fns.insert(
                (
                    UnitKind::Function,
                    site.symbol.clone(),
                    start_line,
                    end_line,
                ),
                FnMeta {
                    fn_name: node.sig.ident.to_string(),
                    signature: render_compact_signature(&node.sig),
                    param_count: node.sig.inputs.len(),
                    inline_mods: self.inline_mods.clone(),
                    inline_mods_all_pub: self.inline_mods_all_pub(),
                    owner_type: None,
                    is_trait_impl: false,
                    owner_is_public: Some(true),
                },
            );
        }
        self.fn_depth += 1;
        self.with_fn(site, |v| syn::visit::visit_item_fn(v, node));
        self.fn_depth -= 1;
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        let owner_type = clean_impl_owner_name(&node.self_ty);
        let owner_is_public = self.owner_is_public_in_scope(&owner_type);
        self.impl_stack.push(ImplFrame {
            is_trait_impl: node.trait_.is_some(),
            owner_type,
            owner_is_public,
        });
        self.with_impl(node, |v| syn::visit::visit_item_impl(v, node));
        self.impl_stack.pop();
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        let site = self.ctx.method_site(&node.attrs, &node.sig.ident);
        let start_line = node.sig.ident.span().start().line;
        let end_line = node
            .block
            .brace_token
            .span
            .close()
            .end()
            .line
            .max(start_line);
        if self.fn_depth == 0
            && let Some(frame) = self.impl_stack.last()
        {
            self.meta.fns.insert(
                (UnitKind::Method, site.symbol.clone(), start_line, end_line),
                FnMeta {
                    fn_name: node.sig.ident.to_string(),
                    signature: render_compact_signature(&node.sig),
                    param_count: node.sig.inputs.len(),
                    inline_mods: self.inline_mods.clone(),
                    inline_mods_all_pub: self.inline_mods_all_pub(),
                    owner_type: Some(frame.owner_type.clone()),
                    is_trait_impl: frame.is_trait_impl,
                    owner_is_public: frame.owner_is_public,
                },
            );
        }
        self.fn_depth += 1;
        self.with_fn(site, |v| syn::visit::visit_impl_item_fn(v, node));
        self.fn_depth -= 1;
    }

    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        let is_public = self.fn_depth == 0 && matches!(node.vis, syn::Visibility::Public(_));
        self.meta.types.insert(
            (
                type_kind_rank(TypeDeclKind::Trait),
                node.ident.to_string(),
                node.ident.span().start().line,
            ),
            TypeMeta {
                is_public,
                inline_mods: self.inline_mods.clone(),
                inline_mods_all_pub: self.inline_mods_all_pub(),
            },
        );
        self.trait_stack.push(TraitFrame {
            name: node.ident.to_string(),
            is_public,
        });
        self.with_trait(node, |v| syn::visit::visit_item_trait(v, node));
        self.trait_stack.pop();
    }

    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        let Some(body) = &node.default else {
            return;
        };
        let site = self.ctx.method_site(&node.attrs, &node.sig.ident);
        let start_line = node.sig.ident.span().start().line;
        let end_line = body.brace_token.span.close().end().line.max(start_line);
        if self.fn_depth == 0
            && let Some(frame) = self.trait_stack.last()
        {
            self.meta.fns.insert(
                (UnitKind::Method, site.symbol.clone(), start_line, end_line),
                FnMeta {
                    fn_name: node.sig.ident.to_string(),
                    signature: render_compact_signature(&node.sig),
                    param_count: node.sig.inputs.len(),
                    inline_mods: self.inline_mods.clone(),
                    inline_mods_all_pub: self.inline_mods_all_pub(),
                    owner_type: Some(frame.name.clone()),
                    is_trait_impl: false,
                    owner_is_public: Some(frame.is_public),
                },
            );
        }
        self.fn_depth += 1;
        self.with_fn(site, |v| syn::visit::visit_trait_item_fn(v, node));
        self.fn_depth -= 1;
    }

    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        let is_public = self.fn_depth == 0 && matches!(node.vis, syn::Visibility::Public(_));
        self.meta.types.insert(
            (
                type_kind_rank(TypeDeclKind::Struct),
                node.ident.to_string(),
                node.ident.span().start().line,
            ),
            TypeMeta {
                is_public,
                inline_mods: self.inline_mods.clone(),
                inline_mods_all_pub: self.inline_mods_all_pub(),
            },
        );
    }

    fn visit_item_enum(&mut self, node: &'ast syn::ItemEnum) {
        let is_public = self.fn_depth == 0 && matches!(node.vis, syn::Visibility::Public(_));
        self.meta.types.insert(
            (
                type_kind_rank(TypeDeclKind::Enum),
                node.ident.to_string(),
                node.ident.span().start().line,
            ),
            TypeMeta {
                is_public,
                inline_mods: self.inline_mods.clone(),
                inline_mods_all_pub: self.inline_mods_all_pub(),
            },
        );
    }
}

/// Render a `syn::Signature` into a compact, readable single-line Rust signature.
fn render_compact_signature(sig: &syn::Signature) -> String {
    let mut out = String::new();
    if sig.constness.is_some() {
        out.push_str("const ");
    }
    if sig.asyncness.is_some() {
        out.push_str("async ");
    }
    if sig.unsafety.is_some() {
        out.push_str("unsafe ");
    }
    out.push_str("fn ");
    out.push_str(&sig.ident.to_string());
    if !sig.generics.params.is_empty() {
        out.push('<');
        let params: Vec<String> = sig
            .generics
            .params
            .iter()
            .map(render_compact_tokens)
            .collect();
        out.push_str(&params.join(", "));
        out.push('>');
    }
    out.push('(');
    let inputs: Vec<String> = sig.inputs.iter().map(render_compact_tokens).collect();
    out.push_str(&inputs.join(", "));
    out.push(')');
    if let syn::ReturnType::Type(_, ty) = &sig.output {
        out.push_str(" -> ");
        out.push_str(&render_compact_tokens(ty));
    }
    if let Some(where_clause) = &sig.generics.where_clause {
        out.push(' ');
        out.push_str(&render_compact_tokens(where_clause));
    }
    out
}

fn render_compact_tokens<T: ToTokens>(node: &T) -> String {
    let mut out = String::new();
    format_stream(node.to_token_stream(), &mut out);
    out
}

fn format_stream(stream: TokenStream, out: &mut String) {
    let tokens: Vec<TokenTree> = stream.into_iter().collect();
    for (i, tt) in tokens.iter().enumerate() {
        match tt {
            TokenTree::Group(g) => {
                let (open, close) = match g.delimiter() {
                    Delimiter::Parenthesis => ("(", ")"),
                    Delimiter::Brace => ("{", "}"),
                    Delimiter::Bracket => ("[", "]"),
                    Delimiter::None => ("", ""),
                };
                if matches!(g.delimiter(), Delimiter::Bracket | Delimiter::Parenthesis)
                    && out.ends_with("mut")
                {
                    out.push(' ');
                }
                out.push_str(open);
                format_stream(g.stream(), out);
                out.push_str(close);
            }
            TokenTree::Ident(id) => {
                let text = id.to_string();
                let need_space = needs_space_before_ident(out);
                if need_space {
                    out.push(' ');
                }
                out.push_str(&text);
            }
            TokenTree::Literal(lit) => {
                if needs_space_before_ident(out) {
                    out.push(' ');
                }
                out.push_str(&lit.to_string());
            }
            TokenTree::Punct(p) => {
                let ch = p.as_char();
                let prev_is_colon = out.ends_with(':');
                let next_is_colon = matches!(
                    tokens.get(i + 1),
                    Some(TokenTree::Punct(next)) if next.as_char() == ':'
                );
                let next_is_gt = matches!(
                    tokens.get(i + 1),
                    Some(TokenTree::Punct(next)) if next.as_char() == '>'
                );
                match ch {
                    ':' if prev_is_colon || next_is_colon => out.push(':'),
                    ':' => {
                        out.push(':');
                        out.push(' ');
                    }
                    ',' => {
                        out.push(',');
                        out.push(' ');
                    }
                    '-' if next_is_gt => {
                        if !out.is_empty() && !out.ends_with(' ') {
                            out.push(' ');
                        }
                        out.push('-');
                    }
                    '>' if out.ends_with('-') => {
                        out.push('>');
                        out.push(' ');
                    }
                    '+' => {
                        if !out.is_empty() && !out.ends_with(' ') {
                            out.push(' ');
                        }
                        out.push('+');
                        out.push(' ');
                    }
                    _ => out.push(ch),
                }
            }
        }
    }
}

fn needs_space_before_ident(out: &str) -> bool {
    let Some(last) = out.chars().last() else {
        return false;
    };
    last.is_ascii_alphanumeric() || last == '_' || last == '>'
}

#[cfg(test)]
mod tests {
    use super::*;

    const CONTENT_IDENTITY_LIB: &str = r#"
mod hex;

pub use hex::{hex_nibble, is_blake3_hex, is_prefixed_blake3};

fn private_internal_helper(b: u8) -> bool {
    b.is_ascii_digit() || (b'a'..=b'f').contains(&b)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContentDigest {
    pub algorithm: String,
    pub hex: String,
}

#[cfg(test)]
mod tests {
    pub fn test_only_helper(b: u8) -> Option<u8> {
        match b {
            b'0'..=b'9' => Some(b - b'0'),
            _ => None,
        }
    }
}
"#;

    const CONTENT_IDENTITY_HEX: &str = r#"
pub fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}

pub fn is_prefixed_blake3(s: &str, prefix: &str) -> bool {
    s.strip_prefix(prefix)
        .is_some_and(|rest| rest.len() == 64 && rest.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()))
}

pub fn unexported_in_private_mod(x: u8) -> u8 {
    x.wrapping_add(1)
}
"#;

    const SECRET_SCREEN_LIB: &str = r#"
pub fn is_secret_value(s: &str) -> bool {
    let trimmed = s.trim();
    trimmed.starts_with("sk-")
        || trimmed.starts_with("ghp_")
        || trimmed.starts_with("AIza")
}

pub fn is_tiny_flag(x: u8) -> bool {
    x == 1
}
"#;

    fn sample_inputs() -> Vec<LeafCrateInput> {
        vec![
            LeafCrateInput {
                crate_name: "content_identity_core".to_owned(),
                package_name: "content-identity-core".to_owned(),
                repo: "content-identity-core".to_owned(),
                files: vec![
                    ("src/lib.rs".to_owned(), CONTENT_IDENTITY_LIB.to_owned()),
                    ("src/hex.rs".to_owned(), CONTENT_IDENTITY_HEX.to_owned()),
                ],
            },
            LeafCrateInput {
                crate_name: "secret_screen_core".to_owned(),
                package_name: "secret-screen-core".to_owned(),
                repo: "secret-screen-core".to_owned(),
                files: vec![("src/lib.rs".to_owned(), SECRET_SCREEN_LIB.to_owned())],
            },
        ]
    }

    #[test]
    fn builds_index_with_reexports_and_excludes_private_and_test_helpers() {
        let index = FleetLeafIndex::build(&sample_inputs(), &AnalysisConfig::default());
        assert_eq!(index.schema_version, FLEET_INDEX_SCHEMA_VERSION);
        assert_eq!(index.crates.len(), 2);

        let paths: Vec<&str> = index
            .entries
            .iter()
            .map(|e| e.qualified_path.as_str())
            .collect();
        assert_eq!(
            paths,
            vec![
                "content_identity_core::hex_nibble",
                "content_identity_core::is_blake3_hex",
                "content_identity_core::is_prefixed_blake3",
                "secret_screen_core::is_secret_value",
                "secret_screen_core::is_tiny_flag",
            ]
        );
        // Private helper, test-only helper, and unexported item in private mod are excluded.
        assert!(!paths.iter().any(|p| p.contains("private_internal_helper")));
        assert!(!paths.iter().any(|p| p.contains("test_only_helper")));
        assert!(
            !paths
                .iter()
                .any(|p| p.contains("unexported_in_private_mod"))
        );

        let hex = index
            .entries
            .iter()
            .find(|e| e.fn_name == "hex_nibble")
            .expect("hex_nibble indexed");
        assert_eq!(hex.param_count, 1);
        assert_eq!(hex.signature, "fn hex_nibble(b: u8) -> Option<u8>");

        let prefixed = index
            .entries
            .iter()
            .find(|e| e.fn_name == "is_prefixed_blake3")
            .expect("is_prefixed_blake3 indexed");
        assert_eq!(prefixed.param_count, 2);
        assert_eq!(
            prefixed.signature,
            "fn is_prefixed_blake3(s: &str, prefix: &str) -> bool"
        );

        assert_eq!(index.type_entries.len(), 1);
        assert_eq!(
            index.type_entries[0].qualified_path,
            "content_identity_core::ContentDigest"
        );
    }

    #[test]
    fn json_round_trip_preserves_index_and_rejects_bad_schema_version() {
        let index = FleetLeafIndex::build(&sample_inputs(), &AnalysisConfig::default());
        let bytes = index.to_json_bytes().expect("serialize succeeds");
        let restored = FleetLeafIndex::from_json_bytes(&bytes).expect("deserialize succeeds");
        assert_eq!(index, restored);

        // Lookup tables are active immediately after deserialization.
        let cfg = AnalysisConfig::default();
        let cand_src = r#"
            fn local_hex_nibble(byte: u8) -> Option<u8> {
                match byte {
                    b'0'..=b'9' => Some(byte - b'0'),
                    b'a'..=b'f' => Some(byte - b'a' + 10),
                    b'A'..=b'F' => Some(byte - b'A' + 10),
                    _ => None,
                }
            }
        "#;
        let extracted = extract_source_for_fleet_query(cand_src, &cfg).expect("parses");
        let hits = restored.query_extraction("cairn", &extracted, &cfg);
        assert_eq!(hits.len(), 1);
        assert_eq!(
            hits[0].best_match.entry.qualified_path,
            "content_identity_core::hex_nibble"
        );
        assert_eq!(
            hits[0].best_match.match_kind,
            ExactMatchKind::ExactNormalizedAst
        );

        // Invalid schema_version is rejected cleanly.
        let mut bad: serde_json::Value = serde_json::from_slice(&bytes).expect("valid JSON value");
        bad["schema_version"] = serde_json::json!(999);
        let bad_bytes = serde_json::to_vec(&bad).expect("re-serialize");
        let err = FleetLeafIndex::from_json_bytes(&bad_bytes).expect_err("must reject bad schema");
        assert!(err.contains("schema_version"), "{err}");
    }

    #[test]
    fn build_is_independent_of_crate_and_file_input_order() {
        let forward_inputs = sample_inputs();
        let mut reversed_inputs = sample_inputs();
        reversed_inputs.reverse();
        for inp in &mut reversed_inputs {
            inp.files.reverse();
        }
        let cfg = AnalysisConfig::default();
        let fwd = FleetLeafIndex::build(&forward_inputs, &cfg);
        let rev = FleetLeafIndex::build(&reversed_inputs, &cfg);
        assert_eq!(fwd, rev);
        assert_eq!(
            fwd.to_json_bytes().expect("fwd json"),
            rev.to_json_bytes().expect("rev json")
        );
    }

    #[test]
    fn pub_submodule_without_reexport_keeps_module_qualified_path() {
        let input = LeafCrateInput {
            crate_name: "my_leaf".to_owned(),
            package_name: "my-leaf".to_owned(),
            repo: "my-leaf".to_owned(),
            files: vec![
                ("src/lib.rs".to_owned(), "pub mod hex;".to_owned()),
                (
                    "src/hex.rs".to_owned(),
                    "pub fn hex_nibble(b: u8) -> Option<u8> { match b { b'0'..=b'9' => Some(b - b'0'), _ => None } }".to_owned(),
                ),
            ],
        };
        let index = FleetLeafIndex::build(&[input], &AnalysisConfig::default());
        assert_eq!(index.entries.len(), 1);
        assert_eq!(index.entries[0].qualified_path, "my_leaf::hex::hex_nibble");
    }

    #[test]
    fn self_repo_is_excluded_from_queries() {
        let index = FleetLeafIndex::build(&sample_inputs(), &AnalysisConfig::default());
        let cfg = AnalysisConfig::default();
        let extracted = extract_source_for_fleet_query(CONTENT_IDENTITY_HEX, &cfg).expect("parses");
        assert!(
            index
                .query_extraction("content-identity-core", &extracted, &cfg)
                .is_empty()
        );
        assert!(
            index
                .query_extraction("OnixResearch/content-identity-core", &extracted, &cfg)
                .is_empty()
        );
        assert!(
            index
                .query_extraction("content_identity_core", &extracted, &cfg)
                .is_empty()
        );
    }

    #[test]
    fn inherent_pub_methods_are_indexed_while_trait_and_private_impls_are_skipped() {
        let input = LeafCrateInput {
            crate_name: "digest_core".to_owned(),
            package_name: "digest-core".to_owned(),
            repo: "digest-core".to_owned(),
            files: vec![
                (
                    "src/lib.rs".to_owned(),
                    "mod model;\npub use model::Digest;".to_owned(),
                ),
                (
                    "src/model.rs".to_owned(),
                    r#"
pub struct Digest {
    pub raw: String,
    pub len: usize,
}

impl Digest {
    pub fn parse_hex(input: &str) -> Option<Self> {
        if input.len() == 64 && input.bytes().all(|b| b.is_ascii_hexdigit()) {
            Some(Self { raw: input.to_owned(), len: 64 })
        } else {
            None
        }
    }
}

impl Default for Digest {
    fn default() -> Self {
        Self { raw: String::new(), len: 0 }
    }
}

struct PrivateState {
    count: usize,
    flag: bool,
}

impl PrivateState {
    pub fn reset(&mut self) {
        self.count = 0;
        self.flag = false;
    }
}
"#
                    .to_owned(),
                ),
            ],
        };
        let index = FleetLeafIndex::build(&[input], &AnalysisConfig::default());
        let paths: Vec<&str> = index
            .entries
            .iter()
            .map(|e| e.qualified_path.as_str())
            .collect();
        assert_eq!(paths, vec!["digest_core::Digest::parse_hex"]);
        assert_eq!(index.entries[0].unit_kind, UnitKind::Method);
        assert_eq!(index.entries[0].fn_name, "parse_hex");
        assert_eq!(index.type_entries.len(), 1);
        assert_eq!(index.type_entries[0].qualified_path, "digest_core::Digest");
    }

    #[test]
    fn parse_lib_target_handles_defaults_custom_name_path_and_autolib_false() {
        let default_target = parse_lib_target(
            "[package]\nname = \"my-leaf\"\nversion = \"0.1.0\"\n",
            "my-leaf",
        )
        .expect("default target");
        assert_eq!(
            default_target,
            CargoLibTarget {
                crate_name: "my_leaf".to_owned(),
                lib_path: "src/lib.rs".to_owned(),
                explicit_lib: false,
            }
        );

        let custom = parse_lib_target(
            "[package]\nname = \"pkg-name\"\nversion = \"0.1.0\"\n\n[lib]\nname = \"custom-leaf\"\npath = \"./src/custom_entry.rs\"\n",
            "pkg-name",
        )
        .expect("custom target");
        assert_eq!(
            custom,
            CargoLibTarget {
                crate_name: "custom_leaf".to_owned(),
                lib_path: "src/custom_entry.rs".to_owned(),
                explicit_lib: true,
            }
        );

        let disabled = parse_lib_target(
            "[package]\nname = \"bin-only\"\nversion = \"0.1.0\"\nautolib = false\n",
            "bin-only",
        );
        assert!(disabled.is_none());

        // Explicit `[lib]` still works even when `autolib = false`.
        let explicit_override = parse_lib_target(
            "[package]\nname = \"explicit\"\nversion = \"0.1.0\"\nautolib = false\n\n[lib]\nname = \"explicit_lib\"\n",
            "explicit",
        )
        .expect("explicit [lib] overrides autolib = false");
        assert_eq!(explicit_override.crate_name, "explicit_lib");
        assert_eq!(explicit_override.lib_path, "src/lib.rs");

        assert!(parse_lib_target("not valid = [toml", "broken").is_none());
    }

    #[test]
    fn crate_without_lib_root_fails_closed_for_submodules() {
        let bin_only = LeafCrateInput {
            crate_name: "cli_tool".to_owned(),
            package_name: "cli-tool".to_owned(),
            repo: "cli-tool".to_owned(),
            files: vec![
                (
                    "src/main.rs".to_owned(),
                    "mod helpers; fn main() { let _ = helpers::compute(1, 2); }".to_owned(),
                ),
                (
                    "src/helpers.rs".to_owned(),
                    r#"
pub fn compute(a: usize, b: usize) -> usize {
    let sum = a.wrapping_add(b);
    sum.wrapping_mul(31).wrapping_add(7)
}

pub struct CliConfig {
    pub verbose: bool,
    pub retries: usize,
}
"#
                    .to_owned(),
                ),
            ],
        };
        let index = FleetLeafIndex::build(&[bin_only], &AnalysisConfig::default());
        assert!(index.entries.is_empty(), "{:?}", index.entries);
        assert!(index.type_entries.is_empty(), "{:?}", index.type_entries);
    }

    #[test]
    fn cross_file_inherent_impl_excludes_private_or_unexported_owners_and_keeps_public_ones() {
        let input = LeafCrateInput {
            crate_name: "split_core".to_owned(),
            package_name: "split-core".to_owned(),
            repo: "split-core".to_owned(),
            files: vec![
                (
                    "src/lib.rs".to_owned(),
                    "mod types;\nmod hidden;\nmod methods;\npub use types::PublicToken;\n"
                        .to_owned(),
                ),
                (
                    "src/types.rs".to_owned(),
                    r#"
pub struct PublicToken {
    pub raw: String,
    pub version: u32,
}

struct PrivateToken {
    raw: String,
    version: u32,
}
"#
                    .to_owned(),
                ),
                (
                    "src/hidden.rs".to_owned(),
                    r#"
pub struct HiddenPub {
    pub raw: String,
    pub version: u32,
}
"#
                    .to_owned(),
                ),
                (
                    "src/methods.rs".to_owned(),
                    r#"
use crate::types::{PublicToken, PrivateToken};
use crate::hidden::HiddenPub;

impl PublicToken {
    pub fn normalized_len(&self) -> usize {
        self.raw.trim().len().wrapping_add(self.version as usize)
    }
}

impl PrivateToken {
    pub fn normalized_len(&self) -> usize {
        self.raw.trim().len().wrapping_add(self.version as usize)
    }
}

impl HiddenPub {
    pub fn normalized_len(&self) -> usize {
        self.raw.trim().len().wrapping_add(self.version as usize)
    }
}

impl UnknownOwner {
    pub fn normalized_len(&self) -> usize {
        1usize.wrapping_add(2).wrapping_add(3).wrapping_add(4)
    }
}
"#
                    .to_owned(),
                ),
            ],
        };
        let index = FleetLeafIndex::build(&[input], &AnalysisConfig::default());
        let paths: Vec<&str> = index
            .entries
            .iter()
            .map(|e| e.qualified_path.as_str())
            .collect();
        assert_eq!(paths, vec!["split_core::PublicToken::normalized_len"]);
    }

    #[test]
    fn build_with_lib_paths_supports_custom_lib_root_and_submodules() {
        let input = LeafCrateInput {
            crate_name: "custom_leaf".to_owned(),
            package_name: "custom-leaf-pkg".to_owned(),
            repo: "custom-leaf-pkg".to_owned(),
            files: vec![
                (
                    "src/custom_entry.rs".to_owned(),
                    r#"
mod inner;
pub use inner::parse_hex_nibble;
pub fn check_prefix(s: &str) -> bool {
    let t = s.trim();
    t.len() >= 8 && t.starts_with("onix_")
}
"#
                    .to_owned(),
                ),
                (
                    "src/inner.rs".to_owned(),
                    r#"
pub fn parse_hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None,
    }
}
"#
                    .to_owned(),
                ),
            ],
        };
        let index = FleetLeafIndex::build_with_lib_paths(
            &[(&input, Some("src/custom_entry.rs"))],
            &AnalysisConfig::default(),
        );
        let paths: Vec<&str> = index
            .entries
            .iter()
            .map(|e| e.qualified_path.as_str())
            .collect();
        assert_eq!(
            paths,
            vec!["custom_leaf::check_prefix", "custom_leaf::parse_hex_nibble",]
        );
    }

    #[test]
    fn trivial_inherent_method_getters_are_excluded_while_substantial_methods_and_tiny_fns_remain()
    {
        let input = LeafCrateInput {
            crate_name: "domain_leaf".to_owned(),
            package_name: "domain-leaf".to_owned(),
            repo: "domain-leaf".to_owned(),
            files: vec![(
                "src/lib.rs".to_owned(),
                r#"
pub struct Domain(String);

impl Domain {
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    pub fn validate_label(&self, min_len: usize) -> bool {
        let s = self.0.as_str();
        s.len() >= min_len
            && s.bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
    }
}

pub fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None,
    }
}
"#
                .to_owned(),
            )],
        };
        let index = FleetLeafIndex::build(&[input], &AnalysisConfig::default());
        let paths: Vec<&str> = index
            .entries
            .iter()
            .map(|e| e.qualified_path.as_str())
            .collect();
        assert!(
            !paths.contains(&"domain_leaf::Domain::as_str"),
            "trivial &self getter should not be indexed: {paths:?}"
        );
        assert!(
            paths.contains(&"domain_leaf::Domain::validate_label"),
            "substantial inherent method should be indexed: {paths:?}"
        );
        assert!(
            paths.contains(&"domain_leaf::hex_nibble"),
            "small free function should still be indexed: {paths:?}"
        );
    }

    #[test]
    fn indexes_and_queries_lean_defs_theorem_statements_and_structures() {
        let leaf = LeafCrateInput {
            crate_name: "vermilion_vstd".to_owned(),
            package_name: "vermilion-vstd".to_owned(),
            repo: "vermilion".to_owned(),
            files: vec![(
                "lean/Vstd/Seq.lean".to_owned(),
                concat!(
                    "structure SliceView where\n",
                    "  base : Nat\n",
                    "  len : Nat\n",
                    "  cap : Nat\n\n",
                    "def clampIndex (xs : List Int) (limit : Int) : Int :=\n",
                    "  let acc := xs.foldl (fun s x => if x > limit then s + limit else s + x) 0\n",
                    "  if acc > 0 then acc else limit\n\n",
                    "theorem clamp_nonneg (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) : a + b ≤ b + c + c := by\n",
                    "  omega\n",
                )
                .to_owned(),
            )],
        };
        let cfg = AnalysisConfig {
            min_fn_tokens: 10,
            ..AnalysisConfig::default()
        };
        let index = FleetLeafIndex::build(&[leaf], &cfg);
        assert!(
            index
                .entries
                .iter()
                .any(|e| e.fn_name == "clampIndex" && e.source_path == "lean/Vstd/Seq.lean"),
            "expected Lean def indexed: {:?}",
            index.entries
        );
        let stmt_entry = index
            .entries
            .iter()
            .find(|e| e.fn_name == "clamp_nonneg#statement")
            .unwrap_or_else(|| panic!("expected Lean #statement indexed: {:?}", index.entries));
        assert!(
            stmt_entry
                .signature
                .starts_with("lean clamp_nonneg#statement := theorem clamp_nonneg"),
            "expected bounded theorem body stored in #statement signature: {}",
            stmt_entry.signature
        );
        assert!(
            index.type_entries.iter().any(|t| t.name == "SliceView"),
            "expected Lean structure indexed: {:?}",
            index.type_entries
        );

        let candidate = concat!(
            "def boundIdx (items : List Int) (bound : Int) : Int :=\n",
            "  let total := items.foldl (fun t y => if y > bound then t + bound else t + y) 0\n",
            "  if total > 0 then total else bound\n",
        );
        let extracted = extract_source_for_fleet_query_for_language(
            crate::lang::SourceLanguage::Lean,
            candidate,
            &cfg,
        )
        .expect("lean query extraction");
        let hits = index.query_extraction("lean/App.lean", &extracted, &cfg);
        assert!(
            hits.iter()
                .any(|h| h.best_match.entry.fn_name == "clampIndex"),
            "expected Lean fleet query match: {hits:?}"
        );
    }

    #[test]
    fn normalize_rel_path_and_truncate_utf8_bytes_behave_deterministically() {
        assert_eq!(normalize_rel_path("././src\\lib.rs"), "src/lib.rs");
        assert_eq!(normalize_rel_path("src/mod.rs"), "src/mod.rs");

        assert_eq!(truncate_utf8_bytes("hello", 10), "hello");
        assert_eq!(truncate_utf8_bytes("hello", 5), "hello");
        assert_eq!(truncate_utf8_bytes("hello", 0), "");

        // 4-byte emoji repeated; boundary must never split a char and must stay <= max_bytes.
        let emojis = "🦀".repeat(20);
        let truncated = truncate_utf8_bytes(&emojis, 25);
        assert!(truncated.len() <= 25);
        assert!(truncated.ends_with("\n... [truncated]"));
        assert!(truncated.starts_with("🦀🦀"));

        // When max_bytes <= suffix len, truncate cleanly without suffix.
        let small = truncate_utf8_bytes(&emojis, 6);
        assert!(small.len() <= 6);
        assert_eq!(small, "🦀");
    }

    #[test]
    fn ir_enriched_fleet_index_round_trips_and_loads_legacy_json() {
        let input = LeafCrateInput {
            crate_name: "content_identity_core".to_owned(),
            package_name: "content-identity-core".to_owned(),
            repo: "content-identity-core".to_owned(),
            files: vec![(
                "src/lib.rs".to_owned(),
                r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#
                .to_owned(),
            )],
        };
        let index = FleetLeafIndex::build(&[input], &AnalysisConfig::default());
        assert_eq!(index.entries.len(), 1);
        let entry = &index.entries[0];
        assert!(entry.algo_hash.is_some(), "expected algo_hash on pure fn");
        assert!(
            entry.canonical_ir.is_some(),
            "expected canonical_ir on pure fn"
        );
        assert_eq!(entry.signature_key.as_deref(), Some("(&str) -> Bool"));
        assert_eq!(entry.param_count, 1);

        // Round-trip via JSON preserves IR metadata.
        let bytes = index.to_json_bytes().expect("serialize IR-enriched index");
        let restored = FleetLeafIndex::from_json_bytes(&bytes).expect("deserialize");
        assert_eq!(restored, index);

        // Legacy JSON without algo_hash/canonical_ir/signature_key still deserializes cleanly.
        let mut legacy_val: serde_json::Value =
            serde_json::from_slice(&bytes).expect("parse json value");
        let obj = legacy_val["entries"][0]
            .as_object_mut()
            .expect("entry object");
        obj.remove("algo_hash");
        obj.remove("canonical_ir");
        obj.remove("signature_key");
        let legacy_bytes = serde_json::to_vec(&legacy_val).expect("serialize legacy json");
        let legacy_index =
            FleetLeafIndex::from_json_bytes(&legacy_bytes).expect("deserialize legacy");
        assert_eq!(legacy_index.entries.len(), 1);
        assert_eq!(legacy_index.entries[0].algo_hash, None);
        assert_eq!(legacy_index.entries[0].canonical_ir, None);
        assert_eq!(legacy_index.entries[0].signature_key, None);
        assert_eq!(legacy_index.entries[0].mir_hash, None);
        assert_eq!(legacy_index.entries[0].mir_summary, None);
    }

    #[test]
    fn enrich_fleet_index_with_mir_manifest_populates_mir_fields_and_skips_impure() {
        let input = LeafCrateInput {
            crate_name: "content_identity_core".to_owned(),
            package_name: "content-identity-core".to_owned(),
            repo: "content-identity-core".to_owned(),
            files: vec![(
                "src/lib.rs".to_owned(),
                r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub fn impure_helper(x: u64) -> u64 {
    let y = x.wrapping_add(1);
    y.wrapping_mul(2)
}
"#
                .to_owned(),
            )],
        };
        let mut index = FleetLeafIndex::build(&[input], &AnalysisConfig::default());
        assert_eq!(index.entries.len(), 2);

        let manifest_json = r#"{
  "schema_version": 1,
  "functions": [
    {
      "repo": "content-identity-core",
      "crate_name": "content-identity-core",
      "symbol": "content_identity_core::is_blake3_hex",
      "path": "src/lib.rs",
      "line": 1,
      "param_types": ["&str"],
      "return_type": "bool",
      "is_pure": true,
      "has_mut_ref": false,
      "normalized_mir_ops": [
        "_1 = len(_0)",
        "_2 = Eq(_1, 64)",
        "return _2"
      ]
    },
    {
      "repo": "content-identity-core",
      "crate_name": "content_identity_core",
      "symbol": "impure_helper",
      "path": "src/lib.rs",
      "line": 5,
      "param_types": ["u64"],
      "return_type": "u64",
      "is_pure": true,
      "has_mut_ref": false,
      "normalized_mir_ops": [
        "call std::io::stdout()",
        "return _0"
      ]
    }
  ]
}"#;

        let count = enrich_fleet_index_with_mir_manifest(&mut index, manifest_json)
            .expect("enrich with MIR manifest");
        assert_eq!(count, 1, "impure MIR summary must be rejected fail-closed");

        let b3 = index
            .entries
            .iter()
            .find(|e| e.fn_name == "is_blake3_hex")
            .expect("is_blake3_hex entry");
        assert!(b3.mir_hash.as_deref().is_some_and(|h| h.len() == 64));
        assert!(
            b3.mir_summary
                .as_deref()
                .is_some_and(|s| s.contains("(&str) -> bool") && s.contains("3 ops"))
        );

        let impure = index
            .entries
            .iter()
            .find(|e| e.fn_name == "impure_helper")
            .expect("impure_helper entry");
        assert_eq!(impure.mir_hash, None);
        assert_eq!(impure.mir_summary, None);

        // Round-trip via JSON preserves mir_hash and mir_summary.
        let bytes = index.to_json_bytes().expect("serialize");
        let restored = FleetLeafIndex::from_json_bytes(&bytes).expect("deserialize");
        assert_eq!(restored, index);
    }

    #[test]
    fn build_with_preindexed_rust_is_bit_for_bit_identical_to_build() {
        let src = r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#;
        let input = LeafCrateInput {
            crate_name: "content_identity_core".to_owned(),
            package_name: "content-identity-core".to_owned(),
            repo: "content-identity-core".to_owned(),
            files: vec![("src/lib.rs".to_owned(), src.to_owned())],
        };
        let cfg = AnalysisConfig::default();
        let direct = FleetLeafIndex::build(std::slice::from_ref(&input), &cfg);
        let pre = preindex_rust_file(
            src,
            effective_leaf_min_fn_tokens(&cfg),
            effective_leaf_min_method_tokens(&cfg),
            cfg.shingle_width,
        )
        .expect("preindex rust file");
        let mut cache = BTreeMap::new();
        cache.insert(blake3::hash(src.as_bytes()).to_hex().to_string(), pre);
        let from_cache =
            FleetLeafIndex::build_with_preindexed_rust(&[(&input, None)], &cfg, &cache);
        assert_eq!(
            direct.to_json_bytes().expect("direct json"),
            from_cache.to_json_bytes().expect("cached json")
        );
    }

    #[test]
    fn fleet_index_populates_transitive_effects_and_deserializes_legacy_entries() {
        let src = r#"
pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub fn load_config_bytes(path: &str) -> Vec<u8> {
    let raw = read_internal(path);
    if raw.is_empty() { Vec::new() } else { raw }
}

fn read_internal(path: &str) -> Vec<u8> {
    std::fs::read(path).unwrap_or_default()
}
"#;
        let input = LeafCrateInput {
            crate_name: "io_leaf".to_owned(),
            package_name: "io-leaf".to_owned(),
            repo: "io-leaf".to_owned(),
            files: vec![("src/lib.rs".to_owned(), src.to_owned())],
        };
        let index = FleetLeafIndex::build(&[input], &AnalysisConfig::default());

        let pure_entry = index
            .entries
            .iter()
            .find(|e| e.fn_name == "is_blake3_hex")
            .expect("pure entry");
        assert_eq!(pure_entry.effect_mask, crate::effect_index::EffectMask::PURE);
        assert_eq!(pure_entry.effect_witness, None);

        let impure_entry = index
            .entries
            .iter()
            .find(|e| e.fn_name == "load_config_bytes")
            .expect("impure entry");
        assert_ne!(
            impure_entry.effect_mask & crate::effect_index::EffectMask::FS,
            0
        );
        assert_eq!(
            impure_entry.effect_witness.as_deref(),
            Some("io_leaf::load_config_bytes -> read_internal -> std::fs::read")
        );

        let eff_map = index.effect_map();
        assert!(eff_map.contains_key("io_leaf::load_config_bytes"));

        // Verify backward compatibility: stripping `effect_mask` & `effect_witness` still loads cleanly.
        let mut val: serde_json::Value =
            serde_json::from_slice(&index.to_json_bytes().expect("json")).expect("parse");
        for item in val["entries"].as_array_mut().expect("entries") {
            let obj = item.as_object_mut().expect("object");
            obj.remove("effect_mask");
            obj.remove("effect_witness");
        }
        let legacy_bytes = serde_json::to_vec(&val).expect("legacy bytes");
        let legacy = FleetLeafIndex::from_json_bytes(&legacy_bytes).expect("load legacy");
        assert!(legacy.entries.iter().all(|e| e.effect_mask == 0));
        assert!(legacy.entries.iter().all(|e| e.effect_witness.is_none()));
    }
}
