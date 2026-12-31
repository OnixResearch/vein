//! `vein-core`: pure, zero-I/O Rust structural similarity and earned-abstraction seam finder.
//!
//! Designed so static analyzers like `OnixResearch/octet` can import `vein-core` directly
//! and feed already-parsed `syn::File` trees or `&str` sources with zero filesystem coupling.
//!
//! The crate reads no ambient input (no environment, clock, thread pool, or randomized
//! hasher): a report is a pure function of the configuration and the *set* of ingested
//! `(repo, path, source)` files, independent of ingestion order.

pub mod algo_equiv;
pub mod arch_seams;
pub mod blocks;
pub mod ca_store;
pub mod cairn;
pub mod cas_proof_cache;
pub mod cluster;
pub mod config;
pub mod derive_convergence;
pub mod diff_explain;
pub mod effect_index;
pub mod extract;
pub mod extract_dag;
pub mod fleet_index;
pub mod index;
pub mod intern;
pub mod lang;
pub(crate) mod macro_ast;
pub mod mneme;
pub mod mneme_guards;
pub mod nickel_drift;
pub mod nickel_rust_equiv;
pub mod normalize;
pub mod octet_api;
pub mod pqc_guard;
pub mod ratchet;
pub mod sarif;
pub mod schema_drift;
pub(crate) mod scope;
pub mod semantic;
pub mod semantic_drift;
pub mod store_promotions;
pub mod triple_kernel;
pub mod types;
pub mod unit_graph;
pub mod valence_cache;
pub mod workspace;

use std::collections::{BTreeMap, BTreeSet};

use crate::cluster::TypeShape as IndexedTypeShape;
use crate::index::{
    AnalysisConfig, AnalysisReport, CodeUnitRef, ScoreInput, score_index_with_input,
};
use crate::intern::compute_shingles_tokens;
use crate::normalize::{FileExtraction, extract_syn_file};

pub use crate::ca_store::{
    CA_STORE_MANIFEST_SCHEMA_V1, CaArtifactKind, CaBlobDigest, CaStoreRef, extraction_cache_key,
    verify_blob_bytes,
};
pub use crate::cas_proof_cache::{
    CA_BAO_CHUNK_GROUP_SIZE, CAS_FORMAT_CA_BAO_16K_V1, CAS_PROOF_CACHE_SCHEMA_V1, CasLookupOutcome,
    CasProofDigestInput, CasProofKeyInput, CasProofRecord, CasProofVerdict,
    EMPTY_CA_BAO_ROOT_BLAKE3, cas_entry_rel_path, compute_ca_bao_root_digest, compute_proof_digest,
    parse_and_verify_record,
};
pub use crate::cluster::{SeamCategory, SeamCluster, StructuralTypeCluster, TypeMemberRef};
pub use crate::derive_convergence::{
    AntiUnifyMode, AntiUnifyParameterizeRecipeV1, BisectHunksResult, CairnEvidenceTransferWitness,
    CampaignFrontierDedupKey, CertLogicalArtifact, EquivCertWitnessRecord,
    FleetConvergenceCandidate, FleetConvergencePlan, KamaciteAuditChainRecord, KilnClaimScope,
    MnemeTombstoneChainReceipt, RATCHET_STATUS_MONOTONIC, RATCHET_STATUS_REGRESSED, RatchetVerdict,
    RustNickelZeroDriftVerdict, SkippedClaimedScope, ThreeTierFingerprint, TransferQualification,
    VeinFloatingTipDerivationV1, VeinFloatingTipInput, VeinFloatingTipMode,
    WeakerRustNickelViolation, bisect_failing_hunks, build_atomic_mneme_tombstone_chain,
    distill_anti_unify_parameterize_recipe, evaluate_lyapunov_ratchet,
    plan_fleet_convergence_respecting_claims, verify_rust_nickel_zero_drift,
};
pub use crate::effect_index::{
    EffectMask, FnEffectSummary, TransitiveEffectResult, compute_transitive_effects, effect_names,
    extract_file_effects, extract_syn_file_effects, is_pure_scope_path, is_shell_scope_path,
    matches_explicit_pure_scope_path, parse_dylint_shell_source_scopes, suggest_onix_replacement,
};
pub use crate::fleet_index::{
    FLEET_INDEX_SCHEMA_VERSION, FleetCrateSummary, FleetExtractionMatch, FleetLeafEntry,
    FleetLeafIndex, FleetLeafMatch, FleetTypeEntry, FleetTypeMatch, LeafCrateInput,
    PreindexedRustFile, enrich_fleet_index_with_mir_manifest, preindex_rust_file,
};
pub use crate::index::{
    BlockDetectionPolicy, CloneMatch, CrossRepoPolicy, DepMatchScope, ExactMatchKind,
    REPORT_SCHEMA_VERSION, RepeatedType, SourceRole, TestPolicy, spans_overlap_same_file,
};
pub use crate::lang::SourceLanguage;
pub use crate::nickel_drift::{
    NickelContractDriftFinding, NickelContractDriftReport, NickelRegexContract,
    RegexLanguageComparison, compare_anchored_regex_languages, extract_nickel_regex_contracts,
    find_nickel_contract_drifts,
};
pub use crate::normalize::{TypeDecl, TypeDeclKind, UnitKind, Visibility};
pub use crate::pqc_guard::{
    DEPRECATED_CLASSICAL_CRYPTO_KIND, DEPRECATED_CLASSICAL_CRYPTO_RULE_ID,
    DeprecatedCryptoCategory, PQC_INTEROP_QUARANTINE_MARKER,
    builtin_deprecated_classical_crypto_rule, builtin_pqc_guard_pack,
    evaluate_deprecated_classical_crypto, is_cargo_manifest_path, is_interop_quarantine_path,
};
pub use crate::sarif::render_rust_nickel_drift_sarif;
pub use crate::store_promotions::{
    RECOMMENDED_ACTION_PROMOTE_STORE_NODE, STORE_PROMOTIONS_SCHEMA_V1, StorePromotionCandidate,
    StorePromotionManifest, StorePromotionSite, build_store_promotion_manifest,
};
pub use crate::triple_kernel::{
    PARANOID_ACCEPT_SENTINEL, TRIPLE_KERNEL_NANODA_STACK_BYTES, TRIPLE_KERNEL_PERMITTED_AXIOMS,
    TRIPLE_KERNEL_TRUST_MODEL, TripleKernelModuleReport, TripleKernelPolicy, TripleKernelReport,
};
pub use crate::types::TypeShape;
pub use crate::valence_cache::{
    ProvenanceBadges, VALENCE_CACHE_SCHEMA_V1, ValenceCacheEntry, ValenceProofCache,
};

/// Return `true` when the first 10 lines of `source` contain a standard code-generation
/// header marker (`@generated`, `Do not edit by hand`, `DO NOT EDIT`, `Generated by `).
///
/// Generated sources (such as Kamacite-generated `domain_types.rs` files) are skipped by
/// similarity indexing, algorithmic-equivalence indexing, and `vein guard` so they never
/// emit false-positive clone or drift findings.
pub fn is_generated_source(source: &str) -> bool {
    source.lines().take(10).any(|line| {
        line.contains("@generated")
            || line.contains("Do not edit by hand")
            || line.contains("DO NOT EDIT")
            || line.contains("Generated by ")
    })
}

/// Pure, zero-I/O syntax validation for a Rust source file via `syn::parse_file`.
pub fn validate_rust_syntax(source: &str) -> Result<(), String> {
    syn::parse_file(source)
        .map(|_| ())
        .map_err(|e| format!("Rust syntax error: {e}"))
}

/// Stateful, pure in-memory analyzer for cross-repo Rust structural similarity.
pub struct Analyzer {
    config: AnalysisConfig,
    files_indexed: usize,
    files_skipped_parse_error: usize,
    units: Vec<CodeUnitRef>,
    shingles: Vec<Vec<u64>>,
    type_repos: BTreeMap<String, BTreeSet<String>>,
    type_shapes: Vec<IndexedTypeShape>,
    repo_roles: BTreeMap<String, (SourceRole, Option<String>)>,
}

impl Analyzer {
    /// Construct a new analyzer with explicit configuration.
    pub fn new(config: AnalysisConfig) -> Self {
        Self {
            config,
            files_indexed: 0,
            files_skipped_parse_error: 0,
            units: Vec::new(),
            shingles: Vec::new(),
            type_repos: BTreeMap::new(),
            type_shapes: Vec::new(),
            repo_roles: BTreeMap::new(),
        }
    }

    /// Assign provenance role and optional package name for `repo`.
    ///
    /// May be called before or after ingesting files from `repo`; roles are also
    /// reconciled in [`Analyzer::finish`]. Unset repositories default to
    /// [`SourceRole::FirstParty`] with `package_name: None`.
    pub fn set_repo_role(&mut self, repo: &str, role: SourceRole, package_name: Option<String>) {
        self.repo_roles
            .insert(repo.to_owned(), (role, package_name));
    }

    /// Parse and ingest one Rust source string from `(repo, relative_path)`.
    pub fn ingest_source(&mut self, repo: &str, path: &str, source: &str) {
        self.ingest_source_for_language(SourceLanguage::Rust, repo, path, source);
    }

    /// Extract and ingest one `lang` source string from `(repo, relative_path)`.
    ///
    /// Rust sources that fail to parse count as parse errors; other languages always
    /// extract. For non-Rust languages, a test path ([`SourceLanguage::is_test_path`])
    /// marks every unit and type shape as test code.
    pub fn ingest_source_for_language(
        &mut self,
        lang: SourceLanguage,
        repo: &str,
        path: &str,
        source: &str,
    ) {
        if is_generated_source(source) {
            return;
        }
        match self.extract_source_for_language(lang, source) {
            Some(mut extracted) => {
                if lang != SourceLanguage::Rust && lang.is_test_path(path) {
                    lang::mark_all_test(&mut extracted);
                }
                self.ingest_extraction_in(Some(lang), repo, path, &extracted);
            }
            None => self.record_parse_error(),
        }
    }

    /// [`Analyzer::extract_source`] for any [`SourceLanguage`]: Rust, Lean, NSSA, C, and Go
    /// honor `block_detection`; other languages use their pure frontends with this analyzer's
    /// `min_fn_tokens`/`min_file_tokens`, and never return `None`.
    pub fn extract_source_for_language(
        &self,
        lang: SourceLanguage,
        source: &str,
    ) -> Option<FileExtraction> {
        match lang {
            SourceLanguage::Rust => self.extract_source(source),
            SourceLanguage::Lean
            | SourceLanguage::Nssa
            | SourceLanguage::C
            | SourceLanguage::Go => {
                let mut extracted = lang::extract_source_for_language(
                    lang,
                    source,
                    self.config.min_fn_tokens,
                    self.config.min_file_tokens,
                )?;
                if let BlockDetectionPolicy::Enabled { min_block_tokens } =
                    self.config.block_detection
                {
                    let blocks = match lang {
                        SourceLanguage::Lean => {
                            lang::lean::extract_lean_sub_blocks(source, min_block_tokens)
                        }
                        SourceLanguage::Nssa => {
                            lang::nssa::extract_nssa_sub_blocks(source, min_block_tokens)
                        }
                        SourceLanguage::C => {
                            lang::c::extract_c_sub_blocks(source, min_block_tokens)
                        }
                        SourceLanguage::Go => {
                            lang::go::extract_go_sub_blocks(source, min_block_tokens)
                        }
                        _ => Vec::new(),
                    };
                    extracted.units.extend(blocks);
                }
                Some(extracted)
            }
            _ => lang::extract_source_for_language(
                lang,
                source,
                self.config.min_fn_tokens,
                self.config.min_file_tokens,
            ),
        }
    }

    /// Ingest an elaborated Lean 4 `Lean.Expr` JSON export produced by
    /// [`crate::lang::lean_elab::LEAN_ELAB_DUMPER_SCRIPT`]. Returns the number of
    /// distinct Lean module paths ingested.
    pub fn ingest_elaborated_lean_json(&mut self, repo: &str, json: &str) -> Result<usize, String> {
        let by_path =
            lang::lean_elab::extract_elaborated_lean_json(json, self.config.min_fn_tokens)?;
        let count = by_path.len();
        for (path, mut extracted) in by_path {
            if SourceLanguage::Lean.is_test_path(&path) {
                lang::mark_all_test(&mut extracted);
            }
            self.ingest_extraction_in(Some(SourceLanguage::Lean), repo, &path, &extracted);
        }
        Ok(count)
    }

    /// Ingest an already-parsed `syn::File` (zero double-parsing when imported by `octet`).
    pub fn ingest_syn_file(
        &mut self,
        repo: &str,
        path: &str,
        file: &syn::File,
        total_lines: usize,
    ) {
        let extracted = self.extract_syn_file_with_config(file, total_lines);
        self.ingest_extraction_in(Some(SourceLanguage::Rust), repo, path, &extracted);
    }

    /// Parse and extract one source with this analyzer's configuration without ingesting
    /// it; `None` when the source does not parse. The result depends only on `source`,
    /// `min_fn_tokens`, `min_file_tokens`, and `block_detection`, so callers may cache it
    /// by content hash.
    pub fn extract_source(&self, source: &str) -> Option<FileExtraction> {
        let file = syn::parse_file(source).ok()?;
        Some(self.extract_syn_file_with_config(&file, source.lines().count()))
    }

    fn extract_syn_file_with_config(&self, file: &syn::File, total_lines: usize) -> FileExtraction {
        let mut extracted = extract_syn_file(
            file,
            total_lines,
            self.config.min_fn_tokens,
            self.config.min_file_tokens,
        );
        if let BlockDetectionPolicy::Enabled { min_block_tokens } = self.config.block_detection {
            extracted
                .units
                .extend(crate::blocks::extract_sub_blocks(file, min_block_tokens));
        }
        extracted
    }

    /// Count one file skipped because it failed to parse.
    pub fn record_parse_error(&mut self) {
        self.files_skipped_parse_error += 1;
    }

    /// Ingest a file extraction produced by [`Analyzer::extract_source`] (or restored from
    /// a cache keyed by the same configuration). Type shapes take their language from
    /// `path` ([`SourceLanguage::from_path`]).
    pub fn ingest_extraction(&mut self, repo: &str, path: &str, extracted: &FileExtraction) {
        self.ingest_extraction_in(SourceLanguage::from_path(path), repo, path, extracted);
    }

    fn ingest_extraction_in(
        &mut self,
        language: Option<SourceLanguage>,
        repo: &str,
        path: &str,
        extracted: &FileExtraction,
    ) {
        self.files_indexed += 1;
        for td in &extracted.type_decls {
            self.type_repos
                .entry(td.name.clone())
                .or_default()
                .insert(repo.to_owned());
        }
        let (role, package_name) = self
            .repo_roles
            .get(repo)
            .cloned()
            .unwrap_or((SourceRole::FirstParty, None));
        for ts in &extracted.type_shapes {
            let admitted = match self.config.test_policy {
                TestPolicy::ExcludeTests => !ts.is_test,
                TestPolicy::IncludeTests => true,
                TestPolicy::TestsOnly => ts.is_test,
            };
            if admitted {
                self.type_shapes.push(IndexedTypeShape {
                    repo: repo.to_owned(),
                    path: path.to_owned(),
                    name: ts.name.clone(),
                    line: ts.line,
                    kind: ts.kind,
                    shape_blake3: ts.shape_blake3.clone(),
                    canonical_signature: ts.canonical_signature.clone(),
                    field_count: ts.member_count,
                    serde_attrs: ts.serde_attrs.clone(),
                    language,
                    role,
                });
            }
        }
        for unit in &extracted.units {
            let sh = compute_shingles_tokens(&unit.normalized_tokens, self.config.shingle_width);
            if sh.len() < self.config.min_shared_shingles {
                continue;
            }
            self.units.push(CodeUnitRef {
                repo: repo.to_owned(),
                path: path.to_owned(),
                kind: unit.kind,
                symbol: unit.symbol_name.clone(),
                start_line: unit.start_line,
                end_line: unit.end_line,
                line_count: unit.line_count,
                token_count: unit.normalized_tokens.len(),
                blake3: unit.blake3_hex.clone(),
                strict_blake3: unit.strict_blake3.clone(),
                literal_blake3: unit.literal_blake3.clone(),
                is_test: unit.is_test,
                role,
                visibility: unit.visibility,
                package_name: package_name.clone(),
            });
            self.shingles.push(sh);
        }
    }

    /// Finalize indexing and compute ranked cross-repo similarity seams, clusters,
    /// repeated domain types, and structural type clusters.
    pub fn finish(mut self) -> AnalysisReport {
        if !self.repo_roles.is_empty() {
            for u in &mut self.units {
                if let Some((role, pkg)) = self.repo_roles.get(&u.repo) {
                    u.role = *role;
                    u.package_name = pkg.clone();
                }
            }
            for ts in &mut self.type_shapes {
                if let Some((role, _)) = self.repo_roles.get(&ts.repo) {
                    ts.role = *role;
                }
            }
        }
        let dep_only_repos: BTreeSet<String> = self
            .repo_roles
            .iter()
            .filter(|(_, (role, _))| role.is_dependency())
            .map(|(repo, _)| repo.clone())
            .collect();
        score_index_with_input(ScoreInput {
            units: &self.units,
            shingles: &self.shingles,
            type_repos: &self.type_repos,
            type_shapes: &self.type_shapes,
            dep_only_repos: &dep_only_repos,
            files_indexed: self.files_indexed,
            files_skipped_parse_error: self.files_skipped_parse_error,
            config: &self.config,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alpha_normalized_functions_match_across_repos_with_renamed_vars() {
        let src_a = r#"
            pub fn verify_digest(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {
                let mut acc = 0usize;
                for b in input_bytes {
                    acc = acc.wrapping_add(*b as usize);
                }
                if expected_hex.is_empty() {
                    return Err("empty".to_owned());
                }
                Ok(acc)
            }
        "#;
        let src_b = r#"
            pub fn check_hash(raw_data: &[u8], target_digest: &str) -> Result<usize, String> {
                let mut total = 0usize;
                for byte in raw_data {
                    total = total.wrapping_add(*byte as usize);
                }
                if target_digest.is_empty() {
                    return Err("missing".to_owned());
                }
                Ok(total)
            }
        "#;

        let cfg = AnalysisConfig {
            min_fn_tokens: 20,
            min_shared_shingles: 5,
            ..Default::default()
        };
        let mut analyzer = Analyzer::new(cfg);
        analyzer.ingest_source("repo-a", "src/a.rs", src_a);
        analyzer.ingest_source("repo-b", "src/b.rs", src_b);
        let report = analyzer.finish();

        assert_eq!(report.files_indexed, 2);
        assert_eq!(report.matches.len(), 1);
        assert_eq!(
            report.matches[0].exact_ast_match,
            ExactMatchKind::LiteralParameterized
        );
        assert!((report.matches[0].jaccard - 1.0).abs() < 1e-9);
        assert_eq!(report.clusters.len(), 1);
        assert_eq!(report.clusters[0].member_count, 2);
    }

    #[test]
    fn renamed_struct_with_same_shape_forms_structural_type_cluster() {
        let src_a = r#"
            #[derive(serde::Serialize)]
            #[serde(rename_all = "kebab-case")]
            pub struct WireJobA {
                pub id: String,
                pub retries: u32,
            }
        "#;
        let src_b = r#"
            #[derive(serde::Serialize)]
            #[serde(rename_all = "kebab-case")]
            pub struct WireJobB {
                pub retries: u32,
                pub id: String,
            }
        "#;
        let mut analyzer = Analyzer::new(AnalysisConfig::default());
        analyzer.ingest_source("repo-a", "src/a.rs", src_a);
        analyzer.ingest_source("repo-b", "src/b.rs", src_b);
        let report = analyzer.finish();
        assert_eq!(report.structural_type_clusters.len(), 1);
        assert_eq!(report.structural_type_clusters[0].member_count, 2);
        assert_eq!(report.structural_type_clusters[0].repo_count, 2);
        assert_eq!(
            report.structural_type_clusters[0].language,
            Some(SourceLanguage::Rust)
        );
    }

    #[test]
    fn rust_struct_never_clusters_with_same_shaped_nickel_record() {
        let rust = "pub struct Pair { pub key: String, pub value: String }";
        let nickel = "let EnvVar = { key | String, value | String } in\n{ env | EnvVar = { key = \"a\", value = \"b\" } }\n";
        let analyzer = Analyzer::new(AnalysisConfig::default());
        let rust_shape = analyzer
            .extract_source(rust)
            .and_then(|ex| ex.type_shapes.into_iter().next())
            .expect("rust shape");
        let nickel_shape = analyzer
            .extract_source_for_language(SourceLanguage::Nickel, nickel)
            .and_then(|ex| ex.type_shapes.into_iter().next())
            .expect("nickel shape");
        // Precondition: without language scoping these two would share one cluster.
        assert_eq!(rust_shape.shape_blake3, nickel_shape.shape_blake3);

        let mut analyzer = Analyzer::new(AnalysisConfig::default());
        analyzer.ingest_source("repo-rs", "src/pair.rs", rust);
        analyzer.ingest_source_for_language(SourceLanguage::Nickel, "repo-a", "env.ncl", nickel);
        analyzer.ingest_source_for_language(SourceLanguage::Nickel, "repo-b", "env.ncl", nickel);
        let report = analyzer.finish();
        assert_eq!(
            report.structural_type_clusters.len(),
            1,
            "{:?}",
            report.structural_type_clusters
        );
        let cluster = &report.structural_type_clusters[0];
        assert_eq!(cluster.language, Some(SourceLanguage::Nickel));
        assert_eq!(cluster.member_count, 2);
        assert!(cluster.members.iter().all(|m| m.name == "EnvVar"));
    }

    #[test]
    fn cross_repo_policy_skips_same_repo_duplicates() {
        let src = r#"
            pub fn dup_a(x: &[u8]) -> usize { let mut s = 0usize; for b in x { s += *b as usize; } s }
            pub fn dup_b(y: &[u8]) -> usize { let mut t = 0usize; for c in y { t += *c as usize; } t }
        "#;
        let cfg = AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            ..Default::default()
        };
        let mut analyzer = Analyzer::new(cfg);
        analyzer.ingest_source("only-repo", "src/lib.rs", src);
        let report = analyzer.finish();
        assert!(report.matches.is_empty());
    }

    #[test]
    fn include_same_repo_policy_finds_same_repo_duplicates() {
        let src_a = r#"
            pub fn dup_a(x: &[u8]) -> usize { let mut s = 0usize; for b in x { s += *b as usize; } s }
            pub fn dup_b(y: &[u8]) -> usize { let mut t = 0usize; for c in y { t += *c as usize; } t }
        "#;
        let src_b = r#"
            pub fn dup_c(z: &[u8]) -> usize { let mut u = 0usize; for d in z { u += *d as usize; } u }
        "#;
        let cfg = AnalysisConfig {
            min_fn_tokens: 15,
            min_shared_shingles: 4,
            cross_repo: CrossRepoPolicy::IncludeSameRepo,
            ..Default::default()
        };
        let mut analyzer = Analyzer::new(cfg);
        analyzer.ingest_source("only-repo", "src/a.rs", src_a);
        analyzer.ingest_source("only-repo", "src/b.rs", src_b);
        let report = analyzer.finish();

        // 3 pairwise function matches: (dup_a, dup_b), (dup_a, dup_c), (dup_b, dup_c)
        assert_eq!(report.matches.len(), 3);
        assert!(report.matches.iter().all(|m| {
            m.left.repo == "only-repo"
                && m.right.repo == "only-repo"
                && m.exact_ast_match == ExactMatchKind::ExactNormalizedAst
        }));
    }

    /// Deterministic family `k` of functions: method names are family-specific (so
    /// families never match each other); `variant` renames bindings (1, an exact
    /// clone) or adds a statement (2, a near clone).
    fn family_fn(k: usize, variant: usize) -> String {
        let (acc, item, src) = if variant == 1 {
            ("total", "x", "data")
        } else {
            ("acc", "v", "input")
        };
        let m1 = format!("fold_{k}");
        let steps: String = (0..3)
            .map(|s| format!("        {acc} = {acc}.step_{k}_{s}({acc} >> {s}, *{item});\n"))
            .collect();
        let extra = if variant == 2 {
            format!("        let _ = {src}.len();\n")
        } else {
            String::new()
        };
        format!(
            "pub fn fam{k}_v{variant}({src}: &[u32], bias: u32) -> u32 {{\n\
             \x20   let mut {acc} = bias;\n\
             \x20   for {item} in {src}.iter() {{\n\
             \x20       {acc} = {acc}.{m1}(*{item});\n\
             {steps}\
             \x20   }}\n\
             {extra}\
             \x20   {acc}\n\
             }}\n"
        )
    }

    #[test]
    fn report_is_independent_of_ingestion_order_on_lsh_path() {
        // 3 repos x 2 files x 4 families = 24 function units, well above the LSH threshold.
        let mut files: Vec<(String, String, String)> = Vec::new();
        for (variant, repo) in ["repo-a", "repo-b", "repo-c"].iter().enumerate() {
            for half in 0..2 {
                let src: String = (half * 4..half * 4 + 4)
                    .map(|k| family_fn(k, variant))
                    .collect();
                files.push(((*repo).to_owned(), format!("src/part{half}.rs"), src));
            }
        }
        let cfg = AnalysisConfig {
            min_fn_tokens: 20,
            min_file_tokens: usize::MAX,
            min_shared_shingles: 5,
            lsh_threshold_units: 4,
            ..Default::default()
        };
        let run = |order: &mut dyn Iterator<Item = &(String, String, String)>| {
            let mut analyzer = Analyzer::new(cfg.clone());
            for (repo, path, src) in order {
                analyzer.ingest_source(repo, path, src);
            }
            analyzer.finish()
        };
        let forward = run(&mut files.iter());
        let reversed = run(&mut files.iter().rev());

        assert_eq!(forward.units_indexed, 24);
        assert!(forward.units_indexed > cfg.lsh_threshold_units);
        assert!(
            forward
                .matches
                .iter()
                .any(|m| m.exact_ast_match == ExactMatchKind::NearClone)
        );
        assert!(
            forward
                .matches
                .iter()
                .any(|m| m.exact_ast_match == ExactMatchKind::ExactNormalizedAst)
        );
        assert!(forward.clusters.len() >= 4, "{:?}", forward.clusters.len());
        let fwd_json = serde_json::to_string(&forward).unwrap_or_default();
        let rev_json = serde_json::to_string(&reversed).unwrap_or_default();
        assert!(!fwd_json.is_empty());
        assert_eq!(fwd_json, rev_json);
    }

    #[test]
    fn set_repo_role_works_before_and_after_ingest_and_filters_repeated_types() {
        let pub_fn = r#"
            pub struct DomainPacket {
                pub seq: u64,
                pub payload: String,
            }
            pub fn fold_packet(bytes: &[u8], seed: u64) -> u64 {
                let mut acc = seed;
                for b in bytes {
                    acc = acc.wrapping_mul(31).wrapping_add(*b as u64);
                }
                acc
            }
        "#;
        let priv_dep_fn = r#"
            pub struct DepOnlyWidget {
                pub a: u64,
                pub b: u64,
            }
            fn internal_helper(xs: &[u8], init: u64) -> u64 {
                let mut total = init;
                for x in xs {
                    total = total.wrapping_mul(31).wrapping_add(*x as u64);
                }
                total
            }
        "#;
        let cfg = AnalysisConfig {
            min_fn_tokens: 15,
            min_file_tokens: usize::MAX,
            min_shared_shingles: 4,
            min_type_repos: 2,
            dep_public_only: true,
            ..Default::default()
        };
        let mut analyzer = Analyzer::new(cfg);
        // Set role BEFORE ingest for dep-pub, and AFTER ingest for dep-priv to test retroactive reconciliation.
        analyzer.set_repo_role(
            "dep:cargo:publib@1.0",
            SourceRole::DirectDependency,
            Some("publib".to_owned()),
        );
        analyzer.ingest_source("dep:cargo:publib@1.0", "src/lib.rs", pub_fn);
        analyzer.ingest_source("dep:cargo:privlib@1.0", "src/lib.rs", priv_dep_fn);
        analyzer.ingest_source("dep:cargo:privlib2@1.0", "src/lib.rs", priv_dep_fn);
        analyzer.ingest_source("my-app", "src/lib.rs", pub_fn);
        analyzer.set_repo_role(
            "dep:cargo:privlib@1.0",
            SourceRole::DirectDependency,
            Some("privlib".to_owned()),
        );
        analyzer.set_repo_role(
            "dep:cargo:privlib2@1.0",
            SourceRole::TransitiveDependency,
            Some("privlib2".to_owned()),
        );

        let report = analyzer.finish();
        // Public dep matches my-app -> DependencyReuse; private dep functions were filtered by dep_public_only.
        assert_eq!(report.clusters.len(), 1);
        assert_eq!(report.clusters[0].category, SeamCategory::DependencyReuse);
        assert_eq!(report.clusters[0].members[0].repo, "my-app");
        assert_eq!(report.clusters[0].members[1].repo, "dep:cargo:publib@1.0");
        assert_eq!(
            report.clusters[0].members[1].package_name.as_deref(),
            Some("publib")
        );

        // `DepOnlyWidget` appeared in 2 dep-only repos -> excluded from repeated_types under FirstPartyVsDeps!
        let repeated_names: Vec<&str> = report
            .repeated_types
            .iter()
            .map(|t| t.name.as_str())
            .collect();
        assert_eq!(repeated_names, vec!["DomainPacket"]);
    }

    #[test]
    fn is_generated_source_detects_header_markers_in_first_ten_lines() {
        assert!(is_generated_source("// @generated\npub fn f() {}\n"));
        assert!(is_generated_source(
            "//! Domain types.\n//! Do not edit by hand.\npub struct Foo;\n"
        ));
        assert!(is_generated_source("// DO NOT EDIT\npub fn f() {}\n"));
        assert!(is_generated_source(
            "// Generated by kamacite-codegen v1\npub fn f() {}\n"
        ));
        // Line 10 (1-based) is still detected; line 11 is not.
        let line10 = format!("{}// @generated\npub fn f() {{}}\n", "\n".repeat(9));
        assert!(is_generated_source(&line10));
        let line11 = format!("{}// @generated\npub fn f() {{}}\n", "\n".repeat(10));
        assert!(!is_generated_source(&line11));
        assert!(!is_generated_source(
            "pub fn normal_fn(x: u32) -> u32 { x + 1 }\n"
        ));
    }

    #[test]
    fn analyzer_and_algo_indexer_skip_generated_sources() {
        let generated_src = r#"// @generated
// Do not edit by hand.
pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#;
        let hand_src = r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#;
        let mut analyzer = Analyzer::new(AnalysisConfig {
            min_fn_tokens: 5,
            min_shared_shingles: 2,
            ..AnalysisConfig::default()
        });
        analyzer.ingest_source("repo-a", "src/domain_types.rs", generated_src);
        analyzer.ingest_source("repo-b", "src/lib.rs", hand_src);
        let report = analyzer.finish();
        assert_eq!(report.files_indexed, 1);
        assert!(report.matches.is_empty());

        let algo = crate::algo_equiv::index_algo_functions_in_file(
            "repo-a",
            "src/domain_types.rs",
            generated_src,
            3,
        );
        assert!(algo.is_empty());
    }
}
pub(crate) mod vein_shared;
