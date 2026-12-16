//! Wave 6 (`derive-world-vein-convergence`): pure, zero-I/O Vein Semantic Convergence
//! Backbone for Derive-the-World.
//!
//! Unifies Vein's formally proved transformation primitives into deterministic,
//! content-addressed derivation records:
//! - **Floating Proof-Carrying Vein Tips** ([`VeinFloatingTipDerivationV1`]): packages
//!   `--fix-all-drift` and `--consolidate-algo-equiv` as idempotent floating tips emitting
//!   soundness-scanned `EquivCerts.lean` / `RustNickelEquivCerts.lean` certificates,
//!   reproducible `--cert-logical-path` Kamacite audit chains, `VeinAcyclicity.lean`
//!   acyclicity verification, and BLAKE3 early cutoff.
//! - **3-Tier Semantic Cutoff & Transfer** ([`ThreeTierFingerprint`],
//!   [`EquivCertWitnessRecord`], [`CampaignFrontierDedupKey`],
//!   [`CairnEvidenceTransferWitness`]): exports `strict_blake3` / `literal_blake3` /
//!   `shape_blake3` plus pure-kernel `EquivCerts.lean` witnesses for `campaign` frontier
//!   algorithmic CAS dedup and Cairn `revision-classification` evidence transfer.
//! - **Anti-Unification Distillation & Rust<->Nickel Zero-Drift**
//!   ([`AntiUnifyParameterizeRecipeV1`], [`verify_rust_nickel_zero_drift`],
//!   [`plan_fleet_convergence_respecting_claims`]): compresses repetitive multi-file edits
//!   under `--parameterize` / `--parameterize-closures`, enforces
//!   `--fail-on-weaker-rust-nickel-drift` fail-closed, and plans cross-repo
//!   `FleetLeafIndex` convergence respecting active Kiln claims (`--respect-kiln-claims`).
//! - **Atomic Mneme v2/v3 Tombstone Chain, Lyapunov Ratchet & Multi-Hunk Bisector**
//!   ([`build_atomic_mneme_tombstone_chain`], [`evaluate_lyapunov_ratchet`],
//!   [`RatchetVerdict`], [`bisect_failing_hunks`]): binds `record_with_predecessor`
//!   tombstones to `(drv_id, kamacite_receipt_digest)`, enforces monotonic `ratchet`
//!   (`RATCHET_STATUS=MONOTONIC`), and isolates minimal failing hunks via deterministic
//!   binary-search bisection.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Value, json};

use crate::Analyzer;
use crate::config::RatchetPolicy;
use crate::extract::{
    AutoParameterize, ExtractConfig, FileEdit, SemanticInferencePolicy, SourceKey,
    adj_would_create_cycle, apply_file_edits, check_lean_proof_soundness_tokens, plan_extractions,
};
use crate::fleet_index::{
    FleetExtractionMatch, FleetLeafIndex, FleetTypeMatch, extract_source_for_fleet_query,
};
use crate::index::{AnalysisConfig, AnalysisReport, CodeUnitRef, CrossRepoPolicy};
use crate::mneme::{
    MnemeEpistemicInput, MnemeLifecycleInput, MnemeLifecycleOutput,
    build_epistemic_workspace_command, build_workspace_command_v2,
};
use crate::nickel_rust_equiv::RustNickelDriftFinding;
use crate::ratchet::{BaselineSnapshot, RatchetDiff, diff_against_baseline};
use crate::semantic_drift::DriftRelation;

/// Schema version for floating proof-carrying Vein tip derivations.
pub const VEIN_FLOATING_TIP_SCHEMA_V1: &str = "vein.floating-tip-derivation.v1";
/// Schema version for Vein anti-unification parameterization recipes.
pub const ANTI_UNIFY_RECIPE_SCHEMA_V1: &str = "vein.anti-unify-parameterize-recipe.v1";
/// Schema version for Cairn evidence transfer witnesses produced by Vein.
pub const CAIRN_TRANSFER_WITNESS_SCHEMA_V1: &str = "vein.cairn-evidence-transfer-witness.v1";
/// Schema version for atomic Mneme v2/v3 tombstone chain envelopes.
pub const MNEME_TOMBSTONE_CHAIN_SCHEMA_V1: &str = "vein.mneme-tombstone-chain.v1";

/// Domain separator for floating Vein tip `drv_id` BLAKE3 digests.
pub const VEIN_FLOATING_TIP_DRV_DOMAIN: &str = "vein.floating-tip.drv.v1";
/// Domain separator for Kamacite certificate audit chains (`--cert-logical-path`).
pub const KAMACITE_CERT_CHAIN_DOMAIN: &str = "vein.kamacite.cert-chain.v1";
/// Domain separator for `campaign` algorithmic CAS frontier deduplication keys.
pub const CAMPAIGN_FRONTIER_CAS_DOMAIN: &str = "vein.campaign.frontier-cas.v1";
/// Domain separator for pure-kernel `EquivCerts.lean` witness digests.
pub const EQUIV_CERT_WITNESS_DOMAIN: &str = "vein.equiv-cert.witness.v1";
/// Domain separator for anti-unification parameterization recipe digests.
pub const ANTI_UNIFY_RECIPE_DOMAIN: &str = "vein.anti-unify.recipe.v1";
/// Domain separator for atomic Mneme v2/v3 tombstone chain hashes.
pub const MNEME_TOMBSTONE_CHAIN_DOMAIN: &str = "vein.mneme.tombstone-chain.v1";

/// Monotonic ratchet status line consumed by Lattice/Kiln Wave 6 DAG conditions.
pub const RATCHET_STATUS_MONOTONIC: &str = "RATCHET_STATUS=MONOTONIC";
/// Regressed ratchet status line consumed by Lattice/Kiln Wave 6 DAG conditions.
pub const RATCHET_STATUS_REGRESSED: &str = "RATCHET_STATUS=REGRESSED";

/// Expected lowercase hex length of a canonical BLAKE3 digest.
pub const BLAKE3_HEX_LEN: usize = 64;

/// Returns `true` iff `value` is a canonical lowercase 64-character hex BLAKE3 digest.
#[must_use]
pub fn is_canonical_blake3_hex(value: &str) -> bool {
    value.len() == BLAKE3_HEX_LEN
        && value
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn hash_framed(domain: &str, parts: &[&[u8]]) -> String {
    let mut hasher = blake3::Hasher::new();
    let dom = domain.as_bytes();
    hasher.update(&(dom.len() as u64).to_be_bytes());
    hasher.update(dom);
    hasher.update(&(parts.len() as u64).to_be_bytes());
    for part in parts {
        hasher.update(&(part.len() as u64).to_be_bytes());
        hasher.update(part);
    }
    hasher.finalize().to_hex().to_string()
}

fn validate_digest(value: &str, field: &str) -> Result<(), String> {
    if !is_canonical_blake3_hex(value) {
        return Err(format!(
            "field `{field}` must be a canonical lowercase 64-hex BLAKE3 digest, got `{value}`"
        ));
    }
    Ok(())
}

/// Validate a reproducible repository-relative `--cert-logical-path` (no absolute paths,
/// no `..` traversal, no backslashes, non-empty).
pub fn validate_cert_logical_path(path: &str) -> Result<String, String> {
    let trimmed = path.trim();
    if trimmed.is_empty() {
        return Err("cert_logical_path must not be empty".to_owned());
    }
    if trimmed.starts_with('/') || trimmed.contains('\\') || trimmed.contains('\0') {
        return Err(format!(
            "cert_logical_path `{trimmed}` must be a clean POSIX repo-relative path"
        ));
    }
    let normalized = trimmed.trim_start_matches("./");
    if normalized.is_empty() {
        return Err("cert_logical_path must not resolve to `.`".to_owned());
    }
    for segment in normalized.split('/') {
        if segment.is_empty() || segment == "." || segment == ".." {
            return Err(format!(
                "cert_logical_path `{trimmed}` contains invalid path segment `{segment}`"
            ));
        }
    }
    Ok(normalized.to_owned())
}

// ===========================================================================
// 1. Floating Proof-Carrying Vein Tips (VeinAcyclicity + Kamacite Cert Chain)
// ===========================================================================

/// Operating mode of a deterministic floating Vein tip derivation.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
#[serde(rename_all = "kebab-case")]
pub enum VeinFloatingTipMode {
    /// `vein --fix-all-drift` (Rust semantic drift + Rust<->Nickel tightening).
    FixAllDrift,
    /// `vein --consolidate-algo-equiv` (e-graph algorithmic consolidation).
    ConsolidateAlgoEquiv,
    /// Unified `--fix-all-drift --consolidate-algo-equiv` floating tip.
    FixAllDriftAndConsolidate,
}

impl VeinFloatingTipMode {
    /// Canonical mode tag hashed into `drv_id` and Kamacite receipts.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::FixAllDrift => "fix-all-drift",
            Self::ConsolidateAlgoEquiv => "consolidate-algo-equiv",
            Self::FixAllDriftAndConsolidate => "fix-all-drift-and-consolidate",
        }
    }

    /// Canonical CLI flags corresponding to this floating tip mode.
    #[must_use]
    pub fn cli_flags(self, respect_kiln_claims: bool) -> Vec<&'static str> {
        let mut flags = match self {
            Self::FixAllDrift => vec!["--fix-all-drift"],
            Self::ConsolidateAlgoEquiv => vec!["--consolidate-algo-equiv"],
            Self::FixAllDriftAndConsolidate => {
                vec!["--fix-all-drift", "--consolidate-algo-equiv"]
            }
        };
        if respect_kiln_claims {
            flags.push("--respect-kiln-claims");
        }
        flags
    }
}

/// Lean 4 certificate emitted by a floating Vein tip with reproducible `--cert-logical-path`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct CertLogicalArtifact {
    /// Reproducible repo-relative path passed via `--cert-logical-path`
    /// (e.g. `crates/vein-shared-core/proofs/EquivCerts.lean`).
    pub cert_logical_path: String,
    /// BLAKE3 digest of the emitted Lean 4 certificate text.
    pub content_blake3: String,
    /// Number of `theorem` declarations present in the certificate.
    pub theorem_count: usize,
    /// True iff [`check_lean_proof_soundness_tokens`] passed (0 `sorry`/`admit`/`axiom`/`sorryAx`).
    pub soundness_verified: bool,
}

impl CertLogicalArtifact {
    /// Build and soundness-scan a certificate artifact from raw Lean 4 source text.
    ///
    /// Fails closed if `cert_logical_path` is invalid or if any forbidden soundness token
    /// (`sorry`, `admit`, `axiom`, `sorryAx`) appears outside comments/strings.
    // r[impl derive.vein.floating_tips]
    pub fn from_lean_source(cert_logical_path: &str, lean_source: &str) -> Result<Self, String> {
        let logical_path = validate_cert_logical_path(cert_logical_path)?;
        if lean_source.trim().is_empty() {
            return Err(format!(
                "Lean certificate `{logical_path}` must not be empty"
            ));
        }
        check_lean_proof_soundness_tokens(lean_source)?;
        let content_blake3 = blake3::hash(lean_source.as_bytes()).to_hex().to_string();
        let theorem_count = lean_source
            .lines()
            .filter(|line| {
                let trimmed = line.trim_start();
                trimmed.starts_with("theorem ") || trimmed.starts_with("lemma ")
            })
            .count();
        Ok(Self {
            cert_logical_path: logical_path,
            content_blake3,
            theorem_count,
            soundness_verified: true,
        })
    }
}

/// Cryptographically chained Kamacite audit receipt bound to `--cert-logical-path`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct KamaciteAuditChainRecord {
    pub drv_id: String,
    pub parent_tree_id: String,
    pub output_tree_id: String,
    pub cert_logical_paths: Vec<String>,
    pub cert_digests: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub compiler_lab_audit_blake3: Option<String>,
    /// Deterministic BLAKE3 digest chaining derivation, certificates, and MIR audit.
    pub kamacite_receipt_digest: String,
}

impl KamaciteAuditChainRecord {
    /// Compute a reproducible Kamacite audit chain digest over logical certificate paths
    /// (independent of host filesystem checkout paths).
    // r[impl derive.vein.floating_tips]
    pub fn build(
        drv_id: &str,
        parent_tree_id: &str,
        output_tree_id: &str,
        certs: &[&CertLogicalArtifact],
        compiler_lab_audit_blake3: Option<&str>,
    ) -> Result<Self, String> {
        validate_digest(drv_id, "drv_id")?;
        validate_digest(parent_tree_id, "parent_tree_id")?;
        validate_digest(output_tree_id, "output_tree_id")?;
        if let Some(audit) = compiler_lab_audit_blake3 {
            validate_digest(audit, "compiler_lab_audit_blake3")?;
        }
        let mut sorted: Vec<(&str, &str)> = Vec::with_capacity(certs.len());
        for cert in certs {
            if !cert.soundness_verified {
                return Err(format!(
                    "certificate `{}` is not soundness-verified",
                    cert.cert_logical_path
                ));
            }
            validate_digest(&cert.content_blake3, "cert.content_blake3")?;
            let _ = validate_cert_logical_path(&cert.cert_logical_path)?;
            sorted.push((
                cert.cert_logical_path.as_str(),
                cert.content_blake3.as_str(),
            ));
        }
        sorted.sort_unstable();

        let mut parts: Vec<&[u8]> = Vec::new();
        parts.push(drv_id.as_bytes());
        parts.push(parent_tree_id.as_bytes());
        parts.push(output_tree_id.as_bytes());
        let audit_bytes = compiler_lab_audit_blake3.unwrap_or("").as_bytes();
        parts.push(audit_bytes);
        for (path, digest) in &sorted {
            parts.push(path.as_bytes());
            parts.push(digest.as_bytes());
        }
        let kamacite_receipt_digest = hash_framed(KAMACITE_CERT_CHAIN_DOMAIN, &parts);

        let cert_logical_paths = sorted.iter().map(|(p, _)| (*p).to_owned()).collect();
        let cert_digests = sorted.iter().map(|(_, d)| (*d).to_owned()).collect();
        Ok(Self {
            drv_id: drv_id.to_owned(),
            parent_tree_id: parent_tree_id.to_owned(),
            output_tree_id: output_tree_id.to_owned(),
            cert_logical_paths,
            cert_digests,
            compiler_lab_audit_blake3: compiler_lab_audit_blake3.map(str::to_owned),
            kamacite_receipt_digest,
        })
    }
}

/// Input specification for constructing a [`VeinFloatingTipDerivationV1`].
#[derive(Debug, Clone)]
pub struct VeinFloatingTipInput<'a> {
    pub parent_tree_id: &'a str,
    pub output_tree_id: &'a str,
    pub mode: VeinFloatingTipMode,
    pub recipe_digest: &'a str,
    pub tool_closure_digest: &'a str,
    pub respect_kiln_claims: bool,
    /// Existing module/crate dependency edges before this tip runs.
    pub existing_dep_graph: &'a BTreeMap<String, BTreeSet<String>>,
    /// Proposed new dependency edges `(from, to)` introduced by this tip.
    pub proposed_dep_edges: &'a [(String, String)],
    /// Optional emitted `EquivCerts.lean` (`(logical_path, lean_source)`).
    pub equiv_cert_lean: Option<(&'a str, &'a str)>,
    /// Optional emitted `RustNickelEquivCerts.lean` (`(logical_path, lean_source)`).
    pub rust_nickel_cert_lean: Option<(&'a str, &'a str)>,
    /// Optional `compiler-lab` MIR batch audit BLAKE3 digest.
    pub compiler_lab_audit_blake3: Option<&'a str>,
}

/// Deterministic `mantle-vcs` floating proof-carrying Vein tip derivation record.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct VeinFloatingTipDerivationV1 {
    pub schema_version: String,
    pub drv_id: String,
    pub parent_tree_id: String,
    pub output_tree_id: String,
    pub mode: VeinFloatingTipMode,
    pub recipe_digest: String,
    pub tool_closure_digest: String,
    pub respect_kiln_claims: bool,
    /// Verified acyclic under `VeinAcyclicity.lean` (`adj_would_create_cycle`).
    pub acyclic_verified: bool,
    /// True iff `output_tree_id == parent_tree_id` (zero-diff BLAKE3 early cutoff).
    pub early_cutoff_hit: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub equiv_cert: Option<CertLogicalArtifact>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rust_nickel_cert: Option<CertLogicalArtifact>,
    pub kamacite_chain: KamaciteAuditChainRecord,
}

impl VeinFloatingTipDerivationV1 {
    /// Compute the deterministic BLAKE3 `drv_id` for a floating Vein tip derivation.
    pub fn compute_drv_id(
        parent_tree_id: &str,
        mode: VeinFloatingTipMode,
        recipe_digest: &str,
        tool_closure_digest: &str,
        respect_kiln_claims: bool,
    ) -> Result<String, String> {
        validate_digest(parent_tree_id, "parent_tree_id")?;
        validate_digest(recipe_digest, "recipe_digest")?;
        validate_digest(tool_closure_digest, "tool_closure_digest")?;
        let claim_flag = if respect_kiln_claims { b"1" } else { b"0" };
        Ok(hash_framed(
            VEIN_FLOATING_TIP_DRV_DOMAIN,
            &[
                parent_tree_id.as_bytes(),
                mode.as_str().as_bytes(),
                recipe_digest.as_bytes(),
                tool_closure_digest.as_bytes(),
                claim_flag,
            ],
        ))
    }

    /// Build and verify a floating proof-carrying Vein tip derivation.
    ///
    /// Enforces fail-closed:
    /// 1. `respect_kiln_claims` must be enabled (`true`).
    /// 2. Proposed dependency edges must preserve acyclicity under `VeinAcyclicity.lean`
    ///    ([`adj_would_create_cycle`]).
    /// 3. Any emitted `EquivCerts.lean` / `RustNickelEquivCerts.lean` must pass the Lean
    ///    soundness token scanner (`VeinEditsAndScanner.lean`) with valid `--cert-logical-path`.
    /// 4. Kamacite audit chain digest binds `(drv_id, parent_tree_id, output_tree_id, certs, audit)`.
    // r[impl derive.vein.floating_tips]
    pub fn build(input: &VeinFloatingTipInput<'_>) -> Result<Self, String> {
        if !input.respect_kiln_claims {
            return Err(
                "floating Vein tip derivation must enable --respect-kiln-claims (fail-closed)"
                    .to_owned(),
            );
        }
        validate_digest(input.parent_tree_id, "parent_tree_id")?;
        validate_digest(input.output_tree_id, "output_tree_id")?;
        validate_digest(input.recipe_digest, "recipe_digest")?;
        validate_digest(input.tool_closure_digest, "tool_closure_digest")?;

        // Check VeinAcyclicity.lean refinement sequentially across all proposed edges.
        let mut graph = input.existing_dep_graph.clone();
        for (from, to) in input.proposed_dep_edges {
            if adj_would_create_cycle(&graph, from, to) {
                return Err(format!(
                    "VeinAcyclicity violation: adding dependency edge `{from} -> {to}` would create a cycle"
                ));
            }
            graph.entry(from.clone()).or_default().insert(to.clone());
        }

        let equiv_cert = match input.equiv_cert_lean {
            Some((path, src)) => Some(CertLogicalArtifact::from_lean_source(path, src)?),
            None => None,
        };
        let rust_nickel_cert = match input.rust_nickel_cert_lean {
            Some((path, src)) => Some(CertLogicalArtifact::from_lean_source(path, src)?),
            None => None,
        };

        let drv_id = Self::compute_drv_id(
            input.parent_tree_id,
            input.mode,
            input.recipe_digest,
            input.tool_closure_digest,
            input.respect_kiln_claims,
        )?;

        let mut cert_refs = Vec::new();
        if let Some(cert) = equiv_cert.as_ref() {
            cert_refs.push(cert);
        }
        if let Some(cert) = rust_nickel_cert.as_ref() {
            cert_refs.push(cert);
        }

        let kamacite_chain = KamaciteAuditChainRecord::build(
            &drv_id,
            input.parent_tree_id,
            input.output_tree_id,
            &cert_refs,
            input.compiler_lab_audit_blake3,
        )?;
        let early_cutoff_hit = input.output_tree_id == input.parent_tree_id;

        Ok(Self {
            schema_version: VEIN_FLOATING_TIP_SCHEMA_V1.to_owned(),
            drv_id,
            parent_tree_id: input.parent_tree_id.to_owned(),
            output_tree_id: input.output_tree_id.to_owned(),
            mode: input.mode,
            recipe_digest: input.recipe_digest.to_owned(),
            tool_closure_digest: input.tool_closure_digest.to_owned(),
            respect_kiln_claims: input.respect_kiln_claims,
            acyclic_verified: true,
            early_cutoff_hit,
            equiv_cert,
            rust_nickel_cert,
            kamacite_chain,
        })
    }

    /// Verify idempotency & BLAKE3 early cutoff when re-executing this floating tip on its
    /// own `output_tree_id`. Returns `Ok(true)` iff `rerun` started from `self.output_tree_id`,
    /// produced the identical `output_tree_id`, and hit early cutoff.
    // r[impl derive.vein.floating_tips]
    pub fn verify_idempotent_cutoff(&self, rerun: &Self) -> Result<bool, String> {
        if rerun.mode != self.mode {
            return Err(format!(
                "idempotency check mode mismatch: `{}` vs `{}`",
                self.mode.as_str(),
                rerun.mode.as_str()
            ));
        }
        if rerun.parent_tree_id != self.output_tree_id {
            return Err(format!(
                "rerun parent_tree_id `{}` does not match first-pass output_tree_id `{}`",
                rerun.parent_tree_id, self.output_tree_id
            ));
        }
        if !rerun.acyclic_verified {
            return Err("rerun derivation was not acyclicity-verified".to_owned());
        }
        if rerun.output_tree_id != self.output_tree_id || !rerun.early_cutoff_hit {
            return Err(format!(
                "floating Vein tip is not idempotent: first output `{}` drifted to `{}` on rerun",
                self.output_tree_id, rerun.output_tree_id
            ));
        }
        Ok(true)
    }
}

// ===========================================================================
// 2. 3-Tier Semantic Cutoff & Transfer (Campaign CAS + Cairn Transfer)
// ===========================================================================

/// 3-tier structural fingerprint exported by Vein for algorithmic CAS frontier deduplication
/// and Cairn `revision-classification` evidence transfer.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct ThreeTierFingerprint {
    /// Strict normalized AST BLAKE3 hash (preserving literal values).
    pub strict_blake3: String,
    /// Literal-parameterized normalized AST BLAKE3 hash.
    pub literal_blake3: String,
    /// Canonical structural type-shape / signature BLAKE3 hash.
    pub shape_blake3: String,
}

impl ThreeTierFingerprint {
    /// Construct a validated [`ThreeTierFingerprint`], rejecting non-canonical hashes fail-closed.
    // r[impl derive.vein.semantic_cutoff_transfer]
    pub fn new(
        strict_blake3: impl Into<String>,
        literal_blake3: impl Into<String>,
        shape_blake3: impl Into<String>,
    ) -> Result<Self, String> {
        let strict_blake3 = strict_blake3.into();
        let literal_blake3 = literal_blake3.into();
        let shape_blake3 = shape_blake3.into();
        validate_digest(&strict_blake3, "strict_blake3")?;
        validate_digest(&literal_blake3, "literal_blake3")?;
        validate_digest(&shape_blake3, "shape_blake3")?;
        Ok(Self {
            strict_blake3,
            literal_blake3,
            shape_blake3,
        })
    }

    /// Build a [`ThreeTierFingerprint`] from a [`CodeUnitRef`] and an optional structural
    /// `shape_blake3` (falling back to a deterministic signature-kind hash when absent).
    #[must_use]
    pub fn from_code_unit(unit: &CodeUnitRef, shape_blake3: Option<&str>) -> Self {
        let strict = if unit.strict_blake3.is_empty() {
            unit.blake3.clone()
        } else {
            unit.strict_blake3.clone()
        };
        let literal = if unit.literal_blake3.is_empty() {
            unit.blake3.clone()
        } else {
            unit.literal_blake3.clone()
        };
        let shape = match shape_blake3 {
            Some(s) if is_canonical_blake3_hex(s) => s.to_owned(),
            _ => hash_framed(
                "vein.unit.shape.v1",
                &[
                    crate::vein_shared::unit_kind_label(unit.kind).as_bytes(),
                    literal.as_bytes(),
                ],
            ),
        };
        Self {
            strict_blake3: strict,
            literal_blake3: literal,
            shape_blake3: shape,
        }
    }

    /// Extract deterministic 3-tier fingerprints for every function/method unit in a Rust
    /// source file using `vein-core`'s pure normalizer.
    // r[impl derive.vein.semantic_cutoff_transfer]
    pub fn extract_from_rust_source(
        repo: &str,
        path: &str,
        source: &str,
        config: &AnalysisConfig,
    ) -> Result<BTreeMap<String, Self>, String> {
        let analyzer = Analyzer::new(config.clone());
        let extracted = analyzer
            .extract_source(source)
            .ok_or_else(|| format!("failed to parse Rust source `{repo}/{path}`"))?;
        let combined_type_shape = if extracted.type_shapes.is_empty() {
            hash_framed(
                "vein.file.empty-shape.v1",
                &[repo.as_bytes(), path.as_bytes()],
            )
        } else {
            let mut shape_hashes: Vec<&str> = extracted
                .type_shapes
                .iter()
                .map(|ts| ts.shape_blake3.as_str())
                .collect();
            shape_hashes.sort_unstable();
            let refs: Vec<&[u8]> = shape_hashes.iter().map(|s| s.as_bytes()).collect();
            hash_framed("vein.file.type-shapes.v1", &refs)
        };
        let mut out = BTreeMap::new();
        for unit in &extracted.units {
            let strict = if unit.strict_blake3.is_empty() {
                unit.blake3_hex.clone()
            } else {
                unit.strict_blake3.clone()
            };
            let literal = if unit.literal_blake3.is_empty() {
                unit.blake3_hex.clone()
            } else {
                unit.literal_blake3.clone()
            };
            out.insert(
                unit.symbol_name.clone(),
                Self {
                    strict_blake3: strict,
                    literal_blake3: literal,
                    shape_blake3: combined_type_shape.clone(),
                },
            );
        }
        Ok(out)
    }

    /// Compute the deterministic combined 3-tier BLAKE3 digest.
    #[must_use]
    pub fn combined_digest(&self) -> String {
        hash_framed(
            "vein.three-tier-fingerprint.v1",
            &[
                self.strict_blake3.as_bytes(),
                self.literal_blake3.as_bytes(),
                self.shape_blake3.as_bytes(),
            ],
        )
    }
}

/// Pure-kernel `EquivCerts.lean` witness record binding a semantic equivalence proof to
/// its 3-tier fingerprints and canonical e-graph `algo_hash`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct EquivCertWitnessRecord {
    pub algo_hash: String,
    pub fingerprints: ThreeTierFingerprint,
    pub cert_logical_path: String,
    pub cert_blake3: String,
    pub theorem_names: Vec<String>,
    /// Passed `VeinEditsAndScanner.lean` token soundness scanner (0 `sorry`/`axiom`).
    pub soundness_verified: bool,
    /// Verified by Lean 4 pure 3-axiom kernel (`propext`, `Classical.choice`, `Quot.sound`).
    pub pure_kernel_verified: bool,
    pub witness_digest: String,
}

impl EquivCertWitnessRecord {
    /// Construct and soundness-scan a pure-kernel `EquivCerts.lean` witness record.
    // r[impl derive.vein.semantic_cutoff_transfer]
    pub fn from_cert_source(
        algo_hash: &str,
        fingerprints: ThreeTierFingerprint,
        cert_logical_path: &str,
        cert_lean_source: &str,
        pure_kernel_verified: bool,
    ) -> Result<Self, String> {
        validate_digest(algo_hash, "algo_hash")?;
        validate_digest(&fingerprints.strict_blake3, "fingerprints.strict_blake3")?;
        validate_digest(&fingerprints.literal_blake3, "fingerprints.literal_blake3")?;
        validate_digest(&fingerprints.shape_blake3, "fingerprints.shape_blake3")?;
        let artifact = CertLogicalArtifact::from_lean_source(cert_logical_path, cert_lean_source)?;
        let mut theorem_names: Vec<String> = cert_lean_source
            .lines()
            .filter_map(|line| {
                let trimmed = line.trim_start();
                let rest = trimmed
                    .strip_prefix("theorem ")
                    .or_else(|| trimmed.strip_prefix("lemma "))?;
                let name = rest
                    .split(|c: char| c.is_whitespace() || c == '(' || c == ':' || c == '{')
                    .next()
                    .filter(|s| !s.is_empty())?;
                Some(name.to_owned())
            })
            .collect();
        theorem_names.sort();
        theorem_names.dedup();
        if theorem_names.is_empty() {
            return Err(format!(
                "EquivCerts witness `{}` must declare at least one theorem or lemma",
                artifact.cert_logical_path
            ));
        }

        let pk_flag: &[u8] = if pure_kernel_verified { b"1" } else { b"0" };
        let witness_digest = hash_framed(
            EQUIV_CERT_WITNESS_DOMAIN,
            &[
                algo_hash.as_bytes(),
                fingerprints.strict_blake3.as_bytes(),
                fingerprints.literal_blake3.as_bytes(),
                fingerprints.shape_blake3.as_bytes(),
                artifact.cert_logical_path.as_bytes(),
                artifact.content_blake3.as_bytes(),
                pk_flag,
            ],
        );

        Ok(Self {
            algo_hash: algo_hash.to_owned(),
            fingerprints,
            cert_logical_path: artifact.cert_logical_path,
            cert_blake3: artifact.content_blake3,
            theorem_names,
            soundness_verified: artifact.soundness_verified,
            pure_kernel_verified,
            witness_digest,
        })
    }
}

/// Deterministic `campaign` frontier algorithmic CAS deduplication key.
///
/// Two swarm branches with identical `(algo_hash, pure-kernel EquivCert)` collapse to the
/// same `frontier_cas_key` even when their syntactic `strict_blake3` hashes differ!
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct CampaignFrontierDedupKey {
    /// Content-addressed frontier deduplication key for `campaign`.
    pub frontier_cas_key: String,
    pub algo_hash: String,
    pub fingerprints: ThreeTierFingerprint,
    pub proof_qualified: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub witness_digest: Option<String>,
}

impl CampaignFrontierDedupKey {
    /// Derive a `campaign` frontier CAS key. When a sound, pure-kernel verified
    /// [`EquivCertWitnessRecord`] is attached, the CAS key collapses on `algo_hash`
    /// (algorithmic equivalence cutoff); otherwise it falls back fail-closed to
    /// `(algo_hash, strict_blake3, literal_blake3, shape_blake3)`.
    // r[impl derive.vein.semantic_cutoff_transfer]
    pub fn derive(
        algo_hash: &str,
        fingerprints: ThreeTierFingerprint,
        witness: Option<&EquivCertWitnessRecord>,
    ) -> Result<Self, String> {
        validate_digest(algo_hash, "algo_hash")?;
        validate_digest(&fingerprints.strict_blake3, "fingerprints.strict_blake3")?;
        validate_digest(&fingerprints.literal_blake3, "fingerprints.literal_blake3")?;
        validate_digest(&fingerprints.shape_blake3, "fingerprints.shape_blake3")?;

        let qualified_witness = match witness {
            Some(w) if w.algo_hash == algo_hash && w.soundness_verified && w.pure_kernel_verified => {
                Some(w)
            }
            Some(w) if w.algo_hash != algo_hash => {
                return Err(format!(
                    "witness algo_hash `{}` does not match branch algo_hash `{algo_hash}`",
                    w.algo_hash
                ));
            }
            _ => None,
        };

        let (frontier_cas_key, proof_qualified, witness_digest) = match qualified_witness {
            Some(w) => (
                hash_framed(
                    CAMPAIGN_FRONTIER_CAS_DOMAIN,
                    &[b"algo-proven", algo_hash.as_bytes()],
                ),
                true,
                Some(w.witness_digest.clone()),
            ),
            None => (
                hash_framed(
                    CAMPAIGN_FRONTIER_CAS_DOMAIN,
                    &[
                        b"structural-fallback",
                        algo_hash.as_bytes(),
                        fingerprints.strict_blake3.as_bytes(),
                        fingerprints.literal_blake3.as_bytes(),
                        fingerprints.shape_blake3.as_bytes(),
                    ],
                ),
                false,
                None,
            ),
        };

        Ok(Self {
            frontier_cas_key,
            algo_hash: algo_hash.to_owned(),
            fingerprints,
            proof_qualified,
            witness_digest,
        })
    }
}

/// Qualification verdict for Cairn `revision-classification.ncl` evidence transfer.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
pub enum TransferQualification {
    Qualified,
    Rejected { reason: String },
}

/// Witness emitted by Vein for Cairn `revision-classification.ncl` cross-revision
/// evidence transfer.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct CairnEvidenceTransferWitness {
    pub schema_version: String,
    pub source_tree_id: String,
    pub target_tree_id: String,
    pub witness: EquivCertWitnessRecord,
    pub qualification: TransferQualification,
    pub transfer_attestation_digest: String,
}

impl CairnEvidenceTransferWitness {
    /// Qualify or reject cross-revision evidence transfer fail-closed.
    ///
    /// Transfer is `Qualified` ONLY when `witness.soundness_verified && witness.pure_kernel_verified`
    /// and the witness carries at least one proved theorem and canonical digests.
    // r[impl derive.vein.semantic_cutoff_transfer]
    pub fn evaluate(
        source_tree_id: &str,
        target_tree_id: &str,
        witness: EquivCertWitnessRecord,
    ) -> Result<Self, String> {
        validate_digest(source_tree_id, "source_tree_id")?;
        validate_digest(target_tree_id, "target_tree_id")?;
        validate_digest(&witness.witness_digest, "witness.witness_digest")?;

        let qualification = if !witness.soundness_verified {
            TransferQualification::Rejected {
                reason: "EquivCert failed Lean soundness token scanner".to_owned(),
            }
        } else if !witness.pure_kernel_verified {
            TransferQualification::Rejected {
                reason: "EquivCert has not passed offline pure-kernel Lean 4 verification"
                    .to_owned(),
            }
        } else if witness.theorem_names.is_empty() {
            TransferQualification::Rejected {
                reason: "EquivCert declares zero equivalence theorems".to_owned(),
            }
        } else {
            TransferQualification::Qualified
        };

        let qual_tag: &[u8] = match &qualification {
            TransferQualification::Qualified => b"qualified",
            TransferQualification::Rejected { .. } => b"rejected",
        };
        let transfer_attestation_digest = hash_framed(
            CAIRN_TRANSFER_WITNESS_SCHEMA_V1,
            &[
                source_tree_id.as_bytes(),
                target_tree_id.as_bytes(),
                witness.witness_digest.as_bytes(),
                qual_tag,
            ],
        );

        Ok(Self {
            schema_version: CAIRN_TRANSFER_WITNESS_SCHEMA_V1.to_owned(),
            source_tree_id: source_tree_id.to_owned(),
            target_tree_id: target_tree_id.to_owned(),
            witness,
            qualification,
            transfer_attestation_digest,
        })
    }
}

// ===========================================================================
// 3. Anti-Unification Distillation, Rust<->Nickel Zero-Drift & Fleet Planner
// ===========================================================================

/// Vein anti-unification distillation mode (`--parameterize` / `--parameterize-closures`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AntiUnifyMode {
    /// `--parameterize`: literal anti-unification into typed helper parameters.
    Parameterize { max_params: usize },
    /// `--parameterize-closures`: literal + operator/predicate closure lifting.
    ParameterizeClosures { max_params: usize },
}

impl AntiUnifyMode {
    /// Convert into `vein-core`'s [`AutoParameterize`] extraction configuration.
    #[must_use]
    pub const fn to_auto_parameterize(self) -> AutoParameterize {
        match self {
            Self::Parameterize { max_params } => AutoParameterize::Enabled { max_params },
            Self::ParameterizeClosures { max_params } => {
                AutoParameterize::WithClosures { max_params }
            }
        }
    }

    /// Canonical CLI flag for this mode.
    #[must_use]
    pub const fn cli_flag(self) -> &'static str {
        match self {
            Self::Parameterize { .. } => "--parameterize",
            Self::ParameterizeClosures { .. } => "--parameterize-closures",
        }
    }
}

/// Compact Lean-proved parameterized recipe produced by anti-unification distillation.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct AntiUnifyParameterizeRecipeV1 {
    pub schema_version: String,
    pub mode: AntiUnifyMode,
    pub recipe_digest: String,
    pub before_tree_digest: String,
    pub after_tree_digest: String,
    pub action_ids: Vec<String>,
    pub affected_paths: Vec<String>,
    pub edit_count: usize,
    pub edits: Vec<FileEdit>,
    /// Transformed file contents keyed by `(repo, path)` for byte-exact equivalence checks.
    pub materialized_files: BTreeMap<SourceKey, String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean_soundness_cert_digest: Option<String>,
}

fn tree_digest_of_sources(sources: &BTreeMap<SourceKey, String>) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"vein.source-tree.v1\0");
    hasher.update(&(sources.len() as u64).to_be_bytes());
    for ((repo, path), content) in sources {
        hasher.update(&(repo.len() as u64).to_be_bytes());
        hasher.update(repo.as_bytes());
        hasher.update(&(path.len() as u64).to_be_bytes());
        hasher.update(path.as_bytes());
        hasher.update(&(content.len() as u64).to_be_bytes());
        hasher.update(content.as_bytes());
    }
    hasher.finalize().to_hex().to_string()
}

/// Run Vein's capture-avoiding anti-unification distillation pass (`--parameterize` or
/// `--parameterize-closures`) across in-memory Rust sources and return a deterministic
/// [`AntiUnifyParameterizeRecipeV1`] ready for Kiln's Recipe Distiller.
// r[impl derive.vein.anti_unify_distill]
pub fn distill_anti_unify_parameterize_recipe(
    sources: &BTreeMap<SourceKey, String>,
    mode: AntiUnifyMode,
    extract_to: Option<String>,
    lean_cert_source: Option<&str>,
) -> Result<AntiUnifyParameterizeRecipeV1, String> {
    if sources.is_empty() {
        return Err("anti-unification distillation requires at least one source file".to_owned());
    }
    let lean_soundness_cert_digest = match lean_cert_source {
        Some(cert_src) => {
            check_lean_proof_soundness_tokens(cert_src)?;
            Some(blake3::hash(cert_src.as_bytes()).to_hex().to_string())
        }
        None => None,
    };

    let analysis_cfg = AnalysisConfig {
        min_fn_tokens: 15,
        min_shared_shingles: 4,
        cross_repo: CrossRepoPolicy::IncludeSameRepo,
        ..Default::default()
    };
    let mut analyzer = Analyzer::new(analysis_cfg);
    for ((repo, path), src) in sources {
        analyzer.ingest_source(repo, path, src);
    }
    let report = analyzer.finish();

    let extract_cfg = ExtractConfig {
        extract_to,
        auto_parameterize: mode.to_auto_parameterize(),
        semantic_inference: SemanticInferencePolicy::Enabled,
        ..Default::default()
    };
    let plan = plan_extractions(&report, sources, &extract_cfg);

    let mut action_ids = Vec::new();
    let mut all_edits: Vec<FileEdit> = Vec::new();
    let mut edits_by_file: BTreeMap<SourceKey, Vec<FileEdit>> = BTreeMap::new();
    for action in &plan.actions {
        action_ids.push(action.id.clone());
        for edit in &action.edits {
            all_edits.push(edit.clone());
            edits_by_file
                .entry((edit.repo.clone(), edit.path.clone()))
                .or_default()
                .push(edit.clone());
        }
    }
    action_ids.sort();

    let mut materialized_files = sources.clone();
    let mut affected_paths = BTreeSet::new();
    for (key, file_edits) in &edits_by_file {
        let original = sources.get(key).map(String::as_str);
        let edit_refs: Vec<&FileEdit> = file_edits.iter().collect();
        let updated = apply_file_edits(original, &edit_refs)?;
        affected_paths.insert(format!("{}/{}", key.0, key.1));
        materialized_files.insert(key.clone(), updated);
    }

    let before_tree_digest = tree_digest_of_sources(sources);
    let after_tree_digest = tree_digest_of_sources(&materialized_files);
    let cert_bytes = lean_soundness_cert_digest.as_deref().unwrap_or("");
    let recipe_digest = hash_framed(
        ANTI_UNIFY_RECIPE_DOMAIN,
        &[
            mode.cli_flag().as_bytes(),
            before_tree_digest.as_bytes(),
            after_tree_digest.as_bytes(),
            cert_bytes.as_bytes(),
        ],
    );

    Ok(AntiUnifyParameterizeRecipeV1 {
        schema_version: ANTI_UNIFY_RECIPE_SCHEMA_V1.to_owned(),
        mode,
        recipe_digest,
        before_tree_digest,
        after_tree_digest,
        action_ids,
        affected_paths: affected_paths.into_iter().collect(),
        edit_count: all_edits.len(),
        edits: all_edits,
        materialized_files,
        lean_soundness_cert_digest,
    })
}

/// One fail-closed `--fail-on-weaker-rust-nickel-drift` violation where a Nickel contract
/// accepts inputs rejected by its paired Rust validator.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct WeakerRustNickelViolation {
    pub rust_site: String,
    pub nickel_site: String,
    pub signature_key: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_input_witness: Option<String>,
}

/// Verdict of `--fail-on-weaker-rust-nickel-drift` verification.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
pub enum RustNickelZeroDriftVerdict {
    ZeroDrift {
        proven_equivalent_count: usize,
        strictly_stronger_count: usize,
        incomparable_count: usize,
        summary: String,
    },
    WeakerDriftDetected {
        violations: Vec<WeakerRustNickelViolation>,
        summary: String,
    },
}

impl RustNickelZeroDriftVerdict {
    /// Returns `true` iff zero weaker Nickel contracts were detected.
    #[must_use]
    pub const fn passed(&self) -> bool {
        matches!(self, Self::ZeroDrift { .. })
    }
}

/// Fail-closed verifier for `vein --fail-on-weaker-rust-nickel-drift`.
///
/// Rejects whenever any [`RustNickelDriftFinding`] classifies a Nickel contract as
/// [`DriftRelation::StrictlyWeaker`] than its paired Rust validator.
// r[impl derive.vein.rust_nickel_fleet]
#[must_use]
pub fn verify_rust_nickel_zero_drift(
    findings: &[RustNickelDriftFinding],
) -> RustNickelZeroDriftVerdict {
    let mut proven_equivalent_count = 0usize;
    let mut strictly_stronger_count = 0usize;
    let mut incomparable_count = 0usize;
    let mut violations = Vec::new();

    for finding in findings {
        match finding.relation {
            DriftRelation::ProvenEquivalent => proven_equivalent_count += 1,
            DriftRelation::StrictlyStronger => strictly_stronger_count += 1,
            DriftRelation::Incomparable => incomparable_count += 1,
            DriftRelation::StrictlyWeaker => {
                violations.push(WeakerRustNickelViolation {
                    rust_site: format!(
                        "{}/{}::{} (L{})",
                        finding.rust_site.repo,
                        finding.rust_site.path,
                        finding.rust_site.symbol,
                        finding.rust_site.line
                    ),
                    nickel_site: format!(
                        "{}/{}::{} (L{})",
                        finding.nickel_site.repo,
                        finding.nickel_site.path,
                        finding.nickel_site.symbol,
                        finding.nickel_site.line
                    ),
                    signature_key: finding.signature_key.clone(),
                    counterexample: finding.counterexample.clone(),
                    full_input_witness: finding.full_input_witness.clone(),
                });
            }
        }
    }

    violations.sort_by(|a, b| {
        (a.nickel_site.as_str(), a.rust_site.as_str())
            .cmp(&(b.nickel_site.as_str(), b.rust_site.as_str()))
    });

    if violations.is_empty() {
        RustNickelZeroDriftVerdict::ZeroDrift {
            proven_equivalent_count,
            strictly_stronger_count,
            incomparable_count,
            summary: format!(
                "rust<->nickel zero-drift PASSED: {proven_equivalent_count} proven-equivalent, {strictly_stronger_count} strictly-stronger, {incomparable_count} incomparable, 0 weaker"
            ),
        }
    } else {
        let count = violations.len();
        RustNickelZeroDriftVerdict::WeakerDriftDetected {
            violations,
            summary: format!(
                "rust<->nickel zero-drift FAILED (--fail-on-weaker-rust-nickel-drift): {count} weaker Nickel contract(s) detected"
            ),
        }
    }
}

/// Active Kiln scope claim evaluated by `--respect-kiln-claims`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct KilnClaimScope {
    /// Repository slug (`owner/repo` or short `repo` name).
    pub repo: String,
    /// Claimed repo-relative unit/directory/file path, or `"."` for whole-repo claim.
    pub scope_path: String,
    /// Session identifier of the agent holding this claim.
    pub holder_session: String,
    /// Whether this claim is currently open.
    pub is_open: bool,
}

/// Candidate file skipped because an active peer Kiln claim covers its scope.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SkippedClaimedScope {
    pub repo: String,
    pub path: String,
    pub claimed_by_session: String,
    pub claimed_scope_path: String,
}

/// Unclaimed candidate file with its matched `FleetLeafIndex` functions and types.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct FleetConvergenceCandidate {
    pub repo: String,
    pub path: String,
    pub fn_matches: Vec<FleetExtractionMatch>,
    pub type_matches: Vec<FleetTypeMatch>,
}

/// Deterministic cross-repo `FleetLeafIndex` convergence plan honoring `--respect-kiln-claims`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct FleetConvergencePlan {
    pub respect_kiln_claims: bool,
    pub scanned_files: usize,
    pub skipped_claimed: Vec<SkippedClaimedScope>,
    pub candidates: Vec<FleetConvergenceCandidate>,
}

fn normalize_repo_slug(raw: &str) -> String {
    raw.trim().to_ascii_lowercase()
}

fn repo_matches_claim(candidate_repo: &str, claim_repo: &str) -> bool {
    let cand = normalize_repo_slug(candidate_repo);
    let claim = normalize_repo_slug(claim_repo);
    if cand == claim {
        return true;
    }
    let cand_short = cand.rsplit('/').next().unwrap_or(cand.as_str());
    let claim_short = claim.rsplit('/').next().unwrap_or(claim.as_str());
    !cand_short.is_empty() && cand_short == claim_short
}

fn scope_covers_path(scope_path: &str, candidate_path: &str) -> bool {
    let scope = scope_path
        .trim()
        .trim_start_matches("./")
        .trim_end_matches('/');
    let cand = candidate_path.trim().trim_start_matches("./");
    if scope == "." {
        return true;
    }
    if scope.is_empty() {
        return false;
    }
    cand == scope || cand.starts_with(&format!("{scope}/"))
}

/// Plan cross-repo `FleetLeafIndex` convergence over `candidate_files`, cleanly skipping
/// any `(repo, path)` covered by an active peer Kiln claim when `respect_kiln_claims` is
/// enabled.
// r[impl derive.vein.rust_nickel_fleet]
pub fn plan_fleet_convergence_respecting_claims(
    fleet_index: &FleetLeafIndex,
    candidate_files: &BTreeMap<SourceKey, String>,
    active_claims: &[KilnClaimScope],
    own_session: Option<&str>,
    respect_kiln_claims: bool,
    config: &AnalysisConfig,
) -> FleetConvergencePlan {
    let mut skipped_claimed = Vec::new();
    let mut candidates = Vec::new();
    let mut scanned_files = 0usize;

    for ((repo, path), source) in candidate_files {
        if respect_kiln_claims
            && let Some(blocking) = active_claims.iter().find(|claim| {
                claim.is_open
                    && own_session.is_none_or(|own| claim.holder_session != own)
                    && repo_matches_claim(repo, &claim.repo)
                    && scope_covers_path(&claim.scope_path, path)
            })
        {
            skipped_claimed.push(SkippedClaimedScope {
                repo: repo.clone(),
                path: path.clone(),
                claimed_by_session: blocking.holder_session.clone(),
                claimed_scope_path: blocking.scope_path.clone(),
            });
            continue;
        }

        scanned_files += 1;
        let Some(extracted) = extract_source_for_fleet_query(source, config) else {
            continue;
        };
        let fn_matches = fleet_index.query_extraction(repo, &extracted, config);
        let mut type_matches = Vec::new();
        for shape in &extracted.type_shapes {
            type_matches.extend(fleet_index.query_type_shape(repo, shape));
        }
        if !fn_matches.is_empty() || !type_matches.is_empty() {
            candidates.push(FleetConvergenceCandidate {
                repo: repo.clone(),
                path: path.clone(),
                fn_matches,
                type_matches,
            });
        }
    }

    FleetConvergencePlan {
        respect_kiln_claims,
        scanned_files,
        skipped_claimed,
        candidates,
    }
}

// ===========================================================================
// 4. Atomic Mneme v2/v3 Tombstone Chain, Lyapunov Ratchet & Multi-Hunk Bisector
// ===========================================================================

/// Atomic envelope binding Mneme v2 `record_with_predecessor` tombstones and v3 epistemic
/// records to `(drv_id, kamacite_receipt_digest)` in one BLAKE3 chain hash.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct MnemeTombstoneChainReceipt {
    pub schema_version: String,
    pub drv_id: String,
    pub kamacite_receipt_digest: String,
    pub resolved_tombstone_count: usize,
    pub new_relation_count: usize,
    /// Mneme v2 workspace command with `(drv-id, kamacite-receipt-digest)` bound onto
    /// every `resolved` predecessor tombstone record.
    pub v2_lifecycle_command: Value,
    /// Mneme v3 epistemic workspace command carrying `kamacite-receipt-blake3` provenance.
    pub v3_epistemic_command: Value,
    /// Current lifecycle entity external IDs to persist for the next run.
    pub current_unit_ext_ids: BTreeSet<String>,
    /// Current lifecycle relation IDs to persist for the next run.
    pub current_relation_ids: BTreeSet<String>,
    /// Atomic BLAKE3 digest binding `(drv_id, kamacite_receipt_digest, v2_command, v3_command)`.
    pub chain_digest: String,
}

fn attach_tombstone_provenance(command: &mut Value, drv_id: &str, kamacite_receipt_digest: &str) {
    let Some(records) = command.get_mut("records").and_then(Value::as_array_mut) else {
        return;
    };
    for rec in records {
        let Some(fields) = rec.get_mut("fields").and_then(Value::as_array_mut) else {
            continue;
        };
        // `mneme-record` layout in `mneme.rs`:
        // [0]=version, [1]=record_type, [2]=record-id, [3]=revision-id, [4]=predecessor,
        // [5]=scope, [6]=time, [7]=payload
        let has_predecessor = fields
            .get(4)
            .and_then(|v| v.get("label"))
            .and_then(|l| l.get("v"))
            .and_then(Value::as_str)
            == Some("revision-id");
        if !has_predecessor {
            continue;
        }
        let Some(payload_entries) = fields
            .get_mut(7)
            .and_then(|p| p.get_mut("entries"))
            .and_then(Value::as_array_mut)
        else {
            continue;
        };
        for entry in payload_entries {
            let is_props = entry
                .get("key")
                .and_then(|k| k.get("v"))
                .and_then(Value::as_str)
                == Some("properties");
            if !is_props {
                continue;
            }
            if let Some(prop_entries) = entry
                .get_mut("value")
                .and_then(|v| v.get_mut("entries"))
                .and_then(Value::as_array_mut)
            {
                prop_entries.push(json!({
                    "t": "entry",
                    "key": { "t": "symbol", "v": "drv-id" },
                    "value": { "t": "string", "v": drv_id }
                }));
                prop_entries.push(json!({
                    "t": "entry",
                    "key": { "t": "symbol", "v": "kamacite-receipt-digest" },
                    "value": { "t": "string", "v": kamacite_receipt_digest }
                }));
                prop_entries.sort_by(|a, b| {
                    let ka = a
                        .get("key")
                        .and_then(|k| k.get("v"))
                        .and_then(Value::as_str)
                        .unwrap_or("");
                    let kb = b
                        .get("key")
                        .and_then(|k| k.get("v"))
                        .and_then(Value::as_str)
                        .unwrap_or("");
                    ka.cmp(kb)
                });
            }
        }
    }
}

/// Build an atomic Mneme v2/v3 tombstone chain binding `mneme::build_workspace_command_v2`
/// (`record_with_predecessor` tombstones) and `mneme::build_epistemic_workspace_command`
/// to `(drv_id, kamacite_receipt_digest)`.
// r[impl derive.vein.mneme_tombstone_chain]
pub fn build_atomic_mneme_tombstone_chain(
    drv_id: &str,
    kamacite_receipt_digest: &str,
    lifecycle_input: &MnemeLifecycleInput<'_>,
    epistemic_input: &MnemeEpistemicInput<'_>,
) -> Result<MnemeTombstoneChainReceipt, String> {
    validate_digest(drv_id, "drv_id")?;
    validate_digest(kamacite_receipt_digest, "kamacite_receipt_digest")?;

    let MnemeLifecycleOutput {
        mut command,
        current_unit_ext_ids,
        current_relation_ids,
        new_relations,
        resolved_relations,
    } = build_workspace_command_v2(lifecycle_input);

    attach_tombstone_provenance(&mut command, drv_id, kamacite_receipt_digest);

    let mut bound_epistemic = *epistemic_input;
    bound_epistemic.kamacite_receipt_blake3 = Some(kamacite_receipt_digest);
    let v3_epistemic_command = build_epistemic_workspace_command(&bound_epistemic);

    let v2_bytes = serde_json::to_vec(&command)
        .map_err(|e| format!("failed to serialize v2 lifecycle command: {e}"))?;
    let v3_bytes = serde_json::to_vec(&v3_epistemic_command)
        .map_err(|e| format!("failed to serialize v3 epistemic command: {e}"))?;
    let chain_digest = hash_framed(
        MNEME_TOMBSTONE_CHAIN_DOMAIN,
        &[
            drv_id.as_bytes(),
            kamacite_receipt_digest.as_bytes(),
            &v2_bytes,
            &v3_bytes,
        ],
    );

    Ok(MnemeTombstoneChainReceipt {
        schema_version: MNEME_TOMBSTONE_CHAIN_SCHEMA_V1.to_owned(),
        drv_id: drv_id.to_owned(),
        kamacite_receipt_digest: kamacite_receipt_digest.to_owned(),
        resolved_tombstone_count: resolved_relations,
        new_relation_count: new_relations,
        v2_lifecycle_command: command,
        v3_epistemic_command,
        current_unit_ext_ids,
        current_relation_ids,
        chain_digest,
    })
}

/// Monotonic Lyapunov ratchet verdict enforcing non-increasing duplication and zero weaker
/// Rust<->Nickel contract drift (`VeinRatchetAndCalls.lean`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
pub enum RatchetVerdict {
    /// Strictly non-increasing duplication & zero weaker Rust<->Nickel drift.
    Monotonic {
        resolved_matches: usize,
        resolved_clusters: usize,
        resolved_type_clusters: usize,
        status_line: String,
        summary: String,
    },
    /// Regressed duplication or weaker Rust<->Nickel contract drift (fail-closed).
    Regressed {
        new_matches: usize,
        new_clusters: usize,
        grown_clusters: usize,
        new_type_clusters: usize,
        weaker_rust_nickel_drift: usize,
        status_line: String,
        summary: String,
    },
}

impl RatchetVerdict {
    /// Returns `"RATCHET_STATUS=MONOTONIC"` or `"RATCHET_STATUS=REGRESSED"`.
    #[must_use]
    pub const fn status_line(&self) -> &'static str {
        match self {
            Self::Monotonic { .. } => RATCHET_STATUS_MONOTONIC,
            Self::Regressed { .. } => RATCHET_STATUS_REGRESSED,
        }
    }

    /// Returns `true` iff the ratchet verdict is strictly monotonic.
    #[must_use]
    pub const fn is_monotonic(&self) -> bool {
        matches!(self, Self::Monotonic { .. })
    }
}

/// Evaluate the monotonic Lyapunov trunk ratchet against `baseline` using strict zero-growth
/// policy (`RatchetPolicy::default()`) and zero weaker Rust<->Nickel contract drift.
// r[impl derive.vein.lyapunov_bisect]
#[must_use]
pub fn evaluate_lyapunov_ratchet(
    baseline: &BaselineSnapshot,
    current: &AnalysisReport,
    rust_nickel_findings: &[RustNickelDriftFinding],
) -> (RatchetVerdict, RatchetDiff) {
    let strict_policy = RatchetPolicy::default();
    let diff = diff_against_baseline(baseline, current, &strict_policy);
    let weaker_rust_nickel_drift = rust_nickel_findings
        .iter()
        .filter(|f| f.relation == DriftRelation::StrictlyWeaker)
        .count();

    let verdict = if diff.passed && weaker_rust_nickel_drift == 0 {
        RatchetVerdict::Monotonic {
            resolved_matches: diff.resolved_match_count,
            resolved_clusters: diff.resolved_cluster_count,
            resolved_type_clusters: diff.resolved_type_cluster_count,
            status_line: RATCHET_STATUS_MONOTONIC.to_owned(),
            summary: format!("{RATCHET_STATUS_MONOTONIC}: {}", diff.summary),
        }
    } else {
        RatchetVerdict::Regressed {
            new_matches: diff.new_matches.len(),
            new_clusters: diff.new_clusters.len(),
            grown_clusters: diff.grown_clusters.len(),
            new_type_clusters: diff.new_type_clusters.len(),
            weaker_rust_nickel_drift,
            status_line: RATCHET_STATUS_REGRESSED.to_owned(),
            summary: format!(
                "{RATCHET_STATUS_REGRESSED}: {} (weaker_rust_nickel_drift={weaker_rust_nickel_drift})",
                diff.summary
            ),
        }
    };
    (verdict, diff)
}

/// Deterministic outcome of binary-search multi-hunk bisection (`VeinEditsAndScanner.lean`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct BisectHunksResult<E> {
    /// Sorted indices of isolated minimal failing hunks.
    pub failing_indices: Vec<usize>,
    /// Sorted indices of hunks forming a verified safe rollback subset.
    pub passing_indices: Vec<usize>,
    /// Total number of verification probes executed.
    pub probe_count: usize,
    /// True iff even the empty hunk set `&[]` failed verification (base broken).
    pub base_already_failing: bool,
    /// First observed failure diagnostic from the full hunk set or base probe.
    pub first_error: Option<E>,
}

/// Deterministically bisect a failing sequence of multi-hunk edits (`hunks`) via binary
/// search (`VeinEditsAndScanner.lean`) to isolate minimal failing hunk indices and compute
/// a verified passing rollback subset.
///
/// - Probes the full set first (`O(1)` fast path when all hunks pass).
/// - Checks `&[]` when the full set fails so a broken base fails closed immediately.
/// - Repeatedly isolates the earliest failing prefix boundary via binary search in
///   `O(log n)` probes per culprit hunk, removing each culprit until the remaining subset
///   verifies cleanly.
// r[impl derive.vein.lyapunov_bisect]
pub fn bisect_failing_hunks<H, E, F>(hunks: &[H], mut verify: F) -> BisectHunksResult<E>
where
    F: FnMut(&[&H]) -> Result<(), E>,
{
    let mut probe_count = 0usize;
    let all_refs: Vec<&H> = hunks.iter().collect();
    probe_count += 1;
    let first_error = match verify(&all_refs) {
        Ok(()) => {
            return BisectHunksResult {
                failing_indices: Vec::new(),
                passing_indices: (0..hunks.len()).collect(),
                probe_count,
                base_already_failing: false,
                first_error: None,
            };
        }
        Err(err) => err,
    };

    // Fail closed if the empty set (unmodified base) already fails verification.
    probe_count += 1;
    if let Err(base_err) = verify(&[]) {
        return BisectHunksResult {
            failing_indices: Vec::new(),
            passing_indices: Vec::new(),
            probe_count,
            base_already_failing: true,
            first_error: Some(base_err),
        };
    }

    let mut active_indices: Vec<usize> = (0..hunks.len()).collect();
    let mut failing_indices: Vec<usize> = Vec::new();

    while !active_indices.is_empty() {
        // Binary search for the smallest prefix length `k` in `1..=active_indices.len()`
        // whose subset fails verification. Invariant: prefix `lo` passes, prefix `hi` fails.
        let mut lo = 0usize;
        let mut hi = active_indices.len();
        while lo + 1 < hi {
            let mid = lo + (hi - lo) / 2;
            let subset: Vec<&H> = active_indices[..mid].iter().map(|&i| &hunks[i]).collect();
            probe_count += 1;
            if verify(&subset).is_ok() {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        // `active_indices[hi - 1]` is the transition hunk that flips prefix from pass -> fail.
        let culprit = active_indices.remove(hi - 1);
        failing_indices.push(culprit);

        if active_indices.is_empty() {
            break;
        }
        let remaining: Vec<&H> = active_indices.iter().map(|&i| &hunks[i]).collect();
        probe_count += 1;
        if verify(&remaining).is_ok() {
            break;
        }
    }

    failing_indices.sort_unstable();
    active_indices.sort_unstable();

    BisectHunksResult {
        failing_indices,
        passing_indices: active_indices,
        probe_count,
        base_already_failing: false,
        first_error: Some(first_error),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::index::ExactMatchKind;
    use crate::mneme::MnemeConsolidationOutcome;
    use crate::semantic_drift::DriftSite;

    fn hex(ch: char) -> String {
        ch.to_string().repeat(BLAKE3_HEX_LEN)
    }

    const SAMPLE_EQUIV_LEAN: &str = r#"
-- Auto-generated Lean 4 equivalence proof synthesized by `vein --find-algo-equiv`.
def left_fn (x : Bool) : Bool := !(!x)
def right_fn (x : Bool) : Bool := x
theorem vein_equiv_double_neg (x : Bool) : left_fn x = right_fn x := by
  cases x <;> rfl
"#;

    const SAMPLE_RUST_NICKEL_LEAN: &str = r#"
-- Auto-generated Lean 4 Rust <-> Nickel equivalence/drift probe synthesized by `vein`.
def rust_ok (n : UInt64) : Bool := n >= 1
def nickel_ok (n : UInt64) : Bool := !(n == 0)
theorem vein_rn_port_equiv (n : UInt64) : rust_ok n = nickel_ok n := by
  cases n <;> simp [rust_ok, nickel_ok]
"#;

    // r[verify derive.vein.floating_tips]
    #[test]
    fn floating_tip_derivation_enforces_acyclicity_soundness_and_idempotent_cutoff() {
        let mut dep_graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        dep_graph
            .entry("app".to_owned())
            .or_default()
            .insert("mid".to_owned());
        dep_graph
            .entry("mid".to_owned())
            .or_default()
            .insert("leaf".to_owned());

        // Cycle introduction fails closed via VeinAcyclicity.lean refinement.
        let cycle_err = VeinFloatingTipDerivationV1::build(&VeinFloatingTipInput {
            parent_tree_id: &hex('1'),
            output_tree_id: &hex('2'),
            mode: VeinFloatingTipMode::ConsolidateAlgoEquiv,
            recipe_digest: &hex('a'),
            tool_closure_digest: &hex('b'),
            respect_kiln_claims: true,
            existing_dep_graph: &dep_graph,
            proposed_dep_edges: &[("leaf".to_owned(), "app".to_owned())],
            equiv_cert_lean: Some(("proofs/EquivCerts.lean", SAMPLE_EQUIV_LEAN)),
            rust_nickel_cert_lean: None,
            compiler_lab_audit_blake3: Some(&hex('c')),
        })
        .unwrap_err();
        assert!(cycle_err.contains("VeinAcyclicity"), "{cycle_err}");

        // Unsound `sorry` cert fails closed.
        let sorry_err = VeinFloatingTipDerivationV1::build(&VeinFloatingTipInput {
            parent_tree_id: &hex('1'),
            output_tree_id: &hex('2'),
            mode: VeinFloatingTipMode::FixAllDrift,
            recipe_digest: &hex('a'),
            tool_closure_digest: &hex('b'),
            respect_kiln_claims: true,
            existing_dep_graph: &dep_graph,
            proposed_dep_edges: &[],
            equiv_cert_lean: Some(("proofs/EquivCerts.lean", "theorem bad : True := by sorry")),
            rust_nickel_cert_lean: None,
            compiler_lab_audit_blake3: None,
        })
        .unwrap_err();
        assert!(sorry_err.contains("sorry"), "{sorry_err}");

        // Absolute `--cert-logical-path` fails closed.
        let path_err = CertLogicalArtifact::from_lean_source("/tmp/EquivCerts.lean", SAMPLE_EQUIV_LEAN)
            .unwrap_err();
        assert!(path_err.contains("repo-relative"), "{path_err}");

        // Valid acyclic pass + idempotent rerun hitting BLAKE3 early cutoff.
        let pass1 = VeinFloatingTipDerivationV1::build(&VeinFloatingTipInput {
            parent_tree_id: &hex('1'),
            output_tree_id: &hex('2'),
            mode: VeinFloatingTipMode::FixAllDriftAndConsolidate,
            recipe_digest: &hex('a'),
            tool_closure_digest: &hex('b'),
            respect_kiln_claims: true,
            existing_dep_graph: &dep_graph,
            proposed_dep_edges: &[("app".to_owned(), "leaf".to_owned())],
            equiv_cert_lean: Some(("proofs/EquivCerts.lean", SAMPLE_EQUIV_LEAN)),
            rust_nickel_cert_lean: Some(("proofs/RustNickelEquivCerts.lean", SAMPLE_RUST_NICKEL_LEAN)),
            compiler_lab_audit_blake3: Some(&hex('c')),
        })
        .expect("valid floating tip");
        assert!(pass1.acyclic_verified);
        assert!(!pass1.early_cutoff_hit);
        assert_eq!(
            pass1.kamacite_chain.cert_logical_paths,
            vec!["proofs/EquivCerts.lean", "proofs/RustNickelEquivCerts.lean"]
        );

        let rerun = VeinFloatingTipDerivationV1::build(&VeinFloatingTipInput {
            parent_tree_id: &hex('2'),
            output_tree_id: &hex('2'),
            mode: VeinFloatingTipMode::FixAllDriftAndConsolidate,
            recipe_digest: &hex('a'),
            tool_closure_digest: &hex('b'),
            respect_kiln_claims: true,
            existing_dep_graph: &dep_graph,
            proposed_dep_edges: &[],
            equiv_cert_lean: Some(("proofs/EquivCerts.lean", SAMPLE_EQUIV_LEAN)),
            rust_nickel_cert_lean: Some(("proofs/RustNickelEquivCerts.lean", SAMPLE_RUST_NICKEL_LEAN)),
            compiler_lab_audit_blake3: Some(&hex('c')),
        })
        .expect("valid rerun");
        assert!(rerun.early_cutoff_hit);
        assert_eq!(pass1.verify_idempotent_cutoff(&rerun), Ok(true));
    }

    // r[verify derive.vein.semantic_cutoff_transfer]
    #[test]
    fn three_tier_fingerprints_and_equiv_witness_collapse_campaign_frontier_and_qualify_cairn() {
        let src_a = r#"
            pub struct Job { pub id: String, pub count: u64 }
            pub fn verify_digest(bytes: &[u8]) -> usize {
                let mut acc = 0usize;
                for b in bytes { acc = acc.wrapping_add(*b as usize); }
                acc
            }
        "#;
        let src_b = r#"
            pub struct Task { pub count: u64, pub id: String }
            pub fn check_digest(raw: &[u8]) -> usize {
                let mut total = 1usize;
                for byte in raw { total = total.wrapping_add(*byte as usize); }
                total
            }
        "#;
        let cfg = AnalysisConfig {
            min_fn_tokens: 10,
            ..Default::default()
        };
        let fps_a = ThreeTierFingerprint::extract_from_rust_source("repo-a", "src/a.rs", src_a, &cfg)
            .expect("extract a");
        let fps_b = ThreeTierFingerprint::extract_from_rust_source("repo-b", "src/b.rs", src_b, &cfg)
            .expect("extract b");
        let fp_a = fps_a.get("verify_digest").expect("fp_a").clone();
        let fp_b = fps_b.get("check_digest").expect("fp_b").clone();
        // Different literal (`0usize` vs `1usize`) -> strict differs, literal & shape match!
        assert_ne!(fp_a.strict_blake3, fp_b.strict_blake3);
        assert_eq!(fp_a.literal_blake3, fp_b.literal_blake3);
        assert_eq!(fp_a.shape_blake3, fp_b.shape_blake3);

        // Pure-kernel witness collapses two syntactically different branches to ONE campaign CAS key.
        let algo_hash = hex('9');
        let witness_a = EquivCertWitnessRecord::from_cert_source(
            &algo_hash,
            fp_a.clone(),
            "proofs/EquivCerts.lean",
            SAMPLE_EQUIV_LEAN,
            true,
        )
        .expect("witness a");
        let witness_b = EquivCertWitnessRecord::from_cert_source(
            &algo_hash,
            fp_b.clone(),
            "proofs/EquivCerts.lean",
            SAMPLE_EQUIV_LEAN,
            true,
        )
        .expect("witness b");
        let cas_a = CampaignFrontierDedupKey::derive(&algo_hash, fp_a.clone(), Some(&witness_a))
            .expect("cas a");
        let cas_b = CampaignFrontierDedupKey::derive(&algo_hash, fp_b.clone(), Some(&witness_b))
            .expect("cas b");
        assert!(cas_a.proof_qualified);
        assert_eq!(cas_a.frontier_cas_key, cas_b.frontier_cas_key);

        // Without pure-kernel verification, Cairn transfer fails closed.
        let unverified = EquivCertWitnessRecord::from_cert_source(
            &algo_hash,
            fp_a,
            "proofs/EquivCerts.lean",
            SAMPLE_EQUIV_LEAN,
            false,
        )
        .expect("unverified witness");
        let rejected =
            CairnEvidenceTransferWitness::evaluate(&hex('1'), &hex('2'), unverified).unwrap();
        assert!(matches!(
            rejected.qualification,
            TransferQualification::Rejected { .. }
        ));

        let qualified =
            CairnEvidenceTransferWitness::evaluate(&hex('1'), &hex('2'), witness_a).unwrap();
        assert_eq!(qualified.qualification, TransferQualification::Qualified);
    }

    // r[verify derive.vein.anti_unify_distill]
    #[test]
    fn anti_unify_distillation_compresses_repetitive_functions_into_parameterized_recipe() {
        let src = r#"
pub fn validate_alpha(input: &[u8]) -> Result<usize, &'static str> {
    let mut sum = 0usize;
    for b in input {
        sum = sum.wrapping_add(*b as usize);
    }
    if sum < 10usize {
        return Err("alpha-too-small");
    }
    Ok(sum)
}

pub fn validate_beta(data: &[u8]) -> Result<usize, &'static str> {
    let mut acc = 0usize;
    for byte in data {
        acc = acc.wrapping_add(*byte as usize);
    }
    if acc < 20usize {
        return Err("beta-too-small");
    }
    Ok(acc)
}
"#;
        let mut sources = BTreeMap::new();
        sources.insert(("demo".to_owned(), "src/lib.rs".to_owned()), src.to_owned());

        let recipe = distill_anti_unify_parameterize_recipe(
            &sources,
            AntiUnifyMode::Parameterize { max_params: 4 },
            None,
            Some(SAMPLE_EQUIV_LEAN),
        )
        .expect("distill recipe");
        assert_eq!(recipe.schema_version, ANTI_UNIFY_RECIPE_SCHEMA_V1);
        assert!(recipe.edit_count > 0, "expected parameterized helper edits");
        assert_ne!(recipe.before_tree_digest, recipe.after_tree_digest);
        assert!(recipe.lean_soundness_cert_digest.is_some());
        let updated = recipe
            .materialized_files
            .get(&("demo".to_owned(), "src/lib.rs".to_owned()))
            .expect("updated file");
        assert!(syn::parse_file(updated).is_ok(), "updated Rust must parse");
    }

    // r[verify derive.vein.rust_nickel_fleet]
    #[test]
    fn rust_nickel_zero_drift_fails_closed_and_fleet_planner_respects_kiln_claims() {
        let site = |repo: &str, path: &str, sym: &str| DriftSite {
            repo: repo.to_owned(),
            path: path.to_owned(),
            symbol: sym.to_owned(),
            line: 10,
        };
        let eq_finding = RustNickelDriftFinding {
            rust_site: site("mantle", "src/digest.rs", "is_blake3_hex"),
            nickel_site: site("mantle", "contracts.ncl", "Blake3Hex"),
            relation: DriftRelation::ProvenEquivalent,
            signature_key: "str->bool".to_owned(),
            shared_stems: vec!["blake3".to_owned()],
            rust_ir: "ir".to_owned(),
            nickel_ir: "ir".to_owned(),
            counterexample: None,
            full_input_witness: None,
            high_confidence: true,
        };
        assert!(verify_rust_nickel_zero_drift(std::slice::from_ref(&eq_finding)).passed());

        let weaker = RustNickelDriftFinding {
            relation: DriftRelation::StrictlyWeaker,
            counterexample: Some("A".to_owned()),
            ..eq_finding
        };
        let verdict = verify_rust_nickel_zero_drift(&[weaker]);
        assert!(!verdict.passed());
        assert!(matches!(
            verdict,
            RustNickelZeroDriftVerdict::WeakerDriftDetected { ref violations, .. } if violations.len() == 1
        ));

        // Build a FleetLeafIndex with one helper, then verify --respect-kiln-claims skips claimed file.
        let helper_src = r#"
pub fn checksum_bytes(bytes: &[u8]) -> usize {
    let mut acc = 0usize;
    for b in bytes {
        acc = acc.wrapping_mul(31).wrapping_add(*b as usize);
    }
    acc
}
"#;
        let leaf = crate::fleet_index::LeafCrateInput {
            crate_name: "shared_leaf".to_owned(),
            package_name: "shared-leaf".to_owned(),
            repo: "shared-leaf".to_owned(),
            files: vec![("src/lib.rs".to_owned(), helper_src.to_owned())],
        };
        let cfg = AnalysisConfig {
            min_fn_tokens: 10,
            min_shared_shingles: 3,
            ..Default::default()
        };
        let index = FleetLeafIndex::build(&[leaf], &cfg);
        let mut files = BTreeMap::new();
        files.insert(
            ("consumer-a".to_owned(), "crates/claimed/src/lib.rs".to_owned()),
            helper_src.to_owned(),
        );
        files.insert(
            ("consumer-a".to_owned(), "crates/free/src/lib.rs".to_owned()),
            helper_src.to_owned(),
        );
        let claims = vec![KilnClaimScope {
            repo: "onixresearch/consumer-a".to_owned(),
            scope_path: "crates/claimed".to_owned(),
            holder_session: "peer-agent-42".to_owned(),
            is_open: true,
        }];
        let plan = plan_fleet_convergence_respecting_claims(
            &index,
            &files,
            &claims,
            Some("my-session"),
            true,
            &cfg,
        );
        assert_eq!(plan.skipped_claimed.len(), 1);
        assert_eq!(plan.skipped_claimed[0].path, "crates/claimed/src/lib.rs");
        assert_eq!(plan.scanned_files, 1);
        assert_eq!(plan.candidates.len(), 1);
        assert_eq!(plan.candidates[0].path, "crates/free/src/lib.rs");
        assert_eq!(
            plan.candidates[0].fn_matches[0].best_match.match_kind,
            ExactMatchKind::ExactNormalizedAst
        );
    }

    // r[verify derive.vein.mneme_tombstone_chain]
    // r[verify derive.vein.lyapunov_bisect]
    #[test]
    fn atomic_mneme_tombstone_chain_lyapunov_ratchet_and_bisector_work_end_to_end() {
        let shared = r#"
pub fn fold_sum(bytes: &[u8]) -> usize {
    let mut acc = 0usize;
    for b in bytes {
        acc = acc.wrapping_mul(17).wrapping_add(*b as usize);
    }
    acc
}
"#;
        let extra = r#"
pub fn tally_words(words: &[&str]) -> usize {
    let mut total = 0usize;
    for w in words {
        if w.len() > 4 && w.starts_with('a') {
            total += w.len() * 2;
        } else if w.is_empty() {
            total = total.saturating_sub(1);
        } else {
            total += 1;
        }
    }
    total
}
"#;
        let run_report = |files: &[(&str, &str, &str)]| {
            let mut a = Analyzer::new(AnalysisConfig {
                min_fn_tokens: 10,
                min_shared_shingles: 3,
                ..Default::default()
            });
            for (r, p, s) in files {
                a.ingest_source(r, p, s);
            }
            a.finish()
        };

        let report_before = run_report(&[
            ("alpha", "src/lib.rs", shared),
            ("beta", "src/lib.rs", shared),
        ]);
        let report_resolved = run_report(&[
            ("alpha", "src/lib.rs", shared),
            ("beta", "src/lib.rs", extra),
        ]);
        let report_regressed = run_report(&[
            ("alpha", "src/lib.rs", &format!("{shared}\n{extra}")),
            ("beta", "src/lib.rs", &format!("{shared}\n{extra}")),
        ]);

        // Mneme v2/v3 atomic tombstone chain binds (drv_id, kamacite_receipt_digest).
        let empty = BTreeSet::new();
        let prev = build_workspace_command_v2(&MnemeLifecycleInput {
            report: &report_before,
            previous_unit_ext_ids: &empty,
            previous_relation_ids: &empty,
            base_revision: &hex('0'),
            scope_class: "project",
            scope_local: "onix-engineering",
            idempotency_key: "run-0",
            recorded_at_ns: 1,
            recorded_order: 1,
        });
        assert!(!prev.current_relation_ids.is_empty());

        let drv_id = hex('d');
        let kamacite = hex('e');
        let outcome = MnemeConsolidationOutcome {
            shared_crate_name: "vein-shared-core".to_owned(),
            applied: true,
            consolidated_classes: 1,
            lean_verified_members: 2,
            rewritten_functions: 1,
            adopted_drift_functions: 0,
            proof_cert_path: Some("proofs/EquivCerts.lean".to_owned()),
            kamacite_receipt_blake3: Some(kamacite.clone()),
            compiler_lab_audit_blake3: None,
            lean_version: Some("4.16.0".to_owned()),
        };
        let chain = build_atomic_mneme_tombstone_chain(
            &drv_id,
            &kamacite,
            &MnemeLifecycleInput {
                report: &report_resolved,
                previous_unit_ext_ids: &prev.current_unit_ext_ids,
                previous_relation_ids: &prev.current_relation_ids,
                base_revision: &hex('1'),
                scope_class: "project",
                scope_local: "onix-engineering",
                idempotency_key: "run-1",
                recorded_at_ns: 2,
                recorded_order: 2,
            },
            &MnemeEpistemicInput {
                algo_matches: &[],
                semantic_drift: &[],
                rust_nickel_drift: &[],
                fleet_index: None,
                consolidation_outcomes: &[outcome],
                lean_verified: true,
                lean_version: Some("4.16.0"),
                kamacite_receipt_blake3: Some(&kamacite),
                compiler_lab_audit_blake3: None,
                base_revision: &hex('1'),
                scope_class: "project",
                scope_local: "onix-engineering",
                idempotency_key: "run-1-epistemic",
                recorded_at_ns: 2,
                recorded_order: 3,
            },
        )
        .expect("atomic tombstone chain");
        assert!(chain.resolved_tombstone_count > 0);
        let v2_text = serde_json::to_string(&chain.v2_lifecycle_command).unwrap();
        assert!(v2_text.contains(&drv_id));
        assert!(v2_text.contains(&kamacite));
        assert!(is_canonical_blake3_hex(&chain.chain_digest));

        // Monotonic Lyapunov ratchet passes on resolution and fails closed on regression.
        let baseline = BaselineSnapshot::from_report(&report_before);
        let (verdict_ok, _) = evaluate_lyapunov_ratchet(&baseline, &report_resolved, &[]);
        assert!(verdict_ok.is_monotonic());
        assert_eq!(verdict_ok.status_line(), RATCHET_STATUS_MONOTONIC);

        let (verdict_bad, _) = evaluate_lyapunov_ratchet(&baseline, &report_regressed, &[]);
        assert!(!verdict_bad.is_monotonic());
        assert_eq!(verdict_bad.status_line(), RATCHET_STATUS_REGRESSED);

        // Deterministic binary-search bisection isolates minimal failing hunks cleanly.
        let hunks: Vec<usize> = (0..16).collect();
        let res = bisect_failing_hunks(&hunks, |subset| {
            if subset.iter().any(|&&h| h == 5 || h == 11) {
                Err("verification failed on bad hunk")
            } else {
                Ok(())
            }
        });
        assert!(!res.base_already_failing);
        assert_eq!(res.failing_indices, vec![5, 11]);
        assert_eq!(res.passing_indices.len(), 14);
        assert!(!res.passing_indices.contains(&5));
        assert!(!res.passing_indices.contains(&11));
        // O(k log n) probes, well below linear scan (16 * 2).
        assert!(res.probe_count <= 14, "probes={}", res.probe_count);

        // Broken base fails closed immediately.
        let broken_base = bisect_failing_hunks(&hunks, |_| Err("base broken"));
        assert!(broken_base.base_already_failing);
        assert!(broken_base.passing_indices.is_empty());
    }
}
