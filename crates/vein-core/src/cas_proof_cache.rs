//! Pure, zero-I/O BLAKE3 Content-Addressed Proof Cache (`vein-cas-proof-cache/v1`).
//!
//! Computes deterministic cache keys over:
//! - Canonical sorted `(relative_source_path, b3(bytes))` entries
//! - The `vein` tool binary BLAKE3 hash
//!
//! Every cached [`CasProofRecord`] carries a domain-separated `proof_digest` over all
//! record fields. Lookups recompute `proof_digest` fail-closed and return
//! [`CasLookupOutcome::Tampered`] on any parse error, schema mismatch, key mismatch,
//! or 1-byte tamper in the serialized JSON.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::ca_store::CaBlobDigest;

/// Canonical JSON schema identifier for [`CasProofRecord`] entries.
pub const CAS_PROOF_CACHE_SCHEMA_V1: &str = "vein-cas-proof-cache/v1";

/// Domain separation prefix for [`CasProofKeyInput::compute_key`].
const CAS_KEY_DOMAIN: &[u8] = b"vein-cas-proof-key/v1\0";

/// Domain separation prefix for [`compute_proof_digest`].
const CAS_PROOF_DIGEST_DOMAIN: &[u8] = b"vein-cas-proof-digest/v1\0";

/// Inputs that uniquely determine a cached `vein` proof/guard result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CasProofKeyInput {
    /// Sorted map of canonical relative source path (`/`-separated) -> BLAKE3 of file bytes.
    pub sources: BTreeMap<String, CaBlobDigest>,
    /// BLAKE3 digest of the `vein` tool binary.
    pub tool_binary_hash: CaBlobDigest,
}

impl CasProofKeyInput {
    /// Construct a key input from raw `(relative_source_path, bytes)` pairs and a tool binary hash.
    ///
    /// Paths are normalized to `/` separators and stored in a [`BTreeMap`] so the resulting key
    /// is independent of input iteration order.
    pub fn from_raw_sources<'a, I>(sources: I, tool_binary_hash: CaBlobDigest) -> Self
    where
        I: IntoIterator<Item = (&'a str, &'a [u8])>,
    {
        let mut map = BTreeMap::new();
        for (rel_path, bytes) in sources {
            let normalized = normalize_rel_path(rel_path);
            map.insert(normalized, CaBlobDigest::from_bytes(bytes));
        }
        Self {
            sources: map,
            tool_binary_hash,
        }
    }

    /// Construct a key input from pre-hashed `(relative_source_path, digest)` entries.
    pub fn from_source_hashes(
        sources: BTreeMap<String, CaBlobDigest>,
        tool_binary_hash: CaBlobDigest,
    ) -> Self {
        let normalized = sources
            .into_iter()
            .map(|(path, digest)| (normalize_rel_path(&path), digest))
            .collect();
        Self {
            sources: normalized,
            tool_binary_hash,
        }
    }

    /// Compute the canonical domain-separated BLAKE3 cache key.
    ///
    /// All variable-length fields are prefixed with their `u64` little-endian byte length so
    /// boundary shifts between paths, digests, or entry counts can never collide.
    pub fn compute_key(&self) -> CaBlobDigest {
        let mut hasher = blake3::Hasher::new();
        hasher.update(CAS_KEY_DOMAIN);
        update_len_prefixed(&mut hasher, self.tool_binary_hash.as_str().as_bytes());
        hasher.update(&(self.sources.len() as u64).to_le_bytes());
        for (rel_path, digest) in &self.sources {
            update_len_prefixed(&mut hasher, rel_path.as_bytes());
            update_len_prefixed(&mut hasher, digest.as_str().as_bytes());
        }
        CaBlobDigest::from_hash(hasher.finalize())
    }
}

/// Outcome verdict recorded in a [`CasProofRecord`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CasProofVerdict {
    /// Verification/guard run passed with no blocking findings.
    Passed,
    /// Verification/guard run failed or reported blocking findings.
    Failed,
}

impl CasProofVerdict {
    fn as_tag_byte(self) -> u8 {
        match self {
            Self::Passed => 1,
            Self::Failed => 0,
        }
    }
}

/// Persisted JSON record stored in the content-addressed proof cache.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CasProofRecord {
    /// Schema identifier (must equal [`CAS_PROOF_CACHE_SCHEMA_V1`]).
    pub schema: String,
    /// Canonical cache key computed by [`CasProofKeyInput::compute_key`].
    pub cache_key: CaBlobDigest,
    /// BLAKE3 digest of the `vein` tool binary that produced this proof record.
    pub tool_binary_hash: CaBlobDigest,
    /// Number of source files covered by `cache_key`.
    pub source_count: usize,
    /// Whether the cached verification/guard run passed or failed.
    pub verdict: CasProofVerdict,
    /// Canonical JSON payload for the verification/guard result.
    pub payload_json: String,
    /// Domain-separated BLAKE3 digest over all preceding fields, verified fail-closed on lookup.
    pub proof_digest: CaBlobDigest,
}

impl CasProofRecord {
    /// Build a new [`CasProofRecord`] with its `proof_digest` computed over all fields.
    pub fn new(
        cache_key: CaBlobDigest,
        tool_binary_hash: CaBlobDigest,
        source_count: usize,
        verdict: CasProofVerdict,
        payload_json: String,
    ) -> Self {
        let schema = CAS_PROOF_CACHE_SCHEMA_V1.to_owned();
        let proof_digest = compute_proof_digest(
            &schema,
            &cache_key,
            &tool_binary_hash,
            source_count,
            verdict,
            &payload_json,
        );
        Self {
            schema,
            cache_key,
            tool_binary_hash,
            source_count,
            verdict,
            payload_json,
            proof_digest,
        }
    }

    /// Recompute `proof_digest` and validate schema and cache key binding fail-closed.
    pub fn verify_integrity(&self, expected_key: &CaBlobDigest) -> Result<(), String> {
        if self.schema != CAS_PROOF_CACHE_SCHEMA_V1 {
            return Err(format!(
                "unexpected CAS proof cache schema '{}': expected '{CAS_PROOF_CACHE_SCHEMA_V1}'",
                self.schema
            ));
        }
        if &self.cache_key != expected_key {
            return Err(format!(
                "CAS proof record cache_key mismatch: expected {expected_key}, got {}",
                self.cache_key
            ));
        }
        let recomputed = compute_proof_digest(
            &self.schema,
            &self.cache_key,
            &self.tool_binary_hash,
            self.source_count,
            self.verdict,
            &self.payload_json,
        );
        if recomputed != self.proof_digest {
            return Err(format!(
                "CAS proof_digest mismatch: expected {}, recomputed {recomputed}",
                self.proof_digest
            ));
        }
        Ok(())
    }
}

/// Outcome of a fail-closed CAS proof cache lookup.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CasLookupOutcome {
    /// Verified cache hit with intact `proof_digest` and matching `cache_key`.
    Hit(CasProofRecord),
    /// No cache entry exists for the requested key.
    Miss,
    /// Cache entry existed on disk but failed JSON parsing, schema validation, key binding,
    /// or `proof_digest` recomputation. Callers must treat this fail-closed (never as a hit).
    Tampered { reason: String },
}

/// Compute the canonical domain-separated `proof_digest` for a [`CasProofRecord`].
pub fn compute_proof_digest(
    schema: &str,
    cache_key: &CaBlobDigest,
    tool_binary_hash: &CaBlobDigest,
    source_count: usize,
    verdict: CasProofVerdict,
    payload_json: &str,
) -> CaBlobDigest {
    let mut hasher = blake3::Hasher::new();
    hasher.update(CAS_PROOF_DIGEST_DOMAIN);
    update_len_prefixed(&mut hasher, schema.as_bytes());
    update_len_prefixed(&mut hasher, cache_key.as_str().as_bytes());
    update_len_prefixed(&mut hasher, tool_binary_hash.as_str().as_bytes());
    hasher.update(&(source_count as u64).to_le_bytes());
    hasher.update(&[verdict.as_tag_byte()]);
    update_len_prefixed(&mut hasher, payload_json.as_bytes());
    CaBlobDigest::from_hash(hasher.finalize())
}

/// Parse raw JSON bytes from a CAS entry and verify `proof_digest` fail-closed.
pub fn parse_and_verify_record(expected_key: &CaBlobDigest, raw_json: &[u8]) -> CasLookupOutcome {
    let record: CasProofRecord = match serde_json::from_slice(raw_json) {
        Ok(record) => record,
        Err(err) => {
            return CasLookupOutcome::Tampered {
                reason: format!("failed to parse CAS proof record JSON: {err}"),
            };
        }
    };
    match record.verify_integrity(expected_key) {
        Ok(()) => CasLookupOutcome::Hit(record),
        Err(reason) => CasLookupOutcome::Tampered { reason },
    }
}

/// Return the sharded relative storage path `<2-hex-prefix>/<64-hex-key>.json` for `key`.
pub fn cas_entry_rel_path(key: &CaBlobDigest) -> String {
    let hex = key.as_str();
    format!("{}/{hex}.json", &hex[..2])
}

fn normalize_rel_path(path: &str) -> String {
    let replaced = path.replace('\\', "/");
    replaced.trim_start_matches("./").to_owned()
}

fn update_len_prefixed(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    hasher.update(&(bytes.len() as u64).to_le_bytes());
    hasher.update(bytes);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_binary_hash(tag: &[u8]) -> CaBlobDigest {
        CaBlobDigest::from_bytes(tag)
    }

    #[test]
    fn identical_inputs_produce_identical_key_independent_of_order() {
        let bin = sample_binary_hash(b"vein-bin-v1");
        let k1 = CasProofKeyInput::from_raw_sources(
            [
                ("src/lib.rs", b"pub fn a() -> u32 { 1 }\n".as_slice()),
                ("src/util.rs", b"pub fn b() -> u32 { 2 }\n".as_slice()),
            ],
            bin.clone(),
        )
        .compute_key();
        let k2 = CasProofKeyInput::from_raw_sources(
            [
                ("./src/util.rs", b"pub fn b() -> u32 { 2 }\n".as_slice()),
                ("src\\lib.rs", b"pub fn a() -> u32 { 1 }\n".as_slice()),
            ],
            bin,
        )
        .compute_key();
        assert_eq!(k1, k2);
    }

    #[test]
    fn one_byte_source_edit_changes_key() {
        let bin = sample_binary_hash(b"vein-bin-v1");
        let k1 = CasProofKeyInput::from_raw_sources(
            [("src/lib.rs", b"pub fn a() -> u32 { 1 }\n".as_slice())],
            bin.clone(),
        )
        .compute_key();
        let k2 = CasProofKeyInput::from_raw_sources(
            [("src/lib.rs", b"pub fn a() -> u32 { 2 }\n".as_slice())],
            bin,
        )
        .compute_key();
        assert_ne!(k1, k2);
    }

    #[test]
    fn binary_hash_change_changes_key() {
        let k1 = CasProofKeyInput::from_raw_sources(
            [("src/lib.rs", b"pub fn a() -> u32 { 1 }\n".as_slice())],
            sample_binary_hash(b"vein-bin-v1"),
        )
        .compute_key();
        let k2 = CasProofKeyInput::from_raw_sources(
            [("src/lib.rs", b"pub fn a() -> u32 { 1 }\n".as_slice())],
            sample_binary_hash(b"vein-bin-v2"),
        )
        .compute_key();
        assert_ne!(k1, k2);
    }

    #[test]
    fn one_byte_tampered_json_is_rejected_fail_closed() {
        let bin = sample_binary_hash(b"vein-bin-v1");
        let input = CasProofKeyInput::from_raw_sources(
            [("src/lib.rs", b"pub fn a() -> u32 { 1 }\n".as_slice())],
            bin.clone(),
        );
        let key = input.compute_key();
        let record = CasProofRecord::new(
            key.clone(),
            bin,
            input.sources.len(),
            CasProofVerdict::Passed,
            r#"{"findings":[]}"#.to_owned(),
        );
        let bytes = serde_json::to_vec(&record).expect("serialize record");

        assert_eq!(
            parse_and_verify_record(&key, &bytes),
            CasLookupOutcome::Hit(record)
        );

        // Flip 1 byte in `passed:true` -> `passed:fals` or flip a byte inside `payload_json`.
        let mut tampered = bytes.clone();
        let pos = tampered
            .windows(8)
            .position(|w| w == b"findings")
            .expect("payload substring present");
        tampered[pos] ^= 0x01;

        match parse_and_verify_record(&key, &tampered) {
            CasLookupOutcome::Tampered { reason } => {
                assert!(
                    reason.contains("proof_digest mismatch"),
                    "unexpected tamper reason: {reason}"
                );
            }
            other => panic!("expected Tampered on 1-byte tamper, got {other:?}"),
        }
    }
}
