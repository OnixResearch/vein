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

/// Canonical CAS envelope format identifier shared across `vein`, `octet`, and `onix-ca-bao`.
pub const CAS_FORMAT_CA_BAO_16K_V1: &str = "ca-bao.16k.v1";

/// Fixed 16 KiB chunk group size for `ca-bao.16k.v1` Merkle trees (`onix-ca-bao` parity).
pub const CA_BAO_CHUNK_GROUP_SIZE: usize = 16_384;

/// Canonical `ca-bao.16k.v1` Merkle root digest for a 0-byte payload.
pub const EMPTY_CA_BAO_ROOT_BLAKE3: &str =
    "ccc8dd32f79bc0ea599f7c9dc4f656946dc152b6fdd1dbbf6e0e0ccbe05e9dfa";

/// Domain separation prefix for [`CasProofKeyInput::compute_key`].
const CAS_KEY_DOMAIN: &[u8] = b"vein-cas-proof-key/v1\0";

/// Domain separation prefix for [`compute_proof_digest`].
const CAS_PROOF_DIGEST_DOMAIN: &[u8] = b"vein-cas-proof-digest/v1\0";

/// Domain separation prefixes for canonical `ca-bao.16k.v1` Merkle hashing.
const BAO_LEAF_DOMAIN: &[u8] = b"ca-bao.16k.leaf.v1\0";
const BAO_PARENT_DOMAIN: &[u8] = b"ca-bao.16k.parent.v1\0";
const BAO_ROOT_DOMAIN: &[u8] = b"ca-bao.16k.root.v1\0";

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
#[serde(deny_unknown_fields)]
pub struct CasProofRecord {
    /// Schema identifier (must equal [`CAS_PROOF_CACHE_SCHEMA_V1`]).
    pub schema: String,
    /// Canonical CAS envelope format identifier (must equal [`CAS_FORMAT_CA_BAO_16K_V1`]).
    pub cas_format: String,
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
    /// Canonical `ca-bao.16k.v1` 16 KiB Merkle root digest over `payload_json` bytes.
    pub payload_bao_root: CaBlobDigest,
    /// Domain-separated BLAKE3 digest over all preceding fields, verified fail-closed on lookup.
    pub proof_digest: CaBlobDigest,
}

impl CasProofRecord {
    /// Build a new [`CasProofRecord`] with its `payload_bao_root` and `proof_digest` computed over
    /// all envelope fields.
    pub fn new(
        cache_key: CaBlobDigest,
        tool_binary_hash: CaBlobDigest,
        source_count: usize,
        verdict: CasProofVerdict,
        payload_json: String,
    ) -> Self {
        let schema = CAS_PROOF_CACHE_SCHEMA_V1.to_owned();
        let cas_format = CAS_FORMAT_CA_BAO_16K_V1.to_owned();
        let payload_bao_root = compute_ca_bao_root_digest(payload_json.as_bytes());
        let proof_digest = compute_proof_digest(&CasProofDigestInput {
            schema: &schema,
            cas_format: &cas_format,
            cache_key: &cache_key,
            tool_binary_hash: &tool_binary_hash,
            source_count,
            verdict,
            payload_json: &payload_json,
            payload_bao_root: &payload_bao_root,
        });
        Self {
            schema,
            cas_format,
            cache_key,
            tool_binary_hash,
            source_count,
            verdict,
            payload_json,
            payload_bao_root,
            proof_digest,
        }
    }

    /// Recompute `payload_bao_root` and `proof_digest` and validate schema, `cas_format`, and
    /// cache key binding fail-closed.
    pub fn verify_integrity(&self, expected_key: &CaBlobDigest) -> Result<(), String> {
        if self.schema != CAS_PROOF_CACHE_SCHEMA_V1 {
            return Err(format!(
                "unexpected CAS proof cache schema '{}': expected '{CAS_PROOF_CACHE_SCHEMA_V1}'",
                self.schema
            ));
        }
        if self.cas_format != CAS_FORMAT_CA_BAO_16K_V1 {
            return Err(format!(
                "unexpected CAS envelope format '{}': expected '{CAS_FORMAT_CA_BAO_16K_V1}'",
                self.cas_format
            ));
        }
        if &self.cache_key != expected_key {
            return Err(format!(
                "CAS proof record cache_key mismatch: expected {expected_key}, got {}",
                self.cache_key
            ));
        }
        let recomputed_bao_root = compute_ca_bao_root_digest(self.payload_json.as_bytes());
        if recomputed_bao_root != self.payload_bao_root {
            return Err(format!(
                "CAS payload_bao_root mismatch: expected {}, recomputed {recomputed_bao_root}",
                self.payload_bao_root
            ));
        }
        let recomputed = compute_proof_digest(&CasProofDigestInput {
            schema: &self.schema,
            cas_format: &self.cas_format,
            cache_key: &self.cache_key,
            tool_binary_hash: &self.tool_binary_hash,
            source_count: self.source_count,
            verdict: self.verdict,
            payload_json: &self.payload_json,
            payload_bao_root: &self.payload_bao_root,
        });
        if recomputed != self.proof_digest {
            return Err(format!(
                "CAS proof_digest mismatch: expected {}, recomputed {recomputed}",
                self.proof_digest
            ));
        }
        Ok(())
    }
}

/// Borrowed envelope fields bound by [`compute_proof_digest`].
#[derive(Debug, Clone, Copy)]
pub struct CasProofDigestInput<'a> {
    pub schema: &'a str,
    pub cas_format: &'a str,
    pub cache_key: &'a CaBlobDigest,
    pub tool_binary_hash: &'a CaBlobDigest,
    pub source_count: usize,
    pub verdict: CasProofVerdict,
    pub payload_json: &'a str,
    pub payload_bao_root: &'a CaBlobDigest,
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

/// Compute the canonical `ca-bao.16k.v1` 16 KiB Merkle root digest over `bytes`.
///
/// Bit-exact with `onix-ca-bao-core`:
/// - Leaf: `BLAKE3(b"ca-bao.16k.leaf.v1\0" || chunk_index_u64_le || chunk_len_u64_le || chunk_bytes)`
/// - Parent (promote-unpaired): `BLAKE3(b"ca-bao.16k.parent.v1\0" || tree_level_u32_le || pair_index_u64_le || left_32 || right_32)`
/// - Root: `BLAKE3(b"ca-bao.16k.root.v1\0" || total_bytes_u64_le || total_chunks_u64_le || [top_32 if total_chunks > 0])`
pub fn compute_ca_bao_root_digest(bytes: &[u8]) -> CaBlobDigest {
    let total_bytes = bytes.len() as u64;
    let mut level: Vec<[u8; 32]> = bytes
        .chunks(CA_BAO_CHUNK_GROUP_SIZE)
        .enumerate()
        .map(|(chunk_idx, chunk)| {
            let mut hasher = blake3::Hasher::new();
            hasher.update(BAO_LEAF_DOMAIN);
            hasher.update(&(chunk_idx as u64).to_le_bytes());
            hasher.update(&(chunk.len() as u64).to_le_bytes());
            hasher.update(chunk);
            *hasher.finalize().as_bytes()
        })
        .collect();
    let total_chunks = level.len() as u64;
    let mut tree_level: u32 = 0;
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        let (pairs, remainder) = level.as_chunks::<2>();
        for (pair_idx, pair) in pairs.iter().enumerate() {
            let mut hasher = blake3::Hasher::new();
            hasher.update(BAO_PARENT_DOMAIN);
            hasher.update(&tree_level.to_le_bytes());
            hasher.update(&(pair_idx as u64).to_le_bytes());
            hasher.update(&pair[0]);
            hasher.update(&pair[1]);
            next.push(*hasher.finalize().as_bytes());
        }
        if let Some(unpaired) = remainder.first() {
            next.push(*unpaired);
        }
        level = next;
        tree_level = tree_level.saturating_add(1);
    }
    let mut root_hasher = blake3::Hasher::new();
    root_hasher.update(BAO_ROOT_DOMAIN);
    root_hasher.update(&total_bytes.to_le_bytes());
    root_hasher.update(&total_chunks.to_le_bytes());
    if let Some(top) = level.first() {
        root_hasher.update(top);
    }
    CaBlobDigest::from_hash(root_hasher.finalize())
}

/// Compute the canonical domain-separated `proof_digest` for a [`CasProofRecord`].
pub fn compute_proof_digest(input: &CasProofDigestInput<'_>) -> CaBlobDigest {
    let mut hasher = blake3::Hasher::new();
    hasher.update(CAS_PROOF_DIGEST_DOMAIN);
    update_len_prefixed(&mut hasher, input.schema.as_bytes());
    update_len_prefixed(&mut hasher, input.cas_format.as_bytes());
    update_len_prefixed(&mut hasher, input.cache_key.as_str().as_bytes());
    update_len_prefixed(&mut hasher, input.tool_binary_hash.as_str().as_bytes());
    hasher.update(&(input.source_count as u64).to_le_bytes());
    hasher.update(&[input.verdict.as_tag_byte()]);
    update_len_prefixed(&mut hasher, input.payload_json.as_bytes());
    update_len_prefixed(&mut hasher, input.payload_bao_root.as_str().as_bytes());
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
                    reason.contains("payload_bao_root mismatch")
                        || reason.contains("proof_digest mismatch"),
                    "unexpected tamper reason: {reason}"
                );
            }
            other => panic!("expected Tampered on 1-byte tamper, got {other:?}"),
        }
    }

    #[test]
    fn ca_bao_16k_v1_empty_single_and_multichunk_parity() {
        assert_eq!(CAS_FORMAT_CA_BAO_16K_V1, "ca-bao.16k.v1");
        assert_eq!(CA_BAO_CHUNK_GROUP_SIZE, 16_384);
        assert_eq!(
            compute_ca_bao_root_digest(&[]).as_str(),
            EMPTY_CA_BAO_ROOT_BLAKE3
        );

        // Multi-chunk odd promote-unpaired parity test against direct domain-separated framing.
        let payload: Vec<u8> = (0..(CA_BAO_CHUNK_GROUP_SIZE * 2 + 777))
            .map(|i| ((i.wrapping_mul(41).wrapping_add(17)) % 251) as u8)
            .collect();
        let leaf = |idx: u64, chunk: &[u8]| -> [u8; 32] {
            let mut h = blake3::Hasher::new();
            h.update(b"ca-bao.16k.leaf.v1\0");
            h.update(&idx.to_le_bytes());
            h.update(&(chunk.len() as u64).to_le_bytes());
            h.update(chunk);
            *h.finalize().as_bytes()
        };
        let l0 = leaf(0, &payload[..CA_BAO_CHUNK_GROUP_SIZE]);
        let l1 = leaf(
            1,
            &payload[CA_BAO_CHUNK_GROUP_SIZE..CA_BAO_CHUNK_GROUP_SIZE * 2],
        );
        let l2 = leaf(2, &payload[CA_BAO_CHUNK_GROUP_SIZE * 2..]);
        let parent = |lvl: u32, pair_idx: u64, left: &[u8; 32], right: &[u8; 32]| -> [u8; 32] {
            let mut h = blake3::Hasher::new();
            h.update(b"ca-bao.16k.parent.v1\0");
            h.update(&lvl.to_le_bytes());
            h.update(&pair_idx.to_le_bytes());
            h.update(left);
            h.update(right);
            *h.finalize().as_bytes()
        };
        let p0 = parent(0, 0, &l0, &l1);
        let top = parent(1, 0, &p0, &l2);
        let mut rh = blake3::Hasher::new();
        rh.update(b"ca-bao.16k.root.v1\0");
        rh.update(&(payload.len() as u64).to_le_bytes());
        rh.update(&3u64.to_le_bytes());
        rh.update(&top);
        let expected = rh.finalize().to_hex().to_string();

        assert_eq!(compute_ca_bao_root_digest(&payload).as_str(), expected);
    }

    #[test]
    fn cas_format_and_payload_bao_root_fail_closed_on_mismatch() {
        let bin = sample_binary_hash(b"vein-bin-v1");
        let input = CasProofKeyInput::from_raw_sources(
            [("src/lib.rs", b"pub fn a() -> u32 { 1 }\n".as_slice())],
            bin.clone(),
        );
        let key = input.compute_key();
        let record = CasProofRecord::new(
            key.clone(),
            bin,
            1,
            CasProofVerdict::Passed,
            r#"{"findings":[]}"#.to_owned(),
        );
        assert_eq!(record.cas_format, CAS_FORMAT_CA_BAO_16K_V1);
        assert_eq!(
            record.payload_bao_root,
            compute_ca_bao_root_digest(br#"{"findings":[]}"#)
        );

        let mut bad_format = record.clone();
        bad_format.cas_format = "legacy-raw.v0".to_owned();
        assert!(
            bad_format
                .verify_integrity(&key)
                .unwrap_err()
                .contains("unexpected CAS envelope format")
        );

        let mut bad_bao = record.clone();
        bad_bao.payload_bao_root = CaBlobDigest::from_bytes(b"forged-bao-root");
        assert!(
            bad_bao
                .verify_integrity(&key)
                .unwrap_err()
                .contains("payload_bao_root mismatch")
        );

        let mut bad_digest = record;
        bad_digest.proof_digest = CaBlobDigest::from_bytes(b"forged-proof-digest");
        assert!(
            bad_digest
                .verify_integrity(&key)
                .unwrap_err()
                .contains("proof_digest mismatch")
        );
    }
}
