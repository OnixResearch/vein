//! Pure, zero-I/O content-addressed object store primitives (`vein-ca-store-ref/v1`).
//!
//! Defines validated BLAKE3 blob digests compatible with Noble's `DiskBlobStore`
//! (`<store>/blobs/<64-hex-blake3>.blob`), deterministic domain-separated extraction
//! cache keys, canonical artifact kinds, and JSON ref manifests.

use std::fmt;

use crate::store_promotions::STORE_PROMOTIONS_SCHEMA_V1;
use crate::valence_cache::VALENCE_CACHE_SCHEMA_V1;

/// Canonical JSON schema identifier for [`CaStoreRef`] manifest files.
pub const CA_STORE_MANIFEST_SCHEMA_V1: &str = "vein-ca-store-ref/v1";

/// Domain separation prefix for [`extraction_cache_key`].
const EXTRACTION_KEY_DOMAIN: &[u8] = b"vein-ca-extraction-key/v1\0";

/// Validated 64-character lowercase hexadecimal BLAKE3 digest.
///
/// Construction is restricted to [`CaBlobDigest::from_bytes`] and [`CaBlobDigest::parse_hex`],
/// making malformed, uppercase, or non-hex digests unrepresentable.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CaBlobDigest(String);

impl CaBlobDigest {
    /// Compute the BLAKE3 digest of `bytes`.
    pub fn from_bytes(bytes: &[u8]) -> Self {
        Self(blake3::hash(bytes).to_hex().to_string())
    }

    /// Parse and validate a 64-character lowercase hexadecimal BLAKE3 digest.
    ///
    /// Fails closed on wrong length, uppercase hex digits, whitespace, or non-hex bytes.
    pub fn parse_hex(hex: &str) -> Result<Self, String> {
        if hex.len() != 64 {
            return Err(format!(
                "invalid BLAKE3 digest length {}: expected 64 lowercase hex characters",
                hex.len()
            ));
        }
        if !hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
            return Err(
                "invalid BLAKE3 digest: expected strictly lowercase hexadecimal characters [0-9a-f]"
                    .to_owned(),
            );
        }
        Ok(Self(hex.to_owned()))
    }

    /// Borrow the validated 64-character lowercase hex digest string.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl AsRef<str> for CaBlobDigest {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Display for CaBlobDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl serde::Serialize for CaBlobDigest {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        serializer.serialize_str(&self.0)
    }
}

impl<'de> serde::Deserialize<'de> for CaBlobDigest {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = String::deserialize(deserializer)?;
        Self::parse_hex(&raw).map_err(serde::de::Error::custom)
    }
}

/// Recompute `blake3::hash(bytes)` and reject any mismatch against `expected` fail-closed.
///
/// Enforces the hostile-store invariant: blobs read from disk are never trusted without
/// cryptographic content verification.
pub fn verify_blob_bytes(expected: &CaBlobDigest, bytes: &[u8]) -> Result<(), String> {
    let actual = CaBlobDigest::from_bytes(bytes);
    if actual != *expected {
        return Err(format!(
            "CA blob digest mismatch: expected {expected}, got {actual}"
        ));
    }
    Ok(())
}

/// Compute the deterministic lookup key for a cached [`crate::normalize::FileExtraction`].
///
/// Uses domain-separated BLAKE3 (`"vein-ca-extraction-key/v1\0"`) with u64 little-endian
/// length-prefixed fields so boundary shifts between fields can never collide.
pub fn extraction_cache_key(
    build_id: &str,
    config_fingerprint: &str,
    file_blake3: &str,
) -> CaBlobDigest {
    let mut hasher = blake3::Hasher::new();
    hasher.update(EXTRACTION_KEY_DOMAIN);
    for field in [build_id, config_fingerprint, file_blake3] {
        hasher.update(&(field.len() as u64).to_le_bytes());
        hasher.update(field.as_bytes());
    }
    CaBlobDigest(hasher.finalize().to_hex().to_string())
}

/// Canonical named artifact kinds tracked under `<store>/vein/refs/<kind>.json`.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize, serde::Deserialize,
)]
#[serde(rename_all = "kebab-case")]
pub enum CaArtifactKind {
    FleetIndex,
    ValenceCache,
    DriftProbes,
    StorePromotions,
}

impl CaArtifactKind {
    /// All supported artifact kinds in canonical order.
    pub const ALL: [Self; 4] = [
        Self::FleetIndex,
        Self::ValenceCache,
        Self::DriftProbes,
        Self::StorePromotions,
    ];

    /// Canonical filename stem (without `.json`) for `<store>/vein/refs/<kind>.json`.
    pub const fn ref_name(self) -> &'static str {
        match self {
            Self::FleetIndex => "fleet-index",
            Self::ValenceCache => "valence-cache",
            Self::DriftProbes => "drift-probes",
            Self::StorePromotions => "store-promotions",
        }
    }

    /// Parse a canonical ref name back into a [`CaArtifactKind`].
    pub fn parse_ref_name(name: &str) -> Option<Self> {
        match name {
            "fleet-index" => Some(Self::FleetIndex),
            "valence-cache" => Some(Self::ValenceCache),
            "drift-probes" => Some(Self::DriftProbes),
            "store-promotions" => Some(Self::StorePromotions),
            _ => None,
        }
    }

    /// Default payload schema identifier associated with this artifact kind.
    pub const fn default_artifact_schema(self) -> &'static str {
        match self {
            Self::FleetIndex => "vein-fleet-index/v1",
            Self::ValenceCache => VALENCE_CACHE_SCHEMA_V1,
            Self::DriftProbes => "vein-drift-probes/v1",
            Self::StorePromotions => STORE_PROMOTIONS_SCHEMA_V1,
        }
    }
}

impl fmt::Display for CaArtifactKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.ref_name())
    }
}

/// JSON ref manifest persisted at `<store>/vein/refs/<kind>.json` pointing to an immutable
/// blob at `<store>/blobs/<blob_blake3>.blob`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct CaStoreRef {
    pub schema: String,
    pub kind: CaArtifactKind,
    pub artifact_schema: String,
    pub blob_blake3: CaBlobDigest,
    pub byte_len: u64,
}

#[derive(serde::Deserialize)]
struct CaStoreRefWire {
    schema: String,
    kind: CaArtifactKind,
    artifact_schema: String,
    blob_blake3: String,
    byte_len: u64,
}

impl CaStoreRef {
    /// Construct a validated [`CaStoreRef`] with schema [`CA_STORE_MANIFEST_SCHEMA_V1`].
    pub fn new(
        kind: CaArtifactKind,
        artifact_schema: impl Into<String>,
        blob_blake3: CaBlobDigest,
        byte_len: u64,
    ) -> Result<Self, String> {
        let artifact_schema = artifact_schema.into();
        if artifact_schema.trim().is_empty() {
            return Err("CA store ref `artifact_schema` must not be empty".to_owned());
        }
        Ok(Self {
            schema: CA_STORE_MANIFEST_SCHEMA_V1.to_owned(),
            kind,
            artifact_schema,
            blob_blake3,
            byte_len,
        })
    }

    /// Serialize this ref manifest to canonical pretty-printed JSON.
    pub fn to_json_pretty(&self) -> Result<String, String> {
        serde_json::to_string_pretty(self)
            .map_err(|e| format!("failed to serialize CA store ref: {e}"))
    }

    /// Parse and strictly validate a [`CaStoreRef`] from JSON bytes.
    ///
    /// Rejects unknown schema versions, empty `artifact_schema`, unknown `kind`, and
    /// malformed or uppercase `blob_blake3` digests fail-closed.
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, String> {
        let wire: CaStoreRefWire =
            serde_json::from_slice(bytes).map_err(|e| format!("invalid CA store ref JSON: {e}"))?;
        if wire.schema != CA_STORE_MANIFEST_SCHEMA_V1 {
            return Err(format!(
                "unsupported CA store ref schema `{}` (expected `{CA_STORE_MANIFEST_SCHEMA_V1}`)",
                wire.schema
            ));
        }
        if wire.artifact_schema.trim().is_empty() {
            return Err("invalid CA store ref: `artifact_schema` must not be empty".to_owned());
        }
        let blob_blake3 = CaBlobDigest::parse_hex(&wire.blob_blake3)
            .map_err(|e| format!("invalid CA store ref `blob_blake3`: {e}"))?;
        Ok(Self {
            schema: wire.schema,
            kind: wire.kind,
            artifact_schema: wire.artifact_schema,
            blob_blake3,
            byte_len: wire.byte_len,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blob_digest_parse_accepts_lowercase_and_rejects_malformed() {
        let digest = CaBlobDigest::from_bytes(b"hello noble ca store");
        assert_eq!(digest.as_str().len(), 64);
        assert_eq!(
            CaBlobDigest::parse_hex(digest.as_str()).expect("valid digest"),
            digest
        );
        assert_eq!(digest.to_string(), digest.as_str());

        let upper = digest.as_str().to_ascii_uppercase();
        assert!(
            CaBlobDigest::parse_hex(&upper).is_err(),
            "uppercase hex must be rejected fail-closed"
        );
        assert!(
            CaBlobDigest::parse_hex(&digest.as_str()[..63]).is_err(),
            "short digest must be rejected"
        );
        assert!(
            CaBlobDigest::parse_hex(&format!("{}0", digest.as_str())).is_err(),
            "long digest must be rejected"
        );
        assert!(
            CaBlobDigest::parse_hex(&"g".repeat(64)).is_err(),
            "non-hex characters must be rejected"
        );
        assert!(
            CaBlobDigest::parse_hex("").is_err(),
            "empty string must be rejected"
        );
    }

    #[test]
    fn blob_digest_serde_validates_on_deserialize() {
        let digest = CaBlobDigest::from_bytes(b"payload");
        let encoded = serde_json::to_string(&digest).expect("serialize");
        let decoded: CaBlobDigest = serde_json::from_str(&encoded).expect("deserialize");
        assert_eq!(decoded, digest);

        let bad_upper = format!("\"{}\"", digest.as_str().to_ascii_uppercase());
        assert!(serde_json::from_str::<CaBlobDigest>(&bad_upper).is_err());
        assert!(serde_json::from_str::<CaBlobDigest>("\"not-a-digest\"").is_err());
    }

    #[test]
    fn verify_blob_bytes_fails_closed_on_tampering() {
        let payload = b"immutable blob contents";
        let digest = CaBlobDigest::from_bytes(payload);
        assert!(verify_blob_bytes(&digest, payload).is_ok());

        let mut tampered = payload.to_vec();
        tampered[0] ^= 0x01;
        let err =
            verify_blob_bytes(&digest, &tampered).expect_err("1-bit mutation must fail closed");
        assert!(err.contains("mismatch"), "unexpected error: {err}");
        assert!(verify_blob_bytes(&digest, b"").is_err());
    }

    #[test]
    fn extraction_cache_key_is_deterministic_and_boundary_collision_free() {
        let k1 = extraction_cache_key("build-1", "v3:fn10:file20", "abc123");
        let k2 = extraction_cache_key("build-1", "v3:fn10:file20", "abc123");
        assert_eq!(k1, k2);

        // Shifting characters across field boundaries must produce distinct keys.
        let shift_a = extraction_cache_key("ab", "c", "d");
        let shift_b = extraction_cache_key("a", "bc", "d");
        let shift_c = extraction_cache_key("a", "b", "cd");
        assert_ne!(shift_a, shift_b);
        assert_ne!(shift_b, shift_c);
        assert_ne!(shift_a, shift_c);

        // Mutating any single field changes the key.
        assert_ne!(
            k1,
            extraction_cache_key("build-2", "v3:fn10:file20", "abc123")
        );
        assert_ne!(
            k1,
            extraction_cache_key("build-1", "v3:fn12:file20", "abc123")
        );
        assert_ne!(
            k1,
            extraction_cache_key("build-1", "v3:fn10:file20", "def456")
        );
    }

    #[test]
    fn artifact_kind_ref_names_round_trip() {
        let expected = [
            (CaArtifactKind::FleetIndex, "fleet-index"),
            (CaArtifactKind::ValenceCache, "valence-cache"),
            (CaArtifactKind::DriftProbes, "drift-probes"),
            (CaArtifactKind::StorePromotions, "store-promotions"),
        ];
        assert_eq!(CaArtifactKind::ALL.len(), expected.len());
        for (kind, name) in expected {
            assert_eq!(kind.ref_name(), name);
            assert_eq!(kind.to_string(), name);
            assert_eq!(CaArtifactKind::parse_ref_name(name), Some(kind));
            assert!(!kind.default_artifact_schema().is_empty());
        }
        assert_eq!(CaArtifactKind::parse_ref_name("unknown"), None);
    }

    #[test]
    fn ca_store_ref_json_round_trip_and_fail_closed_validation() {
        let bytes = br#"{"schema":"vein-store-promotions/v1","candidates":[]}"#;
        let digest = CaBlobDigest::from_bytes(bytes);
        let store_ref = CaStoreRef::new(
            CaArtifactKind::StorePromotions,
            STORE_PROMOTIONS_SCHEMA_V1,
            digest.clone(),
            bytes.len() as u64,
        )
        .expect("construct ref");

        let json = store_ref.to_json_pretty().expect("serialize ref");
        assert!(json.contains("\"vein-ca-store-ref/v1\""));
        assert!(json.contains("\"store-promotions\""));

        let parsed = CaStoreRef::from_json_bytes(json.as_bytes()).expect("parse ref");
        assert_eq!(parsed, store_ref);

        // Wrong schema version fails closed.
        let bad_schema = json.replace(CA_STORE_MANIFEST_SCHEMA_V1, "vein-ca-store-ref/v999");
        assert!(CaStoreRef::from_json_bytes(bad_schema.as_bytes()).is_err());

        // Uppercase blob digest fails closed.
        let bad_digest = json.replace(digest.as_str(), &digest.as_str().to_ascii_uppercase());
        assert!(CaStoreRef::from_json_bytes(bad_digest.as_bytes()).is_err());

        // Short blob digest fails closed.
        let short_digest = json.replace(digest.as_str(), "deadbeef");
        assert!(CaStoreRef::from_json_bytes(short_digest.as_bytes()).is_err());

        // Unknown artifact kind fails closed.
        let bad_kind = json.replace("\"store-promotions\"", "\"unknown-kind\"");
        assert!(CaStoreRef::from_json_bytes(bad_kind.as_bytes()).is_err());

        // Empty artifact_schema fails closed.
        let empty_artifact_schema = json.replace(STORE_PROMOTIONS_SCHEMA_V1, "   ");
        assert!(CaStoreRef::from_json_bytes(empty_artifact_schema.as_bytes()).is_err());
    }
}
