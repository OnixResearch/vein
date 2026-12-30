//! Pure, zero-I/O content-addressed object store primitives (`vein-ca-store-ref/v1`).
//!
//! Defines validated BLAKE3 blob digests compatible with Noble's `DiskBlobStore`
//! (`<store>/blobs/<64-hex-blake3>.blob`), deterministic domain-separated extraction
//! cache keys, canonical artifact kinds, and JSON ref manifests.

use std::collections::BTreeSet;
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
        Self::from_hash(blake3::hash(bytes))
    }

    /// Construct a [`CaBlobDigest`] directly from a finalized [`blake3::Hash`].
    pub fn from_hash(hash: blake3::Hash) -> Self {
        Self(hash.to_hex().to_string())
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
///
/// Fields are private so callers cannot forge an unvalidated manifest by struct literal
/// construction; construct via [`CaStoreRef::new`], [`CaStoreRef::from_json_bytes`], or
/// [`CaStoreRef::from_json_strict`].
///
/// ```compile_fail
/// use vein_core::ca_store::{CaArtifactKind, CaBlobDigest, CaStoreRef};
///
/// let _forged = CaStoreRef {
///     schema: "forged/v0".to_owned(),
///     kind: CaArtifactKind::FleetIndex,
///     artifact_schema: "".to_owned(),
///     blob_blake3: CaBlobDigest::from_bytes(b""),
///     byte_len: 0,
/// };
/// ```
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct CaStoreRef {
    schema: String,
    kind: CaArtifactKind,
    artifact_schema: String,
    blob_blake3: CaBlobDigest,
    byte_len: u64,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct CaStoreRefWire {
    schema: String,
    kind: CaArtifactKind,
    artifact_schema: String,
    blob_blake3: String,
    byte_len: u64,
}

/// Zero-allocation-value JSON validator that rejects duplicate object keys at every depth,
/// including keys that collide after JSON `\uXXXX` escape decoding.
struct StrictNoDuplicateKeys;

impl<'de> serde::Deserialize<'de> for StrictNoDuplicateKeys {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct StrictVisitor;

        impl<'de> serde::de::Visitor<'de> for StrictVisitor {
            type Value = StrictNoDuplicateKeys;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("any valid JSON value without duplicate object keys")
            }

            fn visit_bool<E>(self, _v: bool) -> Result<Self::Value, E> {
                Ok(StrictNoDuplicateKeys)
            }

            fn visit_i64<E>(self, _v: i64) -> Result<Self::Value, E> {
                Ok(StrictNoDuplicateKeys)
            }

            fn visit_u64<E>(self, _v: u64) -> Result<Self::Value, E> {
                Ok(StrictNoDuplicateKeys)
            }

            fn visit_f64<E>(self, _v: f64) -> Result<Self::Value, E> {
                Ok(StrictNoDuplicateKeys)
            }

            fn visit_str<E>(self, _v: &str) -> Result<Self::Value, E> {
                Ok(StrictNoDuplicateKeys)
            }

            fn visit_unit<E>(self) -> Result<Self::Value, E> {
                Ok(StrictNoDuplicateKeys)
            }

            fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::SeqAccess<'de>,
            {
                while seq.next_element::<StrictNoDuplicateKeys>()?.is_some() {}
                Ok(StrictNoDuplicateKeys)
            }

            fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::MapAccess<'de>,
            {
                let mut seen = BTreeSet::new();
                while let Some(key) = map.next_key::<String>()? {
                    if !seen.insert(key.clone()) {
                        return Err(serde::de::Error::custom(format!(
                            "duplicate JSON object key `{key}`"
                        )));
                    }
                    let _ = map.next_value::<StrictNoDuplicateKeys>()?;
                }
                Ok(StrictNoDuplicateKeys)
            }
        }

        deserializer.deserialize_any(StrictVisitor)
    }
}

/// Reject any JSON document containing duplicate keys in any object (fail-closed).
fn reject_duplicate_json_keys(bytes: &[u8]) -> Result<(), String> {
    serde_json::from_slice::<StrictNoDuplicateKeys>(bytes)
        .map(|_| ())
        .map_err(|e| format!("invalid CA store ref JSON: {e}"))
}

impl<'de> serde::Deserialize<'de> for CaStoreRef {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let wire = CaStoreRefWire::deserialize(deserializer)?;
        Self::from_wire(wire).map_err(serde::de::Error::custom)
    }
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

    fn from_wire(wire: CaStoreRefWire) -> Result<Self, String> {
        let CaStoreRefWire {
            schema,
            kind,
            artifact_schema,
            blob_blake3,
            byte_len,
        } = wire;
        if schema != CA_STORE_MANIFEST_SCHEMA_V1 {
            return Err(format!(
                "unsupported CA store ref schema `{schema}` (expected `{CA_STORE_MANIFEST_SCHEMA_V1}`)"
            ));
        }
        if artifact_schema.trim().is_empty() {
            return Err("invalid CA store ref: `artifact_schema` must not be empty".to_owned());
        }
        let blob_blake3 = CaBlobDigest::parse_hex(&blob_blake3)
            .map_err(|e| format!("invalid CA store ref `blob_blake3`: {e}"))?;
        Ok(Self {
            schema,
            kind,
            artifact_schema,
            blob_blake3,
            byte_len,
        })
    }

    /// Canonical manifest schema version (`vein-ca-store-ref/v1`).
    pub fn schema(&self) -> &str {
        &self.schema
    }

    /// Artifact kind tracked by this ref manifest.
    pub fn kind(&self) -> CaArtifactKind {
        self.kind
    }

    /// Payload schema identifier for the referenced artifact blob.
    pub fn artifact_schema(&self) -> &str {
        &self.artifact_schema
    }

    /// Validated 64-character lowercase hex BLAKE3 digest of the referenced blob.
    pub fn blob_blake3(&self) -> &CaBlobDigest {
        &self.blob_blake3
    }

    /// Exact byte length of the referenced blob.
    pub fn byte_len(&self) -> u64 {
        self.byte_len
    }

    /// Serialize this ref manifest to canonical pretty-printed JSON.
    pub fn to_json_pretty(&self) -> Result<String, String> {
        serde_json::to_string_pretty(self)
            .map_err(|e| format!("failed to serialize CA store ref: {e}"))
    }

    /// Parse and strictly validate a [`CaStoreRef`] from a JSON string.
    ///
    /// Rejects duplicate JSON keys, unknown fields, unknown schema versions, empty
    /// `artifact_schema`, unknown `kind`, and malformed or uppercase `blob_blake3` digests.
    pub fn from_json_strict(json: &str) -> Result<Self, String> {
        Self::from_json_bytes(json.as_bytes())
    }

    /// Parse and strictly validate a [`CaStoreRef`] from JSON bytes.
    ///
    /// Rejects duplicate JSON keys, unknown fields, unknown schema versions, empty
    /// `artifact_schema`, unknown `kind`, and malformed or uppercase `blob_blake3` digests
    /// fail-closed.
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, String> {
        reject_duplicate_json_keys(bytes)?;
        let wire: CaStoreRefWire =
            serde_json::from_slice(bytes).map_err(|e| format!("invalid CA store ref JSON: {e}"))?;
        Self::from_wire(wire)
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

        // Getters expose exact validated fields.
        assert_eq!(parsed.schema(), CA_STORE_MANIFEST_SCHEMA_V1);
        assert_eq!(parsed.kind(), CaArtifactKind::StorePromotions);
        assert_eq!(parsed.artifact_schema(), STORE_PROMOTIONS_SCHEMA_V1);
        assert_eq!(parsed.blob_blake3(), &digest);
        assert_eq!(parsed.byte_len(), bytes.len() as u64);
        assert_eq!(CaStoreRef::from_json_strict(&json).expect("strict"), parsed);
    }

    #[test]
    fn ca_store_ref_rejects_unknown_fields_duplicate_keys_and_serde_bypass() {
        let digest = CaBlobDigest::from_bytes(b"payload-for-strict-json");
        let other_digest = CaBlobDigest::from_bytes(b"other-payload");

        // 1. Unknown field fails closed in both from_json_strict and direct serde_json::from_str.
        let with_unknown = format!(
            r#"{{"schema":"{CA_STORE_MANIFEST_SCHEMA_V1}","kind":"fleet-index","artifact_schema":"vein-fleet-index/v1","blob_blake3":"{digest}","byte_len":23,"extra":true}}"#
        );
        let err = CaStoreRef::from_json_strict(&with_unknown)
            .expect_err("unknown field must fail closed");
        assert!(
            err.contains("unknown field"),
            "expected unknown field error, got: {err}"
        );
        assert!(
            serde_json::from_str::<CaStoreRef>(&with_unknown).is_err(),
            "serde Deserialize must also reject unknown fields"
        );

        // 2. Duplicate JSON key fails closed (exact key duplication).
        let dup_key = format!(
            r#"{{"schema":"{CA_STORE_MANIFEST_SCHEMA_V1}","kind":"fleet-index","artifact_schema":"vein-fleet-index/v1","blob_blake3":"{digest}","blob_blake3":"{other_digest}","byte_len":23}}"#
        );
        let dup_err = CaStoreRef::from_json_strict(&dup_key)
            .expect_err("duplicate blob_blake3 key must fail closed");
        assert!(
            dup_err.contains("duplicate"),
            "expected duplicate key error, got: {dup_err}"
        );
        assert!(
            serde_json::from_str::<CaStoreRef>(&dup_key).is_err(),
            "serde Deserialize must also reject duplicate keys"
        );

        // 3. Unicode-escaped duplicate key (`\u0062` == `'b'`) fails closed.
        let escaped_dup_key = format!(
            r#"{{"schema":"{CA_STORE_MANIFEST_SCHEMA_V1}","kind":"fleet-index","artifact_schema":"vein-fleet-index/v1","blob_blake3":"{digest}","blob_\u0062lake3":"{other_digest}","byte_len":23}}"#
        );
        let esc_err = CaStoreRef::from_json_strict(&escaped_dup_key)
            .expect_err("unicode-escaped duplicate key must fail closed");
        assert!(
            esc_err.contains("duplicate"),
            "expected duplicate key error on escaped key, got: {esc_err}"
        );

        // 4. Direct serde_json::from_str::<CaStoreRef> cannot bypass schema/empty/digest checks.
        let bad_schema = format!(
            r#"{{"schema":"vein-ca-store-ref/v99","kind":"fleet-index","artifact_schema":"vein-fleet-index/v1","blob_blake3":"{digest}","byte_len":23}}"#
        );
        assert!(serde_json::from_str::<CaStoreRef>(&bad_schema).is_err());

        let empty_schema = format!(
            r#"{{"schema":"{CA_STORE_MANIFEST_SCHEMA_V1}","kind":"fleet-index","artifact_schema":"   ","blob_blake3":"{digest}","byte_len":23}}"#
        );
        assert!(serde_json::from_str::<CaStoreRef>(&empty_schema).is_err());

        let upper_digest = format!(
            r#"{{"schema":"{CA_STORE_MANIFEST_SCHEMA_V1}","kind":"fleet-index","artifact_schema":"vein-fleet-index/v1","blob_blake3":"{}","byte_len":23}}"#,
            digest.as_str().to_ascii_uppercase()
        );
        assert!(serde_json::from_str::<CaStoreRef>(&upper_digest).is_err());
    }
}
