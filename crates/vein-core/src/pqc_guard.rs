//! Deterministic `<2ms` USG Article 4687735 / CNSA 2.0 Post-Quantum Cryptography guard
//! (`deprecated_classical_crypto`).
//!
//! Pure, zero-I/O evaluator over Rust (`.rs`), Nickel (`.ncl`), and Cargo manifest (`Cargo.toml`)
//! sources. Flags new or un-quarantined uses of NSA-flagged / deprecated classical algorithms:
//! - DSA and deprecated IKE Diffie-Hellman groups 22/23/24 (RFC 5114),
//! - Elliptic-curve pairing crates (`bls12_381`, `bn254`, `ark-bls12`, `pairing`),
//! - NIST P-256 (`p256`, `ecdsa` P-256, `ECDSA_P256`),
//! - Classical-only `rustls` `ring` provider or `ed25519-dalek` outside explicitly annotated
//!   interop quarantine paths (`interop/` / `*_interop.*` / `*-interop/`) or quarantine comments
//!   (`// pqc-interop-quarantine: <reason>` in Rust, `# pqc-interop-quarantine: <reason>` in
//!   Nickel / `Cargo.toml`).
//!
//! Emits actionable remediation hints pointing to `artifact-auth-mldsa` (`ML-DSA-87`, FIPS 204),
//! `artifact-auth-slhdsa` (`SLH-DSA`, FIPS 205), and `rustls` `aws_lc_rs` (`X25519MLKEM768` /
//! `MLKEM1024`, FIPS 203).

use std::collections::BTreeSet;

use crate::mneme_guards::{
    CompiledGuardRule, CompiledMnemeGuardPack, MNEME_COMPILED_GUARDS_SCHEMA_V1,
    MnemeGuardViolation, blank_rust_string_interiors, sanitize_nickel_source, sanitize_rust_source,
};

/// Canonical rule identifier for the USG Article 4687735 / CNSA 2.0 guard.
pub const DEPRECATED_CLASSICAL_CRYPTO_RULE_ID: &str = "deprecated_classical_crypto";

/// Canonical `CompiledGuardRule::kind` for the PQC guard.
pub const DEPRECATED_CLASSICAL_CRYPTO_KIND: &str = "deprecated_classical_crypto";

/// Required marker prefix (with non-empty justification text after `:`) to explicitly annotate
/// classical interop quarantine lines or files.
pub const PQC_INTEROP_QUARANTINE_MARKER: &str = "pqc-interop-quarantine:";

const HINT_SIGNING_PQC: &str = "Replace with `artifact-auth-mldsa` (`ML-DSA-87`, FIPS 204) or \
`artifact-auth-slhdsa` (`SLH-DSA`, FIPS 205), and use `rustls` `aws_lc_rs` (`X25519MLKEM768` / \
`MLKEM1024`, FIPS 203) for TLS.";

const HINT_DH_GROUP_PQC: &str = "Replace deprecated IKE DH groups 22/23/24 (RFC 5114 / USG \
Article 4687735) with `rustls` `aws_lc_rs` (`X25519MLKEM768` / `MLKEM1024`, FIPS 203), and use \
`artifact-auth-mldsa` (`ML-DSA-87`, FIPS 204) or `artifact-auth-slhdsa` (`SLH-DSA`, FIPS 205) for \
signatures.";

const HINT_PAIRING_PQC: &str = "Replace elliptic-curve pairing crate (non-CNSA 2.0 / USG Article \
4687735) with `artifact-auth-mldsa` (`ML-DSA-87`, FIPS 204), `artifact-auth-slhdsa` (`SLH-DSA`, \
FIPS 205), or `rustls` `aws_lc_rs` (`X25519MLKEM768` / `MLKEM1024`, FIPS 203).";

const HINT_RUSTLS_RING_PQC: &str = "Replace classical-only `rustls` `ring` provider with `rustls` \
`aws_lc_rs` (`X25519MLKEM768` / `MLKEM1024`, FIPS 203) (with `artifact-auth-mldsa` `ML-DSA-87` / \
`artifact-auth-slhdsa` `SLH-DSA` for signing), or quarantine legacy interop in a dedicated \
interop adapter annotated with `// pqc-interop-quarantine: <reason>`.";

const HINT_ED25519_PQC: &str = "Replace un-quarantined `ed25519-dalek` with `artifact-auth-mldsa` \
(`ML-DSA-87`, FIPS 204) or `artifact-auth-slhdsa` (`SLH-DSA`, FIPS 205) (and `rustls` `aws_lc_rs` \
`X25519MLKEM768` / `MLKEM1024` for TLS), or isolate legacy peer interop in a dedicated interop \
adapter annotated with `// pqc-interop-quarantine: <reason>`.";

/// Classification of a deprecated classical cryptography finding.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum DeprecatedCryptoCategory {
    /// DSA signing algorithm (USG Article 4687735 / CNSA 2.0).
    Dsa,
    /// Deprecated IKE Diffie-Hellman groups 22, 23, or 24 (RFC 5114).
    DeprecatedDhGroup,
    /// Elliptic-curve pairing crates (`bls12_381`, `bn254`, `ark-bls12`, `pairing`).
    EllipticCurvePairing,
    /// NIST P-256 (`p256`, `ecdsa` P-256, `ECDSA_P256`).
    P256,
    /// Classical-only `rustls` `ring` crypto provider (interop-quarantinable).
    RustlsRingProvider,
    /// Classical `ed25519-dalek` outside interop quarantine (interop-quarantinable).
    UnquarantinedEd25519,
}

impl DeprecatedCryptoCategory {
    /// Whether this category may be quarantined solely by placing it in a dedicated interop
    /// adapter path (`interop/` / `*_interop.*` / `*-interop/`).
    #[must_use]
    pub const fn allows_path_interop_quarantine(self) -> bool {
        matches!(self, Self::RustlsRingProvider | Self::UnquarantinedEd25519)
    }

    /// Canonical remediation hint referencing CNSA 2.0 / FIPS 203/204/205 replacements.
    #[must_use]
    pub const fn remediation_hint(self) -> &'static str {
        match self {
            Self::Dsa | Self::P256 => HINT_SIGNING_PQC,
            Self::DeprecatedDhGroup => HINT_DH_GROUP_PQC,
            Self::EllipticCurvePairing => HINT_PAIRING_PQC,
            Self::RustlsRingProvider => HINT_RUSTLS_RING_PQC,
            Self::UnquarantinedEd25519 => HINT_ED25519_PQC,
        }
    }

    /// Human-readable rationale explaining the CNSA 2.0 / USG Article 4687735 policy violation.
    #[must_use]
    pub const fn rationale(self) -> &'static str {
        match self {
            Self::Dsa => "USG Article 4687735 / CNSA 2.0 prohibits DSA in new code",
            Self::DeprecatedDhGroup => {
                "USG Article 4687735 / CNSA 2.0 prohibits deprecated IKE DH groups 22/23/24 (RFC 5114)"
            }
            Self::EllipticCurvePairing => {
                "USG Article 4687735 / CNSA 2.0 prohibits elliptic-curve pairing crates (`bls12_381`/`bn254`/`ark-bls12`/`pairing`)"
            }
            Self::P256 => "USG Article 4687735 / CNSA 2.0 prohibits P-256 / ECDSA_P256 in new code",
            Self::RustlsRingProvider => {
                "CNSA 2.0 prohibits un-quarantined classical-only `rustls` `ring` provider"
            }
            Self::UnquarantinedEd25519 => {
                "CNSA 2.0 prohibits un-quarantined `ed25519-dalek` outside interop adapters"
            }
        }
    }
}

/// Supported source kinds evaluated by `deprecated_classical_crypto`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum PqcSourceKind {
    Rust,
    Nickel,
    CargoToml,
}

/// Returns `true` when `path` refers to a `Cargo.toml` manifest.
#[must_use]
pub fn is_cargo_manifest_path(path: &str) -> bool {
    let normalized = path.replace('\\', "/");
    let base = normalized.rsplit('/').next().unwrap_or(&normalized);
    base.eq_ignore_ascii_case("cargo.toml")
}

/// Returns `true` when `path` is a dedicated interop quarantine path (e.g. `src/interop/ed25519.rs`,
/// `src/ed25519_interop.rs`, `crates/foo-interop/Cargo.toml`).
#[must_use]
pub fn is_interop_quarantine_path(path: &str) -> bool {
    let normalized = path.replace('\\', "/");
    for segment in normalized.split('/') {
        if segment.is_empty() {
            continue;
        }
        let lower = segment.to_ascii_lowercase();
        let stem = lower
            .rsplit_once('.')
            .map_or(lower.as_str(), |(before, _)| before);
        if stem == "interop"
            || stem.starts_with("interop_")
            || stem.starts_with("interop-")
            || stem.ends_with("_interop")
            || stem.ends_with("-interop")
            || stem.contains("pqc_interop")
            || stem.contains("pqc-interop")
            || stem.contains("classical_interop")
            || stem.contains("classical-interop")
            || stem.contains("legacy_interop")
            || stem.contains("legacy-interop")
        {
            return true;
        }
    }
    false
}

/// Build the canonical built-in [`CompiledGuardRule`] for `deprecated_classical_crypto`.
#[must_use]
pub fn builtin_deprecated_classical_crypto_rule() -> CompiledGuardRule {
    let rule_blake3 = blake3::hash(b"vein:builtin:deprecated_classical_crypto:v1")
        .to_hex()
        .to_string();
    CompiledGuardRule {
        rule_id: DEPRECATED_CLASSICAL_CRYPTO_RULE_ID.to_owned(),
        rule_blake3,
        kind: DEPRECATED_CLASSICAL_CRYPTO_KIND.to_owned(),
        match_pattern: String::new(),
        scope_glob: None,
        replacement_hint: None,
        severity: "error".to_owned(),
        rationale: "Enforce USG Article 4687735 / CNSA 2.0 post-quantum cryptography posture"
            .to_owned(),
        contract_name: None,
        min_len: None,
        max_len: None,
        required_substring: None,
        canonical_fn: None,
        required_guard_tokens: Vec::new(),
        lint_id: None,
    }
}

/// Build a standalone built-in [`CompiledMnemeGuardPack`] containing the PQC compiled guard.
#[must_use]
pub fn builtin_pqc_guard_pack() -> CompiledMnemeGuardPack {
    let rule = builtin_deprecated_classical_crypto_rule();
    CompiledMnemeGuardPack {
        schema: MNEME_COMPILED_GUARDS_SCHEMA_V1.to_owned(),
        compiled_blake3: rule.rule_blake3.clone(),
        source_playbook_entries: 1,
        rules: vec![rule],
    }
}

/// Evaluate the built-in `deprecated_classical_crypto` rule directly over `(raw_path, source)`.
#[must_use]
pub fn evaluate_deprecated_classical_crypto(
    raw_path: &str,
    source: &str,
) -> Vec<MnemeGuardViolation> {
    let rule = builtin_deprecated_classical_crypto_rule();
    let mut violations = Vec::new();
    let mut seen = BTreeSet::new();
    eval_deprecated_classical_crypto_rule(&rule, raw_path, source, &mut violations, &mut seen);
    violations.sort_by(|left, right| {
        (
            left.file_path.as_str(),
            left.line,
            left.rule_id.as_str(),
            left.matched_pattern.as_str(),
        )
            .cmp(&(
                right.file_path.as_str(),
                right.line,
                right.rule_id.as_str(),
                right.matched_pattern.as_str(),
            ))
    });
    violations
}

fn push_raw_hit(
    hits: &mut Vec<RawCryptoHit>,
    line: usize,
    category: DeprecatedCryptoCategory,
    matched: Option<&str>,
) {
    if let Some(m) = matched {
        hits.push(RawCryptoHit {
            line,
            category,
            matched: m.to_owned(),
        });
    }
}

fn build_pqc_violation(
    rule: &CompiledGuardRule,
    rule_id: &str,
    severity: &str,
    file_path: &str,
    hit: RawCryptoHit,
) -> MnemeGuardViolation {
    let hint = rule
        .replacement_hint
        .clone()
        .filter(|h| !h.trim().is_empty())
        .unwrap_or_else(|| hit.category.remediation_hint().to_owned());
    MnemeGuardViolation {
        rule_id: rule_id.to_owned(),
        rule_blake3: rule.rule_blake3.clone(),
        kind: DEPRECATED_CLASSICAL_CRYPTO_KIND.to_owned(),
        severity: severity.to_owned(),
        file_path: file_path.to_owned(),
        line: hit.line,
        matched_pattern: hit.matched,
        replacement_hint: Some(hint),
        rationale: hit.category.rationale().to_owned(),
    }
}

/// Internal evaluator invoked both directly and from `evaluate_compiled_mneme_guards` when
/// `rule.kind == "deprecated_classical_crypto"`.
pub(crate) fn eval_deprecated_classical_crypto_rule(
    rule: &CompiledGuardRule,
    raw_path: &str,
    source: &str,
    violations: &mut Vec<MnemeGuardViolation>,
    seen: &mut BTreeSet<(String, usize, String, String)>,
) {
    let file_path = raw_path
        .trim()
        .strip_prefix("./")
        .unwrap_or(raw_path.trim());
    let Some(kind) = classify_source_kind(file_path) else {
        return;
    };

    let raw_lines: Vec<&str> = source.lines().collect();
    let comment_prefix = match kind {
        PqcSourceKind::Rust => "//",
        PqcSourceKind::Nickel | PqcSourceKind::CargoToml => "#",
    };
    let file_has_quarantine_header = has_file_level_quarantine_comment(&raw_lines, comment_prefix);
    let path_is_interop = is_interop_quarantine_path(file_path);

    let hits = match kind {
        PqcSourceKind::Rust => scan_rust_pqc(source),
        PqcSourceKind::Nickel => scan_nickel_pqc(source),
        PqcSourceKind::CargoToml => scan_cargo_toml_pqc(source),
    };
    let severity = if rule.severity.trim().eq_ignore_ascii_case("warning") {
        "warning"
    } else {
        "error"
    };
    let rule_id = if rule.rule_id.trim().is_empty() {
        DEPRECATED_CLASSICAL_CRYPTO_RULE_ID
    } else {
        rule.rule_id.as_str()
    };

    for hit in hits {
        let quarantined = file_has_quarantine_header
            || has_line_or_preceding_quarantine_comment(&raw_lines, hit.line, comment_prefix)
            || (path_is_interop && hit.category.allows_path_interop_quarantine());
        if quarantined {
            continue;
        }
        let dedup_key = (
            file_path.to_owned(),
            hit.line,
            rule_id.to_owned(),
            hit.matched.clone(),
        );
        if seen.insert(dedup_key) {
            violations.push(build_pqc_violation(rule, rule_id, severity, file_path, hit));
        }
    }
}

struct RawCryptoHit {
    line: usize,
    category: DeprecatedCryptoCategory,
    matched: String,
}

fn classify_source_kind(path: &str) -> Option<PqcSourceKind> {
    if is_cargo_manifest_path(path) {
        Some(PqcSourceKind::CargoToml)
    } else if has_ascii_ext(path, ".rs") {
        Some(PqcSourceKind::Rust)
    } else if has_ascii_ext(path, ".ncl") {
        Some(PqcSourceKind::Nickel)
    } else {
        None
    }
}

fn has_ascii_ext(path: &str, ext: &str) -> bool {
    path.len() >= ext.len()
        && path
            .get(path.len().saturating_sub(ext.len())..)
            .is_some_and(|suffix| suffix.eq_ignore_ascii_case(ext))
}

fn comment_has_quarantine_marker(comment_text: &str) -> bool {
    let lower = comment_text.to_ascii_lowercase();
    let Some(pos) = lower.find(PQC_INTEROP_QUARANTINE_MARKER) else {
        return false;
    };
    let after = &comment_text[pos.saturating_add(PQC_INTEROP_QUARANTINE_MARKER.len())..];
    let cleaned = after.trim().trim_end_matches("*/").trim();
    !cleaned.is_empty()
}

fn extract_line_comment<'a>(line: &'a str, comment_prefix: &str) -> Option<&'a str> {
    if comment_prefix == "//" {
        if let Some(pos) = find_rust_comment_start(line) {
            return Some(&line[pos..]);
        }
        None
    } else {
        find_hash_comment_start(line).map(|pos| &line[pos..])
    }
}

fn find_rust_comment_start(line: &str) -> Option<usize> {
    let bytes = line.as_bytes();
    let mut in_str = false;
    let mut idx = 0usize;
    while idx < bytes.len() {
        let b = bytes[idx];
        if in_str {
            if b == b'\\' {
                idx = idx.saturating_add(2);
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            idx = idx.saturating_add(1);
            continue;
        }
        if b == b'"' {
            in_str = true;
            idx = idx.saturating_add(1);
            continue;
        }
        if b == b'/' && matches!(bytes.get(idx + 1), Some(b'/' | b'*')) {
            return Some(idx);
        }
        idx = idx.saturating_add(1);
    }
    None
}

fn find_hash_comment_start(line: &str) -> Option<usize> {
    let bytes = line.as_bytes();
    let mut in_double = false;
    let mut in_single = false;
    let mut idx = 0usize;
    while idx < bytes.len() {
        let b = bytes[idx];
        if in_double {
            if b == b'\\' {
                idx = idx.saturating_add(2);
                continue;
            }
            if b == b'"' {
                in_double = false;
            }
            idx = idx.saturating_add(1);
            continue;
        }
        if in_single {
            if b == b'\'' {
                in_single = false;
            }
            idx = idx.saturating_add(1);
            continue;
        }
        match b {
            b'"' => in_double = true,
            b'\'' => in_single = true,
            b'#' => return Some(idx),
            _ => {}
        }
        idx = idx.saturating_add(1);
    }
    None
}

fn has_file_level_quarantine_comment(lines: &[&str], comment_prefix: &str) -> bool {
    for &line in lines {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let is_comment = if comment_prefix == "//" {
            trimmed.starts_with("//") || trimmed.starts_with("/*") || trimmed.starts_with('*')
        } else {
            trimmed.starts_with('#')
        };
        if !is_comment {
            break;
        }
        if comment_has_quarantine_marker(trimmed) {
            return true;
        }
    }
    false
}

fn has_line_or_preceding_quarantine_comment(
    lines: &[&str],
    line_one_based: usize,
    comment_prefix: &str,
) -> bool {
    let idx = line_one_based.saturating_sub(1);
    if let Some(&current) = lines.get(idx)
        && let Some(comment) = extract_line_comment(current, comment_prefix)
        && comment_has_quarantine_marker(comment)
    {
        return true;
    }

    let mut cursor = idx;
    while cursor > 0 {
        cursor = cursor.saturating_sub(1);
        let Some(&prev) = lines.get(cursor) else {
            break;
        };
        let trimmed = prev.trim();
        if trimmed.is_empty() {
            continue;
        }
        if comment_prefix == "//" && trimmed.starts_with("#[") {
            continue;
        }
        let is_comment = if comment_prefix == "//" {
            trimmed.starts_with("//") || trimmed.starts_with("/*") || trimmed.starts_with('*')
        } else {
            trimmed.starts_with('#')
        };
        if !is_comment {
            break;
        }
        if comment_has_quarantine_marker(trimmed) {
            return true;
        }
    }
    false
}

fn scan_rust_pqc(source: &str) -> Vec<RawCryptoHit> {
    let mut lower_buf = String::new();
    let raw_mentions_rustls = contains_ident(source, "rustls");

    // Sound fast-path: `sanitize_rust_source` and `blank_rust_string_interiors` only replace
    // comments, `#[cfg(test)]`, and string interiors with spaces, so they can never synthesize
    // new crypto tokens. If no raw line matches any candidate, skip full Rust lexing (<50us).
    let mut has_candidate = false;
    for line in source.lines() {
        if line.trim().is_empty() {
            continue;
        }
        to_ascii_lowercase_into(line, &mut lower_buf);
        if line_has_rust_pqc_candidate(line, &lower_buf, raw_mentions_rustls) {
            has_candidate = true;
            break;
        }
    }
    if !has_candidate {
        return Vec::new();
    }

    let no_tests = sanitize_rust_source(source, true);
    let code_only = blank_rust_string_interiors(&no_tests);
    let file_mentions_rustls = contains_ident(&code_only, "rustls");
    let mut hits = Vec::new();

    for (idx, line) in code_only.lines().enumerate() {
        let line_no = idx.saturating_add(1);
        if line.trim().is_empty() {
            continue;
        }
        to_ascii_lowercase_into(line, &mut lower_buf);
        collect_rust_pqc_line_hits(line_no, line, &lower_buf, file_mentions_rustls, &mut hits);
    }

    hits
}

fn line_has_rust_pqc_candidate(line: &str, lower_buf: &str, file_mentions_rustls: bool) -> bool {
    (lower_buf.contains("dsa") && find_rust_dsa_match(line).is_some())
        || ((lower_buf.contains("group")
            || lower_buf.contains("ike")
            || lower_buf.contains("modp")
            || lower_buf.contains("rfc5114"))
            && find_deprecated_dh_group_match(line, lower_buf).is_some())
        || ((lower_buf.contains("bls")
            || lower_buf.contains("bn254")
            || lower_buf.contains("substrate_bn")
            || lower_buf.contains("pairing")
            || lower_buf.contains("blst"))
            && find_rust_pairing_match(line).is_some())
        || (lower_buf.contains("256") && find_rust_p256_match(line, lower_buf).is_some())
        || (lower_buf.contains("ring")
            && find_rust_rustls_ring_match(line, file_mentions_rustls).is_some())
        || (lower_buf.contains("25519") && find_rust_ed25519_match(line).is_some())
}

fn collect_rust_pqc_line_hits(
    line_no: usize,
    line: &str,
    lower_buf: &str,
    file_mentions_rustls: bool,
    hits: &mut Vec<RawCryptoHit>,
) {
    if lower_buf.contains("dsa") {
        push_raw_hit(
            hits,
            line_no,
            DeprecatedCryptoCategory::Dsa,
            find_rust_dsa_match(line),
        );
    }
    if lower_buf.contains("group")
        || lower_buf.contains("ike")
        || lower_buf.contains("modp")
        || lower_buf.contains("rfc5114")
    {
        push_raw_hit(
            hits,
            line_no,
            DeprecatedCryptoCategory::DeprecatedDhGroup,
            find_deprecated_dh_group_match(line, lower_buf),
        );
    }
    if lower_buf.contains("bls")
        || lower_buf.contains("bn254")
        || lower_buf.contains("substrate_bn")
        || lower_buf.contains("pairing")
        || lower_buf.contains("blst")
    {
        push_raw_hit(
            hits,
            line_no,
            DeprecatedCryptoCategory::EllipticCurvePairing,
            find_rust_pairing_match(line),
        );
    }
    if lower_buf.contains("256") {
        push_raw_hit(
            hits,
            line_no,
            DeprecatedCryptoCategory::P256,
            find_rust_p256_match(line, lower_buf),
        );
    }
    if lower_buf.contains("ring") {
        push_raw_hit(
            hits,
            line_no,
            DeprecatedCryptoCategory::RustlsRingProvider,
            find_rust_rustls_ring_match(line, file_mentions_rustls),
        );
    }
    if lower_buf.contains("25519") {
        push_raw_hit(
            hits,
            line_no,
            DeprecatedCryptoCategory::UnquarantinedEd25519,
            find_rust_ed25519_match(line),
        );
    }
}

fn scan_nickel_pqc(source: &str) -> Vec<RawCryptoHit> {
    let sanitized = sanitize_nickel_source(source);
    let mut hits = Vec::new();
    let mut lower_buf = String::new();

    for (idx, line) in sanitized.lines().enumerate() {
        let line_no = idx.saturating_add(1);
        if line.trim().is_empty() {
            continue;
        }
        to_ascii_lowercase_into(line, &mut lower_buf);
        if lower_buf.contains("dsa") {
            push_raw_hit(
                &mut hits,
                line_no,
                DeprecatedCryptoCategory::Dsa,
                find_nickel_dsa_match(&lower_buf),
            );
        }
        if lower_buf.contains("group")
            || lower_buf.contains("ike")
            || lower_buf.contains("modp")
            || lower_buf.contains("rfc5114")
        {
            push_raw_hit(
                &mut hits,
                line_no,
                DeprecatedCryptoCategory::DeprecatedDhGroup,
                find_deprecated_dh_group_match(line, &lower_buf),
            );
        }
        if lower_buf.contains("bls") || lower_buf.contains("bn254") || lower_buf.contains("pairing")
        {
            push_raw_hit(
                &mut hits,
                line_no,
                DeprecatedCryptoCategory::EllipticCurvePairing,
                find_nickel_pairing_match(&lower_buf),
            );
        }
        if lower_buf.contains("256") {
            push_raw_hit(
                &mut hits,
                line_no,
                DeprecatedCryptoCategory::P256,
                find_nickel_p256_match(&lower_buf),
            );
        }
        if lower_buf.contains("ring") {
            push_raw_hit(
                &mut hits,
                line_no,
                DeprecatedCryptoCategory::RustlsRingProvider,
                find_nickel_rustls_ring_match(line, &lower_buf),
            );
        }
        if lower_buf.contains("25519") {
            push_raw_hit(
                &mut hits,
                line_no,
                DeprecatedCryptoCategory::UnquarantinedEd25519,
                find_nickel_ed25519_match(&lower_buf),
            );
        }
    }

    hits
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CargoSection {
    Other,
    Dependencies,
    DevDependencies,
    RustlsDependencyTable,
}

fn scan_cargo_toml_pqc(source: &str) -> Vec<RawCryptoHit> {
    let mut hits = Vec::new();
    let mut section = CargoSection::Other;

    for (idx, raw_line) in source.lines().enumerate() {
        let line_no = idx.saturating_add(1);
        let code = match find_hash_comment_start(raw_line) {
            Some(pos) => &raw_line[..pos],
            None => raw_line,
        };
        let trimmed = code.trim();
        if trimmed.is_empty() {
            continue;
        }

        if trimmed.starts_with('[') && trimmed.ends_with(']') && !trimmed.starts_with("[[") {
            let header = trimmed[1..trimmed.len().saturating_sub(1)].trim();
            section = classify_cargo_section_header(header);
            if let Some((cat, dep_name)) = check_dotted_cargo_dep_header(header) {
                hits.push(RawCryptoHit {
                    line: line_no,
                    category: cat,
                    matched: dep_name.to_owned(),
                });
            }
            continue;
        }

        match section {
            CargoSection::Other | CargoSection::DevDependencies => continue,
            CargoSection::RustlsDependencyTable => {
                if let Some((key, val)) = trimmed.split_once('=')
                    && key.trim() == "features"
                    && toml_array_contains_string(val, "ring")
                {
                    hits.push(RawCryptoHit {
                        line: line_no,
                        category: DeprecatedCryptoCategory::RustlsRingProvider,
                        matched: "rustls (ring feature)".to_owned(),
                    });
                }
            }
            CargoSection::Dependencies => {
                let Some((raw_key, raw_val)) = trimmed.split_once('=') else {
                    continue;
                };
                let key = raw_key.trim().trim_matches('"').trim_matches('\'');
                let effective_pkg = extract_toml_package_field(raw_val).unwrap_or(key);

                if let Some(cat) = classify_cargo_dep_crate(effective_pkg) {
                    hits.push(RawCryptoHit {
                        line: line_no,
                        category: cat,
                        matched: effective_pkg.to_owned(),
                    });
                } else if effective_pkg == "rustls" && toml_inline_has_ring_feature(raw_val) {
                    hits.push(RawCryptoHit {
                        line: line_no,
                        category: DeprecatedCryptoCategory::RustlsRingProvider,
                        matched: "rustls (ring feature)".to_owned(),
                    });
                }
            }
        }
    }

    hits
}

fn classify_cargo_section_header(header: &str) -> CargoSection {
    let parts: Vec<&str> = header
        .split('.')
        .map(|part| part.trim().trim_matches('"').trim_matches('\''))
        .collect();
    if parts.contains(&"dev-dependencies") {
        return CargoSection::DevDependencies;
    }
    let dep_idx = parts
        .iter()
        .position(|p| matches!(*p, "dependencies" | "build-dependencies"));
    let Some(idx) = dep_idx else {
        return CargoSection::Other;
    };
    if let Some(&subcrate) = parts.get(idx.saturating_add(1)) {
        if subcrate == "rustls" {
            return CargoSection::RustlsDependencyTable;
        }
        return CargoSection::Other;
    }
    CargoSection::Dependencies
}

fn check_dotted_cargo_dep_header(header: &str) -> Option<(DeprecatedCryptoCategory, &str)> {
    let parts: Vec<&str> = header
        .split('.')
        .map(|part| part.trim().trim_matches('"').trim_matches('\''))
        .collect();
    if parts.contains(&"dev-dependencies") {
        return None;
    }
    let dep_idx = parts
        .iter()
        .position(|p| matches!(*p, "dependencies" | "build-dependencies"))?;
    let subcrate = *parts.get(dep_idx.saturating_add(1))?;
    classify_cargo_dep_crate(subcrate).map(|cat| (cat, subcrate))
}

fn classify_cargo_dep_crate(name: &str) -> Option<DeprecatedCryptoCategory> {
    let norm = name.to_ascii_lowercase().replace('_', "-");
    if norm == "dsa" {
        return Some(DeprecatedCryptoCategory::Dsa);
    }
    if norm == "p256" {
        return Some(DeprecatedCryptoCategory::P256);
    }
    if norm == "ed25519-dalek" {
        return Some(DeprecatedCryptoCategory::UnquarantinedEd25519);
    }
    if matches!(
        norm.as_str(),
        "bls12-381"
            | "bls12-377"
            | "bn254"
            | "ark-bls12"
            | "ark-bls12-381"
            | "ark-bls12-377"
            | "ark-bn254"
            | "substrate-bn"
            | "pairing"
            | "pairing-plus"
            | "blst"
    ) || norm.starts_with("ark-bls12-")
    {
        return Some(DeprecatedCryptoCategory::EllipticCurvePairing);
    }
    None
}

fn extract_toml_package_field(val: &str) -> Option<&str> {
    let idx = val.find("package")?;
    let after_key = val[idx.saturating_add("package".len())..].trim_start();
    let after_eq = after_key.strip_prefix('=')?.trim_start();
    let quote = after_eq.as_bytes().first().copied()?;
    if quote != b'"' && quote != b'\'' {
        return None;
    }
    let rest = &after_eq[1..];
    let end = rest.find(char::from(quote))?;
    Some(&rest[..end])
}

fn toml_inline_has_ring_feature(val: &str) -> bool {
    let Some(idx) = val.find("features") else {
        return false;
    };
    let rest = &val[idx.saturating_add("features".len())..];
    toml_array_contains_string(rest, "ring")
}

fn toml_array_contains_string(val: &str, target: &str) -> bool {
    let Some(open) = val.find('[') else {
        return false;
    };
    let after_open = &val[open.saturating_add(1)..];
    let slice = match after_open.find(']') {
        Some(close) => &after_open[..close],
        None => after_open,
    };
    let double_quoted = format!("\"{target}\"");
    let single_quoted = format!("'{target}'");
    slice.contains(&double_quoted) || slice.contains(&single_quoted)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TokenBoundary {
    RustIdent,
    KebabToken,
}

fn is_token_interior_byte(b: u8, mode: TokenBoundary) -> bool {
    match mode {
        TokenBoundary::RustIdent => b.is_ascii_alphanumeric() || b == b'_',
        TokenBoundary::KebabToken => b.is_ascii_alphanumeric() || b == b'_' || b == b'-',
    }
}

fn contains_bounded_token(haystack: &str, needle: &str, mode: TokenBoundary) -> bool {
    let bytes = haystack.as_bytes();
    let nlen = needle.len();
    let mut start = 0usize;
    while let Some(rel) = haystack[start..].find(needle) {
        let pos = start.saturating_add(rel);
        let end = pos.saturating_add(nlen);
        let left_ok = pos == 0 || !is_token_interior_byte(bytes[pos.saturating_sub(1)], mode);
        let right_ok = end >= bytes.len() || !is_token_interior_byte(bytes[end], mode);
        if left_ok && right_ok {
            return true;
        }
        start = pos.saturating_add(1);
    }
    false
}

fn contains_ident(haystack: &str, needle: &str) -> bool {
    contains_bounded_token(haystack, needle, TokenBoundary::RustIdent)
}

fn contains_ident_prefix(haystack: &str, prefix: &str) -> bool {
    let bytes = haystack.as_bytes();
    let mut start = 0usize;
    while let Some(rel) = haystack[start..].find(prefix) {
        let pos = start.saturating_add(rel);
        let left_ok = pos == 0
            || !is_token_interior_byte(bytes[pos.saturating_sub(1)], TokenBoundary::RustIdent);
        if left_ok {
            return true;
        }
        start = pos.saturating_add(1);
    }
    false
}

fn to_ascii_lowercase_into(src: &str, buf: &mut String) {
    buf.clear();
    buf.reserve(src.len());
    for ch in src.chars() {
        buf.push(ch.to_ascii_lowercase());
    }
}

fn contains_kebab_token_lower(lower_haystack: &str, lower_needle: &str) -> bool {
    contains_bounded_token(lower_haystack, lower_needle, TokenBoundary::KebabToken)
}

fn find_rust_dsa_match(line: &str) -> Option<&'static str> {
    if contains_ident_prefix(line, "dsa::") {
        return Some("dsa::");
    }
    if line.contains("openssl::dsa") {
        return Some("openssl::dsa");
    }
    if contains_ident(line, "dsa")
        && (line.trim_start().starts_with("use ") || line.trim_start().starts_with("extern crate "))
    {
        return Some("dsa");
    }
    ["DsaKeyPair", "DsaPrivateKey", "DsaPublicKey"]
        .into_iter()
        .find(|&sym| contains_ident(line, sym))
}

fn find_deprecated_dh_group_match(line: &str, lower: &str) -> Option<&'static str> {
    for (needle, label) in [
        ("dh_group_22", "dh_group_22"),
        ("dh_group_23", "dh_group_23"),
        ("dh_group_24", "dh_group_24"),
        ("dh-group-22", "dh-group-22"),
        ("dh-group-23", "dh-group-23"),
        ("dh-group-24", "dh-group-24"),
        ("ike_group_22", "ike_group_22"),
        ("ike_group_23", "ike_group_23"),
        ("ike_group_24", "ike_group_24"),
        ("ike-group-22", "ike-group-22"),
        ("ike-group-23", "ike-group-23"),
        ("ike-group-24", "ike-group-24"),
        ("ike_dh_22", "ike_dh_22"),
        ("ike_dh_23", "ike_dh_23"),
        ("ike_dh_24", "ike_dh_24"),
        ("modp_1024_160", "modp_1024_160"),
        ("modp_2048_224", "modp_2048_224"),
        ("modp_2048_256", "modp_2048_256"),
        ("rfc5114", "rfc5114"),
    ] {
        if contains_kebab_token_lower(lower, needle) {
            return Some(label);
        }
    }
    [
        "DhGroup::Group22",
        "DhGroup::Group23",
        "DhGroup::Group24",
        "DiffieHellmanGroup::Group22",
        "DiffieHellmanGroup::Group23",
        "DiffieHellmanGroup::Group24",
    ]
    .into_iter()
    .find(|&variant| line.contains(variant))
}

fn find_rust_pairing_match(line: &str) -> Option<&'static str> {
    for (ident, label) in [
        ("bls12_381", "bls12_381"),
        ("bls12_377", "bls12_377"),
        ("bn254", "bn254"),
        ("ark_bn254", "ark_bn254"),
        ("substrate_bn", "substrate_bn"),
    ] {
        if contains_ident(line, ident) {
            return Some(label);
        }
    }
    if contains_ident_prefix(line, "ark_bls12") {
        return Some("ark_bls12");
    }
    if contains_ident_prefix(line, "pairing::") || contains_ident_prefix(line, "pairing_plus::") {
        return Some("pairing");
    }
    if contains_ident(line, "pairing")
        && (line.trim_start().starts_with("use ") || line.trim_start().starts_with("extern crate "))
    {
        return Some("pairing");
    }
    if contains_ident_prefix(line, "blst::") {
        return Some("blst");
    }
    None
}

fn find_rust_p256_match(line: &str, lower: &str) -> Option<&'static str> {
    if contains_ident_prefix(line, "p256::") || contains_ident(line, "p256") {
        return Some("p256");
    }
    if contains_ident_prefix(line, "ECDSA_P256") || contains_ident_prefix(line, "ECDSA_NISTP256") {
        return Some("ECDSA_P256");
    }
    for ident in ["NistP256", "EcdsaP256"] {
        if contains_ident(line, ident) {
            return Some(ident);
        }
    }
    ["nistp256", "secp256r1", "prime256v1", "ecdsa_p256"]
        .into_iter()
        .find(|&needle| contains_ident(lower, needle))
}

fn find_rust_rustls_ring_match(line: &str, file_mentions_rustls: bool) -> Option<&'static str> {
    if line.contains("rustls::crypto::ring") {
        return Some("rustls::crypto::ring");
    }
    if line.contains("crypto::ring::default_provider") {
        return Some("crypto::ring::default_provider");
    }
    if file_mentions_rustls && line.contains("ring::default_provider") {
        return Some("ring::default_provider");
    }
    None
}

fn find_rust_ed25519_match(line: &str) -> Option<&'static str> {
    if contains_ident(line, "ed25519_dalek") || contains_ident_prefix(line, "ed25519_dalek::") {
        return Some("ed25519_dalek");
    }
    if line.contains("ring::signature::ED25519") {
        return Some("ring::signature::ED25519");
    }
    None
}

fn find_nickel_dsa_match(lower: &str) -> Option<&'static str> {
    if contains_kebab_token_lower(lower, "dsa") {
        return Some("dsa");
    }
    None
}

fn find_nickel_pairing_match(lower: &str) -> Option<&'static str> {
    for (needle, label) in [
        ("bls12_381", "bls12_381"),
        ("bls12-381", "bls12-381"),
        ("bn254", "bn254"),
        ("ark-bls12", "ark-bls12"),
        ("ark_bls12", "ark_bls12"),
        ("ark-bls12-381", "ark-bls12-381"),
        ("ark-bn254", "ark-bn254"),
        ("pairing", "pairing"),
    ] {
        if contains_kebab_token_lower(lower, needle) {
            return Some(label);
        }
    }
    None
}

fn find_nickel_p256_match(lower: &str) -> Option<&'static str> {
    for (needle, label) in [
        ("p256", "p256"),
        ("p-256", "P-256"),
        ("ecdsa_p256", "ECDSA_P256"),
        ("ecdsa-p256", "ECDSA_P256"),
        ("nistp256", "NISTP256"),
        ("secp256r1", "secp256r1"),
    ] {
        if contains_kebab_token_lower(lower, needle) {
            return Some(label);
        }
    }
    None
}

fn find_nickel_rustls_ring_match(line: &str, lower: &str) -> Option<&'static str> {
    if line.contains("rustls::crypto::ring") {
        return Some("rustls::crypto::ring");
    }
    for (needle, label) in [
        ("rustls-ring", "rustls-ring"),
        ("rustls_ring", "rustls_ring"),
    ] {
        if contains_kebab_token_lower(lower, needle) {
            return Some(label);
        }
    }
    if (lower.contains("tls_provider")
        || lower.contains("crypto_provider")
        || lower.contains("rustls"))
        && (lower.contains("\"ring\"") || lower.contains("'ring'"))
    {
        return Some("rustls ring provider");
    }
    None
}

fn find_nickel_ed25519_match(lower: &str) -> Option<&'static str> {
    for (needle, label) in [
        ("ed25519-dalek", "ed25519-dalek"),
        ("ed25519_dalek", "ed25519_dalek"),
    ] {
        if contains_kebab_token_lower(lower, needle) {
            return Some(label);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mneme_guards::evaluate_compiled_mneme_guards;

    #[test]
    fn catches_p256_pairing_dsa_dh_groups_and_unquarantined_ed25519_and_rustls_ring_in_rust() {
        let src = "\
use p256::ecdsa::SigningKey;
use bls12_381::G1Projective;
use ark_bls12_381::Bls12_381;
use bn254::Fr;
use pairing::Engine;
use dsa::VerifyingKey;
use ed25519_dalek::SigningKey as EdKey;
use rustls::crypto::ring::default_provider;

pub fn bad_algos() {
    let _ = ECDSA_P256_SHA256_FIXED;
    let _ = DhGroup::Group22;
    let _ = IKE_GROUP_24;
}
";
        let hits = evaluate_deprecated_classical_crypto("crates/app/src/crypto.rs", src);
        let patterns: Vec<&str> = hits.iter().map(|v| v.matched_pattern.as_str()).collect();

        assert!(patterns.contains(&"p256"), "expected p256 hit: {hits:?}");
        assert!(
            patterns.contains(&"bls12_381"),
            "expected bls12_381 hit: {hits:?}"
        );
        assert!(
            patterns.contains(&"ark_bls12"),
            "expected ark_bls12 hit: {hits:?}"
        );
        assert!(patterns.contains(&"bn254"), "expected bn254 hit: {hits:?}");
        assert!(
            patterns.contains(&"pairing"),
            "expected pairing hit: {hits:?}"
        );
        assert!(patterns.contains(&"dsa::"), "expected dsa hit: {hits:?}");
        assert!(
            patterns.contains(&"ed25519_dalek"),
            "expected ed25519_dalek hit: {hits:?}"
        );
        assert!(
            patterns.contains(&"rustls::crypto::ring"),
            "expected rustls::crypto::ring hit: {hits:?}"
        );
        assert!(
            patterns.contains(&"ECDSA_P256"),
            "expected ECDSA_P256 hit: {hits:?}"
        );
        assert!(
            patterns.contains(&"DhGroup::Group22"),
            "expected DhGroup::Group22 hit: {hits:?}"
        );
        assert!(
            patterns.contains(&"ike_group_24"),
            "expected ike_group_24 hit: {hits:?}"
        );

        for v in &hits {
            assert_eq!(v.rule_id, DEPRECATED_CLASSICAL_CRYPTO_RULE_ID);
            assert!(v.is_error());
            let hint = v.replacement_hint.as_deref().unwrap_or("");
            assert!(
                hint.contains("artifact-auth-mldsa")
                    && hint.contains("artifact-auth-slhdsa")
                    && hint.contains("aws_lc_rs"),
                "remediation hint must point to ML-DSA, SLH-DSA, and aws_lc_rs: {hint}"
            );
        }
    }

    #[test]
    fn zero_false_positives_on_mldsa_slhdsa_blake3_and_aws_lc_rs_code() {
        let rust_src = "\
use artifact_auth_mldsa::{MlDsa87Keypair, MlDsa87Signature};
use artifact_auth_slhdsa::{SlhDsaKeypair, SlhDsaSignature};
use rustls::crypto::aws_lc_rs;

pub fn sign_and_hash(payload: &[u8]) -> [u8; 32] {
    let provider = aws_lc_rs::default_provider();
    let _kx = \"X25519MLKEM768\";
    let _kem = \"MLKEM1024\";
    let _ring_buffer = [0u8; 16];
    let _repairing = true;
    let _key_pairing = (1u32, 2u32);
    let _msg = \"migrated off p256 and ed25519_dalek to ML-DSA-87\";
    let _ = provider;
    *blake3::hash(payload).as_bytes()
}

#[cfg(test)]
mod tests {
    #[test]
    fn test_only_p256_reference_is_ignored() {
        let _ = p256::NistP256;
    }
}
";
        let hits = evaluate_deprecated_classical_crypto("crates/app/src/pqc.rs", rust_src);
        assert!(
            hits.is_empty(),
            "PQC/BLAKE3/aws_lc_rs Rust code must have zero false positives: {hits:?}"
        );

        let cargo_toml = r#"
[package]
name = "pqc-service"
version = "0.1.0"
edition = "2024"

[dependencies]
artifact-auth-mldsa = "0.1"
artifact-auth-slhdsa = "0.1"
blake3 = "1.8"
rustls = { version = "0.23", default-features = false, features = ["aws_lc_rs", "std", "tls12"] }

[dev-dependencies]
ed25519-dalek = "2.2"
"#;
        let cargo_hits = evaluate_deprecated_classical_crypto("crates/pqc/Cargo.toml", cargo_toml);
        assert!(
            cargo_hits.is_empty(),
            "PQC Cargo.toml with aws_lc_rs and dev-only ed25519-dalek must have zero false positives: {cargo_hits:?}"
        );

        let ncl_src = r#"
{
  signing_algorithm = "ML-DSA-87",
  backup_signing = "SLH-DSA",
  digest = "blake3",
  tls_provider = "aws_lc_rs",
  kem_groups = ["X25519MLKEM768", "MLKEM1024"],
  crate = "artifact-auth-mldsa",
}
"#;
        let ncl_hits = evaluate_deprecated_classical_crypto("config/tls.ncl", ncl_src);
        assert!(
            ncl_hits.is_empty(),
            "PQC Nickel config must have zero false positives: {ncl_hits:?}"
        );
    }

    #[test]
    fn honors_inline_and_path_interop_quarantine_and_rejects_empty_marker() {
        // 1. Dedicated interop path quarantines ed25519-dalek and rustls ring provider.
        let interop_src = "\
use ed25519_dalek::VerifyingKey;
use rustls::crypto::ring::default_provider;

pub fn legacy_peer_verify() {
    let _ = default_provider();
}
";
        let path_hits = evaluate_deprecated_classical_crypto(
            "crates/net/src/interop/legacy_tls.rs",
            interop_src,
        );
        assert!(
            path_hits.is_empty(),
            "dedicated interop path must quarantine ed25519-dalek and rustls ring: {path_hits:?}"
        );

        // 2. Inline and preceding `// pqc-interop-quarantine: <reason>` comments quarantine lines.
        let commented_src = "\
// pqc-interop-quarantine: SSH host-key verification for legacy peers
use ed25519_dalek::VerifyingKey;
use rustls::crypto::ring::default_provider; // pqc-interop-quarantine: legacy FIPS-interop peer
";
        let comment_hits =
            evaluate_deprecated_classical_crypto("crates/net/src/client.rs", commented_src);
        assert!(
            comment_hits.is_empty(),
            "explicit quarantine comment with reason must suppress findings: {comment_hits:?}"
        );

        // 3. Bare `// pqc-interop-quarantine:` with NO justification reason must fail closed.
        let empty_reason_src = "\
// pqc-interop-quarantine:
use ed25519_dalek::VerifyingKey;
";
        let empty_hits =
            evaluate_deprecated_classical_crypto("crates/net/src/client.rs", empty_reason_src);
        assert_eq!(
            empty_hits.len(),
            1,
            "empty quarantine justification must NOT suppress findings: {empty_hits:?}"
        );

        // 4. Hard-banned P-256 / pairing inside interop/ without explicit comment STILL fires.
        let p256_in_interop = "use p256::ecdsa::SigningKey;\nuse bls12_381::Scalar;\n";
        let hard_hits = evaluate_deprecated_classical_crypto(
            "crates/net/src/interop/bad_curve.rs",
            p256_in_interop,
        );
        assert_eq!(
            hard_hits.len(),
            2,
            "P-256 and pairing crates in interop/ without explicit comment must still fire: {hard_hits:?}"
        );
    }

    #[test]
    fn catches_cargo_toml_and_nickel_violations_and_works_via_compiled_pack() {
        let bad_cargo = r#"
[package]
name = "legacy-app"
version = "0.1.0"

[dependencies]
p256 = "0.13"
ark-bls12-381 = "0.5"
ed25519-dalek = "2.1"
rustls = { version = "0.23", default-features = false, features = ["ring", "std"] }
# pqc-interop-quarantine: legacy radicle verify adapter
legacy_ed = { package = "ed25519-dalek", version = "2.1" }
"#;
        let cargo_hits = evaluate_deprecated_classical_crypto("crates/app/Cargo.toml", bad_cargo);
        let cargo_patterns: Vec<&str> = cargo_hits
            .iter()
            .map(|v| v.matched_pattern.as_str())
            .collect();
        assert_eq!(
            cargo_hits.len(),
            4,
            "expected 4 un-quarantined Cargo.toml hits: {cargo_hits:?}"
        );
        assert!(cargo_patterns.contains(&"p256"));
        assert!(cargo_patterns.contains(&"ark-bls12-381"));
        assert!(cargo_patterns.contains(&"ed25519-dalek"));
        assert!(cargo_patterns.contains(&"rustls (ring feature)"));

        let bad_ncl = r#"
{
  sig = "ECDSA_P256",
  dh = "ike-group-23",
  curve = "bn254",
  tls_provider = "ring",
  # pqc-interop-quarantine: read-only legacy bridge
  legacy_signer = "ed25519-dalek",
}
"#;
        let pack = builtin_pqc_guard_pack();
        let ncl_hits = evaluate_compiled_mneme_guards(&pack, "config/net.ncl", bad_ncl);
        assert_eq!(
            ncl_hits.len(),
            4,
            "expected 4 un-quarantined Nickel hits via CompiledMnemeGuardPack: {ncl_hits:?}"
        );
    }
}
