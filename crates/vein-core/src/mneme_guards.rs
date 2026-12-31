//! Pure, zero-I/O evaluator for `mneme-compiled-guards.v1` epistemic guard packs.
//!
//! Parses `~/.cache/vein/mneme-compiled-guards.json` (or explicit `--mneme-guards` packs)
//! and evaluates all four compiled rule kinds (`forbidden_call_pattern`,
//! `octet_tier0_pattern`, `vein_weaker_drift_rule`, `kamacite_contract_tightening`)
//! in `<5ms` over staged source blobs.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

/// Canonical schema identifier for compiled Mneme executable guard packs.
pub const MNEME_COMPILED_GUARDS_SCHEMA_V1: &str = "mneme-compiled-guards.v1";

fn default_guard_severity() -> String {
    "error".to_owned()
}

/// Flat compiled rule entry in `mneme-compiled-guards.v1`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CompiledGuardRule {
    pub rule_id: String,
    #[serde(default)]
    pub rule_blake3: String,
    pub kind: String,
    #[serde(default)]
    pub match_pattern: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scope_glob: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub replacement_hint: Option<String>,
    #[serde(default = "default_guard_severity")]
    pub severity: String,
    #[serde(default)]
    pub rationale: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub contract_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min_len: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_len: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub required_substring: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub canonical_fn: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub required_guard_tokens: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lint_id: Option<String>,
}

/// Deterministic `mneme-compiled-guards.v1` compiled guard pack.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CompiledMnemeGuardPack {
    pub schema: String,
    #[serde(default)]
    pub compiled_blake3: String,
    #[serde(default)]
    pub source_playbook_entries: usize,
    #[serde(default)]
    pub rules: Vec<CompiledGuardRule>,
}

/// Single violation emitted by [`evaluate_compiled_mneme_guards`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct MnemeGuardViolation {
    pub rule_id: String,
    pub rule_blake3: String,
    pub kind: String,
    pub severity: String,
    pub file_path: String,
    pub line: usize,
    pub matched_pattern: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub replacement_hint: Option<String>,
    pub rationale: String,
}

impl MnemeGuardViolation {
    /// Returns `true` when this violation has blocking `"error"` severity.
    #[must_use]
    pub fn is_error(&self) -> bool {
        !self.severity.eq_ignore_ascii_case("warning")
    }
}

/// Parse and validate a `mneme-compiled-guards.v1` JSON document.
pub fn parse_mneme_compiled_guards_json(raw: &str) -> Result<CompiledMnemeGuardPack, String> {
    let pack: CompiledMnemeGuardPack = serde_json::from_str(raw)
        .map_err(|e| format!("invalid mneme compiled guards JSON: {e}"))?;
    if pack.schema != MNEME_COMPILED_GUARDS_SCHEMA_V1 {
        return Err(format!(
            "unsupported mneme compiled guards schema `{}` (expected `{MNEME_COMPILED_GUARDS_SCHEMA_V1}`)",
            pack.schema
        ));
    }
    Ok(pack)
}

struct LazyViews<'a> {
    source: &'a str,
    is_rs: bool,
    is_ncl: bool,
    rust_no_tests: Option<String>,
    rust_no_tests_blank_strings: Option<String>,
    rust_with_tests: Option<String>,
    rust_with_tests_blank_strings: Option<String>,
    nickel: Option<String>,
}

impl<'a> LazyViews<'a> {
    fn new(file_path: &str, source: &'a str) -> Self {
        Self {
            source,
            is_rs: has_ascii_ext(file_path, ".rs"),
            is_ncl: has_ascii_ext(file_path, ".ncl"),
            rust_no_tests: None,
            rust_no_tests_blank_strings: None,
            rust_with_tests: None,
            rust_with_tests_blank_strings: None,
            nickel: None,
        }
    }

    fn rust_no_tests(&mut self) -> &str {
        self.rust_no_tests
            .get_or_insert_with(|| sanitize_rust_source(self.source, true))
            .as_str()
    }

    fn rust_no_tests_blank_strings(&mut self) -> &str {
        if self.rust_no_tests_blank_strings.is_none() {
            let base = self.rust_no_tests().to_owned();
            self.rust_no_tests_blank_strings = Some(blank_rust_string_interiors(&base));
        }
        self.rust_no_tests_blank_strings
            .as_deref()
            .unwrap_or(self.source)
    }

    fn rust_with_tests(&mut self) -> &str {
        self.rust_with_tests
            .get_or_insert_with(|| sanitize_rust_source(self.source, false))
            .as_str()
    }

    fn rust_with_tests_blank_strings(&mut self) -> &str {
        if self.rust_with_tests_blank_strings.is_none() {
            let base = self.rust_with_tests().to_owned();
            self.rust_with_tests_blank_strings = Some(blank_rust_string_interiors(&base));
        }
        self.rust_with_tests_blank_strings
            .as_deref()
            .unwrap_or(self.source)
    }

    fn nickel(&mut self) -> &str {
        self.nickel
            .get_or_insert_with(|| sanitize_nickel_source(self.source))
            .as_str()
    }
}

/// Evaluate all compiled Mneme guard rules against a single `(file_path, source)` pair.
#[must_use]
pub fn evaluate_compiled_mneme_guards(
    pack: &CompiledMnemeGuardPack,
    raw_path: &str,
    source: &str,
) -> Vec<MnemeGuardViolation> {
    let file_path = normalize_rel_path(raw_path);
    if pack.rules.is_empty() || file_path.is_empty() {
        return Vec::new();
    }

    let mut views = LazyViews::new(file_path, source);
    let mut violations = Vec::new();
    let mut seen: BTreeSet<(String, usize, String, String)> = BTreeSet::new();

    for rule in &pack.rules {
        if let Some(ref glob) = rule.scope_glob
            && !matches_scope_glob(file_path, glob)
        {
            continue;
        }
        match rule.kind.as_str() {
            "forbidden_call_pattern" | "octet_tier0_pattern" => {
                eval_pattern_rule(rule, file_path, &mut views, &mut violations, &mut seen);
            }
            "vein_weaker_drift_rule" => {
                eval_weaker_drift_rule(rule, file_path, &mut views, &mut violations, &mut seen);
            }
            "kamacite_contract_tightening" => {
                eval_kamacite_contract_rule(
                    rule,
                    file_path,
                    &mut views,
                    &mut violations,
                    &mut seen,
                );
            }
            "deprecated_classical_crypto" => {
                crate::pqc_guard::eval_deprecated_classical_crypto_rule(
                    rule,
                    file_path,
                    source,
                    &mut violations,
                    &mut seen,
                );
            }
            _ => {}
        }
    }

    violations.sort_by(|left, right| {
        (
            left.file_path.as_str(),
            left.line,
            left.rule_id.as_str(),
            left.rule_blake3.as_str(),
        )
            .cmp(&(
                right.file_path.as_str(),
                right.line,
                right.rule_id.as_str(),
                right.rule_blake3.as_str(),
            ))
    });
    violations
}

fn eval_pattern_rule(
    rule: &CompiledGuardRule,
    file_path: &str,
    views: &mut LazyViews<'_>,
    violations: &mut Vec<MnemeGuardViolation>,
    seen: &mut BTreeSet<(String, usize, String, String)>,
) {
    if rule.kind == "octet_tier0_pattern" && rule.scope_glob.is_none() && !views.is_rs {
        return;
    }
    if rule.match_pattern.is_empty() {
        return;
    }
    let scan_text: &str = if views.is_rs {
        let keep_tests = rule
            .scope_glob
            .as_deref()
            .is_some_and(|glob| glob.contains("test"));
        let blank_strings = !rule.match_pattern.contains('"');
        match (keep_tests, blank_strings) {
            (true, true) => views.rust_with_tests_blank_strings(),
            (true, false) => views.rust_with_tests(),
            (false, true) => views.rust_no_tests_blank_strings(),
            (false, false) => views.rust_no_tests(),
        }
    } else if views.is_ncl {
        views.nickel()
    } else {
        views.source
    };

    for (idx, line) in scan_text.lines().enumerate() {
        if line.contains(rule.match_pattern.as_str()) {
            push_unique_violation(
                violations,
                seen,
                MnemeGuardViolation {
                    rule_id: rule.rule_id.clone(),
                    rule_blake3: rule.rule_blake3.clone(),
                    kind: rule.kind.clone(),
                    severity: normalize_severity(&rule.severity),
                    file_path: file_path.to_owned(),
                    line: idx.saturating_add(1),
                    matched_pattern: rule.match_pattern.clone(),
                    replacement_hint: rule.replacement_hint.clone(),
                    rationale: rule.rationale.clone(),
                },
            );
        }
    }
}

fn eval_weaker_drift_rule(
    rule: &CompiledGuardRule,
    file_path: &str,
    views: &mut LazyViews<'_>,
    violations: &mut Vec<MnemeGuardViolation>,
    seen: &mut BTreeSet<(String, usize, String, String)>,
) {
    if !views.is_rs {
        return;
    }
    let canonical_fn = rule
        .canonical_fn
        .as_deref()
        .unwrap_or(rule.match_pattern.as_str());
    if canonical_fn.is_empty() || rule.required_guard_tokens.is_empty() {
        return;
    }
    let sanitized = views.rust_no_tests();
    for (line_no, body_text) in find_rust_fn_bodies(sanitized, canonical_fn) {
        let missing: Vec<&str> = rule
            .required_guard_tokens
            .iter()
            .map(String::as_str)
            .filter(|token| !token.is_empty() && !body_text.contains(*token))
            .collect();
        if missing.is_empty() {
            continue;
        }
        let missing_joined = missing.join(", ");
        let hint = rule.replacement_hint.clone().or_else(|| {
            Some(format!(
                "Ensure `{canonical_fn}` includes required guard token(s): {missing_joined}"
            ))
        });
        push_unique_violation(
            violations,
            seen,
            MnemeGuardViolation {
                rule_id: rule.rule_id.clone(),
                rule_blake3: rule.rule_blake3.clone(),
                kind: rule.kind.clone(),
                severity: normalize_severity(&rule.severity),
                file_path: file_path.to_owned(),
                line: line_no,
                matched_pattern: format!(
                    "fn {canonical_fn} missing guard token(s): {missing_joined}"
                ),
                replacement_hint: hint,
                rationale: rule.rationale.clone(),
            },
        );
    }
}

fn eval_kamacite_contract_rule(
    rule: &CompiledGuardRule,
    file_path: &str,
    views: &mut LazyViews<'_>,
    violations: &mut Vec<MnemeGuardViolation>,
    seen: &mut BTreeSet<(String, usize, String, String)>,
) {
    if !views.is_ncl {
        return;
    }
    let contract_name = rule
        .contract_name
        .as_deref()
        .unwrap_or(rule.match_pattern.as_str());
    if contract_name.is_empty() {
        return;
    }
    let sanitized = views.nickel();
    for (line_no, block) in find_nickel_contract_blocks(sanitized, contract_name) {
        let failures = evaluate_nickel_contract_constraints(
            contract_name,
            &block,
            rule.min_len,
            rule.max_len,
            rule.required_substring.as_deref(),
        );
        if failures.is_empty() {
            continue;
        }
        let failure_summary = failures.join("; ");
        let hint = rule.replacement_hint.clone().or_else(|| {
            Some(format!(
                "Tighten Nickel contract `{contract_name}`: {failure_summary}"
            ))
        });
        push_unique_violation(
            violations,
            seen,
            MnemeGuardViolation {
                rule_id: rule.rule_id.clone(),
                rule_blake3: rule.rule_blake3.clone(),
                kind: rule.kind.clone(),
                severity: normalize_severity(&rule.severity),
                file_path: file_path.to_owned(),
                line: line_no,
                matched_pattern: failure_summary,
                replacement_hint: hint,
                rationale: rule.rationale.clone(),
            },
        );
    }
}

fn normalize_severity(raw: &str) -> String {
    if raw.trim().eq_ignore_ascii_case("warning") {
        "warning".to_owned()
    } else {
        "error".to_owned()
    }
}

fn normalize_rel_path(raw: &str) -> &str {
    let trimmed = raw.trim();
    trimmed.strip_prefix("./").unwrap_or(trimmed)
}

fn has_ascii_ext(path: &str, ext: &str) -> bool {
    if path.len() < ext.len() {
        return false;
    }
    let split_at = path.len().saturating_sub(ext.len());
    path.get(split_at..)
        .is_some_and(|suffix| suffix.eq_ignore_ascii_case(ext))
}

fn push_unique_violation(
    violations: &mut Vec<MnemeGuardViolation>,
    seen: &mut BTreeSet<(String, usize, String, String)>,
    violation: MnemeGuardViolation,
) {
    let key = (
        violation.file_path.clone(),
        violation.line,
        violation.rule_id.clone(),
        violation.rule_blake3.clone(),
    );
    if seen.insert(key) {
        violations.push(violation);
    }
}

/// Pure, bounded glob matcher supporting `*`, `?`, and `**` path-segment wildcards.
#[must_use]
pub fn matches_scope_glob(path: &str, glob: &str) -> bool {
    let norm_path = normalize_rel_path(path).trim_start_matches('/');
    let norm_glob = normalize_rel_path(glob).trim_start_matches('/');
    if norm_glob.is_empty() {
        return true;
    }
    if !norm_glob.contains('/') {
        let base = norm_path.rsplit('/').next().unwrap_or(norm_path);
        return match_single_segment(base.as_bytes(), norm_glob.as_bytes())
            || match_single_segment(norm_path.as_bytes(), norm_glob.as_bytes());
    }
    let path_segs: Vec<&str> = norm_path.split('/').filter(|seg| !seg.is_empty()).collect();
    let glob_segs: Vec<&str> = norm_glob.split('/').filter(|seg| !seg.is_empty()).collect();
    match_segments(&path_segs, &glob_segs)
}

fn match_segments(path_segs: &[&str], glob_segs: &[&str]) -> bool {
    let (mut pi, mut gi) = (0usize, 0usize);
    let mut star_gi: Option<usize> = None;
    let mut star_pi = 0usize;

    while pi < path_segs.len() {
        let Some(&p_seg) = path_segs.get(pi) else {
            break;
        };
        if let Some(&g_seg) = glob_segs.get(gi) {
            if g_seg == "**" {
                star_gi = Some(gi);
                star_pi = pi;
                gi = gi.saturating_add(1);
                continue;
            }
            if match_single_segment(p_seg.as_bytes(), g_seg.as_bytes()) {
                pi = pi.saturating_add(1);
                gi = gi.saturating_add(1);
                continue;
            }
        }
        if let Some(saved_gi) = star_gi {
            star_pi = star_pi.saturating_add(1);
            pi = star_pi;
            gi = saved_gi.saturating_add(1);
        } else {
            return false;
        }
    }
    while glob_segs.get(gi).is_some_and(|seg| *seg == "**") {
        gi = gi.saturating_add(1);
    }
    gi == glob_segs.len()
}

fn match_single_segment(text: &[u8], pattern: &[u8]) -> bool {
    let (mut ti, mut pi) = (0usize, 0usize);
    let mut star_pi: Option<usize> = None;
    let mut star_ti = 0usize;

    while ti < text.len() {
        let Some(&tb) = text.get(ti) else {
            break;
        };
        if let Some(&pb) = pattern.get(pi) {
            if pb == b'*' {
                star_pi = Some(pi);
                star_ti = ti;
                pi = pi.saturating_add(1);
                continue;
            }
            if pb == b'?' || pb == tb {
                ti = ti.saturating_add(1);
                pi = pi.saturating_add(1);
                continue;
            }
        }
        if let Some(saved_pi) = star_pi {
            star_ti = star_ti.saturating_add(1);
            ti = star_ti;
            pi = saved_pi.saturating_add(1);
        } else {
            return false;
        }
    }
    while pattern.get(pi).is_some_and(|byte| *byte == b'*') {
        pi = pi.saturating_add(1);
    }
    pi == pattern.len()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RustTokenKind {
    Code,
    Comment,
    StringLiteral,
    CharLiteral,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct RustToken {
    kind: RustTokenKind,
    start: usize,
    end: usize,
}

struct RustLexer<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> RustLexer<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn new_from(bytes: &'a [u8], start: usize) -> Self {
        Self {
            bytes,
            pos: start.min(bytes.len()),
        }
    }
}

impl Iterator for RustLexer<'_> {
    type Item = RustToken;

    fn next(&mut self) -> Option<Self::Item> {
        if self.pos >= self.bytes.len() {
            return None;
        }
        if let Some((kind, end)) = scan_rust_non_code(self.bytes, self.pos) {
            let start = self.pos;
            self.pos = end;
            return Some(RustToken { kind, start, end });
        }
        let start = self.pos;
        self.pos = self.pos.saturating_add(1);
        while self.pos < self.bytes.len() && scan_rust_non_code(self.bytes, self.pos).is_none() {
            self.pos = self.pos.saturating_add(1);
        }
        Some(RustToken {
            kind: RustTokenKind::Code,
            start,
            end: self.pos,
        })
    }
}

fn is_rust_ident_boundary(bytes: &[u8], idx: usize) -> bool {
    idx == 0
        || bytes
            .get(idx.saturating_sub(1))
            .is_none_or(|prev| !(prev.is_ascii_alphanumeric() || *prev == b'_' || *prev >= 0x80))
}

fn has_consecutive_bytes(bytes: &[u8], start: usize, target: u8, count: usize) -> bool {
    let end = start.saturating_add(count);
    let Some(slice) = bytes.get(start..end) else {
        return false;
    };
    slice.iter().all(|byte| *byte == target)
}

fn scan_rust_non_code(bytes: &[u8], start: usize) -> Option<(RustTokenKind, usize)> {
    let b = bytes.get(start).copied()?;
    let next = bytes.get(start.saturating_add(1)).copied();
    match b {
        b'/' if next == Some(b'/') => Some((
            RustTokenKind::Comment,
            scan_line_comment_end(bytes, start.saturating_add(2)),
        )),
        b'/' if next == Some(b'*') => Some((
            RustTokenKind::Comment,
            scan_rust_block_comment_end(bytes, start),
        )),
        b'"' => Some((
            RustTokenKind::StringLiteral,
            scan_quoted_string_end(bytes, start),
        )),
        b'\'' => {
            scan_rust_char_literal_end(bytes, start).map(|end| (RustTokenKind::CharLiteral, end))
        }
        b'r' if is_rust_ident_boundary(bytes, start) => {
            scan_rust_raw_string_end(bytes, start.saturating_add(1))
                .map(|end| (RustTokenKind::StringLiteral, end))
        }
        b'b' if is_rust_ident_boundary(bytes, start) => scan_rust_b_prefixed(bytes, start, next),
        b'c' if is_rust_ident_boundary(bytes, start) => scan_rust_c_prefixed(bytes, start, next),
        _ => None,
    }
}

fn scan_rust_b_prefixed(
    bytes: &[u8],
    start: usize,
    next: Option<u8>,
) -> Option<(RustTokenKind, usize)> {
    match next {
        Some(b'"') => Some((
            RustTokenKind::StringLiteral,
            scan_quoted_string_end(bytes, start.saturating_add(1)),
        )),
        Some(b'\'') => scan_rust_char_literal_end(bytes, start.saturating_add(1))
            .map(|end| (RustTokenKind::CharLiteral, end)),
        Some(b'r') => scan_rust_raw_string_end(bytes, start.saturating_add(2))
            .map(|end| (RustTokenKind::StringLiteral, end)),
        _ => None,
    }
}

fn scan_rust_c_prefixed(
    bytes: &[u8],
    start: usize,
    next: Option<u8>,
) -> Option<(RustTokenKind, usize)> {
    match next {
        Some(b'"') => Some((
            RustTokenKind::StringLiteral,
            scan_quoted_string_end(bytes, start.saturating_add(1)),
        )),
        Some(b'r') => scan_rust_raw_string_end(bytes, start.saturating_add(2))
            .map(|end| (RustTokenKind::StringLiteral, end)),
        _ => None,
    }
}

fn scan_line_comment_end(bytes: &[u8], mut pos: usize) -> usize {
    while let Some(&b) = bytes.get(pos) {
        if b == b'\n' {
            break;
        }
        pos = pos.saturating_add(1);
    }
    pos
}

fn scan_rust_block_comment_end(bytes: &[u8], start: usize) -> usize {
    let mut depth = 1usize;
    let mut pos = start.saturating_add(2);
    while pos < bytes.len() && depth > 0 {
        let cur = bytes.get(pos).copied();
        let next = bytes.get(pos.saturating_add(1)).copied();
        if cur == Some(b'/') && next == Some(b'*') {
            depth = depth.saturating_add(1);
            pos = pos.saturating_add(2);
        } else if cur == Some(b'*') && next == Some(b'/') {
            depth = depth.saturating_sub(1);
            pos = pos.saturating_add(2);
        } else {
            pos = pos.saturating_add(1);
        }
    }
    pos
}

fn scan_quoted_string_end(bytes: &[u8], quote_pos: usize) -> usize {
    let mut pos = quote_pos.saturating_add(1);
    while let Some(&b) = bytes.get(pos) {
        if b == b'\\' {
            pos = pos.saturating_add(2).min(bytes.len());
        } else if b == b'"' {
            return pos.saturating_add(1);
        } else {
            pos = pos.saturating_add(1);
        }
    }
    bytes.len()
}

fn scan_rust_raw_string_end(bytes: &[u8], after_r: usize) -> Option<usize> {
    let mut hashes = 0usize;
    let mut pos = after_r;
    while bytes.get(pos).copied() == Some(b'#') {
        hashes = hashes.saturating_add(1);
        pos = pos.saturating_add(1);
    }
    if bytes.get(pos).copied() != Some(b'"') {
        return None;
    }
    pos = pos.saturating_add(1);
    while pos < bytes.len() {
        if bytes.get(pos).copied() == Some(b'"')
            && has_consecutive_bytes(bytes, pos.saturating_add(1), b'#', hashes)
        {
            return Some(pos.saturating_add(1).saturating_add(hashes));
        }
        pos = pos.saturating_add(1);
    }
    Some(bytes.len())
}

fn utf8_char_width(first: u8) -> Option<usize> {
    if first < 0x80 {
        Some(1)
    } else if (0xC2..=0xDF).contains(&first) {
        Some(2)
    } else if (0xE0..=0xEF).contains(&first) {
        Some(3)
    } else if (0xF0..=0xF4).contains(&first) {
        Some(4)
    } else {
        None
    }
}

fn scan_rust_char_literal_end(bytes: &[u8], quote_pos: usize) -> Option<usize> {
    let first = bytes.get(quote_pos.saturating_add(1)).copied()?;
    if first == b'\'' || first == b'\n' || first == b'\r' {
        return None;
    }
    if first == b'\\' {
        let escaped = bytes.get(quote_pos.saturating_add(2)).copied()?;
        if escaped == b'\n' || escaped == b'\r' {
            return None;
        }
        if escaped == b'u' {
            let mut pos = quote_pos.saturating_add(3);
            let limit = quote_pos.saturating_add(32).min(bytes.len());
            while pos < limit {
                let cur = bytes.get(pos).copied()?;
                if cur == b'\'' {
                    return Some(pos.saturating_add(1));
                }
                if cur == b'\n' || cur == b'\r' {
                    return None;
                }
                pos = pos.saturating_add(1);
            }
            return None;
        }
        let close_pos = if escaped == b'x' {
            quote_pos.saturating_add(5)
        } else {
            quote_pos.saturating_add(3)
        };
        return (bytes.get(close_pos).copied() == Some(b'\''))
            .then_some(close_pos.saturating_add(1));
    }
    let width = utf8_char_width(first)?;
    let close_pos = quote_pos.saturating_add(1).saturating_add(width);
    (bytes.get(close_pos).copied() == Some(b'\'')).then_some(close_pos.saturating_add(1))
}

fn push_blanked_preserving_newlines(slice: &[u8], out: &mut Vec<u8>) {
    for &b in slice {
        out.push(if b == b'\n' { b'\n' } else { b' ' });
    }
}

pub(crate) fn sanitize_rust_source(source: &str, strip_cfg_test: bool) -> String {
    let no_comments = strip_rust_comments(source);
    if strip_cfg_test {
        strip_rust_cfg_test_blocks(&no_comments)
    } else {
        no_comments
    }
}

fn strip_rust_comments(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    for token in RustLexer::new(bytes) {
        let Some(slice) = bytes.get(token.start..token.end) else {
            continue;
        };
        if token.kind == RustTokenKind::Comment {
            push_blanked_preserving_newlines(slice, &mut out);
        } else {
            out.extend_from_slice(slice);
        }
    }
    String::from_utf8(out).unwrap_or_else(|_| source.to_owned())
}

pub(crate) fn blank_rust_string_interiors(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    for token in RustLexer::new(bytes) {
        if token.kind == RustTokenKind::StringLiteral {
            blank_rust_string_interior(bytes, token.start, token.end, &mut out);
        } else if let Some(slice) = bytes.get(token.start..token.end) {
            out.extend_from_slice(slice);
        }
    }
    String::from_utf8(out).unwrap_or_else(|_| source.to_owned())
}

fn blank_rust_string_interior(bytes: &[u8], start: usize, end: usize, out: &mut Vec<u8>) {
    let Some(token_slice) = bytes.get(start..end) else {
        return;
    };
    let Some(open_rel) = token_slice.iter().position(|byte| *byte == b'"') else {
        out.extend_from_slice(token_slice);
        return;
    };
    let open_quote = start.saturating_add(open_rel);
    let mut close_idx = end;
    while close_idx > open_quote.saturating_add(1)
        && bytes.get(close_idx.saturating_sub(1)).copied() == Some(b'#')
    {
        close_idx = close_idx.saturating_sub(1);
    }
    let has_close_quote = close_idx > open_quote.saturating_add(1)
        && bytes.get(close_idx.saturating_sub(1)).copied() == Some(b'"');
    let interior_start = open_quote.saturating_add(1);
    let interior_end = if has_close_quote {
        close_idx.saturating_sub(1)
    } else {
        end
    };
    if let Some(prefix) = bytes.get(start..interior_start) {
        out.extend_from_slice(prefix);
    }
    if let Some(interior) = bytes.get(interior_start..interior_end) {
        push_blanked_preserving_newlines(interior, out);
    }
    if let Some(suffix) = bytes.get(interior_end..end) {
        out.extend_from_slice(suffix);
    }
}

fn strip_rust_cfg_test_blocks(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut out = bytes.to_vec();
    let mut skip_until = 0usize;

    for token in RustLexer::new(bytes) {
        if token.kind != RustTokenKind::Code || token.end <= skip_until {
            continue;
        }
        let mut idx = token.start.max(skip_until);
        while idx < token.end {
            if bytes.get(idx).copied() == Some(b'#')
                && let Some(attr_end) = match_cfg_test_attr(bytes, idx)
            {
                let block_end = find_item_end(bytes, attr_end);
                for slot in out.iter_mut().take(block_end).skip(idx) {
                    if *slot != b'\n' {
                        *slot = b' ';
                    }
                }
                skip_until = block_end;
                idx = block_end;
                continue;
            }
            idx = idx.saturating_add(1);
        }
    }
    String::from_utf8(out).unwrap_or_else(|_| source.to_owned())
}

fn match_cfg_test_attr(bytes: &[u8], start: usize) -> Option<usize> {
    if bytes.get(start).copied() != Some(b'#') {
        return None;
    }
    let mut idx = start.saturating_add(1);
    while bytes.get(idx).is_some_and(u8::is_ascii_whitespace) {
        idx = idx.saturating_add(1);
    }
    if bytes.get(idx).copied() != Some(b'[') {
        return None;
    }
    let mut depth = 1usize;
    let mut end = idx.saturating_add(1);
    while end < bytes.len() && depth > 0 {
        match bytes.get(end).copied() {
            Some(b'[') => depth = depth.saturating_add(1),
            Some(b']') => depth = depth.saturating_sub(1),
            _ => {}
        }
        end = end.saturating_add(1);
    }
    if depth != 0 {
        return None;
    }
    let inner = bytes.get(idx.saturating_add(1)..end.saturating_sub(1))?;
    let compact: Vec<u8> = inner
        .iter()
        .copied()
        .filter(|byte| !byte.is_ascii_whitespace())
        .collect();
    (compact == b"cfg(test)").then_some(end)
}

fn find_item_end(bytes: &[u8], start: usize) -> usize {
    let mut brace_depth = 0usize;
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut saw_brace = false;

    for token in RustLexer::new_from(bytes, start) {
        if token.kind != RustTokenKind::Code {
            continue;
        }
        for pos in token.start..token.end {
            match bytes.get(pos).copied() {
                Some(b'{') => {
                    brace_depth = brace_depth.saturating_add(1);
                    saw_brace = true;
                }
                Some(b'}') if saw_brace => {
                    brace_depth = brace_depth.saturating_sub(1);
                    if brace_depth == 0 {
                        return pos.saturating_add(1);
                    }
                }
                Some(b'(') => paren_depth = paren_depth.saturating_add(1),
                Some(b')') => paren_depth = paren_depth.saturating_sub(1),
                Some(b'[') => bracket_depth = bracket_depth.saturating_add(1),
                Some(b']') => bracket_depth = bracket_depth.saturating_sub(1),
                Some(b';') if !saw_brace && paren_depth == 0 && bracket_depth == 0 => {
                    return pos.saturating_add(1);
                }
                _ => {}
            }
        }
    }
    bytes.len()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum NickelTokenKind {
    Code,
    Comment,
    StringLiteral,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct NickelToken {
    kind: NickelTokenKind,
    start: usize,
    end: usize,
}

struct NickelLexer<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> NickelLexer<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }
}

impl Iterator for NickelLexer<'_> {
    type Item = NickelToken;

    fn next(&mut self) -> Option<Self::Item> {
        if self.pos >= self.bytes.len() {
            return None;
        }
        if let Some((kind, end)) = scan_nickel_non_code(self.bytes, self.pos) {
            let start = self.pos;
            self.pos = end;
            return Some(NickelToken { kind, start, end });
        }
        let start = self.pos;
        self.pos = self.pos.saturating_add(1);
        while self.pos < self.bytes.len() && scan_nickel_non_code(self.bytes, self.pos).is_none() {
            self.pos = self.pos.saturating_add(1);
        }
        Some(NickelToken {
            kind: NickelTokenKind::Code,
            start,
            end: self.pos,
        })
    }
}

fn is_nickel_ident_boundary(bytes: &[u8], idx: usize) -> bool {
    idx == 0
        || bytes.get(idx.saturating_sub(1)).is_none_or(|prev| {
            !(prev.is_ascii_alphanumeric() || *prev == b'_' || *prev == b'-' || *prev == b'\'')
        })
}

fn scan_nickel_non_code(bytes: &[u8], start: usize) -> Option<(NickelTokenKind, usize)> {
    let b = bytes.get(start).copied()?;
    match b {
        b'#' => Some((
            NickelTokenKind::Comment,
            scan_line_comment_end(bytes, start.saturating_add(1)),
        )),
        b'"' => Some((
            NickelTokenKind::StringLiteral,
            scan_quoted_string_end(bytes, start),
        )),
        b'm' if is_nickel_ident_boundary(bytes, start) => {
            scan_nickel_multiline_string_end(bytes, start.saturating_add(1))
                .map(|end| (NickelTokenKind::StringLiteral, end))
        }
        _ => None,
    }
}

fn scan_nickel_multiline_string_end(bytes: &[u8], after_m: usize) -> Option<usize> {
    let mut percents = 0usize;
    let mut pos = after_m;
    while bytes.get(pos).copied() == Some(b'%') {
        percents = percents.saturating_add(1);
        pos = pos.saturating_add(1);
    }
    if percents == 0 || bytes.get(pos).copied() != Some(b'"') {
        return None;
    }
    pos = pos.saturating_add(1);
    while pos < bytes.len() {
        if bytes.get(pos).copied() == Some(b'"')
            && has_consecutive_bytes(bytes, pos.saturating_add(1), b'%', percents)
        {
            return Some(pos.saturating_add(1).saturating_add(percents));
        }
        pos = pos.saturating_add(1);
    }
    Some(bytes.len())
}

pub(crate) fn sanitize_nickel_source(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    for token in NickelLexer::new(bytes) {
        let Some(slice) = bytes.get(token.start..token.end) else {
            continue;
        };
        if token.kind == NickelTokenKind::Comment {
            push_blanked_preserving_newlines(slice, &mut out);
        } else {
            out.extend_from_slice(slice);
        }
    }
    String::from_utf8(out).unwrap_or_else(|_| source.to_owned())
}

fn find_rust_fn_bodies<'a>(source: &'a str, canonical_fn: &str) -> Vec<(usize, &'a str)> {
    let bytes = source.as_bytes();
    let needle = canonical_fn.as_bytes();
    let mut results = Vec::new();
    let mut line_no = 1usize;

    for token in RustLexer::new(bytes) {
        if token.kind != RustTokenKind::Code {
            if let Some(slice) = bytes.get(token.start..token.end) {
                let newlines = slice.iter().filter(|byte| **byte == b'\n').count();
                line_no = line_no.saturating_add(newlines);
            }
            continue;
        }
        for idx in token.start..token.end {
            if bytes.get(idx).copied() == Some(b'\n') {
                line_no = line_no.saturating_add(1);
            }
            if let Some(body) = match_rust_fn_at(source, bytes, idx, needle) {
                results.push((line_no, body));
            }
        }
    }
    results
}

fn match_rust_fn_at<'a>(
    source: &'a str,
    bytes: &[u8],
    idx: usize,
    needle: &[u8],
) -> Option<&'a str> {
    let prev_ok = idx == 0
        || bytes
            .get(idx.saturating_sub(1))
            .is_none_or(|prev| !(prev.is_ascii_alphanumeric() || *prev == b'_'));
    if !prev_ok
        || bytes.get(idx..idx.saturating_add(2)) != Some(b"fn")
        || !bytes
            .get(idx.saturating_add(2))
            .is_some_and(u8::is_ascii_whitespace)
    {
        return None;
    }
    let mut cursor = idx.saturating_add(2);
    while bytes.get(cursor).is_some_and(u8::is_ascii_whitespace) {
        cursor = cursor.saturating_add(1);
    }
    let name_end = cursor.saturating_add(needle.len());
    let after_ok = bytes
        .get(name_end)
        .is_none_or(|after| !(after.is_ascii_alphanumeric() || *after == b'_'));
    if bytes.get(cursor..name_end) != Some(needle) || !after_ok {
        return None;
    }
    let end = find_item_end(bytes, name_end);
    let body = source.get(idx..end)?;
    body.contains('{').then_some(body)
}

fn find_nickel_contract_blocks(source: &str, contract_name: &str) -> Vec<(usize, String)> {
    let lines: Vec<&str> = source.lines().collect();
    let mut results = Vec::new();
    let mut idx = 0usize;

    while let Some(&line) = lines.get(idx) {
        if !is_nickel_binding_line(line, contract_name) {
            idx = idx.saturating_add(1);
            continue;
        }
        let (block, next_idx) = collect_nickel_block(&lines, idx, line);
        results.push((idx.saturating_add(1), block));
        idx = next_idx;
    }
    results
}

fn collect_nickel_block(lines: &[&str], idx: usize, first_line: &str) -> (String, usize) {
    let mut block = String::from(first_line);
    let mut paren = count_net_delims(first_line, b'(', b')');
    let mut brace = count_net_delims(first_line, b'{', b'}');
    let mut bracket = count_net_delims(first_line, b'[', b']');
    let start_indent = leading_spaces(first_line);
    let mut scan = idx.saturating_add(1);

    while let Some(&next_line) = lines.get(scan) {
        let trimmed = next_line.trim();
        let balanced = paren <= 0 && brace <= 0 && bracket <= 0;
        if balanced
            && (trimmed.is_empty()
                || trimmed == "in"
                || trimmed.starts_with("in ")
                || trimmed == "}"
                || trimmed == "},"
                || (leading_spaces(next_line) <= start_indent
                    && looks_like_nickel_binding_start(trimmed))
                || block.trim_end().ends_with(','))
        {
            break;
        }
        block.push('\n');
        block.push_str(next_line);
        paren = paren.saturating_add(count_net_delims(next_line, b'(', b')'));
        brace = brace.saturating_add(count_net_delims(next_line, b'{', b'}'));
        bracket = bracket.saturating_add(count_net_delims(next_line, b'[', b']'));
        scan = scan.saturating_add(1);
    }
    (block, scan)
}

fn is_nickel_binding_line(line: &str, name: &str) -> bool {
    let trimmed = line.trim();
    let rest = trimmed
        .strip_prefix("let ")
        .map(str::trim_start)
        .unwrap_or(trimmed);
    let Some(after_name) = rest.strip_prefix(name) else {
        return false;
    };
    if after_name
        .as_bytes()
        .first()
        .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
    {
        return false;
    }
    let after_ws = after_name.trim_start();
    after_ws.starts_with('=') || after_ws.starts_with('|')
}

fn looks_like_nickel_binding_start(trimmed: &str) -> bool {
    if trimmed.starts_with("let ") {
        return true;
    }
    let bytes = trimmed.as_bytes();
    let mut pos = 0usize;
    while bytes
        .get(pos)
        .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'-')
    {
        pos = pos.saturating_add(1);
    }
    if pos == 0 {
        return false;
    }
    let rest = trimmed.get(pos..).unwrap_or("").trim_start();
    rest.starts_with('=') || rest.starts_with('|')
}

fn leading_spaces(line: &str) -> usize {
    line.bytes()
        .take_while(|b| *b == b' ' || *b == b'\t')
        .count()
}

fn count_net_delims(line: &str, open: u8, close: u8) -> isize {
    let bytes = line.as_bytes();
    let mut net = 0isize;
    for token in NickelLexer::new(bytes) {
        if token.kind != NickelTokenKind::Code {
            continue;
        }
        if let Some(slice) = bytes.get(token.start..token.end) {
            for &b in slice {
                if b == open {
                    net = net.saturating_add(1);
                } else if b == close {
                    net = net.saturating_sub(1);
                }
            }
        }
    }
    net
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BoundOp {
    Eq,
    Ge,
    Gt,
    Le,
    Lt,
}

fn evaluate_nickel_contract_constraints(
    contract_name: &str,
    block: &str,
    min_len: Option<usize>,
    max_len: Option<usize>,
    required_substring: Option<&str>,
) -> Vec<String> {
    let mut failures = Vec::new();
    if let Some(sub) = required_substring
        && !sub.is_empty()
        && !block.contains(sub)
    {
        failures.push(format!(
            "contract `{contract_name}` missing required substring `{sub}`"
        ));
    }

    let bounds = extract_numeric_comparisons(block);
    if let Some(min) = min_len {
        let has_valid_min = bounds.iter().any(|(op, val)| match op {
            BoundOp::Eq | BoundOp::Ge => *val >= min,
            BoundOp::Gt => val.saturating_add(1) >= min,
            BoundOp::Le | BoundOp::Lt => false,
        });
        let has_weaker_eq = bounds
            .iter()
            .any(|(op, val)| matches!(op, BoundOp::Eq) && *val < min);
        if !has_valid_min || has_weaker_eq {
            failures.push(format!(
                "contract `{contract_name}` does not enforce min_len >= {min}"
            ));
        }
    }
    if let Some(max) = max_len {
        let has_valid_max = bounds.iter().any(|(op, val)| match op {
            BoundOp::Eq | BoundOp::Le => *val <= max,
            BoundOp::Lt => val.saturating_sub(1) <= max,
            BoundOp::Ge | BoundOp::Gt => false,
        });
        let has_weaker_eq = bounds
            .iter()
            .any(|(op, val)| matches!(op, BoundOp::Eq) && *val > max);
        if !has_valid_max || has_weaker_eq {
            failures.push(format!(
                "contract `{contract_name}` does not enforce max_len <= {max}"
            ));
        }
    }
    failures
}

fn extract_numeric_comparisons(text: &str) -> Vec<(BoundOp, usize)> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();

    for token in NickelLexer::new(bytes) {
        if token.kind != NickelTokenKind::Code {
            continue;
        }
        let mut idx = token.start;
        while idx < token.end {
            let Some(&b) = bytes.get(idx) else {
                break;
            };
            let (op, step) = match_bound_op(bytes, idx, b);
            if let Some(bound_op) = op {
                let mut cursor = idx.saturating_add(step);
                while cursor < token.end && bytes.get(cursor).is_some_and(u8::is_ascii_whitespace) {
                    cursor = cursor.saturating_add(1);
                }
                let num_start = cursor;
                while cursor < token.end && bytes.get(cursor).is_some_and(u8::is_ascii_digit) {
                    cursor = cursor.saturating_add(1);
                }
                if cursor > num_start
                    && let Some(num_str) = text.get(num_start..cursor)
                    && let Ok(val) = num_str.parse::<usize>()
                {
                    out.push((bound_op, val));
                    idx = cursor;
                    continue;
                }
            }
            idx = idx.saturating_add(step);
        }
    }
    out
}

fn match_bound_op(bytes: &[u8], idx: usize, b: u8) -> (Option<BoundOp>, usize) {
    let next = bytes.get(idx.saturating_add(1)).copied();
    match (b, next) {
        (b'=', Some(b'=')) => (Some(BoundOp::Eq), 2),
        (b'>', Some(b'=')) => (Some(BoundOp::Ge), 2),
        (b'<', Some(b'=')) => (Some(BoundOp::Le), 2),
        (b'>', _) if idx > 0 && bytes.get(idx.saturating_sub(1)).copied() == Some(b'=') => {
            (None, 1)
        }
        (b'>', _) => (Some(BoundOp::Gt), 1),
        (b'<', _) => (Some(BoundOp::Lt), 1),
        _ => (None, 1),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_real_mneme_compiled_guards_v1_schema_and_rejects_wrong_schema() {
        let json = r#"{
            "schema": "mneme-compiled-guards.v1",
            "compiled_blake3": "cfd096a6cca94334c074ec2042f9ba930b4bda3c2fd01d95755c4f4025a04135",
            "source_playbook_entries": 1,
            "rules": [
                {
                    "rule_id": "legacy.semantic_drift.blake3_hex",
                    "rule_blake3": "9685af884bd6daa7f4067875ce4f21d0fa19dac4a915bee6227af748e2788736",
                    "kind": "forbidden_call_pattern",
                    "match_pattern": "blake3_hex: String",
                    "scope_glob": "crates/noble-lower/src/aarch64_lower.rs",
                    "replacement_hint": "blake3_hex: Blake3Hex",
                    "severity": "warning",
                    "rationale": "Avoid raw String on domain boundary"
                }
            ]
        }"#;
        let pack = parse_mneme_compiled_guards_json(json).expect("valid pack");
        assert_eq!(pack.rules.len(), 1);
        assert_eq!(pack.rules[0].severity, "warning");

        let bad_schema = r#"{"schema": "mneme-compiled-guards.v99", "rules": []}"#;
        let err = parse_mneme_compiled_guards_json(bad_schema).expect_err("wrong schema must fail");
        assert!(err.contains("mneme-compiled-guards.v1"), "got: {err}");
    }

    #[test]
    fn evaluates_forbidden_pattern_respecting_scope_comments_and_cfg_test() {
        let pack = parse_mneme_compiled_guards_json(
            r#"{
                "schema": "mneme-compiled-guards.v1",
                "rules": [
                    {
                        "rule_id": "ban.raw_command",
                        "rule_blake3": "aaaa",
                        "kind": "forbidden_call_pattern",
                        "match_pattern": "Command::new(\"sh\")",
                        "scope_glob": "crates/**/src/*.rs",
                        "replacement_hint": "Use typed SafeExecutable",
                        "severity": "error",
                        "rationale": "Prevent shell injection"
                    }
                ]
            }"#,
        )
        .expect("parse pack");

        let src = "\
// Command::new(\"sh\") in comment must be ignored
pub fn ok() {
    let _ = Command::new(\"sh\");
}

#[cfg(test)]
mod tests {
    #[test]
    fn t() {
        let _ = Command::new(\"sh\");
    }
}
";
        let hits = evaluate_compiled_mneme_guards(&pack, "crates/demo/src/lib.rs", src);
        assert_eq!(
            hits.len(),
            1,
            "expected only non-comment non-test hit: {hits:?}"
        );
        assert_eq!(hits[0].line, 3);
        assert!(hits[0].is_error());
        assert_eq!(
            hits[0].replacement_hint.as_deref(),
            Some("Use typed SafeExecutable")
        );

        let outside_scope = evaluate_compiled_mneme_guards(&pack, "tools/script.rs", src);
        assert!(outside_scope.is_empty(), "outside scope_glob must not fire");
    }

    #[test]
    fn evaluates_vein_weaker_drift_and_kamacite_contract_rules() {
        let pack = parse_mneme_compiled_guards_json(
            r#"{
                "schema": "mneme-compiled-guards.v1",
                "rules": [
                    {
                        "rule_id": "drift.blake3_lower",
                        "rule_blake3": "bbbb",
                        "kind": "vein_weaker_drift_rule",
                        "canonical_fn": "is_blake3_hex",
                        "required_guard_tokens": ["64", "is_ascii_lowercase"],
                        "severity": "error",
                        "rationale": "Require lowercase 64-hex"
                    },
                    {
                        "rule_id": "ncl.blake3_len",
                        "rule_blake3": "cccc",
                        "kind": "kamacite_contract_tightening",
                        "contract_name": "Blake3Hex",
                        "min_len": 64,
                        "max_len": 64,
                        "required_substring": "is_match",
                        "severity": "error",
                        "rationale": "Tighten Blake3Hex Nickel contract"
                    }
                ]
            }"#,
        )
        .expect("parse pack");

        let bad_rs = "pub fn is_blake3_hex(s: &str) -> bool { s.len() == 64 }\n";
        let rs_hits = evaluate_compiled_mneme_guards(&pack, "src/id.rs", bad_rs);
        assert_eq!(rs_hits.len(), 1, "{rs_hits:?}");
        assert!(rs_hits[0].matched_pattern.contains("is_ascii_lowercase"));

        let good_rs = "pub fn is_blake3_hex(s: &str) -> bool { s.len() == 64 && s.bytes().all(|b| b.is_ascii_lowercase()) }\n";
        assert!(evaluate_compiled_mneme_guards(&pack, "src/id.rs", good_rs).is_empty());

        let bad_ncl =
            "let Blake3Hex = fun label value => std.string.length value >= 8 in\nBlake3Hex\n";
        let ncl_hits = evaluate_compiled_mneme_guards(&pack, "contracts/id.ncl", bad_ncl);
        assert_eq!(ncl_hits.len(), 1, "{ncl_hits:?}");
        assert!(ncl_hits[0].matched_pattern.contains("min_len >= 64"));
    }

    #[test]
    fn matches_scope_glob_wildcards() {
        assert!(matches_scope_glob(
            "crates/a/b/src/lib.rs",
            "crates/**/src/*.rs"
        ));
        assert!(matches_scope_glob("./src/lib.rs", "**/*.rs"));
        assert!(matches_scope_glob("src/lib.rs", "*.rs"));
        assert!(!matches_scope_glob("src/lib.ncl", "**/*.rs"));
    }

    #[test]
    fn rust_lexer_handles_char_literals_lifetimes_and_cfg_test_boundaries() {
        let pack = parse_mneme_compiled_guards_json(
            r#"{
                "schema": "mneme-compiled-guards.v1",
                "rules": [
                    {
                        "rule_id": "ban.unwrap",
                        "rule_blake3": "u001",
                        "kind": "octet_tier0_pattern",
                        "match_pattern": ".unwrap()",
                        "severity": "error",
                        "rationale": "Avoid panicking unwrap in production code"
                    }
                ]
            }"#,
        )
        .expect("parse pack");

        let src = r#"pub fn parse<'a>(input: &'a str) -> &'static str {
    let q: u8 = b'"';
    let open: char = '{';
    let close: char = '}';
    let esc_q: char = '\'';
    let uni: char = '\u{1F600}';
    let _ = (q, open, close, esc_q, uni, input);
    "ok"
}

#[cfg(test)]
mod tests {
    #[test]
    fn uses_braces_and_unwrap_in_test() {
        let brace = '}';
        let open = '{';
        let quote = b'"';
        let _ = (brace, open, quote);
        let _ = Some(1).unwrap();
    }
}
"#;
        let hits = evaluate_compiled_mneme_guards(&pack, "src/parser.rs", src);
        assert!(
            hits.is_empty(),
            "char literals/lifetimes before and inside #[cfg(test)] must not desync stripping: {hits:?}"
        );
    }

    #[test]
    fn rust_lexer_handles_raw_strings_trailing_backslash_and_nested_block_comments() {
        let pack = parse_mneme_compiled_guards_json(
            r#"{
                "schema": "mneme-compiled-guards.v1",
                "rules": [
                    {
                        "rule_id": "ban.unwrap",
                        "rule_blake3": "u002",
                        "kind": "octet_tier0_pattern",
                        "match_pattern": ".unwrap()",
                        "severity": "error",
                        "rationale": "No unwrap"
                    }
                ]
            }"#,
        )
        .expect("parse pack");

        let src = concat!(
            "pub fn paths() {\n",
            "    let a = r#\"foo \"bar\" // baz .unwrap()\"#;\n",
            "    let b = r\"C:\\\"; // .unwrap() in trailing line comment\n",
            "    let c = br#\"bytes \"x\" .unwrap()\"#;\n",
            "    let d = cr#\"cstr \"y\" .unwrap()\"#;\n",
            "    /* outer /* nested .unwrap() */ still comment .unwrap() */\n",
            "    let _ = (a, b, c, d);\n",
            "    let live = Some(42).unwrap();\n",
            "    let _ = live;\n",
            "}\n",
            "#[cfg(test)]\n",
            "mod tests {\n",
            "    fn t() { let _ = r\"C:\\\"; let _ = Some(1).unwrap(); }\n",
            "}\n",
        );

        // Verify comment stripping preserved raw string contents verbatim.
        let no_comments = strip_rust_comments(src);
        assert!(
            no_comments.contains("r#\"foo \"bar\" // baz .unwrap()\"#"),
            "raw string interior must not be corrupted by comment stripper:\n{no_comments}"
        );
        assert!(
            !no_comments.contains("trailing line comment"),
            "comment after r\"C:\\\" must be stripped:\n{no_comments}"
        );
        assert!(
            !no_comments.contains("still comment"),
            "nested block comment must be stripped completely:\n{no_comments}"
        );

        let hits = evaluate_compiled_mneme_guards(&pack, "src/paths.rs", src);
        assert_eq!(
            hits.len(),
            1,
            "only the live production .unwrap() on line 8 should fire: {hits:?}"
        );
        assert_eq!(hits[0].line, 8);
    }

    #[test]
    fn pattern_rule_skips_log_string_interiors_without_false_positives() {
        let pack = parse_mneme_compiled_guards_json(
            r#"{
                "schema": "mneme-compiled-guards.v1",
                "rules": [
                    {
                        "rule_id": "ban.unwrap",
                        "rule_blake3": "u003",
                        "kind": "octet_tier0_pattern",
                        "match_pattern": ".unwrap()",
                        "severity": "error",
                        "rationale": "No unwrap"
                    }
                ]
            }"#,
        )
        .expect("parse pack");

        let src = "\
pub fn warn_user() {
    eprintln!(\"do not call .unwrap()\");
    let raw_msg = r#\"never write foo.unwrap() in core\"#;
    let _ = raw_msg;
}
";
        let hits = evaluate_compiled_mneme_guards(&pack, "src/log.rs", src);
        assert!(
            hits.is_empty(),
            "string literals mentioning .unwrap() must not false-positive: {hits:?}"
        );

        let with_live = format!("{src}pub fn bad() {{ let _ = Some(1).unwrap(); }}\n");
        let live_hits = evaluate_compiled_mneme_guards(&pack, "src/log.rs", &with_live);
        assert_eq!(live_hits.len(), 1, "{live_hits:?}");
        assert_eq!(live_hits[0].line, 6);
    }

    #[test]
    fn rust_fn_body_finder_survives_char_and_raw_string_literals() {
        let pack = parse_mneme_compiled_guards_json(
            r#"{
                "schema": "mneme-compiled-guards.v1",
                "rules": [
                    {
                        "rule_id": "drift.blake3",
                        "rule_blake3": "d001",
                        "kind": "vein_weaker_drift_rule",
                        "canonical_fn": "is_blake3_hex",
                        "required_guard_tokens": ["64", "is_ascii_lowercase"],
                        "severity": "error",
                        "rationale": "Require lowercase 64-hex"
                    }
                ]
            }"#,
        )
        .expect("parse pack");

        let src = concat!(
            "pub const Q: u8 = b'\"';\n",
            "pub const DOC: &str = r#\"fn is_blake3_hex(s: &str) -> bool { true }\"#;\n",
            "pub fn is_blake3_hex<'a>(s: &'a str) -> bool {\n",
            "    let _ = ('{', '}', b'\"');\n",
            "    s.len() == 64\n",
            "}\n",
        );
        let hits = evaluate_compiled_mneme_guards(&pack, "src/digest.rs", src);
        assert_eq!(
            hits.len(),
            1,
            "should find real fn on line 3 only: {hits:?}"
        );
        assert_eq!(hits[0].line, 3);
    }

    #[test]
    fn sanitize_nickel_source_preserves_multiline_strings_and_strips_real_comments() {
        let ncl = concat!(
            "let script = m%\"\n",
            "# not a comment\n",
            "\"quoted\"\n",
            "\"% in\n",
            "# real comment with bad_fn()\n",
            "let script2 = m%%\"\n",
            "inner \"% still inside\n",
            "# also not a comment\n",
            "\"%% in\n",
            "let live = bad_fn() # trailing real comment\n",
            "in live\n",
        );

        let sanitized = sanitize_nickel_source(ncl);
        assert!(
            sanitized.contains("# not a comment"),
            "hash inside m%\"...\"% must be preserved:\n{sanitized}"
        );
        assert!(
            sanitized.contains("\"quoted\""),
            "embedded quotes inside m%\"...\"% must be preserved:\n{sanitized}"
        );
        assert!(
            sanitized.contains("# also not a comment"),
            "hash inside m%%\"...\"%% must be preserved:\n{sanitized}"
        );
        assert!(
            !sanitized.contains("real comment with bad_fn()"),
            "real comment after m%\"...\"% must be stripped:\n{sanitized}"
        );
        assert!(
            !sanitized.contains("trailing real comment"),
            "trailing real comment after m%%\"...\"%% must be stripped:\n{sanitized}"
        );

        let pack = parse_mneme_compiled_guards_json(
            r#"{
                "schema": "mneme-compiled-guards.v1",
                "rules": [
                    {
                        "rule_id": "ban.bad_fn",
                        "rule_blake3": "n001",
                        "kind": "forbidden_call_pattern",
                        "match_pattern": "bad_fn()",
                        "scope_glob": "**/*.ncl",
                        "severity": "error",
                        "rationale": "Disallow bad_fn in Nickel"
                    }
                ]
            }"#,
        )
        .expect("parse pack");
        let hits = evaluate_compiled_mneme_guards(&pack, "workflows/demo.ncl", ncl);
        assert_eq!(
            hits.len(),
            1,
            "only live bad_fn() on line 10 should fire (comment on line 5 stripped): {hits:?}"
        );
        assert_eq!(hits[0].line, 10);
    }
}
