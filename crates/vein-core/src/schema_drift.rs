//! Pure, zero-I/O cross-language schema and contract drift detector.
//!
//! Extracts language-neutral record/object schemas from Rust (`struct`), Nickel
//! (record contracts), TypeScript (`interface` / object `type` aliases), and Lean
//! (`structure`), normalizes field and schema names across naming conventions
//! (`snake_case`, `camelCase`, `kebab-case`, `PascalCase`), and reports cross-language
//! alignment or field/type/optionality drift against a deterministic canonical reference.

use std::collections::{BTreeMap, BTreeSet};

use syn::visit::Visit;

use crate::lang::SourceLanguage;
use crate::scope::has_test_attr;

// ---------------------------------------------------------------------------
// Public IR & Report Types
// ---------------------------------------------------------------------------

/// Language-neutral canonical type for a schema field.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CanonicalFieldType {
    String,
    Bool,
    Int,
    Float,
    /// Generic numeric type (Nickel `Number`, TypeScript `number`), compatible
    /// with both `Int` and `Float`.
    Number,
    Array(Box<CanonicalFieldType>),
    Option(Box<CanonicalFieldType>),
    Map(Box<CanonicalFieldType>),
    Record,
    /// Normalized PascalCase name for a nested schema reference.
    Named(String),
    Any,
}

/// One extracted field within a schema.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct SchemaField {
    pub raw_name: String,
    pub canonical_name: String,
    pub field_type: CanonicalFieldType,
    pub optional: bool,
}

/// Whether a schema describes a record/struct (`Record`) or a sum-type/ADT (`Enum`).
#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    serde::Serialize,
    serde::Deserialize,
)]
#[serde(rename_all = "kebab-case")]
pub enum SchemaKind {
    #[default]
    Record,
    Enum,
    /// Cross-language Verus `spec fn` <-> Lean `def`/`abbrev` specification signature.
    SpecFn,
}

/// One extracted record/object or sum-type/enum schema from a single source file.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct ExtractedSchema {
    #[serde(default)]
    pub kind: SchemaKind,
    pub name: String,
    pub canonical_name: String,
    pub language: SourceLanguage,
    pub repo: String,
    pub path: String,
    pub line: usize,
    pub fields: BTreeMap<String, SchemaField>,
}

/// Configuration for cross-language schema drift detection.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SchemaDriftConfig {
    /// Minimum number of fields required for a schema to be included.
    pub min_fields: usize,
    /// When `true`, only report groups present in at least 2 distinct languages.
    pub require_multi_language: bool,
}

impl Default for SchemaDriftConfig {
    fn default() -> Self {
        Self {
            min_fields: 2,
            require_multi_language: true,
        }
    }
}

/// Type or optionality mismatch for a field present in both canonical and variant schemas.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct FieldMismatch {
    pub field: String,
    pub expected_type: CanonicalFieldType,
    pub actual_type: CanonicalFieldType,
    pub expected_optional: bool,
    pub actual_optional: bool,
}

/// Location and name of the canonical reference schema for a drift group.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct SchemaSiteRef {
    pub language: SourceLanguage,
    pub repo: String,
    pub path: String,
    pub line: usize,
    pub name: String,
}

/// Drift of one non-canonical schema variant relative to the group's canonical reference.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct SchemaVariantDrift {
    pub language: SourceLanguage,
    pub repo: String,
    pub path: String,
    pub line: usize,
    pub missing_fields: Vec<String>,
    pub extra_fields: Vec<String>,
    pub type_mismatches: Vec<FieldMismatch>,
}

impl SchemaVariantDrift {
    fn drift_count(&self) -> usize {
        self.missing_fields.len() + self.extra_fields.len() + self.type_mismatches.len()
    }
}

/// Whether all variants of a schema group match the canonical reference.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
#[serde(rename_all = "kebab-case")]
pub enum SchemaAlignment {
    Aligned,
    Drifted,
}

/// One grouped schema compared across languages/sites.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SchemaDriftGroup {
    #[serde(default)]
    pub kind: SchemaKind,
    pub schema_name: String,
    pub alignment: SchemaAlignment,
    pub languages: Vec<SourceLanguage>,
    pub canonical_source: SchemaSiteRef,
    pub variants: Vec<SchemaVariantDrift>,
}

/// Complete cross-language schema drift report.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SchemaDriftReport {
    pub schemas_extracted: usize,
    pub cross_language_groups: usize,
    pub aligned_groups: usize,
    pub drifted_groups: usize,
    pub groups: Vec<SchemaDriftGroup>,
}

// ---------------------------------------------------------------------------
// Public Entry Points
// ---------------------------------------------------------------------------

/// Normalize a field identifier across `snake_case`, `camelCase`, `kebab-case`,
/// and `PascalCase` into canonical lowercase `snake_case`.
pub fn canonical_field_name(raw: &str) -> String {
    to_canonical_snake_case(raw)
}

/// Normalize a schema or nested type name into canonical lowercase `snake_case`
/// for cross-language grouping and compatibility matching.
pub fn canonical_schema_name(raw: &str) -> String {
    to_canonical_snake_case(raw)
}

/// Check whether `actual` is structurally compatible with `expected` across languages.
///
/// `Number` matches `Int`, `Float`, and `Number`; `Any` matches any type;
/// `Named(a)` matches `Named(b)` when their canonical names match.
pub fn types_compatible(expected: &CanonicalFieldType, actual: &CanonicalFieldType) -> bool {
    match (expected, actual) {
        (_, CanonicalFieldType::Any) | (CanonicalFieldType::Any, _) => true,
        (
            CanonicalFieldType::Number,
            CanonicalFieldType::Int | CanonicalFieldType::Float | CanonicalFieldType::Number,
        )
        | (CanonicalFieldType::Int | CanonicalFieldType::Float, CanonicalFieldType::Number) => true,
        (CanonicalFieldType::String, CanonicalFieldType::String)
        | (CanonicalFieldType::Bool, CanonicalFieldType::Bool)
        | (CanonicalFieldType::Int, CanonicalFieldType::Int)
        | (CanonicalFieldType::Float, CanonicalFieldType::Float)
        | (CanonicalFieldType::Record, CanonicalFieldType::Record) => true,
        (CanonicalFieldType::Array(a), CanonicalFieldType::Array(b))
        | (CanonicalFieldType::Option(a), CanonicalFieldType::Option(b))
        | (CanonicalFieldType::Map(a), CanonicalFieldType::Map(b)) => types_compatible(a, b),
        (CanonicalFieldType::Named(a), CanonicalFieldType::Named(b)) => {
            canonical_schema_name(a) == canonical_schema_name(b)
        }
        _ => false,
    }
}

/// Extract record/object schemas from a single source file.
///
/// Test files (detected via [`SourceLanguage::is_test_path`]) and Rust
/// `#[cfg(test)]` items are skipped.
pub fn extract_schemas(
    language: SourceLanguage,
    repo: &str,
    path: &str,
    source: &str,
) -> Vec<ExtractedSchema> {
    if language.is_test_path(path) {
        return Vec::new();
    }
    match language {
        SourceLanguage::Rust => extract_rust_schemas(repo, path, source),
        SourceLanguage::Nickel => extract_nickel_schemas(repo, path, source),
        SourceLanguage::TypeScript => extract_typescript_schemas(repo, path, source),
        SourceLanguage::Lean => extract_lean_schemas(repo, path, source),
        SourceLanguage::Nssa => extract_nssa_schemas(repo, path, source),
        SourceLanguage::C => extract_c_schemas(repo, path, source),
        SourceLanguage::Go => extract_go_schemas(repo, path, source),
        SourceLanguage::Python => extract_python_schemas(repo, path, source),
        SourceLanguage::Nix => Vec::new(),
    }
}

/// Detect cross-language schema drift across a set of `(language, repo, path, source)` tuples.
///
/// The result is deterministic and independent of input slice order.
pub fn detect_cross_language_schema_drift(
    sources: &[(SourceLanguage, String, String, String)],
    config: &SchemaDriftConfig,
) -> SchemaDriftReport {
    let mut extracted: Vec<ExtractedSchema> = Vec::new();
    for (lang, repo, path, source) in sources {
        for schema in extract_schemas(*lang, repo, path, source) {
            if schema.fields.len() >= config.min_fields {
                extracted.push(schema);
            }
        }
    }
    // Only include Lean `SpecFn` schemas when at least one Verus `spec fn` exists in the
    // scanned corpus so non-Verus Rust <-> Lean repos keep exact struct/enum counts.
    let has_verus_spec_fn = extracted
        .iter()
        .any(|s| s.kind == SchemaKind::SpecFn && s.language == SourceLanguage::Rust);
    if !has_verus_spec_fn {
        extracted.retain(|s| s.kind != SchemaKind::SpecFn);
    }

    // Sort deterministically before grouping so output is completely order-independent.
    extracted.sort_by(|a, b| {
        a.canonical_name
            .cmp(&b.canonical_name)
            .then_with(|| {
                canonical_lang_priority(a.language).cmp(&canonical_lang_priority(b.language))
            })
            .then_with(|| a.language.cmp(&b.language))
            .then_with(|| a.repo.cmp(&b.repo))
            .then_with(|| a.path.cmp(&b.path))
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.name.cmp(&b.name))
    });

    let schemas_extracted = extracted.len();
    let mut by_name: BTreeMap<(SchemaKind, String), Vec<ExtractedSchema>> = BTreeMap::new();
    for schema in extracted {
        by_name
            .entry((schema.kind, schema.canonical_name.clone()))
            .or_default()
            .push(schema);
    }

    let mut groups: Vec<(usize, SchemaDriftGroup)> = Vec::new();
    for ((kind, _canonical_name), mut members) in by_name {
        let distinct_langs: BTreeSet<SourceLanguage> = members.iter().map(|m| m.language).collect();
        if config.require_multi_language {
            if distinct_langs.len() < 2 {
                continue;
            }
        } else if members.len() < 2 {
            continue;
        }

        // Canonical selection: Nickel > Rust > other languages, then lexicographical site order.
        members.sort_by(|a, b| {
            canonical_lang_priority(a.language)
                .cmp(&canonical_lang_priority(b.language))
                .then_with(|| a.repo.cmp(&b.repo))
                .then_with(|| a.path.cmp(&b.path))
                .then_with(|| a.line.cmp(&b.line))
                .then_with(|| a.name.cmp(&b.name))
        });

        let mut iter = members.into_iter();
        let Some(canonical) = iter.next() else {
            continue;
        };
        let mut rest: Vec<ExtractedSchema> = iter.collect();
        rest.sort_by(|a, b| {
            a.language
                .cmp(&b.language)
                .then_with(|| a.repo.cmp(&b.repo))
                .then_with(|| a.path.cmp(&b.path))
                .then_with(|| a.line.cmp(&b.line))
                .then_with(|| a.name.cmp(&b.name))
        });

        let mut variants: Vec<SchemaVariantDrift> = Vec::with_capacity(rest.len());
        let mut total_drift = 0usize;
        for variant in &rest {
            let drift = compare_variant(&canonical, variant);
            total_drift += drift.drift_count();
            variants.push(drift);
        }

        let alignment = if total_drift == 0 {
            SchemaAlignment::Aligned
        } else {
            SchemaAlignment::Drifted
        };

        let group = SchemaDriftGroup {
            kind,
            schema_name: canonical.name.clone(),
            alignment,
            languages: distinct_langs.into_iter().collect(),
            canonical_source: SchemaSiteRef {
                language: canonical.language,
                repo: canonical.repo,
                path: canonical.path,
                line: canonical.line,
                name: canonical.name,
            },
            variants,
        };
        groups.push((total_drift, group));
    }

    // Sort drifted groups first (by total drift descending, then schema_name ascending),
    // then aligned groups (by schema_name ascending).
    groups.sort_by(|(drift_a, ga), (drift_b, gb)| {
        let is_drifted_a = ga.alignment == SchemaAlignment::Drifted;
        let is_drifted_b = gb.alignment == SchemaAlignment::Drifted;
        is_drifted_b
            .cmp(&is_drifted_a)
            .then_with(|| drift_b.cmp(drift_a))
            .then_with(|| ga.schema_name.cmp(&gb.schema_name))
            .then_with(|| ga.canonical_source.cmp(&gb.canonical_source))
    });

    let groups: Vec<SchemaDriftGroup> = groups.into_iter().map(|(_, g)| g).collect();
    let cross_language_groups = groups.len();
    let drifted_groups = groups
        .iter()
        .filter(|g| g.alignment == SchemaAlignment::Drifted)
        .count();
    let aligned_groups = cross_language_groups.saturating_sub(drifted_groups);

    SchemaDriftReport {
        schemas_extracted,
        cross_language_groups,
        aligned_groups,
        drifted_groups,
        groups,
    }
}

fn canonical_lang_priority(lang: SourceLanguage) -> u8 {
    match lang {
        SourceLanguage::Nickel => 0,
        SourceLanguage::Rust => 1,
        SourceLanguage::Nssa => 2,
        SourceLanguage::C => 3,
        SourceLanguage::TypeScript => 4,
        SourceLanguage::Go => 5,
        SourceLanguage::Lean => 6,
        SourceLanguage::Python => 7,
        SourceLanguage::Nix => 8,
    }
}

fn compare_variant(canonical: &ExtractedSchema, variant: &ExtractedSchema) -> SchemaVariantDrift {
    let mut missing_fields = Vec::new();
    let mut extra_fields = Vec::new();
    let mut type_mismatches = Vec::new();

    for (key, expected) in &canonical.fields {
        match variant.fields.get(key) {
            None => missing_fields.push(key.clone()),
            Some(actual) => {
                if !types_compatible(&expected.field_type, &actual.field_type)
                    || expected.optional != actual.optional
                {
                    type_mismatches.push(FieldMismatch {
                        field: key.clone(),
                        expected_type: expected.field_type.clone(),
                        actual_type: actual.field_type.clone(),
                        expected_optional: expected.optional,
                        actual_optional: actual.optional,
                    });
                }
            }
        }
    }

    for key in variant.fields.keys() {
        if !canonical.fields.contains_key(key) {
            extra_fields.push(key.clone());
        }
    }

    SchemaVariantDrift {
        language: variant.language,
        repo: variant.repo.clone(),
        path: variant.path.clone(),
        line: variant.line,
        missing_fields,
        extra_fields,
        type_mismatches,
    }
}

// ---------------------------------------------------------------------------
// Identifier Normalization Helpers
// ---------------------------------------------------------------------------

fn to_canonical_snake_case(raw: &str) -> String {
    let trimmed = raw.trim().strip_prefix("r#").unwrap_or(raw.trim());
    let chars: Vec<char> = trimmed.chars().collect();
    let mut out = String::with_capacity(trimmed.len() + 4);
    for (idx, &c) in chars.iter().enumerate() {
        if c == '_' || c == '-' || c.is_whitespace() || c == '.' {
            if !out.is_empty() && !out.ends_with('_') {
                out.push('_');
            }
            continue;
        }
        if c.is_uppercase() {
            let prev = idx.checked_sub(1).and_then(|i| chars.get(i).copied());
            let next = chars.get(idx + 1).copied();
            let boundary = match prev {
                Some(p) if p.is_lowercase() || p.is_ascii_digit() => true,
                Some(p) if p.is_uppercase() => next.is_some_and(char::is_lowercase),
                _ => false,
            };
            if boundary && !out.is_empty() && !out.ends_with('_') {
                out.push('_');
            }
            out.push(c.to_ascii_lowercase());
        } else {
            out.push(c.to_ascii_lowercase());
        }
    }
    while out.ends_with('_') {
        out.pop();
    }
    out
}

fn to_pascal_case(raw: &str) -> String {
    let snake = to_canonical_snake_case(raw);
    let mut out = String::with_capacity(snake.len());
    for part in snake.split('_').filter(|p| !p.is_empty()) {
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            out.extend(chars);
        }
    }
    out
}

fn to_camel_case(raw: &str) -> String {
    let snake = to_canonical_snake_case(raw);
    let mut out = String::with_capacity(snake.len());
    for (idx, part) in snake.split('_').filter(|p| !p.is_empty()).enumerate() {
        if idx == 0 {
            out.push_str(part);
        } else {
            let mut chars = part.chars();
            if let Some(first) = chars.next() {
                out.push(first.to_ascii_uppercase());
                out.extend(chars);
            }
        }
    }
    out
}

fn to_kebab_case(raw: &str) -> String {
    to_canonical_snake_case(raw).replace('_', "-")
}

// ---------------------------------------------------------------------------
// Rust Schema Extractor (syn)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SerdeRenameRule {
    CamelCase,
    KebabCase,
    SnakeCase,
    PascalCase,
    ScreamingSnakeCase,
    ScreamingKebabCase,
    Lowercase,
    Uppercase,
}

impl SerdeRenameRule {
    fn parse(s: &str) -> Option<Self> {
        match s {
            "camelCase" => Some(Self::CamelCase),
            "kebab-case" => Some(Self::KebabCase),
            "snake_case" => Some(Self::SnakeCase),
            "PascalCase" => Some(Self::PascalCase),
            "SCREAMING_SNAKE_CASE" => Some(Self::ScreamingSnakeCase),
            "SCREAMING-KEBAB-CASE" => Some(Self::ScreamingKebabCase),
            "lowercase" => Some(Self::Lowercase),
            "UPPERCASE" => Some(Self::Uppercase),
            _ => None,
        }
    }

    fn apply(self, ident: &str) -> String {
        match self {
            Self::CamelCase => to_camel_case(ident),
            Self::KebabCase => to_kebab_case(ident),
            Self::SnakeCase => to_canonical_snake_case(ident),
            Self::PascalCase => to_pascal_case(ident),
            Self::ScreamingSnakeCase => to_canonical_snake_case(ident).to_ascii_uppercase(),
            Self::ScreamingKebabCase => to_kebab_case(ident).to_ascii_uppercase(),
            Self::Lowercase => ident.to_ascii_lowercase(),
            Self::Uppercase => ident.to_ascii_uppercase(),
        }
    }
}

#[derive(Default)]
struct FieldSerdeAttrs {
    skip: bool,
    rename: Option<String>,
    has_default: bool,
}

fn parse_container_rename_all(attrs: &[syn::Attribute]) -> Option<SerdeRenameRule> {
    let mut rule = None;
    for attr in attrs {
        if !attr.path().is_ident("serde") {
            continue;
        }
        let _ = attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("rename_all") {
                if let Ok(value) = meta.value()
                    && let Ok(lit) = value.parse::<syn::LitStr>()
                {
                    rule = SerdeRenameRule::parse(&lit.value());
                }
                return Ok(());
            }
            consume_unknown_meta(&meta)?;
            Ok(())
        });
    }
    rule
}

fn parse_field_serde_attrs(attrs: &[syn::Attribute]) -> FieldSerdeAttrs {
    let mut out = FieldSerdeAttrs::default();
    for attr in attrs {
        if !attr.path().is_ident("serde") {
            continue;
        }
        let _ = attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("skip") {
                out.skip = true;
                return Ok(());
            }
            if meta.path.is_ident("rename") {
                if let Ok(value) = meta.value()
                    && let Ok(lit) = value.parse::<syn::LitStr>()
                {
                    out.rename = Some(lit.value());
                }
                return Ok(());
            }
            if meta.path.is_ident("default") {
                out.has_default = true;
                if meta.input.peek(syn::Token![=]) {
                    consume_unknown_meta(&meta)?;
                }
                return Ok(());
            }
            consume_unknown_meta(&meta)?;
            Ok(())
        });
    }
    out
}

fn consume_unknown_meta(meta: &syn::meta::ParseNestedMeta<'_>) -> syn::Result<()> {
    if meta.input.peek(syn::Token![=]) {
        let value = meta.value()?;
        let _expr: syn::Expr = value.parse()?;
    } else if meta.input.peek(syn::token::Paren) {
        let content;
        syn::parenthesized!(content in meta.input);
        let _tokens: proc_macro2::TokenStream = content.parse()?;
    }
    Ok(())
}

fn extract_rust_schemas(repo: &str, path: &str, source: &str) -> Vec<ExtractedSchema> {
    let Ok(file) = syn::parse_file(source) else {
        return Vec::new();
    };
    let mut visitor = RustSchemaVisitor {
        repo,
        path,
        in_test_cfg: 0,
        schemas: Vec::new(),
    };
    visitor.visit_file(&file);
    let (v_structs, v_enums, v_specs) = crate::lang::verus::extract_verus_schemas_from_syn(&file);
    for vs in v_structs {
        let mut fields = BTreeMap::new();
        for (fname, ty_toks) in vs.fields {
            let canonical_name = canonical_field_name(&fname);
            let mapped = map_verus_type_tokens(&ty_toks);
            let (field_type, optional) = match mapped {
                CanonicalFieldType::Option(inner) => (*inner, true),
                other => (other, false),
            };
            fields.insert(
                canonical_name.clone(),
                SchemaField {
                    raw_name: fname,
                    canonical_name,
                    field_type,
                    optional,
                },
            );
        }
        if !fields.is_empty() {
            visitor.schemas.push(ExtractedSchema {
                kind: SchemaKind::Record,
                canonical_name: canonical_schema_name(&vs.name),
                name: vs.name,
                language: SourceLanguage::Rust,
                repo: repo.to_owned(),
                path: path.to_owned(),
                line: vs.line,
                fields,
            });
        }
    }
    for ve in v_enums {
        let mut fields = BTreeMap::new();
        for (vname, payload_toks) in ve.variants {
            let canonical_name = canonical_field_name(&vname);
            let payloads: Vec<CanonicalFieldType> = payload_toks
                .iter()
                .map(|toks| map_verus_type_tokens(toks))
                .collect();
            let field_type = canonical_variant_payload(payloads);
            fields.insert(
                canonical_name.clone(),
                SchemaField {
                    raw_name: vname,
                    canonical_name,
                    field_type,
                    optional: false,
                },
            );
        }
        if !fields.is_empty() {
            visitor.schemas.push(ExtractedSchema {
                kind: SchemaKind::Enum,
                canonical_name: canonical_schema_name(&ve.name),
                name: ve.name,
                language: SourceLanguage::Rust,
                repo: repo.to_owned(),
                path: path.to_owned(),
                line: ve.line,
                fields,
            });
        }
    }
    for vspec in v_specs {
        let mut fields = BTreeMap::new();
        for (idx, (_, ty_toks)) in vspec.params.into_iter().enumerate() {
            let key = format!("param_{idx}");
            let mapped = map_verus_type_tokens(&ty_toks);
            let (field_type, optional) = match mapped {
                CanonicalFieldType::Option(inner) => (*inner, true),
                other => (other, false),
            };
            fields.insert(
                key.clone(),
                SchemaField {
                    raw_name: key.clone(),
                    canonical_name: key,
                    field_type,
                    optional,
                },
            );
        }
        let ret_mapped = map_verus_type_tokens(&vspec.return_type);
        let (ret_ty, ret_opt) = match ret_mapped {
            CanonicalFieldType::Option(inner) => (*inner, true),
            other => (other, false),
        };
        fields.insert(
            "return".to_owned(),
            SchemaField {
                raw_name: "return".to_owned(),
                canonical_name: "return".to_owned(),
                field_type: ret_ty,
                optional: ret_opt,
            },
        );
        visitor.schemas.push(ExtractedSchema {
            kind: SchemaKind::SpecFn,
            canonical_name: canonical_schema_name(&vspec.name),
            name: vspec.name,
            language: SourceLanguage::Rust,
            repo: repo.to_owned(),
            path: path.to_owned(),
            line: vspec.line,
            fields,
        });
    }
    visitor.schemas
}

fn map_verus_type_tokens(toks: &[String]) -> CanonicalFieldType {
    let joined = toks.join(" ");
    let trimmed = joined.trim();
    if trimmed.is_empty() {
        return CanonicalFieldType::Any;
    }
    if let Ok(ty) = syn::parse_str::<syn::Type>(trimmed) {
        return map_rust_type(&ty);
    }
    match trimmed {
        "int" | "nat" => CanonicalFieldType::Int,
        _ => CanonicalFieldType::Any,
    }
}

struct RustSchemaVisitor<'a> {
    repo: &'a str,
    path: &'a str,
    in_test_cfg: usize,
    schemas: Vec<ExtractedSchema>,
}

impl RustSchemaVisitor<'_> {
    fn in_test_scope(&mut self, attrs: &[syn::Attribute], f: impl FnOnce(&mut Self)) {
        let is_test = has_test_attr(attrs);
        self.in_test_cfg += usize::from(is_test);
        f(self);
        self.in_test_cfg -= usize::from(is_test);
    }
}

impl<'ast> Visit<'ast> for RustSchemaVisitor<'_> {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        self.in_test_scope(&node.attrs, |this| syn::visit::visit_item_mod(this, node));
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        self.in_test_scope(&node.attrs, |this| syn::visit::visit_item_fn(this, node));
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        self.in_test_scope(&node.attrs, |this| syn::visit::visit_item_impl(this, node));
    }

    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        self.in_test_scope(&node.attrs, |this| syn::visit::visit_item_trait(this, node));
    }

    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        if self.in_test_cfg > 0 || has_test_attr(&node.attrs) {
            return;
        }
        let syn::Fields::Named(ref named) = node.fields else {
            return;
        };

        let rename_all = parse_container_rename_all(&node.attrs);
        let mut fields = BTreeMap::new();
        for field in &named.named {
            let Some(ref ident) = field.ident else {
                continue;
            };
            let serde_attrs = parse_field_serde_attrs(&field.attrs);
            if serde_attrs.skip {
                continue;
            }
            let ident_str = ident.to_string();
            let base_ident = ident_str.strip_prefix("r#").unwrap_or(&ident_str);
            let raw_name = if let Some(renamed) = serde_attrs.rename {
                renamed
            } else if let Some(rule) = rename_all {
                rule.apply(base_ident)
            } else {
                base_ident.to_owned()
            };
            let canonical_name = canonical_field_name(&raw_name);
            let mapped = map_rust_type(&field.ty);
            let (field_type, is_opt) = match mapped {
                CanonicalFieldType::Option(inner) => (*inner, true),
                other => (other, false),
            };
            fields.insert(
                canonical_name.clone(),
                SchemaField {
                    raw_name,
                    canonical_name,
                    field_type,
                    optional: is_opt || serde_attrs.has_default,
                },
            );
        }

        let name = node.ident.to_string();
        let canonical_name = canonical_schema_name(&name);
        self.schemas.push(ExtractedSchema {
            kind: SchemaKind::Record,
            name,
            canonical_name,
            language: SourceLanguage::Rust,
            repo: self.repo.to_owned(),
            path: self.path.to_owned(),
            line: node.ident.span().start().line,
            fields,
        });
    }

    fn visit_item_enum(&mut self, node: &'ast syn::ItemEnum) {
        if self.in_test_cfg > 0 || has_test_attr(&node.attrs) {
            return;
        }
        let rename_all = parse_container_rename_all(&node.attrs);
        let mut fields = BTreeMap::new();
        for variant in &node.variants {
            let serde_attrs = parse_field_serde_attrs(&variant.attrs);
            if serde_attrs.skip {
                continue;
            }
            let ident_str = variant.ident.to_string();
            let raw_name = if let Some(renamed) = serde_attrs.rename {
                renamed
            } else if let Some(rule) = rename_all {
                rule.apply(&ident_str)
            } else {
                ident_str
            };
            let canonical_name = canonical_field_name(&raw_name);
            let payload_types: Vec<CanonicalFieldType> = match &variant.fields {
                syn::Fields::Unit => Vec::new(),
                syn::Fields::Unnamed(u) => u
                    .unnamed
                    .iter()
                    .map(|f| map_rust_type(&f.ty))
                    .collect(),
                syn::Fields::Named(n) => n
                    .named
                    .iter()
                    .filter(|f| !parse_field_serde_attrs(&f.attrs).skip)
                    .map(|f| map_rust_type(&f.ty))
                    .collect(),
            };
            let field_type = canonical_variant_payload(payload_types);
            fields.insert(
                canonical_name.clone(),
                SchemaField {
                    raw_name,
                    canonical_name,
                    field_type,
                    optional: false,
                },
            );
        }
        if !fields.is_empty() {
            let name = node.ident.to_string();
            let canonical_name = canonical_schema_name(&name);
            self.schemas.push(ExtractedSchema {
                kind: SchemaKind::Enum,
                name,
                canonical_name,
                language: SourceLanguage::Rust,
                repo: self.repo.to_owned(),
                path: self.path.to_owned(),
                line: node.ident.span().start().line,
                fields,
            });
        }
    }
}

fn canonical_variant_payload(mut payloads: Vec<CanonicalFieldType>) -> CanonicalFieldType {
    match payloads.len() {
        0 => CanonicalFieldType::Record,
        1 => payloads.remove(0),
        _ => {
            let sig: Vec<String> = payloads.iter().map(format_canonical_type).collect();
            CanonicalFieldType::Named(format!("Payload({})", sig.join(",")))
        }
    }
}

fn format_canonical_type(ty: &CanonicalFieldType) -> String {
    match ty {
        CanonicalFieldType::String => "String".to_owned(),
        CanonicalFieldType::Bool => "Bool".to_owned(),
        CanonicalFieldType::Int => "Int".to_owned(),
        CanonicalFieldType::Float => "Float".to_owned(),
        CanonicalFieldType::Number => "Number".to_owned(),
        CanonicalFieldType::Array(inner) => format!("Array<{}>", format_canonical_type(inner)),
        CanonicalFieldType::Option(inner) => format!("Option<{}>", format_canonical_type(inner)),
        CanonicalFieldType::Map(val) => format!("Map<{}>", format_canonical_type(val)),
        CanonicalFieldType::Record => "Unit".to_owned(),
        CanonicalFieldType::Named(n) => n.clone(),
        CanonicalFieldType::Any => "Any".to_owned(),
    }
}

fn map_rust_type(ty: &syn::Type) -> CanonicalFieldType {
    match ty {
        syn::Type::Reference(r) => {
            if let syn::Type::Path(tp) = &*r.elem
                && tp.path.is_ident("str")
            {
                return CanonicalFieldType::String;
            }
            map_rust_type(&r.elem)
        }
        syn::Type::Slice(s) => CanonicalFieldType::Array(Box::new(map_rust_type(&s.elem))),
        syn::Type::Array(a) => CanonicalFieldType::Array(Box::new(map_rust_type(&a.elem))),
        syn::Type::Paren(p) => map_rust_type(&p.elem),
        syn::Type::Group(g) => map_rust_type(&g.elem),
        syn::Type::Tuple(t) => {
            if t.elems.is_empty() {
                CanonicalFieldType::Record
            } else {
                let parts: Vec<String> = t
                    .elems
                    .iter()
                    .map(|e| format_canonical_type(&map_rust_type(e)))
                    .collect();
                CanonicalFieldType::Named(format!("Tuple({})", parts.join(",")))
            }
        }
        syn::Type::Path(tp) => map_rust_type_path(tp),
        _ => CanonicalFieldType::Any,
    }
}

fn map_rust_type_path(tp: &syn::TypePath) -> CanonicalFieldType {
    let Some(seg) = tp.path.segments.last() else {
        return CanonicalFieldType::Any;
    };
    let ident = seg.ident.to_string();
    let generic_types = extract_generic_type_args(&seg.arguments);

    match ident.as_str() {
        "String" | "str" | "PathBuf" | "OsString" | "char" => CanonicalFieldType::String,
        "bool" => CanonicalFieldType::Bool,
        "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8" | "i16" | "i32" | "i64" | "i128"
        | "isize" | "int" | "nat" => CanonicalFieldType::Int,
        "f32" | "f64" => CanonicalFieldType::Float,
        "Option" => {
            let inner = generic_types
                .first()
                .map_or(CanonicalFieldType::Any, |t| map_rust_type(t));
            CanonicalFieldType::Option(Box::new(inner))
        }
        "Vec" | "VecDeque" | "BTreeSet" | "HashSet" | "Seq" | "Set" | "Multiset" => {
            let inner = generic_types
                .first()
                .map_or(CanonicalFieldType::Any, |t| map_rust_type(t));
            CanonicalFieldType::Array(Box::new(inner))
        }
        "BTreeMap" | "HashMap" | "IndexMap" => {
            let val = generic_types
                .get(1)
                .map_or(CanonicalFieldType::Any, |t| map_rust_type(t));
            CanonicalFieldType::Map(Box::new(val))
        }
        "Box" | "Arc" | "Rc" | "Cow" => generic_types
            .first()
            .map_or(CanonicalFieldType::Any, |t| map_rust_type(t)),
        "Value" => CanonicalFieldType::Any,
        _ => CanonicalFieldType::Named(to_pascal_case(&ident)),
    }
}

fn extract_generic_type_args(args: &syn::PathArguments) -> Vec<&syn::Type> {
    let syn::PathArguments::AngleBracketed(ab) = args else {
        return Vec::new();
    };
    ab.args
        .iter()
        .filter_map(|arg| match arg {
            syn::GenericArgument::Type(t) => Some(t),
            _ => None,
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Nickel Schema Extractor (pure hand-written scanner)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum NclTokKind {
    Ident,
    Str,
    Number,
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,
    Pipe,
    Eq,
    Comma,
    Colon,
    Dot,
    Other,
}

#[derive(Debug, Clone)]
struct NclTok {
    kind: NclTokKind,
    text: String,
    line: usize,
}

fn lex_nickel(source: &str) -> Vec<NclTok> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut toks = Vec::new();

    while i < len {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            if b == b'\n' {
                line += 1;
            }
            i += 1;
            continue;
        }
        // Line comment `# ...`
        if b == b'#' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Multiline string `m%"..."%`
        if b == b'm' && i + 2 < len && bytes[i + 1] == b'%' {
            let mut percents = 0usize;
            let mut j = i + 1;
            while j < len && bytes[j] == b'%' {
                percents += 1;
                j += 1;
            }
            if j < len && bytes[j] == b'"' {
                let start_line = line;
                j += 1;
                let content_start = j;
                let mut content_end = len;
                while j < len {
                    if bytes[j] == b'\n' {
                        line += 1;
                    }
                    if bytes[j] == b'"' && j + percents < len {
                        let all_pct = (0..percents).all(|k| bytes[j + 1 + k] == b'%');
                        if all_pct {
                            content_end = j;
                            j += 1 + percents;
                            break;
                        }
                    }
                    j += 1;
                }
                let text = source.get(content_start..content_end).unwrap_or_default();
                toks.push(NclTok {
                    kind: NclTokKind::Str,
                    text: text.to_owned(),
                    line: start_line,
                });
                i = j;
                continue;
            }
        }
        // Quoted string `"..."`
        if b == b'"' {
            let start_line = line;
            i += 1;
            let mut text = String::new();
            while i < len {
                let c = bytes[i];
                if c == b'\\' && i + 1 < len {
                    i += 1;
                    if bytes[i] == b'\n' {
                        line += 1;
                    }
                    text.push(bytes[i] as char);
                    i += 1;
                    continue;
                }
                if c == b'"' {
                    i += 1;
                    break;
                }
                if c == b'\n' {
                    line += 1;
                }
                text.push(c as char);
                i += 1;
            }
            toks.push(NclTok {
                kind: NclTokKind::Str,
                text,
                line: start_line,
            });
            continue;
        }
        // Identifier (allows `-` inside Nickel identifiers when followed by alnum/`_`)
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < len {
                let c = bytes[i];
                let is_ident_char = c.is_ascii_alphanumeric()
                    || c == b'_'
                    || c == b'\''
                    || (c == b'-'
                        && i + 1 < len
                        && (bytes[i + 1].is_ascii_alphanumeric() || bytes[i + 1] == b'_'));
                if is_ident_char {
                    i += 1;
                } else {
                    break;
                }
            }
            let text = source.get(start..i).unwrap_or_default();
            toks.push(NclTok {
                kind: NclTokKind::Ident,
                text: text.to_owned(),
                line,
            });
            continue;
        }
        // Number
        if b.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'.' || bytes[i] == b'_') {
                i += 1;
            }
            let text = source.get(start..i).unwrap_or_default();
            toks.push(NclTok {
                kind: NclTokKind::Number,
                text: text.to_owned(),
                line,
            });
            continue;
        }

        let kind = match b {
            b'{' => NclTokKind::LBrace,
            b'}' => NclTokKind::RBrace,
            b'(' => NclTokKind::LParen,
            b')' => NclTokKind::RParen,
            b'[' => NclTokKind::LBracket,
            b']' => NclTokKind::RBracket,
            b'|' => NclTokKind::Pipe,
            b'=' => NclTokKind::Eq,
            b',' => NclTokKind::Comma,
            b':' => NclTokKind::Colon,
            b'.' => NclTokKind::Dot,
            _ => NclTokKind::Other,
        };
        let text = source.get(i..i + 1).unwrap_or_default();
        toks.push(NclTok {
            kind,
            text: text.to_owned(),
            line,
        });
        i += 1;
    }

    toks
}

fn match_ncl_brace(toks: &[NclTok], open_idx: usize) -> Option<usize> {
    if toks.get(open_idx)?.kind != NclTokKind::LBrace {
        return None;
    }
    let mut depth = 0usize;
    for (idx, tok) in toks.iter().enumerate().skip(open_idx) {
        match tok.kind {
            NclTokKind::LBrace => depth += 1,
            NclTokKind::RBrace => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(idx);
                }
            }
            _ => {}
        }
    }
    None
}

fn extract_nickel_schemas(repo: &str, path: &str, source: &str) -> Vec<ExtractedSchema> {
    let toks = lex_nickel(source);
    let mut schemas = Vec::new();
    let mut i = 0usize;
    let mut brace_depth = 0usize;

    while i < toks.len() {
        let tok = &toks[i];
        // Pattern A: `let [rec] Name [| ...] = { ... }`
        if tok.kind == NclTokKind::Ident && tok.text == "let" {
            let mut j = i + 1;
            if toks
                .get(j)
                .is_some_and(|t| t.kind == NclTokKind::Ident && t.text == "rec")
            {
                j += 1;
            }
            if let Some(name_tok) = toks.get(j)
                && name_tok.kind == NclTokKind::Ident
            {
                let mut k = j + 1;
                // Skip optional contract annotations on the let binding before `=`
                while k < toks.len()
                    && !matches!(
                        toks[k].kind,
                        NclTokKind::Eq | NclTokKind::LBrace | NclTokKind::RBrace
                    )
                {
                    if toks[k].kind == NclTokKind::Ident && toks[k].text == "in" {
                        break;
                    }
                    k += 1;
                }
                if toks.get(k).is_some_and(|t| t.kind == NclTokKind::Eq)
                    && toks
                        .get(k + 1)
                        .is_some_and(|t| t.kind == NclTokKind::LBrace)
                    && let Some(close) = match_ncl_brace(&toks, k + 1)
                {
                    let body = &toks[k + 2..close];
                    if let Some(fields) = parse_nickel_contract_fields(body) {
                        schemas.push(ExtractedSchema {
                            kind: SchemaKind::Record,
                            name: name_tok.text.clone(),
                            canonical_name: canonical_schema_name(&name_tok.text),
                            language: SourceLanguage::Nickel,
                            repo: repo.to_owned(),
                            path: path.to_owned(),
                            line: name_tok.line,
                            fields,
                        });
                    }
                    i = close + 1;
                    continue;
                }
            }
        }

        // Pattern B: top-level exported record entry `Name = { field | Type, ... }` at brace_depth == 1
        if brace_depth == 1
            && tok.kind == NclTokKind::Ident
            && tok.text.chars().next().is_some_and(char::is_uppercase)
            && toks.get(i + 1).is_some_and(|t| t.kind == NclTokKind::Eq)
            && toks
                .get(i + 2)
                .is_some_and(|t| t.kind == NclTokKind::LBrace)
            && let Some(close) = match_ncl_brace(&toks, i + 2)
        {
            let body = &toks[i + 3..close];
            if let Some(fields) = parse_nickel_contract_fields(body) {
                schemas.push(ExtractedSchema {
                    kind: SchemaKind::Record,
                    name: tok.text.clone(),
                    canonical_name: canonical_schema_name(&tok.text),
                    language: SourceLanguage::Nickel,
                    repo: repo.to_owned(),
                    path: path.to_owned(),
                    line: tok.line,
                    fields,
                });
            }
            i = close + 1;
            continue;
        }

        match tok.kind {
            NclTokKind::LBrace => brace_depth += 1,
            NclTokKind::RBrace => brace_depth = brace_depth.saturating_sub(1),
            _ => {}
        }
        i += 1;
    }

    schemas
}

/// Parse fields of a Nickel record contract body (tokens between `{` and `}`).
/// Returns `None` if no field carries a `|` contract annotation (plain data record).
fn parse_nickel_contract_fields(body: &[NclTok]) -> Option<BTreeMap<String, SchemaField>> {
    let entries = split_ncl_top_level(body, NclTokKind::Comma);
    let mut fields = BTreeMap::new();
    let mut saw_contract = false;

    for entry in entries {
        if entry.is_empty() {
            continue;
        }
        let first = &entry[0];
        if !matches!(first.kind, NclTokKind::Ident | NclTokKind::Str) {
            continue;
        }
        // Skip open-record ellipsis or map-contract `_ : T`
        if first.text == "_" || first.text == ".." {
            continue;
        }
        let raw_name = first.text.clone();
        let rest = &entry[1..];

        // Slice up to top-level `=` (default value assignment)
        let anno_end = find_ncl_top_level(rest, NclTokKind::Eq).unwrap_or(rest.len());
        let anno_slice = &rest[..anno_end];

        // Split annotations by top-level `|`
        let pipe_parts = split_ncl_top_level(anno_slice, NclTokKind::Pipe);
        let mut optional = false;
        let mut field_type: Option<CanonicalFieldType> = None;

        // First part before the first `|` should be empty for `field | ...`
        for part in pipe_parts.into_iter().skip(1) {
            if part.is_empty() {
                continue;
            }
            saw_contract = true;
            if part[0].kind == NclTokKind::Ident {
                match part[0].text.as_str() {
                    "optional" | "default" => {
                        optional = true;
                        continue;
                    }
                    "doc" | "force" | "not_exported" | "priority" => {
                        continue;
                    }
                    _ => {}
                }
            }
            let parsed = parse_nickel_type(part);
            field_type = Some(prefer_specific_type(field_type, parsed));
        }

        if let Some(ft) = field_type {
            let canonical_name = canonical_field_name(&raw_name);
            fields.insert(
                canonical_name.clone(),
                SchemaField {
                    raw_name,
                    canonical_name,
                    field_type: ft,
                    optional,
                },
            );
        }
    }

    if saw_contract && !fields.is_empty() {
        Some(fields)
    } else {
        None
    }
}

fn prefer_specific_type(
    existing: Option<CanonicalFieldType>,
    candidate: CanonicalFieldType,
) -> CanonicalFieldType {
    match existing {
        None => candidate,
        Some(CanonicalFieldType::Any) => candidate,
        Some(CanonicalFieldType::Number) if candidate == CanonicalFieldType::Int => candidate,
        Some(prev) => prev,
    }
}

fn parse_nickel_type(toks: &[NclTok]) -> CanonicalFieldType {
    let toks = strip_ncl_parens(toks);
    if toks.is_empty() {
        return CanonicalFieldType::Any;
    }

    // Inline map `{ _ : T }` or `{ _ | T }`, or inline record `{ ... }`
    if toks[0].kind == NclTokKind::LBrace
        && toks.last().is_some_and(|t| t.kind == NclTokKind::RBrace)
    {
        let inner = &toks[1..toks.len() - 1];
        if inner.len() >= 3
            && inner[0].kind == NclTokKind::Ident
            && inner[0].text == "_"
            && matches!(inner[1].kind, NclTokKind::Colon | NclTokKind::Pipe)
        {
            return CanonicalFieldType::Map(Box::new(parse_nickel_type(&inner[2..])));
        }
        return CanonicalFieldType::Record;
    }

    if toks[0].kind == NclTokKind::Ident {
        match toks[0].text.as_str() {
            "String" => return CanonicalFieldType::String,
            "Bool" => return CanonicalFieldType::Bool,
            "Number" => return CanonicalFieldType::Number,
            "Dyn" => return CanonicalFieldType::Any,
            "Array" => {
                let elem = parse_nickel_type(&toks[1..]);
                return CanonicalFieldType::Array(Box::new(elem));
            }
            _ => {}
        }
    }

    // Dotted contract path: e.g., `std.number.Nat`, `std.string.NonEmpty`, `contracts.RetryPolicy`
    let path_parts: Vec<&str> = toks
        .iter()
        .filter(|t| t.kind == NclTokKind::Ident)
        .map(|t| t.text.as_str())
        .collect();
    if path_parts.len() >= 2 && path_parts[0] == "std" {
        match path_parts[1] {
            "number" => {
                if path_parts
                    .last()
                    .is_some_and(|s| matches!(*s, "Nat" | "PosNat" | "Int"))
                {
                    return CanonicalFieldType::Int;
                }
                return CanonicalFieldType::Number;
            }
            "string" => return CanonicalFieldType::String,
            "array" => return CanonicalFieldType::Array(Box::new(CanonicalFieldType::Any)),
            _ => {}
        }
    }

    if let Some(last) = path_parts.last() {
        return CanonicalFieldType::Named(to_pascal_case(last));
    }

    CanonicalFieldType::Any
}

fn strip_ncl_parens(mut toks: &[NclTok]) -> &[NclTok] {
    while toks.len() >= 2
        && toks[0].kind == NclTokKind::LParen
        && toks.last().is_some_and(|t| t.kind == NclTokKind::RParen)
    {
        let mut depth = 0usize;
        let mut closes_at_end = false;
        for (idx, tok) in toks.iter().enumerate() {
            match tok.kind {
                NclTokKind::LParen => depth += 1,
                NclTokKind::RParen => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        closes_at_end = idx + 1 == toks.len();
                        break;
                    }
                }
                _ => {}
            }
        }
        if closes_at_end {
            toks = &toks[1..toks.len() - 1];
        } else {
            break;
        }
    }
    toks
}

fn split_ncl_top_level(toks: &[NclTok], sep: NclTokKind) -> Vec<&[NclTok]> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut brace = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;

    for (idx, tok) in toks.iter().enumerate() {
        match tok.kind {
            NclTokKind::LBrace => brace += 1,
            NclTokKind::RBrace => brace = brace.saturating_sub(1),
            NclTokKind::LParen => paren += 1,
            NclTokKind::RParen => paren = paren.saturating_sub(1),
            NclTokKind::LBracket => bracket += 1,
            NclTokKind::RBracket => bracket = bracket.saturating_sub(1),
            k if k == sep && brace == 0 && paren == 0 && bracket == 0 => {
                parts.push(&toks[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    parts.push(&toks[start..]);
    parts
}

fn find_ncl_top_level(toks: &[NclTok], target: NclTokKind) -> Option<usize> {
    let mut brace = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    for (idx, tok) in toks.iter().enumerate() {
        match tok.kind {
            NclTokKind::LBrace => brace += 1,
            NclTokKind::RBrace => brace = brace.saturating_sub(1),
            NclTokKind::LParen => paren += 1,
            NclTokKind::RParen => paren = paren.saturating_sub(1),
            NclTokKind::LBracket => bracket += 1,
            NclTokKind::RBracket => bracket = bracket.saturating_sub(1),
            k if k == target && brace == 0 && paren == 0 && bracket == 0 => return Some(idx),
            _ => {}
        }
    }
    None
}

// ---------------------------------------------------------------------------
// TypeScript Schema Extractor (pure hand-written scanner)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TsTokKind {
    Ident,
    Str,
    Number,
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LAngle,
    RAngle,
    Colon,
    Semi,
    Comma,
    Question,
    Pipe,
    Amp,
    Eq,
    Dot,
    Other,
}

#[derive(Debug, Clone)]
struct TsTok {
    kind: TsTokKind,
    text: String,
    line: usize,
}

fn lex_typescript(source: &str) -> Vec<TsTok> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut toks = Vec::new();

    while i < len {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            if b == b'\n' {
                line += 1;
            }
            i += 1;
            continue;
        }
        // `//` line comment
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // `/* ... */` block comment
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < len && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    line += 1;
                }
                i += 1;
            }
            i = (i + 2).min(len);
            continue;
        }
        // Quoted string `'...'`, `"..."`, `` `...` ``
        if b == b'"' || b == b'\'' || b == b'`' {
            let quote = b;
            let start_line = line;
            i += 1;
            let mut text = String::new();
            while i < len {
                let c = bytes[i];
                if c == b'\\' && i + 1 < len {
                    i += 1;
                    if bytes[i] == b'\n' {
                        line += 1;
                    }
                    text.push(bytes[i] as char);
                    i += 1;
                    continue;
                }
                if c == quote {
                    i += 1;
                    break;
                }
                if c == b'\n' {
                    line += 1;
                }
                text.push(c as char);
                i += 1;
            }
            toks.push(TsTok {
                kind: TsTokKind::Str,
                text,
                line: start_line,
            });
            continue;
        }
        // Identifier
        if b.is_ascii_alphabetic() || b == b'_' || b == b'$' {
            let start = i;
            i += 1;
            while i < len
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'$')
            {
                i += 1;
            }
            let text = source.get(start..i).unwrap_or_default();
            toks.push(TsTok {
                kind: TsTokKind::Ident,
                text: text.to_owned(),
                line,
            });
            continue;
        }
        // Number
        if b.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'.' || bytes[i] == b'_') {
                i += 1;
            }
            let text = source.get(start..i).unwrap_or_default();
            toks.push(TsTok {
                kind: TsTokKind::Number,
                text: text.to_owned(),
                line,
            });
            continue;
        }

        let kind = match b {
            b'{' => TsTokKind::LBrace,
            b'}' => TsTokKind::RBrace,
            b'(' => TsTokKind::LParen,
            b')' => TsTokKind::RParen,
            b'[' => TsTokKind::LBracket,
            b']' => TsTokKind::RBracket,
            b'<' => TsTokKind::LAngle,
            b'>' => TsTokKind::RAngle,
            b':' => TsTokKind::Colon,
            b';' => TsTokKind::Semi,
            b',' => TsTokKind::Comma,
            b'?' => TsTokKind::Question,
            b'|' => TsTokKind::Pipe,
            b'&' => TsTokKind::Amp,
            b'=' => TsTokKind::Eq,
            b'.' => TsTokKind::Dot,
            _ => TsTokKind::Other,
        };
        let text = source.get(i..i + 1).unwrap_or_default();
        toks.push(TsTok {
            kind,
            text: text.to_owned(),
            line,
        });
        i += 1;
    }

    toks
}

fn match_ts_delim(
    toks: &[TsTok],
    open_idx: usize,
    open: TsTokKind,
    close: TsTokKind,
) -> Option<usize> {
    if toks.get(open_idx)?.kind != open {
        return None;
    }
    let mut depth = 0usize;
    for (idx, tok) in toks.iter().enumerate().skip(open_idx) {
        if tok.kind == open {
            depth += 1;
        } else if tok.kind == close {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(idx);
            }
        }
    }
    None
}

fn extract_typescript_schemas(repo: &str, path: &str, source: &str) -> Vec<ExtractedSchema> {
    let toks = lex_typescript(source);
    let mut schemas = Vec::new();
    let mut i = 0usize;

    while i < toks.len() {
        let tok = &toks[i];
        // `interface Name [<T>] [extends ...] { ... }`
        if tok.kind == TsTokKind::Ident
            && tok.text == "interface"
            && let Some(name_tok) = toks.get(i + 1)
            && name_tok.kind == TsTokKind::Ident
        {
            let mut k = i + 2;
            if toks.get(k).is_some_and(|t| t.kind == TsTokKind::LAngle)
                && let Some(end_angle) =
                    match_ts_delim(&toks, k, TsTokKind::LAngle, TsTokKind::RAngle)
            {
                k = end_angle + 1;
            }
            // Skip optional `extends ...` clause up to `{`
            while k < toks.len() && !matches!(toks[k].kind, TsTokKind::LBrace | TsTokKind::Semi) {
                k += 1;
            }
            if toks.get(k).is_some_and(|t| t.kind == TsTokKind::LBrace)
                && let Some(close) = match_ts_delim(&toks, k, TsTokKind::LBrace, TsTokKind::RBrace)
            {
                let fields = parse_ts_object_fields(&toks[k + 1..close]);
                schemas.push(ExtractedSchema {
                    kind: SchemaKind::Record,
                    name: name_tok.text.clone(),
                    canonical_name: canonical_schema_name(&name_tok.text),
                    language: SourceLanguage::TypeScript,
                    repo: repo.to_owned(),
                    path: path.to_owned(),
                    line: name_tok.line,
                    fields,
                });
                i = close + 1;
                continue;
            }
        }

        // `type Name [<T>] = { ... }`
        if tok.kind == TsTokKind::Ident
            && tok.text == "type"
            && let Some(name_tok) = toks.get(i + 1)
            && name_tok.kind == TsTokKind::Ident
        {
            let mut k = i + 2;
            if toks.get(k).is_some_and(|t| t.kind == TsTokKind::LAngle)
                && let Some(end_angle) =
                    match_ts_delim(&toks, k, TsTokKind::LAngle, TsTokKind::RAngle)
            {
                k = end_angle + 1;
            }
            if toks.get(k).is_some_and(|t| t.kind == TsTokKind::Eq)
                && toks.get(k + 1).is_some_and(|t| t.kind == TsTokKind::LBrace)
                && let Some(close) =
                    match_ts_delim(&toks, k + 1, TsTokKind::LBrace, TsTokKind::RBrace)
            {
                let fields = parse_ts_object_fields(&toks[k + 2..close]);
                schemas.push(ExtractedSchema {
                    kind: SchemaKind::Record,
                    name: name_tok.text.clone(),
                    canonical_name: canonical_schema_name(&name_tok.text),
                    language: SourceLanguage::TypeScript,
                    repo: repo.to_owned(),
                    path: path.to_owned(),
                    line: name_tok.line,
                    fields,
                });
                i = close + 1;
                continue;
            }
        }

        i += 1;
    }

    schemas
}

fn parse_ts_object_fields(body: &[TsTok]) -> BTreeMap<String, SchemaField> {
    let members = split_ts_members(body);
    let mut fields = BTreeMap::new();

    for member in members {
        let mut idx = 0usize;
        // Skip modifiers like `readonly`
        while idx < member.len()
            && member[idx].kind == TsTokKind::Ident
            && matches!(
                member[idx].text.as_str(),
                "readonly" | "public" | "private" | "protected"
            )
        {
            idx += 1;
        }
        let Some(name_tok) = member.get(idx) else {
            continue;
        };
        if !matches!(name_tok.kind, TsTokKind::Ident | TsTokKind::Str) {
            continue;
        }
        let raw_name = name_tok.text.clone();
        idx += 1;

        let mut optional = false;
        if member
            .get(idx)
            .is_some_and(|t| t.kind == TsTokKind::Question)
        {
            optional = true;
            idx += 1;
        }
        // Require `:` (skips method signatures like `run(): void`)
        if !member.get(idx).is_some_and(|t| t.kind == TsTokKind::Colon) {
            continue;
        }
        idx += 1;

        let type_toks = &member[idx..];
        if type_toks.is_empty() {
            continue;
        }
        let (field_type, nullable) = parse_ts_type_with_optional(type_toks);
        let canonical_name = canonical_field_name(&raw_name);
        fields.insert(
            canonical_name.clone(),
            SchemaField {
                raw_name,
                canonical_name,
                field_type,
                optional: optional || nullable,
            },
        );
    }

    fields
}

fn split_ts_members(body: &[TsTok]) -> Vec<&[TsTok]> {
    let mut members = Vec::new();
    let mut start = 0usize;
    let mut brace = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut angle = 0usize;
    let mut saw_colon = false;

    for (idx, tok) in body.iter().enumerate() {
        let at_top = brace == 0 && paren == 0 && bracket == 0 && angle == 0;
        if at_top && idx > start && saw_colon {
            let prev = &body[idx - 1];
            if tok.line > prev.line
                && !matches!(tok.kind, TsTokKind::Pipe | TsTokKind::Amp)
                && !matches!(
                    prev.kind,
                    TsTokKind::Pipe | TsTokKind::Amp | TsTokKind::Colon
                )
            {
                members.push(&body[start..idx]);
                start = idx;
                saw_colon = false;
            }
        }

        match tok.kind {
            TsTokKind::LBrace => brace += 1,
            TsTokKind::RBrace => brace = brace.saturating_sub(1),
            TsTokKind::LParen => paren += 1,
            TsTokKind::RParen => paren = paren.saturating_sub(1),
            TsTokKind::LBracket => bracket += 1,
            TsTokKind::RBracket => bracket = bracket.saturating_sub(1),
            TsTokKind::LAngle => angle += 1,
            TsTokKind::RAngle => angle = angle.saturating_sub(1),
            TsTokKind::Colon if at_top => saw_colon = true,
            TsTokKind::Semi | TsTokKind::Comma if at_top => {
                if idx > start {
                    members.push(&body[start..idx]);
                }
                start = idx + 1;
                saw_colon = false;
            }
            _ => {}
        }
    }
    if start < body.len() {
        members.push(&body[start..]);
    }
    members
}

fn parse_ts_type_with_optional(toks: &[TsTok]) -> (CanonicalFieldType, bool) {
    let arms = split_ts_top_level(toks, TsTokKind::Pipe);
    if arms.len() > 1 {
        let mut nullable = false;
        let mut non_null: Vec<&[TsTok]> = Vec::new();
        for arm in arms {
            if arm.is_empty() {
                continue;
            }
            if arm.len() == 1
                && arm[0].kind == TsTokKind::Ident
                && matches!(arm[0].text.as_str(), "null" | "undefined")
            {
                nullable = true;
            } else {
                non_null.push(arm);
            }
        }
        return match non_null.as_slice() {
            [] => (CanonicalFieldType::Any, true),
            [only] => (parse_ts_type(only), nullable),
            many => {
                let all_str = many
                    .iter()
                    .all(|a| a.len() == 1 && a[0].kind == TsTokKind::Str);
                if all_str {
                    (CanonicalFieldType::String, nullable)
                } else {
                    (CanonicalFieldType::Any, nullable)
                }
            }
        };
    }

    (parse_ts_type(toks), false)
}

fn parse_ts_type_nested(toks: &[TsTok]) -> CanonicalFieldType {
    let (ty, nullable) = parse_ts_type_with_optional(toks);
    if nullable {
        CanonicalFieldType::Option(Box::new(ty))
    } else {
        ty
    }
}

fn parse_ts_type(toks: &[TsTok]) -> CanonicalFieldType {
    let toks = if toks
        .first()
        .is_some_and(|t| t.kind == TsTokKind::Ident && t.text == "readonly")
    {
        &toks[1..]
    } else {
        toks
    };
    if toks.is_empty() {
        return CanonicalFieldType::Any;
    }

    // Postfix array syntax `T[]`
    if toks.len() >= 3
        && toks[toks.len() - 2].kind == TsTokKind::LBracket
        && toks[toks.len() - 1].kind == TsTokKind::RBracket
    {
        let inner = parse_ts_type_nested(&toks[..toks.len() - 2]);
        return CanonicalFieldType::Array(Box::new(inner));
    }

    // Parenthesized type `(T)`
    if toks[0].kind == TsTokKind::LParen
        && match_ts_delim(toks, 0, TsTokKind::LParen, TsTokKind::RParen)
            .is_some_and(|end| end + 1 == toks.len())
    {
        return parse_ts_type_nested(&toks[1..toks.len() - 1]);
    }

    // Inline object type `{ ... }`
    if toks[0].kind == TsTokKind::LBrace && toks.last().is_some_and(|t| t.kind == TsTokKind::RBrace)
    {
        return CanonicalFieldType::Record;
    }

    // String literal type `'foo'`
    if toks.len() == 1 && toks[0].kind == TsTokKind::Str {
        return CanonicalFieldType::String;
    }

    // Named / generic type
    if toks[0].kind == TsTokKind::Ident {
        // Collect dotted path before any `<...>`
        let mut path_end = 1usize;
        while path_end + 1 < toks.len()
            && toks[path_end].kind == TsTokKind::Dot
            && toks[path_end + 1].kind == TsTokKind::Ident
        {
            path_end += 2;
        }
        let head = toks[path_end - 1].text.as_str();
        let generic_args: Option<Vec<&[TsTok]>> = if toks
            .get(path_end)
            .is_some_and(|t| t.kind == TsTokKind::LAngle)
            && let Some(end_angle) =
                match_ts_delim(toks, path_end, TsTokKind::LAngle, TsTokKind::RAngle)
        {
            Some(split_ts_top_level(
                &toks[path_end + 1..end_angle],
                TsTokKind::Comma,
            ))
        } else {
            None
        };

        return match head {
            "string" => CanonicalFieldType::String,
            "boolean" | "true" | "false" => CanonicalFieldType::Bool,
            "number" => CanonicalFieldType::Number,
            "bigint" => CanonicalFieldType::Int,
            "Uint8Array"
            | "Int8Array"
            | "Uint16Array"
            | "Int16Array"
            | "Uint32Array"
            | "Int32Array"
            | "BigUint64Array"
            | "BigInt64Array" => CanonicalFieldType::Array(Box::new(CanonicalFieldType::Int)),
            "typeof"
            | "any"
            | "unknown"
            | "never"
            | "void"
            | "object"
            | "null"
            | "undefined" => CanonicalFieldType::Any,
            "Array" | "ReadonlyArray" | "Set" => {
                let elem = generic_args
                    .as_deref()
                    .and_then(|args| args.first())
                    .map_or(CanonicalFieldType::Any, |a| parse_ts_type_nested(a));
                CanonicalFieldType::Array(Box::new(elem))
            }
            "Record" | "Map" => {
                let val = generic_args
                    .as_deref()
                    .and_then(|args| args.get(1))
                    .map_or(CanonicalFieldType::Any, |a| parse_ts_type_nested(a));
                CanonicalFieldType::Map(Box::new(val))
            }
            "Readonly" => generic_args
                .as_deref()
                .and_then(|args| args.first())
                .map_or(CanonicalFieldType::Any, |a| parse_ts_type_nested(a)),
            other => CanonicalFieldType::Named(to_pascal_case(other)),
        };
    }

    CanonicalFieldType::Any
}

fn split_ts_top_level(toks: &[TsTok], sep: TsTokKind) -> Vec<&[TsTok]> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut brace = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut angle = 0usize;

    for (idx, tok) in toks.iter().enumerate() {
        match tok.kind {
            TsTokKind::LBrace => brace += 1,
            TsTokKind::RBrace => brace = brace.saturating_sub(1),
            TsTokKind::LParen => paren += 1,
            TsTokKind::RParen => paren = paren.saturating_sub(1),
            TsTokKind::LBracket => bracket += 1,
            TsTokKind::RBracket => bracket = bracket.saturating_sub(1),
            TsTokKind::LAngle => angle += 1,
            TsTokKind::RAngle => angle = angle.saturating_sub(1),
            k if k == sep && brace == 0 && paren == 0 && bracket == 0 && angle == 0 => {
                parts.push(&toks[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    parts.push(&toks[start..]);
    parts
}

// ---------------------------------------------------------------------------
// Lean Schema Extractor (reuses `lang::lean`)
// ---------------------------------------------------------------------------

fn strip_lean_guillemets(raw: &str) -> &str {
    raw.strip_prefix('«')
        .and_then(|s| s.strip_suffix('»'))
        .unwrap_or(raw)
}

fn extract_lean_schemas(repo: &str, path: &str, source: &str) -> Vec<ExtractedSchema> {
    let mut schemas = Vec::new();
    for rec in crate::lang::lean::extract_lean_struct_records(source) {
        let mut fields = BTreeMap::new();
        for f in rec.fields {
            let (field_type, is_opt) = map_lean_type(&f.type_tokens);
            let canonical_name = canonical_field_name(strip_lean_guillemets(&f.name));
            fields.insert(
                canonical_name.clone(),
                SchemaField {
                    raw_name: f.name,
                    canonical_name,
                    field_type,
                    optional: is_opt || f.has_default,
                },
            );
        }
        if !fields.is_empty() {
            let clean_name = strip_lean_guillemets(&rec.name);
            schemas.push(ExtractedSchema {
                kind: SchemaKind::Record,
                canonical_name: canonical_schema_name(clean_name),
                name: rec.name,
                language: SourceLanguage::Lean,
                repo: repo.to_owned(),
                path: path.to_owned(),
                line: rec.line,
                fields,
            });
        }
    }
    for ind in crate::lang::lean::extract_lean_inductive_records(source) {
        let mut fields = BTreeMap::new();
        for ctor in ind.ctors {
            let canonical_name = canonical_field_name(strip_lean_guillemets(&ctor.name));
            let payloads: Vec<CanonicalFieldType> = ctor
                .payloads
                .iter()
                .map(|toks| {
                    let (ty, is_opt) = map_lean_type(toks);
                    if is_opt {
                        CanonicalFieldType::Option(Box::new(ty))
                    } else {
                        ty
                    }
                })
                .collect();
            let field_type = canonical_variant_payload(payloads);
            fields.insert(
                canonical_name.clone(),
                SchemaField {
                    raw_name: ctor.name,
                    canonical_name,
                    field_type,
                    optional: false,
                },
            );
        }
        if !fields.is_empty() {
            let clean_name = strip_lean_guillemets(&ind.name);
            schemas.push(ExtractedSchema {
                kind: SchemaKind::Enum,
                canonical_name: canonical_schema_name(clean_name),
                name: ind.name,
                language: SourceLanguage::Lean,
                repo: repo.to_owned(),
                path: path.to_owned(),
                line: ind.line,
                fields,
            });
        }
    }
    for lfn in crate::lang::lean::extract_lean_fn_records(source) {
        let mut fields = BTreeMap::new();
        for (idx, ty_toks) in lfn.param_types.into_iter().enumerate() {
            let key = format!("param_{idx}");
            let (field_type, optional) = map_lean_type(&ty_toks);
            fields.insert(
                key.clone(),
                SchemaField {
                    raw_name: key.clone(),
                    canonical_name: key,
                    field_type,
                    optional,
                },
            );
        }
        let (ret_ty, ret_opt) = map_lean_type(&lfn.return_type);
        fields.insert(
            "return".to_owned(),
            SchemaField {
                raw_name: "return".to_owned(),
                canonical_name: "return".to_owned(),
                field_type: ret_ty,
                optional: ret_opt,
            },
        );
        let clean_name = strip_lean_guillemets(&lfn.name);
        schemas.push(ExtractedSchema {
            kind: SchemaKind::SpecFn,
            canonical_name: canonical_schema_name(clean_name),
            name: lfn.name,
            language: SourceLanguage::Lean,
            repo: repo.to_owned(),
            path: path.to_owned(),
            line: lfn.line,
            fields,
        });
    }
    schemas
}

fn map_lean_type(tokens: &[String]) -> (CanonicalFieldType, bool) {
    let trimmed = strip_outer_parens(tokens);
    if trimmed.is_empty() {
        return (CanonicalFieldType::Any, false);
    }
    // Lean product/tuple type `A × B` (possibly chained `A × B × C`).
    let prod_parts = split_lean_top_level(trimmed, "×");
    if prod_parts.len() >= 2 {
        let elems: Vec<String> = prod_parts
            .into_iter()
            .map(|seg| {
                let (ty, is_opt) = map_lean_type(seg);
                let full = if is_opt {
                    CanonicalFieldType::Option(Box::new(ty))
                } else {
                    ty
                };
                format_canonical_type(&full)
            })
            .collect();
        return (
            CanonicalFieldType::Named(format!("Tuple({})", elems.join(","))),
            false,
        );
    }
    let Some(head) = trimmed.first().map(String::as_str) else {
        return (CanonicalFieldType::Any, false);
    };
    // Dotted head like `Std.HashMap` or `Lean.Json`: take the last segment before args.
    let (head_leaf, arg_start) = lean_head_segment(trimmed);
    let args = &trimmed[arg_start..];
    match head_leaf {
        "String" | "Char" | "Substring" => (CanonicalFieldType::String, false),
        "Bool" | "Prop" => (CanonicalFieldType::Bool, false),
        "Nat" | "Int" | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Int8" | "Int16"
        | "Int32" | "Int64" | "ISize" | "Fin" => (CanonicalFieldType::Int, false),
        "Float" | "Float32" => (CanonicalFieldType::Float, false),
        "Unit" | "PUnit" => (CanonicalFieldType::Record, false),
        "Prod" => {
            let (a, b) = split_first_lean_type_arg(args);
            let (ta, oa) = map_lean_type(a);
            let (tb, ob) = map_lean_type(b);
            let fa = if oa {
                CanonicalFieldType::Option(Box::new(ta))
            } else {
                ta
            };
            let fb = if ob {
                CanonicalFieldType::Option(Box::new(tb))
            } else {
                tb
            };
            (
                CanonicalFieldType::Named(format!(
                    "Tuple({},{})",
                    format_canonical_type(&fa),
                    format_canonical_type(&fb)
                )),
                false,
            )
        }
        "Option" => {
            let (inner, _) = map_lean_type(args);
            (inner, true)
        }
        "Array" | "List" | "ByteArray" | "HashSet" | "RBSet" | "Finset" | "Seq" | "Set"
        | "Multiset" => {
            let (inner, _) = if head_leaf == "ByteArray" {
                (CanonicalFieldType::Int, false)
            } else {
                map_lean_type(args)
            };
            (CanonicalFieldType::Array(Box::new(inner)), false)
        }
        "HashMap" | "RBMap" | "TreeMap" | "DHashMap" | "Map" => {
            let val_tokens = second_lean_type_arg(args);
            let (val, _) = map_lean_type(val_tokens);
            (CanonicalFieldType::Map(Box::new(val)), false)
        }
        "Json" => (CanonicalFieldType::Any, false),
        _ if head.chars().next().is_some_and(char::is_alphabetic) => {
            (CanonicalFieldType::Named(to_pascal_case(head_leaf)), false)
        }
        _ => (CanonicalFieldType::Any, false),
    }
}

fn strip_outer_parens(mut tokens: &[String]) -> &[String] {
    while tokens.len() >= 2 && tokens[0] == "(" && tokens[tokens.len() - 1] == ")" {
        let mut depth = 0usize;
        let mut wraps_all = true;
        for (i, t) in tokens.iter().enumerate() {
            if t == "(" {
                depth += 1;
            } else if t == ")" {
                depth = depth.saturating_sub(1);
                if depth == 0 && i + 1 < tokens.len() {
                    wraps_all = false;
                    break;
                }
            }
        }
        if wraps_all {
            tokens = &tokens[1..tokens.len() - 1];
        } else {
            break;
        }
    }
    tokens
}

fn lean_head_segment(tokens: &[String]) -> (&str, usize) {
    let mut idx = 0usize;
    while idx + 2 < tokens.len() && tokens[idx + 1] == "." {
        idx += 2;
    }
    (tokens[idx].as_str(), (idx + 1).min(tokens.len()))
}

fn split_lean_top_level<'a>(tokens: &'a [String], sep: &str) -> Vec<&'a [String]> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut depth = 0usize;
    for (i, t) in tokens.iter().enumerate() {
        if matches!(t.as_str(), "(" | "[" | "{") {
            depth += 1;
        } else if matches!(t.as_str(), ")" | "]" | "}") {
            depth = depth.saturating_sub(1);
        } else if depth == 0 && t == sep {
            parts.push(&tokens[start..i]);
            start = i + 1;
        }
    }
    parts.push(&tokens[start..]);
    parts
}

fn split_first_lean_type_arg(args: &[String]) -> (&[String], &[String]) {
    if args.is_empty() {
        return (args, args);
    }
    let first_end = if args[0] == "(" {
        let mut depth = 0usize;
        let mut end = args.len();
        for (i, t) in args.iter().enumerate() {
            if t == "(" {
                depth += 1;
            } else if t == ")" {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    end = i + 1;
                    break;
                }
            }
        }
        end
    } else {
        let (_, next) = lean_head_segment(args);
        next
    };
    (&args[..first_end], args.get(first_end..).unwrap_or_default())
}

fn second_lean_type_arg(args: &[String]) -> &[String] {
    split_first_lean_type_arg(args).1
}

// ---------------------------------------------------------------------------
// Noble SSA (`.nssa`) Schema Extractor
// ---------------------------------------------------------------------------

fn extract_nssa_schemas(repo: &str, path: &str, source: &str) -> Vec<ExtractedSchema> {
    let (raw_structs, aliases) = crate::lang::nssa::extract_nssa_raw_schemas(source);
    let mut out = Vec::new();
    for s in raw_structs {
        let mut fields = BTreeMap::new();
        for (fname, ftype) in s.fields {
            let resolved = aliases.get(&ftype).map_or(ftype.as_str(), String::as_str);
            let field_type = map_nssa_type(resolved);
            let canonical_name = canonical_field_name(&fname);
            fields.insert(
                canonical_name.clone(),
                SchemaField {
                    raw_name: fname,
                    canonical_name,
                    field_type,
                    optional: false,
                },
            );
        }
        if !fields.is_empty() {
            out.push(ExtractedSchema {
                kind: SchemaKind::Record,
                canonical_name: canonical_schema_name(&s.name),
                name: s.name,
                language: SourceLanguage::Nssa,
                repo: repo.to_owned(),
                path: path.to_owned(),
                line: s.line,
                fields,
            });
        }
    }
    out
}

fn map_nssa_type(raw: &str) -> CanonicalFieldType {
    match raw.trim() {
        "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64" | "usize" | "isize" => {
            CanonicalFieldType::Int
        }
        "f32" | "f64" => CanonicalFieldType::Float,
        "bool" => CanonicalFieldType::Bool,
        "buf.u8" | "buf.u32" | "buf.u64" => {
            CanonicalFieldType::Array(Box::new(CanonicalFieldType::Int))
        }
        other => CanonicalFieldType::Named(to_pascal_case(other)),
    }
}

// ---------------------------------------------------------------------------
// C89/C99 (`.c` / `.h`) Schema Extractor
// ---------------------------------------------------------------------------

fn extract_c_schemas(repo: &str, path: &str, source: &str) -> Vec<ExtractedSchema> {
    let (raw_structs, raw_enums) = crate::lang::c::extract_c_raw_schemas(source);
    let mut out = Vec::new();
    for s in raw_structs {
        let mut fields = BTreeMap::new();
        for f in s.fields {
            let field_type = map_c_field_type(&f);
            let canonical_name = canonical_field_name(&f.name);
            fields.insert(
                canonical_name.clone(),
                SchemaField {
                    raw_name: f.name,
                    canonical_name,
                    field_type,
                    optional: false,
                },
            );
        }
        if !fields.is_empty() {
            out.push(ExtractedSchema {
                kind: SchemaKind::Record,
                canonical_name: canonical_schema_name(&s.name),
                name: s.name,
                language: SourceLanguage::C,
                repo: repo.to_owned(),
                path: path.to_owned(),
                line: s.line,
                fields,
            });
        }
    }
    for e in raw_enums {
        let mut fields = BTreeMap::new();
        for variant in e.variants {
            let canonical_name = canonical_field_name(&variant);
            fields.insert(
                canonical_name.clone(),
                SchemaField {
                    raw_name: variant,
                    canonical_name,
                    field_type: CanonicalFieldType::Record,
                    optional: false,
                },
            );
        }
        if !fields.is_empty() {
            out.push(ExtractedSchema {
                kind: SchemaKind::Enum,
                canonical_name: canonical_schema_name(&e.name),
                name: e.name,
                language: SourceLanguage::C,
                repo: repo.to_owned(),
                path: path.to_owned(),
                line: e.line,
                fields,
            });
        }
    }
    out
}

fn map_c_field_type(f: &crate::lang::c::CFieldRaw) -> CanonicalFieldType {
    if f.is_fn_ptr {
        return CanonicalFieldType::Any;
    }
    let joined = f.type_tokens.join(" ");
    let base = match joined.as_str() {
        "char" => {
            if f.is_pointer || f.is_array {
                return CanonicalFieldType::String;
            }
            CanonicalFieldType::Int
        }
        "bool" | "_Bool" => CanonicalFieldType::Bool,
        "float" | "double" | "long double" => CanonicalFieldType::Float,
        "void" => CanonicalFieldType::Any,
        "uint8_t" | "int8_t" | "uint16_t" | "int16_t" | "uint32_t" | "int32_t" | "uint64_t"
        | "int64_t" | "size_t" | "ssize_t" | "ptrdiff_t" | "intptr_t" | "uintptr_t" | "int"
        | "unsigned" | "signed" | "short" | "long" | "unsigned int" | "unsigned long"
        | "unsigned short" | "unsigned char" | "signed char" | "long long"
        | "unsigned long long" => CanonicalFieldType::Int,
        other => CanonicalFieldType::Named(to_pascal_case(other)),
    };
    if f.is_array || (f.is_pointer && matches!(base, CanonicalFieldType::Int)) {
        CanonicalFieldType::Array(Box::new(base))
    } else {
        base
    }
}

// ---------------------------------------------------------------------------
// Go (`.go`) Schema Extractor
// ---------------------------------------------------------------------------

fn extract_go_schemas(repo: &str, path: &str, source: &str) -> Vec<ExtractedSchema> {
    let raw_structs = crate::lang::go::extract_go_raw_schemas(source);
    let mut out = Vec::new();
    for s in raw_structs {
        let mut fields = BTreeMap::new();
        for f in s.fields {
            if f.json_skip {
                continue;
            }
            let wire_name = f.json_name.unwrap_or_else(|| f.raw_name.clone());
            let (field_type, is_ptr) = map_go_type(&f.type_tokens);
            let canonical_name = canonical_field_name(&wire_name);
            fields.insert(
                canonical_name.clone(),
                SchemaField {
                    raw_name: wire_name,
                    canonical_name,
                    field_type,
                    optional: f.json_omitempty || is_ptr,
                },
            );
        }
        if !fields.is_empty() {
            out.push(ExtractedSchema {
                kind: SchemaKind::Record,
                canonical_name: canonical_schema_name(&s.name),
                name: s.name,
                language: SourceLanguage::Go,
                repo: repo.to_owned(),
                path: path.to_owned(),
                line: s.line,
                fields,
            });
        }
    }
    out
}

fn map_go_type(toks: &[String]) -> (CanonicalFieldType, bool) {
    if toks.is_empty() {
        return (CanonicalFieldType::Any, false);
    }
    // Pointer `*T` -> optional `T`
    if toks[0] == "*" {
        let (inner, _) = map_go_type(&toks[1..]);
        return (inner, true);
    }
    // Slice `[]T`
    if toks.len() >= 3 && toks[0] == "[" && toks[1] == "]" {
        let (inner, _) = map_go_type(&toks[2..]);
        return (CanonicalFieldType::Array(Box::new(inner)), false);
    }
    // Fixed array `[N]T`
    if toks.len() >= 4 && toks[0] == "[" && toks[2] == "]" {
        let (inner, _) = map_go_type(&toks[3..]);
        return (CanonicalFieldType::Array(Box::new(inner)), false);
    }
    // Map `map[K]V`
    if toks.len() >= 5
        && toks[0] == "map"
        && toks[1] == "["
        && let Some(close) = toks.iter().position(|t| t == "]")
        && close + 1 < toks.len()
    {
        let (val, _) = map_go_type(&toks[close + 1..]);
        return (CanonicalFieldType::Map(Box::new(val)), false);
    }
    if toks[0] == "interface" || toks[0] == "any" {
        return (CanonicalFieldType::Any, false);
    }
    let last = toks.last().map(String::as_str).unwrap_or("");
    let ty = match last {
        "string" => CanonicalFieldType::String,
        "bool" => CanonicalFieldType::Bool,
        "int" | "int8" | "int16" | "int32" | "int64" | "uint" | "uint8" | "uint16" | "uint32"
        | "uint64" | "uintptr" | "byte" | "rune" => CanonicalFieldType::Int,
        "float32" | "float64" => CanonicalFieldType::Float,
        other => CanonicalFieldType::Named(to_pascal_case(other)),
    };
    (ty, false)
}

// ---------------------------------------------------------------------------
// Python (`@dataclass` / Typed Class) Schema Extractor
// ---------------------------------------------------------------------------

fn extract_python_schemas(repo: &str, path: &str, source: &str) -> Vec<ExtractedSchema> {
    let lines: Vec<&str> = source.lines().collect();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        let is_dataclass_dec = trimmed.starts_with("@dataclass");
        if is_dataclass_dec {
            let mut k = i + 1;
            while k < lines.len() && (lines[k].trim().is_empty() || lines[k].trim().starts_with('@')) {
                k += 1;
            }
            if k < lines.len()
                && let Some(rest) = lines[k].trim().strip_prefix("class ")
                && let Some(name) = rest
                    .split(['(', ':'])
                    .next()
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
            {
                let class_indent = lines[k].len() - lines[k].trim_start().len();
                let mut fields = BTreeMap::new();
                let mut j = k + 1;
                while j < lines.len() {
                    let raw_line = lines[j];
                    let t = raw_line.trim();
                    if t.is_empty() || t.starts_with('#') {
                        j += 1;
                        continue;
                    }
                    let indent = raw_line.len() - raw_line.trim_start().len();
                    if indent <= class_indent {
                        break;
                    }
                    if t.starts_with("def ") || t.starts_with("async def ") || t.starts_with('@') {
                        break;
                    }
                    if let Some((lhs, rhs)) = t.split_once(':') {
                        let fname = lhs.trim();
                        if !fname.is_empty()
                            && !fname.starts_with('_')
                            && fname.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                        {
                            let ty_part = rhs.split('=').next().unwrap_or(rhs).trim();
                            let (field_type, optional) = parse_python_type(ty_part);
                            let canonical_name = canonical_field_name(fname);
                            fields.insert(
                                canonical_name.clone(),
                                SchemaField {
                                    raw_name: fname.to_owned(),
                                    canonical_name,
                                    field_type,
                                    optional,
                                },
                            );
                        }
                    }
                    j += 1;
                }
                if !fields.is_empty() {
                    out.push(ExtractedSchema {
                        kind: SchemaKind::Record,
                        canonical_name: canonical_schema_name(name),
                        name: name.to_owned(),
                        language: SourceLanguage::Python,
                        repo: repo.to_owned(),
                        path: path.to_owned(),
                        line: k + 1,
                        fields,
                    });
                }
                i = j;
                continue;
            }
        }
        i += 1;
    }
    out
}

fn parse_python_type(raw: &str) -> (CanonicalFieldType, bool) {
    let trimmed = raw.trim().trim_matches('"').trim_matches('\'');
    if let Some(inner) = trimmed
        .strip_prefix("Optional[")
        .and_then(|s| s.strip_suffix(']'))
    {
        let (ty, _) = parse_python_type(inner);
        return (ty, true);
    }
    if trimmed.contains('|') {
        let parts: Vec<&str> = trimmed.split('|').map(str::trim).collect();
        let has_none = parts.contains(&"None");
        let non_none: Vec<&str> = parts.into_iter().filter(|p| *p != "None").collect();
        if has_none && non_none.len() == 1 {
            let (ty, _) = parse_python_type(non_none[0]);
            return (ty, true);
        }
    }
    for prefix in ["List[", "list[", "Sequence[", "Tuple[", "tuple[", "Set[", "set["] {
        if let Some(inner) = trimmed.strip_prefix(prefix).and_then(|s| s.strip_suffix(']')) {
            let first = inner.split(',').next().unwrap_or(inner).trim();
            let (elem, _) = parse_python_type(first);
            return (CanonicalFieldType::Array(Box::new(elem)), false);
        }
    }
    for prefix in ["Dict[", "dict[", "Mapping[", "MutableMapping["] {
        if let Some(inner) = trimmed.strip_prefix(prefix).and_then(|s| s.strip_suffix(']')) {
            let val = inner.split_once(',').map_or("Any", |(_, v)| v.trim());
            let (vt, _) = parse_python_type(val);
            return (CanonicalFieldType::Map(Box::new(vt)), false);
        }
    }
    let ty = match trimmed {
        "str" => CanonicalFieldType::String,
        "bool" => CanonicalFieldType::Bool,
        "int" => CanonicalFieldType::Int,
        "float" => CanonicalFieldType::Float,
        "bytes" | "bytearray" | "memoryview" => {
            CanonicalFieldType::Array(Box::new(CanonicalFieldType::Int))
        }
        "Any" | "object" => CanonicalFieldType::Any,
        other => CanonicalFieldType::Named(to_pascal_case(other)),
    };
    (ty, false)
}

// ---------------------------------------------------------------------------
// Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rust_nickel_ts_workflow_node_aligned_across_naming_conventions() {
        let rust_src = r#"
            use std::collections::BTreeMap;

            #[derive(serde::Serialize, serde::Deserialize)]
            #[serde(rename_all = "camelCase")]
            pub struct WorkflowNode {
                pub node_id: String,
                pub max_retries: u32,
                pub timeout_secs: Option<u64>,
                pub tags: Vec<String>,
                pub env_vars: BTreeMap<String, String>,
                pub retry_policy: RetryPolicy,
            }
        "#;
        let nickel_src = r#"
            let WorkflowNode = {
                node_id | String,
                max_retries | Number,
                timeout_secs | optional | Number,
                tags | Array String,
                env_vars | { _ : String },
                retry_policy | RetryPolicy,
            } in
            { WorkflowNode }
        "#;
        let ts_src = r#"
            export interface WorkflowNode {
                nodeId: string;
                maxRetries: number;
                timeoutSecs?: number;
                tags: string[];
                envVars: Record<string, string>;
                retryPolicy: RetryPolicy;
            }
        "#;

        let sources = vec![
            (
                SourceLanguage::Rust,
                "lattice".to_owned(),
                "src/workflow.rs".to_owned(),
                rust_src.to_owned(),
            ),
            (
                SourceLanguage::Nickel,
                "lattice".to_owned(),
                "schemas/workflow.ncl".to_owned(),
                nickel_src.to_owned(),
            ),
            (
                SourceLanguage::TypeScript,
                "lattice-ui".to_owned(),
                "src/types/workflow.ts".to_owned(),
                ts_src.to_owned(),
            ),
        ];

        let report = detect_cross_language_schema_drift(&sources, &SchemaDriftConfig::default());
        assert_eq!(report.schemas_extracted, 3);
        assert_eq!(report.cross_language_groups, 1);
        assert_eq!(report.aligned_groups, 1);
        assert_eq!(report.drifted_groups, 0);

        let group = &report.groups[0];
        assert_eq!(group.schema_name, "WorkflowNode");
        assert_eq!(group.alignment, SchemaAlignment::Aligned);
        assert_eq!(group.canonical_source.language, SourceLanguage::Nickel);
        assert_eq!(group.variants.len(), 2);
        assert!(group.variants.iter().all(|v| {
            v.missing_fields.is_empty() && v.extra_fields.is_empty() && v.type_mismatches.is_empty()
        }));
    }

    #[test]
    fn missing_and_extra_timeout_secs_detected_precisely() {
        let rust_with_timeout = r#"
            pub struct WorkflowNode {
                pub id: String,
                pub retries: u32,
                pub timeout_secs: u64,
            }
        "#;
        let ts_without_timeout = r#"
            export type WorkflowNode = {
                id: string;
                retries: number;
            };
        "#;

        // Rust vs TS (Rust is canonical when Nickel is absent -> TS has missing_fields: ["timeout_secs"])
        let sources_rs_ts = vec![
            (
                SourceLanguage::Rust,
                "lattice".to_owned(),
                "src/node.rs".to_owned(),
                rust_with_timeout.to_owned(),
            ),
            (
                SourceLanguage::TypeScript,
                "ui".to_owned(),
                "src/node.ts".to_owned(),
                ts_without_timeout.to_owned(),
            ),
        ];
        let report_rs_ts =
            detect_cross_language_schema_drift(&sources_rs_ts, &SchemaDriftConfig::default());
        assert_eq!(report_rs_ts.drifted_groups, 1);
        assert_eq!(report_rs_ts.groups[0].alignment, SchemaAlignment::Drifted);
        assert_eq!(
            report_rs_ts.groups[0].canonical_source.language,
            SourceLanguage::Rust
        );
        assert_eq!(
            report_rs_ts.groups[0].variants[0].missing_fields,
            vec!["timeout_secs".to_owned()]
        );

        // Nickel (with timeout_secs) vs Rust & TS (without timeout_secs) -> both missing timeout_secs
        let nickel_with_timeout = r#"
            let WorkflowNode = {
                id | String,
                retries | Number,
                timeout_secs | Number,
            } in
            {}
        "#;
        let rust_without_timeout = r#"
            pub struct WorkflowNode {
                pub id: String,
                pub retries: u32,
            }
        "#;
        let sources_all = vec![
            (
                SourceLanguage::Nickel,
                "lattice".to_owned(),
                "schemas/node.ncl".to_owned(),
                nickel_with_timeout.to_owned(),
            ),
            (
                SourceLanguage::Rust,
                "lattice".to_owned(),
                "src/node.rs".to_owned(),
                rust_without_timeout.to_owned(),
            ),
            (
                SourceLanguage::TypeScript,
                "ui".to_owned(),
                "src/node.ts".to_owned(),
                ts_without_timeout.to_owned(),
            ),
        ];
        let report_all =
            detect_cross_language_schema_drift(&sources_all, &SchemaDriftConfig::default());
        assert_eq!(report_all.drifted_groups, 1);
        assert_eq!(
            report_all.groups[0].canonical_source.language,
            SourceLanguage::Nickel
        );
        for variant in &report_all.groups[0].variants {
            assert_eq!(variant.missing_fields, vec!["timeout_secs".to_owned()]);
            assert!(variant.extra_fields.is_empty());
        }

        // Rust adds timeout_secs missing from Nickel & TS -> Rust variant has extra_fields: ["timeout_secs"]
        let nickel_without_timeout = r#"
            let WorkflowNode = {
                id | String,
                retries | Number,
            } in
            {}
        "#;
        let sources_rust_extra = vec![
            (
                SourceLanguage::Nickel,
                "lattice".to_owned(),
                "schemas/node.ncl".to_owned(),
                nickel_without_timeout.to_owned(),
            ),
            (
                SourceLanguage::Rust,
                "lattice".to_owned(),
                "src/node.rs".to_owned(),
                rust_with_timeout.to_owned(),
            ),
            (
                SourceLanguage::TypeScript,
                "ui".to_owned(),
                "src/node.ts".to_owned(),
                ts_without_timeout.to_owned(),
            ),
        ];
        let report_extra =
            detect_cross_language_schema_drift(&sources_rust_extra, &SchemaDriftConfig::default());
        assert_eq!(report_extra.drifted_groups, 1);
        let rust_variant = report_extra.groups[0]
            .variants
            .iter()
            .find(|v| v.language == SourceLanguage::Rust)
            .expect("rust variant");
        assert_eq!(rust_variant.extra_fields, vec!["timeout_secs".to_owned()]);
    }

    #[test]
    fn type_mismatch_between_nickel_string_and_rust_int_detected() {
        let nickel_src = r#"
            let JobConfig = {
                id | String,
                retries | String,
            } in
            {}
        "#;
        let rust_src = r#"
            pub struct JobConfig {
                pub id: String,
                pub retries: u32,
            }
        "#;
        let sources = vec![
            (
                SourceLanguage::Nickel,
                "repo-a".to_owned(),
                "job.ncl".to_owned(),
                nickel_src.to_owned(),
            ),
            (
                SourceLanguage::Rust,
                "repo-a".to_owned(),
                "src/job.rs".to_owned(),
                rust_src.to_owned(),
            ),
        ];

        let report = detect_cross_language_schema_drift(&sources, &SchemaDriftConfig::default());
        assert_eq!(report.drifted_groups, 1);
        let group = &report.groups[0];
        assert_eq!(group.alignment, SchemaAlignment::Drifted);
        assert_eq!(group.variants.len(), 1);
        assert_eq!(
            group.variants[0].type_mismatches,
            vec![FieldMismatch {
                field: "retries".to_owned(),
                expected_type: CanonicalFieldType::String,
                actual_type: CanonicalFieldType::Int,
                expected_optional: false,
                actual_optional: false,
            }]
        );
    }

    #[test]
    fn rust_serde_rename_skip_and_cfg_test_honored() {
        let rust_src = r#"
            #[derive(serde::Serialize)]
            #[serde(rename_all = "kebab-case")]
            pub struct ServiceSpec {
                #[serde(rename = "serviceName")]
                pub name: String,
                pub max_connections: u32,
                #[serde(skip)]
                pub internal_handle: usize,
            }

            #[cfg(test)]
            mod tests {
                pub struct ServiceSpec {
                    pub bogus_a: String,
                    pub bogus_b: String,
                }
            }
        "#;
        let ts_src = r#"
            export interface ServiceSpec {
                serviceName: string;
                maxConnections: number;
            }
        "#;

        let sources = vec![
            (
                SourceLanguage::Rust,
                "svc".to_owned(),
                "src/spec.rs".to_owned(),
                rust_src.to_owned(),
            ),
            (
                SourceLanguage::TypeScript,
                "web".to_owned(),
                "src/spec.ts".to_owned(),
                ts_src.to_owned(),
            ),
        ];

        let report = detect_cross_language_schema_drift(&sources, &SchemaDriftConfig::default());
        assert_eq!(report.schemas_extracted, 2);
        assert_eq!(report.aligned_groups, 1);
        assert_eq!(report.drifted_groups, 0);
        assert_eq!(report.groups[0].alignment, SchemaAlignment::Aligned);
    }

    #[test]
    fn report_is_byte_identical_regardless_of_input_order() {
        let sources = vec![
            (
                SourceLanguage::TypeScript,
                "ui".to_owned(),
                "src/a.ts".to_owned(),
                "export interface Alpha { id: string; count: number; extraFlag: boolean; }\n\
                 export interface Beta { key: string; enabled: boolean; }\n"
                    .to_owned(),
            ),
            (
                SourceLanguage::Rust,
                "core".to_owned(),
                "src/a.rs".to_owned(),
                "pub struct Alpha { pub id: String, pub count: u32 }\n\
                 pub struct Beta { pub key: String, pub enabled: bool }\n"
                    .to_owned(),
            ),
            (
                SourceLanguage::Nickel,
                "schemas".to_owned(),
                "a.ncl".to_owned(),
                "let Alpha = { id | String, count | Number } in\n\
                 let Beta = { key | String, enabled | Bool } in\n{}\n"
                    .to_owned(),
            ),
        ];

        let reversed: Vec<_> = sources.iter().rev().cloned().collect();
        let fwd = detect_cross_language_schema_drift(&sources, &SchemaDriftConfig::default());
        let rev = detect_cross_language_schema_drift(&reversed, &SchemaDriftConfig::default());

        assert_eq!(fwd.drifted_groups, 1);
        assert_eq!(fwd.aligned_groups, 1);
        // Drifted group (Alpha) must sort before aligned group (Beta).
        assert_eq!(fwd.groups[0].schema_name, "Alpha");
        assert_eq!(fwd.groups[1].schema_name, "Beta");

        let fwd_json = serde_json::to_string(&fwd).expect("serialize fwd");
        let rev_json = serde_json::to_string(&rev).expect("serialize rev");
        assert_eq!(fwd_json, rev_json);
    }

    #[test]
    fn typescript_nullable_unions_and_nickel_default_mark_optional() {
        let nickel_src = r#"
            let CacheEntry = {
                key | String,
                ttl_secs | doc "Time to live" | Number | default = 60,
                labels | Array String | optional,
            } in
            {}
        "#;
        let ts_src = r#"
            export interface CacheEntry {
                readonly key: string
                ttlSecs: number | null
                labels: Array<string> | undefined
            }
        "#;
        let rust_src = r#"
            pub struct CacheEntry {
                pub key: String,
                pub ttl_secs: Option<u64>,
                pub labels: Option<Vec<String>>,
            }
        "#;

        let sources = vec![
            (
                SourceLanguage::Nickel,
                "r".to_owned(),
                "cache.ncl".to_owned(),
                nickel_src.to_owned(),
            ),
            (
                SourceLanguage::TypeScript,
                "r".to_owned(),
                "cache.ts".to_owned(),
                ts_src.to_owned(),
            ),
            (
                SourceLanguage::Rust,
                "r".to_owned(),
                "cache.rs".to_owned(),
                rust_src.to_owned(),
            ),
        ];

        let report = detect_cross_language_schema_drift(&sources, &SchemaDriftConfig::default());
        assert_eq!(report.aligned_groups, 1);
        assert_eq!(report.drifted_groups, 0);
    }

    #[test]
    fn canonical_name_normalization_handles_acronyms_and_separators() {
        assert_eq!(canonical_field_name("timeout_secs"), "timeout_secs");
        assert_eq!(canonical_field_name("timeoutSecs"), "timeout_secs");
        assert_eq!(canonical_field_name("timeout-secs"), "timeout_secs");
        assert_eq!(canonical_field_name("TimeoutSecs"), "timeout_secs");
        assert_eq!(canonical_field_name("httpURL"), "http_url");
        assert_eq!(canonical_field_name("HTTPUrl"), "http_url");
        assert_eq!(canonical_field_name("r#type"), "type");
    }

    #[test]
    fn rust_and_lean_structures_align_and_detect_drift() {
        let rust_src = r#"
            pub struct FunctionId {
                pub crate_name: String,
                pub modules: Vec<String>,
                pub namespace: String,
                pub version: Option<u32>,
            }
        "#;
        let lean_aligned = "\
namespace Vermilion.Ir
structure FunctionId where
  crateName : String
  modules : Array String
  «namespace» : String
  version : Option Nat
  deriving Repr, BEq
end Vermilion.Ir
";
        let aligned = detect_cross_language_schema_drift(
            &[
                (
                    SourceLanguage::Rust,
                    "vermilion".to_owned(),
                    "src/model.rs".to_owned(),
                    rust_src.to_owned(),
                ),
                (
                    SourceLanguage::Lean,
                    "vermilion".to_owned(),
                    "lean/Vermilion/Ir/Ast.lean".to_owned(),
                    lean_aligned.to_owned(),
                ),
            ],
            &SchemaDriftConfig::default(),
        );
        assert_eq!(aligned.schemas_extracted, 2);
        assert_eq!(aligned.aligned_groups, 1);
        assert_eq!(aligned.drifted_groups, 0);

        let lean_drifted = "\
structure FunctionId where
  crateName : String
  modules : Array String
  «namespace» : Nat
";
        let drifted = detect_cross_language_schema_drift(
            &[
                (
                    SourceLanguage::Rust,
                    "vermilion".to_owned(),
                    "src/model.rs".to_owned(),
                    rust_src.to_owned(),
                ),
                (
                    SourceLanguage::Lean,
                    "vermilion".to_owned(),
                    "lean/Vermilion/Ir/Ast.lean".to_owned(),
                    lean_drifted.to_owned(),
                ),
            ],
            &SchemaDriftConfig::default(),
        );
        assert_eq!(drifted.drifted_groups, 1);
        let variant = &drifted.groups[0].variants[0];
        assert_eq!(variant.language, SourceLanguage::Lean);
        assert_eq!(variant.missing_fields, vec!["version".to_owned()]);
        assert_eq!(variant.type_mismatches.len(), 1);
        assert_eq!(variant.type_mismatches[0].field, "namespace");
    }

    #[test]
    fn rust_enum_and_lean_inductive_align_and_detect_adt_drift() {
        let rust_src = r#"
            pub enum Ty {
                Int,
                Prop,
                Seq(Box<Ty>),
                Map { key: Box<Ty>, value: Box<Ty> },
            }
        "#;
        let lean_aligned = "\
inductive Ty where
  | int
  | prop
  | seq (elem : Ty)
  | map (key value : Ty)
  deriving Repr, BEq
";
        let aligned = detect_cross_language_schema_drift(
            &[
                (
                    SourceLanguage::Rust,
                    "vermilion".to_owned(),
                    "src/model.rs".to_owned(),
                    rust_src.to_owned(),
                ),
                (
                    SourceLanguage::Lean,
                    "vermilion".to_owned(),
                    "lean/Vermilion/Ir/Ast.lean".to_owned(),
                    lean_aligned.to_owned(),
                ),
            ],
            &SchemaDriftConfig::default(),
        );
        assert_eq!(aligned.aligned_groups, 1);
        assert_eq!(aligned.drifted_groups, 0);
        assert_eq!(aligned.groups[0].kind, SchemaKind::Enum);

        let lean_drifted = "\
inductive Ty where
  | int
  | prop
  | seq (elem : String)
  | extraCtor
";
        let drifted = detect_cross_language_schema_drift(
            &[
                (
                    SourceLanguage::Rust,
                    "vermilion".to_owned(),
                    "src/model.rs".to_owned(),
                    rust_src.to_owned(),
                ),
                (
                    SourceLanguage::Lean,
                    "vermilion".to_owned(),
                    "lean/Vermilion/Ir/Ast.lean".to_owned(),
                    lean_drifted.to_owned(),
                ),
            ],
            &SchemaDriftConfig::default(),
        );
        assert_eq!(drifted.drifted_groups, 1);
        let v = &drifted.groups[0].variants[0];
        assert_eq!(v.missing_fields, vec!["map".to_owned()]);
        assert_eq!(v.extra_fields, vec!["extra_ctor".to_owned()]);
        assert_eq!(v.type_mismatches.len(), 1);
        assert_eq!(v.type_mismatches[0].field, "seq");
    }

    #[test]
    fn rust_serde_default_and_tuples_align_with_lean_defaults_and_products() {
        let rust_src = r#"
#[derive(serde::Serialize, serde::Deserialize)]
pub struct ObligationRecord {
    pub name: String,
    #[serde(default)]
    pub lean_file: String,
    pub bindings: Vec<(String, Ty)>,
}
"#;
        let lean_src = r#"
structure ObligationRecord where
  name : String
  leanFile : String := ""
  bindings : Array (String × Ty)
"#;
        let report = detect_cross_language_schema_drift(
            &[
                (
                    SourceLanguage::Rust,
                    "vermilion".to_owned(),
                    "src/project.rs".to_owned(),
                    rust_src.to_owned(),
                ),
                (
                    SourceLanguage::Lean,
                    "vermilion".to_owned(),
                    "lean/Render.lean".to_owned(),
                    lean_src.to_owned(),
                ),
            ],
            &SchemaDriftConfig::default(),
        );
        assert_eq!(report.aligned_groups, 1, "{report:?}");
        assert_eq!(report.drifted_groups, 0, "{report:?}");
    }

    #[test]
    fn verus_spec_fn_aligns_with_lean_model_and_detects_arity_or_type_drift() {
        let verus_src = r#"
verus! {
    pub open spec fn proportion_entries_spec(cap: nat, pct: nat) -> nat {
        (cap * pct) / 100
    }

    pub open spec fn check_bounds_spec(cap: nat, pct: nat) -> bool {
        pct <= 100 && cap >= 0
    }
}
"#;
        let lean_src = r#"
def proportionEntriesSpec (capacity : Nat) (proportion : Nat) : Nat :=
  (capacity * proportion) / 100

def checkBoundsSpec (capacity : Nat) (label : String) : Bool :=
  capacity == 0 && label == ""
"#;
        let report = detect_cross_language_schema_drift(
            &[
                (
                    SourceLanguage::Rust,
                    "bounded-cache".to_owned(),
                    "verification/bounds_proofs.rs".to_owned(),
                    verus_src.to_owned(),
                ),
                (
                    SourceLanguage::Lean,
                    "bounded-cache".to_owned(),
                    "lean/BoundsModel.lean".to_owned(),
                    lean_src.to_owned(),
                ),
            ],
            &SchemaDriftConfig::default(),
        );
        assert_eq!(report.cross_language_groups, 2, "{report:?}");
        assert_eq!(report.aligned_groups, 1, "{report:?}");
        assert_eq!(report.drifted_groups, 1, "{report:?}");
        let drifted = report
            .groups
            .iter()
            .find(|g| g.alignment == SchemaAlignment::Drifted)
            .expect("drifted spec fn");
        assert_eq!(drifted.kind, SchemaKind::SpecFn);
        assert_eq!(drifted.variants[0].type_mismatches[0].field, "param_1");
    }
}
