//! Alpha-normalizing Rust AST extractor powered by `syn`.
//!
//! Strips comments/doc-attrs, normalizes string/numeric literals and local
//! variable bindings (`$v0`, `$v1`, ...) while preserving Rust keywords,
//! operators, and structural control-flow tokens so renamed-variable clones
//! produce identical normalized token streams.

use std::collections::HashMap;
use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use syn::visit::Visit;

/// Granularity of an extracted code unit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum UnitKind {
    Function,
    Method,
    File,
}

/// Kind of a declared domain type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum TypeDeclKind {
    Struct,
    Enum,
    Trait,
}

/// One extracted, alpha-normalized code unit ready for shingle indexing.
#[derive(Debug, Clone)]
pub struct ExtractedUnit {
    pub kind: UnitKind,
    pub symbol_name: String,
    pub start_line: usize,
    pub end_line: usize,
    pub line_count: usize,
    pub normalized_tokens: Vec<String>,
    pub blake3_hex: String,
}

/// One declared domain type (`struct`, `enum`, or `trait`).
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct TypeDecl {
    pub kind: TypeDeclKind,
    pub name: String,
    pub line: usize,
}

/// Result of parsing and extracting one Rust source file.
#[derive(Debug, Clone)]
pub struct FileExtraction {
    pub units: Vec<ExtractedUnit>,
    pub type_decls: Vec<TypeDecl>,
}

const RUST_KEYWORDS: &[&str] = &[
    "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum",
    "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move",
    "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super", "trait", "true",
    "type", "unsafe", "use", "where", "while",
    // Common std types/constructors kept as structural anchors
    "Option", "Some", "None", "Result", "Ok", "Err", "Vec", "String", "str", "Box", "Arc",
    "BTreeMap", "BTreeSet", "HashMap", "HashSet", "Path", "PathBuf", "u8", "u16", "u32", "u64",
    "usize", "i32", "i64", "f32", "f64", "bool",
];

fn is_preserved_ident(s: &str) -> bool {
    RUST_KEYWORDS.contains(&s)
}

/// Alpha-normalize a `TokenStream` into canonical structural tokens.
///
/// Local identifiers (lowercase non-keywords) are mapped in order of first
/// appearance to `$v0`, `$v1`, ...; literals become `$STR` or `$LIT`.
pub fn normalize_token_stream(stream: TokenStream) -> Vec<String> {
    let mut out = Vec::new();
    let mut locals: HashMap<String, String> = HashMap::new();
    walk_tokens(stream, &mut locals, &mut out);
    out
}

fn walk_tokens(stream: TokenStream, locals: &mut HashMap<String, String>, out: &mut Vec<String>) {
    for tt in stream {
        match tt {
            TokenTree::Group(g) => {
                let (open, close) = match g.delimiter() {
                    proc_macro2::Delimiter::Parenthesis => ("(", ")"),
                    proc_macro2::Delimiter::Brace => ("{", "}"),
                    proc_macro2::Delimiter::Bracket => ("[", "]"),
                    proc_macro2::Delimiter::None => ("", ""),
                };
                if !open.is_empty() {
                    out.push(open.to_owned());
                }
                walk_tokens(g.stream(), locals, out);
                if !close.is_empty() {
                    out.push(close.to_owned());
                }
            }
            TokenTree::Ident(id) => {
                let s = id.to_string();
                if is_preserved_ident(&s) {
                    out.push(s);
                } else if s.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                    // Preserve PascalCase type/enum names as semantic anchors
                    out.push(s);
                } else {
                    let next_idx = locals.len();
                    let norm = locals
                        .entry(s)
                        .or_insert_with(|| format!("$v{next_idx}"))
                        .clone();
                    out.push(norm);
                }
            }
            TokenTree::Punct(p) => {
                out.push(p.as_char().to_string());
            }
            TokenTree::Literal(lit) => {
                let s = lit.to_string();
                if s.starts_with('"') || s.starts_with("r\"") || s.starts_with("r#") || s.starts_with("b\"") {
                    out.push("$STR".to_owned());
                } else {
                    out.push("$LIT".to_owned());
                }
            }
        }
    }
}

fn hash_tokens(tokens: &[String]) -> String {
    let mut hasher = blake3::Hasher::new();
    for t in tokens {
        hasher.update(t.as_bytes());
        hasher.update(&[0x1f]);
    }
    hasher.finalize().to_hex().to_string()
}

struct FileVisitor {
    min_fn_tokens: usize,
    current_impl: Option<String>,
    units: Vec<ExtractedUnit>,
    type_decls: Vec<TypeDecl>,
}

impl FileVisitor {
    fn record_fn(&mut self, kind: UnitKind, name: String, tokens: TokenStream, start_line: usize, end_line: usize) {
        let normalized = normalize_token_stream(tokens);
        if normalized.len() < self.min_fn_tokens {
            return;
        }
        let blake3_hex = hash_tokens(&normalized);
        self.units.push(ExtractedUnit {
            kind,
            symbol_name: name,
            start_line,
            end_line,
            line_count: end_line.saturating_sub(start_line) + 1,
            normalized_tokens: normalized,
            blake3_hex,
        });
    }
}

impl<'ast> Visit<'ast> for FileVisitor {
    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        // Strip attributes (doc comments, #[test], etc.) before normalizing body+sig
        let mut stripped = node.clone();
        stripped.attrs.clear();
        let span = node.sig.ident.span();
        let end_line = node.block.brace_token.span.close().end().line;
        self.record_fn(
            UnitKind::Function,
            node.sig.ident.to_string(),
            stripped.to_token_stream(),
            span.start().line,
            end_line.max(span.start().line),
        );
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        let ty_name = node
            .self_ty
            .to_token_stream()
            .to_string()
            .replace(' ', "");
        let prev = self.current_impl.replace(ty_name);
        syn::visit::visit_item_impl(self, node);
        self.current_impl = prev;
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        let mut stripped = node.clone();
        stripped.attrs.clear();
        let span = node.sig.ident.span();
        let end_line = node.block.brace_token.span.close().end().line;
        let name = match &self.current_impl {
            Some(ty) => format!("{ty}::{}", node.sig.ident),
            None => node.sig.ident.to_string(),
        };
        self.record_fn(
            UnitKind::Method,
            name,
            stripped.to_token_stream(),
            span.start().line,
            end_line.max(span.start().line),
        );
    }

    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        self.type_decls.push(TypeDecl {
            kind: TypeDeclKind::Struct,
            name: node.ident.to_string(),
            line: node.ident.span().start().line,
        });
    }

    fn visit_item_enum(&mut self, node: &'ast syn::ItemEnum) {
        self.type_decls.push(TypeDecl {
            kind: TypeDeclKind::Enum,
            name: node.ident.to_string(),
            line: node.ident.span().start().line,
        });
    }

    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        self.type_decls.push(TypeDecl {
            kind: TypeDeclKind::Trait,
            name: node.ident.to_string(),
            line: node.ident.span().start().line,
        });
    }
}

/// Extract function/method units, an optional whole-file unit, and domain type declarations
/// from a parsed `syn::File`.
pub fn extract_syn_file(
    file: &syn::File,
    total_lines: usize,
    min_fn_tokens: usize,
    min_file_tokens: usize,
) -> FileExtraction {
    let mut visitor = FileVisitor {
        min_fn_tokens,
        current_impl: None,
        units: Vec::new(),
        type_decls: Vec::new(),
    };
    visitor.visit_file(file);

    // Build whole-file unit without `use` items or top-level attributes
    let mut file_tokens = TokenStream::new();
    for item in &file.items {
        if !matches!(item, syn::Item::Use(_)) {
            item.to_tokens(&mut file_tokens);
        }
    }
    let normalized_file = normalize_token_stream(file_tokens);
    if normalized_file.len() >= min_file_tokens {
        let blake3_hex = hash_tokens(&normalized_file);
        visitor.units.push(ExtractedUnit {
            kind: UnitKind::File,
            symbol_name: "<file>".to_owned(),
            start_line: 1,
            end_line: total_lines.max(1),
            line_count: total_lines.max(1),
            normalized_tokens: normalized_file,
            blake3_hex,
        });
    }

    FileExtraction {
        units: visitor.units,
        type_decls: visitor.type_decls,
    }
}
