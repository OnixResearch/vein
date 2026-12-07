//! Structural type-shape fingerprinting for `struct`, `enum`, and `trait` declarations.
//!
//! A shape ignores the declaration's own name, visibility, derives, and doc
//! comments, and canonicalizes:
//! - self references (`Self` or the type's own identifier) to `$SELF`;
//! - generic type/const parameters to `$G0`, `$G1`, ... and lifetimes to `'$L0`, ...
//!   (trait method generics to `$M0`, ... and `'$N0`, ...);
//! - member order: named fields, enum variants, and trait items are sorted, so
//!   reordered-but-identical declarations match. Tuple fields keep their order.
//!
//! `serde` attributes are part of the shape because they change the wire format.
//!
//! Non-generic `type Alias = Target;` aliases are expanded in top-level declarations, so
//! `struct A { id: UserId }` (`type UserId = String;`) and `struct B { id: String }` share
//! one shape. Declarations nested in modules or function bodies are not expanded because
//! their scope may shadow file-level aliases.

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use syn::punctuated::Punctuated;
use syn::visit::Visit;

use crate::normalize::TypeDeclKind;
use crate::scope::has_test_attr;
use crate::semantic;

/// Canonical structural fingerprint of one `struct`, `enum`, or `trait`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TypeShape {
    pub kind: TypeDeclKind,
    pub name: String,
    pub line: usize,
    pub is_test: bool,
    /// Fields, variants, or trait items. Downstream should ignore trivial shapes (`< 2`).
    pub member_count: usize,
    /// Container serde attributes, then member ones as `member.attr`.
    pub serde_attrs: Vec<String>,
    pub canonical_signature: String,
    pub shape_blake3: String,
}

/// Extract the structural shape of every `struct`, `enum`, and `trait` in `file`,
/// including those nested in inline modules and function bodies. File-local type aliases
/// are resolved first.
pub fn extract_type_shapes(file: &syn::File) -> Vec<TypeShape> {
    extract_type_shapes_with_aliases(file, &BTreeMap::new())
}

/// [`extract_type_shapes`] with additional known aliases (e.g. crate-wide ones from
/// [`crate::semantic::SemanticOracle::aliases`]). File-local aliases take precedence, and
/// supplied aliases named like a type declared at the file's top level are ignored.
pub fn extract_type_shapes_with_aliases(
    file: &syn::File,
    aliases: &BTreeMap<String, String>,
) -> Vec<TypeShape> {
    let mut resolved: BTreeMap<String, String> = aliases.clone();
    for item in &file.items {
        let declared = match item {
            syn::Item::Struct(s) => &s.ident,
            syn::Item::Enum(e) => &e.ident,
            syn::Item::Union(u) => &u.ident,
            syn::Item::Trait(t) => &t.ident,
            syn::Item::Type(t) => &t.ident,
            _ => continue,
        };
        resolved.remove(&declared.to_string());
    }
    resolved.extend(semantic::collect_type_aliases(file));
    let mut visitor = ShapeVisitor {
        in_test_cfg: 0,
        nested: 0,
        aliases: &resolved,
        shapes: Vec::new(),
    };
    visitor.visit_file(file);
    visitor.shapes
}

static NO_ALIASES: BTreeMap<String, String> = BTreeMap::new();

struct ShapeVisitor<'a> {
    in_test_cfg: usize,
    /// Depth inside modules, functions, impls, and trait bodies.
    nested: usize,
    aliases: &'a BTreeMap<String, String>,
    shapes: Vec<TypeShape>,
}

impl ShapeVisitor<'_> {
    fn in_test_scope(&mut self, attrs: &[syn::Attribute], f: impl FnOnce(&mut Self)) {
        let is_test = has_test_attr(attrs);
        self.in_test_cfg += usize::from(is_test);
        self.nested += 1;
        f(self);
        self.nested -= 1;
        self.in_test_cfg -= usize::from(is_test);
    }

    /// Aliases visible to a declaration at the current depth.
    fn scope_aliases(&self) -> &BTreeMap<String, String> {
        if self.nested == 0 { self.aliases } else { &NO_ALIASES }
    }

    fn push(&mut self, ident: &syn::Ident, attrs: &[syn::Attribute], shape: Shape) {
        let is_test = self.in_test_cfg > 0 || has_test_attr(attrs);
        self.shapes.push(TypeShape {
            kind: shape.kind,
            name: ident.to_string(),
            line: ident.span().start().line,
            is_test,
            member_count: shape.member_count,
            serde_attrs: shape.serde_attrs,
            shape_blake3: blake3::hash(shape.signature.as_bytes()).to_hex().to_string(),
            canonical_signature: shape.signature,
        });
    }
}

impl<'ast> Visit<'ast> for ShapeVisitor<'_> {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        self.in_test_scope(&node.attrs, |v| syn::visit::visit_item_mod(v, node));
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        self.in_test_scope(&node.attrs, |v| syn::visit::visit_item_fn(v, node));
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        self.in_test_scope(&node.attrs, |v| syn::visit::visit_item_impl(v, node));
    }

    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        let shape = struct_shape(node, self.scope_aliases());
        self.push(&node.ident, &node.attrs, shape);
    }

    fn visit_item_enum(&mut self, node: &'ast syn::ItemEnum) {
        let shape = enum_shape(node, self.scope_aliases());
        self.push(&node.ident, &node.attrs, shape);
    }

    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        let shape = trait_shape(node, self.scope_aliases());
        self.push(&node.ident, &node.attrs, shape);
        // Default method bodies may declare nested types.
        self.in_test_scope(&node.attrs, |v| syn::visit::visit_item_trait(v, node));
    }
}

struct Shape {
    kind: TypeDeclKind,
    member_count: usize,
    serde_attrs: Vec<String>,
    signature: String,
}

/// One canonicalized member (field, variant, or trait item).
struct Member {
    key: String,
    repr: String,
    serde: Vec<String>,
}

/// Identifier renaming context for one declaration.
#[derive(Clone)]
struct Canon<'a> {
    self_name: String,
    types: BTreeMap<String, String>,
    lifetimes: BTreeMap<String, String>,
    aliases: &'a BTreeMap<String, String>,
}

impl<'a> Canon<'a> {
    fn new(
        self_name: &syn::Ident,
        generics: &syn::Generics,
        aliases: &'a BTreeMap<String, String>,
    ) -> Self {
        let mut canon = Self {
            self_name: self_name.to_string(),
            types: BTreeMap::new(),
            lifetimes: BTreeMap::new(),
            aliases,
        };
        canon.bind_generics(generics, "$G", "$L");
        canon
    }

    fn bind_generics(&mut self, generics: &syn::Generics, ty_prefix: &str, lt_prefix: &str) {
        let (mut n_ty, mut n_lt) = (0usize, 0usize);
        for param in &generics.params {
            match param {
                syn::GenericParam::Type(t) => {
                    self.types.insert(t.ident.to_string(), format!("{ty_prefix}{n_ty}"));
                    n_ty += 1;
                }
                syn::GenericParam::Const(c) => {
                    self.types.insert(c.ident.to_string(), format!("{ty_prefix}{n_ty}"));
                    n_ty += 1;
                }
                syn::GenericParam::Lifetime(l) => {
                    self.lifetimes
                        .insert(l.lifetime.ident.to_string(), format!("{lt_prefix}{n_lt}"));
                    n_lt += 1;
                }
            }
        }
    }

    fn render<T: ToTokens>(&self, node: &T) -> String {
        let mut stream = node.to_token_stream();
        if !self.aliases.is_empty() {
            let mut shadowed: BTreeSet<String> = self.types.keys().cloned().collect();
            shadowed.insert(self.self_name.clone());
            shadowed.insert("Self".to_owned());
            stream = semantic::expand_type_aliases(stream, self.aliases, &shadowed);
        }
        let mut out = Vec::new();
        self.walk(stream, &mut out);
        out.join(" ")
    }

    fn walk(&self, stream: TokenStream, out: &mut Vec<String>) {
        let mut after_quote = false;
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
                    self.walk(g.stream(), out);
                    if !close.is_empty() {
                        out.push(close.to_owned());
                    }
                    after_quote = false;
                }
                TokenTree::Ident(id) => {
                    let s = id.to_string();
                    if after_quote {
                        // Lifetime `'a`: the quote was already emitted.
                        let renamed = self.lifetimes.get(&s).map_or(s.as_str(), String::as_str);
                        if let Some(tick) = out.last_mut() {
                            tick.push_str(renamed);
                        }
                    } else if s == "Self" || s == self.self_name {
                        out.push("$SELF".to_owned());
                    } else {
                        out.push(self.types.get(&s).cloned().unwrap_or(s));
                    }
                    after_quote = false;
                }
                TokenTree::Punct(p) => {
                    after_quote = p.as_char() == '\'';
                    out.push(p.as_char().to_string());
                }
                TokenTree::Literal(lit) => {
                    out.push(lit.to_string());
                    after_quote = false;
                }
            }
        }
    }

    fn header(&self, generics: &syn::Generics) -> String {
        let params = if generics.params.is_empty() {
            String::new()
        } else {
            format!("<{}>", self.render(&generics.params))
        };
        match &generics.where_clause {
            Some(w) => format!("{params} {}", self.render(w)),
            None => params,
        }
    }
}

/// Each `#[serde(...)]` entry rendered as compact tokens, in source order.
fn serde_entries(attrs: &[syn::Attribute]) -> Vec<String> {
    let mut out = Vec::new();
    for attr in attrs.iter().filter(|a| a.path().is_ident("serde")) {
        match attr.parse_args_with(Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated) {
            Ok(metas) => out.extend(metas.iter().map(compact)),
            Err(_) => out.push(compact(&attr.meta)),
        }
    }
    out
}

fn compact<T: ToTokens>(node: &T) -> String {
    node.to_token_stream().to_string().replace(' ', "")
}

fn serde_suffix(serde: &[String]) -> String {
    if serde.is_empty() {
        String::new()
    } else {
        format!("#serde[{}]", serde.join(","))
    }
}

/// Canonical field list: named fields sorted, tuple fields in order.
fn fields_repr(fields: &syn::Fields, canon: &Canon) -> (String, Vec<Member>) {
    let mut members: Vec<Member> = fields
        .iter()
        .enumerate()
        .map(|(i, field)| {
            let ty = canon.render(&field.ty);
            let serde = serde_entries(&field.attrs);
            let key = field
                .ident
                .as_ref()
                .map_or_else(|| i.to_string(), ToString::to_string);
            let repr = match &field.ident {
                Some(name) => format!("{name}:{ty}{}", serde_suffix(&serde)),
                None => format!("{ty}{}", serde_suffix(&serde)),
            };
            Member { key, repr, serde }
        })
        .collect();
    let body = match fields {
        syn::Fields::Named(_) => {
            members.sort_by(|a, b| a.repr.cmp(&b.repr));
            format!("{{{}}}", join_reprs(&members))
        }
        syn::Fields::Unnamed(_) => format!("({})", join_reprs(&members)),
        syn::Fields::Unit => ";".to_owned(),
    };
    (body, members)
}

fn join_reprs(members: &[Member]) -> String {
    members.iter().map(|m| m.repr.as_str()).collect::<Vec<_>>().join(",")
}

fn finish(kind: TypeDeclKind, prefix: String, container: Vec<String>, members: &[Member]) -> Shape {
    let signature = format!("{prefix}{}", serde_suffix(&container));
    let mut serde_attrs = container;
    for member in members {
        serde_attrs.extend(member.serde.iter().map(|s| format!("{}.{s}", member.key)));
    }
    Shape {
        kind,
        member_count: members.len(),
        signature,
        serde_attrs,
    }
}

fn struct_shape(node: &syn::ItemStruct, aliases: &BTreeMap<String, String>) -> Shape {
    let canon = Canon::new(&node.ident, &node.generics, aliases);
    let (body, members) = fields_repr(&node.fields, &canon);
    let prefix = format!("struct{}{body}", canon.header(&node.generics));
    finish(TypeDeclKind::Struct, prefix, serde_entries(&node.attrs), &members)
}

fn enum_shape(node: &syn::ItemEnum, aliases: &BTreeMap<String, String>) -> Shape {
    let canon = Canon::new(&node.ident, &node.generics, aliases);
    let mut members: Vec<Member> = node
        .variants
        .iter()
        .map(|variant| {
            let (fields, _) = fields_repr(&variant.fields, &canon);
            let fields = if matches!(variant.fields, syn::Fields::Unit) {
                String::new()
            } else {
                fields
            };
            let discriminant = variant
                .discriminant
                .as_ref()
                .map(|(_, expr)| format!("={}", canon.render(expr)))
                .unwrap_or_default();
            let serde = serde_entries(&variant.attrs);
            Member {
                key: variant.ident.to_string(),
                repr: format!("{}{fields}{discriminant}{}", variant.ident, serde_suffix(&serde)),
                serde,
            }
        })
        .collect();
    members.sort_by(|a, b| a.repr.cmp(&b.repr));
    let prefix = format!(
        "enum{}{{{}}}",
        canon.header(&node.generics),
        join_reprs(&members)
    );
    finish(TypeDeclKind::Enum, prefix, serde_entries(&node.attrs), &members)
}

fn trait_shape(node: &syn::ItemTrait, aliases: &BTreeMap<String, String>) -> Shape {
    let canon = Canon::new(&node.ident, &node.generics, aliases);
    let mut members: Vec<Member> = node
        .items
        .iter()
        .map(|item| trait_member(item, &canon))
        .collect();
    members.sort_by(|a, b| a.repr.cmp(&b.repr));
    let supertraits = if node.supertraits.is_empty() {
        String::new()
    } else {
        format!(":{}", canon.render(&node.supertraits))
    };
    let unsafety = if node.unsafety.is_some() { "unsafe " } else { "" };
    let prefix = format!(
        "{unsafety}trait{}{supertraits}{{{}}}",
        canon.header(&node.generics),
        join_reprs(&members)
    );
    finish(TypeDeclKind::Trait, prefix, Vec::new(), &members)
}

fn trait_member(item: &syn::TraitItem, canon: &Canon) -> Member {
    let (key, repr) = match item {
        syn::TraitItem::Fn(f) => {
            let mut method_canon = canon.clone();
            method_canon.bind_generics(&f.sig.generics, "$M", "$N");
            (f.sig.ident.to_string(), method_signature(&f.sig, &method_canon))
        }
        syn::TraitItem::Type(t) => {
            let mut ty_canon = canon.clone();
            ty_canon.bind_generics(&t.generics, "$M", "$N");
            let bounds = if t.bounds.is_empty() {
                String::new()
            } else {
                format!(":{}", ty_canon.render(&t.bounds))
            };
            (
                t.ident.to_string(),
                format!("type {}{}{bounds}", t.ident, ty_canon.header(&t.generics)),
            )
        }
        syn::TraitItem::Const(c) => (
            c.ident.to_string(),
            format!("const {}:{}", c.ident, canon.render(&c.ty)),
        ),
        other => (String::new(), canon.render(other)),
    };
    Member {
        key,
        repr,
        serde: Vec::new(),
    }
}

fn method_signature(sig: &syn::Signature, canon: &Canon) -> String {
    let mut qualifiers = String::new();
    for (present, word) in [
        (sig.constness.is_some(), "const "),
        (sig.asyncness.is_some(), "async "),
        (sig.unsafety.is_some(), "unsafe "),
    ] {
        if present {
            qualifiers.push_str(word);
        }
    }
    let inputs: Vec<String> = sig
        .inputs
        .iter()
        .map(|arg| match arg {
            syn::FnArg::Receiver(r) => canon.render(r),
            syn::FnArg::Typed(pt) => canon.render(&pt.ty),
        })
        .collect();
    let output = match &sig.output {
        syn::ReturnType::Default => String::new(),
        syn::ReturnType::Type(_, ty) => format!("->{}", canon.render(ty)),
    };
    format!(
        "{qualifiers}fn {}{}({}){output}",
        sig.ident,
        canon.header(&sig.generics),
        inputs.join(",")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shapes(src: &str) -> Vec<TypeShape> {
        extract_type_shapes(&syn::parse_file(src).expect("test source parses"))
    }

    fn pair(src: &str) -> (TypeShape, TypeShape) {
        let mut s = shapes(src);
        assert_eq!(s.len(), 2, "{src}");
        let second = s.remove(1);
        (s.remove(0), second)
    }

    #[test]
    fn renamed_structs_with_reordered_fields_match() {
        let (a, b) = pair(
            "pub struct UserDto { id: u64, name: String, tags: Vec<String> }
             struct Account { tags: Vec<String>, id: u64, name: String }",
        );
        assert_eq!(a.shape_blake3, b.shape_blake3);
        assert_eq!(a.canonical_signature, "struct{id:u64,name:String,tags:Vec < String >}");
        assert_eq!(a.member_count, 3);
        assert_eq!(a.kind, TypeDeclKind::Struct);
    }

    #[test]
    fn same_name_different_shape_differs() {
        let a = shapes("struct Config { path: String, retries: u32 }");
        let b = shapes("struct Config { path: String, retries: u64 }");
        let c = shapes("struct Config { path: String, attempts: u32 }");
        assert_ne!(a[0].shape_blake3, b[0].shape_blake3);
        assert_ne!(a[0].shape_blake3, c[0].shape_blake3);
    }

    #[test]
    fn recursive_self_references_normalize() {
        let (a, b) = pair(
            "struct NodeA { val: u32, next: Option<Box<NodeA>> }
             struct NodeB { next: Option<Box<Self>>, val: u32 }",
        );
        assert_eq!(a.shape_blake3, b.shape_blake3);
        assert!(a.canonical_signature.contains("$SELF"));

        let (e, f) = pair(
            "enum ExprA { Lit(i64), Add(Box<ExprA>, Box<ExprA>), Neg { inner: Box<Self> } }
             enum ExprB { Neg { inner: Box<ExprB> }, Add(Box<Self>, Box<ExprB>), Lit(i64) }",
        );
        assert_eq!(e.shape_blake3, f.shape_blake3);
        assert_eq!(e.member_count, 3);
        assert_eq!(e.kind, TypeDeclKind::Enum);
    }

    #[test]
    fn tuple_struct_field_order_matters() {
        let (a, b) = pair("struct P(u8, String); struct Q(String, u8);");
        assert_ne!(a.shape_blake3, b.shape_blake3);
    }

    #[test]
    fn renamed_traits_match_and_method_shapes_matter() {
        let (a, b) = pair(
            "trait Shape: Clone { type Unit; fn area(&self) -> f64; fn scale(&mut self, k: f64) -> Box<dyn Shape> { todo!() } fn merge<T: Into<f64>>(&self, other: &Self, t: T); }
             trait Figure: Clone { fn merge<U: Into<f64>>(&self, that: &Figure, u: U); fn scale(&mut self, factor: f64) -> Box<dyn Figure>; type Unit; fn area(&self) -> f64; }",
        );
        assert_eq!(a.shape_blake3, b.shape_blake3, "{}\n{}", a.canonical_signature, b.canonical_signature);
        assert_eq!(a.member_count, 4);

        let (c, d) = pair(
            "trait Store { fn get(&self, k: &str) -> Option<String>; }
             trait Cache { fn get(&self, k: &str) -> Option<Vec<u8>>; }",
        );
        assert_ne!(c.shape_blake3, d.shape_blake3);
    }

    #[test]
    fn generic_parameters_are_canonicalized() {
        let (a, b) = pair(
            "struct Wrapper<'a, T: Clone> { inner: &'a T, n: usize }
             struct Holder<'b, U: Clone> { n: usize, inner: &'b U }",
        );
        assert_eq!(a.shape_blake3, b.shape_blake3);
        assert!(a.canonical_signature.contains("'$L0"), "{}", a.canonical_signature);
        let (c, d) = pair("struct W<T> { x: T, y: u8 } struct V<T> { x: u8, y: T }");
        assert_ne!(c.shape_blake3, d.shape_blake3);
    }

    #[test]
    fn serde_attributes_are_recorded_and_shape_relevant() {
        let src = r#"
            #[derive(Serialize)]
            #[serde(rename_all = "kebab-case", tag = "type")]
            struct A { #[serde(rename = "ID")] id: u64, name: String }
            #[serde(rename_all = "snake_case", tag = "type")]
            struct B { #[serde(rename = "ID")] id: u64, name: String }
        "#;
        let (a, b) = pair(src);
        assert_eq!(
            a.serde_attrs,
            vec![
                "rename_all=\"kebab-case\"".to_owned(),
                "tag=\"type\"".to_owned(),
                "id.rename=\"ID\"".to_owned(),
            ]
        );
        assert_ne!(a.shape_blake3, b.shape_blake3);

        let (plain, untagged) = pair("enum E { X(u8), Y } #[serde(untagged)] enum F { X(u8), Y }");
        assert_ne!(plain.shape_blake3, untagged.shape_blake3);
        assert_eq!(untagged.serde_attrs, vec!["untagged".to_owned()]);
    }

    #[test]
    fn struct_enum_and_trait_do_not_collide() {
        let s = shapes("struct A; enum B {} trait C {}");
        assert_eq!(s.len(), 3);
        assert_ne!(s[0].shape_blake3, s[1].shape_blake3);
        assert_ne!(s[1].shape_blake3, s[2].shape_blake3);
        assert!(s.iter().all(|t| t.member_count == 0));
    }

    #[test]
    fn test_context_and_nested_types_are_found() {
        let s = shapes(
            "mod outer { pub struct Inner { a: u8, b: u8 } }
             fn f() { struct Local { a: u8, b: u8 } }
             #[cfg(test)] mod tests { struct Fixture { a: u8, b: u8 } }
             #[cfg(test)] struct Direct { a: u8 }",
        );
        let by_name = |n: &str| s.iter().find(|t| t.name == n).cloned().expect("shape present");
        assert!(!by_name("Inner").is_test);
        assert!(!by_name("Local").is_test);
        assert!(by_name("Fixture").is_test);
        assert!(by_name("Direct").is_test);
        assert_eq!(by_name("Inner").shape_blake3, by_name("Fixture").shape_blake3);
    }

    #[test]
    fn file_local_aliases_share_shape_with_their_targets() {
        let s = shapes(
            "type UserId = String;
             type Ids = Vec<UserId>;
             struct A { id: UserId, all: Ids, n: u8 }
             struct B { id: String, all: Vec<String>, n: u8 }
             enum E { Got(UserId), None }
             enum F { Got(String), None }",
        );
        let by_name = |n: &str| s.iter().find(|t| t.name == n).cloned().expect("shape present");
        assert_eq!(by_name("A").shape_blake3, by_name("B").shape_blake3);
        assert_eq!(
            by_name("A").canonical_signature,
            "struct{all:Vec < String >,id:String,n:u8}"
        );
        assert_eq!(by_name("E").shape_blake3, by_name("F").shape_blake3);
    }

    #[test]
    fn aliases_respect_paths_generics_and_nested_scopes() {
        let s = shapes(
            "type Id = u64;
             struct Plain { a: other::Id, b: u8 }
             struct Generic<Id> { a: Id, b: u8 }
             mod inner { type Id = u8; pub struct Nested { a: Id, b: u8 } }",
        );
        let by_name = |n: &str| s.iter().find(|t| t.name == n).cloned().expect("shape present");
        let plain = by_name("Plain").canonical_signature;
        assert!(plain.contains("other : : Id") && !plain.contains("u64"), "{plain}");
        assert!(by_name("Generic").canonical_signature.contains("a:$G0"));
        assert!(by_name("Nested").canonical_signature.contains("a:Id"));
    }

    #[test]
    fn supplied_aliases_resolve_cross_file_and_yield_to_local_declarations() {
        let ids = syn::parse_file("pub type UserId = String;").expect("parses");
        let user = syn::parse_file("use crate::ids::UserId; struct A { id: UserId, n: u8 }")
            .expect("parses");
        let plain = syn::parse_file("struct B { id: String, n: u8 }").expect("parses");
        let oracle = crate::semantic::SemanticOracle::from_files([
            ("src/ids.rs", &ids),
            ("src/user.rs", &user),
            ("src/plain.rs", &plain),
        ]);
        let a = extract_type_shapes_with_aliases(&user, oracle.aliases());
        let b = extract_type_shapes_with_aliases(&plain, oracle.aliases());
        assert_eq!(a[0].shape_blake3, b[0].shape_blake3);
        // Without the oracle, the alias is opaque.
        assert_ne!(extract_type_shapes(&user)[0].shape_blake3, b[0].shape_blake3);

        let shadow = syn::parse_file("struct UserId(u8); struct C { id: UserId, n: u8 }")
            .expect("parses");
        let c = extract_type_shapes_with_aliases(&shadow, oracle.aliases());
        assert_ne!(c[1].shape_blake3, b[0].shape_blake3);
    }
}
