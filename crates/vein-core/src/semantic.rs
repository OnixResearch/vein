//! Pure semantic fact table derived from parsed `syn::File` trees.
//!
//! Everything here is a deterministic function of its syntax-tree inputs (no I/O, no
//! ambient state). The facts are deliberately conservative: when a fact cannot be proven
//! from syntax alone it is simply absent, so callers fall back to their strict behavior.
//!
//! - [`SemanticOracle`]: non-generic `type Alias = Target;` resolution and inherent
//!   method names per type across a set of files.
//! - [`is_safe_inherent_or_prelude_method`] / [`all_called_methods_are_safe`]: whether a
//!   function body only calls methods that never need a non-prelude trait import.
//! - [`infer_literal_types`]: exact primitive types of unsuffixed numeric literals whose
//!   type is fixed by local, syntactically visible context.

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{Delimiter, Group, Spacing, TokenStream, TokenTree};
use quote::ToTokens;
use syn::visit::Visit;

/// Maximum number of alias hops (and nested alias expansions) followed before giving up.
pub const MAX_ALIAS_DEPTH: usize = 16;

/// Source span of a literal: `(start_line, start_col, end_line, end_col)`.
pub type LiteralSpan = (usize, usize, usize, usize);

/// Deterministic semantic facts collected from a set of parsed files.
#[derive(Debug, Clone, Default)]
pub struct SemanticOracle {
    /// File/crate key -> alias name -> rendered target tokens.
    file_aliases: BTreeMap<String, BTreeMap<String, String>>,
    /// Aliases defined identically wherever they appear (conflicting names are dropped).
    aliases: BTreeMap<String, String>,
    /// Type name (last path segment) -> method names from inherent `impl` blocks.
    inherent_methods: BTreeMap<String, BTreeSet<String>>,
}

impl SemanticOracle {
    /// Build the fact table from `(key, file)` pairs, where `key` is a crate/repo prefix
    /// or file path. Entries sharing a key are merged.
    pub fn from_files<'a>(files: impl IntoIterator<Item = (&'a str, &'a syn::File)>) -> Self {
        let mut oracle = Self::default();
        let mut conflicting = BTreeSet::new();
        for (key, file) in files {
            let local = collect_type_aliases(file);
            for (name, target) in &local {
                match oracle.aliases.get(name) {
                    Some(existing) if existing != target => {
                        conflicting.insert(name.clone());
                    }
                    Some(_) => {}
                    None => {
                        oracle.aliases.insert(name.clone(), target.clone());
                    }
                }
            }
            let entry = oracle.file_aliases.entry(key.to_owned()).or_default();
            for (name, target) in local {
                entry.entry(name).or_insert(target);
            }
            let mut collector = InherentCollector {
                methods: &mut oracle.inherent_methods,
            };
            collector.visit_file(file);
        }
        for name in &conflicting {
            oracle.aliases.remove(name);
        }
        oracle
    }

    /// Aliases that resolve identically across every scanned file.
    pub fn aliases(&self) -> &BTreeMap<String, String> {
        &self.aliases
    }

    /// Aliases declared in the files registered under `key`.
    pub fn aliases_for(&self, key: &str) -> Option<&BTreeMap<String, String>> {
        self.file_aliases.get(key)
    }

    /// Follow `type` alias hops from `ty_name` to its final target tokens. Returns
    /// `ty_name` unchanged when it is not an alias or the chain is cyclic or too deep.
    pub fn resolve_type_alias<'s>(&'s self, ty_name: &'s str) -> &'s str {
        let mut current = ty_name;
        let mut visited = BTreeSet::from([ty_name]);
        for _ in 0..MAX_ALIAS_DEPTH {
            let Some(target) = self.aliases.get(current) else {
                return current;
            };
            if !self.aliases.contains_key(target.as_str()) {
                return target;
            }
            if !visited.insert(target.as_str()) {
                return ty_name;
            }
            current = target;
        }
        ty_name
    }

    /// Render `ty` with every known alias expanded, so `UserId` (`type UserId = String;`)
    /// and `String` produce the same tokens.
    pub fn canonicalize_type_tokens(&self, ty: &syn::Type) -> String {
        expand_type_aliases(ty.to_token_stream(), &self.aliases, &BTreeSet::new()).to_string()
    }

    /// Inherent method names of the type whose last path segment is `ty_name`.
    pub fn inherent_methods(&self, ty_name: &str) -> Option<&BTreeSet<String>> {
        self.inherent_methods.get(ty_name)
    }

    /// Whether a scanned inherent `impl` of `ty_name` defines `method`.
    pub fn has_inherent_method(&self, ty_name: &str, method: &str) -> bool {
        self.inherent_methods
            .get(ty_name)
            .is_some_and(|methods| methods.contains(method))
    }
}

struct InherentCollector<'m> {
    methods: &'m mut BTreeMap<String, BTreeSet<String>>,
}

impl<'ast> Visit<'ast> for InherentCollector<'_> {
    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        if node.trait_.is_none()
            && let syn::Type::Path(tp) = node.self_ty.as_ref()
            && let Some(last) = tp.path.segments.last()
        {
            let entry = self.methods.entry(last.ident.to_string()).or_default();
            for item in &node.items {
                if let syn::ImplItem::Fn(f) = item {
                    entry.insert(f.sig.ident.to_string());
                }
            }
        }
        syn::visit::visit_item_impl(self, node);
    }
}

/// Non-generic, non-`cfg`-gated top-level `type Alias = Target;` items of `file`, rendered
/// as token strings. Names declared more than once are dropped.
pub fn collect_type_aliases(file: &syn::File) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut duplicated = BTreeSet::new();
    for item in &file.items {
        let syn::Item::Type(t) = item else {
            continue;
        };
        if !t.generics.params.is_empty() || t.attrs.iter().any(|a| a.path().is_ident("cfg")) {
            continue;
        }
        let name = t.ident.to_string();
        if out
            .insert(name.clone(), t.ty.to_token_stream().to_string())
            .is_some()
        {
            duplicated.insert(name);
        }
    }
    for name in duplicated {
        out.remove(&name);
    }
    out
}

/// Expand alias references in `stream`. Only bare single-segment identifiers (not path
/// segments, generic heads, lifetimes, fields, or macros) are replaced. An alias whose
/// expansion mentions a `shadowed` name (e.g. a generic parameter) is left unexpanded;
/// cycles and chains deeper than [`MAX_ALIAS_DEPTH`] stop at the repeated identifier.
pub fn expand_type_aliases(
    stream: TokenStream,
    aliases: &BTreeMap<String, String>,
    shadowed: &BTreeSet<String>,
) -> TokenStream {
    if aliases.is_empty() {
        return stream;
    }
    let mut stack = Vec::new();
    expand_stream(stream, aliases, shadowed, &mut stack)
}

fn expand_stream(
    stream: TokenStream,
    aliases: &BTreeMap<String, String>,
    shadowed: &BTreeSet<String>,
    stack: &mut Vec<String>,
) -> TokenStream {
    let trees: Vec<TokenTree> = stream.into_iter().collect();
    let mut out = TokenStream::new();
    for (idx, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Group(g) => {
                let mut group = Group::new(
                    g.delimiter(),
                    expand_stream(g.stream(), aliases, shadowed, stack),
                );
                group.set_span(g.span());
                out.extend([TokenTree::Group(group)]);
            }
            TokenTree::Ident(id) => {
                let name = id.to_string();
                let expansion = (is_bare_ident(&trees, idx)
                    && !shadowed.contains(&name)
                    && stack.len() < MAX_ALIAS_DEPTH
                    && !stack.contains(&name))
                .then(|| aliases.get(&name))
                .flatten()
                .and_then(|target| target.parse::<TokenStream>().ok())
                .map(|target| {
                    stack.push(name.clone());
                    let expanded = expand_stream(target, aliases, shadowed, stack);
                    stack.pop();
                    expanded
                })
                .filter(|expanded| !mentions_any(expanded, shadowed));
                match expansion {
                    Some(expanded) => out.extend(expanded),
                    None => out.extend([tree.clone()]),
                }
            }
            TokenTree::Punct(_) | TokenTree::Literal(_) => out.extend([tree.clone()]),
        }
    }
    out
}

/// Whether the identifier at `idx` stands alone as a type name: not a `::` path segment,
/// generic head, lifetime, field/method name, or macro name.
fn is_bare_ident(trees: &[TokenTree], idx: usize) -> bool {
    let punct = |offset: isize| {
        idx.checked_add_signed(offset)
            .and_then(|i| trees.get(i))
            .and_then(|t| match t {
                TokenTree::Punct(p) => Some((p.as_char(), p.spacing())),
                _ => None,
            })
    };
    let prev = punct(-1);
    let prev_is_path = prev.is_some_and(|(c, _)| c == ':')
        && punct(-2).is_some_and(|(c, s)| c == ':' && s == Spacing::Joint);
    let next = punct(1);
    let next_is_path = next.is_some_and(|(c, s)| c == ':' && s == Spacing::Joint)
        && punct(2).is_some_and(|(c, _)| c == ':');
    let prev_blocks = prev.is_some_and(|(c, _)| c == '\'' || c == '.');
    let next_blocks = next.is_some_and(|(c, _)| c == '<' || c == '!');
    !(prev_is_path || next_is_path || prev_blocks || next_blocks)
}

fn mentions_any(stream: &TokenStream, names: &BTreeSet<String>) -> bool {
    !names.is_empty()
        && stream.clone().into_iter().any(|tree| match tree {
            TokenTree::Ident(id) => names.contains(&id.to_string()),
            TokenTree::Group(g) => mentions_any(&g.stream(), names),
            TokenTree::Punct(_) | TokenTree::Literal(_) => false,
        })
}

/// Rust std/prelude methods that resolve without importing any non-prelude trait: either
/// inherent methods of std types or methods of traits in the 2021 prelude. Sorted.
const SAFE_METHODS: &[&str] = &[
    "abs",
    "all",
    "and_then",
    "any",
    "as_bytes",
    "as_ref",
    "as_slice",
    "as_str",
    "bytes",
    "capacity",
    "chars",
    "checked_add",
    "checked_mul",
    "checked_sub",
    "clamp",
    "clear",
    "clone",
    "cloned",
    "collect",
    "contains",
    "copied",
    "count",
    "dedup",
    "ends_with",
    "entry",
    "enumerate",
    "err",
    "extend",
    "filter",
    "find",
    "first",
    "fold",
    "from_be_bytes",
    "from_le_bytes",
    "get",
    "get_mut",
    "insert",
    "into_iter",
    "is_empty",
    "is_err",
    "is_none",
    "is_ok",
    "is_some",
    "iter",
    "iter_mut",
    "keys",
    "last",
    "len",
    "lines",
    "map",
    "max",
    "min",
    "ok",
    "or_default",
    "or_else",
    "or_insert",
    "pop",
    "push",
    "push_str",
    "remove",
    "replace",
    "reserve",
    "retain",
    "rotate_left",
    "rotate_right",
    "saturating_add",
    "saturating_sub",
    "skip",
    "sort",
    "sort_by",
    "sort_by_key",
    "split",
    "starts_with",
    "strip_prefix",
    "strip_suffix",
    "sum",
    "take",
    "to_be_bytes",
    "to_le_bytes",
    "to_owned",
    "to_string",
    "trim",
    "truncate",
    "unwrap_or",
    "unwrap_or_default",
    "unwrap_or_else",
    "values",
    "wrapping_add",
    "wrapping_mul",
    "wrapping_sub",
    "zip",
];

/// `Type::assoc(..)` calls that resolve without any trait import.
const SAFE_ASSOC_CALLS: &[(&str, &str)] = &[
    ("BTreeMap", "new"),
    ("BTreeSet", "new"),
    ("Box", "new"),
    ("Option", "Some"),
    ("Result", "Err"),
    ("Result", "Ok"),
    ("String", "from"),
    ("String", "new"),
    ("String", "with_capacity"),
    ("Vec", "new"),
    ("Vec", "with_capacity"),
];

/// Whether `name` is a guaranteed std inherent or prelude-trait method.
pub fn is_safe_inherent_or_prelude_method(name: &str) -> bool {
    SAFE_METHODS.binary_search(&name).is_ok()
}

const FMT_METHODS: &[&str] = &["fmt"];
const NO_METHODS: &[&str] = &[];

/// Explicitly allowlisted std imports and every method name each may bring into scope.
///
/// Traits list all of their (stable and unstable) method names; the listed non-trait std
/// types bring no methods into scope at all. Keys use the `std::` root.
const KNOWN_STD_IMPORTS: &[(&str, &[&str])] = &[
    ("std::borrow::Cow", NO_METHODS),
    ("std::cell::Cell", NO_METHODS),
    ("std::cell::RefCell", NO_METHODS),
    ("std::collections::BTreeMap", NO_METHODS),
    ("std::collections::BTreeSet", NO_METHODS),
    ("std::collections::BinaryHeap", NO_METHODS),
    ("std::collections::HashMap", NO_METHODS),
    ("std::collections::HashSet", NO_METHODS),
    ("std::collections::VecDeque", NO_METHODS),
    (
        "std::error::Error",
        &["cause", "description", "provide", "source", "type_id"],
    ),
    ("std::fmt::Binary", FMT_METHODS),
    ("std::fmt::Debug", FMT_METHODS),
    ("std::fmt::Display", FMT_METHODS),
    ("std::fmt::LowerExp", FMT_METHODS),
    ("std::fmt::LowerHex", FMT_METHODS),
    ("std::fmt::Octal", FMT_METHODS),
    ("std::fmt::Pointer", FMT_METHODS),
    ("std::fmt::UpperExp", FMT_METHODS),
    ("std::fmt::UpperHex", FMT_METHODS),
    ("std::fmt::Write", &["write_char", "write_fmt", "write_str"]),
    ("std::hash::Hash", &["hash", "hash_slice"]),
    (
        "std::hash::Hasher",
        &[
            "finish",
            "write",
            "write_i128",
            "write_i16",
            "write_i32",
            "write_i64",
            "write_i8",
            "write_isize",
            "write_length_prefix",
            "write_str",
            "write_u128",
            "write_u16",
            "write_u32",
            "write_u64",
            "write_u8",
            "write_usize",
        ],
    ),
    (
        "std::io::BufRead",
        &[
            "consume",
            "fill_buf",
            "has_data_left",
            "lines",
            "read_line",
            "read_until",
            "skip_until",
            "split",
        ],
    ),
    (
        "std::io::Read",
        &[
            "by_ref",
            "bytes",
            "chain",
            "is_read_vectored",
            "read",
            "read_buf",
            "read_buf_exact",
            "read_exact",
            "read_to_end",
            "read_to_string",
            "read_vectored",
            "take",
        ],
    ),
    (
        "std::io::Seek",
        &[
            "rewind",
            "seek",
            "seek_relative",
            "stream_len",
            "stream_position",
        ],
    ),
    (
        "std::io::Write",
        &[
            "by_ref",
            "flush",
            "is_write_vectored",
            "write",
            "write_all",
            "write_all_vectored",
            "write_fmt",
            "write_vectored",
        ],
    ),
    ("std::path::Path", NO_METHODS),
    ("std::path::PathBuf", NO_METHODS),
    ("std::rc::Rc", NO_METHODS),
    ("std::str::FromStr", &["from_str"]),
    ("std::sync::Arc", NO_METHODS),
    ("std::sync::Mutex", NO_METHODS),
    ("std::sync::RwLock", NO_METHODS),
];

/// Every method name an allowlisted std/core/alloc import may bring into scope, or `None`
/// when `path` (a plain `a::b::C` path, optionally `::`-rooted) is not allowlisted.
///
/// `core::`/`alloc::` paths are looked up under their `std::` re-export; anything else
/// (user-defined traits, third-party crates, attributed imports) is unknown.
pub fn known_std_import_methods(path: &str) -> Option<&'static [&'static str]> {
    let path = path.strip_prefix("::").unwrap_or(path);
    let rest = ["std::", "core::", "alloc::"]
        .iter()
        .find_map(|root| path.strip_prefix(root))?;
    let key = format!("std::{rest}");
    KNOWN_STD_IMPORTS
        .binary_search_by(|(known, _)| (*known).cmp(key.as_str()))
        .ok()
        .and_then(|idx| KNOWN_STD_IMPORTS.get(idx))
        .map(|(_, methods)| *methods)
}

/// Method-call profile of a function body.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CallProfile {
    /// Names called as `.name(..)` / `.name::<..>(..)`.
    pub method_names: BTreeSet<String>,
    /// Whether any call or macro may need a non-prelude trait import: a method outside
    /// the safe set, a `Type::assoc(..)` call outside the constructor allowlist, or
    /// `write!`/`writeln!`.
    pub needs_trait_import: bool,
}

/// Scan `func.block` for method calls, associated calls, and `write!`/`writeln!`.
pub fn call_profile(func: &syn::ItemFn) -> CallProfile {
    let mut profile = CallProfile::default();
    scan_calls(func.block.to_token_stream(), &mut profile);
    profile
}

fn scan_calls(stream: TokenStream, profile: &mut CallProfile) {
    let trees: Vec<TokenTree> = stream.into_iter().collect();
    let punct_at = |idx: usize, offset: isize, ch: char| {
        idx.checked_add_signed(offset)
            .and_then(|i| trees.get(i))
            .is_some_and(|t| matches!(t, TokenTree::Punct(p) if p.as_char() == ch))
    };
    for (idx, tree) in trees.iter().enumerate() {
        let id = match tree {
            TokenTree::Group(g) => {
                scan_calls(g.stream(), profile);
                continue;
            }
            TokenTree::Ident(id) => id,
            TokenTree::Punct(_) | TokenTree::Literal(_) => continue,
        };
        let name = id.to_string();
        let next_is_call = matches!(
            trees.get(idx + 1),
            Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis
        );
        let next_is_path = punct_at(idx, 1, ':') && punct_at(idx, 2, ':');
        let prev_is_path = punct_at(idx, -2, ':') && punct_at(idx, -1, ':');
        if punct_at(idx, 1, '!') && (name == "write" || name == "writeln") {
            profile.needs_trait_import = true;
        } else if punct_at(idx, -1, '.') && (next_is_call || next_is_path) {
            profile.needs_trait_import |= !is_safe_inherent_or_prelude_method(&name);
            profile.method_names.insert(name);
        } else if prev_is_path && next_is_call {
            let owner = idx.checked_sub(3).and_then(|i| trees.get(i));
            let allowed = matches!(owner, Some(TokenTree::Ident(owner))
                if SAFE_ASSOC_CALLS.contains(&(owner.to_string().as_str(), name.as_str())));
            profile.needs_trait_import |= !allowed;
        }
    }
}

/// Whether every call in `func.block` resolves without a non-prelude trait import: no
/// `write!`/`writeln!`, no `Type::assoc(..)` outside the std constructor allowlist, and
/// every `.method(..)` in the guaranteed inherent/prelude set.
pub fn all_called_methods_are_safe(func: &syn::ItemFn) -> bool {
    !call_profile(func).needs_trait_import
}

const INT_TYPES: &[&str] = &[
    "i128", "i16", "i32", "i64", "i8", "isize", "u128", "u16", "u32", "u64", "u8", "usize",
];
const FLOAT_TYPES: &[&str] = &["f32", "f64"];

/// Primitive methods whose arguments all have the receiver's type.
const SAME_TYPE_ARG_METHODS: &[&str] = &[
    "checked_add",
    "checked_mul",
    "checked_sub",
    "clamp",
    "max",
    "min",
    "saturating_add",
    "saturating_mul",
    "saturating_sub",
    "wrapping_add",
    "wrapping_mul",
    "wrapping_sub",
];

/// Primitive methods returning the receiver's type.
const SELF_RESULT_METHODS: &[&str] = &[
    "abs",
    "clamp",
    "max",
    "min",
    "pow",
    "rotate_left",
    "rotate_right",
    "saturating_add",
    "saturating_mul",
    "saturating_sub",
    "wrapping_add",
    "wrapping_mul",
    "wrapping_neg",
    "wrapping_sub",
];

fn is_numeric_prim(name: &str) -> bool {
    INT_TYPES.contains(&name) || FLOAT_TYPES.contains(&name)
}

/// The primitive numeric type named by `ty`, if it is exactly one.
fn prim_type(ty: &syn::Type) -> Option<String> {
    match ty {
        syn::Type::Path(tp) if tp.qself.is_none() && tp.path.leading_colon.is_none() => {
            let mut segments = tp.path.segments.iter();
            let (Some(seg), None) = (segments.next(), segments.next()) else {
                return None;
            };
            let name = seg.ident.to_string();
            (seg.arguments.is_none() && is_numeric_prim(&name)).then_some(name)
        }
        syn::Type::Paren(p) => prim_type(&p.elem),
        syn::Type::Group(g) => prim_type(&g.elem),
        _ => None,
    }
}

/// Environment entry for a binding of type `ty`: `T` or `&T` for primitive `T`.
fn env_type(ty: &syn::Type) -> Option<String> {
    match ty {
        syn::Type::Reference(r) => prim_type(&r.elem).map(|t| format!("&{t}")),
        other => prim_type(other),
    }
}

fn single_ident(expr: &syn::Expr) -> Option<String> {
    match expr {
        syn::Expr::Path(p) if p.qself.is_none() => p.path.get_ident().map(ToString::to_string),
        _ => None,
    }
}

fn is_arith(op: &syn::BinOp) -> bool {
    use syn::BinOp as B;
    matches!(
        op,
        B::Add(_)
            | B::Sub(_)
            | B::Mul(_)
            | B::Div(_)
            | B::Rem(_)
            | B::BitAnd(_)
            | B::BitOr(_)
            | B::BitXor(_)
    )
}

fn is_same_type_op(op: &syn::BinOp) -> bool {
    use syn::BinOp as B;
    is_arith(op)
        || matches!(
            op,
            B::Eq(_)
                | B::Ne(_)
                | B::Lt(_)
                | B::Le(_)
                | B::Gt(_)
                | B::Ge(_)
                | B::AddAssign(_)
                | B::SubAssign(_)
                | B::MulAssign(_)
                | B::DivAssign(_)
                | B::RemAssign(_)
                | B::BitAndAssign(_)
                | B::BitOrAssign(_)
                | B::BitXorAssign(_)
        )
}

/// Pattern bindings introduced by `pat` (over-approximated: constant paths count too).
pub(crate) fn pat_idents(pat: &syn::Pat, out: &mut Vec<String>) {
    match pat {
        syn::Pat::Ident(p) => {
            out.push(p.ident.to_string());
            if let Some((_, sub)) = &p.subpat {
                pat_idents(sub, out);
            }
        }
        syn::Pat::Or(p) => p.cases.iter().for_each(|c| pat_idents(c, out)),
        syn::Pat::Paren(p) => pat_idents(&p.pat, out),
        syn::Pat::Reference(p) => pat_idents(&p.pat, out),
        syn::Pat::Slice(p) => p.elems.iter().for_each(|e| pat_idents(e, out)),
        syn::Pat::Struct(p) => p.fields.iter().for_each(|f| pat_idents(&f.pat, out)),
        syn::Pat::Tuple(p) => p.elems.iter().for_each(|e| pat_idents(e, out)),
        syn::Pat::TupleStruct(p) => p.elems.iter().for_each(|e| pat_idents(e, out)),
        syn::Pat::Type(p) => pat_idents(&p.pat, out),
        _ => {}
    }
}

/// Element primitive type of a slice/Vec/array (`&[T]`, `Vec<T>`, `[T; N]`).
fn slice_elem_prim(ty: &syn::Type) -> Option<String> {
    match ty {
        syn::Type::Paren(p) => slice_elem_prim(&p.elem),
        syn::Type::Group(g) => slice_elem_prim(&g.elem),
        syn::Type::Reference(r) => match r.elem.as_ref() {
            syn::Type::Slice(s) => prim_type(&s.elem),
            syn::Type::Array(a) => prim_type(&a.elem),
            _ => slice_elem_prim(&r.elem),
        },
        syn::Type::Array(a) => prim_type(&a.elem),
        syn::Type::Path(tp) if tp.qself.is_none() => {
            let last = tp.path.segments.last()?;
            if last.ident != "Vec" {
                return None;
            }
            let syn::PathArguments::AngleBracketed(ab) = &last.arguments else {
                return None;
            };
            match ab.args.first()? {
                syn::GenericArgument::Type(elem) => prim_type(elem),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Element primitive type of `Option<T>`.
fn option_elem_prim(ty: &syn::Type) -> Option<String> {
    match ty {
        syn::Type::Paren(p) => option_elem_prim(&p.elem),
        syn::Type::Group(g) => option_elem_prim(&g.elem),
        syn::Type::Path(tp) if tp.qself.is_none() => {
            let last = tp.path.segments.last()?;
            if last.ident != "Option" {
                return None;
            }
            let syn::PathArguments::AngleBracketed(ab) = &last.arguments else {
                return None;
            };
            match ab.args.first()? {
                syn::GenericArgument::Type(elem) => prim_type(elem),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Expected closure parameter and return primitive types from `impl Fn(T1, ...) -> R`
/// (or `FnMut`/`FnOnce`).
fn impl_fn_closure_sig(ty: &syn::Type) -> Option<(Vec<Option<String>>, Option<String>)> {
    let syn::Type::ImplTrait(it) = ty else {
        return None;
    };
    for bound in &it.bounds {
        let syn::TypeParamBound::Trait(tb) = bound else {
            continue;
        };
        let Some(last) = tb.path.segments.last() else {
            continue;
        };
        if !matches!(
            last.ident.to_string().as_str(),
            "Fn" | "FnMut" | "FnOnce"
        ) {
            continue;
        }
        if let syn::PathArguments::Parenthesized(args) = &last.arguments {
            let inputs = args.inputs.iter().map(env_type).collect();
            let output = match &args.output {
                syn::ReturnType::Type(_, ret_ty) => prim_type(ret_ty),
                syn::ReturnType::Default => None,
            };
            return Some((inputs, output));
        }
    }
    None
}

/// Infer the exact primitive type of unsuffixed numeric literals in `func` whose type is
/// fixed by local context: typed `let`s, binary operators and same-type primitive methods
/// against an operand of known primitive type, ranges, assignments, closure parameters/returns,
/// and `return`/tail expressions of a primitive-returning function. Only literals that fit the
/// inferred type are reported (`usize`/`isize` assume a 64-bit target); a literal that two
/// contexts type differently is dropped.
pub fn infer_literal_types(func: &syn::ItemFn) -> BTreeMap<LiteralSpan, String> {
    let mut env = BTreeMap::new();
    let mut slice_elems = BTreeMap::new();
    let mut option_elems = BTreeMap::new();
    for input in &func.sig.inputs {
        if let syn::FnArg::Typed(pt) = input
            && let syn::Pat::Ident(pi) = pt.pat.as_ref()
            && pi.by_ref.is_none()
            && pi.subpat.is_none()
        {
            let name = pi.ident.to_string();
            if let Some(ty) = env_type(&pt.ty) {
                env.insert(name.clone(), ty);
            }
            if let Some(elem) = slice_elem_prim(&pt.ty) {
                slice_elems.insert(name.clone(), elem);
            }
            if let Some(elem) = option_elem_prim(&pt.ty) {
                option_elems.insert(name, elem);
            }
        }
    }
    let ret = match &func.sig.output {
        syn::ReturnType::Type(_, ty) => prim_type(ty),
        syn::ReturnType::Default => None,
    };
    let ret_closure = match &func.sig.output {
        syn::ReturnType::Type(_, ty) => impl_fn_closure_sig(ty),
        syn::ReturnType::Default => None,
    };
    let mut infer = LiteralInference {
        env,
        slice_elems,
        option_elems,
        ret: ret.clone(),
        ret_closure,
        nested_fn_depth: 0,
        expected_tails: BTreeMap::new(),
        expected_closures: BTreeMap::new(),
        out: BTreeMap::new(),
        conflicts: BTreeSet::new(),
    };
    if let Some(ret) = ret {
        infer.expect_block(&func.block, ret);
    }
    if let Some(sig) = infer.ret_closure.clone()
        && let Some(syn::Stmt::Expr(tail, None)) = func.block.stmts.last()
    {
        infer.expect_closure_expr(tail, sig);
    }
    infer.visit_block(&func.block);
    infer.out
}

type ExpectedClosureSig = (Vec<Option<String>>, Option<String>);

struct LiteralInference {
    /// Binding name -> `T` or `&T` for primitive `T`.
    env: BTreeMap<String, String>,
    /// Binding name -> primitive element type `T` for `&[T]` / `Vec<T>` / `[T; N]`.
    slice_elems: BTreeMap<String, String>,
    /// Binding name -> primitive element type `T` for `Option<T>`.
    option_elems: BTreeMap<String, String>,
    /// Primitive return type of the analyzed function.
    ret: Option<String>,
    /// Expected closure signature when the function returns `impl Fn(..) -> ..`.
    ret_closure: Option<ExpectedClosureSig>,
    /// Closures and async blocks entered (their `return` is not the function's).
    nested_fn_depth: usize,
    /// Block address -> type its tail expression must have.
    expected_tails: BTreeMap<usize, String>,
    /// Closure address -> expected parameter/return primitive types from surrounding context.
    expected_closures: BTreeMap<usize, ExpectedClosureSig>,
    out: BTreeMap<LiteralSpan, String>,
    conflicts: BTreeSet<LiteralSpan>,
}

fn block_key(block: &syn::Block) -> usize {
    std::ptr::from_ref(block) as usize
}

fn closure_key(closure: &syn::ExprClosure) -> usize {
    std::ptr::from_ref(closure) as usize
}

impl LiteralInference {
    fn expect_block(&mut self, block: &syn::Block, ty: String) {
        self.expected_tails.insert(block_key(block), ty);
    }

    fn expect_closure_expr(&mut self, expr: &syn::Expr, sig: ExpectedClosureSig) {
        match expr {
            syn::Expr::Closure(cl) => {
                self.expected_closures.insert(closure_key(cl), sig);
            }
            syn::Expr::Paren(p) => self.expect_closure_expr(&p.expr, sig),
            syn::Expr::Group(g) => self.expect_closure_expr(&g.expr, sig),
            _ => {}
        }
    }

    /// Element type produced by an iterator / `Option` receiver expression (as `T` or `&T`).
    fn iter_or_option_elem(&self, expr: &syn::Expr) -> Option<String> {
        match expr {
            syn::Expr::Paren(p) => self.iter_or_option_elem(&p.expr),
            syn::Expr::Group(g) => self.iter_or_option_elem(&g.expr),
            syn::Expr::Path(_) => {
                let name = single_ident(expr)?;
                self.option_elems.get(&name).cloned()
            }
            syn::Expr::MethodCall(m) if m.args.is_empty() && m.turbofish.is_none() => {
                let method = m.method.to_string();
                match method.as_str() {
                    "iter" => {
                        let name = single_ident(&m.receiver)?;
                        self.slice_elems.get(&name).map(|t| format!("&{t}"))
                    }
                    "copied" | "cloned" => self
                        .iter_or_option_elem(&m.receiver)
                        .and_then(|t| t.strip_prefix('&').map(ToOwned::to_owned)),
                    "as_ref" => {
                        let name = single_ident(&m.receiver)?;
                        self.option_elems.get(&name).map(|t| format!("&{t}"))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn unbind(&mut self, pat: &syn::Pat) {
        let mut names = Vec::new();
        pat_idents(pat, &mut names);
        for name in names {
            self.env.remove(&name);
            self.slice_elems.remove(&name);
            self.option_elems.remove(&name);
        }
    }

    /// Exact primitive type of `expr` under the current environment.
    fn expr_type(&self, expr: &syn::Expr) -> Option<String> {
        match expr {
            syn::Expr::Lit(l) => match &l.lit {
                syn::Lit::Int(i) if INT_TYPES.contains(&i.suffix()) => Some(i.suffix().to_owned()),
                syn::Lit::Float(f) if FLOAT_TYPES.contains(&f.suffix()) => {
                    Some(f.suffix().to_owned())
                }
                _ => None,
            },
            syn::Expr::Path(_) => self
                .env
                .get(&single_ident(expr)?)
                .filter(|t| !t.starts_with('&'))
                .cloned(),
            syn::Expr::Paren(p) => self.expr_type(&p.expr),
            syn::Expr::Group(g) => self.expr_type(&g.expr),
            syn::Expr::Cast(c) => prim_type(&c.ty),
            syn::Expr::Unary(u) => match u.op {
                syn::UnOp::Neg(_) => self.expr_type(&u.expr),
                syn::UnOp::Deref(_) => self
                    .env
                    .get(&single_ident(&u.expr)?)
                    .and_then(|t| t.strip_prefix('&'))
                    .map(ToOwned::to_owned),
                _ => None,
            },
            syn::Expr::MethodCall(m)
                if SELF_RESULT_METHODS.contains(&m.method.to_string().as_str()) =>
            {
                self.expr_type(&m.receiver)
            }
            syn::Expr::Binary(b) if is_arith(&b.op) => {
                match (self.expr_type(&b.left), self.expr_type(&b.right)) {
                    (Some(l), Some(r)) => (l == r).then_some(l),
                    (Some(t), None) => is_literal_tree(&b.right).then_some(t),
                    (None, Some(t)) => is_literal_tree(&b.left).then_some(t),
                    (None, None) => None,
                }
            }
            _ => None,
        }
    }

    /// Record that `expr`, whose type is known to be `ty`, fixes its literal leaves.
    fn record(&mut self, expr: &syn::Expr, ty: &str) {
        match expr {
            syn::Expr::Lit(l) => self.record_lit(&l.lit, ty, false),
            syn::Expr::Paren(p) => self.record(&p.expr, ty),
            syn::Expr::Group(g) => self.record(&g.expr, ty),
            syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => match u.expr.as_ref() {
                syn::Expr::Lit(l) => self.record_lit(&l.lit, ty, true),
                inner => self.record(inner, ty),
            },
            syn::Expr::Binary(b) if is_arith(&b.op) => {
                let side_ok = |side: &syn::Expr| {
                    is_literal_tree(side) || self.expr_type(side).as_deref() == Some(ty)
                };
                if side_ok(&b.left) && side_ok(&b.right) {
                    self.record(&b.left, ty);
                    self.record(&b.right, ty);
                }
            }
            syn::Expr::Block(b) if b.label.is_none() => self.expect_block(&b.block, ty.to_owned()),
            syn::Expr::If(i) => {
                if let Some((_, else_branch)) = &i.else_branch {
                    self.expect_block(&i.then_branch, ty.to_owned());
                    self.record(else_branch, ty);
                }
            }
            syn::Expr::Match(m) => {
                for arm in &m.arms {
                    self.record(&arm.body, ty);
                }
            }
            _ => {}
        }
    }

    fn record_lit(&mut self, lit: &syn::Lit, ty: &str, negated: bool) {
        let (fits, span) = match lit {
            syn::Lit::Int(i) if i.suffix().is_empty() => (int_fits(i, ty, negated), i.span()),
            syn::Lit::Float(f) if f.suffix().is_empty() => (float_fits(f, ty), f.span()),
            _ => return,
        };
        if !fits {
            return;
        }
        let (start, end) = (span.start(), span.end());
        let key = (start.line, start.column, end.line, end.column);
        if self.conflicts.contains(&key) {
            return;
        }
        match self.out.get(&key) {
            Some(existing) if existing != ty => {
                self.out.remove(&key);
                self.conflicts.insert(key);
            }
            Some(_) => {}
            None => {
                self.out.insert(key, ty.to_owned());
            }
        }
    }

    /// Record both operands of a same-type operation against each other's known type.
    fn record_pair(&mut self, left: &syn::Expr, right: &syn::Expr) {
        if let Some(t) = self.expr_type(left) {
            self.record(right, &t);
        }
        if let Some(t) = self.expr_type(right) {
            self.record(left, &t);
        }
    }
}

/// Whether `expr` is built only from unsuffixed numeric literals and arithmetic.
fn is_literal_tree(expr: &syn::Expr) -> bool {
    match expr {
        syn::Expr::Lit(l) => match &l.lit {
            syn::Lit::Int(i) => i.suffix().is_empty(),
            syn::Lit::Float(f) => f.suffix().is_empty(),
            _ => false,
        },
        syn::Expr::Paren(p) => is_literal_tree(&p.expr),
        syn::Expr::Group(g) => is_literal_tree(&g.expr),
        syn::Expr::Unary(u) => matches!(u.op, syn::UnOp::Neg(_)) && is_literal_tree(&u.expr),
        syn::Expr::Binary(b) => {
            is_arith(&b.op) && is_literal_tree(&b.left) && is_literal_tree(&b.right)
        }
        _ => false,
    }
}

fn int_bounds(ty: &str) -> Option<(u128, u128)> {
    // (max positive magnitude, max negative magnitude)
    Some(match ty {
        "u8" => (u8::MAX.into(), 0),
        "u16" => (u16::MAX.into(), 0),
        "u32" => (u32::MAX.into(), 0),
        "u64" | "usize" => (u64::MAX.into(), 0),
        "u128" => (u128::MAX, 0),
        "i8" => (i8::MAX.unsigned_abs().into(), i8::MIN.unsigned_abs().into()),
        "i16" => (
            i16::MAX.unsigned_abs().into(),
            i16::MIN.unsigned_abs().into(),
        ),
        "i32" => (
            i32::MAX.unsigned_abs().into(),
            i32::MIN.unsigned_abs().into(),
        ),
        "i64" | "isize" => (
            i64::MAX.unsigned_abs().into(),
            i64::MIN.unsigned_abs().into(),
        ),
        "i128" => (i128::MAX.unsigned_abs(), i128::MIN.unsigned_abs()),
        _ => return None,
    })
}

fn int_fits(lit: &syn::LitInt, ty: &str, negated: bool) -> bool {
    let (Some((pos, neg)), Ok(value)) = (int_bounds(ty), lit.base10_parse::<u128>()) else {
        return false;
    };
    if negated {
        value <= neg && neg > 0
    } else {
        value <= pos
    }
}

fn float_fits(lit: &syn::LitFloat, ty: &str) -> bool {
    let Ok(value) = lit.base10_parse::<f64>() else {
        return false;
    };
    match ty {
        "f64" => value.is_finite(),
        "f32" => value.is_finite() && (value as f32).is_finite(),
        _ => false,
    }
}

impl<'ast> Visit<'ast> for LiteralInference {
    fn visit_block(&mut self, block: &'ast syn::Block) {
        let saved_env = self.env.clone();
        let saved_slices = self.slice_elems.clone();
        let saved_options = self.option_elems.clone();
        let expected = self.expected_tails.remove(&block_key(block));
        let last = block.stmts.len().checked_sub(1);
        for (idx, stmt) in block.stmts.iter().enumerate() {
            if Some(idx) == last
                && let (Some(ty), syn::Stmt::Expr(tail, None)) = (&expected, stmt)
            {
                self.record(tail, ty);
            }
            self.visit_stmt(stmt);
        }
        self.env = saved_env;
        self.slice_elems = saved_slices;
        self.option_elems = saved_options;
    }

    fn visit_local(&mut self, local: &'ast syn::Local) {
        let declared = match &local.pat {
            syn::Pat::Type(pt) => match pt.pat.as_ref() {
                syn::Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() => {
                    Some((pi.ident.to_string(), prim_type(&pt.ty)))
                }
                _ => None,
            },
            syn::Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() => {
                let inferred = local.init.as_ref().and_then(|i| self.expr_type(&i.expr));
                Some((pi.ident.to_string(), inferred))
            }
            _ => None,
        };
        if let (Some((_, Some(ty))), Some(init)) = (&declared, &local.init) {
            self.record(&init.expr, ty);
        }
        if let Some(init) = &local.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        self.unbind(&local.pat);
        if let Some((name, Some(ty))) = declared {
            self.env.insert(name, ty);
        }
    }

    fn visit_expr_binary(&mut self, node: &'ast syn::ExprBinary) {
        if is_same_type_op(&node.op) {
            self.record_pair(&node.left, &node.right);
        }
        syn::visit::visit_expr_binary(self, node);
    }

    fn visit_expr_assign(&mut self, node: &'ast syn::ExprAssign) {
        if let Some(t) = self.expr_type(&node.left) {
            self.record(&node.right, &t);
        }
        syn::visit::visit_expr_assign(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        let method = node.method.to_string();
        if node.turbofish.is_none()
            && SAME_TYPE_ARG_METHODS.contains(&method.as_str())
            && let Some(t) = self.expr_type(&node.receiver)
        {
            for arg in &node.args {
                self.record(arg, &t);
            }
        }
        if node.turbofish.is_none()
            && node.args.len() == 1
            && matches!(
                method.as_str(),
                "map" | "and_then" | "is_some_and" | "any" | "all"
            )
            && let Some(elem_ty) = self.iter_or_option_elem(&node.receiver)
        {
            self.expect_closure_expr(&node.args[0], (vec![Some(elem_ty)], None));
        }
        syn::visit::visit_expr_method_call(self, node);
    }

    fn visit_expr_range(&mut self, node: &'ast syn::ExprRange) {
        if let (Some(start), Some(end)) = (&node.start, &node.end) {
            self.record_pair(start, end);
        }
        syn::visit::visit_expr_range(self, node);
    }

    fn visit_expr_return(&mut self, node: &'ast syn::ExprReturn) {
        if self.nested_fn_depth == 0 {
            if let (Some(ret), Some(expr)) = (self.ret.clone(), &node.expr) {
                self.record(expr, &ret);
            }
            if let (Some(sig), Some(expr)) = (self.ret_closure.clone(), &node.expr) {
                self.expect_closure_expr(expr, sig);
            }
        }
        syn::visit::visit_expr_return(self, node);
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        let saved_env = self.env.clone();
        let saved_slices = self.slice_elems.clone();
        let saved_options = self.option_elems.clone();
        let expected = self.expected_closures.remove(&closure_key(node));
        self.nested_fn_depth += 1;
        for (idx, input) in node.inputs.iter().enumerate() {
            self.unbind(input);
            match input {
                syn::Pat::Type(pt) => {
                    if let syn::Pat::Ident(pi) = pt.pat.as_ref()
                        && pi.by_ref.is_none()
                        && pi.subpat.is_none()
                        && let Some(ty) = env_type(&pt.ty)
                    {
                        self.env.insert(pi.ident.to_string(), ty);
                    }
                }
                syn::Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() => {
                    if let Some((ref inputs, _)) = expected
                        && let Some(Some(ty)) = inputs.get(idx)
                    {
                        self.env.insert(pi.ident.to_string(), ty.clone());
                    }
                }
                _ => {}
            }
        }
        let explicit_ret = match &node.output {
            syn::ReturnType::Type(_, ty) => prim_type(ty),
            syn::ReturnType::Default => None,
        };
        let body_ret = explicit_ret.or_else(|| expected.and_then(|(_, r)| r));
        if let Some(ret_ty) = body_ret {
            self.record(&node.body, &ret_ty);
        }
        self.visit_expr(&node.body);
        self.nested_fn_depth -= 1;
        self.env = saved_env;
        self.slice_elems = saved_slices;
        self.option_elems = saved_options;
    }

    fn visit_expr_async(&mut self, node: &'ast syn::ExprAsync) {
        self.nested_fn_depth += 1;
        syn::visit::visit_expr_async(self, node);
        self.nested_fn_depth -= 1;
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        self.visit_expr(&node.expr);
        let saved_env = self.env.clone();
        let saved_slices = self.slice_elems.clone();
        let saved_options = self.option_elems.clone();
        self.unbind(&node.pat);
        self.visit_block(&node.body);
        self.env = saved_env;
        self.slice_elems = saved_slices;
        self.option_elems = saved_options;
    }

    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        self.visit_expr(&node.expr);
        // Removal may outlive the binding's scope; that only loses facts.
        self.unbind(&node.pat);
    }

    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        self.unbind(&node.pat);
        if let Some((_, guard)) = &node.guard {
            self.visit_expr(guard);
        }
        self.visit_expr(&node.body);
    }

    fn visit_item(&mut self, _node: &'ast syn::Item) {
        // Nested items have their own scope and signature; never infer inside them.
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn file(src: &str) -> syn::File {
        syn::parse_file(src).expect("test source parses")
    }

    fn func(src: &str) -> syn::ItemFn {
        syn::parse_str(src).expect("test fn parses")
    }

    /// Inferred types keyed by the literal's source text.
    fn inferred(src: &str) -> Vec<(String, String)> {
        let lines: Vec<&str> = src.lines().collect();
        infer_literal_types(&func(src))
            .into_iter()
            .map(|((sl, sc, el, ec), ty)| {
                assert_eq!(sl, el, "single-line literal");
                (lines[sl - 1][sc..ec].to_owned(), ty)
            })
            .collect()
    }

    #[test]
    fn method_table_is_sorted_and_unique() {
        assert!(SAFE_METHODS.windows(2).all(|w| w[0] < w[1]));
        assert!(SAFE_ASSOC_CALLS.windows(2).all(|w| w[0] < w[1]));
    }

    #[test]
    fn resolves_single_hop_and_chained_aliases() {
        let a = file("type UserId = Id;\ntype Id = String;\ntype Count = u64;\n");
        let oracle = SemanticOracle::from_files([("crate_a", &a)]);
        assert_eq!(oracle.resolve_type_alias("Count"), "u64");
        assert_eq!(oracle.resolve_type_alias("UserId"), "String");
        assert_eq!(oracle.resolve_type_alias("Id"), "String");
        assert_eq!(oracle.resolve_type_alias("Other"), "Other");
        let ty: syn::Type = syn::parse_str("Vec<UserId>").unwrap();
        let plain: syn::Type = syn::parse_str("Vec<String>").unwrap();
        assert_eq!(
            oracle.canonicalize_type_tokens(&ty),
            oracle.canonicalize_type_tokens(&plain)
        );
        assert_eq!(oracle.aliases_for("crate_a").map(BTreeMap::len), Some(3));
    }

    #[test]
    fn alias_cycles_terminate_and_resolve_to_themselves() {
        let f = file("type A = B;\ntype B = A;\ntype C = Vec<C>;\n");
        let oracle = SemanticOracle::from_files([("k", &f)]);
        assert_eq!(oracle.resolve_type_alias("A"), "A");
        assert_eq!(oracle.resolve_type_alias("B"), "B");
        let a: syn::Type = syn::parse_str("A").unwrap();
        assert_eq!(oracle.canonicalize_type_tokens(&a), "A");
        let c: syn::Type = syn::parse_str("C").unwrap();
        assert_eq!(oracle.canonicalize_type_tokens(&c), "Vec < C >");
    }

    #[test]
    fn conflicting_generic_and_cfg_aliases_are_ignored() {
        let a =
            file("type Id = u32;\ntype Res<T> = Result<T, ()>;\n#[cfg(unix)]\ntype Fd = i32;\n");
        let b = file("type Id = u64;\ntype Name = String;\n");
        let oracle = SemanticOracle::from_files([("a", &a), ("b", &b)]);
        assert_eq!(oracle.resolve_type_alias("Id"), "Id");
        assert_eq!(oracle.resolve_type_alias("Res"), "Res");
        assert_eq!(oracle.resolve_type_alias("Fd"), "Fd");
        assert_eq!(oracle.resolve_type_alias("Name"), "String");
    }

    #[test]
    fn expansion_skips_paths_and_shadowed_names() {
        let aliases = BTreeMap::from([
            ("Id".to_owned(), "u64".to_owned()),
            ("Wrap".to_owned(), "Vec<T>".to_owned()),
        ]);
        let ty: syn::Type = syn::parse_str("(Id, m::Id, Id::Assoc, Wrap)").unwrap();
        let shadowed = BTreeSet::from(["T".to_owned()]);
        let out = expand_type_aliases(ty.to_token_stream(), &aliases, &shadowed).to_string();
        assert_eq!(out, "(u64 , m :: Id , Id :: Assoc , Wrap)");
    }

    #[test]
    fn collects_inherent_methods_only() {
        let f = file(
            "struct S;\nimpl S { fn alpha(&self) {} }\nimpl Clone for S { fn clone(&self) -> Self { S } }\nmod m { impl super::S { fn beta() {} } }\n",
        );
        let oracle = SemanticOracle::from_files([("k", &f)]);
        let methods: Vec<&str> = oracle
            .inherent_methods("S")
            .map(|m| m.iter().map(String::as_str).collect())
            .unwrap_or_default();
        assert_eq!(methods, ["alpha", "beta"]);
        assert!(oracle.has_inherent_method("S", "alpha"));
        assert!(!oracle.has_inherent_method("S", "clone"));
    }

    #[test]
    fn safe_method_detection() {
        for name in [
            "len",
            "wrapping_add",
            "is_empty",
            "to_owned",
            "strip_suffix",
        ] {
            assert!(is_safe_inherent_or_prelude_method(name), "{name}");
        }
        assert!(!is_safe_inherent_or_prelude_method("custom_trait_op"));
        assert!(!is_safe_inherent_or_prelude_method("read_to_end"));

        let safe = func(
            "fn f(v: &[u8], s: &str) -> usize { let mut out = Vec::new(); out.push(s.to_owned()); if v.is_empty() { 0 } else { v.len().wrapping_add(out.len()) } }",
        );
        assert!(all_called_methods_are_safe(&safe));
        assert_eq!(
            call_profile(&safe)
                .method_names
                .into_iter()
                .collect::<Vec<_>>(),
            ["is_empty", "len", "push", "to_owned", "wrapping_add"]
        );
        let turbofish =
            func("fn f(v: &[u8]) -> Vec<u8> { v.iter().copied().collect::<Vec<u8>>() }");
        assert!(all_called_methods_are_safe(&turbofish));

        for unsafe_src in [
            "fn f(x: &S) { x.custom_trait_op(); }",
            "fn f(out: &mut String) { let _ = write!(out, \"x\"); }",
            "fn f(out: &mut String) { let _ = writeln!(out); }",
            "fn f(x: &S) -> u8 { Trait::method(x) }",
            "fn f() -> u8 { u8::from_str(\"1\").unwrap_or(0) }",
            "fn f(v: Vec<u8>) -> usize { v.iter().map(|b| b.custom()).count() }",
        ] {
            assert!(
                !all_called_methods_are_safe(&func(unsafe_src)),
                "{unsafe_src}"
            );
        }
    }

    #[test]
    fn known_std_imports_resolve_across_roots_and_reject_unknown_paths() {
        // Every entry must be reachable by the binary search.
        for (path, methods) in KNOWN_STD_IMPORTS {
            assert_eq!(known_std_import_methods(path), Some(*methods), "{path}");
        }
        assert_eq!(
            known_std_import_methods("core::fmt::Write"),
            known_std_import_methods("std::fmt::Write")
        );
        assert!(known_std_import_methods("::alloc::fmt::Write").is_some());
        for unknown in [
            "crate::trait_a::ExtA",
            "std::ops::AddAssign",
            "itertools::Itertools",
            "#[cfg(test)] std::io::Read",
        ] {
            assert_eq!(known_std_import_methods(unknown), None, "{unknown}");
        }
    }

    #[test]
    fn infers_wrapping_mul_and_binary_op_literals() {
        let src = "fn h(s: &[u8]) -> usize {\n    let mut acc = 0usize;\n    acc = acc.wrapping_mul(31);\n    acc\n}";
        assert_eq!(inferred(src), [("31".to_owned(), "usize".to_owned())]);

        let src = "fn f(x: u64) -> u64 {\n    x + 7\n}";
        assert_eq!(inferred(src), [("7".to_owned(), "u64".to_owned())]);

        let src = "fn f(x: u8) -> bool {\n    let y: u16 = 300;\n    let z: i8 = -128;\n    x == 255 && y > 2\n}";
        let got = inferred(src);
        assert!(
            got.contains(&("300".to_owned(), "u16".to_owned())),
            "{got:?}"
        );
        assert!(
            got.contains(&("128".to_owned(), "i8".to_owned())),
            "{got:?}"
        );
        assert!(
            got.contains(&("255".to_owned(), "u8".to_owned())),
            "{got:?}"
        );
        assert!(got.contains(&("2".to_owned(), "u16".to_owned())), "{got:?}");
    }

    #[test]
    fn infers_returns_ranges_and_branch_tails() {
        let src = "fn f(n: usize, c: bool) -> u32 {\n    for i in 0..n {\n        if n == 3 { return 4; }\n    }\n    if c { 5 } else { 6 }\n}";
        let got = inferred(src);
        for expected in [
            ("0", "usize"),
            ("3", "usize"),
            ("4", "u32"),
            ("5", "u32"),
            ("6", "u32"),
        ] {
            assert!(
                got.contains(&(expected.0.to_owned(), expected.1.to_owned())),
                "{expected:?} in {got:?}"
            );
        }
        let src = "fn f(x: f64) -> f64 {\n    x * 2.5\n}";
        assert_eq!(inferred(src), [("2.5".to_owned(), "f64".to_owned())]);
    }

    #[test]
    fn ambiguous_out_of_range_and_shadowed_literals_are_not_inferred() {
        let src = "fn f(x: u8, y: Foo) -> Bar {\n    let a = 5;\n    let b: u8 = 300;\n    let c = y + 1;\n    let d = -1;\n    g(7);\n    x + y\n}";
        assert!(inferred(src).is_empty(), "{:?}", inferred(src));

        // An inner `let` shadows `x` only inside its block.
        let src = "fn f(x: u64) -> u64 {\n    {\n        let x = make();\n        let _ = x + 1;\n    }\n    x + 2\n}";
        assert_eq!(inferred(src), [("2".to_owned(), "u64".to_owned())]);

        // Closure parameters shadow, and closure `return`s are not the function's.
        let src = "fn f(x: u64) -> u64 {\n    let g = |x| { return 9; };\n    let h = |x: Foo| x + 1;\n    x\n}";
        assert!(inferred(src).is_empty(), "{:?}", inferred(src));

        // Integer literal in float context is ill-typed, never inferred.
        let src = "fn f(x: f32) -> f32 {\n    x + 1\n}";
        assert!(inferred(src).is_empty(), "{:?}", inferred(src));

        // Unsigned negation and shifts are not inferred.
        let src = "fn f(x: u32) -> u32 {\n    let y: u32 = -1;\n    x << 3\n}";
        assert!(inferred(src).is_empty(), "{:?}", inferred(src));
    }

    #[test]
    fn infers_literals_inside_closures_and_match_arms() {
        let typed_param = "fn f(x: u64) -> u64 {\n    (move |v: u64| v + 10)(x)\n}";
        assert_eq!(inferred(typed_param), [("10".to_owned(), "u64".to_owned())]);

        let iter_map = "fn f(xs: &[i32]) -> Vec<i32> {\n    xs.iter().copied().map(move |x| x + 10).collect()\n}";
        assert_eq!(inferred(iter_map), [("10".to_owned(), "i32".to_owned())]);

        let impl_fn = "fn f() -> impl Fn(i32) -> i32 {\n    move |x| x + 10\n}";
        assert_eq!(inferred(impl_fn), [("10".to_owned(), "i32".to_owned())]);

        let match_arms = "fn f(k: bool) -> u32 {\n    match k { true => 10, false => 20 }\n}";
        assert_eq!(
            inferred(match_arms),
            [
                ("10".to_owned(), "u32".to_owned()),
                ("20".to_owned(), "u32".to_owned()),
            ]
        );
    }
}
