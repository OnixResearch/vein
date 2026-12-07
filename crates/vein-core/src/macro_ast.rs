//! AST parsers for standard library macro bodies (`vec!`, `matches!`, format/assert/print/write/panic).
//!
//! Shared between [`crate::normalize`] and [`crate::extract`] so both candidate indexing and
//! strict equivalence checking resolve bindings, struct field shorthands, pattern guards, and
//! named format arguments identically.

use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;

/// Parsed AST of a known standard macro invocation body.
pub(crate) enum ParsedMacroBody {
    /// `vec![elem; len]`
    VecRepeat {
        elem: Box<syn::Expr>,
        len: Box<syn::Expr>,
    },
    /// `vec![e1, e2, ...]` (including empty `vec![]`)
    ExprList(Vec<syn::Expr>),
    /// `matches!(expr, pat [if guard])`
    Matches {
        expr: Box<syn::Expr>,
        pat: Box<syn::Pat>,
        guard: Option<Box<syn::Expr>>,
    },
    /// Format/print/write/panic/assert macro invocation with positional and/or named
    /// (`ident = expr`) arguments plus the index of the format string argument.
    FormatCall {
        /// Argument index that holds the format string literal (`0`, `1`, or `2`).
        fmt_arg_index: usize,
        args: Vec<FormatMacroArg>,
    },
}

/// One argument to a format-style macro.
pub(crate) enum FormatMacroArg {
    Positional(syn::Expr),
    /// Named format argument `label = value` (e.g. `format!("{w}", w = width)`).
    Named { name: syn::Ident, value: syn::Expr },
}

struct VecRepeatBody {
    elem: syn::Expr,
    _semi: syn::Token![;],
    len: syn::Expr,
}

impl Parse for VecRepeatBody {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        Ok(Self {
            elem: input.parse()?,
            _semi: input.parse()?,
            len: input.parse()?,
        })
    }
}

struct MatchesBody {
    expr: syn::Expr,
    pat: syn::Pat,
    guard: Option<syn::Expr>,
}

impl Parse for MatchesBody {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let expr: syn::Expr = input.parse()?;
        let _comma: syn::Token![,] = input.parse()?;
        let pat = syn::Pat::parse_multi_with_leading_vert(input)?;
        let guard = if input.peek(syn::Token![if]) {
            let _if: syn::Token![if] = input.parse()?;
            Some(input.parse::<syn::Expr>()?)
        } else {
            None
        };
        let _trailing: Option<syn::Token![,]> = input.parse()?;
        Ok(Self { expr, pat, guard })
    }
}

fn parse_format_call(
    mac: &syn::Macro,
    name: &str,
    fmt_arg_index: usize,
) -> Result<ParsedMacroBody, String> {
    mac.parse_body_with(|input: ParseStream<'_>| {
        let mut args = Vec::new();
        while !input.is_empty() {
            let allow_named = args.len() > fmt_arg_index;
            let arg = if allow_named
                && input.peek(syn::Ident)
                && input.peek2(syn::Token![=])
                && !input.peek2(syn::Token![==])
                && !input.peek2(syn::Token![=>])
            {
                let label: syn::Ident = input.parse()?;
                let _eq: syn::Token![=] = input.parse()?;
                let value: syn::Expr = input.parse()?;
                FormatMacroArg::Named { name: label, value }
            } else {
                FormatMacroArg::Positional(input.parse::<syn::Expr>()?)
            };
            args.push(arg);
            if !input.is_empty() {
                let _comma: syn::Token![,] = input.parse()?;
            }
        }
        Ok(ParsedMacroBody::FormatCall {
            fmt_arg_index,
            args,
        })
    })
    .map_err(|e| format!("failed to parse `{name}!` macro body as Rust AST: {e}"))
}

/// Parse the body of a known standard macro (`vec!`, `matches!`, `format!`, `format_args!`,
/// `print*!`, `eprint*!`, `write*!`, `panic!`, `assert*!`, `debug_assert*!`, `todo!`,
/// `unimplemented!`, `unreachable!`) into a typed AST.
///
/// Returns `None` for unrecognized macro names, `Some(Ok(..))` when the body parses cleanly,
/// and `Some(Err(..))` when a known macro's body cannot be parsed as valid AST.
pub(crate) fn parse_known_macro(mac: &syn::Macro) -> Option<Result<ParsedMacroBody, String>> {
    let name = mac.path.segments.last()?.ident.to_string();
    match name.as_str() {
        "vec" => {
            if let Ok(rep) = mac.parse_body::<VecRepeatBody>() {
                return Some(Ok(ParsedMacroBody::VecRepeat {
                    elem: Box::new(rep.elem),
                    len: Box::new(rep.len),
                }));
            }
            Some(
                mac.parse_body_with(Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated)
                    .map(|exprs| ParsedMacroBody::ExprList(exprs.into_iter().collect()))
                    .map_err(|e| format!("failed to parse `vec!` macro body as Rust AST: {e}")),
            )
        }
        "matches" => Some(
            mac.parse_body::<MatchesBody>()
                .map(|m| ParsedMacroBody::Matches {
                    expr: Box::new(m.expr),
                    pat: Box::new(m.pat),
                    guard: m.guard.map(Box::new),
                })
                .map_err(|e| format!("failed to parse `matches!` macro body as Rust AST: {e}")),
        ),
        "format" | "format_args" | "print" | "println" | "eprint" | "eprintln" | "panic"
        | "todo" | "unimplemented" | "unreachable" => Some(parse_format_call(mac, &name, 0)),
        "write" | "writeln" | "assert" | "debug_assert" => Some(parse_format_call(mac, &name, 1)),
        "assert_eq" | "assert_ne" | "debug_assert_eq" | "debug_assert_ne" => {
            Some(parse_format_call(mac, &name, 2))
        }
        _ => None,
    }
}
