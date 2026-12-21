//! Pure, zero-I/O Charon LLBC / rustc MIR JSON ingestion bridge.
//!
//! Analogous to [`crate::lang::lean_elab`], callers export MIR or Charon LLBC JSON
//! externally and pass the JSON string to [`parse_mir_json`], then discover cross-crate
//! MIR-level algorithmic equivalences (across macro expansions, type aliases, `&mut`
//! backward-function updates, and cross-file ADT definitions) via
//! [`find_mir_equivalences`].
//!
//! Strictly pure, zero-I/O, deterministic, and fail-closed on impure or IO-mutating
//! functions.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::Value;

/// Schema version for Vein's native MIR JSON wrapper object.
pub const MIR_BRIDGE_SCHEMA_VERSION: u32 = 1;

/// Pure summary of one MIR / Charon LLBC function ready for cross-crate equivalence hashing.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct MirFunctionSummary {
    pub repo: String,
    pub crate_name: String,
    pub symbol: String,
    pub path: String,
    #[serde(default = "default_line")]
    pub line: usize,
    #[serde(default)]
    pub param_types: Vec<String>,
    #[serde(default = "default_unit_type")]
    pub return_type: String,
    #[serde(default)]
    pub is_pure: bool,
    #[serde(default)]
    pub has_mut_ref: bool,
    #[serde(default)]
    pub normalized_mir_ops: Vec<String>,
    #[serde(default)]
    pub resolved_adt_fields: BTreeMap<String, Vec<(String, String)>>,
}

fn default_line() -> usize {
    1
}

fn default_unit_type() -> String {
    "()".to_owned()
}

/// One cross-crate or cross-file MIR-level equivalence discovered by [`find_mir_equivalences`].
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct MirEquivMatch {
    pub left_repo: String,
    pub left_crate: String,
    pub left_symbol: String,
    pub left_path: String,
    pub left_line: usize,
    pub right_repo: String,
    pub right_crate: String,
    pub right_symbol: String,
    pub right_path: String,
    pub right_line: usize,
    pub mir_blake3: String,
    pub signature_key: String,
    pub has_mut_ref: bool,
    pub normalized_op_count: usize,
}

#[derive(Debug, serde::Deserialize)]
struct NativeMirWrapper {
    #[serde(default = "default_schema_version")]
    schema_version: u32,
    #[serde(default)]
    functions: Vec<MirFunctionSummary>,
    #[serde(default)]
    summaries: Vec<MirFunctionSummary>,
}

fn default_schema_version() -> u32 {
    MIR_BRIDGE_SCHEMA_VERSION
}

/// Substrings in MIR ops or call targets that immediately mark a function as impure
/// (fail-closed rejection of IO, FFI, unsafe, concurrency, and global mutation).
const IMPURE_OP_MARKERS: &[&str] = &[
    "std::io",
    "std::fs",
    "std::net",
    "std::env",
    "std::process",
    "std::time",
    "std::thread",
    "std::sync::atomic",
    "core::sync::atomic",
    "core::ptr::write",
    "core::ptr::read",
    "std::ptr::write",
    "std::ptr::read",
    "core::mem::transmute",
    "std::mem::transmute",
    "transmute",
    "println",
    "eprintln",
    "print!",
    "eprint!",
    "dbg!",
    "write_all",
    "read_to_string",
    "syscall",
    "static_mut",
    "global_mut",
    "raw_ptr",
    "rawptr",
    "extern",
    "ffi",
    "unsafe",
    "unreachable_unchecked",
];

fn ops_contain_impure_effect(ops: &[String]) -> bool {
    ops.iter().any(|op| {
        let lower = op.to_ascii_lowercase();
        IMPURE_OP_MARKERS
            .iter()
            .any(|marker| lower.contains(marker))
    })
}

fn type_contains_impure_marker(ty: &str) -> bool {
    let lower = ty.to_ascii_lowercase();
    lower.contains("*const")
        || lower.contains("*mut")
        || lower.contains("rawptr")
        || lower.contains("std::io")
        || lower.contains("std::fs")
        || lower.contains("std::net")
}

/// Parse either Vein's native MIR JSON (array, wrapper object with `functions`/`summaries`,
/// or single summary object) OR a Charon LLBC JSON export (`translated.fun_decls`).
pub fn parse_mir_json(json_str: &str) -> Result<Vec<MirFunctionSummary>, String> {
    let value: Value =
        serde_json::from_str(json_str).map_err(|e| format!("invalid MIR JSON: {e}"))?;

    let mut summaries = match &value {
        Value::Array(_) => serde_json::from_value::<Vec<MirFunctionSummary>>(value)
            .map_err(|e| format!("invalid native MIR summary array: {e}"))?,
        Value::Object(map) => {
            if let Some(translated) = map.get("translated") {
                parse_charon_translated(map, translated)?
            } else if map.contains_key("functions") || map.contains_key("summaries") {
                let wrapper: NativeMirWrapper = serde_json::from_value(value)
                    .map_err(|e| format!("invalid native MIR wrapper object: {e}"))?;
                if wrapper.schema_version != MIR_BRIDGE_SCHEMA_VERSION {
                    return Err(format!(
                        "unsupported MIR JSON schema_version {} (expected {MIR_BRIDGE_SCHEMA_VERSION})",
                        wrapper.schema_version
                    ));
                }
                let mut out = wrapper.functions;
                out.extend(wrapper.summaries);
                out
            } else if map.contains_key("symbol") && map.contains_key("normalized_mir_ops") {
                let single: MirFunctionSummary = serde_json::from_value(value)
                    .map_err(|e| format!("invalid native MIR function summary: {e}"))?;
                vec![single]
            } else {
                return Err(
                    "unrecognized MIR JSON object: expected `translated`, `functions`, `summaries`, or a MirFunctionSummary"
                        .to_owned(),
                );
            }
        }
        _ => {
            return Err("invalid MIR JSON: expected top-level JSON array or object".to_owned());
        }
    };

    for s in &mut summaries {
        if s.line == 0 {
            s.line = 1;
        }
        if !s.has_mut_ref && s.param_types.iter().any(|t| t.contains("&mut")) {
            s.has_mut_ref = true;
        }
        if ops_contain_impure_effect(&s.normalized_mir_ops)
            || s.param_types.iter().any(|t| type_contains_impure_marker(t))
            || type_contains_impure_marker(&s.return_type)
        {
            s.is_pure = false;
        }
    }

    summaries.sort_by(|a, b| {
        (
            a.repo.as_str(),
            a.crate_name.as_str(),
            a.path.as_str(),
            a.line,
            a.symbol.as_str(),
        )
            .cmp(&(
                b.repo.as_str(),
                b.crate_name.as_str(),
                b.path.as_str(),
                b.line,
                b.symbol.as_str(),
            ))
    });

    Ok(summaries)
}

// ---------------------------------------------------------------------------
// Charon LLBC JSON parser (`translated.fun_decls` + `translated.type_decls`)
// ---------------------------------------------------------------------------

struct CharonTypeInfo {
    name: String,
    fields: Vec<(String, String)>,
}

fn charon_item_entries(val: &Value) -> Vec<(String, &Value)> {
    match val {
        Value::Array(arr) => arr
            .iter()
            .enumerate()
            .filter(|(_, item)| !item.is_null())
            .map(|(idx, item)| (idx.to_string(), item))
            .collect(),
        Value::Object(map) => {
            let mut entries: Vec<(String, &Value)> = map
                .iter()
                .filter(|(_, v)| !v.is_null())
                .map(|(k, v)| (k.clone(), v))
                .collect();
            entries.sort_by(|(a, _), (b, _)| a.cmp(b));
            entries
        }
        _ => Vec::new(),
    }
}

fn charon_path_to_string(val: &Value) -> Option<String> {
    if let Some(s) = val.as_str() {
        return (!s.trim().is_empty()).then(|| s.trim().to_owned());
    }
    let arr = val.as_array()?;
    let mut parts = Vec::new();
    for elem in arr {
        if let Some(s) = elem.as_str() {
            parts.push(s.to_owned());
        } else if let Some(obj) = elem.as_object() {
            if let Some(ident) = obj.get("Ident") {
                if let Some(s) = ident.as_str() {
                    parts.push(s.to_owned());
                } else if let Some(pair) = ident.as_array()
                    && let Some(first) = pair.first().and_then(Value::as_str)
                {
                    parts.push(first.to_owned());
                }
            } else if let Some(name) = obj.get("name").and_then(Value::as_str) {
                parts.push(name.to_owned());
            }
        }
    }
    (!parts.is_empty()).then(|| parts.join("::"))
}

fn charon_extract_files(translated: &serde_json::Map<String, Value>) -> BTreeMap<String, String> {
    let mut files = BTreeMap::new();
    let Some(raw) = translated.get("files") else {
        return files;
    };
    for (id, entry) in charon_item_entries(raw) {
        let path = entry
            .as_str()
            .map(str::to_owned)
            .or_else(|| {
                entry
                    .get("name")
                    .and_then(|n| {
                        n.as_str()
                            .or_else(|| n.get("Local").and_then(Value::as_str))
                            .or_else(|| n.get("Virtual").and_then(Value::as_str))
                    })
                    .map(str::to_owned)
            })
            .or_else(|| entry.get("path").and_then(Value::as_str).map(str::to_owned));
        if let Some(p) = path {
            files.insert(id, p);
        }
    }
    files
}

fn charon_render_ty(
    ty: &Value,
    type_names: &BTreeMap<String, String>,
    referenced_adts: &mut BTreeSet<String>,
    has_mut_ref: &mut bool,
) -> String {
    if let Some(s) = ty.as_str() {
        if s.contains("&mut") {
            *has_mut_ref = true;
        }
        return s.to_owned();
    }
    let Some(obj) = ty.as_object() else {
        return "Unknown".to_owned();
    };
    if let Some(lit) = obj.get("Literal") {
        if let Some(s) = lit.as_str() {
            return match s {
                "Bool" => "bool".to_owned(),
                "Char" => "char".to_owned(),
                "Str" => "str".to_owned(),
                other => other.to_ascii_lowercase(),
            };
        }
        if let Some(int_obj) = lit.as_object()
            && let Some(kind) = int_obj
                .get("Integer")
                .or_else(|| int_obj.get("Int"))
                .or_else(|| int_obj.get("UInt"))
            && let Some(s) = kind.as_str()
        {
            return s.to_ascii_lowercase();
        }
    }
    if let Some(ref_val) = obj.get("Ref") {
        if let Some(arr) = ref_val.as_array() {
            let (inner_val, mut_val) = if arr.len() >= 3 {
                (&arr[1], &arr[2])
            } else if arr.len() == 2 {
                (&arr[0], &arr[1])
            } else {
                return "&Unknown".to_owned();
            };
            let is_mut = mut_val
                .as_str()
                .is_some_and(|m| m.eq_ignore_ascii_case("mut"));
            if is_mut {
                *has_mut_ref = true;
            }
            let inner = charon_render_ty(inner_val, type_names, referenced_adts, has_mut_ref);
            return if is_mut {
                format!("&mut {inner}")
            } else {
                format!("&{inner}")
            };
        }
        if let Some(robj) = ref_val.as_object() {
            let is_mut = robj
                .get("kind")
                .or_else(|| robj.get("mutability"))
                .and_then(Value::as_str)
                .is_some_and(|m| m.eq_ignore_ascii_case("mut"));
            if is_mut {
                *has_mut_ref = true;
            }
            let inner = robj
                .get("ty")
                .map(|v| charon_render_ty(v, type_names, referenced_adts, has_mut_ref))
                .unwrap_or_else(|| "Unknown".to_owned());
            return if is_mut {
                format!("&mut {inner}")
            } else {
                format!("&{inner}")
            };
        }
    }
    if let Some(raw_ptr) = obj.get("RawPtr") {
        let inner = raw_ptr
            .as_array()
            .and_then(|a| a.first())
            .map(|v| charon_render_ty(v, type_names, referenced_adts, has_mut_ref))
            .unwrap_or_else(|| "Unknown".to_owned());
        return format!("*mut {inner}");
    }
    if let Some(adt) = obj.get("Adt") {
        let id_val = adt
            .get("id")
            .or_else(|| adt.as_array().and_then(|a| a.first()));
        let generics = adt
            .get("generics")
            .and_then(|g| g.get("types"))
            .and_then(Value::as_array)
            .or_else(|| {
                adt.as_array()
                    .and_then(|a| a.get(1))
                    .and_then(Value::as_array)
            });
        let rendered_generics: Vec<String> = generics
            .map(|tys| {
                tys.iter()
                    .map(|t| charon_render_ty(t, type_names, referenced_adts, has_mut_ref))
                    .collect()
            })
            .unwrap_or_default();

        if let Some(id_v) = id_val {
            if id_v.as_str() == Some("Tuple") || id_v.get("Tuple").is_some() {
                return format!("({})", rendered_generics.join(", "));
            }
            if let Some(builtin) = id_v.get("Builtin").or_else(|| id_v.get("Assumed"))
                && let Some(bname) = builtin.as_str()
            {
                return match bname {
                    "Slice" if rendered_generics.len() == 1 => {
                        format!("[{}]", rendered_generics[0])
                    }
                    "Str" => "str".to_owned(),
                    "Box" if rendered_generics.len() == 1 => {
                        format!("Box<{}>", rendered_generics[0])
                    }
                    other if rendered_generics.is_empty() => other.to_owned(),
                    other => format!("{other}<{}>", rendered_generics.join(", ")),
                };
            }
            let adt_id_key = id_v
                .get("Adt")
                .and_then(|v| {
                    v.as_u64()
                        .map(|n| n.to_string())
                        .or_else(|| v.as_str().map(str::to_owned))
                })
                .or_else(|| id_v.as_u64().map(|n| n.to_string()))
                .or_else(|| id_v.as_str().map(str::to_owned));
            if let Some(key) = adt_id_key {
                let name = type_names.get(&key).cloned().unwrap_or(key);
                referenced_adts.insert(name.clone());
                return if rendered_generics.is_empty() {
                    name
                } else {
                    format!("{name}<{}>", rendered_generics.join(", "))
                };
            }
        }
    }
    if let Some(v) = obj.get("TypeVar") {
        return format!("T{}", v);
    }
    "Unknown".to_owned()
}

fn charon_parse_type_decls(
    translated: &serde_json::Map<String, Value>,
) -> (BTreeMap<String, String>, BTreeMap<String, CharonTypeInfo>) {
    let mut id_to_name: BTreeMap<String, String> = BTreeMap::new();
    let Some(raw_types) = translated.get("type_decls") else {
        return (id_to_name, BTreeMap::new());
    };
    let entries = charon_item_entries(raw_types);

    // First pass: map def_id / index -> ADT name.
    for (idx_key, decl) in &entries {
        let def_id = decl
            .get("def_id")
            .and_then(|v| {
                v.as_u64()
                    .map(|n| n.to_string())
                    .or_else(|| v.as_str().map(str::to_owned))
            })
            .unwrap_or_else(|| idx_key.clone());
        let name = decl
            .get("item_meta")
            .and_then(|m| m.get("name"))
            .and_then(charon_path_to_string)
            .or_else(|| decl.get("name").and_then(charon_path_to_string))
            .unwrap_or_else(|| format!("Adt_{def_id}"));
        id_to_name.insert(def_id, name.clone());
        id_to_name.insert(idx_key.clone(), name);
    }

    // Second pass: resolve struct/enum fields.
    let mut by_name: BTreeMap<String, CharonTypeInfo> = BTreeMap::new();
    for (idx_key, decl) in &entries {
        let name = id_to_name
            .get(idx_key)
            .cloned()
            .unwrap_or_else(|| format!("Adt_{idx_key}"));
        let mut fields = Vec::new();
        let mut dummy_refs = BTreeSet::new();
        let mut dummy_mut = false;
        if let Some(kind) = decl.get("kind") {
            let struct_fields = kind.get("Struct").and_then(|s| {
                s.as_array()
                    .or_else(|| s.get("fields").and_then(Value::as_array))
            });
            if let Some(f_arr) = struct_fields {
                for (f_idx, field) in f_arr.iter().enumerate() {
                    let fname = field
                        .get("name")
                        .and_then(Value::as_str)
                        .map(str::to_owned)
                        .unwrap_or_else(|| f_idx.to_string());
                    let fty = field
                        .get("ty")
                        .map(|t| charon_render_ty(t, &id_to_name, &mut dummy_refs, &mut dummy_mut))
                        .unwrap_or_else(|| "Unknown".to_owned());
                    fields.push((fname, fty));
                }
            }
        }
        if !fields.is_empty() {
            by_name.insert(name.clone(), CharonTypeInfo { name, fields });
        }
    }
    (id_to_name, by_name)
}

fn charon_render_place(val: &Value) -> String {
    if let Some(s) = val.as_str() {
        return s.to_owned();
    }
    let Some(obj) = val.as_object() else {
        return val.to_string();
    };
    if let Some(var_id) = obj.get("var_id").and_then(Value::as_u64) {
        let mut base = format!("_{var_id}");
        if let Some(proj) = obj.get("projection").and_then(Value::as_array) {
            for p in proj {
                if p.as_str() == Some("Deref") || p.get("Deref").is_some() {
                    base = format!("Deref({base})");
                } else if let Some(field) = p.get("Field") {
                    let f_idx = field
                        .as_array()
                        .and_then(|a| a.last())
                        .and_then(Value::as_u64)
                        .or_else(|| field.get("field_id").and_then(Value::as_u64))
                        .or_else(|| field.as_u64())
                        .unwrap_or(0);
                    base = format!("{base}.#{f_idx}");
                }
            }
        }
        return base;
    }
    if let Some(kind) = obj.get("kind") {
        if let Some(l) = kind.get("Local").and_then(Value::as_u64) {
            return format!("_{l}");
        }
        if let Some(arr) = kind.get("Projection").and_then(Value::as_array)
            && arr.len() == 2
        {
            let base = charon_render_place(&arr[0]);
            if arr[1].as_str() == Some("Deref") || arr[1].get("Deref").is_some() {
                return format!("Deref({base})");
            }
            if let Some(field) = arr[1].get("Field") {
                let f_idx = field
                    .as_array()
                    .and_then(|a| a.last())
                    .and_then(Value::as_u64)
                    .or_else(|| field.as_u64())
                    .unwrap_or(0);
                return format!("{base}.#{f_idx}");
            }
        }
    }
    val.to_string()
}

fn charon_render_operand(val: &Value) -> String {
    if let Some(s) = val.as_str() {
        return s.to_owned();
    }
    let Some(obj) = val.as_object() else {
        return val.to_string();
    };
    if let Some(p) = obj.get("Copy").or_else(|| obj.get("Move")) {
        return charon_render_place(p);
    }
    if let Some(c) = obj.get("Const") {
        if let Some(s) = c.as_str() {
            return s.to_owned();
        }
        if let Some(v) = c.get("value").or_else(|| c.get("Literal")) {
            return v.to_string();
        }
        return c.to_string();
    }
    val.to_string()
}

fn charon_render_rvalue(val: &Value) -> String {
    if let Some(s) = val.as_str() {
        return s.to_owned();
    }
    let Some(obj) = val.as_object() else {
        return val.to_string();
    };
    if let Some(op) = obj.get("Use") {
        return charon_render_operand(op);
    }
    if let Some(arr) = obj.get("BinaryOp").and_then(Value::as_array)
        && arr.len() == 3
    {
        let op = arr[0].as_str().unwrap_or("BinOp");
        let lhs = charon_render_operand(&arr[1]);
        let rhs = charon_render_operand(&arr[2]);
        return format!("{op}({lhs}, {rhs})");
    }
    if let Some(arr) = obj.get("UnaryOp").and_then(Value::as_array)
        && arr.len() == 2
    {
        let op = arr[0].as_str().unwrap_or("UnOp");
        let arg = charon_render_operand(&arr[1]);
        return format!("{op}({arg})");
    }
    if let Some(arr) = obj.get("Ref").and_then(Value::as_array)
        && arr.len() >= 2
    {
        let place = charon_render_place(&arr[0]);
        let kind = arr[1].as_str().unwrap_or("Shared");
        return format!("Ref({kind}, {place})");
    }
    if let Some(arr) = obj.get("Aggregate").and_then(Value::as_array)
        && arr.len() == 2
    {
        let args: Vec<String> = arr[1]
            .as_array()
            .map(|a| a.iter().map(charon_render_operand).collect())
            .unwrap_or_default();
        return format!("Aggregate({})", args.join(", "));
    }
    val.to_string()
}

fn charon_flatten_statement(stmt: &Value, ops: &mut Vec<String>, is_pure: &mut bool) {
    if let Some(s) = stmt.as_str() {
        if !matches!(s, "Nop" | "Return") {
            ops.push(s.to_owned());
        } else if s == "Return" {
            ops.push("Return".to_owned());
        }
        return;
    }
    if let Some(arr) = stmt.as_array() {
        for item in arr {
            charon_flatten_statement(item, ops, is_pure);
        }
        return;
    }
    let Some(obj) = stmt.as_object() else {
        return;
    };
    // Unwrap Charon `Statement { span, content }` / `RawStatement` envelope if present.
    if let Some(content) = obj.get("content").or_else(|| obj.get("kind")) {
        charon_flatten_statement(content, ops, is_pure);
        return;
    }
    if let Some(seq) = obj.get("Sequence") {
        charon_flatten_statement(seq, ops, is_pure);
        return;
    }
    if let Some(assign) = obj.get("Assign") {
        if let Some(arr) = assign.as_array()
            && arr.len() == 2
        {
            let lhs = charon_render_place(&arr[0]);
            let rhs = charon_render_rvalue(&arr[1]);
            if lhs.starts_with("Deref(") {
                ops.push(format!("MutWrite({lhs}, {rhs})"));
            } else {
                ops.push(format!("{lhs} = {rhs}"));
            }
        }
        return;
    }
    if let Some(call) = obj.get("Call") {
        let func_name = call
            .get("func")
            .and_then(|f| {
                f.as_str()
                    .map(str::to_owned)
                    .or_else(|| charon_path_to_string(f))
            })
            .unwrap_or_else(|| call.to_string());
        if ops_contain_impure_effect(std::slice::from_ref(&func_name)) {
            *is_pure = false;
        }
        let args: Vec<String> = call
            .get("args")
            .and_then(Value::as_array)
            .map(|a| a.iter().map(charon_render_operand).collect())
            .unwrap_or_default();
        let dest = call
            .get("dest")
            .map(charon_render_place)
            .unwrap_or_else(|| "_0".to_owned());
        ops.push(format!("{dest} = Call({func_name}, {})", args.join(", ")));
        return;
    }
    if let Some(sw) = obj.get("Switch") {
        if let Some(if_arr) = sw.get("If").and_then(Value::as_array)
            && if_arr.len() == 3
        {
            let cond = charon_render_operand(&if_arr[0]);
            ops.push(format!("If({cond})"));
            charon_flatten_statement(&if_arr[1], ops, is_pure);
            ops.push("Else".to_owned());
            charon_flatten_statement(&if_arr[2], ops, is_pure);
            ops.push("EndIf".to_owned());
        } else {
            ops.push(format!("Switch({sw})"));
        }
        return;
    }
    if let Some(lp) = obj.get("Loop") {
        ops.push("Loop".to_owned());
        charon_flatten_statement(lp, ops, is_pure);
        ops.push("EndLoop".to_owned());
        return;
    }
    if obj.contains_key("Return") {
        ops.push("Return".to_owned());
        return;
    }
    if obj.contains_key("Nop")
        || obj.contains_key("StorageLive")
        || obj.contains_key("StorageDead")
        || obj.contains_key("Drop")
    {
        return;
    }
    if obj.contains_key("Panic") || obj.contains_key("Abort") {
        ops.push("Abort".to_owned());
        return;
    }
    ops.push(stmt.to_string());
}

fn parse_charon_translated(
    root: &serde_json::Map<String, Value>,
    translated_val: &Value,
) -> Result<Vec<MirFunctionSummary>, String> {
    let translated = translated_val
        .as_object()
        .ok_or_else(|| "Charon MIR JSON: `translated` must be a JSON object".to_owned())?;
    let crate_name = translated
        .get("crate_name")
        .and_then(Value::as_str)
        .unwrap_or("unknown")
        .to_owned();
    let repo = root
        .get("repo")
        .or_else(|| translated.get("repo"))
        .and_then(Value::as_str)
        .unwrap_or(&crate_name)
        .to_owned();

    let files = charon_extract_files(translated);
    let (type_names, type_infos) = charon_parse_type_decls(translated);

    let fun_decls_val = translated
        .get("fun_decls")
        .ok_or_else(|| "Charon MIR JSON: missing `translated.fun_decls`".to_owned())?;

    let mut out = Vec::new();
    for (idx_key, decl) in charon_item_entries(fun_decls_val) {
        let symbol = decl
            .get("item_meta")
            .and_then(|m| m.get("name"))
            .and_then(charon_path_to_string)
            .or_else(|| decl.get("name").and_then(charon_path_to_string))
            .unwrap_or_else(|| format!("fn_{idx_key}"));

        let span = decl.get("item_meta").and_then(|m| m.get("span"));
        let path = span
            .and_then(|s| {
                s.get("data")
                    .and_then(|d| d.get("file_id"))
                    .or_else(|| s.get("file_id"))
                    .and_then(|fid| {
                        fid.as_u64()
                            .map(|n| n.to_string())
                            .or_else(|| fid.as_str().map(str::to_owned))
                    })
                    .and_then(|fid| files.get(&fid).cloned())
                    .or_else(|| s.get("path").and_then(Value::as_str).map(str::to_owned))
            })
            .or_else(|| decl.get("path").and_then(Value::as_str).map(str::to_owned))
            .unwrap_or_else(|| "src/lib.rs".to_owned());

        let line = span
            .and_then(|s| {
                s.get("data")
                    .and_then(|d| d.get("beg"))
                    .and_then(|b| b.get("line"))
                    .or_else(|| s.get("beg").and_then(|b| b.get("line")))
                    .or_else(|| s.get("line"))
                    .and_then(Value::as_u64)
            })
            .or_else(|| decl.get("line").and_then(Value::as_u64))
            .map_or(1, |n| (n as usize).max(1));

        let mut referenced_adts = BTreeSet::new();
        let mut has_mut_ref = decl
            .get("has_mut_ref")
            .and_then(Value::as_bool)
            .unwrap_or(false);

        let sig = decl.get("signature");
        let param_types: Vec<String> = sig
            .and_then(|s| s.get("inputs"))
            .and_then(Value::as_array)
            .map(|inputs| {
                inputs
                    .iter()
                    .map(|ty| {
                        charon_render_ty(ty, &type_names, &mut referenced_adts, &mut has_mut_ref)
                    })
                    .collect()
            })
            .unwrap_or_default();

        let return_type = sig
            .and_then(|s| s.get("output"))
            .map(|ty| charon_render_ty(ty, &type_names, &mut referenced_adts, &mut has_mut_ref))
            .unwrap_or_else(default_unit_type);

        let mut is_pure = decl.get("is_pure").and_then(Value::as_bool).unwrap_or(true);
        if decl
            .get("signature")
            .and_then(|s| s.get("is_unsafe"))
            .and_then(Value::as_bool)
            == Some(true)
        {
            is_pure = false;
        }

        let mut normalized_mir_ops = Vec::new();
        if let Some(body) = decl.get("body") {
            if let Some(ops_arr) = body.get("ops").and_then(Value::as_array) {
                for op in ops_arr {
                    if let Some(s) = op.as_str() {
                        normalized_mir_ops.push(s.to_owned());
                    }
                }
            } else if let Some(inner_body) = body
                .get("Structured")
                .and_then(|s| s.get("body"))
                .or_else(|| body.get("body"))
                .or_else(|| body.get("statements"))
            {
                charon_flatten_statement(inner_body, &mut normalized_mir_ops, &mut is_pure);
            } else if body.is_array() || body.is_object() {
                charon_flatten_statement(body, &mut normalized_mir_ops, &mut is_pure);
            }
        }

        // Collect all referenced ADTs (plus transitive field ADTs).
        let mut resolved_adt_fields: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
        let mut queue: Vec<String> = referenced_adts.into_iter().collect();
        while let Some(adt_name) = queue.pop() {
            if resolved_adt_fields.contains_key(&adt_name) {
                continue;
            }
            if let Some(info) = type_infos.get(&adt_name) {
                resolved_adt_fields.insert(info.name.clone(), info.fields.clone());
                for (_, fty) in &info.fields {
                    let clean = fty
                        .trim_start_matches("&mut ")
                        .trim_start_matches('&')
                        .split('<')
                        .next()
                        .unwrap_or(fty)
                        .trim();
                    if type_infos.contains_key(clean) && !resolved_adt_fields.contains_key(clean) {
                        queue.push(clean.to_owned());
                    }
                }
            }
        }

        out.push(MirFunctionSummary {
            repo: repo.clone(),
            crate_name: crate_name.clone(),
            symbol,
            path,
            line,
            param_types,
            return_type,
            is_pure,
            has_mut_ref,
            normalized_mir_ops,
            resolved_adt_fields,
        });
    }

    Ok(out)
}

// ---------------------------------------------------------------------------
// Cross-crate MIR alpha-normalization, ADT resolution & equivalence hashing
// ---------------------------------------------------------------------------

struct AdtResolver<'a> {
    by_full: BTreeMap<&'a str, &'a [(String, String)]>,
    by_short: BTreeMap<&'a str, Option<&'a [(String, String)]>>,
    field_to_idx: BTreeMap<&'a str, Option<usize>>,
}

impl<'a> AdtResolver<'a> {
    fn new(adts: &'a BTreeMap<String, Vec<(String, String)>>) -> Self {
        let mut by_full = BTreeMap::new();
        let mut by_short: BTreeMap<&'a str, Option<&'a [(String, String)]>> = BTreeMap::new();
        let mut field_to_idx: BTreeMap<&'a str, Option<usize>> = BTreeMap::new();

        for (name, fields) in adts {
            let slice = fields.as_slice();
            by_full.insert(name.as_str(), slice);
            let short = name.rsplit("::").next().unwrap_or(name.as_str());
            by_short
                .entry(short)
                .and_modify(|slot| {
                    if *slot != Some(slice) {
                        *slot = None;
                    }
                })
                .or_insert(Some(slice));

            for (idx, (fname, _)) in fields.iter().enumerate() {
                field_to_idx
                    .entry(fname.as_str())
                    .and_modify(|slot| {
                        if *slot != Some(idx) {
                            *slot = None;
                        }
                    })
                    .or_insert(Some(idx));
            }
        }

        Self {
            by_full,
            by_short,
            field_to_idx,
        }
    }

    fn lookup_adt(&self, name: &str) -> Option<&'a [(String, String)]> {
        if let Some(fields) = self.by_full.get(name) {
            return Some(*fields);
        }
        let short = name.rsplit("::").next().unwrap_or(name);
        self.by_short.get(short).copied().flatten()
    }

    fn normalize_type(&self, raw: &str, depth: usize) -> String {
        let s = raw.trim();
        if depth > 8 {
            return s.to_owned();
        }
        if let Some(rest) = s.strip_prefix("&mut ") {
            return format!("&mut {}", self.normalize_type(rest, depth + 1));
        }
        if let Some(rest) = s.strip_prefix('&') {
            let rest = rest.trim_start();
            if let Some(after_lt) = rest.strip_prefix('\'')
                && let Some((_, ty_part)) = after_lt.split_once(char::is_whitespace)
            {
                let ty_part = ty_part.trim_start();
                if let Some(mut_inner) = ty_part.strip_prefix("mut ") {
                    return format!("&mut {}", self.normalize_type(mut_inner, depth + 1));
                }
                return format!("&{}", self.normalize_type(ty_part, depth + 1));
            }
            if let Some(mut_inner) = rest.strip_prefix("mut ") {
                return format!("&mut {}", self.normalize_type(mut_inner, depth + 1));
            }
            return format!("&{}", self.normalize_type(rest, depth + 1));
        }
        if s.starts_with('(') && s.ends_with(')') {
            let inner = &s[1..s.len() - 1];
            if inner.trim().is_empty() {
                return "()".to_owned();
            }
            let parts: Vec<String> = split_top_level(inner, ',')
                .into_iter()
                .map(|p| self.normalize_type(p, depth + 1))
                .collect();
            return format!("({})", parts.join(", "));
        }
        if s.starts_with('[') && s.ends_with(']') {
            let inner = &s[1..s.len() - 1];
            if let Some((elem, len)) = inner.rsplit_once(';') {
                return format!("[{}; {}]", self.normalize_type(elem, depth + 1), len.trim());
            }
            return format!("[{}]", self.normalize_type(inner, depth + 1));
        }

        // Canonicalize standard library path prefixes.
        let stripped = s
            .trim_start_matches("::")
            .replace("core::option::Option", "Option")
            .replace("std::option::Option", "Option")
            .replace("core::result::Result", "Result")
            .replace("std::result::Result", "Result")
            .replace("alloc::vec::Vec", "Vec")
            .replace("std::vec::Vec", "Vec")
            .replace("alloc::string::String", "String")
            .replace("std::string::String", "String")
            .replace("core::primitive::", "");

        if let Some(lt_idx) = stripped.find('<')
            && stripped.ends_with('>')
        {
            let head = stripped[..lt_idx].trim();
            let args_inner = &stripped[lt_idx + 1..stripped.len() - 1];
            let norm_args: Vec<String> = split_top_level(args_inner, ',')
                .into_iter()
                .map(|a| self.normalize_type(a, depth + 1))
                .collect();
            if let Some(fields) = self.lookup_adt(head) {
                let norm_fields: Vec<String> = fields
                    .iter()
                    .map(|(_, fty)| self.normalize_type(fty, depth + 1))
                    .collect();
                return format!("ADT({})", norm_fields.join(","));
            }
            return format!("{head}<{}>", norm_args.join(", "));
        }

        if let Some(fields) = self.lookup_adt(&stripped) {
            let norm_fields: Vec<String> = fields
                .iter()
                .map(|(_, fty)| self.normalize_type(fty, depth + 1))
                .collect();
            return format!("ADT({})", norm_fields.join(","));
        }

        stripped
    }
}

fn split_top_level(s: &str, sep: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '<' | '[' | '{' => depth += 1,
            ')' | '>' | ']' | '}' => depth = depth.saturating_sub(1),
            c if c == sep && depth == 0 => {
                let seg = s[start..idx].trim();
                if !seg.is_empty() {
                    parts.push(seg);
                }
                start = idx + c.len_utf8();
            }
            _ => {}
        }
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

fn is_non_semantic_mir_op(op: &str) -> bool {
    let trimmed = op.trim();
    trimmed.is_empty()
        || trimmed == "Nop"
        || trimmed.starts_with("StorageLive")
        || trimmed.starts_with("StorageDead")
        || trimmed.starts_with("FakeRead")
        || trimmed.starts_with("DebugVar")
        || trimmed.starts_with("AscribeUserType")
}

/// MIR / Rust keywords, built-in opcodes, and primitive types preserved literally during
/// alpha-normalization.
const MIR_RESERVED_TOKENS: &[&str] = &[
    "Assign",
    "Return",
    "Switch",
    "If",
    "Else",
    "EndIf",
    "Match",
    "Call",
    "Binary",
    "Unary",
    "Cast",
    "Ref",
    "Shared",
    "Mut",
    "MutRef",
    "MutWrite",
    "BackwardOut",
    "Deref",
    "Aggregate",
    "Discriminant",
    "Field",
    "Index",
    "Len",
    "Add",
    "Sub",
    "Mul",
    "Div",
    "Rem",
    "CheckedAdd",
    "CheckedSub",
    "CheckedMul",
    "WrappingAdd",
    "WrappingSub",
    "WrappingMul",
    "SaturatingAdd",
    "SaturatingSub",
    "Eq",
    "Ne",
    "Lt",
    "Le",
    "Gt",
    "Ge",
    "And",
    "Or",
    "Not",
    "Neg",
    "BitAnd",
    "BitOr",
    "BitXor",
    "Shl",
    "Shr",
    "Const",
    "Move",
    "Copy",
    "Loop",
    "EndLoop",
    "Break",
    "Continue",
    "Abort",
    "Some",
    "None",
    "Ok",
    "Err",
    "true",
    "false",
    "bool",
    "char",
    "str",
    "u8",
    "u16",
    "u32",
    "u64",
    "u128",
    "usize",
    "i8",
    "i16",
    "i32",
    "i64",
    "i128",
    "isize",
    "String",
    "Option",
    "Result",
    "Vec",
    "ADT",
    "as",
    "mut",
    "let",
    "in",
];

#[derive(Debug, Clone, PartialEq, Eq)]
enum MirTok {
    Ident(String),
    Number(String),
    StrLit(String),
    Punct(String),
}

fn tokenize_mir_op(op: &str) -> Vec<MirTok> {
    let mut out = Vec::new();
    let chars: Vec<char> = op.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '"' {
            let start = i;
            i += 1;
            while i < chars.len() {
                if chars[i] == '\\' {
                    i = (i + 2).min(chars.len());
                } else if chars[i] == '"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            out.push(MirTok::StrLit(chars[start..i].iter().collect()));
            continue;
        }
        if c.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            out.push(MirTok::Number(chars[start..i].iter().collect()));
            continue;
        }
        if c.is_ascii_alphabetic() || c == '_' || c == '%' {
            let start = i;
            i += 1;
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            out.push(MirTok::Ident(chars[start..i].iter().collect()));
            continue;
        }
        // Two-character punctuation operators (`::`, `->`, `==`, `!=`, `<=`, `>=`, `&&`, `||`, `<<`, `>>`, `.#`).
        if i + 1 < chars.len() {
            let two: String = [c, chars[i + 1]].iter().collect();
            if matches!(
                two.as_str(),
                "::" | "->" | "==" | "!=" | "<=" | ">=" | "&&" | "||" | "<<" | ">>" | ".#"
            ) {
                out.push(MirTok::Punct(two));
                i += 2;
                continue;
            }
        }
        out.push(MirTok::Punct(c.to_string()));
        i += 1;
    }
    out
}

fn is_bb_label(tok: &str) -> bool {
    tok.strip_prefix("bb")
        .is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()))
}

fn alpha_normalize_mir_ops(
    summary: &MirFunctionSummary,
    resolver: &AdtResolver<'_>,
) -> Vec<String> {
    let mut locals: BTreeMap<String, String> = BTreeMap::new();
    let mut blocks: BTreeMap<String, String> = BTreeMap::new();
    let self_short = summary
        .symbol
        .rsplit("::")
        .next()
        .unwrap_or(summary.symbol.as_str());

    let mut normalized_ops = Vec::new();
    for raw_op in &summary.normalized_mir_ops {
        if is_non_semantic_mir_op(raw_op) {
            continue;
        }
        // Canonicalize leading `*place = rhs` into `MutWrite(Deref(place), rhs)` so rustc MIR
        // and Charon LLBC `&mut` backward updates share one canonical form.
        let rewritten_op = if let Some((lhs, rhs)) = raw_op.trim().split_once('=')
            && !rhs.starts_with('=')
            && lhs.trim().starts_with('*')
            && !lhs.trim().ends_with('!')
            && !lhs.trim().ends_with('<')
            && !lhs.trim().ends_with('>')
        {
            let target = lhs.trim().trim_start_matches('*').trim();
            format!("MutWrite(Deref({target}), {})", rhs.trim())
        } else {
            raw_op.trim().to_owned()
        };

        let toks = tokenize_mir_op(&rewritten_op);
        let mut norm_toks = Vec::with_capacity(toks.len());
        let mut i = 0usize;
        while i < toks.len() {
            match &toks[i] {
                MirTok::Punct(p) if p == "." => {
                    if let Some(next) = toks.get(i + 1) {
                        match next {
                            MirTok::Number(n) if n.bytes().all(|b| b.is_ascii_digit()) => {
                                norm_toks.push(format!(".#{n}"));
                                i += 2;
                                continue;
                            }
                            MirTok::Ident(field) => {
                                let is_method_call = matches!(
                                    toks.get(i + 2),
                                    Some(MirTok::Punct(lp)) if lp == "(" || lp == "::"
                                );
                                if !is_method_call
                                    && let Some(idx) =
                                        resolver.field_to_idx.get(field.as_str()).copied().flatten()
                                {
                                    norm_toks.push(format!(".#{idx}"));
                                    i += 2;
                                    continue;
                                }
                                norm_toks.push(format!(".{field}"));
                                i += 2;
                                continue;
                            }
                            _ => {}
                        }
                    }
                    norm_toks.push(p.clone());
                }
                MirTok::Punct(p) if p == ".#" => {
                    if let Some(MirTok::Number(n)) = toks.get(i + 1) {
                        norm_toks.push(format!(".#{n}"));
                        i += 2;
                        continue;
                    }
                    norm_toks.push(p.clone());
                }
                MirTok::Punct(p) => norm_toks.push(p.clone()),
                MirTok::Number(n) => norm_toks.push(n.clone()),
                MirTok::StrLit(s) => norm_toks.push(s.clone()),
                MirTok::Ident(ident) => {
                    let prev_is_path = matches!(
                        toks.get(i.wrapping_sub(1)),
                        Some(MirTok::Punct(p)) if p == "::"
                    );
                    let next_is_path = matches!(
                        toks.get(i + 1),
                        Some(MirTok::Punct(p)) if p == "::"
                    );
                    let next_is_call = matches!(
                        toks.get(i + 1),
                        Some(MirTok::Punct(p)) if p == "("
                    );

                    // Collapse qualified ADT paths like `crate_a::Point` -> `ADT(...)`.
                    if next_is_path {
                        let mut full_path = ident.clone();
                        let mut j = i;
                        while matches!(toks.get(j + 1), Some(MirTok::Punct(p)) if p == "::")
                            && let Some(MirTok::Ident(seg)) = toks.get(j + 2)
                        {
                            full_path.push_str("::");
                            full_path.push_str(seg);
                            j += 2;
                        }
                        if resolver.lookup_adt(&full_path).is_some() {
                            norm_toks.push(resolver.normalize_type(&full_path, 0));
                            i = j + 1;
                            continue;
                        }
                        if full_path == summary.symbol {
                            norm_toks.push("$SELF".to_owned());
                            i = j + 1;
                            continue;
                        }
                        norm_toks.push(full_path);
                        i = j + 1;
                        continue;
                    }

                    if ident == "_0" {
                        norm_toks.push("$RET".to_owned());
                    } else if is_bb_label(ident) {
                        let next_id = blocks.len();
                        let mapped = blocks
                            .entry(ident.clone())
                            .or_insert_with(|| format!("$BB{next_id}"));
                        norm_toks.push(mapped.clone());
                    } else if ident == &summary.symbol || ident == self_short {
                        norm_toks.push("$SELF".to_owned());
                    } else if resolver.lookup_adt(ident).is_some() {
                        norm_toks.push(resolver.normalize_type(ident, 0));
                    } else if MIR_RESERVED_TOKENS.contains(&ident.as_str())
                        || prev_is_path
                        || next_is_call
                    {
                        norm_toks.push(ident.clone());
                    } else {
                        let next_id = locals.len();
                        let mapped = locals
                            .entry(ident.clone())
                            .or_insert_with(|| format!("$L{next_id}"));
                        norm_toks.push(mapped.clone());
                    }
                }
            }
            i += 1;
        }

        if !norm_toks.is_empty() {
            normalized_ops.push(norm_toks.join(" "));
        }
    }
    normalized_ops
}

fn mir_fingerprint(signature_key: &str, has_mut_ref: bool, alpha_ops: &[String]) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"vein-mir-equiv-v1\0");
    hasher.update(signature_key.as_bytes());
    hasher.update(b"\0");
    hasher.update(if has_mut_ref { b"mut\0" } else { b"imm\0" });
    for op in alpha_ops {
        hasher.update(op.as_bytes());
        hasher.update(b"\0");
    }
    hasher.finalize().to_hex().to_string()
}

/// Compute the deterministic `(mir_hash, mir_summary)` pair for a single pure
/// [`MirFunctionSummary`], returning `None` fail-closed when the summary is impure
/// or has no normalized MIR operations.
pub fn compute_mir_entry_fingerprint(summary: &MirFunctionSummary) -> Option<(String, String)> {
    if !summary.is_pure
        || summary.normalized_mir_ops.is_empty()
        || ops_contain_impure_effect(&summary.normalized_mir_ops)
        || summary
            .param_types
            .iter()
            .any(|t| type_contains_impure_marker(t))
        || type_contains_impure_marker(&summary.return_type)
    {
        return None;
    }
    let resolver = AdtResolver::new(&summary.resolved_adt_fields);
    let norm_params: Vec<String> = summary
        .param_types
        .iter()
        .map(|t| resolver.normalize_type(t, 0))
        .collect();
    let norm_ret = resolver.normalize_type(&summary.return_type, 0);
    let signature_key = format!("({}) -> {norm_ret}", norm_params.join(", "));
    let has_mut_ref = summary.has_mut_ref || norm_params.iter().any(|t| t.starts_with("&mut "));
    let alpha_ops = alpha_normalize_mir_ops(summary, &resolver);
    if alpha_ops.is_empty() {
        return None;
    }
    let hash = mir_fingerprint(&signature_key, has_mut_ref, &alpha_ops);
    let raw_summary = format!(
        "{signature_key} | {} ops | {}",
        alpha_ops.len(),
        alpha_ops.join("; ")
    );
    let bounded_summary = crate::fleet_index::truncate_utf8_bytes(&raw_summary, 512);
    Some((hash, bounded_summary))
}

type MirEquivBucketKey = (String, bool, String);
type MirEquivBucketEntry<'a> = (&'a MirFunctionSummary, usize);

/// Find MIR-level semantic equivalences across pure [`MirFunctionSummary`] items by
/// alpha-normalizing MIR op sequences, normalizing `&mut` backward-function updates,
/// expanding cross-file resolved ADT field layouts, and hashing with BLAKE3.
///
/// Impure functions (`is_pure == false` or containing IO/FFI/unsafe/raw-pointer ops) are
/// rejected fail-closed.
pub fn find_mir_equivalences(summaries: &[MirFunctionSummary]) -> Vec<MirEquivMatch> {
    let mut buckets: BTreeMap<MirEquivBucketKey, Vec<MirEquivBucketEntry<'_>>> = BTreeMap::new();

    for summary in summaries {
        if !summary.is_pure
            || summary.normalized_mir_ops.is_empty()
            || ops_contain_impure_effect(&summary.normalized_mir_ops)
            || summary
                .param_types
                .iter()
                .any(|t| type_contains_impure_marker(t))
            || type_contains_impure_marker(&summary.return_type)
        {
            continue;
        }
        let resolver = AdtResolver::new(&summary.resolved_adt_fields);
        let norm_params: Vec<String> = summary
            .param_types
            .iter()
            .map(|t| resolver.normalize_type(t, 0))
            .collect();
        let norm_ret = resolver.normalize_type(&summary.return_type, 0);
        let signature_key = format!("({}) -> {norm_ret}", norm_params.join(", "));
        let has_mut_ref = summary.has_mut_ref || norm_params.iter().any(|t| t.starts_with("&mut "));
        let alpha_ops = alpha_normalize_mir_ops(summary, &resolver);
        if alpha_ops.is_empty() {
            continue;
        }
        let hash = mir_fingerprint(&signature_key, has_mut_ref, &alpha_ops);
        buckets
            .entry((signature_key, has_mut_ref, hash))
            .or_default()
            .push((summary, alpha_ops.len()));
    }

    let mut matches = Vec::new();
    for ((signature_key, has_mut_ref, mir_blake3), mut group) in buckets {
        if group.len() < 2 {
            continue;
        }
        group.sort_by(|(a, _), (b, _)| {
            (
                a.repo.as_str(),
                a.crate_name.as_str(),
                a.path.as_str(),
                a.line,
                a.symbol.as_str(),
            )
                .cmp(&(
                    b.repo.as_str(),
                    b.crate_name.as_str(),
                    b.path.as_str(),
                    b.line,
                    b.symbol.as_str(),
                ))
        });

        for i in 0..group.len() {
            let (left, op_count) = group[i];
            for &(right, _) in &group[i + 1..] {
                if left.repo == right.repo
                    && left.crate_name == right.crate_name
                    && left.path == right.path
                    && left.line == right.line
                    && left.symbol == right.symbol
                {
                    continue;
                }
                matches.push(MirEquivMatch {
                    left_repo: left.repo.clone(),
                    left_crate: left.crate_name.clone(),
                    left_symbol: left.symbol.clone(),
                    left_path: left.path.clone(),
                    left_line: left.line,
                    right_repo: right.repo.clone(),
                    right_crate: right.crate_name.clone(),
                    right_symbol: right.symbol.clone(),
                    right_path: right.path.clone(),
                    right_line: right.line,
                    mir_blake3: mir_blake3.clone(),
                    signature_key: signature_key.clone(),
                    has_mut_ref,
                    normalized_op_count: op_count,
                });
            }
        }
    }

    matches.sort_by(|a, b| {
        (
            a.mir_blake3.as_str(),
            a.left_repo.as_str(),
            a.left_crate.as_str(),
            a.left_path.as_str(),
            a.left_line,
            a.left_symbol.as_str(),
            a.right_repo.as_str(),
            a.right_crate.as_str(),
            a.right_path.as_str(),
            a.right_line,
            a.right_symbol.as_str(),
        )
            .cmp(&(
                b.mir_blake3.as_str(),
                b.left_repo.as_str(),
                b.left_crate.as_str(),
                b.left_path.as_str(),
                b.left_line,
                b.left_symbol.as_str(),
                b.right_repo.as_str(),
                b.right_crate.as_str(),
                b.right_path.as_str(),
                b.right_line,
                b.right_symbol.as_str(),
            ))
    });

    matches
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_native_mir_json_and_matches_across_alpha_and_mut_backward_ops() {
        let json = serde_json::json!({
            "schema_version": 1,
            "functions": [
                {
                    "repo": "ws",
                    "crate_name": "crate-a",
                    "symbol": "bump_counter",
                    "path": "crates/crate-a/src/lib.rs",
                    "line": 12,
                    "param_types": ["&mut u64", "u64"],
                    "return_type": "u64",
                    "is_pure": true,
                    "has_mut_ref": true,
                    "normalized_mir_ops": [
                        "StorageLive(_3)",
                        "_3 = WrappingAdd(Deref(_1), _2)",
                        "*_1 = _3",
                        "_0 = _3",
                        "StorageDead(_3)",
                        "Return"
                    ],
                    "resolved_adt_fields": {}
                },
                {
                    "repo": "ws",
                    "crate_name": "crate-b",
                    "symbol": "advance_seq",
                    "path": "crates/crate-b/src/seq.rs",
                    "line": 44,
                    "param_types": ["&mut u64", "u64"],
                    "return_type": "u64",
                    "is_pure": true,
                    "has_mut_ref": true,
                    "normalized_mir_ops": [
                        "next_val = WrappingAdd(Deref(state), delta)",
                        "MutWrite(Deref(state), next_val)",
                        "_0 = next_val",
                        "Return"
                    ],
                    "resolved_adt_fields": {}
                }
            ]
        })
        .to_string();

        let summaries = parse_mir_json(&json).expect("native MIR JSON should parse");
        assert_eq!(summaries.len(), 2);
        let matches = find_mir_equivalences(&summaries);
        assert_eq!(matches.len(), 1, "{matches:#?}");
        assert_eq!(matches[0].left_crate, "crate-a");
        assert_eq!(matches[0].right_crate, "crate-b");
        assert_eq!(matches[0].left_symbol, "bump_counter");
        assert_eq!(matches[0].right_symbol, "advance_seq");
        assert!(matches[0].has_mut_ref);
        assert_eq!(matches[0].signature_key, "(&mut u64, u64) -> u64");
        assert_eq!(matches[0].mir_blake3.len(), 64);
    }

    #[test]
    fn parses_charon_llbc_translated_fun_decls_and_resolves_cross_file_adts() {
        let charon_a = serde_json::json!({
            "repo": "repo-a",
            "translated": {
                "crate_name": "geom_a",
                "files": ["src/point.rs"],
                "type_decls": [
                    {
                        "def_id": 0,
                        "item_meta": { "name": [{"Ident": ["geom_a", 0]}, {"Ident": ["Point", 0]}] },
                        "kind": {
                            "Struct": [
                                { "name": "x", "ty": { "Literal": { "Integer": "U64" } } },
                                { "name": "y", "ty": { "Literal": { "Integer": "U64" } } }
                            ]
                        }
                    }
                ],
                "fun_decls": [
                    {
                        "item_meta": {
                            "name": [{"Ident": ["geom_a", 0]}, {"Ident": ["manhattan", 0]}],
                            "span": { "data": { "file_id": 0, "beg": { "line": 10 } } }
                        },
                        "signature": {
                            "inputs": [
                                { "Ref": [0, { "Adt": { "id": { "Adt": 0 }, "generics": { "types": [] } } }, "Shared"] }
                            ],
                            "output": { "Literal": { "Integer": "U64" } }
                        },
                        "body": {
                            "Structured": {
                                "body": {
                                    "Sequence": [
                                        {
                                            "Assign": [
                                                { "var_id": 0, "projection": [] },
                                                {
                                                    "BinaryOp": [
                                                        "WrappingAdd",
                                                        { "Copy": { "var_id": 1, "projection": ["Deref", { "Field": [0, 0] }] } },
                                                        { "Copy": { "var_id": 1, "projection": ["Deref", { "Field": [0, 1] }] } }
                                                    ]
                                                }
                                            ]
                                        },
                                        "Return"
                                    ]
                                }
                            }
                        }
                    }
                ]
            }
        })
        .to_string();

        let native_b = serde_json::json!([
            {
                "repo": "repo-b",
                "crate_name": "geom_b",
                "symbol": "geom_b::norm_l1",
                "path": "src/coord.rs",
                "line": 25,
                "param_types": ["&geom_b::Coord"],
                "return_type": "u64",
                "is_pure": true,
                "has_mut_ref": false,
                "normalized_mir_ops": [
                    "_0 = WrappingAdd(Deref(c).a, Deref(c).b)",
                    "Return"
                ],
                "resolved_adt_fields": {
                    "geom_b::Coord": [["a", "u64"], ["b", "u64"]]
                }
            },
            {
                "repo": "repo-c",
                "crate_name": "geom_c",
                "symbol": "geom_c::norm_u32",
                "path": "src/coord32.rs",
                "line": 8,
                "param_types": ["&geom_c::Coord32"],
                "return_type": "u64",
                "is_pure": true,
                "has_mut_ref": false,
                "normalized_mir_ops": [
                    "_0 = WrappingAdd(Deref(c).a, Deref(c).b)",
                    "Return"
                ],
                "resolved_adt_fields": {
                    "geom_c::Coord32": [["a", "u32"], ["b", "u32"]]
                }
            }
        ])
        .to_string();

        let mut all = parse_mir_json(&charon_a).expect("Charon LLBC JSON should parse");
        assert_eq!(all.len(), 1);
        assert_eq!(all[0].path, "src/point.rs");
        assert_eq!(all[0].line, 10);
        assert!(all[0].resolved_adt_fields.contains_key("geom_a::Point"));

        all.extend(parse_mir_json(&native_b).expect("native array JSON should parse"));
        let matches = find_mir_equivalences(&all);
        assert_eq!(matches.len(), 1, "{matches:#?}");
        assert_eq!(matches[0].left_crate, "geom_a");
        assert_eq!(matches[0].right_crate, "geom_b");
        assert_eq!(matches[0].signature_key, "(&ADT(u64,u64)) -> u64");
    }

    #[test]
    fn fails_closed_on_impure_or_io_mutating_summaries() {
        let json = serde_json::json!([
            {
                "repo": "ws",
                "crate_name": "a",
                "symbol": "log_a",
                "path": "crates/a/src/lib.rs",
                "line": 1,
                "param_types": ["&str"],
                "return_type": "()",
                "is_pure": true,
                "has_mut_ref": false,
                "normalized_mir_ops": [
                    "_0 = Call(std::io::stdout::write_all, _1)",
                    "Return"
                ],
                "resolved_adt_fields": {}
            },
            {
                "repo": "ws",
                "crate_name": "b",
                "symbol": "log_b",
                "path": "crates/b/src/lib.rs",
                "line": 1,
                "param_types": ["&str"],
                "return_type": "()",
                "is_pure": true,
                "has_mut_ref": false,
                "normalized_mir_ops": [
                    "_0 = Call(std::io::stdout::write_all, _1)",
                    "Return"
                ],
                "resolved_adt_fields": {}
            },
            {
                "repo": "ws",
                "crate_name": "a",
                "symbol": "impure_flag_a",
                "path": "crates/a/src/lib.rs",
                "line": 20,
                "param_types": ["u32"],
                "return_type": "u32",
                "is_pure": false,
                "has_mut_ref": false,
                "normalized_mir_ops": ["_0 = Add(_1, 1u32)", "Return"],
                "resolved_adt_fields": {}
            },
            {
                "repo": "ws",
                "crate_name": "b",
                "symbol": "impure_flag_b",
                "path": "crates/b/src/lib.rs",
                "line": 20,
                "param_types": ["u32"],
                "return_type": "u32",
                "is_pure": false,
                "has_mut_ref": false,
                "normalized_mir_ops": ["_0 = Add(_1, 1u32)", "Return"],
                "resolved_adt_fields": {}
            }
        ])
        .to_string();

        let summaries = parse_mir_json(&json).expect("valid JSON");
        assert!(summaries.iter().all(|s| !s.is_pure));
        assert!(find_mir_equivalences(&summaries).is_empty());
    }
}
