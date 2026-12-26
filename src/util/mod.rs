//! Compiler-driver utility helpers for formatting MIR `DefId`s, reading `#[pn::*]`
//! attributes, and performing panic-free MIR type instantiation/normalization and
//! instance resolution across monomorphized and polymorphic bodies.
//!
//! # Key Invariants
//! - [`format_name`] / [`format_def_id_debug`] strips only the outer `DefId(k:i ~ ...)`
//!   wrapper and the leading crate disambiguator hash `[xxxx]`, preserving any
//!   subsequent brackets (e.g. slice/array impl paths `[T]`, `[u8; 4]`) and tuple
//!   parentheses.
//! - [`extract_pn_attr_str`] handles both key-value (`#[pn::spec = "..."]`) and
//!   parenthesized (`#[pn::spec("...")]`) tool attributes while scoping bare stems
//!   such as `"spec"` strictly to the `pn::` namespace.
//! - [`safe_instantiate_mir_ty`], [`safe_normalize_ty`], and [`safe_resolve_instance`]
//!   fall back gracefully when encountering uninstantiated generic parameters instead
//!   of triggering rustc normalization ICEs.

pub mod mem_watcher;
pub mod mir_dot;

use std::io::Write;
use std::rc::Rc;

use rustc_attr_ir::HasAttrs;
use rustc_hir::def_id::DefId;
use rustc_middle::ty;
use rustc_middle::ty::TyCtxt;

#[macro_export]
macro_rules! unrecoverable {
    ($fmt:expr) => (
        panic!(concat!("unrecoverable: ", stringify!($fmt)));
    );
    ($fmt:expr, $($arg:tt)+) => (
        panic!(concat!("unrecoverable: ", stringify!($fmt)), $($arg)+)
    );
}

fn crate_name(tcx: TyCtxt<'_>, def_id: DefId) -> String {
    tcx.crate_name(def_id.krate).as_str().to_string()
}

/// Strip the `DefId(k:i ~ ...)` wrapper and leading crate disambiguator `[hash]`
/// from a `DefId` debug string without truncating later `[T]` / `[T; N]` brackets
/// or stripping tuple closing parentheses.
pub fn format_def_id_debug(raw: &str) -> String {
    let inner = raw.split_once("~ ").map(|(_, rest)| rest).unwrap_or(raw);
    let trimmed = inner.strip_suffix(')').unwrap_or(inner);
    if let Some((lhs, after_open)) = trimmed.split_once('[')
        && let Some((_, rhs)) = after_open.split_once(']')
    {
        format!("{lhs}{rhs}")
    } else {
        trimmed.to_string()
    }
}

/// Format a `DefId` as a disambiguator-free crate-qualified path string
/// (e.g. `std::thread::{impl#2}::join`).
pub fn format_name(def_id: DefId) -> String {
    format_def_id_debug(&format!("{def_id:?}"))
}

pub fn def_id_as_qualified_name_str(tcx: TyCtxt<'_>, def_id: DefId) -> Rc<str> {
    let mut name = format!("/{}/", crate_name(tcx, def_id));
    name.push_str(&tcx.def_path_str(def_id));
    if tcx.def_kind(def_id).is_fn_like() {
        let fn_ty = tcx.type_of(def_id).skip_binder();
        name.push('(');
        let fn_sig = if fn_ty.is_fn() {
            fn_ty.fn_sig(tcx).skip_binder()
        } else if let ty::Closure(_, args) = fn_ty.kind() {
            args.as_closure().sig().skip_binder()
        } else {
            unreachable!()
        };
        let mut first = true;
        for param_ty in fn_sig.inputs() {
            if first {
                first = false;
            } else {
                name.push(',')
            }
            name.push_str(&format!("{param_ty:?}"));
        }
        name.push_str(")->");
        name.push_str(&format!("{:?}", fn_sig.output()));
    }
    Rc::from(name.as_str())
}

/// Check whether `def_id` carries a `pn` tool or derive-helper attribute matching
/// `attr_stem` (e.g. `#[pn::pn_spawn]`, `#[pn::spec]`).
pub fn has_pn_attribute(tcx: TyCtxt<'_>, def_id: DefId, attr_stem: &str) -> bool {
    let name = rustc_span::symbol::Symbol::intern(attr_stem);
    let pn_sym = rustc_span::symbol::Symbol::intern("pn");
    def_id.get_attrs(&tcx).iter().any(|attr| match attr {
        rustc_attr_ir::Attribute::Tool { item, .. }
        | rustc_attr_ir::Attribute::DeriveHelper(item) => {
            let segs = &item.path.segments;
            if attr_stem.starts_with("pn_") {
                segs.last().is_some_and(|s| *s == name)
            } else {
                segs.len() >= 2 && segs[segs.len() - 2] == pn_sym && segs[segs.len() - 1] == name
            }
        }
        _ => false,
    })
}

/// Extract string literal arguments from `#[pn::<attr_stem>("...")]` or
/// `#[pn::<attr_stem> = "..."]` attributes on `def_id`.
///
/// Bare stems without a `pn_` prefix (such as `"spec"`) require an immediately
/// preceding `pn` path segment (`#[pn::spec(...)]`) so unrelated tool attributes
/// are never misinterpreted.
pub fn extract_pn_attr_str(tcx: TyCtxt<'_>, def_id: DefId, attr_stem: &str) -> Vec<String> {
    let name = rustc_span::symbol::Symbol::intern(attr_stem);
    let pn_sym = rustc_span::symbol::Symbol::intern("pn");
    let mut out = Vec::new();
    for attr in def_id.get_attrs(&tcx) {
        let item = match attr {
            rustc_attr_ir::Attribute::Tool { item, .. }
            | rustc_attr_ir::Attribute::DeriveHelper(item) => item,
            _ => continue,
        };
        let segs = &item.path.segments;
        let matched = if attr_stem.starts_with("pn_") {
            segs.last().is_some_and(|s| *s == name)
        } else {
            segs.len() >= 2 && segs[segs.len() - 2] == pn_sym && segs[segs.len() - 1] == name
        };
        if !matched {
            continue;
        }
        match &item.args {
            rustc_attr_ir::AttrArgs::Eq { expr, .. } => {
                if let Some(sym) = expr.kind.str() {
                    out.push(sym.as_str().to_string());
                }
            }
            rustc_attr_ir::AttrArgs::Delimited(delim) => {
                for tt in delim.tokens.iter() {
                    if let rustc_ast::tokenstream::TokenTree::Token(tok, _) = tt
                        && let rustc_ast::token::TokenKind::Literal(lit) = tok.kind
                        && let Ok(lit_kind) = rustc_ast::ast::LitKind::from_token_lit(lit)
                        && let Some(sym) = lit_kind.str()
                    {
                        out.push(sym.as_str().to_string());
                    }
                }
            }
            rustc_attr_ir::AttrArgs::Empty => {}
        }
    }
    out
}

pub fn pretty_print_mir(tcx: TyCtxt<'_>, def_id: DefId) {
    if !matches!(
        tcx.def_kind(def_id),
        rustc_hir::def::DefKind::Struct | rustc_hir::def::DefKind::Variant
    ) {
        let mut stdout = std::io::stdout();
        stdout.write_fmt(format_args!("{:?}", def_id)).unwrap();
        rustc_middle::mir::write_mir_pretty(tcx, &mut stdout).unwrap();
        let _ = stdout.flush();
    }
}

/// Safely instantiate and normalize a MIR type/const within `instance`'s `typing_env`.
/// For uninstantiated polymorphic bodies (e.g. generic library functions with `T` or `N`),
/// normalization can fail with `NormalizationError`; fall back to raw instantiated
/// region-erased form instead of panicking.
pub fn safe_instantiate_mir_ty<'tcx, T>(
    tcx: TyCtxt<'tcx>,
    instance: ty::Instance<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    value: T,
) -> T
where
    T: ty::TypeFoldable<TyCtxt<'tcx>> + Copy,
{
    let binder = ty::EarlyBinder::bind(tcx, value);
    instance
        .try_instantiate_mir_and_normalize_erasing_regions(tcx, typing_env, binder)
        .unwrap_or_else(|_| {
            let instantiated = if matches!(instance.def, ty::InstanceKind::Item(_)) {
                binder.instantiate(tcx, instance.args)
            } else {
                binder.instantiate_identity()
            };
            tcx.erase_and_anonymize_regions(instantiated.skip_normalization())
        })
}

/// Safely normalize an unnormalized type/const under `typing_env`, falling back to region erasure
/// when polymorphic projections cannot be normalized.
pub fn safe_normalize_ty<'tcx, T>(
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    value: ty::Unnormalized<'tcx, T>,
) -> T
where
    T: ty::TypeFoldable<TyCtxt<'tcx>> + Copy,
{
    tcx.try_normalize_erasing_regions(typing_env, value)
        .unwrap_or_else(|_| tcx.erase_and_anonymize_regions(value.skip_normalization()))
}

/// Safely resolve a call target `def_id` with `substs` in both monomorphized and polymorphic modes.
///
/// - When `substs` has no non-region generic params, delegates directly to `Instance::try_resolve`.
/// - When `substs` still contains type/const params:
///   - Intrinsics return `None`.
///   - Trait associated items only resolve if normalization eliminates all non-region params.
///   - Direct items (inherent/free functions, closures, coroutines) return a raw identity `Instance`.
pub fn safe_resolve_instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    def_id: DefId,
    substs: ty::GenericArgs<'tcx>,
) -> Option<ty::Instance<'tcx>> {
    use ty::TypeVisitableExt;
    if !substs.has_non_region_param() {
        return ty::Instance::try_resolve(tcx, typing_env, def_id, substs)
            .ok()
            .flatten();
    }
    if tcx.intrinsic(def_id).is_some() {
        return None;
    }
    if tcx.trait_of_assoc(def_id).is_some() {
        if let Ok(norm) =
            tcx.try_normalize_erasing_regions(typing_env, ty::Unnormalized::new_wip(substs))
            && !norm.has_non_region_param()
        {
            return ty::Instance::try_resolve(tcx, typing_env, def_id, norm)
                .ok()
                .flatten();
        }
        return None;
    }
    Some(ty::Instance::new_raw(
        def_id,
        ty::GenericArgs::identity_for_item(tcx, def_id),
    ))
}

#[cfg(test)]
mod tests {
    use super::format_def_id_debug;

    #[test]
    fn format_def_id_debug_strips_crate_hash_without_truncating_slice_or_tuple_paths() {
        assert_eq!(
            format_def_id_debug("DefId(0:42 ~ my_crate[1a2b]::foo)"),
            "my_crate::foo"
        );
        assert_eq!(
            format_def_id_debug("DefId(2:99 ~ core[abcd]::slice::<impl [T]>::iter)"),
            "core::slice::<impl [T]>::iter"
        );
        assert_eq!(
            format_def_id_debug("DefId(0:7 ~ demo[ffff]::arr::<[u8; 4]>::new)"),
            "demo::arr::<[u8; 4]>::new"
        );
        assert_eq!(
            format_def_id_debug("DefId(0:9 ~ demo[0011]::pair::<(i32, u32)>::get)"),
            "demo::pair::<(i32, u32)>::get"
        );
        assert_eq!(format_def_id_debug("plain::path"), "plain::path");
    }
}
