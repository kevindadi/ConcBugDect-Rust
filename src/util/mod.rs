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

pub fn format_name(def_id: DefId) -> String {
    let tmp1 = format!("{def_id:?}");
    let tmp2: &str = tmp1.split("~ ").collect::<Vec<&str>>()[1];
    let tmp3 = tmp2.replace(')', "");
    let lhs = tmp3.split('[').collect::<Vec<&str>>()[0];
    let rhs = tmp3.split(']').collect::<Vec<&str>>()[1];
    format!("{lhs}{rhs}").to_string()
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

pub fn has_pn_attribute(tcx: TyCtxt<'_>, def_id: DefId, attr_stem: &str) -> bool {
    let name = rustc_span::symbol::Symbol::intern(attr_stem);
    def_id.get_attrs(&tcx).iter().any(|attr| match attr {
        rustc_attr_ir::Attribute::Tool { item, .. }
        | rustc_attr_ir::Attribute::DeriveHelper(item) => {
            item.path.segments.last().is_some_and(|s| *s == name)
        }
        _ => false,
    })
}

pub fn extract_pn_attr_str(tcx: TyCtxt<'_>, def_id: DefId, attr_stem: &str) -> Vec<String> {
    let name = rustc_span::symbol::Symbol::intern(attr_stem);
    let mut out = Vec::new();
    for attr in def_id.get_attrs(&tcx) {
        let matched = match attr {
            rustc_attr_ir::Attribute::Tool { item, .. }
            | rustc_attr_ir::Attribute::DeriveHelper(item) => {
                item.path.segments.last().is_some_and(|s| *s == name)
            }
            _ => false,
        };
        if matched && let Some(lit) = attr.value_lit() {
            if let Some(sym) = lit.kind.str() {
                out.push(sym.as_str().to_string());
            }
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
