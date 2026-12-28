//! UniPN built-in LPN / Data verification helpers and witness provenance resolution.

use serde::{Deserialize, Serialize};
use unipn::{
    AnalysisConfig, BackendResult, BuiltinHigherOrderBackend, BuiltinLpnBackend, HigherOrderConfig,
    IdMap, PnBackend, QuerySpec,
};

use crate::ir::{CompiledNet, DiagnosticDb, TransId};
use crate::unipn_bridge::convert::{
    ConvertError, ConvertedTypedUnipn, ConvertedUnipn, UnipnExportOptions,
    compiled_net_to_typed_unipn, compiled_net_to_unipn,
};

/// A backend witness step mapped back onto [`CompiledNet`] transitions and
/// [`DiagnosticDb`] source locations.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolvedWitnessStep {
    pub step_index: usize,
    pub external_id: String,
    pub trans_id: Option<TransId>,
    pub trans_name: Option<String>,
    pub action: Option<String>,
    pub unit: Option<String>,
    pub anchor: Option<String>,
}

/// Builds a [`QuerySpec::DeadlockFreedomOutside`] query aligned with
/// [`CompiledNet::is_deadlock_marking`], allowing tokens in resource and
/// `FuncEnd` terminal places at blocked states.
pub fn deadlock_freedom_query(net: &CompiledNet) -> QuerySpec {
    QuerySpec::DeadlockFreedomOutside {
        allowed_places: net.allowed_terminal_places(),
    }
}

fn normalize_query(net: &CompiledNet, query: &QuerySpec) -> QuerySpec {
    match query {
        QuerySpec::DeadlockFreedom => deadlock_freedom_query(net),
        other => other.clone(),
    }
}

/// Resolves a [`BackendResult`]'s witness trace back to [`CompiledNet`]
/// [`TransId`]s and [`DiagnosticDb`] source anchors using `id_map`.
pub fn resolve_backend_witness(
    result: &BackendResult,
    id_map: &IdMap,
    net: &CompiledNet,
    db: Option<&DiagnosticDb>,
) -> Vec<ResolvedWitnessStep> {
    let mut resolved_result = result.clone();
    resolved_result.resolve_witness_ids(id_map);

    resolved_result
        .witness
        .into_iter()
        .enumerate()
        .map(|(step_index, step)| {
            let trans_id = step.transition.and_then(|ut| {
                let idx = ut.index();
                (idx < net.num_transitions()).then_some(TransId(idx as u32))
            });
            let (trans_name, action, unit, anchor) = match trans_id {
                Some(tid) => {
                    let tm = &net.transitions()[tid.index()];
                    let unit_name = tm
                        .label
                        .unit
                        .and_then(|u| db.and_then(|d| d.exec_unit(u)).map(|e| e.name.clone()));
                    let anchor_str = if tm.label.anchor.is_valid() {
                        db.map(|d| d.format_anchor(tm.label.anchor))
                            .filter(|s| !s.is_empty() && s != "<unknown>")
                    } else {
                        None
                    };
                    (
                        Some(tm.name.clone()),
                        Some(tm.label.action.short_verb().to_string()),
                        unit_name,
                        anchor_str,
                    )
                }
                None => (None, None, None, None),
            };
            ResolvedWitnessStep {
                step_index,
                external_id: step.external_id,
                trans_id,
                trans_name,
                action,
                unit,
                anchor,
            }
        })
        .collect()
}

/// Converts `net` into a strongly-typed [`crate::ir::TypedUnipnModel`] and verifies
/// `query` directly via [`PnBackend::verify_labeled`] without erasing labels.
///
/// [`QuerySpec::DeadlockFreedom`] is automatically normalized to
/// [`deadlock_freedom_query`] so normal `FuncEnd` terminations and idle resource
/// pools are not flagged as deadlocks.
pub fn verify_typed_with_builtin_lpn(
    net: &CompiledNet,
    db: Option<&DiagnosticDb>,
    opts: &UnipnExportOptions,
    query: &QuerySpec,
    config: AnalysisConfig,
) -> Result<(BackendResult, ConvertedTypedUnipn), ConvertError> {
    let converted = compiled_net_to_typed_unipn(net, db, opts)?;
    let backend = BuiltinLpnBackend::new(config);
    let effective = normalize_query(net, query);
    let result = backend.verify_labeled(&converted.model, &effective);
    Ok((result, converted))
}

/// Converts `net` (with [`crate::unipn_bridge::UnipnProfileMode::Data`]) into a strongly-typed
/// [`crate::ir::TypedUnipnModel`] and verifies `query` directly via
/// [`BuiltinHigherOrderBackend`]'s [`PnBackend::verify_labeled`] without erasing labels.
pub fn verify_typed_with_builtin_data(
    net: &CompiledNet,
    db: Option<&DiagnosticDb>,
    opts: &UnipnExportOptions,
    query: &QuerySpec,
    analysis_cfg: AnalysisConfig,
    mut ho_cfg: HigherOrderConfig,
) -> Result<(BackendResult, ConvertedTypedUnipn), ConvertError> {
    let mut data_opts = opts.clone();
    data_opts.profile = crate::unipn_bridge::UnipnProfileMode::Data;
    ho_cfg.enforce_priority = false;
    let converted = compiled_net_to_typed_unipn(net, db, &data_opts)?;
    let backend = BuiltinHigherOrderBackend::new(analysis_cfg, ho_cfg);
    let effective = normalize_query(net, query);
    let result = backend.verify_labeled(&converted.model, &effective);
    Ok((result, converted))
}

/// Converts `net` and verifies `query` using UniPN's discrete [`BuiltinLpnBackend`].
pub fn verify_with_builtin_lpn(
    net: &CompiledNet,
    db: Option<&DiagnosticDb>,
    opts: &UnipnExportOptions,
    query: &QuerySpec,
    config: AnalysisConfig,
) -> Result<(BackendResult, ConvertedUnipn), ConvertError> {
    let converted = compiled_net_to_unipn(net, db, opts)?;
    let backend = BuiltinLpnBackend::new(config);
    let effective = normalize_query(net, query);
    let result = backend.verify(&converted.model, &effective);
    Ok((result, converted))
}

/// Converts `net` (with [`crate::unipn_bridge::UnipnProfileMode::Data`]) and verifies `query`
/// using UniPN's [`BuiltinHigherOrderBackend`] in Data Petri Net mode.
pub fn verify_with_builtin_data(
    net: &CompiledNet,
    db: Option<&DiagnosticDb>,
    opts: &UnipnExportOptions,
    query: &QuerySpec,
    analysis_cfg: AnalysisConfig,
    mut ho_cfg: HigherOrderConfig,
) -> Result<(BackendResult, ConvertedUnipn), ConvertError> {
    let mut data_opts = opts.clone();
    data_opts.profile = crate::unipn_bridge::UnipnProfileMode::Data;
    ho_cfg.enforce_priority = false;
    let converted = compiled_net_to_unipn(net, db, &data_opts)?;
    let backend = BuiltinHigherOrderBackend::new(analysis_cfg, ho_cfg);
    let effective = normalize_query(net, query);
    let result = backend.verify(&converted.model, &effective);
    Ok((result, converted))
}
