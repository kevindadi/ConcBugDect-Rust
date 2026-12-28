//! Lossless/explicit-degradation conversion from [`pn_ir::CompiledNet`] to
//! UniPN's [`unipn::UniversalModel`] in LPN or Data profile mode.

use std::collections::{BTreeMap, BTreeSet};

use pn_ir::{
    CirProgram, CirTraceTag, CompiledNet, DiagnosticDb, ExecUnitId, NetArcKind, PlaceMeta,
    PlaceRoleKind, ResourceId, SemanticAction, TransMeta,
};
use thiserror::Error;
use unipn::{
    ApproximationKind, BoolExpr, CapacityPolicy, CmpOp, ControlSub, DataStoreSpec, DataVal, Expr,
    IdMap, PlaceRoleTag, ProfileFlag, TransitionDataSpec, TransitionRoleFlags, UniversalBuilder,
    UniversalModel, UniversalPlace, UniversalTransition, Val, ValidationError, VarUpdate,
};

/// Target UniPN profile subset produced by [`compiled_net_to_unipn`].
///
/// ConcBugDect-Rust targets discrete Labeled Petri Nets (`Lpn`) and, at most,
/// Data Petri Nets (`Data`). Timed, stochastic, colored/multi-instance, and
/// parametric UniPN profiles are intentionally out of scope.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum UnipnProfileMode {
    /// Discrete Labeled Petri Net (`Pt | Labeled` [+ `ExtendedArcs`]).
    #[default]
    Lpn,
    /// Data Petri Net (`Lpn | Data`): additionally lifts lazy [`CirTraceTag`]
    /// predicates into [`DataStoreSpec`] + [`TransitionDataSpec`] guards/updates
    /// and populates `reads_vars` / `writes_vars` for shared-memory and atomic
    /// transitions.
    Data,
}

impl UnipnProfileMode {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Lpn => "lpn",
            Self::Data => "data",
        }
    }
}

impl std::str::FromStr for UnipnProfileMode {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "lpn" => Ok(Self::Lpn),
            "data" | "dpn" => Ok(Self::Data),
            other => Err(format!(
                "unsupported UniPN profile '{other}' (expected 'lpn' or 'data')"
            )),
        }
    }
}

/// Configuration for converting a [`CompiledNet`] into a [`UniversalModel`].
#[derive(Debug, Clone)]
pub struct UnipnExportOptions {
    /// Target UniPN profile (`Lpn` by default; at most `Data`).
    pub profile: UnipnProfileMode,
    /// Attach structured `pn.*` provenance entries inside UniPN `metadata` maps
    /// so `unipn-model/2` JSON preserves rich `CompiledNet` roles and actions.
    pub include_metadata: bool,
    /// Optional function-entry initial predicate variants `(func_id, pred_id) -> variant`
    /// used in [`UnipnProfileMode::Data`] to seed predicate variables in [`DataStoreSpec`].
    pub initial_predicate_variants: BTreeMap<(u32, u32), u8>,
}

impl Default for UnipnExportOptions {
    fn default() -> Self {
        Self {
            profile: UnipnProfileMode::Lpn,
            include_metadata: true,
            initial_predicate_variants: BTreeMap::new(),
        }
    }
}

impl UnipnExportOptions {
    /// Preset for discrete Labeled Petri Net (`Pt | Labeled | ExtendedArcs`).
    pub fn lpn() -> Self {
        Self::default()
    }

    /// Preset for Data Petri Net (`Lpn | Data`).
    pub fn data() -> Self {
        Self {
            profile: UnipnProfileMode::Data,
            ..Self::default()
        }
    }

    /// Populate `initial_predicate_variants` from declared predicates in `cir`.
    pub fn with_cir_initial_predicates(mut self, cir: &CirProgram) -> Self {
        self.initial_predicate_variants = initial_predicate_variants_from_cir(cir);
        self
    }
}

/// Extracts all declared `(func_id, pred_id) -> initial_variant` bindings from a [`CirProgram`].
pub fn initial_predicate_variants_from_cir(cir: &CirProgram) -> BTreeMap<(u32, u32), u8> {
    let mut out = BTreeMap::new();
    for func in &cir.funcs {
        for pred in &func.predicates {
            if let Some(init_v) = pred.initial_variant {
                out.insert((func.id, pred.id), init_v);
            }
        }
    }
    out
}

/// Errors produced while lowering [`CompiledNet`] into [`UniversalModel`].
#[derive(Debug, Error)]
pub enum ConvertError {
    #[error("compiled net contains out-of-bounds place index {index} (num_places={num_places})")]
    PlaceOutOfBounds { index: usize, num_places: usize },
    #[error(
        "compiled net contains out-of-bounds transition index {index} (num_transitions={num_transitions})"
    )]
    TransitionOutOfBounds {
        index: usize,
        num_transitions: usize,
    },
    #[error("converted UniPN model failed validation: {0}")]
    Validation(#[from] ValidationError),
}

/// Result of converting a [`CompiledNet`] into a validated [`UniversalModel`].
#[derive(Debug, Clone)]
pub struct ConvertedUnipn {
    pub model: UniversalModel,
    /// Deterministic external-ID table aligned with `JsonCodec`'s `IdMap` convention.
    pub id_map: IdMap,
    /// Dense index map `pn_ir::PlaceId::index() -> unipn::PlaceId`.
    pub place_map: Vec<unipn::PlaceId>,
    /// Dense index map `pn_ir::TransId::index() -> unipn::TransitionId`.
    pub trans_map: Vec<unipn::TransitionId>,
}

fn map_place_role(role: PlaceRoleKind) -> PlaceRoleTag {
    match role {
        PlaceRoleKind::FuncStart(_) => PlaceRoleTag::Control(ControlSub::FunctionStart),
        PlaceRoleKind::FuncEnd(_) | PlaceRoleKind::UnwindSink => {
            PlaceRoleTag::Control(ControlSub::FunctionEnd)
        }
        PlaceRoleKind::Control(_)
        | PlaceRoleKind::ContendWait { .. }
        | PlaceRoleKind::ParkWait { .. } => PlaceRoleTag::Control(ControlSub::BasicBlock),
        _ if role.is_resource() => PlaceRoleTag::Resource,
        _ => PlaceRoleTag::Generic,
    }
}

fn place_role_variant_name(role: PlaceRoleKind) -> &'static str {
    match role {
        PlaceRoleKind::FuncStart(_) => "FuncStart",
        PlaceRoleKind::FuncEnd(_) => "FuncEnd",
        PlaceRoleKind::UnwindSink => "UnwindSink",
        PlaceRoleKind::Control(_) => "Control",
        PlaceRoleKind::ContendWait { .. } => "ContendWait",
        PlaceRoleKind::ParkWait { .. } => "ParkWait",
        PlaceRoleKind::ResourcePool(_) => "ResourcePool",
        PlaceRoleKind::ChannelSlotsFree(_) => "ChannelSlotsFree",
        PlaceRoleKind::ChannelClosed(_) => "ChannelClosed",
        PlaceRoleKind::ChannelLiveSenders(_) => "ChannelLiveSenders",
        PlaceRoleKind::BarrierPhase(_) => "BarrierPhase",
        PlaceRoleKind::HeldGuard { .. } => "HeldGuard",
        PlaceRoleKind::ParkedWaiter { .. } => "ParkedWaiter",
        PlaceRoleKind::WriterWaiting(_) => "WriterWaiting",
        PlaceRoleKind::TimerEpoch(_) => "TimerEpoch",
        PlaceRoleKind::PredicateFlag { .. } => "PredicateFlag",
        PlaceRoleKind::UncommittedEffect { .. } => "UncommittedEffect",
    }
}

fn map_transition_role(action: &SemanticAction) -> TransitionRoleFlags {
    match action {
        SemanticAction::AcquireTry { .. } | SemanticAction::AcquireEnter { .. } => {
            TransitionRoleFlags {
                acquire: true,
                ..Default::default()
            }
        }
        SemanticAction::Release { .. } => TransitionRoleFlags {
            release: true,
            ..Default::default()
        },
        SemanticAction::Spawn { .. } => TransitionRoleFlags {
            thread_spawn: true,
            ..Default::default()
        },
        SemanticAction::Join { .. } => TransitionRoleFlags {
            thread_join: true,
            blocking_wait: true,
            ..Default::default()
        },
        SemanticAction::WaitPark { .. } => TransitionRoleFlags {
            blocking_wait: true,
            ..Default::default()
        },
        SemanticAction::ChannelRecv { .. } | SemanticAction::BarrierArrive { .. } => {
            TransitionRoleFlags {
                acquire: true,
                blocking_wait: true,
                ..Default::default()
            }
        }
        SemanticAction::AtomicLoad { .. }
        | SemanticAction::AtomicStore { .. }
        | SemanticAction::AtomicRmw { .. } => TransitionRoleFlags {
            atomic: true,
            ..Default::default()
        },
        SemanticAction::SharedMem(_) => TransitionRoleFlags {
            unsafe_access: true,
            ..Default::default()
        },
        _ => TransitionRoleFlags::default(),
    }
}

fn transition_label(t: &TransMeta, db: Option<&DiagnosticDb>) -> String {
    if !t.action.is_observable() {
        // UniPN convention: empty label denotes a silent (tau) transition.
        return String::new();
    }
    let verb = t.action.short_verb();
    if let Some(res_id) = t.action.resource() {
        if let Some(res) = db.and_then(|d| d.resource(res_id)) {
            return format!("{verb}:{}", res.display_name);
        }
        return format!("{verb}:r{}", res_id.0);
    }
    if let SemanticAction::BlockingSyscall { api_name, .. } = &t.action
        && let Some(d) = db
    {
        return format!("{verb}:{}", d.resolve(*api_name));
    }
    verb.to_string()
}

fn resource_var_name(res: ResourceId, db: Option<&DiagnosticDb>) -> String {
    let raw = db
        .and_then(|d| d.resource(res))
        .map(|r| r.display_name.as_str())
        .unwrap_or("mem");
    let mut sanitized = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            sanitized.push(ch);
        } else {
            sanitized.push('_');
        }
    }
    if sanitized.is_empty() {
        format!("res_r{}", res.0)
    } else {
        format!("res_r{}_{sanitized}", res.0)
    }
}

fn predicate_var_name(unit: Option<ExecUnitId>, func_id: u32, pred_id: u32) -> String {
    match unit {
        Some(u) => format!("pred_u{}_f{func_id}_p{pred_id}", u.0),
        None => format!("pred_f{func_id}_p{pred_id}"),
    }
}

fn build_place_metadata(
    p: &PlaceMeta,
    db: Option<&DiagnosticDb>,
    net: &CompiledNet,
) -> BTreeMap<String, String> {
    let mut meta = BTreeMap::new();
    meta.insert("pn.place_id".into(), p.id.0.to_string());
    meta.insert("pn.role".into(), place_role_variant_name(p.role).into());
    if let Some(unit) = p.role.exec_unit() {
        meta.insert("pn.exec_unit_id".into(), unit.0.to_string());
        if let Some(decl) = db.and_then(|d| d.exec_unit(unit)) {
            meta.insert("pn.exec_unit".into(), decl.name.clone());
        }
    }
    if let Some(res) = p.role.resource_id() {
        meta.insert("pn.resource_id".into(), res.0.to_string());
        if let Some(decl) = db.and_then(|d| d.resource(res)) {
            meta.insert("pn.resource".into(), decl.display_name.clone());
            meta.insert("pn.resource_kind".into(), decl.kind.short_label().into());
        }
    }
    if let PlaceRoleKind::PredicateFlag { id, variant } = p.role {
        meta.insert("pn.predicate_id".into(), id.to_string());
        meta.insert("pn.predicate_variant".into(), variant.to_string());
    }
    if let PlaceRoleKind::UncommittedEffect { site, kind, .. } = p.role {
        meta.insert("pn.uncommitted_site".into(), site.to_string());
        meta.insert("pn.uncommitted_kind".into(), format!("{kind:?}"));
    }
    if net.entry_start == Some(p.id) {
        meta.insert("pn.entry_start".into(), "true".into());
    }
    if net.entry_end == Some(p.id) {
        meta.insert("pn.entry_end".into(), "true".into());
    }
    if net.unwind_sink == Some(p.id) {
        meta.insert("pn.unwind_sink".into(), "true".into());
    }
    if p.anchor.is_valid() {
        meta.insert("pn.anchor_id".into(), p.anchor.0.to_string());
    }
    meta
}

fn build_trans_metadata(t: &TransMeta, db: Option<&DiagnosticDb>) -> BTreeMap<String, String> {
    let mut meta = BTreeMap::new();
    meta.insert("pn.trans_id".into(), t.id.0.to_string());
    meta.insert("pn.action".into(), t.action.short_verb().into());
    if let Some(unit) = t.unit {
        meta.insert("pn.exec_unit_id".into(), unit.0.to_string());
        if let Some(decl) = db.and_then(|d| d.exec_unit(unit)) {
            meta.insert("pn.exec_unit".into(), decl.name.clone());
        }
    }
    if let Some(res) = t.action.resource() {
        meta.insert("pn.resource_id".into(), res.0.to_string());
        if let Some(decl) = db.and_then(|d| d.resource(res)) {
            meta.insert("pn.resource".into(), decl.display_name.clone());
        }
    }
    if t.anchor.is_valid() {
        meta.insert("pn.anchor_id".into(), t.anchor.0.to_string());
        if let Some(d) = db {
            let formatted = d.format_anchor(t.anchor);
            if !formatted.is_empty() && formatted != "<unknown>" {
                meta.insert("pn.span".into(), formatted);
            }
        }
    }
    if !t.cir_trace_tags.is_empty() {
        let tags: Vec<String> = t
            .cir_trace_tags
            .iter()
            .map(|tag| match tag {
                CirTraceTag::PredAssign {
                    func_id,
                    pred_id,
                    variant: Some(v),
                } => format!("assign(f{func_id}.p{pred_id}={v})"),
                CirTraceTag::PredAssign {
                    func_id,
                    pred_id,
                    variant: None,
                } => format!("assign(f{func_id}.p{pred_id}=?)"),
                CirTraceTag::PredGuard {
                    func_id,
                    pred_id,
                    variant,
                } => format!("guard(f{func_id}.p{pred_id}=={variant})"),
            })
            .collect();
        meta.insert("pn.cir_trace_tags".into(), tags.join(";"));
    }
    meta
}

#[derive(Debug, Clone, Copy)]
enum LocalPredState {
    Known(u8),
    Unknown,
}

/// Lowers `t`'s `SharedMem` / atomic accesses and lazy [`CirTraceTag`] path
/// conditions into a UniPN [`TransitionDataSpec`], updating `store` with any
/// predicate variables discovered.
fn build_transition_data_spec(
    t: &TransMeta,
    db: Option<&DiagnosticDb>,
    unit_pred_keys: &BTreeMap<ExecUnitId, Vec<(u32, u32)>>,
    opts: &UnipnExportOptions,
    store: &mut DataStoreSpec,
    pred_max_variant: &mut BTreeMap<String, i64>,
) -> Option<TransitionDataSpec> {
    let mut reads_set: BTreeSet<String> = BTreeSet::new();
    let mut writes_set: BTreeSet<String> = BTreeSet::new();

    match &t.action {
        SemanticAction::SharedMem(events) => {
            for ev in events {
                let var = resource_var_name(ev.res, db);
                if ev.is_write {
                    writes_set.insert(var);
                } else {
                    reads_set.insert(var);
                }
            }
        }
        SemanticAction::AtomicLoad { res, .. } => {
            reads_set.insert(resource_var_name(*res, db));
        }
        SemanticAction::AtomicStore { res, .. } => {
            writes_set.insert(resource_var_name(*res, db));
        }
        SemanticAction::AtomicRmw { res, .. } => {
            let var = resource_var_name(*res, db);
            reads_set.insert(var.clone());
            writes_set.insert(var);
        }
        _ => {}
    }

    let mut guards: Vec<BoolExpr> = Vec::new();
    let mut contradiction = false;
    let mut updates = VarUpdate::new();
    let mut local_override: BTreeMap<String, LocalPredState> = BTreeMap::new();

    // Mirror `pn-check::cegar`: on `FuncStart { unit }`, reset this unit's lazy
    // predicate variables back to their function-entry initial values so loop
    // re-entries do not carry stale assignments.
    if let SemanticAction::FuncStart { unit } = t.action
        && let Some(preds) = unit_pred_keys.get(&unit)
    {
        for &(func_id, pred_id) in preds {
            let var = predicate_var_name(Some(unit), func_id, pred_id);
            let expr = match opts.initial_predicate_variants.get(&(func_id, pred_id)) {
                Some(&v) => {
                    local_override.insert(var.clone(), LocalPredState::Known(v));
                    Expr::const_int(i64::from(v))
                }
                None => {
                    local_override.insert(var.clone(), LocalPredState::Unknown);
                    Expr::Lit(Val::Unknown)
                }
            };
            updates.insert(var.clone(), expr);
            writes_set.insert(var);
        }
    }

    for &tag in &t.cir_trace_tags {
        match tag {
            CirTraceTag::PredAssign {
                func_id,
                pred_id,
                variant,
            } => {
                let var = predicate_var_name(t.unit, func_id, pred_id);
                register_predicate_var(
                    &var,
                    func_id,
                    pred_id,
                    variant,
                    opts,
                    store,
                    pred_max_variant,
                );
                let expr = match variant {
                    Some(v) => {
                        local_override.insert(var.clone(), LocalPredState::Known(v));
                        Expr::const_int(i64::from(v))
                    }
                    None => {
                        local_override.insert(var.clone(), LocalPredState::Unknown);
                        Expr::Lit(Val::Unknown)
                    }
                };
                updates.insert(var.clone(), expr);
                writes_set.insert(var);
            }
            CirTraceTag::PredGuard {
                func_id,
                pred_id,
                variant,
            } => {
                let var = predicate_var_name(t.unit, func_id, pred_id);
                register_predicate_var(
                    &var,
                    func_id,
                    pred_id,
                    Some(variant),
                    opts,
                    store,
                    pred_max_variant,
                );
                reads_set.insert(var.clone());
                match local_override.get(&var).copied() {
                    Some(LocalPredState::Known(prev)) => {
                        if prev != variant {
                            contradiction = true;
                        }
                    }
                    Some(LocalPredState::Unknown) => {
                        // A prior `PredAssign(None)` on this same fused transition
                        // erased the pre-state value; narrowing to `variant` here
                        // preserves path feasibility without imposing a stale pre-guard.
                        local_override.insert(var.clone(), LocalPredState::Known(variant));
                        updates.insert(var.clone(), Expr::const_int(i64::from(variant)));
                        writes_set.insert(var);
                    }
                    None => {
                        guards.push(BoolExpr::Cmp {
                            op: CmpOp::Eq,
                            lhs: Box::new(Expr::var(var)),
                            rhs: Box::new(Expr::const_int(i64::from(variant))),
                        });
                    }
                }
            }
        }
    }

    let guard = if contradiction {
        Some(BoolExpr::Not(Box::new(BoolExpr::True)))
    } else {
        guards
            .into_iter()
            .reduce(|acc, g| BoolExpr::And(Box::new(acc), Box::new(g)))
    };

    let spec = TransitionDataSpec {
        guard,
        guard_expr: None,
        update: (!updates.is_empty()).then_some(updates),
        reads_vars: reads_set.into_iter().collect(),
        writes_vars: writes_set.into_iter().collect(),
    };

    (!spec.is_empty()).then_some(spec)
}

fn register_predicate_var(
    var: &str,
    func_id: u32,
    pred_id: u32,
    observed_variant: Option<u8>,
    opts: &UnipnExportOptions,
    store: &mut DataStoreSpec,
    pred_max_variant: &mut BTreeMap<String, i64>,
) {
    let init_v = opts.initial_predicate_variants.get(&(func_id, pred_id)).copied();
    store
        .init_vars
        .entry(var.to_string())
        .or_insert_with(|| match init_v {
            Some(v) => DataVal::int(i64::from(v)),
            None => DataVal::Unknown,
        });
    let entry = pred_max_variant.entry(var.to_string()).or_insert(1);
    if let Some(v) = observed_variant {
        *entry = (*entry).max(i64::from(v));
    }
    if let Some(v) = init_v {
        *entry = (*entry).max(i64::from(v));
    }
}

/// Converts a [`CompiledNet`] into a validated UniPN [`UniversalModel`] strictly
/// within the discrete LPN (`Pt | Labeled | ExtendedArcs`) or Data (`+ Data`)
/// profile.
pub fn compiled_net_to_unipn(
    net: &CompiledNet,
    db: Option<&DiagnosticDb>,
    opts: &UnipnExportOptions,
) -> Result<ConvertedUnipn, ConvertError> {
    let num_places = net.places.len();
    let num_transitions = net.transitions.len();

    // Pre-collect per-unit lazy predicate keys for Data mode so `FuncStart`
    // transitions can reset unit-local predicates on re-entry.
    let mut unit_pred_keys: BTreeMap<ExecUnitId, Vec<(u32, u32)>> = BTreeMap::new();
    if opts.profile == UnipnProfileMode::Data {
        let mut by_unit: BTreeMap<ExecUnitId, BTreeSet<(u32, u32)>> = BTreeMap::new();
        for t in &net.transitions {
            let Some(u) = t.unit else {
                continue;
            };
            for &tag in &t.cir_trace_tags {
                let key = match tag {
                    CirTraceTag::PredAssign {
                        func_id, pred_id, ..
                    }
                    | CirTraceTag::PredGuard {
                        func_id, pred_id, ..
                    } => (func_id, pred_id),
                };
                by_unit.entry(u).or_default().insert(key);
            }
        }
        for (u, keys) in by_unit {
            unit_pred_keys.insert(u, keys.into_iter().collect());
        }
    }

    let mut builder = UniversalBuilder::new();
    let mut place_map = Vec::with_capacity(num_places);
    let mut trans_map = Vec::with_capacity(num_transitions);
    let mut id_map = IdMap::new();
    let mut used_place_ids = BTreeSet::new();
    let mut used_trans_ids = BTreeSet::new();

    for p in &net.places {
        let mut up = UniversalPlace::labeled(&p.name)
            .with_role(map_place_role(p.role))
            .with_capacity(p.capacity.map(usize::from), CapacityPolicy::Clamp)
            .with_saturate(p.capacity.is_some());
        if p.anchor.is_valid()
            && let Some(d) = db
        {
            let formatted = d.format_anchor(p.anchor);
            if !formatted.is_empty() && formatted != "<unknown>" {
                up = up.with_span(formatted);
            }
        }
        if opts.include_metadata {
            up.metadata = build_place_metadata(p, db, net);
        }
        let pid = builder.add_marked_place(&p.name, up, usize::from(p.initial));
        let ext = IdMap::sanitize_id("p", &p.name, pid.index(), &mut used_place_ids);
        id_map.insert_place(pid, ext);
        place_map.push(pid);
    }

    let mut data_store = DataStoreSpec::new();
    let mut pred_max_variant: BTreeMap<String, i64> = BTreeMap::new();

    for t in &net.transitions {
        let mut ut = UniversalTransition::labeled(transition_label(t, db))
            .with_role(map_transition_role(&t.action));
        if opts.include_metadata {
            ut.metadata = build_trans_metadata(t, db);
        }
        if opts.profile == UnipnProfileMode::Data
            && let Some(data_spec) = build_transition_data_spec(
                t,
                db,
                &unit_pred_keys,
                opts,
                &mut data_store,
                &mut pred_max_variant,
            )
        {
            ut = ut.with_data(data_spec);
        }
        let tid = builder.add_transition(&t.name, ut);
        let ext = IdMap::sanitize_id("t", &t.name, tid.index(), &mut used_trans_ids);
        id_map.insert_transition(tid, ext);
        trans_map.push(tid);
    }

    for (var, max_v) in pred_max_variant {
        data_store.domains.insert(var, (0, max_v.max(1)));
    }

    // Track per-transition Reset and Broadcast endpoints to flag any firing-order
    // mismatch (`pn-engine` runs Reset before Broadcast; UniPN captures Broadcast
    // before Reset and delivers after Output).
    let mut reset_places_by_t: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); num_transitions];
    let mut bcast_endpoints_by_t: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); num_transitions];

    for arc in &net.arcs {
        let p_idx = arc.place.index();
        let t_idx = arc.trans.index();
        let Some(&up_id) = place_map.get(p_idx) else {
            return Err(ConvertError::PlaceOutOfBounds {
                index: p_idx,
                num_places,
            });
        };
        let Some(&ut_id) = trans_map.get(t_idx) else {
            return Err(ConvertError::TransitionOutOfBounds {
                index: t_idx,
                num_transitions,
            });
        };
        match arc.kind {
            NetArcKind::Input(w) => builder.add_input(up_id, ut_id, usize::from(w)),
            NetArcKind::Output(w) => builder.add_output(ut_id, up_id, usize::from(w)),
            NetArcKind::Read(w) => builder.add_read(up_id, ut_id, usize::from(w)),
            NetArcKind::Inhibitor(w) => builder.add_inhibitor(up_id, ut_id, usize::from(w)),
            NetArcKind::Reset => {
                reset_places_by_t[t_idx].insert(p_idx);
                builder.add_reset(up_id, ut_id);
            }
            NetArcKind::BroadcastTo(dst) => {
                let dst_idx = dst.index();
                let Some(&udst_id) = place_map.get(dst_idx) else {
                    return Err(ConvertError::PlaceOutOfBounds {
                        index: dst_idx,
                        num_places,
                    });
                };
                bcast_endpoints_by_t[t_idx].insert(p_idx);
                bcast_endpoints_by_t[t_idx].insert(dst_idx);
                builder.add_broadcast(up_id, ut_id, udst_id);
            }
        }
    }

    let mut model = builder.build_model();
    if opts.profile == UnipnProfileMode::Data && !data_store.is_empty() {
        model = model.with_data_store(data_store);
    }

    // Explicitly record any Reset/BroadcastTo collision on the same transition & place.
    for t_idx in 0..num_transitions {
        if reset_places_by_t[t_idx].is_empty() || bcast_endpoints_by_t[t_idx].is_empty() {
            continue;
        }
        let collisions: Vec<String> = reset_places_by_t[t_idx]
            .intersection(&bcast_endpoints_by_t[t_idx])
            .map(|&pi| net.places[pi].name.clone())
            .collect();
        if !collisions.is_empty() {
            model.degradations.record(
                "pn-unipn::convert",
                Some(ProfileFlag::ExtendedArcs),
                ApproximationKind::Incomplete,
                format!(
                    "transition '{}' combines Reset and BroadcastTo on place(s) [{}]; pn-engine applies Reset before Broadcast while UniPN captures Broadcast before Reset",
                    net.transitions[t_idx].name,
                    collisions.join(", ")
                ),
            );
        }
    }

    // Enforce project scope invariant: only LPN (+ optional Data) flags may appear.
    debug_assert!(
        !model.profiles.has_timing()
            && !model.profiles.has_stochastic()
            && !model.profiles.contains(ProfileFlag::Color)
            && !model.profiles.has_parametric()
            && !model.profiles.has_priority(),
        "pn-unipn must only emit LPN or Data profiles, got {:?}",
        model.profiles.flags()
    );

    model.validate()?;

    Ok(ConvertedUnipn {
        model,
        id_map,
        place_map,
        trans_map,
    })
}
