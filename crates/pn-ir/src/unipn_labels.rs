//! Strongly-typed UniPN [`unipn::NodeLabel`] payloads embedding all `ConcBugDect-Rust`
//! place and transition metadata directly inside `unipn::UniversalModel<PlaceLabel, TransLabel>`.
//!
//! Because `unipn::UniversalPlace<PL>` and `unipn::UniversalTransition<TL>` are parameterized
//! by generic labels implementing [`unipn::NodeLabel`], `CompiledNet` metadata (`PlaceRoleKind`,
//! `SourceAnchorId`, `ExecUnitId`, `SemanticAction`, `CirTraceTag`, entry markers) can live
//! directly inside UniPN's labeled Petri net without parallel side tables, and project cleanly
//! to `UniversalModel<String, String>` via [`unipn::UniversalModel::erase_labels`] whenever
//! external cross-tool codecs (JSON/PNML/Tina/LoLA) are invoked.

use std::borrow::Cow;

use serde::{Deserialize, Serialize};
use unipn::{
    ArcDir, CapacityPolicy, ControlSub, GenericUniversalBuilder, Marking, NodeLabel, PlaceRoleTag,
    TokenInit, TransitionRoleFlags, UniversalModel, UniversalNet, UniversalPlace,
    UniversalTransition,
};

use crate::db::{DiagnosticDb, SourceAnchorId};
use crate::net::{
    CirTraceTag, CompiledNet, NetArcKind, NetBuilder, PlaceRoleKind, SemanticAction,
};
use crate::ExecUnitId;

/// Typed place label carrying all `ConcBugDect-Rust` place metadata inside a UniPN
/// [`UniversalPlace<PlaceLabel>`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct PlaceLabel {
    pub name: String,
    pub role: PlaceRoleKind,
    pub anchor: SourceAnchorId,
    pub is_entry_start: bool,
    pub is_entry_end: bool,
}

impl NodeLabel for PlaceLabel {
    fn is_silent(&self) -> bool {
        self.name.is_empty()
    }

    fn display_label(&self) -> Cow<'_, str> {
        Cow::Borrowed(self.name.as_str())
    }
}

/// Typed transition label carrying all `ConcBugDect-Rust` transition metadata inside a UniPN
/// [`UniversalTransition<TransLabel>`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TransLabel {
    pub name: String,
    /// Human-readable observable action label (empty for silent `NoopControl` transitions).
    pub display: String,
    pub unit: Option<ExecUnitId>,
    pub action: SemanticAction,
    pub anchor: SourceAnchorId,
    pub cir_trace_tags: Vec<CirTraceTag>,
}

impl NodeLabel for TransLabel {
    fn is_silent(&self) -> bool {
        !self.action.is_observable()
    }

    fn display_label(&self) -> Cow<'_, str> {
        Cow::Borrowed(self.display.as_str())
    }
}

/// UniPN universal net carrying `ConcBugDect-Rust`'s typed place and transition metadata.
pub type TypedUnipnNet = UniversalNet<PlaceLabel, TransLabel>;

/// UniPN universal model carrying `ConcBugDect-Rust`'s typed place and transition metadata.
pub type TypedUnipnModel = UniversalModel<PlaceLabel, TransLabel>;

/// Maps a [`PlaceRoleKind`] to UniPN's structural [`PlaceRoleTag`].
pub fn map_place_role_tag(role: PlaceRoleKind) -> PlaceRoleTag {
    match role {
        PlaceRoleKind::FuncStart(_) => PlaceRoleTag::Control(ControlSub::FunctionStart),
        PlaceRoleKind::FuncEnd(_) => PlaceRoleTag::Control(ControlSub::FunctionEnd),
        PlaceRoleKind::Control(_)
        | PlaceRoleKind::ContendWait { .. }
        | PlaceRoleKind::ParkWait { .. } => PlaceRoleTag::Control(ControlSub::BasicBlock),
        _ if role.is_resource() => PlaceRoleTag::Resource,
        _ => PlaceRoleTag::Generic,
    }
}

/// Maps a [`SemanticAction`] to UniPN's [`TransitionRoleFlags`].
pub fn map_transition_role_flags(action: &SemanticAction) -> TransitionRoleFlags {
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

/// Formats the canonical observable action label for a transition (empty string for silent
/// `NoopControl`, matching UniPN's silent `tau` convention).
pub fn render_transition_display_label(
    action: &SemanticAction,
    db: Option<&DiagnosticDb>,
) -> String {
    if !action.is_observable() {
        return String::new();
    }
    let verb = action.short_verb();
    if let Some(res_id) = action.resource() {
        if let Some(res) = db.and_then(|d| d.resource(res_id)) {
            return format!("{verb}:{}", res.display_name);
        }
        return format!("{verb}:r{}", res_id.0);
    }
    if let SemanticAction::BlockingSyscall { api_name, .. } = action
        && let Some(d) = db
    {
        return format!("{verb}:{}", d.resolve(*api_name));
    }
    verb.to_string()
}

impl CompiledNet {
    /// Losslessly converts this [`CompiledNet`] into a [`TypedUnipnModel`]
    /// (`UniversalModel<PlaceLabel, TransLabel>`) carrying all place and transition
    /// metadata directly inside UniPN's generic labels.
    pub fn to_typed_unipn(&self, db: Option<&DiagnosticDb>) -> TypedUnipnModel {
        let mut builder = GenericUniversalBuilder::<PlaceLabel, TransLabel>::new();
        let mut place_ids = Vec::with_capacity(self.places.len());
        let mut trans_ids = Vec::with_capacity(self.transitions.len());

        for p in &self.places {
            let label = PlaceLabel {
                name: p.name.clone(),
                role: p.role,
                anchor: p.anchor,
                is_entry_start: self.entry_start == Some(p.id),
                is_entry_end: self.entry_end == Some(p.id),
            };
            let mut up = UniversalPlace::with_label(label)
                .with_role(map_place_role_tag(p.role))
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
            let pid = builder.add_marked_place(&p.name, up, usize::from(p.initial));
            place_ids.push(pid);
        }

        for t in &self.transitions {
            let label = TransLabel {
                name: t.name.clone(),
                display: render_transition_display_label(&t.action, db),
                unit: t.unit,
                action: t.action.clone(),
                anchor: t.anchor,
                cir_trace_tags: t.cir_trace_tags.clone(),
            };
            let ut = UniversalTransition::with_label(label)
                .with_role(map_transition_role_flags(&t.action));
            let tid = builder.add_transition(&t.name, ut);
            trans_ids.push(tid);
        }

        for arc in &self.arcs {
            let up = place_ids[arc.place.index()];
            let ut = trans_ids[arc.trans.index()];
            match arc.kind {
                NetArcKind::Input(w) => builder.add_input(up, ut, usize::from(w)),
                NetArcKind::Output(w) => builder.add_output(ut, up, usize::from(w)),
                NetArcKind::Read(w) => builder.add_read(up, ut, usize::from(w)),
                NetArcKind::Inhibitor(w) => builder.add_inhibitor(up, ut, usize::from(w)),
                NetArcKind::Reset => builder.add_reset(up, ut),
                NetArcKind::BroadcastTo(dst) => {
                    builder.add_broadcast(up, ut, place_ids[dst.index()]);
                }
            }
        }

        builder.build_model()
    }

    /// Losslessly reconstructs a [`CompiledNet`] from a [`TypedUnipnNet`] and its
    /// initial [`Marking<TokenInit>`].
    pub fn from_typed_unipn(net: &TypedUnipnNet, initial: &Marking<TokenInit>) -> Self {
        let mut nb = NetBuilder::new();
        let mut place_ids = Vec::with_capacity(net.places.len());
        let mut trans_ids = Vec::with_capacity(net.transitions.len());

        for (idx, p) in net.places.iter().enumerate() {
            let init_tokens = initial
                .get(unipn::PlaceId(idx))
                .and_then(|tok| match tok {
                    TokenInit::Count(n) => Some(*n),
                    TokenInit::Bag(bag) => Some(bag.total_count()),
                    TokenInit::Symbolic(_) => None,
                })
                .unwrap_or(0)
                .min(usize::from(u16::MAX)) as u16;
            let cap = p
                .kind
                .capacity
                .map(|c| c.min(usize::from(u16::MAX)) as u16);
            let lbl = &p.kind.label;
            let pid = nb.add_place(lbl.name.clone(), lbl.role, init_tokens, cap, lbl.anchor);
            if lbl.is_entry_start {
                nb.entry_start = Some(pid);
            }
            if lbl.is_entry_end {
                nb.entry_end = Some(pid);
            }
            place_ids.push(pid);
        }

        for t in &net.transitions {
            let lbl = &t.kind.label;
            let tid = nb.add_transition(
                lbl.name.clone(),
                lbl.unit,
                lbl.action.clone(),
                lbl.anchor,
            );
            for &tag in &lbl.cir_trace_tags {
                nb.add_transition_tag(tid, tag);
            }
            trans_ids.push(tid);
        }

        for arc in net.arcs() {
            let p = place_ids[arc.place.index()];
            let t = trans_ids[arc.transition.index()];
            let w = arc.weight.min(usize::from(u16::MAX)) as u16;
            match arc.direction {
                ArcDir::Input => nb.add_input(p, t, w),
                ArcDir::Output => nb.add_output(t, p, w),
                ArcDir::Read => nb.add_arc(p, t, NetArcKind::Read(w)),
                ArcDir::Inhibitor => nb.add_arc(p, t, NetArcKind::Inhibitor(w)),
                ArcDir::Reset => nb.add_arc(p, t, NetArcKind::Reset),
                ArcDir::Broadcast { to } => {
                    nb.add_arc(p, t, NetArcKind::BroadcastTo(place_ids[to.index()]));
                }
            }
        }

        nb.build()
    }

    /// Losslessly reconstructs a [`CompiledNet`] from a [`TypedUnipnModel`].
    pub fn from_typed_unipn_model(model: &TypedUnipnModel) -> Self {
        Self::from_typed_unipn(&model.net, &model.initial)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::db::{ExecUnitKind, ResourceKind};
    use crate::net::CirTraceTag;

    #[test]
    fn typed_unipn_model_losslessly_roundtrips_compiled_net_and_erases_labels() {
        let mut db = DiagnosticDb::new();
        let fn_sym = db.intern("demo::worker");
        let u0 = db.add_exec_unit(
            ExecUnitKind::MainThread,
            "main".into(),
            fn_sym,
            SourceAnchorId::NONE,
        );
        let r0 = db.add_resource(
            "mtx_a".into(),
            None,
            ResourceKind::SyncMutex,
            SourceAnchorId::NONE,
            1,
            1,
        );

        let mut nb = NetBuilder::new();
        let p_start = nb.add_place(
            "start".into(),
            PlaceRoleKind::FuncStart(u0),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let p_mtx = nb.add_place(
            "mtx_a".into(),
            PlaceRoleKind::ResourcePool(r0),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let p_wait = nb.add_place(
            "waiters".into(),
            PlaceRoleKind::ResourcePool(r0),
            2,
            Some(4),
            SourceAnchorId::NONE,
        );
        let p_woke = nb.add_place(
            "woke".into(),
            PlaceRoleKind::ResourcePool(r0),
            0,
            Some(4),
            SourceAnchorId::NONE,
        );
        let p_end = nb.add_place(
            "end".into(),
            PlaceRoleKind::FuncEnd(u0),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );
        nb.entry_start = Some(p_start);
        nb.entry_end = Some(p_end);

        let t_acq = nb.add_transition(
            "lock_a".into(),
            Some(u0),
            SemanticAction::AcquireEnter {
                unit: u0,
                res: r0,
                is_write: true,
            },
            SourceAnchorId::NONE,
        );
        nb.add_transition_tag(
            t_acq,
            CirTraceTag::PredGuard {
                func_id: 0,
                pred_id: 1,
                variant: 1,
            },
        );
        nb.add_input(p_start, t_acq, 1);
        nb.add_arc(p_mtx, t_acq, NetArcKind::Read(1));
        nb.add_arc(p_wait, t_acq, NetArcKind::BroadcastTo(p_woke));
        nb.add_arc(p_mtx, t_acq, NetArcKind::Reset);
        nb.add_output(t_acq, p_end, 1);

        let t_noop = nb.add_transition(
            "noop".into(),
            Some(u0),
            SemanticAction::NoopControl,
            SourceAnchorId::NONE,
        );
        nb.add_arc(p_woke, t_noop, NetArcKind::Inhibitor(1));

        let orig = nb.build();
        let typed = orig.to_typed_unipn(Some(&db));
        assert!(typed.validate().is_ok());

        // Typed transition labels report silence/display accurately through `NodeLabel`.
        assert!(!typed.net.transitions[0].kind.label.is_silent());
        assert_eq!(
            typed.net.transitions[0].kind.label.display_label(),
            "lock:mtx_a"
        );
        assert!(typed.net.transitions[1].kind.label.is_silent());
        assert_eq!(typed.net.transitions[1].kind.label.display_label(), "");

        // Lossless round-trip back to CompiledNet preserves every role, action, tag, and arc.
        let rt = CompiledNet::from_typed_unipn_model(&typed);
        assert_eq!(rt.entry_start, orig.entry_start);
        assert_eq!(rt.entry_end, orig.entry_end);
        assert_eq!(rt.places.len(), orig.places.len());
        assert_eq!(rt.transitions.len(), orig.transitions.len());
        assert_eq!(rt.arcs.len(), orig.arcs.len());
        for (a, b) in rt.places.iter().zip(&orig.places) {
            assert_eq!(a.name, b.name);
            assert_eq!(a.role, b.role);
            assert_eq!(a.initial, b.initial);
            assert_eq!(a.capacity, b.capacity);
            assert_eq!(a.anchor, b.anchor);
        }
        for (a, b) in rt.transitions.iter().zip(&orig.transitions) {
            assert_eq!(a.name, b.name);
            assert_eq!(a.unit, b.unit);
            assert_eq!(a.action, b.action);
            assert_eq!(a.anchor, b.anchor);
            assert_eq!(a.cir_trace_tags, b.cir_trace_tags);
        }

        // Erasing labels produces a String-labeled model suitable for external codecs.
        let erased = typed.erase_labels();
        assert_eq!(erased.net.places[0].kind.label, "start");
        assert_eq!(erased.net.transitions[0].kind.label, "lock:mtx_a");
        assert_eq!(erased.net.transitions[1].kind.label, "");
    }
}
