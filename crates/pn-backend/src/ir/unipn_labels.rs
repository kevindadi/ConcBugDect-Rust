//! Strongly-typed UniPN [`unipn::NodeLabel`] payloads and [`ConcBugSchema`]
//! backing `ConcBugDect-Rust`'s [`CompiledNet`].
//!
//! Because UniPN v0.5 parameterizes [`unipn::Net<S>`] by a zero-sized
//! [`unipn::NetSchema`], all `ConcBugDect-Rust` place and transition metadata
//! (`PlaceRoleKind`, `SourceAnchorId`, `ExecUnitId`, `SemanticAction`,
//! `CirTraceTag`, entry markers) live directly inside [`ConcBugNet`] with zero
//! overhead for unused dimensions (`Priority`, `Timing`, `Guard`, `Update`,
//! `ArcTiming`, `ArcInscription`, extensions are all `()`). Lifting into
//! [`TypedUnipnModel`] goes through [`unipn::LiftToUniversal`] and
//! [`unipn::UniversalModel::lift_with`], and erasing labels to `String` via
//! [`unipn::UniversalModel::erase_labels`] supports external codecs
//! (JSON/PNML/Tina/LoLA).

use std::borrow::Cow;

use serde::{Deserialize, Serialize};
use unipn::{
    ArcDir, BoundedCapacity, LiftToUniversal, Marking, Net, NodeLabel, Place, TokenInit,
    Transition, UniversalModel, UniversalNet, UniversalPlaceExt,
};

use crate::ir::ExecUnitId;
use crate::ir::db::{DiagnosticDb, SourceAnchorId};
use crate::ir::net::{
    CirTraceTag, CompiledNet, NetArcKind, NetBuilder, PlaceRoleKind, SemanticAction,
};

/// Typed place label carrying all `ConcBugDect-Rust` place metadata inside a UniPN
/// [`Place<ConcBugSchema>`] or [`unipn::UniversalPlace<PlaceLabel>`].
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
/// [`Transition<ConcBugSchema>`] or [`unipn::UniversalTransition<TransLabel>`].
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

unipn::define_net_schema! {
    /// Zero-sized UniPN v0.5 schema backing [`CompiledNet`].
    ///
    /// Unused dimensions (`Priority`, `Timing`, `Guard`, `Update`, `ArcTiming`,
    /// `ArcInscription`, and node/arc extensions) default to `()`.
    pub struct ConcBugSchema {
        Token = usize,
        PlaceLabel = PlaceLabel,
        Capacity = BoundedCapacity,
        TransitionLabel = TransLabel,
    }
}

/// Schema-generic UniPN Petri net storing `ConcBugDect-Rust` metadata directly in node labels.
pub type ConcBugNet = Net<ConcBugSchema>;

/// UniPN universal net carrying `ConcBugDect-Rust`'s typed place and transition metadata.
pub type TypedUnipnNet = UniversalNet<PlaceLabel, TransLabel>;

/// UniPN universal model carrying `ConcBugDect-Rust`'s typed place and transition metadata.
pub type TypedUnipnModel = UniversalModel<PlaceLabel, TransLabel>;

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

/// Direct [`LiftToUniversal`] adapter lifting [`ConcBugNet`] into [`TypedUnipnModel`]
/// without discarding typed [`PlaceLabel`] / [`TransLabel`] metadata.
pub struct ConcBugToUniversalLifter<'a> {
    pub db: Option<&'a DiagnosticDb>,
}

impl LiftToUniversal<ConcBugSchema> for ConcBugToUniversalLifter<'_> {
    type PlaceLabel = PlaceLabel;
    type TransitionLabel = TransLabel;
    type PlaceExt = ();
    type TransitionExt = ();
    type ArcExt = ();

    fn place_label(&self, place: &Place<ConcBugSchema>) -> Self::PlaceLabel {
        place.label.clone()
    }

    fn transition_label(&self, transition: &Transition<ConcBugSchema>) -> Self::TransitionLabel {
        let mut label = transition.label.clone();
        if self.db.is_some() || label.display.is_empty() {
            label.display = render_transition_display_label(&label.action, self.db);
        }
        label
    }

    fn place_capacity(&self, place: &Place<ConcBugSchema>) -> BoundedCapacity {
        place.capacity
    }

    fn place_ext(&self, place: &Place<ConcBugSchema>) -> UniversalPlaceExt<()> {
        let mut ext = UniversalPlaceExt::default();
        if place.label.anchor.is_valid()
            && let Some(d) = self.db
        {
            let formatted = d.format_anchor(place.label.anchor);
            if !formatted.is_empty() && formatted != "<unknown>" {
                ext.metadata.insert("pn.span".into(), formatted);
            }
        }
        ext
    }
}

impl CompiledNet {
    /// Losslessly lifts this [`CompiledNet`] into a [`TypedUnipnModel`]
    /// (`UniversalModel<PlaceLabel, TransLabel>`) via [`UniversalModel::lift_with`].
    pub fn to_typed_unipn(&self, db: Option<&DiagnosticDb>) -> TypedUnipnModel {
        UniversalModel::lift_with(
            &self.net,
            &self.initial,
            &ConcBugToUniversalLifter { db },
        )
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
                .capacity
                .limit
                .map(|c| c.min(usize::from(u16::MAX)) as u16);
            let lbl = &p.label;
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
            let lbl = &t.label;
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
    use crate::ir::db::{ExecUnitKind, ResourceKind};
    use crate::ir::net::CirTraceTag;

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
        assert!(!typed.net.transitions[0].label.is_silent());
        assert_eq!(typed.net.transitions[0].label.display_label(), "lock:mtx_a");
        assert!(typed.net.transitions[1].label.is_silent());
        assert_eq!(typed.net.transitions[1].label.display_label(), "");

        // Lossless round-trip back to CompiledNet preserves every role, action, tag, and arc.
        let rt = CompiledNet::from_typed_unipn_model(&typed);
        assert_eq!(rt.entry_start, orig.entry_start);
        assert_eq!(rt.entry_end, orig.entry_end);
        assert_eq!(rt.num_places(), orig.num_places());
        assert_eq!(rt.num_transitions(), orig.num_transitions());
        assert_eq!(rt.num_arcs(), orig.num_arcs());
        for (a, b) in rt.places().iter().zip(orig.places()) {
            assert_eq!(a.label.name, b.label.name);
            assert_eq!(a.label.role, b.label.role);
            assert_eq!(a.capacity, b.capacity);
            assert_eq!(a.label.anchor, b.label.anchor);
        }
        assert_eq!(rt.initial, orig.initial);
        for (a, b) in rt.transitions().iter().zip(orig.transitions()) {
            assert_eq!(a.label.name, b.label.name);
            assert_eq!(a.label.unit, b.label.unit);
            assert_eq!(a.label.action, b.label.action);
            assert_eq!(a.label.anchor, b.label.anchor);
            assert_eq!(a.label.cir_trace_tags, b.label.cir_trace_tags);
        }

        // Erasing labels produces a String-labeled model suitable for external codecs.
        let erased = typed.erase_labels();
        assert_eq!(erased.net.places[0].label, "start");
        assert_eq!(erased.net.transitions[0].label, "lock:mtx_a");
        assert_eq!(erased.net.transitions[1].label, "");
    }
}
