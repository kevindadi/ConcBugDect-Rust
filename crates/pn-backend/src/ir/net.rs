//! Bounded extended Place/Transition (P/T) Petri net IR (`CompiledNet`),
//! backed directly by [`unipn::Net<ConcBugSchema>`] and [`unipn::Marking<usize>`].
//!
//! # Model Definition
//! A compiled net consists of densely indexed places (`PlaceId`), transitions (`TransId`),
//! initial marking (`initial`), optional finite saturating place capacities
//! (`BoundedCapacity { limit, policy: CapacityPolicy::Clamp }`), observability metadata
//! (`PlaceRoleKind`, `SemanticAction`) embedded directly in [`PlaceLabel`] / [`TransLabel`],
//! and six arc kinds (`NetArcKind` mapped 1-to-1 onto [`unipn::ArcDir`]):
//! - `Input(w)` / `Output(w)`: weighted token consumption and production.
//! - `Read(w)`: non-consuming test arc (`M[p] >= w`).
//! - `Inhibitor(w)`: threshold guard (`M[p] < w`, `w >= 1`).
//! - `Reset`: drains all tokens from `p` (`M'[p] = 0`).
//! - `BroadcastTo(dst)`: atomically transfers all tokens from `src` to `dst` (clamped at `cap(dst)`).
//!
//! Structural contracts are checked by [`crate::ir::validate::validate_net`] (`NET001`–`NET008`),
//! including the 1-safe control-topology invariant (`capacity == Some(1)` for `FuncStart`,
//! `FuncEnd`, `Control`, `ContendWait`, and `ParkWait`).

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::io;
use std::path::Path;

use lasso::Spur;
use serde::{Deserialize, Serialize};
use unipn::{ArcDir, BoundedCapacity, Marking};

use crate::ir::db::{AtomicOrd, ExecUnitId, ResourceId, SourceAnchorId};
use crate::ir::unipn_labels::{
    ConcBugNet, ConcBugSchema, PlaceLabel, TransLabel, render_transition_display_label,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct PlaceId(pub u32);

impl PlaceId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct TransId(pub u32);

impl TransId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Distinguishes how a `PN042` (`PlaceRoleKind::UncommittedEffect`) obligation was
/// derived during lowering so formal model-checked cancel-safety violations stay
/// clearly separated from syntactic/heuristic pattern lints.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub enum UncommittedEffectKind {
    /// Modeled protocol state left uncommitted across cancellation (e.g., `Barrier::wait`
    /// arriving on a modeled barrier resource before sibling cancellation).
    ModeledProtocol,
    /// Syntactic API marker for a known non-cancel-safe async method (e.g., `AsyncReadExt::read_exact`
    /// or unresolved barrier arm).
    SyntacticApiMarker,
    /// Heuristic reachability check marking any atomic/channel/shared-mem transition that
    /// can reach a `.await` suspend point inside a cancellable `select!` branch.
    #[default]
    HeuristicSideEffect,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum PlaceRoleKind {
    FuncStart(ExecUnitId),
    FuncEnd(ExecUnitId),
    Control(ExecUnitId),
    /// Task/thread waiting to acquire a lock or semaphore permit (used for starvation/deadlock).
    ContendWait {
        unit: ExecUnitId,
        res: ResourceId,
    },
    /// Task/thread parked on Condvar/Notify/Channel/Oneshot (used for LostWakeup CTL).
    ParkWait {
        unit: ExecUnitId,
        res: ResourceId,
    },
    /// Shared resource token pool (Mutex=1, RwLock=10, Semaphore=N, Channel items, Notify permit).
    ResourcePool(ResourceId),
    /// Bounded channel remaining free slots (`send` consumes, `recv` produces).
    ChannelSlotsFree(ResourceId),
    /// Channel closed flag (`Sender` dropped -> 1).
    ChannelClosed(ResourceId),
    /// Bounded live `Sender` reference count for channel EOF & shutdown hang (`D-003` `PN044`).
    ChannelLiveSenders(ResourceId),
    /// Barrier arrival counter or arrival phase.
    BarrierPhase(ResourceId),
    /// Guard/permit ownership tracker token held across suspend points (for `select!` cancellation).
    HeldGuard {
        unit: ExecUnitId,
        res: ResourceId,
    },
    /// Active Notify waiter tracker token (for `select!` cancellation).
    ParkedWaiter {
        unit: ExecUnitId,
        res: ResourceId,
    },
    /// Queued RwLock writers count (enforces write-preferring blocking of new readers).
    WriterWaiting(ResourceId),
    /// Timer deadline-epoch urgency place for an execution unit (`--timer-order`).
    TimerEpoch(ExecUnitId),
    /// Complementary 1-safe path-feasibility predicate place (`R-001` sound refinement).
    PredicateFlag {
        id: u32,
        variant: u8,
    },
    /// Uncommitted side-effect inside a `tokio::select!` cancellable branch (`D-001` `PN042`).
    UncommittedEffect {
        unit: ExecUnitId,
        site: u32,
        #[serde(default)]
        kind: UncommittedEffectKind,
    },
}

impl PlaceRoleKind {
    pub fn is_resource(self) -> bool {
        matches!(
            self,
            Self::ResourcePool(_)
                | Self::ChannelSlotsFree(_)
                | Self::ChannelClosed(_)
                | Self::ChannelLiveSenders(_)
                | Self::BarrierPhase(_)
                | Self::HeldGuard { .. }
                | Self::ParkedWaiter { .. }
                | Self::WriterWaiting(_)
                | Self::TimerEpoch(_)
                | Self::PredicateFlag { .. }
                | Self::UncommittedEffect { .. }
        )
    }

    pub fn is_terminal(self) -> bool {
        matches!(self, Self::FuncEnd(_))
    }

    pub fn resource_id(self) -> Option<ResourceId> {
        match self {
            Self::ContendWait { res, .. }
            | Self::ParkWait { res, .. }
            | Self::HeldGuard { res, .. }
            | Self::ParkedWaiter { res, .. }
            | Self::ResourcePool(res)
            | Self::ChannelSlotsFree(res)
            | Self::ChannelClosed(res)
            | Self::ChannelLiveSenders(res)
            | Self::BarrierPhase(res)
            | Self::WriterWaiting(res) => Some(res),
            _ => None,
        }
    }

    pub fn exec_unit(self) -> Option<ExecUnitId> {
        match self {
            Self::FuncStart(u)
            | Self::FuncEnd(u)
            | Self::Control(u)
            | Self::ContendWait { unit: u, .. }
            | Self::ParkWait { unit: u, .. }
            | Self::HeldGuard { unit: u, .. }
            | Self::ParkedWaiter { unit: u, .. }
            | Self::TimerEpoch(u)
            | Self::UncommittedEffect { unit: u, .. } => Some(u),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PlaceMeta {
    pub id: PlaceId,
    pub name: String,
    pub role: PlaceRoleKind,
    pub initial: u16,
    pub capacity: Option<u16>,
    pub anchor: SourceAnchorId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SharedAccessEvent {
    pub res: ResourceId,
    pub is_write: bool,
    pub bb: u32,
    pub anchor: SourceAnchorId,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SemanticAction {
    NoopControl,
    FuncStart { unit: ExecUnitId },
    FuncReturn { unit: ExecUnitId },
    Spawn { parent: ExecUnitId, child: ExecUnitId },
    Join { waiter: ExecUnitId, target: Option<ExecUnitId> },
    AcquireTry { unit: ExecUnitId, res: ResourceId, is_write: bool },
    AcquireEnter { unit: ExecUnitId, res: ResourceId, is_write: bool },
    Release { unit: ExecUnitId, res: ResourceId, is_write: bool, is_cleanup: bool },
    WaitPark { unit: ExecUnitId, res: ResourceId },
    WaitWake { unit: ExecUnitId, res: ResourceId },
    Notify { unit: ExecUnitId, res: ResourceId, notify_all: bool },
    ChannelSend { unit: ExecUnitId, res: ResourceId },
    ChannelRecv { unit: ExecUnitId, res: ResourceId },
    ChannelClose { unit: ExecUnitId, res: ResourceId },
    ChannelClone { unit: ExecUnitId, res: ResourceId },
    BarrierArrive { unit: ExecUnitId, res: ResourceId },
    OnceRun { unit: ExecUnitId, res: ResourceId },
    SuspendAwait { unit: ExecUnitId },
    ResumeAwait { unit: ExecUnitId },
    TimerWait {
        unit: ExecUnitId,
        duration_ns: Option<u64>,
        is_periodic: bool,
    },
    TimerWake {
        unit: ExecUnitId,
        duration_ns: Option<u64>,
        is_periodic: bool,
    },
    SelectWinCancel { unit: ExecUnitId, cancelled_units: Vec<ExecUnitId> },
    AtomicLoad { unit: ExecUnitId, res: ResourceId, ord: AtomicOrd },
    AtomicStore { unit: ExecUnitId, res: ResourceId, ord: AtomicOrd },
    AtomicRmw { unit: ExecUnitId, res: ResourceId, ord: AtomicOrd },
    BlockingSyscall { unit: ExecUnitId, api_name: Spur },
    SharedMem(Vec<SharedAccessEvent>),
}

impl SemanticAction {
    pub fn is_observable(&self) -> bool {
        !matches!(self, Self::NoopControl)
    }

    pub fn unit(&self) -> Option<ExecUnitId> {
        match self {
            Self::NoopControl | Self::SharedMem(_) => None,
            Self::FuncStart { unit }
            | Self::FuncReturn { unit }
            | Self::Spawn { parent: unit, .. }
            | Self::Join { waiter: unit, .. }
            | Self::AcquireTry { unit, .. }
            | Self::AcquireEnter { unit, .. }
            | Self::Release { unit, .. }
            | Self::WaitPark { unit, .. }
            | Self::WaitWake { unit, .. }
            | Self::Notify { unit, .. }
            | Self::ChannelSend { unit, .. }
            | Self::ChannelRecv { unit, .. }
            | Self::ChannelClose { unit, .. }
            | Self::ChannelClone { unit, .. }
            | Self::BarrierArrive { unit, .. }
            | Self::OnceRun { unit, .. }
            | Self::SuspendAwait { unit }
            | Self::ResumeAwait { unit }
            | Self::TimerWait { unit, .. }
            | Self::TimerWake { unit, .. }
            | Self::SelectWinCancel { unit, .. }
            | Self::AtomicLoad { unit, .. }
            | Self::AtomicStore { unit, .. }
            | Self::AtomicRmw { unit, .. }
            | Self::BlockingSyscall { unit, .. } => Some(*unit),
        }
    }

    pub fn resource(&self) -> Option<ResourceId> {
        match self {
            Self::AcquireTry { res, .. }
            | Self::AcquireEnter { res, .. }
            | Self::Release { res, .. }
            | Self::WaitPark { res, .. }
            | Self::WaitWake { res, .. }
            | Self::Notify { res, .. }
            | Self::ChannelSend { res, .. }
            | Self::ChannelRecv { res, .. }
            | Self::ChannelClose { res, .. }
            | Self::ChannelClone { res, .. }
            | Self::BarrierArrive { res, .. }
            | Self::OnceRun { res, .. }
            | Self::AtomicLoad { res, .. }
            | Self::AtomicStore { res, .. }
            | Self::AtomicRmw { res, .. } => Some(*res),
            _ => None,
        }
    }

    pub fn short_verb(&self) -> &'static str {
        match self {
            Self::NoopControl => "step",
            Self::FuncStart { .. } => "enter",
            Self::FuncReturn { .. } => "return",
            Self::Spawn { .. } => "spawn",
            Self::Join { .. } => "join",
            Self::AcquireTry { .. } => "try_lock",
            Self::AcquireEnter { is_write: true, .. } => "lock",
            Self::AcquireEnter { is_write: false, .. } => "read_lock",
            Self::Release { .. } => "unlock",
            Self::WaitPark { .. } => "wait",
            Self::WaitWake { .. } => "wake",
            Self::Notify { notify_all: true, .. } => "notify_all",
            Self::Notify { notify_all: false, .. } => "notify_one",
            Self::ChannelSend { .. } => "send",
            Self::ChannelRecv { .. } => "recv",
            Self::ChannelClose { .. } => "close",
            Self::ChannelClone { .. } => "chan_clone",
            Self::BarrierArrive { .. } => "barrier",
            Self::OnceRun { .. } => "once",
            Self::SuspendAwait { .. } => "await_suspend",
            Self::ResumeAwait { .. } => "await_resume",
            Self::TimerWait { .. } => "timer_wait",
            Self::TimerWake { .. } => "timer_wake",
            Self::SelectWinCancel { .. } => "select_cancel",
            Self::AtomicLoad { .. } => "atomic_load",
            Self::AtomicStore { .. } => "atomic_store",
            Self::AtomicRmw { .. } => "atomic_rmw",
            Self::BlockingSyscall { .. } => "blocking_syscall",
            Self::SharedMem(_) => "shared_mem",
        }
    }
}

/// Compact provenance tags attached to Petri net transitions for CEGAR feasibility checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CirTraceTag {
    PredAssign {
        func_id: u32,
        pred_id: u32,
        variant: Option<u8>,
    },
    PredGuard {
        func_id: u32,
        pred_id: u32,
        variant: u8,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransMeta {
    pub id: TransId,
    pub name: String,
    pub unit: Option<ExecUnitId>,
    pub action: SemanticAction,
    pub anchor: SourceAnchorId,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub cir_trace_tags: Vec<CirTraceTag>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum NetArcKind {
    Input(u16),
    Output(u16),
    Read(u16),
    Inhibitor(u16),
    Reset,
    /// Atomically move all tokens currently in `place` to `target_place` when transition fires
    /// (models `tokio::sync::Notify::notify_waiters()` waking all parked waiters).
    BroadcastTo(PlaceId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct NetArc {
    pub place: PlaceId,
    pub trans: TransId,
    pub kind: NetArcKind,
}

#[inline]
pub fn net_arc_from_unipn(arc: &unipn::Arc<ConcBugSchema>) -> NetArc {
    let w = arc.weight.min(usize::from(u16::MAX)) as u16;
    let kind = match arc.direction {
        ArcDir::Input => NetArcKind::Input(w),
        ArcDir::Output => NetArcKind::Output(w),
        ArcDir::Read => NetArcKind::Read(w),
        ArcDir::Inhibitor => NetArcKind::Inhibitor(w),
        ArcDir::Reset => NetArcKind::Reset,
        ArcDir::Broadcast { to } => NetArcKind::BroadcastTo(PlaceId(to.index() as u32)),
    };
    NetArc {
        place: PlaceId(arc.place.index() as u32),
        trans: TransId(arc.transition.index() as u32),
        kind,
    }
}

#[inline]
fn unipn_arc_from_net(arc: NetArc) -> unipn::Arc<ConcBugSchema> {
    let (direction, weight) = match arc.kind {
        NetArcKind::Input(w) => (ArcDir::Input, usize::from(w)),
        NetArcKind::Output(w) => (ArcDir::Output, usize::from(w)),
        NetArcKind::Read(w) => (ArcDir::Read, usize::from(w)),
        NetArcKind::Inhibitor(w) => (ArcDir::Inhibitor, usize::from(w)),
        NetArcKind::Reset => (ArcDir::Reset, 1),
        NetArcKind::BroadcastTo(dst) => (
            ArcDir::Broadcast {
                to: unipn::PlaceId(dst.index()),
            },
            1,
        ),
    };
    unipn::Arc::from_parts(
        unipn::PlaceId(arc.place.index()),
        unipn::TransitionId(arc.trans.index()),
        direction,
        weight,
        (),
        (),
        (),
    )
}

#[inline]
fn capacity_from_opt(cap: Option<u16>) -> BoundedCapacity {
    match cap {
        Some(limit) => BoundedCapacity::clamp(usize::from(limit)),
        None => BoundedCapacity::unbounded(),
    }
}

/// Core compiled Petri net backed directly by UniPN v0.5 [`ConcBugNet`] and
/// [`Marking<usize>`], keeping a thin wrapper for entry place markers.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompiledNet {
    pub net: ConcBugNet,
    pub initial: Marking<usize>,
    pub entry_start: Option<PlaceId>,
    pub entry_end: Option<PlaceId>,
}

impl CompiledNet {
    /// Wraps an existing [`ConcBugNet`] and [`Marking<usize>`] directly.
    pub fn from_conc_net(
        net: ConcBugNet,
        initial: Marking<usize>,
        entry_start: Option<PlaceId>,
        entry_end: Option<PlaceId>,
    ) -> Self {
        Self {
            net,
            initial,
            entry_start,
            entry_end,
        }
    }

    pub fn from_parts(
        places: Vec<PlaceMeta>,
        transitions: Vec<TransMeta>,
        arcs: Vec<NetArc>,
        entry_start: Option<PlaceId>,
        entry_end: Option<PlaceId>,
    ) -> Self {
        let mut init_slots = Vec::with_capacity(places.len());
        let u_places: Vec<unipn::Place<ConcBugSchema>> = places
            .into_iter()
            .map(|p| {
                init_slots.push(usize::from(p.initial));
                let is_entry_start = entry_start == Some(p.id);
                let is_entry_end = entry_end == Some(p.id);
                let cap = capacity_from_opt(p.capacity);
                let label = PlaceLabel {
                    name: p.name.clone(),
                    role: p.role,
                    anchor: p.anchor,
                    is_entry_start,
                    is_entry_end,
                };
                unipn::Place::from_parts(
                    unipn::PlaceId(p.id.index()),
                    p.name,
                    label,
                    cap,
                    (),
                )
            })
            .collect();

        let u_transitions: Vec<unipn::Transition<ConcBugSchema>> = transitions
            .into_iter()
            .map(|t| {
                let display = render_transition_display_label(&t.action, None);
                let label = TransLabel {
                    name: t.name.clone(),
                    display,
                    unit: t.unit,
                    action: t.action,
                    anchor: t.anchor,
                    cir_trace_tags: t.cir_trace_tags,
                };
                unipn::Transition::from_parts(
                    unipn::TransitionId(t.id.index()),
                    t.name,
                    label,
                    (),
                    (),
                    (),
                    (),
                    (),
                )
            })
            .collect();

        let u_arcs: Vec<unipn::Arc<ConcBugSchema>> =
            arcs.into_iter().map(unipn_arc_from_net).collect();

        Self {
            net: ConcBugNet::from_parts(u_places, u_transitions, u_arcs),
            initial: Marking::new(init_slots),
            entry_start,
            entry_end,
        }
    }

    #[inline]
    pub fn num_places(&self) -> usize {
        self.net.num_places()
    }

    #[inline]
    pub fn num_transitions(&self) -> usize {
        self.net.num_transitions()
    }

    #[inline]
    pub fn num_arcs(&self) -> usize {
        self.net.arcs().len()
    }

    #[inline]
    pub fn places(&self) -> &[unipn::Place<ConcBugSchema>] {
        &self.net.places
    }

    #[inline]
    pub fn transitions(&self) -> &[unipn::Transition<ConcBugSchema>] {
        &self.net.transitions
    }

    #[inline]
    pub fn raw_arcs(&self) -> &[unipn::Arc<ConcBugSchema>] {
        self.net.arcs()
    }

    #[inline]
    pub fn place_name(&self, p: PlaceId) -> &str {
        &self.net.places[p.index()].name
    }

    #[inline]
    pub fn place_role(&self, p: PlaceId) -> PlaceRoleKind {
        self.net.places[p.index()].label.role
    }

    #[inline]
    pub fn place_initial(&self, p: PlaceId) -> u16 {
        self.initial
            .0
            .get(p.index())
            .copied()
            .unwrap_or(0)
            .min(usize::from(u16::MAX)) as u16
    }

    #[inline]
    pub fn place_capacity(&self, p: PlaceId) -> Option<u16> {
        self.net.places[p.index()]
            .capacity
            .limit
            .map(|c| c.min(usize::from(u16::MAX)) as u16)
    }

    #[inline]
    pub fn place_anchor(&self, p: PlaceId) -> SourceAnchorId {
        self.net.places[p.index()].label.anchor
    }

    #[inline]
    pub fn set_place_initial(&mut self, p: PlaceId, tokens: u16) {
        if let Some(slot) = self.initial.0.get_mut(p.index()) {
            *slot = usize::from(tokens);
        }
    }

    #[inline]
    pub fn trans_name(&self, t: TransId) -> &str {
        &self.net.transitions[t.index()].name
    }

    #[inline]
    pub fn trans_unit(&self, t: TransId) -> Option<ExecUnitId> {
        self.net.transitions[t.index()].label.unit
    }

    #[inline]
    pub fn trans_action(&self, t: TransId) -> &SemanticAction {
        &self.net.transitions[t.index()].label.action
    }

    #[inline]
    pub fn trans_anchor(&self, t: TransId) -> SourceAnchorId {
        self.net.transitions[t.index()].label.anchor
    }

    #[inline]
    pub fn trans_tags(&self, t: TransId) -> &[CirTraceTag] {
        &self.net.transitions[t.index()].label.cir_trace_tags
    }

    pub fn place_meta(&self, p: PlaceId) -> PlaceMeta {
        let up = &self.net.places[p.index()];
        PlaceMeta {
            id: PlaceId(up.id.index() as u32),
            name: up.name.clone(),
            role: up.label.role,
            initial: self.place_initial(p),
            capacity: up.capacity.limit.map(|c| c.min(usize::from(u16::MAX)) as u16),
            anchor: up.label.anchor,
        }
    }

    pub fn trans_meta(&self, t: TransId) -> TransMeta {
        let ut = &self.net.transitions[t.index()];
        TransMeta {
            id: TransId(ut.id.index() as u32),
            name: ut.name.clone(),
            unit: ut.label.unit,
            action: ut.label.action.clone(),
            anchor: ut.label.anchor,
            cir_trace_tags: ut.label.cir_trace_tags.clone(),
        }
    }

    #[inline]
    pub fn arcs_of_trans(&self, t: TransId) -> impl Iterator<Item = NetArc> + '_ {
        self.net
            .arcs_for(unipn::TransitionId(t.index()))
            .map(net_arc_from_unipn)
    }

    #[inline]
    pub fn arcs_of_place(&self, p: PlaceId) -> impl Iterator<Item = NetArc> + '_ {
        self.net
            .arcs_at(unipn::PlaceId(p.index()))
            .map(net_arc_from_unipn)
    }

    #[inline]
    pub fn all_arcs(&self) -> impl Iterator<Item = NetArc> + '_ {
        self.net.arcs().iter().map(net_arc_from_unipn)
    }

    pub fn initial_marking_vec(&self) -> Vec<u16> {
        self.initial
            .0
            .iter()
            .map(|&n| n.min(usize::from(u16::MAX)) as u16)
            .collect()
    }

    /// True if `p` has no outgoing consuming/reset/broadcast arcs (delegates to [`unipn::Net::is_sink`]).
    #[inline]
    pub fn is_structural_sink(&self, p: PlaceId) -> bool {
        self.net.is_sink(unipn::PlaceId(p.index()))
    }

    /// Places allowed to remain populated in a properly terminated blocked marking:
    /// all resource places and terminal (`FuncEnd`) places.
    ///
    /// Pass directly to [`unipn::QuerySpec::DeadlockFreedomOutside`] or
    /// [`unipn::CountMarkingView::has_tokens_outside`].
    pub fn allowed_terminal_places(&self) -> BTreeSet<unipn::PlaceId> {
        self.net
            .places
            .iter()
            .filter(|p| p.label.role.is_resource() || p.label.role.is_terminal())
            .map(|p| p.id)
            .collect()
    }

    /// Shared deadlock predicate aligned with UniPN's `DeadlockFreedomOutside`:
    /// a marking with no enabled transitions is a deadlock iff at least one
    /// non-resource, non-terminal place still holds a token.
    pub fn is_deadlock_marking(&self, tokens: &[u16]) -> bool {
        for (idx, &count) in tokens.iter().enumerate() {
            if count == 0 {
                continue;
            }
            let role = self.net.places[idx].label.role;
            if role.is_resource() || role.is_terminal() {
                continue;
            }
            return true;
        }
        false
    }

    /// True when every non-resource token sits only on terminal (`FuncEnd`) places.
    pub fn all_units_finished(&self, tokens: &[u16]) -> bool {
        let mut saw_control = false;
        for (idx, &count) in tokens.iter().enumerate() {
            if count == 0 {
                continue;
            }
            let role = self.net.places[idx].label.role;
            if role.is_resource() {
                continue;
            }
            saw_control = true;
            if !role.is_terminal() {
                return false;
            }
        }
        saw_control
    }

    pub fn dot_escape(s: &str) -> String {
        s.replace('\\', "\\\\")
            .replace('"', "\\\"")
            .replace('\n', "\\n")
            .replace('\r', "")
            .replace('{', "\\{")
            .replace('}', "\\}")
            .replace('<', "\\<")
            .replace('>', "\\>")
    }

    pub fn to_dot(&self) -> String {
        let mut out = String::from("digraph PetriNet {\n  rankdir=LR;\n");
        for (idx, p) in self.net.places.iter().enumerate() {
            let cap = p
                .capacity
                .limit
                .map_or("inf".to_string(), |c| c.to_string());
            let init = self.initial.0.get(idx).copied().unwrap_or(0);
            let label = Self::dot_escape(&format!("{}\ninit={init} cap={cap}", p.name));
            let shape = if p.label.role.is_resource() {
                "doublecircle"
            } else {
                "circle"
            };
            let _ = writeln!(out, "  p{} [label=\"{label}\", shape={shape}];", p.id.index());
        }
        for t in &self.net.transitions {
            let label = Self::dot_escape(&format!("{}\n[{}]", t.name, t.label.action.short_verb()));
            let _ = writeln!(out, "  t{} [label=\"{label}\", shape=box];", t.id.index());
        }
        for a in self.all_arcs() {
            match a.kind {
                NetArcKind::Input(w) => {
                    let _ = writeln!(out, "  p{} -> t{} [label=\"{w}\"];", a.place.0, a.trans.0);
                }
                NetArcKind::Output(w) => {
                    let _ = writeln!(out, "  t{} -> p{} [label=\"{w}\"];", a.trans.0, a.place.0);
                }
                NetArcKind::Read(w) => {
                    let _ = writeln!(
                        out,
                        "  p{} -> t{} [style=dashed, arrowhead=odot, label=\"{w}\"];",
                        a.place.0, a.trans.0
                    );
                }
                NetArcKind::Inhibitor(w) => {
                    let _ = writeln!(
                        out,
                        "  p{} -> t{} [style=dotted, arrowhead=odot, label=\"<{w}\"];",
                        a.place.0, a.trans.0
                    );
                }
                NetArcKind::Reset => {
                    let _ = writeln!(
                        out,
                        "  p{} -> t{} [style=dashed, color=red, label=\"reset\"];",
                        a.place.0, a.trans.0
                    );
                }
                NetArcKind::BroadcastTo(target) => {
                    let _ = writeln!(
                        out,
                        "  p{} -> t{} [style=bold, color=blue, label=\"bcast->p{}\"];",
                        a.place.0, a.trans.0, target.0
                    );
                }
            }
        }
        out.push_str("}\n");
        out
    }

    pub fn write_dot(&self, path: impl AsRef<Path>) -> io::Result<()> {
        let path = path.as_ref();
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)?;
        }
        std::fs::write(path, self.to_dot())
    }
}

/// Ergonomic builder producing a [`CompiledNet`].
#[derive(Default)]
pub struct NetBuilder {
    places: Vec<PlaceMeta>,
    transitions: Vec<TransMeta>,
    arcs: Vec<NetArc>,
    pub entry_start: Option<PlaceId>,
    pub entry_end: Option<PlaceId>,
}

impl NetBuilder {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_place(
        &mut self,
        name: String,
        role: PlaceRoleKind,
        initial: u16,
        capacity: Option<u16>,
        anchor: SourceAnchorId,
    ) -> PlaceId {
        let id = PlaceId(self.places.len() as u32);
        self.places.push(PlaceMeta {
            id,
            name,
            role,
            initial,
            capacity,
            anchor,
        });
        id
    }

    pub fn add_transition(
        &mut self,
        name: String,
        unit: Option<ExecUnitId>,
        action: SemanticAction,
        anchor: SourceAnchorId,
    ) -> TransId {
        let id = TransId(self.transitions.len() as u32);
        self.transitions.push(TransMeta {
            id,
            name,
            unit,
            action,
            anchor,
            cir_trace_tags: Vec::new(),
        });
        id
    }

    pub fn add_transition_tag(&mut self, id: TransId, tag: CirTraceTag) {
        if let Some(t) = self.transitions.get_mut(id.index()) {
            t.cir_trace_tags.push(tag);
        }
    }

    pub fn transition_mut(&mut self, id: TransId) -> Option<&mut TransMeta> {
        self.transitions.get_mut(id.index())
    }

    pub fn place(&self, id: PlaceId) -> Option<&PlaceMeta> {
        self.places.get(id.index())
    }

    pub fn places(&self) -> &[PlaceMeta] {
        &self.places
    }

    pub fn transitions(&self) -> &[TransMeta] {
        &self.transitions
    }

    pub fn arcs(&self) -> &[NetArc] {
        &self.arcs
    }

    pub fn add_arc(&mut self, place: PlaceId, trans: TransId, kind: NetArcKind) {
        // Merge parallel Input/Output arcs of the same direction on the same (place, trans).
        if let NetArcKind::Input(w) = kind {
            if let Some(existing) = self.arcs.iter_mut().find(|a| {
                a.place == place && a.trans == trans && matches!(a.kind, NetArcKind::Input(_))
            }) {
                if let NetArcKind::Input(ew) = &mut existing.kind {
                    *ew = ew.saturating_add(w);
                }
                return;
            }
        } else if let NetArcKind::Output(w) = kind {
            if let Some(existing) = self.arcs.iter_mut().find(|a| {
                a.place == place && a.trans == trans && matches!(a.kind, NetArcKind::Output(_))
            }) {
                if let NetArcKind::Output(ew) = &mut existing.kind {
                    *ew = ew.saturating_add(w);
                }
                return;
            }
        }
        self.arcs.push(NetArc { place, trans, kind });
    }

    pub fn add_input(&mut self, place: PlaceId, trans: TransId, weight: u16) {
        self.add_arc(place, trans, NetArcKind::Input(weight));
    }

    pub fn add_output(&mut self, trans: TransId, place: PlaceId, weight: u16) {
        self.add_arc(place, trans, NetArcKind::Output(weight));
    }

    pub fn build(self) -> CompiledNet {
        CompiledNet::from_parts(
            self.places,
            self.transitions,
            self.arcs,
            self.entry_start,
            self.entry_end,
        )
    }
}
