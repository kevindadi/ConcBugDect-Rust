//! Structural deadlock verification via minimal Siphon/Trap enumeration and P/T
//! state-equation LP feasibility checking.
//!
//! # Soundness Foundation
//! In an ordinary Place/Transition net (all `Input`/`Read` weights equal to 1, no
//! `Inhibitor`, `Reset`, or `BroadcastTo` arcs), every dead marking induces an empty
//! siphon (`S` with `•S ⊆ S•`). Consequently, if every minimal siphon either contains an
//! initially marked trap (`T ⊆ S`, `T• ⊆ •T`, `M_0(T) > 0`) or cannot be emptied under
//! the P/T state equation (including bounded capacity-clamping drain slack), then the net
//! has no reachable dead markings.
//!
//! # Cyclic Completion Closure (`N*`) & Restart-Exclusivity Guard
//! Acyclic fork-join programs terminate cleanly at `entry_end` (and any unjoined
//! `FuncEnd` places). To avoid flagging clean termination as an empty siphon,
//! [`analyze_deadlock_structurally`] forms the cyclic closure `N*` by adding a synthetic
//! `restart_transition` consuming `restart_inputs = {entry_end} ∪ {unjoined FuncEnd}` and
//! refilling `entry_start`.
//!
//! **Crucial soundness invariant**: `N*` being deadlock-free proves `N` is deadlock-free
//! ONLY when every reachable marking of `N` that enables `restart_transition` is guaranteed
//! to be a clean termination (no active non-resource, non-terminal place `q` can be
//! co-marked with `restart_inputs`). Before returning [`SymbolicDeadlockVerdict::ProvenDeadlockFree`],
//! [`verify_restart_excludes_active_places`] verifies via [`StateEquationPruner`] on the
//! original net `N` (without `restart_transition`) that `M[restart_inputs] >= 1 ∧ M[q] >= 1`
//! is linearly infeasible for every non-resource, non-terminal place `q`. If any partial or
//! early-return deadlock could co-mark `q` with `restart_inputs`, the analysis returns
//! [`SymbolicDeadlockVerdict::Inconclusive`] instead of an unsound proof.

use microlp::{ComparisonOp, Error as LpError, OptimizationDirection, Problem, Variable};
use pn_ir::{CompiledNet, DiagnosticDb, NetArcKind, PlaceId, PlaceRoleKind};
use serde::{Deserialize, Serialize};

use crate::algebraic::{PruneVerdict, StateEquationPruner};

const MAX_STRUCTURAL_PLACES: usize = 256;
const MAX_SIPHONS: usize = 512;
const MAX_SEARCH_NODES: usize = 20_000;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SymbolicDeadlockVerdict {
    /// Every minimal siphon in the closed active net either contains a marked trap
    /// or cannot be emptied under the P/T state equation.
    ProvenDeadlockFree { siphons_checked: usize },
    /// Found a minimal siphon that lacks an initially marked trap and can be
    /// emptied under the P/T state equation.
    PotentialDeadlockSiphon {
        siphon_places: Vec<String>,
        detail: String,
    },
    /// Structural proof was skipped or bounded (unsupported arcs, >256 places, or search budget).
    Inconclusive { reason: String },
}

impl SymbolicDeadlockVerdict {
    pub fn short_label(&self) -> String {
        match self {
            SymbolicDeadlockVerdict::ProvenDeadlockFree { .. } => {
                "proven_deadlock_free".to_string()
            }
            SymbolicDeadlockVerdict::PotentialDeadlockSiphon { .. } => {
                "potential_deadlock_siphon".to_string()
            }
            SymbolicDeadlockVerdict::Inconclusive { .. } => "inconclusive".to_string(),
        }
    }
}

/// Compact 256-place bitset used by the minimal siphon/trap branch-and-bound solver.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct BitSet256([u64; 4]);

impl BitSet256 {
    fn set(&mut self, idx: usize) {
        self.0[idx >> 6] |= 1u64 << (idx & 63);
    }

    fn clear(&mut self, idx: usize) {
        self.0[idx >> 6] &= !(1u64 << (idx & 63));
    }

    fn contains(&self, idx: usize) -> bool {
        (self.0[idx >> 6] & (1u64 << (idx & 63))) != 0
    }

    fn is_empty(&self) -> bool {
        self.0 == [0; 4]
    }

    fn intersects(&self, other: &Self) -> bool {
        (self.0[0] & other.0[0]) != 0
            || (self.0[1] & other.0[1]) != 0
            || (self.0[2] & other.0[2]) != 0
            || (self.0[3] & other.0[3]) != 0
    }

    fn is_subset_of(&self, other: &Self) -> bool {
        (self.0[0] & !other.0[0]) == 0
            && (self.0[1] & !other.0[1]) == 0
            && (self.0[2] & !other.0[2]) == 0
            && (self.0[3] & !other.0[3]) == 0
    }

    fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(word_idx, &word)| {
            let mut w = word;
            std::iter::from_fn(move || {
                if w == 0 {
                    None
                } else {
                    let bit = w.trailing_zeros() as usize;
                    w &= w - 1;
                    Some((word_idx << 6) + bit)
                }
            })
        })
    }
}

/// Precomputed incidence masks of the ordinary net (or its cyclic closure `N*`)
/// used to compute maximal siphons and traps in `O(|P| * |T|)` bitset operations.
struct SiphonStructure {
    n_places: usize,
    in_trans: Vec<Vec<usize>>,
    out_trans: Vec<Vec<usize>>,
    pre_mask: Vec<BitSet256>,
    post_mask: Vec<BitSet256>,
    restart_transition: Option<(Vec<usize>, usize)>,
}

impl SiphonStructure {
    fn maximal_siphon(&self, allowed: BitSet256) -> BitSet256 {
        let mut s = allowed;
        loop {
            let mut removed = false;
            for p in 0..self.n_places {
                if !s.contains(p) {
                    continue;
                }
                let fed_outside = self.in_trans[p]
                    .iter()
                    .any(|&t| !self.pre_mask[t].intersects(&s));
                if fed_outside {
                    s.clear(p);
                    removed = true;
                }
            }
            if !removed {
                break;
            }
        }
        s
    }

    fn maximal_trap(&self, siphon: BitSet256) -> BitSet256 {
        let mut trap = siphon;
        loop {
            let mut removed = false;
            for p in 0..self.n_places {
                if !trap.contains(p) {
                    continue;
                }
                let leaks_outside = self.out_trans[p]
                    .iter()
                    .any(|&t| !self.post_mask[t].intersects(&trap));
                if leaks_outside {
                    trap.clear(p);
                    removed = true;
                }
            }
            if !removed {
                break;
            }
        }
        trap
    }
}

struct SearchState {
    found: Vec<BitSet256>,
    nodes: usize,
}

/// Branch-and-bound enumeration of all minimal siphons in `st`, pruning branches
/// subsumed by already-discovered minimal siphons and bounding search cost.
fn enumerate_minimal_siphons(
    st: &SiphonStructure,
    mut must_include: BitSet256,
    allowed: BitSet256,
    acc: &mut SearchState,
) -> Result<(), String> {
    acc.nodes += 1;
    if acc.nodes > MAX_SEARCH_NODES {
        return Err(format!(
            "minimal siphon search exceeded {MAX_SEARCH_NODES} nodes"
        ));
    }

    let s = st.maximal_siphon(allowed);
    if s.is_empty() || !must_include.is_subset_of(&s) {
        return Ok(());
    }
    if acc.found.iter().any(|f| f.is_subset_of(&must_include)) {
        return Ok(());
    }

    loop {
        let mut forced_any = false;
        let mut branch_p: Option<usize> = None;

        for p in s.iter() {
            if must_include.contains(p) {
                continue;
            }
            let mut minus_p = s;
            minus_p.clear(p);
            let sub = st.maximal_siphon(minus_p);
            if !must_include.is_subset_of(&sub) {
                must_include.set(p);
                forced_any = true;
                break;
            }
            if branch_p.is_none() {
                branch_p = Some(p);
            }
        }

        if forced_any {
            if acc.found.iter().any(|f| f.is_subset_of(&must_include)) {
                return Ok(());
            }
            continue;
        }

        if let Some(p) = branch_p {
            let mut without_p = s;
            without_p.clear(p);
            enumerate_minimal_siphons(st, must_include, without_p, acc)?;

            let mut with_p = must_include;
            with_p.set(p);
            return enumerate_minimal_siphons(st, with_p, s, acc);
        }

        // Leaf: `s == must_include`. Verify strict minimality before accepting.
        let is_minimal = s.iter().all(|q| {
            let mut sub = s;
            sub.clear(q);
            st.maximal_siphon(sub).is_empty()
        });
        if is_minimal && !acc.found.iter().any(|f| f.is_subset_of(&s)) {
            acc.found.push(s);
            if acc.found.len() > MAX_SIPHONS {
                return Err(format!("minimal siphon count exceeded {MAX_SIPHONS}"));
            }
        }
        return Ok(());
    }
}

/// Checks whether the P/T state equation of `N*` (with nonnegative capacity-clamping
/// drain slack bounded by raw output inflow inside `siphon`) admits a solution that
/// empties every place in `siphon` simultaneously.
fn can_empty_siphon_lp(net: &CompiledNet, st: &SiphonStructure, siphon: BitSet256) -> bool {
    let n_real_trans = net.transitions.len();
    let n_total_trans = n_real_trans + usize::from(st.restart_transition.is_some());

    let mut effects: Vec<Vec<(usize, f64)>> = vec![Vec::new(); n_total_trans];
    let mut place_effects: Vec<Vec<(usize, f64)>> = vec![Vec::new(); net.places.len()];
    let mut place_raw_outputs: Vec<Vec<(usize, f64)>> = vec![Vec::new(); net.places.len()];

    for ti in 0..n_real_trans {
        let mut delta_by_p: Vec<(usize, i32)> = Vec::new();
        let mut raw_out_by_p: Vec<(usize, u32)> = Vec::new();
        for arc in net.arcs_of_trans(pn_ir::TransId(ti as u32)) {
            let pi = arc.place.index();
            let d = match arc.kind {
                NetArcKind::Input(w) => -(w as i32),
                NetArcKind::Output(w) => {
                    if w > 0 {
                        if let Some(entry) = raw_out_by_p.iter_mut().find(|(p, _)| *p == pi) {
                            entry.1 += u32::from(w);
                        } else {
                            raw_out_by_p.push((pi, u32::from(w)));
                        }
                    }
                    w as i32
                }
                NetArcKind::Read(_) => 0,
                NetArcKind::Inhibitor(_) | NetArcKind::Reset | NetArcKind::BroadcastTo(_) => 0,
            };
            if d != 0 {
                if let Some(entry) = delta_by_p.iter_mut().find(|(p, _)| *p == pi) {
                    entry.1 += d;
                } else {
                    delta_by_p.push((pi, d));
                }
            }
        }
        for (pi, d) in delta_by_p {
            if d != 0 {
                effects[ti].push((pi, d as f64));
                place_effects[pi].push((ti, d as f64));
            }
        }
        for (pi, out_w) in raw_out_by_p {
            place_raw_outputs[pi].push((ti, out_w as f64));
        }
    }

    if let Some((ref inputs, es)) = st.restart_transition {
        let ti = n_real_trans;
        for &inp in inputs {
            if inp == es {
                continue;
            }
            effects[ti].push((inp, -1.0));
            place_effects[inp].push((ti, -1.0));
        }
        if !inputs.contains(&es) {
            effects[ti].push((es, 1.0));
            place_effects[es].push((ti, 1.0));
            place_raw_outputs[es].push((ti, 1.0));
        }
    }

    let mut problem = Problem::new(OptimizationDirection::Minimize);
    let mut x_vars: Vec<Option<Variable>> = Vec::with_capacity(n_total_trans);
    for eff in &effects {
        if eff.is_empty() {
            x_vars.push(None);
        } else {
            x_vars.push(Some(problem.add_var(1.0, (0.0, f64::INFINITY))));
        }
    }

    for (pi, place) in net.places.iter().enumerate() {
        let mut terms: Vec<(Variable, f64)> = place_effects[pi]
            .iter()
            .filter_map(|&(ti, coeff)| x_vars[ti].map(|v| (v, coeff)))
            .collect();
        let m0 = f64::from(place.initial);
        let in_siphon = siphon.contains(pi);

        // Model saturating capacity clamping soundly via a nonnegative drain slack.
        // Inside a siphon, clamping can only discard tokens when a producing transition
        // actually outputs into `pi`, so bound `drain <= sum_t raw_out(pi, t) * x_t`.
        if place.capacity.is_some() {
            if !in_siphon {
                let drain = problem.add_var(0.0, (0.0, f64::INFINITY));
                terms.push((drain, -1.0));
            } else {
                let out_terms: Vec<(Variable, f64)> = place_raw_outputs[pi]
                    .iter()
                    .filter_map(|&(ti, w)| x_vars[ti].map(|v| (v, -w)))
                    .collect();
                if !out_terms.is_empty() {
                    let drain = problem.add_var(0.0, (0.0, f64::INFINITY));
                    terms.push((drain, -1.0));
                    let mut bound_terms = out_terms;
                    bound_terms.push((drain, 1.0));
                    problem.add_constraint(&bound_terms, ComparisonOp::Le, 0.0);
                }
            }
        }

        if terms.is_empty() {
            if in_siphon && place.initial > 0 {
                return false;
            }
            continue;
        }

        if in_siphon {
            problem.add_constraint(&terms, ComparisonOp::Eq, -m0);
        } else {
            problem.add_constraint(&terms, ComparisonOp::Ge, -m0);
            if let Some(cap) = place.capacity {
                problem.add_constraint(&terms, ComparisonOp::Le, f64::from(cap) - m0);
            }
        }
    }

    !matches!(problem.solve(), Err(LpError::Infeasible))
}

/// Verifies on the original net `net` (without `restart_transition`) that whenever every
/// place in `restart_inputs` holds at least 1 token, NO non-resource, non-terminal place
/// `q` outside `restart_inputs` can simultaneously hold a token (`M[q] >= 1`).
///
/// This rules out partial/early-return deadlocks where `restart_transition` would be
/// enabled in `N*` while another unit (e.g., an unjoined worker whose `FuncEnd` has an
/// outgoing `join` transition on another branch) is permanently stuck in `N`.
fn verify_restart_excludes_active_places(
    net: &CompiledNet,
    restart_inputs: &[usize],
) -> Result<(), String> {
    let pruner = StateEquationPruner::new(net);
    let mut targets: Vec<(PlaceId, u16)> = Vec::with_capacity(restart_inputs.len() + 1);
    for &inp in restart_inputs {
        targets.push((PlaceId(inp as u32), 1));
    }

    for p in &net.places {
        if p.role.is_resource()
            || p.role.is_terminal()
            || restart_inputs.contains(&p.id.index())
        {
            continue;
        }
        targets.push((p.id, 1));
        let verdict = pruner.check_places_ge(&targets);
        targets.pop();

        if !matches!(verdict, PruneVerdict::VerifiedUnreachable { .. }) {
            return Err(format!(
                "cyclic closure restart transition may be enabled while non-terminal place '{}' is still marked",
                p.name
            ));
        }
    }

    Ok(())
}

/// Runs Siphon/Trap structural deadlock verification on an ordinary P/T net.
///
/// Ordinary acyclic fork-join programs are analyzed over their cyclic completion `N*`
/// where normal termination (`entry_end` and any unjoined `FuncEnd` places) loops back
/// to `entry_start` so normal termination does not induce a false empty siphon. Before
/// certifying [`SymbolicDeadlockVerdict::ProvenDeadlockFree`], any active cyclic closure
/// is checked via [`verify_restart_excludes_active_places`] so partial/early-return
/// deadlocks masked by `restart_transition` never yield an unsound proof.
pub fn analyze_deadlock_structurally(
    net: &CompiledNet,
    _db: &DiagnosticDb,
) -> SymbolicDeadlockVerdict {
    if net.places.is_empty() || net.transitions.is_empty() {
        return SymbolicDeadlockVerdict::Inconclusive {
            reason: "net has no places or transitions".to_string(),
        };
    }
    if net.places.len() > MAX_STRUCTURAL_PLACES {
        return SymbolicDeadlockVerdict::Inconclusive {
            reason: format!(
                "place count {} exceeds structural limit {MAX_STRUCTURAL_PLACES}",
                net.places.len()
            ),
        };
    }

    for p in &net.places {
        if p.capacity == Some(0) {
            return SymbolicDeadlockVerdict::Inconclusive {
                reason: format!("place '{}' has zero capacity", p.name),
            };
        }
        if matches!(p.role, PlaceRoleKind::UnwindSink)
            && net
                .arcs_of_place(p.id)
                .any(|a| matches!(a.kind, NetArcKind::Output(_)))
        {
            return SymbolicDeadlockVerdict::Inconclusive {
                reason: "net contains unwind sink".to_string(),
            };
        }
    }

    for arc in &net.arcs {
        match arc.kind {
            NetArcKind::Input(w) | NetArcKind::Read(w) if w == 1 => {}
            NetArcKind::Output(0) => {
                return SymbolicDeadlockVerdict::Inconclusive {
                    reason: "zero-weight output arc".to_string(),
                };
            }
            NetArcKind::Output(_) => {}
            NetArcKind::Input(w) | NetArcKind::Read(w) => {
                return SymbolicDeadlockVerdict::Inconclusive {
                    reason: format!("non-ordinary input/read arc weight {w}"),
                };
            }
            NetArcKind::Inhibitor(_) => {
                return SymbolicDeadlockVerdict::Inconclusive {
                    reason: "net contains inhibitor arcs".to_string(),
                };
            }
            NetArcKind::Reset => {
                return SymbolicDeadlockVerdict::Inconclusive {
                    reason: "net contains reset arcs".to_string(),
                };
            }
            NetArcKind::BroadcastTo(_) => {
                return SymbolicDeadlockVerdict::Inconclusive {
                    reason: "net contains broadcast arcs".to_string(),
                };
            }
        }
    }

    let n_places = net.places.len();
    let n_real_trans = net.transitions.len();
    let mut in_trans = vec![Vec::new(); n_places];
    let mut out_trans = vec![Vec::new(); n_places];
    let mut pre_mask = vec![BitSet256::default(); n_real_trans];
    let mut post_mask = vec![BitSet256::default(); n_real_trans];

    for (ti, t) in net.transitions.iter().enumerate() {
        for arc in net.arcs_of_trans(t.id) {
            let pi = arc.place.index();
            match arc.kind {
                NetArcKind::Input(_) => {
                    pre_mask[ti].set(pi);
                    if !out_trans[pi].contains(&ti) {
                        out_trans[pi].push(ti);
                    }
                }
                NetArcKind::Output(_) => {
                    post_mask[ti].set(pi);
                    if !in_trans[pi].contains(&ti) {
                        in_trans[pi].push(ti);
                    }
                }
                NetArcKind::Read(_) => {
                    pre_mask[ti].set(pi);
                    post_mask[ti].set(pi);
                    if !out_trans[pi].contains(&ti) {
                        out_trans[pi].push(ti);
                    }
                    if !in_trans[pi].contains(&ti) {
                        in_trans[pi].push(ti);
                    }
                }
                NetArcKind::Inhibitor(_) | NetArcKind::Reset | NetArcKind::BroadcastTo(_) => {}
            }
        }
        if pre_mask[ti].is_empty() {
            return SymbolicDeadlockVerdict::Inconclusive {
                reason: format!("transition '{}' has zero input places", t.name),
            };
        }
    }

    // Cyclic completion closure N*: feed entry_end (and any unjoined FuncEnd) back into entry_start.
    let restart_transition = match (net.entry_start, net.entry_end) {
        (Some(es), Some(ee)) if net.places[es.index()].initial > 0 => {
            let mut inputs = vec![ee.index()];
            for (pi, p) in net.places.iter().enumerate() {
                if pi != ee.index()
                    && matches!(p.role, PlaceRoleKind::FuncEnd(_))
                    && out_trans[pi].is_empty()
                {
                    inputs.push(pi);
                }
            }
            let rt_idx = n_real_trans;
            let mut rt_pre = BitSet256::default();
            let mut rt_post = BitSet256::default();
            for &inp in &inputs {
                rt_pre.set(inp);
                out_trans[inp].push(rt_idx);
            }
            rt_post.set(es.index());
            in_trans[es.index()].push(rt_idx);
            pre_mask.push(rt_pre);
            post_mask.push(rt_post);
            Some((inputs, es.index()))
        }
        _ => None,
    };

    let mut active_places = BitSet256::default();
    for pi in 0..n_places {
        if !in_trans[pi].is_empty() || !out_trans[pi].is_empty() {
            active_places.set(pi);
        }
    }
    if active_places.is_empty() {
        return SymbolicDeadlockVerdict::Inconclusive {
            reason: "active subnet is empty".to_string(),
        };
    }

    let st = SiphonStructure {
        n_places,
        in_trans,
        out_trans,
        pre_mask,
        post_mask,
        restart_transition,
    };

    let mut acc = SearchState {
        found: Vec::new(),
        nodes: 0,
    };
    if let Err(reason) = enumerate_minimal_siphons(&st, BitSet256::default(), active_places, &mut acc)
    {
        return SymbolicDeadlockVerdict::Inconclusive { reason };
    }

    for &siphon in &acc.found {
        let trap = st.maximal_trap(siphon);
        let trap_marked = trap.iter().any(|pi| net.places[pi].initial > 0);
        if trap_marked {
            continue;
        }
        if can_empty_siphon_lp(net, &st, siphon) {
            let siphon_places: Vec<String> = siphon
                .iter()
                .map(|pi| net.places[pi].name.clone())
                .collect();
            let detail = format!(
                "minimal siphon [{}] has no initially marked trap and may be emptied",
                siphon_places.join(", ")
            );
            return SymbolicDeadlockVerdict::PotentialDeadlockSiphon {
                siphon_places,
                detail,
            };
        }
    }

    if let Some((ref restart_inputs, _)) = st.restart_transition
        && let Err(reason) = verify_restart_excludes_active_places(net, restart_inputs)
    {
        return SymbolicDeadlockVerdict::Inconclusive { reason };
    }

    SymbolicDeadlockVerdict::ProvenDeadlockFree {
        siphons_checked: acc.found.len(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pn_ir::{ExecUnitId, NetBuilder, PlaceId, ResourceId, SemanticAction, SourceAnchorId};

    fn build_two_mutex_fork_join_net(reversed_t2: bool) -> CompiledNet {
        let db = DiagnosticDb::new();
        let mut net = NetBuilder::new();
        let u0 = ExecUnitId(0);
        let u1 = ExecUnitId(1);
        let u2 = ExecUnitId(2);
        let r_a = ResourceId(0);
        let r_b = ResourceId(1);

        let a = net.add_place(
            "Mutex_A".into(),
            PlaceRoleKind::ResourcePool(r_a),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let b = net.add_place(
            "Mutex_B".into(),
            PlaceRoleKind::ResourcePool(r_b),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );

        let main_start = net.add_place(
            "main_start".into(),
            PlaceRoleKind::FuncStart(u0),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let main_joined = net.add_place(
            "main_joined".into(),
            PlaceRoleKind::Control(u0),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );
        let main_end = net.add_place(
            "main_end".into(),
            PlaceRoleKind::FuncEnd(u0),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );
        net.entry_start = Some(main_start);
        net.entry_end = Some(main_end);

        let mut add_worker = |u: ExecUnitId, name: &str, first: PlaceId, second: PlaceId| {
            let s = net.add_place(
                format!("{name}_start"),
                PlaceRoleKind::FuncStart(u),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );
            let h1 = net.add_place(
                format!("{name}_hold1"),
                PlaceRoleKind::Control(u),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );
            let h2 = net.add_place(
                format!("{name}_hold2"),
                PlaceRoleKind::Control(u),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );
            let r1 = net.add_place(
                format!("{name}_rel1"),
                PlaceRoleKind::Control(u),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );
            let e = net.add_place(
                format!("{name}_end"),
                PlaceRoleKind::FuncEnd(u),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );

            let acq1 = net.add_transition(
                format!("{name}_acq1"),
                Some(u),
                SemanticAction::NoopControl,
                SourceAnchorId::NONE,
            );
            net.add_input(s, acq1, 1);
            net.add_input(first, acq1, 1);
            net.add_output(acq1, h1, 1);

            let acq2 = net.add_transition(
                format!("{name}_acq2"),
                Some(u),
                SemanticAction::NoopControl,
                SourceAnchorId::NONE,
            );
            net.add_input(h1, acq2, 1);
            net.add_input(second, acq2, 1);
            net.add_output(acq2, h2, 1);

            let rel2 = net.add_transition(
                format!("{name}_rel2"),
                Some(u),
                SemanticAction::NoopControl,
                SourceAnchorId::NONE,
            );
            net.add_input(h2, rel2, 1);
            net.add_output(rel2, r1, 1);
            net.add_output(rel2, second, 1);

            let rel1 = net.add_transition(
                format!("{name}_rel1"),
                Some(u),
                SemanticAction::NoopControl,
                SourceAnchorId::NONE,
            );
            net.add_input(r1, rel1, 1);
            net.add_output(rel1, e, 1);
            net.add_output(rel1, first, 1);
            (s, e)
        };

        let (t1_s, t1_e) = add_worker(u1, "w1", a, b);
        let (t2_s, t2_e) = if reversed_t2 {
            add_worker(u2, "w2", b, a)
        } else {
            add_worker(u2, "w2", a, b)
        };

        let spawn = net.add_transition(
            "main_spawn".into(),
            Some(u0),
            SemanticAction::NoopControl,
            SourceAnchorId::NONE,
        );
        net.add_input(main_start, spawn, 1);
        net.add_output(spawn, main_joined, 1);
        net.add_output(spawn, t1_s, 1);
        net.add_output(spawn, t2_s, 1);

        let join = net.add_transition(
            "main_join".into(),
            Some(u0),
            SemanticAction::NoopControl,
            SourceAnchorId::NONE,
        );
        net.add_input(main_joined, join, 1);
        net.add_input(t1_e, join, 1);
        net.add_input(t2_e, join, 1);
        net.add_output(join, main_end, 1);

        let _ = db;
        net.build()
    }

    #[test]
    fn siphon_trap_proves_ordered_mutex_net_deadlock_free_and_flags_ab_ba_siphon() {
        let db = DiagnosticDb::new();
        let ordered = build_two_mutex_fork_join_net(false);
        let v_ord = analyze_deadlock_structurally(&ordered, &db);
        assert!(
            matches!(v_ord, SymbolicDeadlockVerdict::ProvenDeadlockFree { siphons_checked } if siphons_checked > 0),
            "expected ordered 2-mutex fork-join net to be proven deadlock-free, got {v_ord:?}"
        );

        let ab_ba = build_two_mutex_fork_join_net(true);
        let v_dl = analyze_deadlock_structurally(&ab_ba, &db);
        match v_dl {
            SymbolicDeadlockVerdict::PotentialDeadlockSiphon { siphon_places, .. } => {
                assert!(
                    siphon_places.iter().any(|n| n == "Mutex_A")
                        && siphon_places.iter().any(|n| n == "Mutex_B"),
                    "AB-BA bad siphon should include both mutexes: {siphon_places:?}"
                );
            }
            other => panic!("expected PotentialDeadlockSiphon on AB-BA net, got {other:?}"),
        }
    }

    #[test]
    fn siphon_trap_does_not_prove_deadlock_free_under_capacity_clamping() {
        let db = DiagnosticDb::new();
        let mut b = NetBuilder::new();
        let u0 = ExecUnitId(0);
        let es = b.add_place("es".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = b.add_place("p1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p2 = b.add_place("p2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let r = b.add_place("r".into(), PlaceRoleKind::ResourcePool(ResourceId(0)), 1, Some(1), SourceAnchorId::NONE);
        let ee = b.add_place("ee".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        b.entry_start = Some(es);
        b.entry_end = Some(ee);

        // t1 clamps r: 1 + 1 -> 1.
        let t1 = b.add_transition("t1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(es, t1, 1);
        b.add_output(t1, p1, 1);
        b.add_output(t1, r, 1);

        // t2 consumes r -> 0.
        let t2 = b.add_transition("t2".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p1, t2, 1);
        b.add_input(r, t2, 1);
        b.add_output(t2, p2, 1);

        // t3 deadlocks because r == 0.
        let t3 = b.add_transition("t3".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p2, t3, 1);
        b.add_input(r, t3, 1);
        b.add_output(t3, ee, 1);
        b.add_output(t3, r, 1);

        let net = b.build();
        let verdict = analyze_deadlock_structurally(&net, &db);
        assert!(
            !matches!(verdict, SymbolicDeadlockVerdict::ProvenDeadlockFree { .. }),
            "deadlocking net with capacity clamping must NOT be proven deadlock-free, got {verdict:?}"
        );
    }

    #[test]
    fn siphon_trap_rejects_unsound_restart_proof_on_early_return_deadlock() {
        // 6-place counterexample where `t_branch1` spawns `w1` and early-returns to `ee`
        // without joining, causing a 1-step global deadlock at `{ee=1, w1_s=1}` because
        // `w1` needs `m_wait` (or `gate`) to progress, yet `w1_e` has an outgoing `t_join`
        // on the other branch so `restart_transition` only consumes `ee` and stays enabled
        // in `N*`, making every minimal siphon in `N*` contain a marked trap.
        let db = DiagnosticDb::new();
        let mut b = NetBuilder::new();
        let u0 = ExecUnitId(0);
        let u1 = ExecUnitId(1);
        let r0 = ResourceId(0);

        let es = b.add_place("es".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
        let ee = b.add_place("ee".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let m_wait = b.add_place("m_wait".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let w1_s = b.add_place("w1_s".into(), PlaceRoleKind::FuncStart(u1), 0, Some(1), SourceAnchorId::NONE);
        let w1_e = b.add_place("w1_e".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);
        let gate = b.add_place("gate".into(), PlaceRoleKind::ResourcePool(r0), 0, Some(1), SourceAnchorId::NONE);
        b.entry_start = Some(es);
        b.entry_end = Some(ee);

        // Early-return branch: leaves `ee=1, w1_s=1, gate=0` -> immediate 1-step global deadlock!
        let t_branch1 = b.add_transition("t_branch1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(es, t_branch1, 1);
        b.add_output(t_branch1, ee, 1);
        b.add_output(t_branch1, w1_s, 1);

        // Normal fork-join branch: produces `m_wait`, `w1_s`, and `gate` so `w1` can finish and join.
        let t_branch2 = b.add_transition("t_branch2".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(es, t_branch2, 1);
        b.add_output(t_branch2, m_wait, 1);
        b.add_output(t_branch2, w1_s, 1);
        b.add_output(t_branch2, gate, 1);

        let t_w1 = b.add_transition("t_w1".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(w1_s, t_w1, 1);
        b.add_input(gate, t_w1, 1);
        b.add_output(t_w1, w1_e, 1);

        let t_join = b.add_transition("t_join".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(m_wait, t_join, 1);
        b.add_input(w1_e, t_join, 1);
        b.add_output(t_join, ee, 1);

        let net = b.build();

        // Confirm the net genuinely reaches a 1-step global deadlock.
        let graph = pn_engine::explore(&net, &pn_engine::ExploreConfig::default(), &[]);
        assert!(
            !graph.deadlock_states.is_empty(),
            "6-place counterexample must exhibit a genuine reachable global deadlock"
        );

        let verdict = analyze_deadlock_structurally(&net, &db);
        assert!(
            !matches!(verdict, SymbolicDeadlockVerdict::ProvenDeadlockFree { .. }),
            "1-step deadlocking net masked by restart_transition MUST NOT be certified ProvenDeadlockFree, got {verdict:?}"
        );
    }
}
