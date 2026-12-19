use std::collections::HashSet;

use pn_ir::{
    CirTraceTag, CompiledNet, NetArc, NetArcKind, PlaceId, PlaceMeta, PlaceRoleKind, TransId,
    TransMeta,
};
use rustc_hash::{FxHashMap, FxHashSet};

/// Places and transitions that must NOT be eliminated during Petri-net reduction
/// because active detectors or temporal-logic formulas observe them.
#[derive(Debug, Clone, Default)]
pub struct VisibleSet {
    pub protected_places: FxHashSet<PlaceId>,
    pub protected_transitions: FxHashSet<TransId>,
}

impl VisibleSet {
    pub fn from_net(
        net: &CompiledNet,
        extra_places: &[PlaceId],
        extra_trans: &[TransId],
    ) -> Self {
        let mut protected_places = FxHashSet::default();
        let mut protected_transitions = FxHashSet::default();

        for p in &net.places {
            if p.initial > 0
                || p.role.is_resource()
                || p.role.is_terminal()
                || matches!(
                    p.role,
                    PlaceRoleKind::FuncStart(_)
                        | PlaceRoleKind::ContendWait { .. }
                        | PlaceRoleKind::ParkWait { .. }
                )
            {
                protected_places.insert(p.id);
            }
        }
        for &p in extra_places {
            protected_places.insert(p);
        }

        for t in &net.transitions {
            if t.action.is_observable() {
                protected_transitions.insert(t.id);
            }
            for arc in net.arcs_of_trans(t.id) {
                if matches!(
                    arc.kind,
                    NetArcKind::Read(_)
                        | NetArcKind::Inhibitor(_)
                        | NetArcKind::Reset
                        | NetArcKind::BroadcastTo(_)
                ) {
                    protected_places.insert(arc.place);
                    protected_transitions.insert(t.id);
                }
                if let NetArcKind::BroadcastTo(target) = arc.kind {
                    protected_places.insert(target);
                }
            }
        }
        for &t in extra_trans {
            protected_transitions.insert(t);
        }

        Self {
            protected_places,
            protected_transitions,
        }
    }
}

#[derive(Debug, Clone)]
pub struct ReductionStages {
    pub after_loop: CompiledNet,
    pub after_sequence: CompiledNet,
    pub after_intermediate: CompiledNet,
}

#[derive(Debug, Clone)]
pub struct ReductionResult {
    pub net: CompiledNet,
    pub stages: Option<ReductionStages>,
    pub removed_places: usize,
    pub removed_transitions: usize,
}

pub struct PropertyPreservingReducer;

impl PropertyPreservingReducer {
    pub fn reduce(
        net: &CompiledNet,
        visible: &VisibleSet,
        capture_stages: bool,
    ) -> ReductionResult {
        let orig_p = net.places.len();
        let orig_t = net.transitions.len();

        let (net1, vis1) = Self::remove_pure_self_loops(net, visible);
        let (net2, vis2) = Self::fuse_linear_sequences(&net1, &vis1);
        let (net3, _vis3) = Self::eliminate_intermediate_and_dups(&net2, &vis2);

        let stages = capture_stages.then(|| ReductionStages {
            after_loop: net1,
            after_sequence: net2,
            after_intermediate: net3.clone(),
        });

        ReductionResult {
            removed_places: orig_p.saturating_sub(net3.places.len()),
            removed_transitions: orig_t.saturating_sub(net3.transitions.len()),
            net: net3,
            stages,
        }
    }

    fn remove_pure_self_loops(net: &CompiledNet, vis: &VisibleSet) -> (CompiledNet, VisibleSet) {
        let mut drop_trans = FxHashSet::default();
        for t in &net.transitions {
            if vis.protected_transitions.contains(&t.id)
                || t.action.is_observable()
                || !t.cir_trace_tags.is_empty()
            {
                continue;
            }
            let arcs: Vec<&NetArc> = net.arcs_of_trans(t.id).collect();
            if arcs.is_empty() {
                drop_trans.insert(t.id);
                continue;
            }
            let mut ins: Vec<(PlaceId, u16)> = Vec::new();
            let mut outs: Vec<(PlaceId, u16)> = Vec::new();
            let mut has_special = false;
            for a in arcs {
                match a.kind {
                    NetArcKind::Input(w) => ins.push((a.place, w)),
                    NetArcKind::Output(w) => outs.push((a.place, w)),
                    _ => {
                        has_special = true;
                        break;
                    }
                }
            }
            if !has_special && !ins.is_empty() {
                ins.sort_by_key(|x| x.0 .0);
                outs.sort_by_key(|x| x.0 .0);
                let has_alt_out = ins.iter().all(|&(p, w_self)| {
                    net.arcs_of_place(p).any(|a| {
                        if a.trans == t.id
                            || drop_trans.contains(&a.trans)
                            || !matches!(
                                a.kind,
                                NetArcKind::Input(_) | NetArcKind::Reset | NetArcKind::BroadcastTo(_)
                            )
                        {
                            return false;
                        }
                        let mut alt_p_req = 0u16;
                        for alt_arc in net.arcs_of_trans(a.trans) {
                            match alt_arc.kind {
                                NetArcKind::Inhibitor(_) => return false,
                                NetArcKind::Input(w) | NetArcKind::Read(w) => {
                                    if alt_arc.place != p {
                                        return false;
                                    }
                                    alt_p_req = alt_p_req.max(w);
                                }
                                NetArcKind::Output(_)
                                | NetArcKind::Reset
                                | NetArcKind::BroadcastTo(_) => {}
                            }
                        }
                        alt_p_req <= w_self
                    })
                });
                if ins == outs && has_alt_out {
                    drop_trans.insert(t.id);
                }
            }
        }
        Self::compact_net(
            net,
            vis,
            &FxHashSet::default(),
            &drop_trans,
            &[],
            &FxHashMap::default(),
        )
    }

    fn fuse_linear_sequences(net: &CompiledNet, vis: &VisibleSet) -> (CompiledNet, VisibleSet) {
        let mut cur_net = net.clone();
        let mut cur_vis = vis.clone();

        for _ in 0..8 {
            let mut drop_places = FxHashSet::default();
            let mut drop_trans = FxHashSet::default();
            let mut extra_arcs: Vec<NetArc> = Vec::new();
            let mut extra_trans_tags: FxHashMap<TransId, Vec<CirTraceTag>> = FxHashMap::default();
            let mut touched_trans = FxHashSet::default();

            for p in &cur_net.places {
                if cur_vis.protected_places.contains(&p.id)
                    || p.initial > 0
                    || p.capacity != Some(1)
                {
                    continue;
                }
                let parcs: Vec<&NetArc> = cur_net.arcs_of_place(p.id).collect();
                if parcs.len() != 2 {
                    continue;
                }
                let (mut t_in_opt, mut t_out_opt) = (None, None);
                for a in parcs {
                    match a.kind {
                        NetArcKind::Output(1) if t_in_opt.is_none() => t_in_opt = Some(a.trans),
                        NetArcKind::Input(1) if t_out_opt.is_none() => t_out_opt = Some(a.trans),
                        _ => {
                            t_in_opt = None;
                            break;
                        }
                    }
                }
                let (Some(t_in), Some(t_out)) = (t_in_opt, t_out_opt) else {
                    continue;
                };
                if t_in == t_out
                    || touched_trans.contains(&t_in)
                    || touched_trans.contains(&t_out)
                {
                    continue;
                }
                if cur_vis.protected_transitions.contains(&t_out)
                    || cur_net.transitions[t_out.index()].action.is_observable()
                {
                    continue;
                }
                if cur_net
                    .arcs_of_trans(t_in)
                    .any(|a| matches!(a.kind, NetArcKind::Reset | NetArcKind::BroadcastTo(_)))
                {
                    continue;
                }
                // `t_out` must only consume `p` (no other inputs/reads/inhibitors/resets)
                // and only produce normal outputs.
                let mut t_out_outputs = Vec::new();
                let mut ok = true;
                for a in cur_net.arcs_of_trans(t_out) {
                    match a.kind {
                        NetArcKind::Input(1) if a.place == p.id => {}
                        NetArcKind::Output(w) => t_out_outputs.push((a.place, w)),
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok || t_out_outputs.is_empty() {
                    continue;
                }
                // Avoid creating direct self-loop on t_in if t_in already consumed one of t_out_outputs?
                // Even if it does, keeping arc on t_in is sound; just fuse `t_in -> t_out_outputs`.
                touched_trans.insert(t_in);
                touched_trans.insert(t_out);
                drop_places.insert(p.id);
                drop_trans.insert(t_out);
                let out_tags = &cur_net.transitions[t_out.index()].cir_trace_tags;
                if !out_tags.is_empty() {
                    extra_trans_tags
                        .entry(t_in)
                        .or_default()
                        .extend_from_slice(out_tags);
                }
                for (dst_p, w) in t_out_outputs {
                    extra_arcs.push(NetArc {
                        place: dst_p,
                        trans: t_in,
                        kind: NetArcKind::Output(w),
                    });
                }
            }

            if drop_places.is_empty() {
                break;
            }
            let (next_net, next_vis) = Self::compact_net(
                &cur_net,
                &cur_vis,
                &drop_places,
                &drop_trans,
                &extra_arcs,
                &extra_trans_tags,
            );
            cur_net = next_net;
            cur_vis = next_vis;
        }
        (cur_net, cur_vis)
    }

    fn eliminate_intermediate_and_dups(
        net: &CompiledNet,
        vis: &VisibleSet,
    ) -> (CompiledNet, VisibleSet) {
        // Deduplicate identical unprotected `NoopControl` transitions with identical arc signatures.
        let mut seen_sigs: HashSet<(Option<pn_ir::ExecUnitId>, Vec<(u32, u8, u16)>)> =
            HashSet::new();
        let mut drop_trans = FxHashSet::default();
        for t in &net.transitions {
            if vis.protected_transitions.contains(&t.id)
                || t.action.is_observable()
                || !t.cir_trace_tags.is_empty()
            {
                continue;
            }
            let mut sig = Vec::new();
            let mut can_dedup = true;
            for a in net.arcs_of_trans(t.id) {
                match a.kind {
                    NetArcKind::Input(w) => sig.push((a.place.0, 0, w)),
                    NetArcKind::Output(w) => sig.push((a.place.0, 1, w)),
                    NetArcKind::Read(w) => sig.push((a.place.0, 2, w)),
                    NetArcKind::Inhibitor(w) => sig.push((a.place.0, 3, w)),
                    NetArcKind::Reset | NetArcKind::BroadcastTo(_) => {
                        can_dedup = false;
                        break;
                    }
                }
            }
            if !can_dedup {
                continue;
            }
            sig.sort_unstable();
            if !seen_sigs.insert((t.unit, sig)) {
                drop_trans.insert(t.id);
            }
        }
        if drop_trans.is_empty() {
            return (net.clone(), vis.clone());
        }
        Self::compact_net(
            net,
            vis,
            &FxHashSet::default(),
            &drop_trans,
            &[],
            &FxHashMap::default(),
        )
    }

    fn compact_net(
        net: &CompiledNet,
        vis: &VisibleSet,
        drop_places: &FxHashSet<PlaceId>,
        drop_trans: &FxHashSet<TransId>,
        extra_arcs: &[NetArc],
        extra_trans_tags: &FxHashMap<TransId, Vec<CirTraceTag>>,
    ) -> (CompiledNet, VisibleSet) {
        let mut p_map: FxHashMap<PlaceId, PlaceId> = FxHashMap::default();
        let mut new_places = Vec::with_capacity(net.places.len());
        for p in &net.places {
            if drop_places.contains(&p.id) {
                continue;
            }
            let new_id = PlaceId(new_places.len() as u32);
            p_map.insert(p.id, new_id);
            let mut pm: PlaceMeta = p.clone();
            pm.id = new_id;
            new_places.push(pm);
        }

        let mut t_map: FxHashMap<TransId, TransId> = FxHashMap::default();
        let mut new_trans = Vec::with_capacity(net.transitions.len());
        for t in &net.transitions {
            if drop_trans.contains(&t.id) {
                continue;
            }
            let new_id = TransId(new_trans.len() as u32);
            t_map.insert(t.id, new_id);
            let mut tm: TransMeta = t.clone();
            tm.id = new_id;
            if let Some(tags) = extra_trans_tags.get(&t.id) {
                tm.cir_trace_tags.extend_from_slice(tags);
            }
            new_trans.push(tm);
        }

        let mut new_arcs: Vec<NetArc> = Vec::with_capacity(net.arcs.len() + extra_arcs.len());
        for arc in net.arcs.iter().chain(extra_arcs.iter()) {
            let Some(&np) = p_map.get(&arc.place) else {
                continue;
            };
            let Some(&nt) = t_map.get(&arc.trans) else {
                continue;
            };
            let mapped_kind = match arc.kind {
                NetArcKind::BroadcastTo(target) => {
                    let Some(&ntgt) = p_map.get(&target) else {
                        continue;
                    };
                    NetArcKind::BroadcastTo(ntgt)
                }
                other => other,
            };
            // Merge parallel Input/Output arcs on same (np, nt).
            if let NetArcKind::Input(w) = mapped_kind {
                if let Some(ex) = new_arcs.iter_mut().find(|a| {
                    a.place == np && a.trans == nt && matches!(a.kind, NetArcKind::Input(_))
                }) {
                    if let NetArcKind::Input(ew) = &mut ex.kind {
                        *ew = ew.saturating_add(w);
                    }
                    continue;
                }
            } else if let NetArcKind::Output(w) = mapped_kind {
                if let Some(ex) = new_arcs.iter_mut().find(|a| {
                    a.place == np && a.trans == nt && matches!(a.kind, NetArcKind::Output(_))
                }) {
                    if let NetArcKind::Output(ew) = &mut ex.kind {
                        *ew = ew.saturating_add(w);
                    }
                    continue;
                }
            }
            new_arcs.push(NetArc {
                place: np,
                trans: nt,
                kind: mapped_kind,
            });
        }

        let mut new_vis = VisibleSet::default();
        for &p in &vis.protected_places {
            if let Some(&np) = p_map.get(&p) {
                new_vis.protected_places.insert(np);
            }
        }
        for &t in &vis.protected_transitions {
            if let Some(&nt) = t_map.get(&t) {
                new_vis.protected_transitions.insert(nt);
            }
        }

        let entry_start = net.entry_start.and_then(|p| p_map.get(&p).copied());
        let entry_end = net.entry_end.and_then(|p| p_map.get(&p).copied());
        let unwind_sink = net.unwind_sink.and_then(|p| p_map.get(&p).copied());

        (
            CompiledNet::from_parts(
                new_places,
                new_trans,
                new_arcs,
                entry_start,
                entry_end,
                unwind_sink,
            ),
            new_vis,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pn_ir::{ExecUnitId, NetBuilder, SemanticAction, SourceAnchorId};

    #[test]
    fn remove_pure_self_loops_preserves_guarded_spin_wait() {
        let mut b = NetBuilder::new();
        let u0 = ExecUnitId(0);
        let p_spin = b.add_place(
            "p_spin".into(),
            PlaceRoleKind::Control(u0),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let p_ready = b.add_place(
            "p_ready".into(),
            PlaceRoleKind::Control(ExecUnitId(1)),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );
        let p_end = b.add_place(
            "p_end".into(),
            PlaceRoleKind::FuncEnd(u0),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );

        let t_spin = b.add_transition(
            "t_spin".into(),
            Some(u0),
            SemanticAction::NoopControl,
            SourceAnchorId::NONE,
        );
        b.add_input(p_spin, t_spin, 1);
        b.add_output(t_spin, p_spin, 1);

        let t_exit = b.add_transition(
            "t_exit".into(),
            Some(u0),
            SemanticAction::NoopControl,
            SourceAnchorId::NONE,
        );
        b.add_input(p_spin, t_exit, 1);
        b.add_input(p_ready, t_exit, 1);
        b.add_output(t_exit, p_end, 1);

        let net = b.build();
        let vis = VisibleSet::from_net(&net, &[], &[]);
        let res = PropertyPreservingReducer::reduce(&net, &vis, false);
        assert!(
            res.net.transitions.iter().any(|t| t.name == "t_spin"),
            "guarded spin-wait self-loop must not be removed when alt exit depends on another place"
        );
    }
}
