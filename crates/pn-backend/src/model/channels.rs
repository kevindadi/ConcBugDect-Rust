//! Modeling plugin for message-passing channels (`std::sync::mpsc`, `tokio::sync::mpsc`,
//! and `tokio::sync::oneshot`).
//!
//! # Key Invariants
//! - **Type-paired unification boundary**: Channel endpoints are grouped by `pair_key`
//!   (`(channel_family, elem_ty)`) independently of PTA `AllocId` unification.
//! - **Order-independent kind specificity**: Within each `pair_key`, the most specific
//!   [`ChannelKind`] across all endpoints is selected (`TokioOneshot` > zero-capacity
//!   rendezvous `StdSyncChannel { bound: 0 }` > bounded `StdSyncChannel`/`TokioMpsc` >
//!   unbounded `StdMpsc`/`TokioMpsc { bound: None }`) so a `Receiver<T>` in a helper
//!   appearing earlier in `prog.funcs` never overrides a `SyncSender<T>`'s bound.
//! - **Backpressure, rendezvous, close, and EOF**: Bounded channels use `items_ready` +
//!   `slots_free`; zero-capacity channels perform an explicit `items_ready`/`rendezvous_ack`
//!   handshake; receiver drops set idempotent `closed_flag` (unblocking waiting senders);
//!   and receiver EOF guards on dual `Inhibitor(1)` over `items_ready` and `live_senders`.

use crate::ir::{
    AliasKey, ChannelEndpoint, ChannelKind, CirProgram, CirTerminator, DiagnosticDb, NetArcKind,
    NetBuilder, PlaceId, PlaceRoleKind, PrimitiveLocalTag, ResourceKind, SemanticAction,
};
use rustc_hash::FxHashMap;

use crate::model::plugin::{ChannelPlaces, LowerOptions, LoweringCtx, PrimitiveModel, ResourceTable};

pub struct ChannelModel;

/// Priority key selecting the most specific [`ChannelKind`] among endpoints sharing a `pair_key`:
/// `TokioOneshot` > zero-cap rendezvous `StdSyncChannel { bound: 0 }` > bounded `StdSyncChannel` /
/// `TokioMpsc { bound: Some(b) }` > unbounded `StdMpsc` / `TokioMpsc { bound: None }`.
fn channel_kind_priority(kind: ChannelKind) -> (u8, u16) {
    match kind {
        ChannelKind::TokioOneshot => (4, 0),
        ChannelKind::StdSyncChannel { bound: 0 } => (3, 0),
        ChannelKind::StdSyncChannel { bound } => (2, bound),
        ChannelKind::TokioMpsc { bound: Some(b) } => (2, b),
        ChannelKind::StdMpsc | ChannelKind::TokioMpsc { bound: None } => (1, 0),
    }
}

impl PrimitiveModel for ChannelModel {
    fn name(&self) -> &'static str {
        "channels"
    }

    fn register_resources(
        &self,
        prog: &CirProgram,
        db: &mut DiagnosticDb,
        net: &mut NetBuilder,
        res: &mut ResourceTable,
        opts: &LowerOptions,
    ) {
        let mut by_pair: FxHashMap<crate::ir::Spur, Vec<(AliasKey, ChannelKind, ChannelEndpoint, Option<crate::ir::Spur>, crate::ir::SourceAnchorId)>> =
            FxHashMap::default();

        for func in &prog.funcs {
            for local in &func.locals {
                if let Some(PrimitiveLocalTag::ChannelEndpoint {
                    channel_kind,
                    endpoint,
                    pair_key,
                }) = &local.tag
                {
                    by_pair.entry(*pair_key).or_default().push((
                        AliasKey::new(func.id, local.idx),
                        *channel_kind,
                        *endpoint,
                        local.var_name,
                        local.anchor,
                    ));
                }
            }
        }

        let mut pairs: Vec<_> = by_pair.into_iter().collect();
        pairs.sort_by_key(|(pair_key, _)| *pair_key);

        for (idx, (pair_key, endpoints)) in pairs.into_iter().enumerate() {
            let has_sender = endpoints
                .iter()
                .any(|e| e.2 == ChannelEndpoint::Sender);
            let has_receiver = endpoints
                .iter()
                .any(|e| e.2 == ChannelEndpoint::Receiver);
            if !has_sender && !has_receiver {
                continue;
            }
            let selected_kind = endpoints
                .iter()
                .map(|e| e.1)
                .max_by_key(|&k| channel_kind_priority(k))
                .unwrap_or(endpoints[0].1);
            let first_sym = endpoints.iter().find_map(|e| e.3);
            let first_anchor = endpoints[0].4;
            let (res_kind, bound_opt, is_rendezvous, cap) = match selected_kind {
                ChannelKind::StdSyncChannel { bound: 0 } => {
                    (ResourceKind::ChannelBounded { cap: 0 }, None, true, 16)
                }
                ChannelKind::StdSyncChannel { bound } => {
                    let cap = bound.max(1);
                    (ResourceKind::ChannelBounded { cap }, Some(cap), false, cap)
                }
                ChannelKind::TokioMpsc { bound: Some(b) } => {
                    let cap = b.max(1);
                    (ResourceKind::ChannelBounded { cap }, Some(cap), false, cap)
                }
                ChannelKind::TokioOneshot => (ResourceKind::Oneshot, Some(1), false, 1),
                ChannelKind::StdMpsc | ChannelKind::TokioMpsc { bound: None } => (
                    ResourceKind::ChannelUnbounded,
                    None,
                    false,
                    opts.default_channel_capacity,
                ),
            };

            let name = format!("Channel_{idx}");
            let res_id = db.add_resource(name.clone(), first_sym, res_kind, first_anchor, 0, cap);
            let items_ready = net.add_place(
                format!("{name}_items"),
                PlaceRoleKind::ResourcePool(res_id),
                0,
                Some(cap),
                first_anchor,
            );
            let slots_free = bound_opt.map(|b| {
                net.add_place(
                    format!("{name}_slots"),
                    PlaceRoleKind::ChannelSlotsFree(res_id),
                    b,
                    Some(b),
                    first_anchor,
                )
            });
            let rendezvous_ack = is_rendezvous.then(|| {
                net.add_place(
                    format!("{name}_recv_ack"),
                    PlaceRoleKind::ChannelSlotsFree(res_id),
                    0,
                    Some(cap),
                    first_anchor,
                )
            });
            let closed_flag = net.add_place(
                format!("{name}_closed"),
                PlaceRoleKind::ChannelClosed(res_id),
                0,
                Some(1),
                first_anchor,
            );
            let live_senders = net.add_place(
                format!("{name}_live_senders"),
                PlaceRoleKind::ChannelLiveSenders(res_id),
                1,
                Some(32),
                first_anchor,
            );
            let places = ChannelPlaces {
                resource: res_id,
                items_ready,
                slots_free,
                rendezvous_ack,
                closed_flag,
                live_senders,
            };
            res.channel_by_pair.insert(pair_key, places.clone());
            for (ak, _, _, _, _) in endpoints {
                res.channel_lookup.insert(ak, places.clone(), &prog.pts);
            }
        }
    }

    fn lower_term(
        &self,
        ctx: &mut LoweringCtx<'_>,
        bb: u32,
        bb_last: PlaceId,
        term: &CirTerminator,
    ) -> bool {
        let fn_name = ctx.func_label().to_string();
        match term {
            CirTerminator::ChannelSend {
                chan_key,
                pair_key,
                target,
                anchor,
            } => {
                let candidates = resolve_channels(ctx, chan_key, *pair_key);
                if candidates.is_empty() {
                    return false;
                }
                let multi = candidates.len() > 1;
                for (ci, ch) in candidates.into_iter().enumerate() {
                    let suffix = if multi {
                        format!("_c{ci}")
                    } else {
                        String::new()
                    };
                    if let Some(ack_p) = ch.rendezvous_ack {
                        // Zero-capacity rendezvous channel: sender posts its item
                        // and blocks until a matching receiver performs the handshake
                        // and returns an ack token (or the receiver closes/drops).
                        let (enter_t, wait_p, done_t) = ctx.add_wait_ret_subnet(
                            &format!("{fn_name}_bb{bb}_send{suffix}"),
                            bb_last,
                            SemanticAction::AcquireTry {
                                unit: ctx.unit,
                                res: ch.resource,
                                is_write: true,
                            },
                            SemanticAction::ChannelSend {
                                unit: ctx.unit,
                                res: ch.resource,
                            },
                            *anchor,
                            None,
                            Some(ch.resource),
                        );
                        ctx.net.add_output(enter_t, ch.items_ready, 1);
                        ctx.net.add_input(ack_p, done_t, 1);
                        ctx.connect_to_target(done_t, *target);

                        let closed_t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_send{suffix}_closed"),
                            Some(ctx.unit),
                            SemanticAction::ChannelSend {
                                unit: ctx.unit,
                                res: ch.resource,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(wait_p, closed_t, 1);
                        ctx.net.add_arc(ch.closed_flag, closed_t, NetArcKind::Read(1));
                        ctx.net.add_input(ch.items_ready, closed_t, 1);
                        ctx.connect_to_target(closed_t, *target);
                    } else if let Some(slots) = ch.slots_free {
                        let (_, wait_p, enter_t) = ctx.add_wait_ret_subnet(
                            &format!("{fn_name}_bb{bb}_send{suffix}"),
                            bb_last,
                            SemanticAction::AcquireTry {
                                unit: ctx.unit,
                                res: ch.resource,
                                is_write: true,
                            },
                            SemanticAction::ChannelSend {
                                unit: ctx.unit,
                                res: ch.resource,
                            },
                            *anchor,
                            None,
                            Some(ch.resource),
                        );
                        ctx.net.add_input(slots, enter_t, 1);
                        ctx.net.add_output(enter_t, ch.items_ready, 1);
                        ctx.connect_to_target(enter_t, *target);

                        // In Rust, closing/dropping the receiver unblocks a waiting bounded sender
                        // immediately with `Err(SendError)` instead of deadlocking.
                        let closed_t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_send{suffix}_closed"),
                            Some(ctx.unit),
                            SemanticAction::ChannelSend {
                                unit: ctx.unit,
                                res: ch.resource,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(wait_p, closed_t, 1);
                        ctx.net.add_arc(ch.closed_flag, closed_t, NetArcKind::Read(1));
                        ctx.connect_to_target(closed_t, *target);
                    } else {
                        let t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_send{suffix}"),
                            Some(ctx.unit),
                            SemanticAction::ChannelSend {
                                unit: ctx.unit,
                                res: ch.resource,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t, 1);
                        ctx.net.add_output(t, ch.items_ready, 1);
                        ctx.connect_to_target(t, *target);
                    }
                }
                true
            }
            CirTerminator::ChannelRecv {
                chan_key,
                pair_key,
                target,
                eof_target,
                anchor,
            } => {
                let candidates = resolve_channels(ctx, chan_key, *pair_key);
                if candidates.is_empty() {
                    return false;
                }
                let multi = candidates.len() > 1;
                for (ci, ch) in candidates.into_iter().enumerate() {
                    let suffix = if multi {
                        format!("_c{ci}")
                    } else {
                        String::new()
                    };
                    let (_, wait_p, wake_t) = ctx.add_wait_ret_subnet(
                        &format!("{fn_name}_bb{bb}_recv{suffix}"),
                        bb_last,
                        SemanticAction::WaitPark {
                            unit: ctx.unit,
                            res: ch.resource,
                        },
                        SemanticAction::ChannelRecv {
                            unit: ctx.unit,
                            res: ch.resource,
                        },
                        *anchor,
                        Some(ch.resource),
                        None,
                    );
                    ctx.net.add_input(ch.items_ready, wake_t, 1);
                    if let Some(ack_p) = ch.rendezvous_ack {
                        ctx.net.add_output(wake_t, ack_p, 1);
                    } else if let Some(slots) = ch.slots_free {
                        ctx.net.add_output(wake_t, slots, 1);
                    }
                    ctx.connect_to_target(wake_t, *target);

                    if let Some(eof_bb) = *eof_target {
                        if let Some(eof_dst) = ctx.bb_start_of(eof_bb) {
                            let eof_t = ctx.net.add_transition(
                                format!("{fn_name}_bb{bb}_recv{suffix}_eof"),
                                Some(ctx.unit),
                                SemanticAction::NoopControl,
                                *anchor,
                            );
                            ctx.net.add_input(wait_p, eof_t, 1);
                            ctx.net.add_arc(ch.items_ready, eof_t, NetArcKind::Inhibitor(1));
                            ctx.net.add_arc(ch.live_senders, eof_t, NetArcKind::Inhibitor(1));
                            ctx.net.add_output(eof_t, eof_dst, 1);
                        }
                    }
                }
                true
            }
            CirTerminator::ChannelClose {
                chan_key,
                pair_key,
                is_receiver,
                target,
                anchor,
            } => {
                let candidates = resolve_channels(ctx, chan_key, *pair_key);
                if candidates.is_empty() {
                    return false;
                }
                let multi = candidates.len() > 1;
                for (ci, ch) in candidates.into_iter().enumerate() {
                    let suffix = if multi {
                        format!("_c{ci}")
                    } else {
                        String::new()
                    };
                    if *is_receiver {
                        let t_set = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_chan_rx_close{suffix}"),
                            Some(ctx.unit),
                            SemanticAction::ChannelClose {
                                unit: ctx.unit,
                                res: ch.resource,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t_set, 1);
                        ctx.net.add_arc(ch.closed_flag, t_set, NetArcKind::Inhibitor(1));
                        ctx.net.add_output(t_set, ch.closed_flag, 1);
                        ctx.connect_to_target(t_set, *target);

                        let t_already = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_chan_rx_close_noop{suffix}"),
                            Some(ctx.unit),
                            SemanticAction::NoopControl,
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t_already, 1);
                        ctx.net.add_arc(ch.closed_flag, t_already, NetArcKind::Read(1));
                        ctx.connect_to_target(t_already, *target);
                    } else {
                        let t_dec = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_chan_close{suffix}"),
                            Some(ctx.unit),
                            SemanticAction::ChannelClose {
                                unit: ctx.unit,
                                res: ch.resource,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t_dec, 1);
                        ctx.net.add_input(ch.live_senders, t_dec, 1);
                        ctx.connect_to_target(t_dec, *target);

                        let t_zero = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_chan_close_noop{suffix}"),
                            Some(ctx.unit),
                            SemanticAction::NoopControl,
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t_zero, 1);
                        ctx.net.add_arc(ch.live_senders, t_zero, NetArcKind::Inhibitor(1));
                        ctx.connect_to_target(t_zero, *target);
                    }
                }
                true
            }
            CirTerminator::ChannelClone {
                chan_key,
                pair_key,
                target,
                anchor,
            } => {
                let candidates = resolve_channels(ctx, chan_key, *pair_key);
                if candidates.is_empty() {
                    return false;
                }
                let multi = candidates.len() > 1;
                for (ci, ch) in candidates.into_iter().enumerate() {
                    let suffix = if multi {
                        format!("_c{ci}")
                    } else {
                        String::new()
                    };
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_chan_clone{suffix}"),
                        Some(ctx.unit),
                        SemanticAction::ChannelClone {
                            unit: ctx.unit,
                            res: ch.resource,
                        },
                        *anchor,
                    );
                    ctx.net.add_input(bb_last, t, 1);
                    ctx.net.add_output(t, ch.live_senders, 1);
                    ctx.connect_to_target(t, *target);
                }
                true
            }
            _ => false,
        }
    }
}

fn resolve_channels(
    ctx: &LoweringCtx<'_>,
    chan_key: &AliasKey,
    pair_key: Option<crate::ir::Spur>,
) -> Vec<ChannelPlaces> {
    if let Some(pk) = pair_key {
        if let Some(ch) = ctx.res.channel_by_pair.get(&pk) {
            return vec![ch.clone()];
        }
    }
    let mut seen_res = rustc_hash::FxHashSet::default();
    let mut out = Vec::new();
    for ch in ctx
        .res
        .channel_lookup
        .find_matches(chan_key, &ctx.prog.pts)
    {
        if seen_res.insert(ch.resource) {
            out.push(ch);
            if out.len() >= 8 {
                break;
            }
        }
    }
    out
}
