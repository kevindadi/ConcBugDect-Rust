# Roadmap Track A: Pure Untimed P/T Net MIR Translation Soundness

> **Core Design Principle**: An untimed Place/Transition (P/T) net models execution speeds and scheduler delays as unconstrained non-deterministic interleavings (`[0, +∞)`), which is naturally a **sound over-approximation** for safety concurrency bugs—**provided every concurrency-relevant MIR construct is faithfully translated into the net**.
>
> This roadmap closes the remaining **under-approximation (False Negative / Unsoundness)** gaps in `MIR → MirCir → CompiledNet` without introducing any timed upper-bound assumptions.

## Capability Checklist (Auto-Checked via CI Probes)

> Items below carry machine-verifiable probes (`<!-- probe: ... -->`) evaluated automatically by [`scripts/sync_roadmap_checklist.py`](../scripts/sync_roadmap_checklist.py) and [`.github/workflows/roadmap-auto-check.yml`](../.github/workflows/roadmap-auto-check.yml) whenever implementation commits land on `roadmap/**` or `main`.

- [x] **[S-001] Write-Preferring `RwLock` Sandwich Deadlock（写者优先 `RwLock` 读-写-读夹心死锁建模）** <!-- probe: id=S-001; all=symbol:crates/pn-ir/src/net.rs:WriterWaiting,test:crates/pn-model/src/lib.rs:rwlock_writer_preference_sandwich_deadlock -->
- [x] **[S-002] Custom `Drop::drop` Glue Inlining & Unwind Cleanup Net（自定义 `Drop::drop` 胶水内联与 Panic 栈展开入网）** <!-- probe: id=S-002; all=symbol:crates/pn-ir/src/cir.rs:DropGlueCall,test:crates/pn-model/src/lib.rs:custom_drop_glue_lock_deadlock -->
- [x] **[S-003] PTA-Driven Indirect Call & Escaped Closure Expansion（基于 PTA 指向集的动态分发/函数指针/逃逸闭包过近似展开）** <!-- probe: id=S-003; all=symbol:src/frontend/callgraph.rs:resolve_indirect_callees_via_pta,test:crates/pn-model/src/lib.rs:indirect_call_fanout_preserves_deadlock -->
- [x] **[S-004] Bounded-Resource CFG Back-Edge Retention（有界资源循环回边与多轮迭代的 Sound 保留）** <!-- probe: id=S-004; all=symbol:src/config.rs:CycleRetentionPolicy,test:crates/pn-model/src/lib.rs:loop_backedge_detects_second_iteration_channel_deadlock -->
- [x] **[S-005] Weak Memory (`Relaxed` / `Release-Acquire`) Store-Buffer Over-Approximation（弱内存序有界写缓冲过近似补齐）** <!-- probe: id=S-005; all=symbol:crates/pn-ir/src/net.rs:StoreBuffer,test:crates/pn-check/src/trace_automata.rs:weak_memory_relaxed_mp_detects_unsynchronized_race -->

---

## Technical Schemes

### `[S-001]` Write-Preferring `RwLock` Sandwich Deadlock

- **Current Soundness Gap**: `sync_locks.rs` and `tokio_async.rs` model `RwLock` solely as a counting pool of capacity `C = 10` (`read` consumes `1`, `write` consumes `10`). However, both `parking_lot::RwLock` and `tokio::sync::RwLock` enforce **write-preferring / fair queueing**: once a writer `T2` contends on an `RwLock` held in read mode by `T1`, subsequent reader `T3` (or recursive read by `T1`) is blocked behind `T2`. If `T1` awaits `T3`, a real **Read–Write–Read sandwich deadlock** occurs, whereas the plain counting pool lets `T3` take one of the remaining `9` tokens and misses the bug.
- **Pure P/T Net Encoding**:
  1. Add `PlaceRoleKind::WriterWaiting(ResourceId)` (`is_resource() == true`, `initial = 0`, `capacity = Some(16)`) in `crates/pn-ir/src/net.rs`.
  2. **Writer Acquire**: `try_t` (`AcquireTry { is_write: true }`) outputs `+1` to `WriterWaiting(res)` and enters `ContendWait`; `enter_t` (`AcquireEnter { is_write: true }`) consumes `-1` from `WriterWaiting(res)` and `-C` from `ResourcePool(res)`.
  3. **Reader Acquire**: `enter_t` (`AcquireEnter { is_write: false }`) consumes `-1` from `ResourcePool(res)` AND carries `NetArcKind::Inhibitor(1)` from `WriterWaiting(res)` so no new reader enters while a writer is queued.
  4. **`select!` Cancellation**: Register contending async writer branches in `ParkedWaiterMeta` so `finalize_select_cancellations` decrements `WriterWaiting(res)` if a queued writer branch is cancelled.

```mermaid
flowchart LR
    W_BB["Writer bb_last"] --> W_TRY["w_try_t (AcquireTry)"]
    W_TRY -->|"+1"| WW(("WriterWaiting"))
    W_TRY --> W_WAIT["ContendWait"]
    W_WAIT --> W_ENT["w_enter_t (AcquireEnter)"]
    WW -->|"-1"| W_ENT
    POOL(("ResourcePool = 10")) -->|"-10"| W_ENT

    R_WAIT["Reader ContendWait"] --> R_ENT["r_enter_t (AcquireEnter)"]
    POOL -->|"-1"| R_ENT
    WW -. "Inhibitor(<1)" .-> R_ENT
```

---

### `[S-002]` Custom `Drop::drop` Glue Inlining & Unwind Cleanup Net

- **Current Soundness Gap**: When a user struct `Foo` implements `Drop` and acquires a `Mutex`/`RwLock` or sends on a bounded channel inside `Drop::drop`, `TerminatorKind::Drop` currently lowers to `CirTerminator::Drop` (`NoopControl`), and `block.is_cleanup` blocks are omitted by default (`model_unwind_cleanup = false`). Holding Lock `A` when `Foo` goes out of scope (or during panic unwinding) and acquiring Lock `B` (or Lock `A` again) inside `Foo::drop` causes real deadlocks that are invisible today.
- **Pure P/T Net Encoding**:
  1. In `src/frontend/callgraph.rs`, resolve `Instance::resolve_drop_in_place(tcx, ty)` on `TerminatorKind::Drop` targets and include non-trivial drop glue in `CallGraph` reachability.
  2. Mark functions/drop-glues that transitively reach concurrency primitives (`reaches_concurrency: FxHashSet<DefId>`).
  3. Add `CirTerminator::DropGlueCall { callee_func: u32, local: u32, is_cleanup: bool, target: Option<u32>, unwind: Option<u32>, anchor: SourceAnchorId }` in `crates/pn-ir/src/cir.rs`, lowered via `add_wait_ret_subnet` (`enter_t -> c_start`, `c_end -> ret_t`).
  4. Retain `is_cleanup` basic blocks specifically in functions that hold active lock guards or concurrency-touching `Drop` locals so unwind-induced lock cycles and poison/double-lock paths are soundly explored without bloating pure functions.

---

### `[S-003]` PTA-Driven Indirect Call & Escaped Closure Expansion

- **Current Soundness Gap**: Trait object calls (`&dyn Fn()`, async service traits), function pointers, and closures loaded from struct fields have no static `const_fn_def()`, falling through to `opaque_call` (`NoopControl`). Furthermore, `plugin.rs` currently lowers only `callee_funcs.first()` on `CirTerminator::Call`.
- **Pure P/T Net Encoding**:
  1. Extend `src/memory/pta/` `AllocSite` tracking for `FnDef` / `Closure` allocations and expose `resolve_indirect_callees_via_pta(callsite_operand) -> Vec<DefId>` in `src/frontend/callgraph.rs`.
  2. Populate `CirTerminator::Call { callee_funcs, .. }` with all PTA-resolved target `func_id`s (emitting an `ApproximationWarning` only if the points-to set contains `Unknown`).
  3. Update `lower_default_terminator` in `crates/pn-model/src/plugin.rs` so `CirTerminator::Call` fans out non-deterministically from `bb_last` to **every** `callee_id` present in `res.func_places` (`bb_last -> call_i_enter -> c_start_i .. c_end_i -> call_i_ret -> target_bb`), preserving sound over-approximation across all possible dynamic targets.

---

### `[S-004]` Bounded-Resource CFG Back-Edge Retention

- **Current Soundness Gap**: `PnConfig::break_cfg_cycles` (default `true`) strips all MIR loop back-edges, exploring at most one iteration per loop. Any deadlock or channel saturation that requires $\ge 2$ iterations—such as pushing `k + 1` messages in a loop into a bounded `mpsc::channel(k)` before consuming, or state-dependent lock acquisition on iteration 2—is missed.
- **Pure P/T Net Encoding**:
  1. Introduce `CycleRetentionPolicy { BreakAll, ResourceTouching, KeepAll }` in `src/config.rs` (default `ResourceTouching`).
  2. Compute natural loops over MIR basic blocks in `src/frontend/mir_to_cir.rs`; keep back-edges for loops whose blocks contain or transitively call resource-mutating operations (`ChannelSend`, `ChannelRecv`, `LockAcquire`, `SemaphoreAcquire`, `TokioNotifySignal`, `Spawn`), while still breaking pure CPU/spin loops that carry no Petri resource effect.
  3. Because every `ResourcePool` / `ChannelSlotsFree` / `Control` place in `CompiledNet` is bounded (`capacity: Some(cap)`), retaining back-edges preserves a strictly finite state space while `pn-engine` POR and net reduction keep state counts tractable.

---

### `[S-005]` Weak Memory (`Relaxed` / `Release-Acquire`) Store-Buffer Over-Approximation

- **Current Soundness Gap**: Direct P/T transition interleaving explores Sequential Consistency (SC). Under Rust/C11 weak memory, `Ordering::Relaxed` stores may remain buffered locally while subsequent loads execute, allowing **Message-Passing (MP)** violations (e.g., publishing a flag with `Relaxed` to guard non-atomic `SharedMemAccess` data) and **Store-Buffering (SB)** outcomes unreachable under SC. Thus an SC-only net is an under-approximation of real hardware behavior.
- **Pure P/T Net Encoding**:
  1. Add 1-safe `PlaceRoleKind::StoreBuffer { unit: ExecUnitId, res: ResourceId }` in `crates/pn-ir/src/net.rs`.
  2. In `crates/pn-model/src/atomics.rs`, lower `AtomicStore(Relaxed)` to place a pending write token into `StoreBuffer { unit, res }` without forcing global visibility; add an autonomous flush transition (`StoreBuffer -> GlobalVis`) that can fire either immediately or **after** subsequent `Relaxed`/non-atomic operations of `unit`.
  3. Wire `Release` / `AcqRel` / `SeqCst` transitions with `Inhibitor(1)` on `StoreBuffer` (requiring pending buffered stores of `unit` to flush before release completes), so proper `Release`–`Acquire` pairs forbid stale visibility while `Relaxed` misuse exposes concurrent unsynchronized `SharedMemAccess` to `DataRace` (`PN010`) and `AtomicityViolation` (`PN020`) in `crates/pn-check/src/trace_automata.rs`.
