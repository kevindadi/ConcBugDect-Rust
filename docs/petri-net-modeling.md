# IR & Petri Net Concurrency Modeling

> Language: **English** | [简体中文](zh-CN/petri-net-modeling.md)

This document describes the compiler-independent IR (`crates/pn-ir`), the Petri net compilation pipeline and plugin system (`crates/pn-model`), and the exact Petri net encodings and capacities for every supported concurrency primitive.

Standalone Mermaid source: [diagrams/petri-templates.mmd](diagrams/petri-templates.mmd)

```mermaid
flowchart LR
    subgraph RWLOCK["Write-Preferring RwLock"]
        RW_W_BB["Writer bb_last"] --> RW_TRY["AcquireTry (w_try_t)"]
        RW_TRY -->|"+1"| WW(("WriterWaiting"))
        RW_TRY --> RW_WAIT["ContendWait (writer)"]
        RW_WAIT --> RW_ENT["AcquireEnter (w_enter_t)"]
        WW -->|"-1"| RW_ENT
        RW_POOL(("ResourcePool (cap=10)")) -->|"-10"| RW_ENT
        RW_R_WAIT["ContendWait (reader)"] --> RW_R_ENT["AcquireEnter (r_enter_t)"]
        RW_POOL -->|"-1"| RW_R_ENT
        WW -. "Inhibitor(1)" .-> RW_R_ENT
    end

    subgraph SELECT["tokio::select! Cancel & PN042"]
        SEL_FORK["select! fork_t"] --> BR_A["Branch A Coroutine"]
        SEL_FORK --> BR_B["Branch B Coroutine"]
        BR_A -->|"side effect"| EFF(("UncommittedEffect"))
        BR_A -->|"acquire/wait"| HG_PW(("HeldGuard / ParkedWaiter"))
        BR_B -->|"win"| WIN["SelectWinCancel (win_t)"]
        WIN -. "Reset & check >0 (PN042)" .-> EFF
        WIN -->|"cleanup chain"| CLEAN["Release HeldGuard / Unpark ParkedWaiter"]
        HG_PW -.-> CLEAN
    end

    subgraph CHAN["Channel & EOF Hang (PN044)"]
        CH_SEND["ChannelSend"] -->|"-1"| CH_FREE(("ChannelSlotsFree"))
        CH_SEND -->|"+1"| CH_ITEMS(("items_ready"))
        CH_CLONE["ChannelClone"] -->|"+1"| CH_LIVE(("ChannelLiveSenders"))
        CH_CLOSE["ChannelClose"] -->|"-1"| CH_LIVE
        CH_ITEMS -->|"-1"| CH_RECV["ChannelRecv (wake)"]
        CH_RECV -->|"+1"| CH_FREE
        CH_PARK["ParkWait (recv)"] --> CH_EOF["EOF None Branch"]
        CH_ITEMS -. "Inhibitor(1)" .-> CH_EOF
        CH_LIVE -. "Inhibitor(1)" .-> CH_EOF
    end
```

---

## 1. `crates/pn-ir` Core Data Model

### 1.1 `CirProgram` Intermediate Representation (`crates/pn-ir/src/cir.rs`)

- **`CirProgram`**: Top-level container holding `crate_name`, `entry_func`, `funcs: Vec<CirFunc>`, `pts: PointsToIndex`, and `embedded_specs` (`#[pn::spec]`).
- **`CirFunc` / `CirBlock` / `CirStmtOp`**: Each function holds `predicates: Vec<CirPredicateDecl>` (supporting eager and `lazy: bool` CEGAR refinement), `CirStmtOp::{SharedMemAccess, PredicateAssign}` (2 variants), and 34 `CirTerminator` variants:
  - Control flow: `Goto`, `Switch`, `Return`, `Unwind`, `Panic`, `Call`, `Drop`, `DropGlueCall`, `Fallthrough`, `Terminal`
  - Locks & sync: `LockAcquire`, `LockRelease`, `SemaphoreAcquire`, `SemaphoreRelease`, `CondvarWait`, `CondvarNotify`, `BarrierWait`, `OnceCall`
  - Channels & atomics: `ChannelSend`, `ChannelRecv`, `ChannelClose`, `ChannelClone`, `AtomicAccess`
  - Threads & Tokio async: `Spawn`, `Join`, `RayonJoin`, `TokioNotifyWait`, `TokioNotifySignal`, `AsyncCombinator`, `CoroutineDrop`, `AsyncTimerWait`, `AsyncTimeout`, `CancelUnsafeOp`, `BlockingSyscall`

### 1.2 `CompiledNet` & `DiagnosticDb` (`crates/pn-ir/src/net.rs`, `db.rs`)

`CompiledNet` is constructed via `NetBuilder` (which merges parallel `Input` or `Output` arcs on the same `(PlaceId, TransId)` using `saturating_add`):

- **`PlaceRoleKind` (17 variants)**:
  - **Active Control / Wait** (non-resource, non-terminal; marked with no enabled transitions ⇒ deadlock): `FuncStart(u)`, `Control(u)`, `ContendWait { unit, res }`, `ParkWait { unit, res }`.
  - **Terminal (`is_terminal() == true`)**: `FuncEnd(u)`, `UnwindSink`.
  - **Resource / Auxiliary State (`is_resource() == true`)**: `ResourcePool(r)`, `ChannelSlotsFree(r)`, `ChannelClosed(r)`, `ChannelLiveSenders(r)`, `BarrierPhase(r)`, `HeldGuard { unit, res }`, `ParkedWaiter { unit, res }`, `WriterWaiting(r)`, `TimerEpoch(u)`, `PredicateFlag { id, variant }`, `UncommittedEffect { unit, site }`.
- **`NetArcKind` (6 variants)**: `Input(w)`, `Output(w)`, `Read(w)` (non-consuming test `M[p] >= w`), `Inhibitor(w)` (test `M[p] < w`), `Reset` (zeroes place), `BroadcastTo(dst)` (atomic clamped token move, wired for `Condvar::notify_all` and `TokioNotify::notify_waiters`). `TransMeta` also records `cir_trace_tags: Vec<CirTraceTag>` (`PredAssign` / `PredGuard`) propagated through linear fusion so lazy CEGAR detects predicate conflicts along counterexample traces.
- **`SemanticAction`**: Every variant except `NoopControl` has `is_observable() == true`, protecting it from net reduction and POR invisibility.
- **`ResourceDecl` & `ExecUnitKind` (`db.rs`)**: 14 `ResourceKind` variants (carrying `is_summary_resource: bool`) and 5 `ExecUnitKind` variants (`pn-model` currently emits `MainThread`, `OsThread`, and `AsyncTask`).

---

## 2. `crates/pn-model` Compilation Pipeline & Plugins

### 2.1 Canonical `AllocId` Resource Plan & `InvertedAliasLookup` (`crates/pn-model/src/alias_unifier.rs`)

- `resolve_alloc_resources` replaces transitive Union-Find over PTA pointees with non-transitive canonical `AllocId`-based resource allocation (`AllocResourcePlan`), so conditional may-alias bridge keys (`if c { &m1 } else { &m2 }`) never transitively collapse independent resources regardless of key count:
  1. **Twin collapsing & inclusion-maximal (Sperner) owner-set subsumption**: `AllocId`s with identical owner sets collapse into one canonical resource, and any `AllocId` whose owner set is a strict subset of another `AllocId`'s owner set (e.g., function-local stack-wrapper `Var` slots whose derefs all target the shared `Arc` heap) is subsumed. Incomparable bridge targets `{k_a, k_br}` and `{k_b, k_br}` remain strictly separate, with multi-target keys (`candidate_resources[idx].len() > 1`) routed through `multi_guard_held` / `multi_permit_held`.
  2. **Per-resource summary precision**: `ResolvedResource::is_summary` is computed strictly from that resource's canonical `alloc_ids` (`pts.is_summary_alloc`), so a bridge key touching one summary lock and one singleton lock never promotes the singleton lock to summary capacity.
  3. **Fallback grouping**: keys without PTA `AllocId` facts group by `(func_id, local)` (rejecting `field`/`array_idx` conflicts), `type_param_groups`, and (when `--alias-unknown-policy conservative`) cross-function unknown merging (emitting `ApproximationWarning::UnknownAliasConservative`).
- `InvertedAliasLookup<V>` stores multi-valued `exact` mappings alongside `by_alloc` (indexed solely by canonical `resolved.alloc_ids`), `by_local`, and `by_tparam` (respecting `array_idx` conflicts) for multi-target `find_matches` queries.

### 2.2 `PrimitiveModel` Plugins & 5-Pass Compilation (`crates/pn-model/src/plugin.rs`)

`ModelRegistry::with_builtins()` evaluates 7 plugins in fixed priority order (first `true` wins):
1. `SyncLockModel` (`sync_locks.rs`)
2. `TokioAsyncModel` (`tokio_async.rs`)
3. `CondvarBarrierOnceModel` (`condvar_sync.rs`)
4. `ChannelModel` (`channels.rs`)
5. `AtomicModel` (`atomics.rs`)
6. `SharedMemModel` (`shared_mem.rs`)
7. `TaskControlModel` (`tasks.rs`)

`compile_cir_to_net` executes in 5 passes (preceded by modular function summarization via `FuncSummaryTable::compute` unless `--no-summaries` is set, classifying eligible non-coroutine helpers into `FuncSummary::Pure`, `FuncSummary::InlineLeaf`, acyclic branching `FuncSummary::InlineGraph`, and reentrant `FuncSummary::OpaqueWrapper` so concurrent call sites inline steps without contending on a shared `FuncStart(1)`):
- **Pass 0–1.5**: Creates global `unwind_sink` plus `ExecUnit`, `FuncStart` (`init = 1` for entry), and `FuncEnd` per non-summarized `CirFunc`; Pass 1.5 transitively computes `can_unwind_funcs` (seeded from `Panic`) and allocates clean `func_unwind_ends` so callers/`join()` do not hang on unwinding callees.
- **Pass 2**: Invokes `register_resources` on each plugin (over all `prog.funcs`) to create resource places and union-find lookups.
- **Pass 2.5**:
  - `prepare_select_cancellable_resources`: traces transitive callees of `tokio::select!` branches and `AsyncTimeout` (`cancellable_funcs`), pre-allocates `HeldGuard` and `ParkedWaiter` places.
  - `prepare_timer_epoch_places`: under `--timer-order`, allocates `TimerEpoch(unit)` places and detects leading timers from `bb0`.
  - `prepare_multi_target_held_places`: pre-allocates `multi_guard_held` and `multi_permit_held` tracker places for multi-target/fallback lock and semaphore acquires/releases across `LockAcquire`, `LockRelease`, `SemaphoreAcquire`, `SemaphoreRelease`, `Drop`, and `finalize_select_cancellations`.
- **Pass 3**: Lowers each non-summarized function: creates 1-safe `PredicateFlag` places for eager and active lazy CEGAR predicates (havocing unknown init via pairwise `from_v -> to_v` transitions, while tagging inactive lazy assignments/guards with `CirTraceTag`), determines `include_cleanup` (`model_unwind_cleanup`, explicit `Panic { unwind: Some(_) }`, calls into `can_unwind_funcs`, or cleanup blocks containing `DropGlueCall`/`LockAcquire`/`LockRelease`), lowers `PredicateAssign` and coalesced per-block `SharedMem` events, lowers terminators (joining normal and unwind exits via `LoweringCtx::merge_normal_and_unwind_end` in `join!`/`ScopedThread`/`RayonJoin`; replacing summarized helpers inline via `lower_inline_summary`/`lower_inline_graph`; lowering `CirSelectBranch::BarrierWait` inside `select!` with `UncommittedEffect` & `ParkedWaiter` cancellation cleanup), and attaches `UncommittedEffect` places via forward BFS strictly when a suspend (including async `AcquireTry` and `BarrierArrive -> WaitWake`) is reachable after the effect.
- **Pass 4 / 4b**:
  - `finalize_select_cancellations`: attaches `Reset` arcs on `SelectWinCancel` for cancelled units' control/wait/uncommitted-effect places and appends deterministic cleanup chains releasing `HeldGuard` and `ParkedWaiter`.
  - `finalize_timer_ordering` (`--timer-order`): adds `Inhibitor(1)` on `TimerWake` against strictly smaller active `TimerEpoch`s, inserts `PendingContendYield` on contended `LockAcquire`/`SemaphoreAcquire`, and resets `TimerEpoch` on return, park, join, and `select!` win.

---

## 3. Primitive Petri Net Templates & Hardcoded Capacities

### 3.1 Core Primitive Encodings

| Primitive Family | Places & Init / Cap | Transitions & Arc Structure |
| --- | --- | --- |
| **Mutex** (Sync / Tokio) | `ResourcePool` (singleton `init=1, cap=1`; summary `init=2, cap=2`); optional `HeldGuard` in `select!` | `AcquireTry -> ContendWait -> AcquireEnter` (`-1` token); `Release` (`+1` token) |
| **Write-Preferring RwLock** | `ResourcePool` (`init=cap=10`), `WriterWaiting` (`init=0, cap=16`); optional `ParkedWaiter` for Tokio write in `select!` | Writer `AcquireTry` outputs `+1` to `WriterWaiting`; `AcquireEnter` consumes `-1 WriterWaiting` & `-10 ResourcePool`. Reader `AcquireEnter` has `Inhibitor(1)` on `WriterWaiting` and consumes `-1 ResourcePool` |
| **Condvar** | `waiters_p` (`init=0, cap=16`), `signal_p` (`init=0, cap=1`), `woke_all_p` (`init=0, cap=16`) | `CondvarWait` releases bound mutex, `+1 waiters_p`, parks on `ParkWait`; `notify_one` sets `signal_p`; `notify_all` clears `signal_p`, broadcasts `waiters_p -> woke_all_p`, and waits consume either `signal_p` or `woke_all_p` plus mutex |
| **Tokio `Notify`** | `waiters_p` (`init=0, cap=16`), `permit_p` (`init=0, cap=1`), `woke_all_p` (`init=0, cap=16`) | `notified().await` enters `ParkWait` & `+1 waiters_p`; `notify_one` outputs `+1 permit_p`; `notify_waiters` broadcasts `waiters_p -> woke_all_p` via `BroadcastTo` |
| **Barrier / Once / Semaphore** | `BarrierPhase` pair `arrived` + `released` (`init=0, cap=max_parties`, default `2`); `Once` `idle(1)+done(0)`; `Semaphore` (`init = max(N, 1)`, `cap = max(init, 16)`) | Reusable multi-phase `Barrier`: arrival guarded by `Inhibitor(released, 1)` & `Inhibitor(arrived, parties)` outputs `+1 arrived`, `trip_t` atomically converts `parties` arrivals into `parties` release permits (`Inhibitor(released, 1)`), and waiters consume `-1 released`; `OnceCall` consumes `idle`, runs `init_func` while holding in-progress state (so re-entrant callers block on `Read(done, 1)`), and outputs `done` on completion (forwarding unwinds); `Semaphore` consumes/releases `permits` (including `acquire_many`) |
| **Channels** (`mpsc`/`oneshot`) | `items_ready` (`init=0, cap=bound` or `16`); bounded `ChannelSlotsFree` (`init=cap`) or rendezvous `rendezvous_ack` (`init=0, cap=16` for `bound == 0`); `ChannelLiveSenders` (`init=1, cap=32`); `ChannelClosed` (`init=0, cap=1`) | Zero-cap `sync_channel(0)` uses a true rendezvous handshake (`ChannelSend` posts `items_ready` and blocks on `ContendWait` until `ChannelRecv` returns `rendezvous_ack` or `Read(closed_flag, 1)` unblocks on receiver close); non-zero bounded `ChannelSend` consumes `ChannelSlotsFree` (with non-blocking `closed_t` guarded by `Read(closed_flag, 1)`); `ChannelRecv` consumes `items_ready` and produces `rendezvous_ack`/`ChannelSlotsFree`; `ChannelClone` `+1` / sender `ChannelClose` `-1` `ChannelLiveSenders`; receiver `ChannelClose` sets `ChannelClosed`; `eof_target` guarded by `Inhibitor(1)` on both `items_ready` and `ChannelLiveSenders` |
| **Atomics (SC Semantics)** | `ResourcePool(1,1)` | Models atomic reads/writes/RMWs directly under sequentially consistent (SC) interleaving semantics; no hardware weak-memory store buffer is modeled |
| **Thread / `join!` / `select!` / `CoroutineDrop` / `timeout`** | `FuncStart(1)`, `FuncEnd(1)`, `Control(1)`, shared `return_join` | Multi-return functions funnel normal `Return` arms into `return_join` -> `FuncEnd`; `Spawn`/`RayonJoin`/`tokio::join!` merge normal and unwind exits via `merge_normal_and_unwind_end`; `select!` resets losing arms and cleans `HeldGuard`/`ParkedWaiter`/`multi_guard_held`/`multi_permit_held`; `CoroutineDrop` emits noop to `func_end` when empty and chains `step_p` with `Inhibitor` skip arcs; `AsyncTimeout` races `inner_func` against a synthetic timer using `PendingSelectCancel`/`SelectWinCancel` (mid-flight reset, guard cleanup, and `PN042`) |

### 3.2 Hardcoded Constants & Capacities

| Constant / Location | Value | Impact |
| --- | --- | --- |
| `DEFAULT_RWLOCK_CAPACITY` (`plugin.rs`) | `10` | Max concurrent readers before blocking |
| `DEFAULT_CHANNEL_CAPACITY` (`plugin.rs`, `channels.rs`) | `16` | Unbounded channel `items_ready` cap (and rendezvous `items_ready`/`rendezvous_ack` cap) |
| Summary `Mutex` capacity (`sync_locks.rs`, `tokio_async.rs`) | `2` | Allows 2 concurrent summary locks to avoid false self-deadlock |
| Non-zero bounded channel cap (`channels.rs`) | `bound.max(1)` (`bound == 0` uses rendezvous `cap: 0`) | `StdSyncChannel { bound: 0 }` uses true rendezvous handshake; `TokioMpsc { bound: Some(b) }` clamps `b` to `>= 1` |
| `WriterWaiting` / `Notify::waiters_p` cap | `16` | Max queued writers / waiters before token saturation |
| `TokioSemaphore` cap floor (`tokio_async.rs`) | `init = max(permits, 1), cap = max(init, 16)` | Uses extracted `Semaphore::new(N)` permits (defaults to `1` when dynamic/unknown) |
| `ChannelLiveSenders` cap (`channels.rs`) | `32` | Saturates above 32 live `Sender` clones |
| `Barrier` default parties (`condvar_sync.rs`) | `unwrap_or(2)` | Defaults dynamic `Barrier::new(n)` to 2 parties |
