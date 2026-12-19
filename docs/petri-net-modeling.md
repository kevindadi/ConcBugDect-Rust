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

    subgraph WEAKMEM["Weak Memory StoreBuffer"]
        ST_REL["AtomicStore (Relaxed)"] -->|"+1"| SB(("StoreBuffer(unit, res)"))
        SB -->|"-1"| FLUSH["AtomicFlush (autonomous)"]
        REL_BAR["Release / AcqRel / SeqCst / FuncReturn"]
        SB -. "Inhibitor(1)" .-> REL_BAR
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

- **`PlaceRoleKind` (20 variants)**:
  - **Active Control / Wait** (non-resource, non-terminal; marked with no enabled transitions ⇒ deadlock): `FuncStart(u)`, `Control(u)`, `ContendWait { unit, res }`, `ParkWait { unit, res }`.
  - **Terminal (`is_terminal() == true`)**: `FuncEnd(u)`, `UnwindSink`.
  - **Resource / Auxiliary State (`is_resource() == true`)**: `ResourcePool(r)`, `ChannelSlotsFree(r)`, `ChannelClosed(r)`, `ChannelLiveSenders(r)`, `BarrierPhase(r)`, `OrderingSeg { unit, seg }`, `HeldGuard { unit, res }`, `ParkedWaiter { unit, res }`, `WriterWaiting(r)`, `StoreBuffer { unit, res }`, `TimerEpoch(u)`, `PredicateFlag { id, variant }`, `UncommittedEffect { unit, site }`, `SeqCstGlobal`.
- **`NetArcKind` (6 variants)**: `Input(w)`, `Output(w)`, `Read(w)` (non-consuming test `M[p] >= w`), `Inhibitor(w)` (test `M[p] < w`), `Reset` (zeroes place), `BroadcastTo(dst)` (atomic clamped token move, wired for `Condvar::notify_all` and `TokioNotify::notify_waiters`). `TransMeta` also records `cir_trace_tags: Vec<CirTraceTag>` (`PredAssign` / `PredGuard`) propagated through linear fusion so lazy CEGAR detects predicate conflicts along counterexample traces.
- **`SemanticAction` (29 variants)**: Every variant except `NoopControl` has `is_observable() == true`, protecting it from net reduction and POR invisibility.
- **`ResourceDecl` & `ExecUnitKind` (`db.rs`)**: 14 `ResourceKind` variants (carrying `is_summary_resource: bool`) and 6 `ExecUnitKind` variants (`pn-model` currently emits `MainThread`, `OsThread`, and `AsyncTask`).

---

## 2. `crates/pn-model` Compilation Pipeline & Plugins

### 2.1 `AliasUnifier` & `InvertedAliasLookup` (`crates/pn-model/src/alias_unifier.rs`)

- `unify_alias_keys` / `unify_alias_keys_tracked` use `ena::unify::InPlaceUnificationTable` and inverted indices to group candidate `AliasKey`s:
  1. `by_alloc`: merges keys sharing any PTA `AllocId` (`RoaringBitmap`) without filtering by `field`/`array_idx`.
  2. `by_local`: merges keys sharing `(func_id, local)` without allowing `field: None` to bridge distinct `Some(f)` entries, and rejecting `array_idx` conflicts.
  3. `by_tparam`: merges keys sharing `type_param_groups` unless `field` or `array_idx` conflicts.
  4. `conservative_on_empty`: when enabled (`--alias-unknown-policy conservative`), conservatively unions cross-function keys lacking both `points_to` and `type_param_groups` entries (unless `field`/`array_idx` conflicts) and records `ApproximationWarning::UnknownAliasConservative`.
- `InvertedAliasLookup<V>` supports exact-key fast-path lookup followed by multi-target union across `by_alloc`, `by_local`, and `by_tparam`.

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
- **Pass 0–1**: Creates global `unwind_sink` plus `ExecUnit`, `FuncStart` (`init = 1` for entry), and `FuncEnd` per non-summarized `CirFunc`.
- **Pass 2**: Invokes `register_resources` on each plugin (over all `prog.funcs`) to create resource places and union-find lookups.
- **Pass 2.5**:
  - `prepare_select_cancellable_resources`: traces transitive callees of `tokio::select!` branches and `AsyncTimeout` (`cancellable_funcs`), pre-allocates `HeldGuard` and `ParkedWaiter` places, and tracks multi-target/fallback acquires via `multi_guard_held` and `multi_permit_held` (wired into `LockAcquire`, `LockRelease`, `SemaphoreAcquire`, `SemaphoreRelease`, `Drop`, and `finalize_select_cancellations`).
  - `prepare_timer_epoch_places`: under `--timer-order`, allocates `TimerEpoch(unit)` places and detects leading timers from `bb0`.
  - Allocates global `SeqCst_Global` (`init=1, cap=1`) when atomics and `emit_atomic_ordering_segments` are enabled (defaults to `false`; `model_weak_memory_store_buffer` is gated to `Atomic` / `All` / `Check`).
- **Pass 3**: Lowers each non-summarized function: creates 1-safe `PredicateFlag` places for eager and active lazy CEGAR predicates (havocing unknown init via pairwise `from_v -> to_v` transitions, while tagging inactive lazy assignments/guards with `CirTraceTag`), determines `include_cleanup` (`model_unwind_cleanup` or cleanup blocks containing `DropGlueCall`/`LockAcquire`/`LockRelease`), lowers `PredicateAssign` and coalesced per-block `SharedMem` events, lowers terminators (joining normal and unwind exits via `LoweringCtx::merge_normal_and_unwind_end` in `join!`/`ScopedThread`/`RayonJoin`; replacing summarized helpers inline via `lower_inline_summary`), and attaches `UncommittedEffect` places via forward BFS strictly when a suspend (including async `AcquireTry`) is reachable after the effect.
- **Pass 4 / 4b / 4c**:
  - `finalize_select_cancellations`: attaches `Reset` arcs on `SelectWinCancel` for cancelled units' control/wait/uncommitted-effect places and appends deterministic cleanup chains releasing `HeldGuard` and `ParkedWaiter`.
  - `finalize_timer_ordering` (`--timer-order`): adds `Inhibitor(1)` on `TimerWake` against strictly smaller active `TimerEpoch`s, inserts `PendingContendYield` on contended `LockAcquire`/`SemaphoreAcquire`, and resets `TimerEpoch` on return, park, join, and `select!` win.
  - `finalize_store_buffer_barriers`: attaches `Inhibitor(1)` from every `StoreBuffer` of unit `u` onto `u`'s `Release`/`AcqRel`/`SeqCst` atomic stores/RMWs and `FuncReturn`.

---

## 3. Primitive Petri Net Templates & Hardcoded Capacities

### 3.1 Core Primitive Encodings

| Primitive Family | Places & Init / Cap | Transitions & Arc Structure |
| --- | --- | --- |
| **Mutex** (Sync / Tokio) | `ResourcePool` (singleton `init=1, cap=1`; summary `init=2, cap=2`); optional `HeldGuard` in `select!` | `AcquireTry -> ContendWait -> AcquireEnter` (`-1` token); `Release` (`+1` token) |
| **Write-Preferring RwLock** | `ResourcePool` (`init=cap=10`), `WriterWaiting` (`init=0, cap=16`); optional `ParkedWaiter` for Tokio write in `select!` | Writer `AcquireTry` outputs `+1` to `WriterWaiting`; `AcquireEnter` consumes `-1 WriterWaiting` & `-10 ResourcePool`. Reader `AcquireEnter` has `Inhibitor(1)` on `WriterWaiting` and consumes `-1 ResourcePool` |
| **Condvar** | `waiters_p` (`init=0, cap=16`), `signal_p` (`init=0, cap=1`), `woke_all_p` (`init=0, cap=16`) | `CondvarWait` releases bound mutex, `+1 waiters_p`, parks on `ParkWait`; `notify_one` sets `signal_p`; `notify_all` clears `signal_p`, broadcasts `waiters_p -> woke_all_p`, and waits consume either `signal_p` or `woke_all_p` plus mutex |
| **Tokio `Notify`** | `waiters_p` (`init=0, cap=16`), `permit_p` (`init=0, cap=1`), `woke_all_p` (`init=0, cap=16`) | `notified().await` enters `ParkWait` & `+1 waiters_p`; `notify_one` outputs `+1 permit_p`; `notify_waiters` broadcasts `waiters_p -> woke_all_p` via `BroadcastTo` |
| **Barrier / Once / Semaphore** | `BarrierPhase` (`init=0, cap=max_parties` across unified groups, default `2`); `Once` `idle(1)+done(0)`; `Semaphore` (`init = N`, `cap = max(N, 16)`) | `BarrierWait` outputs `+1` and tests `Read(parties)`; `OnceCall` consumes `idle` -> `done` (also traversed by `lib_audit`) or fast-paths via `Read(1)` on `done`; `Semaphore` consumes/releases `permits` (including `acquire_many`, preserving `new(0)`) |
| **Channels** (`mpsc`/`oneshot`/`crossbeam`) | `items_ready` (`init=0, cap=bound` or `16`); `ChannelSlotsFree` (bounded `init=cap`); `ChannelLiveSenders` (`init=1, cap=32`); `ChannelClosed` (`init=0, cap=1`) | `ChannelSend` (bounded consumes `ChannelSlotsFree`, with non-blocking `closed_t` guarded by `Read(closed_flag, 1)` for both zero-cap rendezvous and bounded channels) outputs `+1 items_ready`; `ChannelRecv` consumes `items_ready` (bounded restores `ChannelSlotsFree`); `ChannelClone` `+1` / sender `ChannelClose` `-1` `ChannelLiveSenders`; receiver `ChannelClose` sets `ChannelClosed`; `eof_target` guarded by `Inhibitor(1)` on both `items_ready` and `ChannelLiveSenders` |
| **Atomics & Weak Memory** | `ResourcePool(1,1)`, optional `OrderingSeg(1,1)` (`emit_atomic_ordering_segments: false`), `SeqCstGlobal(1,1)`, lazy `StoreBuffer(0,1)` (gated to `Atomic`/`All`/`Check`) | `Relaxed` store populates `StoreBuffer` (flushed autonomously by `AtomicFlush`); `Release`/`AcqRel`/`SeqCst` stores/RMWs are inhibited by `StoreBuffer` |
| **Thread / `join!` / `select!` / `CoroutineDrop` / `timeout`** | `FuncStart(1)`, `FuncEnd(1)`, `Control(1)`, shared `return_join` | Multi-return functions funnel normal `Return` arms into `return_join` -> `FuncEnd`; `Spawn`/`RayonJoin`/`tokio::join!` merge normal and unwind exits via `merge_normal_and_unwind_end`; `select!` resets losing arms and cleans `HeldGuard`/`ParkedWaiter`/`multi_guard_held`/`multi_permit_held`; `CoroutineDrop` emits noop to `func_end` when empty and chains `step_p` with `Inhibitor` skip arcs; `AsyncTimeout` races `inner_func` against timeout |

### 3.2 Hardcoded Constants & Capacities

| Constant / Location | Value | Impact |
| --- | --- | --- |
| `DEFAULT_RWLOCK_CAPACITY` (`plugin.rs`) | `10` | Max concurrent readers before blocking |
| `DEFAULT_CHANNEL_CAPACITY` (`plugin.rs`, `channels.rs`) | `16` | Unbounded channel `items_ready` cap |
| Summary `Mutex` capacity (`sync_locks.rs`, `tokio_async.rs`) | `2` | Allows 2 concurrent summary locks to avoid false self-deadlock |
| Bounded channel min cap (`channels.rs`) | `bound.max(1)` | Clamps `sync_channel(0)` rendezvous channels to `1` |
| `WriterWaiting` / `Notify::waiters_p` cap | `16` | Max queued writers / waiters before token saturation |
| `TokioSemaphore` cap floor (`tokio_async.rs`) | `init = max(permits, 1), cap = max(init, 16)` | Uses extracted `Semaphore::new(N)` permits (defaults to `1` when dynamic/unknown) |
| `ChannelLiveSenders` cap (`channels.rs`) | `32` | Saturates above 32 live `Sender` clones |
| `Barrier` default parties (`condvar_sync.rs`) | `unwrap_or(2)` | Defaults dynamic `Barrier::new(n)` to 2 parties |
