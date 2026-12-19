# False Positives & False Negatives Guide

> Language: **English** | [简体中文](zh-CN/false-positives-and-negatives.md)

This document catalogs all known sources of **False Positives (FP)** and **False Negatives (FN)** across the ConcBugDect-Rust pipeline—from MIR extraction and k-CFA pointer analysis to Petri net modeling, state-space exploration, detectors, and report generation—grounded directly in the current implementation.

---

## 1. Theoretical Baseline: Untimed P/T Net Soundness

ConcBugDect-Rust models concurrent Rust programs as **untimed Place/Transition (P/T) Petri nets**:
1. **Timing Over-Approximation**: Execution speeds, scheduler delays, and thread interleavings are modeled as unconstrained non-deterministic choices ($[0, +\infty)$).
2. **Value-Insensitive Branching**: General arithmetic values and heap shapes are abstracted away by default. In principle, value-insensitive branching admits **FPs** while preserving **soundness (no FNs)** whenever concurrency edges and resource identities are faithful.
3. **Practical Tradeoffs & Current Gaps**: Bounding state spaces (capacities, `state_limit`, single-instance functions), conservative cross-function unknown alias unification, and unmodeled Rust constructs (default-disabled unwind cleanup paths, remaining external-FFI approximations) introduce both **structural FPs** and **unsoundness FNs** documented below.

---

## 2. Catalog of False Positives (FPs)

### 2.1 MIR Frontend & k-CFA Pointer Analysis (`src/frontend/`, `src/memory/`)

| ID | Mechanism & Location | Observed FP | Exact Root Cause |
| --- | --- | --- | --- |
| **FP-F1** | `type_param_groups` / `may_alias_via_type_param` (`src/memory/pta/adapter.rs`) | *(Mitigated)* Unresolved polymorphic params only | `type_param_groups` is now guarded on empty/unresolved pointees and preserves inner ADT names for `Arc`/`Rc`/`Box` wrappers; `collapsed_receiver_points_to` only falls back to `stored_into` when `base_pointees.is_empty()`. Unresolved polymorphic helpers without concrete pointees can still merge matching `arg:pos` types. |
| **FP-F2** | Context-insensitive heap allocations in k-CFA (`src/memory/pta/loc.rs:110-116`, `builder.rs:985-992`) | Factory helpers merge distinct locks | `LocArena::heap` always uses `Context::empty()` even when `pta_k >= 1`; repeated calls to `make_mutex()` share one heap node. |
| **FP-F3** | Array/slice index collapsing & projection depth cap (`builder.rs:410-420`, `model/index.rs:28-35`, `loc.rs:20`) | `arr[0]` and `arr[1]` alias, causing `RwLock`/data-race FPs | `Index`/`ConstantIndex`/`Subslice` collapse to `ProjKind::Index`; `IndexModel` copies container to result; `FIELD_DEPTH_CAP = 8` truncates deeper paths. |
| **FP-F4** | Intraprocedural-only summary loop tagging (`src/memory/pta/builder.rs:299-357`) | Locking two items from a loop-called factory self-deadlocks | `compute_mir_loop_bbs` only marks allocations directly inside the same function's loop body as `summary_nodes`, leaving factory-returned locks at capacity `1`. |
| **FP-F5** | Channel pairing by `(ChannelKind, elem_ty)` & per-family bound (`mir_to_cir.rs`) | Independent same-typed channels share tokens | `detect_mpsc_bound` now separates `tokio_mpsc`, `std_sync`, and `has_std_unbounded` (ignoring `crossbeam_channel`, saturating `u16::try_from`), while `pair_key` still uses `(ChannelKind, elem_ty)` rather than PTA allocation identity. |
| **FP-F6** | Unmodeled value arithmetic / complex expressions (`mir_to_cir.rs`) | Correlated integer/heap branches (e.g. `while !*started` on `Condvar`) still explore infeasible paths | Negated `bool`s, `enum` discriminants (2..=8 variants), and coroutine-saved `bool`s across `.await` are extracted lazily and refined via CEGAR (`--cegar-iters`, default `4`); mutex-protected data conditions stay over-approximated as non-deterministic switches. |
| **FP-F7** | Dynamic `Barrier::new(n)` parties (`mir_to_cir.rs`, `condvar_sync.rs`) | *(Mitigated for constant `n`)* | Constant `Barrier::new(n)` party counts now propagate into `PrimitiveLocalTag::Barrier` and `BarrierWait` (taking `.max().unwrap_or(2).max(1)` across unified groups); dynamic/runtime `n` still defaults to `2`. |
| **FP-F8** | Single-field projection truncation (`blocking.rs:373-379`, `pointsto.rs:53-61`) | Nested struct locks (`self.a.mu` vs `self.b.mu`) merge | `DefSource::Borrow` keeps only the last `Field`, while `AliasId::from_place` keeps only the first. |
| **FP-F9** | `UnknownModel` copies all args into return & sibling `&mut` params (`pta/model/unknown.rs`) | Unrelated arguments pollute return / `&mut` points-to sets | Copies pointer arguments into `dest`, writes sibling pointer args through `mut_ref_args`, and writes `fresh_heap` via dedicated `CallNodes::fresh_ptr` (avoiding `nodes.dest` self-loop feedback). |
| **FP-F10** | `spawn_blocking` classification (`src/config.rs`) | *(Fixed)* | `default_async_spawn` now matches `tokio...::spawn(?:_local)?\b` so `tokio::task::spawn_blocking` is not classified as `TokioTask` (`PN043`). |
| **FP-F11** | Loop `Interval::tick()` fixed at `duration_ns = 0` (`mir_to_cir.rs`) | Periodic tick out-prioritizes all timers under `--timer-order` | Keyed on `(iv_slot, bb_idx)`, so a single loop-body `.tick().await` stays at `tick_ord == 0`. |
| **FP-F12** | Atomic name matching & `compare_exchange` ordering (`mir_utils.rs`, `mir_to_cir.rs`) | *(Fixed)* | Step 10 now requires `::atomic::` or `is_atomic_ty` receivers and reads `success` ordering at `ord_idx = 3` for 5-arg `compare_exchange`; `compare_exchange_weak`, `fetch_max`/`min`/`nand`/`update` are recognized. |
| **FP-F13** | Non-coroutine/non-Sleep `select!` arms lowered as `ExternalReady` (`mir_to_cir.rs:2768-2812, 3743-3773`) | Blocked `mpsc::recv` / `Notify` arm wins unconditionally | `ExternalReady` has no blocking precondition and can preemptively cancel sibling arms. |

### 2.2 Petri Net Modeling (`crates/pn-model/`)

| ID | Mechanism & Location | Observed FP | Exact Root Cause |
| --- | --- | --- | --- |
| **FP-M1** | Single-instance `CirFunc` on recursive/combinator/spawned closures (`plugin.rs`, `tasks.rs`) | Spawning same closure twice or recursive/combinator helpers still share `FuncStart(1)` | `Pure`, acyclic branching (`InlineGraph`), `InlineLeaf`, and reentrant `OpaqueWrapper` helpers are now modularly summarized (`summary.rs`, unless `--no-summaries`); remaining functions still share one `FuncStart(cap=1)` / `FuncEnd(cap=1)`. |
| **FP-M2** | Summary `RwLock` keeps full write weight & summary `Mutex` capped at 2 (`sync_locks.rs:60-89`, `tokio_async.rs:73-95`) | Locking 2 summary `RwLock`s or `>= 3` summary `Mutex`es deadlocks | Summary `RwLock` write still consumes 10 tokens; summary `Mutex` caps at `2`. |
| **FP-M3** | `Drop` ignores projected guards & `LockRelease` lacks fallback (`sync_locks.rs:230, 271`) | Struct-field guards never release on `Drop` | `CirTerminator::Drop { local }` queries `field: None` only; `LockRelease` skips `lock_receiver_lookup`. |
| **FP-M4** | `ScopedThread` joins at `FuncReturn` (`tasks.rs:69-90`) | Conditional scoped spawns deadlock `FuncReturn`; post-scope code races | Wires `c_end` to `ensure_return_exit` rather than scope exit. |
| **FP-M5** | Loop `Vec<JoinHandle>` pops only 1st handle (`tasks.rs:104-110`) | `for h in handles { h.await }` deadlocks on iteration 2 | `vec_spawn_ends.pop_front()` runs statically once per `Join` BB. |
| **FP-M6** | Preemptive interleaving of cooperative async / `select!` branches (`tokio_async.rs:751-930`) | Single-threaded tasks holding sync locks between `.await`s contend | All units/branches interleave freely at every Petri net transition. |
| **FP-M7** | `--timer-order` FPs (`plugin.rs:1256-1262, 1310-1335`) | Full bounded channels, barriers, or writer-blocked `RwLockRead` starve slower timers | Those waits do not reset `TimerEpoch`; `PendingContendYield` ignores `WriterWaiting` and omits `ParkedWaiter` input on `TokioRwLockWrite`. |
| **FP-M8** | `AsyncTimeout` & `UncommittedEffect` (`tokio_async.rs`, `plugin.rs`) | `timeout(d, hang_fut)` still explores full `inner_func`; *(post-await `PN042` fixed)* | `attach_uncommitted_effects_for_unit` now uses forward BFS from effect outputs to check reachability of a suspend (including async `AcquireTry`), suppressing FPs on post-final-`.await` writes; `timeout` still explores `inner_func` to completion. |
| **FP-M9** | Conservative cross-function unknown alias merging (`alias_unifier.rs`) | Unproven cross-function same-kind primitives without PTA facts merge under `--alias-unknown-policy conservative` | Unions unknown-provenance keys across distinct functions when `field`/`array_idx` do not conflict (pass `--alias-unknown-policy optimistic` to disable). |
| **FP-M10** | Unbounded channel saturation (16) & `by_local` field rules | >16 unconsumed sends lost | `DEFAULT_CHANNEL_CAPACITY = 16`. `CoroutineDrop` now emits noop to `func_end` when empty and chains `step_p` with `Inhibitor` skip arcs; `by_local` no longer bridges distinct `Some(f)` entries via `field: None`. |

### 2.3 Engine, Detectors & Reporting (`pn-engine/`, `pn-check/`, `pn-report/`)

| ID | Mechanism & Location | Observed FP | Exact Root Cause |
| --- | --- | --- | --- |
| **FP-E1** | `remove_pure_self_loops` on remaining unconstrained cycles (`reduce.rs`) | *(Mitigated for sole busy-wait self-loops)* | Non-empty `NoopControl` self-loops are now retained unless every input place has another non-dropped outgoing transition. |
| **FP-E2** | Non-linear net reduction boundaries (`reduce.rs`, `eval_ctx.rs`) | *(Mitigated for `Reset`/`BroadcastTo` & `--spec` observables)* | `fuse_linear_sequences` now skips `Reset`/`BroadcastTo` precursors, preserves `cir_trace_tags`, and `collect_spec_observables` protects `--spec` places and transitions before reduction and exploration. |
| **FP-C1** | `PN020` syntactic `AV1`–`AV3` & `WeakMP` DFAs (`trace_automata.rs:174-706`) | Valid CAS loops, mutex-protected or unrelated `Relaxed` atomics trigger `PN020` | `AV1`–`AV3` lack dataflow dependence and stage resets and map `AtomicRmw` to `Store`; `WeakMP` ignores mutexes, fences, channels, and `Spawn`/`Join`. |
| **FP-C2** | `PN041` / `PN044` / `PN005` / `PN030` over-broad triggers (`detectors.rs`) | Ignored/handled `SendError` still fires `PN041`; unrelated deadlock holding `Sender` fires `PN044`; `PN005` duplicates `PN001`; pre-held guards fire `PN030` | `PN041` does not check whether `send()`'s `Err` return is handled; `PN044` inspects all `deadlock_states`; `PN005` skips global-deadlock filtering; `PN030` assumes locks are acquired inside the analyzed scope. |
| **FP-C3** | Substring `--spec` name matching (`eval_ctx.rs:360-402`) | `"t1"` matches `"t10"` in `--spec` predicates | `UnitRef`/`ResRef`/`PlaceRef` match via `.contains(...)` instead of exact symbol identifiers. |

---

## 3. Catalog of False Negatives (FNs)

### 3.1 MIR Frontend & k-CFA Pointer Analysis (`src/frontend/`, `src/memory/`)

| ID | Mechanism & Location | Missed Bug | Exact Root Cause |
| --- | --- | --- | --- |
| **FN-F1** | **`std::sync::Mutex::lock().unwrap()` across `.await`** (`blocking.rs`) | *(Fixed)* | Projected `Assign` moves (`!place.projection.is_empty()`) are now queued into `pending_projected` and resolved after all basic blocks populate `def_source`. |
| **FN-F2** | **Unwind / Cleanup paths disconnected** (`callback.rs:614-618`, `mir_to_cir.rs:2071-2077`, `plugin.rs:486-500`) | Panic-time `Drop` double-locks / sender drops missed | `unwind_enabled_compat()` returns `false`; `Assert`/`Panic`/`Drop` drop `unwind`; `pn-model` emits `CleanupPathSimplified` warnings without wiring unwind edges. |
| **FN-F3** | **Monomorphization dedup by `DefId` & polymorphic generic bounds** (`mir_to_cir.rs`, `callback.rs`) | 2nd+ closure/type instantiation of generic helpers dropped; trait-bound callbacks, generic `T::drop`, and generic `async fn<T>` coroutine layouts opaque in polymorphic mode | `seen_defs.insert(def_id)` translates only the first `Instance`. Standalone `lib` crates now supplement `mono_items` with uninstantiated polymorphic MIR via `tcx.mir_keys(())` (disable with `--no-polymorphic-lib`, using `safe_*` normalization/resolution and skipping `coroutine_layout` for non-concrete args) AND support monomorphized verification via `--tests` / `--examples` / `--example <NAME>`. |
| **FN-F4** | **Indirect-call & `dyn Trait` coverage limits** (`callgraph.rs`, `pta/builder.rs`, `analysis.rs`) | Non-`Fn*` `dyn Trait` methods, generic fn ptrs, external closure callbacks missed | Concrete trait impls (`Instance::try_resolve`), `std::thread::Scope::spawn`, local `Fn*` closure tuple-arg unpacking, and 4 PTA indirect rounds are supported; `dyn Trait` vtables, generic fn ptrs, and non-local/generic items remain skipped. |
| **FN-F5** | **Single-receiver `BlockingCollector` & remaining alias/drop gaps** (`blocking.rs`, `ownership.rs`, `pta/builder.rs`) | Conditional locks, `IndexMut` missed | `Arc::clone` / `core::clone` receiver tracing, prefix-inclusive aggregate return/param flow, projected closure upvars, `mem::replace`/`ptr::read` PTA, and `&Condvar` / `parking_lot::Condvar` (peeling `TyKind::Ref`) are handled; `resolve_guard_receiver` still picks the first chain. |
| **FN-F6** | **Composite struct `Drop` depth 3 & `core::mem::drop`** (`mir_to_cir.rs`, `callgraph.rs`) | Third-party crate destructors skipped by default | `collect_custom_drop_defs_matching` now traverses all fields (also wired for `core::mem::drop`/`std::mem::drop`); sibling Cargo workspace destructors expand automatically under `--expand-scope workspace`, while third-party crate destructors stay skipped unless named via `--expand-crates` / `-l`. |
| **FN-F7** | **Shared-mem, atomic, channel & scope gaps** | Direct `static mut`, raw `UnsafeCell::get`, `NonNull`, `compare_exchange_weak`/`fence`/`fetch_update`; `flume`/`broadcast`/`watch`; `>32` upvars; unexpanded third-party crates | `Cell`, `RefCell`, `Rc::clone`, `core::ptr::{read*,write*,replace,swap}`, `std::thread::Scope::spawn`/`join`, and workspace-member MIR (`--expand-scope workspace`, or third-party penetration via `--expand-crates` / `-l`, bounded by `-b` and primitive API stops) are now supported; remaining patterns are omitted by frontend recognizers or filtered out by `should_ignore_function`. |

### 3.2 Petri Net Modeling (`crates/pn-model/`)

| ID | Mechanism & Location | Missed Bug | Exact Root Cause |
| --- | --- | --- | --- |
| **FN-M1** | **Multi-target may-alias Lock/Tokio wiring** (`plugin.rs`, `sync_locks.rs`, `tokio_async.rs`) | *(Mitigated for locks/permits)* | `multi_guard_held` / `multi_permit_held` now track multi-target and fallback acquires/releases across `LockAcquire`, `LockRelease`, `SemaphoreAcquire`, `SemaphoreRelease`, `Drop`, and `select!` cancellation; `Condvar` / `Channel` still use first-match in some paths. |
| **FN-M2** | **Single-phase `Barrier` & `OnceCall`** (`condvar_sync.rs`, `lib_audit.rs`) | *(Mitigated)* | `Barrier` uses extracted constant `parties` (`.max().unwrap_or(2).max(1)` across unified groups), and `OnceCall::init_func` is included in `lib_audit` reachability. |
| **FN-M3** | **Summary `Mutex` cap=2 & closed-channel sends** (`sync_locks.rs`, `channels.rs`) | 2-thread AB-BA on *same* indexed element missed | Zero-cap rendezvous and bounded channels now include non-blocking `closed_t` transitions guarded by `Read(closed_flag, 1)` on receiver close; summary `Mutex` cap `2` still permits simultaneous holds. |
| **FN-M4** | **Single-instance closures & `AsyncTimeout`** (`plugin.rs`, `summary.rs`) | Self-contention across 2 spawns of same closure missed | `AsyncTimeout::inner_func` is now registered in `select_roots` for cancellation tracking (`PN042`); non-summarized closures still share `FuncStart(cap=1)`. |
| **FN-M5** | **`UncommittedEffect` & async `AcquireTry`** (`plugin.rs`) | *(Mitigated)* | Forward BFS from effect outputs checks reachability of suspend transitions including async `AcquireTry` on `AsyncMutex`/`AsyncRwLock`/`Semaphore`/`ChannelBounded`. |
| **FN-M6** | **No `RuntimeWorkerPool` & silent `NoopControl` fallbacks** | Tokio/Rayon executor worker starvation missed | No bounded worker-pool place (`OpaqueCalleeSkipped` / `UnresolvedJoinTarget` warnings are emitted when falling back). |
| **FN-M7** | **`--timer-order` & SC-only atomic semantics** (`plugin.rs`, `atomics.rs`) | Cumulative sleeps, `main` leading timers, and hardware weak-memory reorderings out of scope | `--timer-order` compares literal single-wait durations; hardware weak-memory store-buffer modeling was intentionally removed (SC interleaving semantics only). |

### 3.3 Engine, Detectors & Reporting (`pn-engine/`, `pn-check/`, `pn-report/`)

| ID | Mechanism & Location | Missed Bug | Exact Root Cause |
| --- | --- | --- | --- |
| **FN-E1** | `state_limit` truncation (`explore.rs`, `symbolic.rs`) | Deep bugs unreachable past `50_000` states (non-deadlock truncation paths suppress `PN003`/`PN005`) | Default cap `50_000` stops explicit BFS; when explicit search truncates with zero deadlock states (or under `--symbolic-check`), `analyze_deadlock_structurally` emits an exact Siphon/Trap verdict on `N*` (`Inconclusive` if >256 places or unsupported arcs). |
| **FN-E2** | Weak saturating capacity & `weight == 0` 1-safe arcs (`explore.rs:122, 295-317`) | Overflow token loss hides buffer/over-release bugs | Outputs and `BroadcastTo` targets clamp silently at `capacity`. |
| **FN-E3** | General POR edge cases when `--por` is explicitly requested (`por.rs`) | Unsupported non-standard arcs disable POR ample shrinking | Property-tailored `PorMode` now enforces C4 for `Branching`, strong C3 cycle provisos for `Branching`/`Liveness`, and restricts sleep sets to `Safety`, avoiding branching/cycle soundness loss. |
| **FN-C1** | **`PN001` suppresses `PN002` & `PN003` single-witness filter** (`detectors.rs:393, 478, 533`) | `PN002` when a global deadlock exists, secondary wait cycles, and read-read RwLock re-entry missed | `PN001` early-returns; `PN002` breaks on first `ContendWait`; `PN004` skips RwLock read-read re-entry. |
| **FN-C2** | **Single-visit BFS `held_locks`** (`eval_ctx.rs:196-321`) | Alternative path holding a lock misses `PN004` / `PN040` | `held_locks[d]` only captures the first BFS path reaching state `d`. |
| **FN-C3** | **`PN020`/`PN030` scope limits** (`detectors.rs`, `trace_automata.rs`) | SB/LB hardware weak memory, per-unit order violations missed | `PN044` now scans `AG(waiting -> EF(!waiting))` beyond `deadlock_states` and `run_async_await_av_dfa` requires `op2` strictly after suspend; `WeakMP` checks Release/Acquire annotations on SC traces for 2-thread MP only; `PN030` `O(lock)` is not per-unit/multiplicity-counted. |
| **FN-C4** | GBA/ptLTL formula size caps & state-atom Fair-CTL limits (`ltl.rs`, `ctl.rs`) | Fair-CTL edge fairness & oversized `--spec` formulas skipped | `ltl.rs` `Nnf::X` `old`-set insertion is fixed; Fair-CTL still supports propositional state atoms only, and GBA (>48 `U`/`F`, >512 states) / ptLTL (>64 nodes, mixed past+future) caps skip verification. |
| **FN-R1** | **Foata `commute_for_min_switches` witness distortion** (`refiner.rs`) | *(Fixed)* | Never commutes two visible events and replays the reordered sequence on `graph` verifying edge existence and updating `(from_state, to_state)`. |

---

## 4. Triage & Tuning Guide

| Symptom | Diagnostic Flags | What to Inspect |
| --- | --- | --- |
| Suspected infeasible branch **FP deadlock / race** | `--viz-cir --viz-petrinet` | Check `cir.txt` for missing `predicate_guard` or `ExternalReady` `select!` arms. |
| Suspected **FP alias over-merge** | `--viz-pointsto -m pointsto` | Inspect `points_to_report.txt` for `type_param_groups`, `UnknownAliasConservative` warnings (`--alias-unknown-policy optimistic`), or `Index` container collapsing. |
| Unexpected `--timer-order` **FP / FN** | Compare with `--timer-order` disabled | Check whether channel/barrier/`RwLockRead` blocks fail to reset `TimerEpoch`, or loop `Interval::tick` stays at `0ns`. |
| Deep bug missed or `summary.json` shows `truncated: true` | `--state-limit 0 --threads 4` | Lift the `50_000` state cap; avoid `--por` when debugging `CTL`/`Starvation`/`DataRace`. |
| Missing functions / wrapper crates (**FN**) | `--full --viz-callgraph` | Verify `callgraph.dot` for unreached `dyn Trait` dispatch, external crates, or `should_ignore_function` skips. |
| Suspected net reduction dropping `--spec` places | `--no-reduce --viz-petrinet` | Compare `petrinet_raw.dot` vs `petrinet.dot` to confirm `Control` places were not fused away. |
