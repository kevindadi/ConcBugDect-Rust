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
| **FP-F1** | `type_param_groups` / `may_alias_via_type_param` (`src/memory/pta/adapter.rs`) | *(Mitigated)* Unresolved generic params only | `type_param_groups` is now guarded on empty/unresolved pointees and preserves inner ADT names for `Arc`/`Rc`/`Box` wrappers; `collapsed_receiver_points_to` only falls back to `stored_into` when `base_pointees.is_empty()`. Unresolved generic helpers without concrete pointees can still merge matching `arg:pos` types. |
| **FP-F2** | Bounded k-CFA heap context depth (`src/memory/pta/loc.rs`, `builder.rs`) | *(Mitigated up to depth `pta_k`)* Deeper factory chains (`> pta_k`) merge locks | `LocArena::heap_ctx` now qualifies heap allocations with `self.ctx` (preserved in `CiKey::Heap { ctx: ContextId, .. }`), distinguishing factory helpers called from distinct call sites up to `pta_k` (default `1`); chains deeper than `pta_k` still merge soundly. |
| **FP-F3** | Dynamic array/slice index collapsing & projection depth cap (`builder.rs`, `model/index.rs`, `loc.rs`) | *(Mitigated for bounded fixed-size arrays)* Dynamic/slice indices (`arr[i]`, `vec[i]`) and paths deeper than `FIELD_DEPTH_CAP = 16` collapse soundly | Bounded fixed-size arrays (`<= CONST_INDEX_CAP`, `CONST_ARRAY_LEAF_BUDGET = 32`) now use element-precise `ProjElem::ConstIndex(k)` with sound dynamic `ProjElem::Index` watchers; dynamic/slice indices merge into `ProjElem::Index`, and paths deeper than `FIELD_DEPTH_CAP = 16` associatively truncate to their depth-16 prefix. |
| **FP-F4** | Intraprocedural-only summary loop tagging (`src/memory/pta/builder.rs:299-357`) | Locking two items from a loop-called factory self-deadlocks | `compute_mir_loop_bbs` only marks allocations directly inside the same function's loop body as `summary_nodes`, leaving factory-returned locks at capacity `1`. |
| **FP-F5** | Channel pairing by `(ChannelKind, elem_ty)` & per-family bound (`mir_to_cir.rs`) | Independent same-typed channels share tokens | `detect_mpsc_bound` now separates `tokio_mpsc`, `std_sync`, and `has_std_unbounded` (ignoring `crossbeam_channel`, saturating `u16::try_from`), while `pair_key` still uses `(ChannelKind, elem_ty)` rather than PTA allocation identity. |
| **FP-F6** | Unmodeled value arithmetic / complex expressions (`mir_to_cir.rs`) | Correlated integer/heap branches (e.g. `while !*started` on `Condvar`) still explore infeasible paths | Negated `bool`s, `enum` discriminants (2..=8 variants), and coroutine-saved `bool`s across `.await` are extracted lazily and refined via CEGAR (`--cegar-iters`, default `4`); mutex-protected data conditions stay over-approximated as non-deterministic switches. |
| **FP-F7** | Dynamic `Barrier::new(n)` parties (`mir_to_cir.rs`, `condvar_sync.rs`) | *(Mitigated for constant `n`)* | Constant `Barrier::new(n)` party counts now propagate into `PrimitiveLocalTag::Barrier` and `BarrierWait` (taking `.max().unwrap_or(2).max(1)` across unified groups); dynamic/runtime `n` still defaults to `2`. |
| **FP-F8** | Multi-field projection truncation (`mir_utils.rs`, `blocking.rs`) | *(Fixed up to `ALIAS_PATH_CAP = 16`)* | `AliasPath` now carries full ordered multi-step projections (`Field`, `ConstIndex`, `Index`, `Deref`, canonical `CoroutineSavedLocal`) up to `ALIAS_PATH_CAP = 16` (`Truncated` sentinel beyond cap), keeping nested struct fields (`self.a.mu` vs `self.b.mu`) disjoint. |
| **FP-F9** | `UnknownModel` copies all args into return & sibling `&mut` params (`pta/model/unknown.rs`) | Unrelated arguments pollute return / `&mut` points-to sets | Copies pointer arguments into `dest`, writes sibling pointer args through `mut_ref_args`, and writes `fresh_heap` via dedicated `CallNodes::fresh_ptr` (avoiding `nodes.dest` self-loop feedback). |
| **FP-F10** | `spawn_blocking` classification (`src/config.rs`) | *(Fixed)* | `default_async_spawn` now matches `tokio...::spawn(?:_local)?\b` so `tokio::task::spawn_blocking` is not classified as `TokioTask` (`PN043`). |
| **FP-F11** | Loop `Interval::tick()` fixed at `duration_ns = 0` (`mir_to_cir.rs`) | Periodic tick out-prioritizes all timers under `--timer-order` | Keyed on `(iv_slot, bb_idx)`, so a single loop-body `.tick().await` stays at `tick_ord == 0`. |
| **FP-F12** | Atomic name matching & `compare_exchange` ordering (`mir_utils.rs`, `mir_to_cir.rs`) | *(Fixed)* | Step 10 now requires `::atomic::` or `is_atomic_ty` receivers and reads `success` ordering at `ord_idx = 3` for 5-arg `compare_exchange`; `compare_exchange_weak`, `fetch_max`/`min`/`nand`/`update` are recognized. |
| **FP-F13** | Remaining non-coroutine/non-Sleep/non-Barrier `select!` arms lowered as `ExternalReady` (`mir_to_cir.rs`) | Blocked `mpsc::recv` / `Notify` arm wins unconditionally | `select!` now lowers `Coroutine`, `BarrierWait`, and `Timer` (`Sleep`) arms accurately; remaining arms still lower to `ExternalReady` with no blocking precondition. |

### 2.2 Petri Net Modeling (`crates/pn-model/`)

| ID | Mechanism & Location | Observed FP | Exact Root Cause |
| --- | --- | --- | --- |
| **FP-M1** | Single-instance `CirFunc` on recursive/combinator/spawned closures (`plugin.rs`, `tasks.rs`) | Spawning same closure twice or recursive/combinator helpers still share `FuncStart(1)` | `Pure`, acyclic branching (`InlineGraph`), `InlineLeaf`, and reentrant `OpaqueWrapper` helpers are now modularly summarized (`summary.rs`, unless `--no-summaries`); remaining functions still share one `FuncStart(cap=1)` / `FuncEnd(cap=1)`. |
| **FP-M2** | Summary `RwLock` keeps full write weight & summary `Mutex` capped at 2 (`sync_locks.rs:60-89`, `tokio_async.rs:73-95`) | Locking 2 summary `RwLock`s or `>= 3` summary `Mutex`es deadlocks | Summary `RwLock` write still consumes 10 tokens; summary `Mutex` caps at `2`. |
| **FP-M3** | `Drop` ignores projected guards & `LockRelease` lacks fallback (`sync_locks.rs:230, 271`) | Struct-field guards never release on `Drop` | `CirTerminator::Drop { local }` queries `field: None` only; `LockRelease` skips `lock_receiver_lookup`. |
| **FP-M4** | `ScopedThread` joins at `FuncReturn` (`tasks.rs:69-90`) | Conditional scoped spawns deadlock `FuncReturn`; post-scope code races | Wires `c_end` to `ensure_return_exit` rather than scope exit. |
| **FP-M5** | Loop `Vec<JoinHandle>` pops only 1st handle (`tasks.rs:104-110`) | `for h in handles { h.await }` deadlocks on iteration 2 | `vec_spawn_ends.pop_front()` runs statically once per `Join` BB. |
| **FP-M6** | Preemptive interleaving of cooperative async / `select!` branches (`tokio_async.rs:751-930`) | Single-threaded tasks holding sync locks between `.await`s contend | All units/branches interleave freely at every Petri net transition. |
| **FP-M7** | `--timer-order` FPs (`plugin.rs:1443-1486`) | Full bounded channels or barriers starve slower timers; `TokioRwLockWrite` yield leaks `ParkedWaiter` | Channels and barriers do not reset `TimerEpoch`; `PendingContendYield` now wires `writer_waiting_in`/`writer_waiting_inhibitor`, but still omits `ParkedWaiter` input on `TokioRwLockWrite`. |
| **FP-M8** | `AsyncTimeout` & `UncommittedEffect` (`tokio_async.rs`, `plugin.rs`) | *(Mitigated)* Non-timeout branch still explores `inner_func` without wall-clock deadline | `AsyncTimeout` now races `inner_func` against a synthetic timer via `PendingSelectCancel`/`SelectWinCancel` (cancelling `inner_func` mid-flight and releasing guards); `attach_uncommitted_effects_for_unit` uses forward BFS to check post-effect suspend reachability, suppressing post-final-`.await` `PN042` FPs. |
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
| **FN-F2** | **Partial Unwind / Cleanup coverage** (`callback.rs`, `mir_to_cir.rs`, `plugin.rs`) | Implicit `Assert` / `Drop` panic unwind edges and non-lock cleanup paths skipped | Explicit `Panic`, `Call`, `LockAcquire`, and `DropGlueCall` preserve `unwind`, and `plugin.rs` automatically includes cleanup blocks + `func_unwind_ends` for explicit panics, `can_unwind_funcs`, and cleanup blocks containing `DropGlueCall`/`LockAcquire`/`LockRelease` (`tikv-issue4686` fixed). `UnwindCompat::unwind_enabled_compat()` still defaults to `false`, so `Assert`/`Drop` implicit unwinds and remaining cleanup blocks stay simplified (`CleanupPathSimplified`). |
| **FN-F3** | **Monomorphization dedup by `DefId` & entry-function requirement** (`mir_to_cir.rs`, `callback.rs`) | 2nd+ closure/type instantiation of generic helpers dropped; standalone libraries without an executable caller skipped | `seen_defs.insert(def_id)` translates only the first `Instance`. Analysis strictly requires an executable entry function (`tcx.entry_fn(())`, e.g., a binary or `--examples` / `--example <NAME>` target); standalone library crates and `--test` harnesses are skipped cleanly, and library code is analyzed via cross-crate MIR expansion from an executable driver. |
| **FN-F4** | **Indirect-call & `dyn Trait` coverage limits** (`callgraph.rs`, `pta/builder.rs`, `analysis.rs`) | *(Mitigated for `dyn Trait` & `Pin<Box<dyn Future>>`)* Generic fn ptrs and external unmodeled closure callbacks remain conservative | Concrete trait impls, `dyn Trait` virtual dispatch (with custom DST field offsets and trait/HRTB/supertrait filtering), `<Pin<Box<dyn Future>> as Future>::poll` wrapper virtual dispatch, `ShimKind::ClosureOnce` unwrapping, `Fn*` tuple-arg unpacking, and up to 16 PTA + 8 CallGraph fixed-point rounds are supported; polymorphic/generic fn ptrs and unmodeled external FFI callbacks fall back conservatively (`UnknownModel`). |
| **FN-F5** | **Single-receiver `BlockingCollector` & remaining alias/drop gaps** (`blocking.rs`, `ownership.rs`, `pta/builder.rs`) | Conditional locks, `IndexMut` missed | `Arc::clone` / `core::clone` receiver tracing, prefix-inclusive aggregate return/param flow, projected closure upvars, `mem::replace`/`ptr::read` PTA, and `&Condvar` / `parking_lot::Condvar` (peeling `TyKind::Ref`) are handled; `resolve_guard_receiver` still picks the first chain. |
| **FN-F6** | **Composite struct `Drop` depth 8 & external destructors** (`mir_to_cir.rs`, `callgraph.rs`) | Third-party crate destructors (or nesting > depth 8) skipped by default | `collect_custom_drop_defs_matching` (`MAX_CUSTOM_DROP_DEPTH = 8`) now traverses all composite fields (also wired for `core::mem::drop`/`std::mem::drop` via `DropGlueCall { callee_funcs: Vec<u32> }`); sibling Cargo workspace destructors expand automatically under `--expand-scope workspace`, while third-party crate destructors stay skipped unless named via `--expand-crates` / `-l`. |
| **FN-F7** | **Shared-mem, atomic, channel & scope gaps** | Direct `static mut`, raw `UnsafeCell::get`, `NonNull`, `compare_exchange_weak`/`fence`/`fetch_update`; `flume`/`broadcast`/`watch`; `>32` upvars; unexpanded third-party crates | `Cell`, `RefCell`, `Rc::clone`, `core::ptr::{read*,write*,replace,swap}`, `std::thread::Scope::spawn`/`join`, and workspace-member MIR (`--expand-scope workspace`, or third-party penetration via `--expand-crates` / `-l`, bounded by `-b` and primitive API stops) are now supported; remaining patterns are omitted by frontend recognizers or filtered out by `should_ignore_function`. |

### 3.2 Petri Net Modeling (`crates/pn-model/`)

| ID | Mechanism & Location | Missed Bug | Exact Root Cause |
| --- | --- | --- | --- |
| **FN-M1** | **Multi-target may-alias Lock/Tokio wiring** (`plugin.rs`, `sync_locks.rs`, `tokio_async.rs`) | *(Mitigated for locks/permits)* | `multi_guard_held` / `multi_permit_held` now track multi-target and fallback acquires/releases across `LockAcquire`, `LockRelease`, `SemaphoreAcquire`, `SemaphoreRelease`, `Drop`, and `select!` cancellation; `Condvar` / `Channel` still use first-match in some paths. |
| **FN-M2** | **Reusable `Barrier` & `OnceCall::init_func`** (`condvar_sync.rs`) | *(Fixed for constant/resolved cases)* Dynamic `Barrier::new(n)` defaults to `2` | `Barrier` now implements reusable multi-phase reset semantics (`arrived`/`released` + `trip_t`) using extracted constant `parties`; `OnceCall` lowers `init_func` while holding in-progress state so re-entrant calls block on `done`. |
| **FN-M3** | **Summary `Mutex` cap=2 & zero-cap / closed-channel sends** (`sync_locks.rs`, `channels.rs`) | 2-thread AB-BA on *same* indexed element missed | Zero-cap `sync_channel(0)` / `bounded(0)` now uses a true rendezvous handshake (`rendezvous_ack`) alongside non-blocking `closed_t` guarded by `Read(closed_flag, 1)`; summary `Mutex` cap `2` still permits simultaneous holds on one indexed element. |
| **FN-M4** | **Single-instance closures & `AsyncTimeout`** (`plugin.rs`, `summary.rs`, `tokio_async.rs`) | Self-contention across 2 spawns of same closure missed | `AsyncTimeout::inner_func` now races a synthetic timer with mid-flight `SelectWinCancel` cancellation (`PN042` fixed); non-summarized closures still share `FuncStart(cap=1)`. |
| **FN-M5** | **`UncommittedEffect` coverage in `select!`** (`plugin.rs`, `tokio_async.rs`, `mir_to_cir.rs`) | *(Mitigated for `tokio::sync::Barrier::wait()`)* Other unmodeled cancel-unsafe futures outside `CancelUnsafeIo`/`BarrierWait`/locks still require explicit modeling | `tokio::sync::Barrier::wait()` is now lowered asynchronously (including `CirSelectBranch::BarrierWait` inside `select!`) with `UncommittedEffect` tracking across `BarrierArrive -> WaitWake` and `ParkedWaiter` cancellation cleanup (`tokio-issue6493` detects both `PN042` and `PN001`). |
| **FN-M6** | **No `RuntimeWorkerPool` & silent `NoopControl` fallbacks** | Tokio/Rayon executor worker starvation missed | No bounded worker-pool place (`OpaqueCalleeSkipped` / `UnresolvedJoinTarget` warnings are emitted when falling back). |
| **FN-M7** | **`--timer-order` & SC-only atomic semantics** (`plugin.rs`, `atomics.rs`) | Cumulative sleeps, `main` leading timers, and hardware weak-memory reorderings out of scope | `--timer-order` compares literal single-wait durations; hardware weak-memory store-buffer modeling was intentionally removed (SC interleaving semantics only). |

### 3.3 Engine, Detectors & Reporting (`pn-engine/`, `pn-check/`, `pn-report/`)

| ID | Mechanism & Location | Missed Bug | Exact Root Cause |
| --- | --- | --- | --- |
| **FN-E1** | `state_limit` truncation (`explore.rs`, `symbolic.rs`) | Deep bugs unreachable past `50_000` states (non-deadlock truncation paths suppress `PN003`/`PN005`) | Default cap `50_000` stops explicit BFS; when explicit search truncates with zero deadlock states (or under `--symbolic-check`), `analyze_deadlock_structurally` emits an exact Siphon/Trap verdict on `N*` (`Inconclusive` if >256 places or unsupported arcs). |
| **FN-E2** | Weak saturating capacity & `weight == 0` 1-safe arcs (`explore.rs:122, 295-317`) | Overflow token loss hides buffer/over-release bugs | Outputs and `BroadcastTo` targets clamp silently at `capacity`. |
| **FN-E3** | General POR edge cases when `--por` is explicitly requested (`por.rs`) | Unsupported non-standard arcs disable POR ample shrinking | Property-tailored `PorMode` now enforces C4 for `Branching`, strong C3 cycle provisos for `Branching`/`Liveness`, and restricts sleep sets to `Safety`, avoiding branching/cycle soundness loss. |
| **FN-C1** | **`PN001` suppresses `PN002` & `PN003` single-witness filter** (`detectors.rs:393, 478, 533`) | `PN002` when a global deadlock exists, secondary wait cycles, and read-read RwLock re-entry missed | `PN001` early-returns; `PN002` breaks on first `ContendWait`; `PN004` skips RwLock read-read re-entry. |
| **FN-C2** | **Bounded multi-path `held_locks` BFS** (`eval_ctx.rs`) | *(Fixed up to `MAX_HELD_SETS_PER_STATE = 16`)* States reachable with `> 16` distinct held-lock combinations drop excess combinations | `EvalContext::build` now runs a product BFS over `(state, held_locks)` capped at `16` distinct lock sets per state and stores exact `witness_prefix` paths for `PN004` / `PN040`. |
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
