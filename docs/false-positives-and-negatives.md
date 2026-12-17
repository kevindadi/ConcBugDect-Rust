# False Positives & False Negatives Guide

> Language: **English** | [简体中文](zh-CN/false-positives-and-negatives.md)

This document catalogs all known sources of **False Positives (FP)** and **False Negatives (FN)** across the ConcBugDect-Rust pipeline—from MIR extraction and k-CFA pointer analysis to Petri net modeling, state-space exploration, detectors, and report generation—grounded directly in the current implementation.

---

## 1. Theoretical Baseline: Untimed P/T Net Soundness

ConcBugDect-Rust models concurrent Rust programs as **untimed Place/Transition (P/T) Petri nets**:
1. **Timing Over-Approximation**: Execution speeds, scheduler delays, and thread interleavings are modeled as unconstrained non-deterministic choices ($[0, +\infty)$).
2. **Value-Insensitive Branching**: General arithmetic values and heap shapes are abstracted away by default. In principle, value-insensitive branching admits **FPs** while preserving **soundness (no FNs)** whenever concurrency edges and resource identities are faithful.
3. **Practical Tradeoffs & Current Gaps**: Bounding state spaces (capacities, `state_limit`, single-instance functions) and unmodeled Rust constructs (unwind edges, `&mut` container writes, inactive `AliasUnknownPolicy`) introduce both **structural FPs** and **unsoundness FNs** documented below.

---

## 2. Catalog of False Positives (FPs)

### 2.1 MIR Frontend & k-CFA Pointer Analysis (`src/frontend/`, `src/memory/`)

| ID | Mechanism & Location | Observed FP | Exact Root Cause |
| --- | --- | --- | --- |
| **FP-F1** | Non-dereferenced `RawPtr` assignment treated as write (`src/frontend/mir_to_cir.rs:1233-1244`) | Concurrent readers of `*p` report `PN010` data race | `raw_ptr_locals.contains(&dest.local)` **never checks `dest.projection` for `ProjectionElem::Deref`**, emitting `SharedMemAccess { is_write: true }` on `let p = ptr;`. |
| **FP-F2** | Over-broad `type_param_groups` / `may_alias_via_type_param` (`src/memory/pta/adapter.rs:75-137, 205-210, 304-327`) | Distinct locks/atomics collapse into one resource | Unifies parameters at the same index with the same normalized type across unrelated functions; when `same_func == true`, skips the index check and aliases distinct same-typed params (`fn f(a: &Mutex<T>, b: &Mutex<T>)`). |
| **FP-F3** | Context-insensitive heap allocations in k-CFA (`src/memory/pta/loc.rs:110-116`, `builder.rs:985-992`) | Factory helpers merge distinct locks | `LocArena::heap` always uses `Context::empty()` even when `pta_k >= 1`; repeated calls to `make_mutex()` share one heap node. |
| **FP-F4** | Array/slice index collapsing & projection depth cap (`builder.rs:410-420`, `model/index.rs:28-35`, `loc.rs:20`) | `arr[0]` and `arr[1]` alias, causing `RwLock`/data-race FPs | `Index`/`ConstantIndex`/`Subslice` collapse to `ProjKind::Index`; `IndexModel` copies container to result; `FIELD_DEPTH_CAP = 8` truncates deeper paths. |
| **FP-F5** | Intraprocedural-only summary loop tagging (`src/memory/pta/builder.rs:299-357`) | Locking two items from a loop-called factory self-deadlocks | `compute_mir_loop_bbs` only marks allocations directly inside the same function's loop body as `summary_nodes`, leaving factory-returned locks at capacity `1`. |
| **FP-F6** | Channel pairing by `(ChannelKind, elem_ty)` & global first bound (`mir_to_cir.rs:214-252, 3197-3289`) | Independent same-typed channels share tokens or get wrong bound | `pair_key` ignores PTA identity (`"tokio_mpsc:i32"`); `detect_mpsc_bound` applies the first constant bound found anywhere in the crate globally. |
| **FP-F7** | Boolean-only unprojected `PredicateFlag` (`mir_to_cir.rs:1405-1580`) | Correlated `enum`/await branches explore infeasible paths | Only tracks unprojected `bool` locals; ignores `enum` discriminants, coroutine-saved `bool`s across `.await`, and negated/computed expressions. |
| **FP-F8** | Hardcoded `BarrierWait { parties: 2 }` (`mir_to_cir.rs:2665-2676`) | `Barrier::new(1)` always deadlocks | Ignores the actual `Barrier::new(n)` argument. |
| **FP-F9** | Single-field projection truncation (`blocking.rs:373-379`, `pointsto.rs:53-61`) | Nested struct locks (`self.a.mu` vs `self.b.mu`) merge | `DefSource::Borrow` keeps only the last `Field`, while `AliasId::from_place` keeps only the first. |
| **FP-F10** | `UnknownModel` copies all args into return (`pta/model/unknown.rs:29-42`) | Unrelated arguments pollute return value points-to sets | Emits `dest ⊇ arg_i` for every place argument of opaque external calls. |
| **FP-F11** | `spawn_blocking` misclassified as `TokioTask` (`src/config.rs:231`, `mir_to_cir.rs:2837`) | Blocking I/O inside `spawn_blocking` triggers `PN043` | `default_async_spawn` (`tokio...::spawn`) lacks a word boundary and matches `tokio::task::spawn_blocking`. |
| **FP-F12** | Loop `Interval::tick()` fixed at `duration_ns = 0` (`mir_to_cir.rs:948-956`) | Periodic tick out-prioritizes all timers under `--timer-order` | Keyed on `(iv_slot, bb_idx)`, so a single loop-body `.tick().await` stays at `tick_ord == 0`. |
| **FP-F13** | Bare-name `atomic_api_from_name` & `compare_exchange` `failure_ord` (`mir_utils.rs:10-19`, `mir_to_cir.rs:2934-2944`) | Non-atomic `load`/`swap` tagged or CAS under-synchronized | Matches last path segment only; `ReadWrite` reads last arg (`failure_ord`) instead of `success_ord`. |
| **FP-F14** | Non-coroutine/non-Sleep `select!` arms lowered as `ExternalReady` (`mir_to_cir.rs:2768-2812, 3743-3773`) | Blocked `mpsc::recv` / `Notify` arm wins unconditionally | `ExternalReady` has no blocking precondition and can preemptively cancel sibling arms. |

### 2.2 Petri Net Modeling (`crates/pn-model/`)

| ID | Mechanism & Location | Observed FP | Exact Root Cause |
| --- | --- | --- | --- |
| **FP-M1** | Multiple `Return` blocks share one `return_trans` (`plugin.rs:1423-1438`) | Functions with early `return` always deadlock | Every non-pending `Return` block adds `Input(bb_last, 1)` to the same `ctx.return_trans`, requiring all return blocks marked simultaneously. |
| **FP-M2** | Monotonic `OrderingSeg` advancement (`atomics.rs:201-249`, `plugin.rs:447-461`) | `Acquire`/`Release`/`SeqCst` inside loops, branches, or multi-called functions deadlock | `ctx.seg_place` advances linearly by block order (`seg_0 -> seg_1 -> ...`), starving re-visited blocks. |
| **FP-M3** | Context-insensitive single-instance `CirFunc` (`plugin.rs:342-360`, `tasks.rs:39-68`) | Spawning same closure twice or concurrent helper calls deadlock | Each `CirFunc` has one `FuncStart(cap=1)` and `FuncEnd(cap=1)`. |
| **FP-M4** | `Semaphore` hardcoded `initial = 1` (`tokio_async.rs:175-190`) | `Semaphore::new(N >= 2)` or `acquire_many(k >= 2)` deadlocks | Ignores actual permit count and initializes pool with `1` token. |
| **FP-M5** | `Condvar::notify_all` & `TokioNotify::notify_waiters` emit 1 token (`condvar_sync.rs:178-213`, `tokio_async.rs:593-609`) | Waking `>= 2` concurrent waiters leaves 2nd+ stuck | Both `cv_place` and `permit_p` have `cap = 1` and receive weight `1` instead of broadcasting. |
| **FP-M6** | Summary `RwLock` keeps full write weight & summary `Mutex` capped at 2 (`sync_locks.rs:60-89`, `tokio_async.rs:73-95`) | Locking 2 summary `RwLock`s or `>= 3` summary `Mutex`es deadlocks | Summary `RwLock` write still consumes 10 tokens; summary `Mutex` caps at `2`. |
| **FP-M7** | `Drop` ignores projected guards & `LockRelease` lacks fallback (`sync_locks.rs:230, 271`) | Struct-field guards never release on `Drop` | `CirTerminator::Drop { local }` queries `field: None` only; `LockRelease` skips `lock_receiver_lookup`. |
| **FP-M8** | `ScopedThread` joins at `FuncReturn` (`tasks.rs:69-90`) | Conditional scoped spawns deadlock `FuncReturn`; post-scope code races | Wires `c_end` to function exit rather than scope end. |
| **FP-M9** | Loop `Vec<JoinHandle>` pops only 1st handle (`tasks.rs:104-110`) | `for h in handles { h.await }` deadlocks on iteration 2 | `vec_spawn_ends.pop_front()` runs statically once per `Join` BB. |
| **FP-M10** | Preemptive interleaving of cooperative async / `select!` branches (`tokio_async.rs:751-930`) | Single-threaded tasks holding sync locks between `.await`s contend | All units/branches interleave freely at every Petri net transition. |
| **FP-M11** | `--timer-order` FPs (`plugin.rs:1256-1262, 1310-1335`) | Full bounded channels, barriers, or writer-blocked `RwLockRead` starve slower timers | Those waits do not reset `TimerEpoch`; `PendingContendYield` ignores `WriterWaiting` and omits `ParkedWaiter` input on `TokioRwLockWrite`. |
| **FP-M12** | `AsyncTimeout` does not abort hanging `inner_func` & `UncommittedEffect` unit-global check (`tokio_async.rs:689-722`, `plugin.rs:1655-1707`) | `timeout(d, hanging_fut)` deadlocks; post-last-`.await` mutation triggers `PN042` | `timeout` explores full `inner_func` execution; `attach_uncommitted_effects_for_unit` checks `has_suspend` globally rather than post-effect reachability. |
| **FP-M13** | Unbounded channel saturation (16), empty `CoroutineDrop` sink & `by_local` transitivity | >16 unconsumed sends lost; empty `CoroutineDrop` blocks; unprojected local merges fields | `DEFAULT_CHANNEL_CAPACITY = 16`; empty `CoroutineDrop` emits 0 transitions; `by_local` bridges distinct fields via `field: None`. |

### 2.3 Engine, Detectors & Reporting (`pn-engine/`, `pn-check/`, `pn-report/`)

| ID | Mechanism & Location | Observed FP | Exact Root Cause |
| --- | --- | --- | --- |
| **FP-E1** | `state_limit` frontier states with `out_degree == 0` (`explore.rs:393, 451, 572`, `eval_ctx.rs:146`, `ctl.rs`, `ltl.rs`) | Truncation causes spurious `PN003`, `PN005`, `INV: !deadlocked`, and LTL liveness failures | Unseen successors leave frontier states with `out_degree == 0` in CSR; `EvalContext`, `ctl.rs`, and `ltl.rs` treat `out_degree == 0` as terminal/stuttering sinks. |
| **FP-E2** | `remove_pure_self_loops` deletes spin cycles (`reduce.rs:116-149`) | Spin/livelock turns into `PN001` `GlobalDeadlock` | Dropping an unprotected `NoopControl` self-loop that was the sole enabled transition creates a dead state. |
| **FP-E3** | `fuse_linear_sequences` vs `Reset` & empty `VisibleSet` extras (`reduce.rs:151-238`, `callback.rs:338`) | `Reset` wipes fused outputs; `--spec` `Control` places vanish | Fusion does not guard against `Reset` on `t_in`; `callback.rs` passes `&[]` for `extra_places`. |
| **FP-C1** | `PN002` `CycleDeadlock` missing escape check (`detectors.rs:427-479`) | Any unrelated background loop while waiting triggers `PN002` | Checks only cycles inside `M[ContendWait] > 0` without verifying whether the waiting unit can enable `AcquireEnter`. |
| **FP-C2** | `PN006` `Starvation` evaluated without fairness (`detectors.rs:706-712`) | Any concurrent loop starves waiting threads | Evaluates `AG(contends -> AF(!contends))` with `fairness = &[]`. |
| **FP-C3** | `PN020` syntactic `AV1`–`AV3` & `WeakMP` DFAs (`trace_automata.rs:174-706`) | Valid CAS loops, mutex-protected or unrelated `Relaxed` atomics trigger `PN020` | `AV1`–`AV3` lack dataflow dependence and stage resets and map `AtomicRmw` to `Store`; `WeakMP` ignores mutexes, fences, channels, and `Spawn`/`Join`. |
| **FP-C4** | `PN044`, `PN005`, and `PN030` over-broad triggers (`detectors.rs`) | Unrelated deadlock holding `Sender` fires `PN044`; `PN005` duplicates `PN001`; pre-held guards fire `PN030` | `PN044` inspects all `deadlock_states`; `PN005` skips global-deadlock filtering; `PN030` assumes locks are acquired inside the analyzed scope. |
| **FP-C5** | Substring `--spec` name matching & `eval_eg_fair` Compassion bug (`eval_ctx.rs:360-402`, `ctl.rs:341`) | `"t1"` matches `"t10"`; spurious `AF_fair` failures | `UnitRef`/`ResRef`/`PlaceRef` use `.contains(...)`; `eval_eg_fair` restricts stems from passing through Compassion-pruned states, under-approximating `EG_fair`. |

---

## 3. Catalog of False Negatives (FNs)

### 3.1 MIR Frontend & k-CFA Pointer Analysis (`src/frontend/`, `src/memory/`)

| ID | Mechanism & Location | Missed Bug | Exact Root Cause |
| --- | --- | --- | --- |
| **FN-F1** | **Root `pn.toml` `'r...'` regex prefix typo** (`pn.toml:32-60`) | Thread, Condvar, mpsc, and atomic APIs fail to match from repo root | Auto-loaded `./pn.toml` compiles literal `'rstd::...'` with a leading `'r'`, overriding built-in defaults. |
| **FN-F2** | **`UnknownModel` omits `&mut` write-through** (`pta/model/unknown.rs:4-5, 29-42`) | Locks/pointers stored via `Vec::push`, `HashMap::insert`, `mem::swap` lose aliases | External `&mut` parameters generate no `Store` constraints. |
| **FN-F3** | **`AtomicPtrStoreModel` bug & missing `load`/`swap`** (`pta/model/atomic.rs:33-42`) | Raw-pointer data races shared via `AtomicPtr` missed | Emits `Copy { dst: arg0, src: arg1 }` instead of `Store`, and `load`/`swap`/`compare_exchange` fall through to `UnknownModel`. |
| **FN-F4** | **`expand_aggregate_copy` reverses paths & skips `Deref`/tuples** (`pta/builder.rs:590-621`) | Nested aggregate / tuple / deref-copy aliasing lost | Calls `src_prefix.rev()`, inverting field paths, and skips `Deref` and `TyKind::Tuple`. |
| **FN-F5** | **`leaf_field_paths` skips `enum` / `union` / `Coroutine`** (`pta/typeutil.rs:50-78`) | `Option<Arc<Mutex<T>>>` / enum-wrapped locks lose inner fields | Falls into `_ => out.push(path)` without flattening variant fields. |
| **FN-F6** | **`std::sync::Mutex::lock().unwrap()` across `.await` missed** (`blocking.rs:423-461`) | Projected `std::sync::MutexGuard` in coroutine state skips `PN040` / release | `lock()` returns `LockResult`; subsequent `unwrap()` into coroutine field is skipped by `destination.projection.is_empty()`. |
| **FN-F7** | **`Assert`-terminated blocks drop all `SharedMemAccess`es** (`mir_to_cir.rs:1201-1202`) | Raw-pointer reads/writes in arithmetic/indexed blocks erased | `skip_stmts = matches!(bb.terminator.kind, TerminatorKind::Assert { .. })` under `OptLevel::No`. |
| **FN-F8** | **Unwind / Cleanup paths disconnected** (`callback.rs:614-618`, `mir_to_cir.rs:2071-2077`, `plugin.rs:1439-1514`) | Panic-time `Drop` double-locks / sender drops missed | `unwind_enabled_compat()` returns `false`; `Assert`/`Panic`/`Drop` drop `unwind`; `pn-model` never emits edges along `unwind` targets. |
| **FN-F9** | **Monomorphization dedup by `DefId`** (`mir_to_cir.rs:68, 86-88`) | 2nd+ closure/type instantiation of generic helpers dropped | `seen_defs.insert(def_id)` translates only the first `Instance`. |
| **FN-F10** | **Indirect-call & `dyn Trait` coverage limits** (`callgraph.rs:119-223`, `pta/builder.rs:481-527`, `analysis.rs:383-407`) | Non-`Fn*` `dyn Trait` methods, generic fn ptrs, multi-hop chains missed | Only `FnPtr` & `Fn/FnMut/FnOnce` expanded (1 callgraph round, 2 solver rounds); non-local/generic items skipped. |
| **FN-F11** | **Single-receiver `BlockingCollector` & broken `ownership.rs` matchers** (`blocking.rs`, `ownership.rs`) | Conditional locks, `&Condvar`, `parking_lot::Condvar`, `ptr::read`, `IndexMut` missed | `resolve_guard_receiver` returns on first chain; `is_ptr_read` checks `::<` (absent in `def_path_str`); `Condvar` skips refs & `parking_lot`. |
| **FN-F12** | **Composite struct `Drop` truncated to 1st field & depth 3** (`mir_to_cir.rs:2214-2231`, `callgraph.rs:569`) | 2nd+ field custom `Drop::drop` concurrency missed | Returns on first resolved local destructor; ignores external crate destructors. |
| **FN-F13** | **Shared-mem, atomic, channel & scope gaps** | Direct `static mut`, `ptr::read/write`, `NonNull`, `UnsafeCell`, `Call`-arg derefs; `compare_exchange_weak`/`fence`/`fetch_update`; `Semaphore::acquire_many(n)` (hardcoded 1); `flume`/`broadcast`/`watch`; `>32` closure upvars; `::tests::`/`::fmt::`/external crates | Omitted by frontend recognizers or filtered out by `should_ignore_function` / `is_local()`. |

### 3.2 Petri Net Modeling (`crates/pn-model/`)

| ID | Mechanism & Location | Missed Bug | Exact Root Cause |
| --- | --- | --- | --- |
| **FN-M1** | **`conservative_unknown_alias` is ignored** (`alias_unifier.rs:27`, `cir.rs:104-108`) | Unknown/unsolved pointers default to optimistic non-aliasing | `_conservative_on_empty` is unused; `PointsToIndex::may_alias` returns `false` on empty sets. |
| **FN-M2** | **First-match-only `.next()` in Lock/Tokio/Condvar/Channel plugins** (`sync_locks.rs:145`, `tokio_async.rs:238`, `condvar_sync.rs:194`, `channels.rs:301`) | Multi-target may-alias locks/channels drop 2nd+ candidates | Unlike `AtomicModel`/`SharedMemModel`, only the first matched resource is wired. |
| **FN-M3** | **`Condvar` `initial=1`, single-phase `Barrier`, atomic `OnceCall`** | Un-notified `std::sync::Condvar::wait`, 2nd-round `Barrier`, re-entrant `Once` deadlocks missed | `Condvar` pre-seeded token masks lost wakeups; `Barrier` `Read` never resets; `OnceCall` omits init closure body. |
| **FN-M4** | **Summary `Mutex` cap=2 & `sync_channel(0)` clamped to 1** (`sync_locks.rs:72`, `channels.rs:61`) | 2-thread AB-BA on *same* indexed element & rendezvous deadlocks missed | Cap `2` allows simultaneous lock holds; cap `1` allows unblocked 1st send. |
| **FN-M5** | **Single-instance closures & `AsyncTimeout` excluded from `cancellable_funcs`** (`plugin.rs:342-360, 702`) | Self-contention across 2 spawns of same closure & `PN042` inside `timeout` missed | `FuncStart(cap=1)` shares one unit; `AsyncTimeout::inner_func` not marked cancellable. |
| **FN-M6** | **`UncommittedEffect` ignores callee suspends & `AcquireTry`** (`plugin.rs:1664-1688`) | `select!` branches suspending in callees or `Mutex::lock().await` miss `PN042` | Checks suspend transitions only inside the local branch unit and skips `AcquireTry`. |
| **FN-M7** | **No `RuntimeWorkerPool`, unwired `ChannelClosed`, silent `NoopControl` fallbacks** | Executor worker starvation, send-on-closed, unresolved `Join`s missed | No bounded worker-pool place; `ChannelClosed` unused; unresolved ops rarely emit `ApproximationWarning`. |
| **FN-M8** | **`--timer-order` & weak-memory RMW gaps** (`plugin.rs:1078-1337`, `atomics.rs:148`, `tokio_async.rs:992`) | Cumulative sleeps, `main` leading timers, `Relaxed` RMW buffering missed | Compares per-site literal durations; `main` leading timer sets `pre_armed=true` without arming; `StoreBuffer` skips `AtomicRmw`/`CmpXchg`. |

### 3.3 Engine, Detectors & Reporting (`pn-engine/`, `pn-check/`, `pn-report/`)

| ID | Mechanism & Location | Missed Bug | Exact Root Cause |
| --- | --- | --- | --- |
| **FN-E1** | **`state_limit` truncation & parallel `next_id` burn** (`explore.rs:393, 572`) | Deep bugs unreachable past `50_000` states; parallel mode truncates early | `next_id.fetch_add` runs before `try_insert`, burning IDs on races. |
| **FN-E2** | **Weak saturating capacity & `weight == 0` 1-safe arcs** (`explore.rs:122, 295-317`) | Overflow token loss hides buffer/over-release bugs | Outputs clamp silently; `BroadcastTo` skips destination `cap`. |
| **FN-E3** | **Static POR unsound for CTL & weak LTL cycle proviso** (`por.rs`, `explore.rs:407-466`) | `--por` can miss `PN003`/`PN005`/`PN006` or LTL cycles | Lacks branching-time C4 proviso; `all_hit_existing` + sleep sets can prune cycle-closing edges (active in `Deadlock`/`Starvation`/`Async`). |
| **FN-C1** | **`PN041` unimplemented, `PN001` suppresses `PN002`, `PN003` single-witness filter** (`detectors.rs:393, 478, 533`) | Channel-closed errors, `PN002` when a global deadlock exists, secondary wait cycles missed | `PN041` never emitted; `PN001` early-returns; `PN002` breaks on first `ContendWait`; `PN004` skips RwLock read-read re-entry. |
| **FN-C2** | **Single-visit BFS `held_locks`** (`eval_ctx.rs:196-321`) | Alternative path holding a lock misses `PN004` / `PN040` | `held_locks[d]` only captures the first BFS path reaching state `d`. |
| **FN-C3** | **`PN044` global-only scan & `PN020`/`PN030` scope limits** (`detectors.rs`, `trace_automata.rs`) | Partial channel hangs, `CombinatorBranch` `AsyncAwaitAV`, SB/LB weak memory, per-unit order violations missed | `PN044` checks only `deadlock_states`; `WeakMP` covers 2-thread MP only; `PN030` `O(lock)` is not per-unit/multiplicity-counted. |
| **FN-C4** | **`ltl.rs` / `ctl.rs` bugs & hard caps** (`ltl.rs:452, 197`, `ctl.rs:59-100`) | `G(a U X(b))`, Fair-CTL edge fairness, large `--spec` formulas missed/skipped | `satisfies_trivial` omits `Nnf::X` from `old`; Compassion prunes whole product nodes; GBA caps (`>48` U/F, `>512` states, `>64` ptLTL nodes, mixed past+future) skip verification. |
| **FN-R1** | **Foata `commute_for_min_switches` witness distortion** (`refiner.rs:128-160`) | Reordered cross-place witness steps & broken state IDs in `report.html`/`report.json` | Commutes solely by Petri net place independence without updating `from_state`/`to_state`. |

---

## 4. Triage & Tuning Guide

| Symptom | Diagnostic Flags | What to Inspect |
| --- | --- | --- |
| Suspected infeasible branch **FP deadlock / race** | `--viz-cir --viz-petrinet` | Check `cir.txt` for missing `predicate_guard`, `ExternalReady` `select!` arms, multi-`Return` functions, or loop `OrderingSeg`. |
| Suspected **FP alias over-merge** | `--viz-pointsto -m pointsto` | Inspect `points_to_report.txt` for `type_param_groups`, factory context-insensitive heaps, or `Index` container collapsing. |
| Unexpected `--timer-order` **FP / FN** | Compare with `--timer-order` disabled | Check whether channel/barrier/`RwLockRead` blocks fail to reset `TimerEpoch`, or loop `Interval::tick` stays at `0ns`. |
| Deep bug missed or `summary.json` shows `truncated: true` | `--state-limit 0 --threads 4` | Lift the `50_000` state cap; avoid `--por` when debugging `CTL`/`Starvation`/`DataRace`. |
| Missing functions / wrapper crates (**FN**) | `--full --viz-callgraph` | Verify `callgraph.dot` for unreached `dyn Trait` dispatch, external crates, or `should_ignore_function` skips. |
| Stdlib concurrency APIs unmatched (**massive FN**) | Inspect CWD for `pn.toml` | Pass an explicit clean `--config` (or fix `'r...'` regex prefixes in local `pn.toml`). |
| Suspected net reduction dropping `--spec` places | `--no-reduce --viz-petrinet` | Compare `petrinet_raw.dot` vs `petrinet.dot` to confirm `Control` places were not fused away. |
