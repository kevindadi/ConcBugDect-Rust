# Track C Roadmap: State-Space Engine & Formal Verification Extensibility (`E6`–`E9`)

> **Status**: Proposal / RFC for feasibility review (no Rust code implementation in this PR)  
> **Scope**: `crates/pn-engine/`, `crates/pn-check/`  
> **Non-Scope**: Does **not** address or supersede open bug-fix issues `#49`–`#53` (tracked independently).

---

## 1. Goals & Architectural Invariants

Track C evolves the pure-Rust state-space engine (`pn-engine`) and formal verification suite (`pn-check`) in four high-leverage dimensions: simulation-only multi-instance fidelity, scalable POR + structural reduction, on-the-fly & allocation-free checking, and stronger temporal/structural/happens-before provers.

Every proposal strictly preserves [`AGENTS.md`](../AGENTS.md) and [`crates/AGENTS.md`](../crates/AGENTS.md):

- **Strict Single-Instance Static Net Topology (Invariant #1 — Non-Negotiable)**: `CompiledNet` remains strictly 1-to-1 MIR-faithful (one static subnet per MIR function/closure). **E6** introduces dynamic instance identity **exclusively inside `pn-engine`'s opt-in runtime simulation marking**, never modifying static net topology or duplicating subnets in `pn-model`.
- **SC Interleaving Semantics Only**: No hardware weak-memory store buffers are reintroduced; **E9**'s happens-before tracker operates strictly over SC execution traces.
- **Zero Compiler Coupling**: Zero `rustc_*` imports inside `crates/pn-engine` and `crates/pn-check`.

---

## 2. Capability Checklist

- [ ] **[E6]** Opt-in simulation-only dynamic instance-tagged token exploration (`ExploreConfig::max_dynamic_instances`) with on-the-fly canonical symmetry reduction in `pn-engine`
- [ ] **[E7]** Parallel lock-free POR (`explore_parallel_por`), structural single-spawn Path A POR, DFS `on_stack` C3 proviso, bidirectional `ReductionMapping`, and Stage 0 constant-place / dead-transition folding
- [ ] **[E8]** Pluggable `ExploreObserver` (on-the-fly checking & `max_depth` bounded exploration), expanded `engine_bench` suite, and pre-compiled `AtomPred` / direct `Ord` evaluation in `pn-check`
- [ ] **[E9]** Recursive Fair-CTL complete lasso synthesis (`PN006`/`PN002`), unified transitive Vector-Clock Happens-Before engine (`WeakMP`/`PN020`), generalized weighted-net siphon/trap verification (`symbolic.rs`), and modular `Detector` registry

---

## 3. Detailed Technical Proposals

### E6. Simulation-Only Dynamic Instance-Tagged Tokens with Symmetry Canonicalization (`pn-engine`)

#### Problem Statement
Because `CompiledNet` maps each MIR function/closure to a single static subnet (`FuncStart(1)` -> `FuncEnd(1)`), spawning the same closure twice (e.g., `for _ in 0..2 { thread::spawn(worker); }`) injects two indistinguishable tokens into `worker`'s 1-safe control places. Under colorless 1-safe clamping, those tokens collide and collapse, hiding worker-vs-worker deadlocks, self-contention, and concurrent data races across two instances of the same closure.

#### Proposed Architecture
Add an **opt-in** simulation mode in `crates/pn-engine` (`ExploreConfig::max_dynamic_instances: Option<u8>`, default `None` so existing colorless `CompactMarking` exploration is untouched):

1. **Dynamic Marking Representation (`crates/pn-engine/src/dynamic_instances.rs`)**:
   - **Colorless places** (`PlaceRoleKind::is_resource()`, `UnwindSink`): stored in a compact resource count vector (identical to standard P/T semantics).
   - **Instance-tagged places** (`FuncStart(u)`, `Control(u)`, `ContendWait { unit: u, .. }`, `ParkWait { unit: u, .. }`, `FuncEnd(u)`): carry a bounded multiset of `(PlaceId, InstanceId)` pairs (`InstanceId = u8`, capped per `ExecUnitId` at `max_instances`).
   - **Firing Rules over the Unmodified Static Net**:
     - **Intra-unit transition `t` (`t.unit == Some(u)`)**: binds an active `inst_id` present on all `u`-owned input places of `t`, consumes `(in_p, inst_id)` + colorless resource inputs, and produces `(out_p, inst_id)` + colorless resource outputs. Two concurrent instances of `u` never collide or clamp on `u`'s 1-safe control places!
     - **Cross-unit `Spawn` / external `Call` transition** (producing `Output(FuncStart(child), 1)` where `t.unit != Some(child)`): allocates the smallest unused `inst_id < max_instances` for `child` (recording a bounded saturation warning/truncation if `max_instances` is exceeded).
     - **Cross-unit `Join` transition** (consuming `Input(FuncEnd(child), 1)`): non-deterministically consumes any finished `(FuncEnd(child), inst_id)` and retires `inst_id`.
2. **On-the-Fly Symmetry Canonicalization**:
   - Before hashing/inserting a marking into the visited state table, canonicalize active `InstanceId`s per `ExecUnitId` by sorting each unit's instances by their sorted tuple of occupied `(PlaceId, HeldResourceTag)` and relabeling `0, 1, ..., k-1`.
   - Collapses $K!$ symmetric permutations of identical worker instances into a single canonical representative while preserving deadlock, safety, and reachability equivalence!
3. **Output Compatibility**:
   - Projects each explored canonical dynamic marking into a standard `CsrStateGraph` (aggregating per-place token counts into `CompactMarking` for downstream `pn-check` compatibility, while preserving full edge transitions and `deadlock_states`).

#### Soundness, Risks & Mitigations
- **Architectural Guarantee**: Zero changes to `pn-ir` or `pn-model`; `CompiledNet` topology remains 100% single-instance MIR-faithful.
- **Risk**: `HeldGuard { unit, res }` / `ParkedWaiter { unit, res }` places also belong to a specific instance when a `select!` branch is instantiated multiple times.
  - *Mitigation*: Tag `HeldGuard`, `ParkedWaiter`, `TimerEpoch`, and `UncommittedEffect` with the same `InstanceId` as their owning `ExecUnitId`, so cancellation of instance `i` resets only instance `i`'s places.
- **Risk**: State-space growth when `max_dynamic_instances > 2`.
  - *Mitigation*: Opt-in CLI flag (e.g., `--dynamic-instances 2`), default off (`None`), paired with symmetry canonicalization and `state_limit`.

---

### E7. Parallel Lock-Free POR, Structural Single-Spawn Path A, DFS `on_stack` C3 & Stage 0 Constant Folding (`pn-engine`)

#### Problem Statement
1. **Single-threaded POR & inert Path A on spawned tasks**: `explore()` silently ignores `--threads N` whenever POR is enabled, and `StaticPor::build`'s strict `unit_is_single_token` check marks spawned threads/tasks non-single-token, preventing Path A reduction on real Rust worker threads.
2. **Conservative DFS C3 proviso**: Sequential DFS uses `seen.contains_key` for `cycle_hit`, widening to full expansion on every non-cyclic diamond reconvergence.
3. **Missing `ReductionMapping` & constant-place folding**: `PropertyPreservingReducer` drops `orig_to_reduced` / `reduced_to_orig` maps and leaves read-only constant places (e.g. unclosed `ChannelClosed`, fixed `PredicateFlag`s) unfolded.

#### Proposed Architecture
1. **Structural Single-Spawn Path A Proof (`por.rs`)**:
   - A unit `child` satisfies the single-token sequential invariant if `init_sum(ctrl(child)) == 0`, there is at most one external producing transition `t_spawn` emitting `Output(FuncStart(child), 1)`, `t_spawn` belongs to a single-token parent unit `parent`, and `t_spawn` does not lie in any strongly connected component (cycle) of `parent`'s control graph.
   - Restores exponential Path A POR speedups on spawned OS threads and Tokio tasks while remaining 100% sound for C1.
2. **DFS `on_stack` C3 Proviso (`explore.rs`)**:
   - Maintain an explicit iterative call-frame stack and `on_stack: FixedBitSet` when `SearchStrategy::Dfs` is active; trigger `cycle_hit` strictly when a successor in `ample(s)` hits `on_stack` (standard Peled DFS C3 proviso), avoiding unnecessary widening on acyclic DAG merges.
3. **Lock-Free Parallel POR (`explore_parallel_por` in `explore.rs`)**:
   - Combine `papaya::HashMap` + `crossbeam_deque` work-stealing with the sound conservative closed-set C3 proviso (Barnat–Brim–Ročkai / Laarman et al.): if any successor `next_m` of `ample(s)` already exists in `state_map`, widen `s` to full `enabled(s)` before publishing outgoing edges.
   - Sound for `PorMode::Safety`, `PorMode::Liveness`, and `PorMode::Branching` (sleep sets stay disabled in parallel mode).
4. **Bidirectional `ReductionMapping` & Stage 0 Constant-Place Folding (`reduce.rs`)**:
   - Expose `ReductionMapping { orig_to_reduced_place, reduced_to_orig_place, orig_to_reduced_trans, reduced_to_orig_trans }` on `ReductionResult`, composed across all passes.
   - Add `VisibleSet`-respecting Stage 0 constant-place folding: places with zero incident mutating arcs (`Input`/`Output`/`Reset`/`BroadcastTo`) have constant marking `M[p] == p.initial`; statically evaluate their `Read`/`Inhibitor` guards to drop provably unsatisfiable unprotected transitions and redundant constant guards before Stages 1–3 (automatically disabled for transitions protected by `VisibleSet`, e.g., when `PN012` `DeadSyncTransition` is active).

---

### E8. Pluggable `ExploreObserver`, Depth-Bounded Search, `engine_bench` & Pre-Compiled `AtomPred` (`pn-engine`, `pn-check`)

#### Proposed Architecture
1. **`ExploreObserver` & `max_depth` (`crates/pn-engine/src/explore.rs`)**:
   ```rust
   pub enum ObserverAction { Continue, Stop }

   pub trait ExploreObserver {
       fn on_state(&mut self, state_id: u32, marking: &CompactMarking, depth: usize) -> ObserverAction { ObserverAction::Continue }
       fn on_edge(&mut self, from: u32, trans: TransId, to: u32) -> ObserverAction { ObserverAction::Continue }
       fn on_overflow(&mut self, ev: &CapacityOverflowEvent) -> ObserverAction { ObserverAction::Continue }
   }
   ```
   - Add `ExploreConfig::max_depth: Option<usize>` (marking depth-capped frontier states in `truncated_states` + `truncated = true`) and `explore_with_observer(...)`, enabling on-the-fly invariant/race/overflow early termination without materializing the entire state space.
2. **Comprehensive `crates/pn-engine/benches/engine_bench.rs`**:
   - Benchmark matrix covering: spawned-thread contention under `PorMode::{Off, Safety, Liveness, Branching}`, `explore_parallel` vs `explore_parallel_por` scaling (`threads = 1, 2, 4, 8`), `PropertyPreservingReducer::reduce` on 1k–10k arc nets, `CsrStateGraph::compute_sccs`, and E6 dynamic instances with symmetry reduction.
3. **Pre-Compiled `AtomPred` & Allocation-Free `Ord` (`crates/pn-check/src/{ast.rs, eval_ctx.rs, ltl.rs, ptltl.rs}`)**:
   - Implement direct structural `Ord`/`PartialOrd` on `AtomPred` and sub-enums, eliminating `format!("{:?}")` heap allocations inside `ltl.rs::AtomPredWrapper::cmp`.
   - Introduce `CompiledAtom` (pre-resolving `UnitRef`/`ResRef`/`PlaceRef`/`TransFilter` into dense IDs/bitsets once per spec before product BFS) and remove redundant `acc_mask`/`lits` passes in `ltl.rs::build_gba`.

---

### E9. Recursive Fair-CTL Lassos, Unified Vector-Clock Happens-Before, Weighted Siphon/Trap & Modular `Detector` Registry (`pn-check`)

#### Proposed Architecture
1. **Recursive Fair-CTL Complete Lasso Synthesis (`crates/pn-check/src/ctl.rs`)**:
   - Extend `build_counterexample` to unfold `AG(p -> AF q)` and `AG(p -> A[q U r])` into full `TraceKind::Lasso` counterexamples: shortest stem from `initial` to a violating state `s` in `p`, followed by `build_eg_witness_from` inside `!q` (or `!r`) satisfying all fairness constraints.
   - Upgrades `PN006` (`Starvation`) and `PN002` (`CycleDeadlock`) from stem-only prefixes to full fair starvation/deadlock loops, enabling `cegar.rs` to refute spurious starvation cycles.
2. **Unified Transitive Vector-Clock Happens-Before Engine (`crates/pn-check/src/happens_before.rs`)**:
   - Reusable per-`ExecUnitId` causal-order tracker over `Spawn`, `Join`, `Mutex`/`RwLock` release-to-acquire handoffs, `ChannelSend`-to-`ChannelRecv`, `NotifySignal`-to-`WaitWake`, `BarrierArrive`, and `Release`/`Acquire`/`AcqRel` atomics (plus future `fence`).
   - Eliminates multi-hop false positives (`h1.join(); spawn(h2);`, 3-thread relay channels, lock-protected relaxed atomics) in `WeakMP` and provides a clean foundation for lockset-refined `PN020`.
3. **Generalized Weighted-Net Siphon/Trap Prover (`crates/pn-check/src/symbolic.rs`)**:
   - Extend `symbolic.rs` beyond strictly ordinary (`w == 1`) nets so `RwLock` (`w = 10`) and `Semaphore::acquire_many` (`w > 1`) nets no longer automatically bail out as `Inconclusive`.
   - Use **max-controlled siphons** (Barkaoui–Pradat-Peyre generalized siphon theory): for each place `p`, define disabling threshold $\theta(p) = \max_{t \in p^\bullet} W(p, t) - 1$; certify deadlock-freedom when every minimal siphon $S$ either contains a generalized trap $T$ with $M_0(T) > \sum_{p \in T} \theta(p)$ (and $W(t, q) \ge W(p, t)$ preservation) or LP infeasibility of $\bigwedge_{p \in S} M[p] \le \theta(p)$ under the P/T state equation (falling back conservatively to `Inconclusive` whenever non-monotone arcs like `Inhibitor`/`Reset`/`BroadcastTo` or non-conservative weights break the sufficient condition).
4. **Trait-Based Modular `Detector` Registry (`crates/pn-check/src/detectors.rs`)**:
   - Refactor `run_checks` around a `Detector` trait + `DetectorDescriptor` (`id`, `rule_codes`, `modes`, `VerificationBasis`, `truncation_policy`) so new rules (`PN051+`) plug in cleanly with uniform stats, deduplication, and basis disclosure.

---

## 4. Planned File Touch Map (Upon Approval)

| Crate / Path | Role |
| --- | --- |
| `crates/pn-engine/src/dynamic_instances.rs` *(new)* | Opt-in simulation-only dynamic instance tokens + symmetry canonicalization (E6) |
| `crates/pn-engine/src/{explore.rs, por.rs, reduce.rs, lib.rs}` | `ExploreObserver`, `max_depth`, DFS `on_stack`, `explore_parallel_por`, single-spawn Path A, `ReductionMapping`, Stage 0 constant folding (E6, E7, E8) |
| `crates/pn-engine/benches/engine_bench.rs` | Expanded POR / parallel / reduction / SCC / dynamic-instance benchmarks (E8) |
| `crates/pn-check/src/happens_before.rs` *(new)* | Reusable transitive Vector-Clock Happens-Before engine (E9) |
| `crates/pn-check/src/{ast.rs, eval_ctx.rs, ltl.rs, ptltl.rs}` | Structural `Ord` + `CompiledAtom` pre-resolution (E8) |
| `crates/pn-check/src/{ctl.rs, symbolic.rs, detectors.rs, trace_automata.rs}` | Recursive Fair-CTL lassos, weighted max-controlled siphon/trap, `Detector` registry (E9) |

---

## 5. Verification & Acceptance Criteria (When Implemented)

1. **Differential Soundness Suites**:
   - **E6**: Multi-spawn closure AB-BA deadlock detected under `max_dynamic_instances: Some(2)` while `CompiledNet` place/transition counts remain identical; symmetry reduction compresses $K = 3$ workers strictly below uncanonicalized state count.
   - **E7**: Differential tests asserting `explore_parallel_por` == `PorMode::Off` on deadlocks and reachability; DFS `on_stack` C3 vs BFS parity; Stage 0 constant-place folding differential checks against `PN012` preservation.
   - **E8**: `ExploreObserver` early-stop tests; `CompiledAtom` equivalence against uncompiled `eval_state_atom_single` across all `AtomPred` variants.
   - **E9**: Fair-CTL complete lasso verification; 3-thread transitive HB tests; generalized weighted `RwLock` (weight 10) siphon/trap proof verified against explicit exploration on both deadlock-free and deadlocking `RwLock` nets.
2. **Regression Gate**:
   - `cargo test -p pn-ir -p pn-model -p pn-engine -p pn-check -p pn-report`
   - `cargo test -p pn-engine --benches --no-run`

---

## 6. Open Design Questions for Reviewers

1. For **E6**, should `max_dynamic_instances` default to `None` (strictly opt-in via `--dynamic-instances <K>`), and should `CsrStateGraph` expose per-instance marking details to `pn-check` (e.g., for per-instance `held_locks`) or start with projected `CompactMarking`?
2. For **E7**, should Stage 0 constant-place folding automatically skip whenever `CheckMode::Boundedness` (`PN012`) is active, or guard dead-sync transitions via `VisibleSet` so Stage 0 can still fold non-sync constant `PredicateFlag`s?
3. For **E9**, should generalized weighted siphon/trap run automatically as the truncated-search fallback alongside ordinary nets, or remain gated under `--symbolic-check` during initial rollout?
