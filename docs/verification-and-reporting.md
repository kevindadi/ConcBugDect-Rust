# Verification Engine, Detectors & Reporting

> Language: **English** | [简体中文](zh-CN/verification-and-reporting.md)

This document covers Petri net reduction and state-space exploration (`crates/pn-engine`), algebraic/temporal model checking and built-in bug detectors (`crates/pn-check`), and counterexample trace refinement and multi-format reporting (`crates/pn-report`).

Standalone Mermaid source: [diagrams/verification-engine.mmd](diagrams/verification-engine.mmd)

```mermaid
flowchart TD
    NET["CompiledNet (from pn-model)"]
    VIS["VisibleSet::from_net (protects resource, terminal, FuncStart, ContendWait, ParkWait, observable transitions)"]
    RED["PropertyPreservingReducer (Pass 1 Self-Loops -> Pass 2 Linear Sequences <=8 -> Pass 3 Dup Noops)"]
    ENG["CompiledEngineNet (OneSafe bitset + Multi u16 counts + watcher lists)"]

    MODE{"Explore Dispatch"}
    SEQ["explore_sequential (BFS / DFS + optional StaticPor Ample & Sleep-Set)"]
    PAR["explore_parallel (threads > 1, !por: papaya + crossbeam-deque)"]
    CSR["CsrStateGraph (forward/reverse CSR, blocked_states, deadlock_states, truncated)"]

    NET --> VIS --> RED --> ENG --> MODE
    MODE -->|"Sequential or --por"| SEQ --> CSR
    MODE -->|"--threads N (>1, no POR)"| PAR --> CSR

    subgraph CHECK["pn-check Verification Suite"]
        FARKAS["p_semiflows (Farkas i128, <=256 places)"]
        LP["StateEquationPruner (microlp LP pruning for PN003/PN005/PN006)"]
        EV["EvalContext (multi-path held_locks BFS, shared-mem & async hazards)"]
        CTL["CTL & Fair-CTL (bitset fixpoints + Tarjan SCC)"]
        LTL["State-Event LTL (GPWV GBA + Tarjan SCC) & ptLTL (64-bit monitor)"]
        AUTO["Trace Automata (AV1-AV3, AsyncAwaitAV, WeakMP)"]
        DET["Detectors: PN001-PN006, PN010, PN020, PN030, PN040-PN044, PN050"]
        FARKAS --> DET
        LP --> DET
        EV --> DET
        CTL --> DET
        LTL --> DET
        AUTO --> DET
    end

    CSR --> FARKAS
    CSR --> LP
    CSR --> EV
    CSR --> CTL
    CSR --> LTL
    CSR --> AUTO

    subgraph REPORT["pn-report Output Pipeline"]
        FOATA["refine_finding_trace (Foata min-switch commuting + NoopControl elision)"]
        OUT["report.txt (ariadne) / report.html (offline) / report.sarif / slice.dot / report.json"]
        FOATA --> OUT
    end

    DET --> FOATA
```

---

## 1. State-Space Engine (`crates/pn-engine`)

### 1.1 Bit-Packed Markings & Firing Semantics (`marking.rs`, `explore.rs`)

- **`CompactMarking`**: `NetLayout` places `capacity == Some(1) && initial <= 1` places into a 1-safe bitset (`bits: SmallVec<[u64; 4]>`, inline up to 256 places) and all remaining places into `counts: SmallVec<[u16; 4]>`.
- **Incremental Enabling**: `CompiledEngineNet` precompiles word-parallel bitmasks and `watchers` per transition so each firing re-evaluates only affected transitions.
- **Weak / Saturating Capacity & Overflow Tracking**: `is_enabled` checks inputs, read arcs, and inhibitor arcs without checking output capacity; `fire_enabled_checked` executes in order: consume inputs (1-safe & multi-token) → `Reset` / clamped `BroadcastTo` → produce saturating outputs (`min(cap)` or `u16::MAX`), recording any `pre + added > cap` contact into `CsrStateGraph::capacity_overflows` (`CapacityOverflowEvent`) rather than silently swallowing it.

### 1.2 Property-Preserving Net Reduction (`reduce.rs`)

`VisibleSet::from_net` protects places with `initial > 0`, `is_resource()`, `is_terminal()`, `FuncStart`, `ContendWait`, `ParkWait`, places incident to `Read`/`Inhibitor`/`Reset`/`BroadcastTo` arcs, all observable (`!NoopControl`) transitions, and CLI/TOML `--spec` targets collected by `collect_spec_observables` (`spec_places` and `spec_trans`). `PropertyPreservingReducer::reduce` runs 3 passes:
1. `remove_pure_self_loops`: drops unprotected `NoopControl` transitions with empty arcs or identical input/output multisets (requiring no `Inhibitor` arcs, no `Input`/`Read` on any other place `q != p`, and an alternate outgoing weight on `p` at most `w_self` so guarded spin-wait loops stay intact).
2. `fuse_linear_sequences` (up to 8 iterations): merges post-transitions (`t_out`) of unprotected `initial=0, capacity=Some(1)` degree-2 places into their predecessor `t_in` (skipping when `t_in` carries `Reset`/`BroadcastTo` and propagating `cir_trace_tags`).
3. `eliminate_intermediate_and_dups`: deduplicates unprotected `NoopControl` transitions sharing `(unit, arc_signature)` without `cir_trace_tags`.

### 1.3 Property-Tailored Static POR (`por.rs`) & State Exploration

- **Static Independence & `PorMode` Ample/Sleep Sets**: `StaticPor::build` marks two transitions dependent if they share a place (including `Read`/`Inhibitor` in `by_input_place`) and at least one uses a non-`Read` arc (`Read`-`Read` remains independent), marks conflicting `SharedMem` pairs (`w1 || w2`) on the same resource mutually dependent, and marks `--spec`-referenced transitions visible. `explore_sequential` supports `PorMode::{Off, Safety, Liveness, Branching, Auto}` using unit-private Path A + general Path B ample selection (falling back when `to_fire` is empty, checking `cycle_hit` with `.any(...)` for `Safety`, deduplicating `emitted_edges` under sleep sets, enforcing C4 for `Branching`, and strong C3 cycle provisos for `Branching`/`Liveness`). CLI (`callback.rs`) disables POR (`PorMode::Off`) whenever `--por` is off or `DataRace` / `All` is active (`needs_shared_mem_for_race`), selecting `PorMode::Branching` when `CTL` specs or `Deadlock` / `Starvation` / `Async` / `Check` are active, and `PorMode::Liveness` otherwise.
- **Sequential vs Parallel & `CsrStateGraph`**: Dispatches to `explore_parallel` (`papaya::HashMap` + `crossbeam_deque` work-stealing, using CAS `inserted_count` budget reservation so contended insertions never burn `state_limit`) when `threads > 1 && !use_por && !fail_fast_deadlock`. Produces dual forward/reverse CSR adjacency (`CsrStateGraph`) with `bfs_parent`, `blocked_states`, `truncated_states`, `deadlock_states`, `capacity_overflows`, iterative Tarjan `compute_sccs()` (`SccSummary`: BSCCs, nontrivial BSCCs, reversibility, home states), and `fired_transitions()`, setting `truncated = true` upon hitting `state_limit` (default `50_000`).

---

## 2. Algebraic, Temporal & Detector Engine (`crates/pn-check`)

### 2.1 Structural Siphon/Trap Prover, P-Semiflows & LP Pruning (`algebraic.rs`, `symbolic.rs`, `cegar.rs`)

- **`p_semiflows`, `t_semiflows` & `detect_token_pumps`**: Computes minimal-support nonnegative P-semiflows $y^T C = 0$ and dual T-semiflows $C x = 0$ via checked `i128` Farkas/Fourier-Motzkin elimination (`<= 256` places/transitions, `MAX_ROWS = 2048`), plus structural token-pump witnesses ($C x \ge 0, (Cx)_p \ge 1$) via `microlp`. P-semiflows algebraically certify mutual exclusion (`are_places_mutually_exclusive` / `p_invariant_mutex_proofs` for `DataRace` pairs), reported in `summary.json` alongside `p_invariants`, `t_invariants`, and `token_pumps`.
- **`StateEquationPruner`**: Solves the continuous LP relaxation $M = M_0 + C^T x - s \ge \text{req}$ via `microlp`, adding nonnegative drain slack for bounded-capacity saturation soundness and using **per-place conservatism** (dropping only rows of places directly mutated by `Reset`/`BroadcastTo`, which remains a 100% sound over-approximation even on `select!`/`notify_all` nets). Invoked by `PN003`, `PN005`, `PN006`, `PN012` (truncated structural dead-transition proof), and algebraic race-freedom checks unless `--no-state-eq-prune`.
- **Structural Siphon/Trap Deadlock Prover (`analyze_deadlock_structurally`)**: On ordinary non-`Reset`/`Inhibitor`/`BroadcastTo` nets (`<= 256` places, rejecting `capacity == Some(0)`, `Output(0)`, and incoming `UnwindSink` places as `Inconclusive`), builds the cyclic completion closure `N*`, enumerates up to `512` minimal siphons, and verifies each via marked maximal trap or `microlp` emptying infeasibility (bounding siphon drain by raw output weights). Triggered explicitly by `--symbolic-check` or automatically when explicit search truncates with zero deadlock states; recorded in `summary.json` (`symbolic_deadlock`).
- **Lightweight Lazy CEGAR (`cegar.rs`)**: `find_spurious_predicates` scans finding witness traces for conflicting `CirTraceTag::PredAssign` vs `PredGuard` events and feeds newly discovered lazy predicates back to `PTACallbacks` (`--cegar-iters`, default `4`; `--no-cegar` disables).

### 2.2 Temporal Logic & Trace Automata Engines

- **`INV` / `CTL` / `Fair-CTL` (`ctl.rs`)**: `FixedBitSet` fixpoints with iterative Tarjan SCC fairness (`Justice` and `Compassion` over propositional state atoms, preserving prefixes leading to fair SCCs in `eval_eg_fair`) and implicit stuttering self-loops on non-truncated `out_degree == 0` states.
- **`State-Event LTL` (`ltl.rs`)**: Gerth-Peled-Vardi-Wolper (GPWV) tableau GBA construction (caps: `<= 48` `U`/`F` ops, `<= 512` GBA states), synchronous product, iterative Tarjan SCC acceptance, and lasso synthesis; `G(past_only)` formulas fast-path to `ptLTL`.
- **`ptLTL` (`ptltl.rs`)**: 64-bit `PtLtlMonitor` (`<= 64` AST nodes) supporting `Y` (Yesterday), `O` (Once), `H` (Historically), and `S` (Since) over `(target_state, incoming_trans)`.
- **Trace Automata (`trace_automata.rs`)**: Multi-stage BFS DFAs over `CsrStateGraph` for `AV1`–`AV3`, `AsyncAwaitAV`, and `WeakMP`.

### 2.3 Built-In Detector Inventory (`detectors.rs`)

| Code | `FindingKind` | Default Mode(s) | Severity | Trigger & Deduplication |
| --- | --- | --- | --- | --- |
| `PN001` | `GlobalDeadlock` | `deadlock`, `all` | Error | `!graph.deadlock_states.is_empty()`; dedup by sorted blocked-unit snapshot; **early-returns and skips `PN002`** |
| `PN002` | `CycleDeadlock` | `deadlock`, `all` | Error | Runs only if `deadlock_states` is empty; computes `trapped_bs = contend_bs \ can_escape` via reverse BFS and checks trapped cycles within `M[ContendWait] > 0`, stopping at first hit |
| `PN003` | `PartialDeadlock` | `deadlock`, `all` | Error | LP-pruned `AG(contends -> EF(!contends))`; skips witness if `terminal_state ∈ deadlock_states` or reaches `truncated_states`; dedup by `(unit, res)` |
| `PN004` | `DoubleLock` | `deadlock`, `all` | Error | Single-visit `EvalContext` BFS re-acquisition on non-summary (`!is_summary_resource`) locks; dedup by `(unit, res, trans)` |
| `PN005` | `LostWakeup` | `deadlock`, `all` | Error | LP-pruned `AG(waiting -> EF(!waiting))` on `ParkWait` places (skips truncated frontier paths); dedup by `(unit, res)` |
| `PN006` | `Starvation` | `starvation`, `all` | Warning | `EF(!contends)` holds while weak-fair (`Justice(!Enabled(u,r) \|\| !Contends)`) `AG(contends -> AF(!contends))` fails; dedup by `(unit, res)` |
| `PN007` | `Livelock` | `soundness`, `all` | Error | Nontrivial Bottom SCC (BSCC) with no `all_finished` or truncated frontier where at least one active unit has a connected `FuncEnd` exit; synthesizes a Lasso counterexample |
| `PN008` | `ResourceLeak` | `soundness`, `all` | Error | WF-net proper-termination conservation violation at clean normal termination (`all_finished`, `UnwindSink == 0`) with `M[ResourcePool] < M_0[ResourcePool]` for locks/semaphores |
| `PN009` | `OrphanedTask` | `soundness`, `all` | Warning / Error | Reachable marking where `entry_end` (`FuncEnd(main)`) is marked while a non-scoped background unit remains active (Error if holding a lock) |
| `PN010` | `DataRace` | `datarace`, `all` | Error | Two co-enabled `SharedMem` edges from distinct units on the same `SharedMemLoc` where at least one writes; mutex-protected pairs certified via `p_invariant_mutex_proofs` |
| `PN011` | `CapacityOverflow` | `boundedness` | Error / Warning | Recorded `CapacityOverflowEvent` (`pre + added > cap`) on non-saturating lock/semaphore pools (`over_release_capacity`), unbounded channels/senders (`unbounded_backlog`, paired with `detect_token_pumps`), or 1-safe `FuncStart(1)` (`reentrant_func_start_contact`) |
| `PN012` | `DeadSyncTransition` | `boundedness` | Info | $L_0$-dead synchronization transition belonging to a reachable unit that never fires on a complete graph (or is proven unfireable by `StateEquationPruner` on a truncated graph) |
| `PN020` | `AtomicityViolation` | `atomic`, `all` | Error | 5 BFS DFAs: `AV1` (L-S-S), `AV2` (S-S-L), `AV3` (L-S-L), `AsyncAwaitAV`, and `WeakMP` |
| `PN030` | `OrderViolation` | `order`, `all` | Error | `ptLTL` rule `unlock_before_lock`: `fired(unlock) -> O(fired(lock \| read_lock))` |
| `PN031` | `OverRelease` | `order`, `all` | Error | Multi-path `(state, held_locks)` underflow catching `lock -> unlock -> unlock` double-unlocks without duplicating `PN030` |
| `PN040` | `SyncLockAcrossAwait` | `async`, `all` | Error | `SuspendAwait` or `TimerWait` while holding a synchronous blocking lock; dedup by `(unit, res, span)` |
| `PN041` | `ChannelClosedSendOrDeadlock` | `async`, `all` | Warning / Error | `ChannelSend` executed while `M[ChannelClosed] > 0` (Warning) or stalled `ContendWait` in `deadlock_states` while `M[ChannelClosed] > 0` (Error); dedup by `(unit, res)` |
| `PN042` | `CancelSafetyViolation` | `async`, `all` | Error | `SelectWinCancel` when any cancelled unit has `M[UncommittedEffect] > 0` in the pre-state |
| `PN043` | `BlockingInAsync` | `async`, `all` | Error | `BlockingSyscall` executed by `AsyncTask` |
| `PN044` | `ChannelShutdownHang` | `async`, `all` | Error | `deadlock_states` plus `AG(waiting -> EF(!waiting))` scan for `ParkWait` receiver with `ChannelLiveSenders > 0` and `items_ready == 0` |
| `PN050` | `SpecViolation` | `check` or `--spec` | Error | Falsification of CLI `--spec`, `pn.toml [specs]`, or `#[pn::spec]` formula |

### 2.4 Temporal Specification DSL (`--spec`, `dsl.rs`, `ast.rs`)

- **Top-Level Prefixes**: `INV:`, `CTL:`, `LTL:`, with optional `FAIR(J(expr), C(trig, resp), ...) =>`.
- **Operators (lowest to highest precedence)**: `<->`, `->`, `||`/`\/`, `&&`/`/\`, binary `U`/`R`/`W`/`S`, prefix `!`/`EX`/`AX`/`EF`/`AF`/`EG`/`AG`/`X`/`F`/`G`/`Y`/`O`/`H`, and `E[a U b]` / `A[a U b]`.
- **Atomic Propositions**:
  - Nullary: `true`, `false`, `deadlocked`, `all_finished`, `co_enabled_race`, `sync_lock_at_await`, `double_lock`
  - Unit / Resource: `holds(u, r)`, `contends(u, r)`, `waiting(u, r)`, `unit_active(u)`, `unit_finished(u)`
  - Cardinality: `place(p) <cmp> N` or `M[p] <cmp> N` (`<cmp> ∈ {==, =, !=, <=, >=, <, >}`)
  - Transitions: `enabled(filter)`, `fired(filter)` / `stepped(filter)` (`!` / `&&` / `||` over `any` / `*`, `unit=<u>`, `res=<r>`, `verb=<v>`, `trans=<id>`).

---

## 3. Trace Refinement & Multi-Format Reporting (`crates/pn-report`)

1. **Foata Minimum-Context-Switch Refinement (`refiner.rs`)**: Runs greedy bubble commuting (`commute_for_min_switches`) independently inside `stem` and `loop_tail` using `StaticPor::are_independent`, never commutes two visible events, replays the reordered sequence on `graph` to verify edge existence and update `(from_state, to_state)`, elides `NoopControl` steps, and builds `WaitForEdge` cycles from `finding.blocked_units`.
2. **Emitters**: `terminal.rs` (`ariadne` multi-span snippets + swimlanes), `html.rs` (strictly offline `report.html` with embedded SVG slice — rendering `Reset` and `BroadcastTo` arcs — and stepper), `sarif.rs` (SARIF 2.1.0 with `codeFlows`), and `slice_dot.rs` (`incident_<k>_slice.dot`).
