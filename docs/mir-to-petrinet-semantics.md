# Formal MIR-to-Petri-Net Translation Semantics

This document specifies the formal two-stage translation from Rust MIR to the compiler-independent Concurrency IR (`CirProgram`, `crates/pn-ir/src/cir.rs`) and from `CirProgram` to a bounded extended Place/Transition (P/T) Petri net (`CompiledNet`, `crates/pn-ir/src/net.rs`), together with its executable structural contracts and explicit approximation boundaries.

---

## 1. Target Mathematical Model: Bounded Extended P/T Net

A compiled net is a 12-tuple:

$$N = (P, T, F^-, F^+, F^R, F^I, F^{\text{rst}}, F^{\text{bc}}, M_0, K, \text{role}, \text{act})$$

where:
- $P$ is a finite set of places indexed densely by `PlaceId(0..|P|)`;
- $T$ is a finite set of transitions indexed densely by `TransId(0..|T|)`;
- $F^-, F^+: P \times T \to \mathbb{N}$ are weighted input and output flow arcs (`NetArcKind::Input(w)`, `Output(w)`);
- $F^R: P \times T \to \mathbb{N}$ are non-consuming read/test arcs (`NetArcKind::Read(w)`);
- $F^I: P \times T \to \mathbb{N}_{>0}$ are inhibitor threshold arcs (`NetArcKind::Inhibitor(w)`);
- $F^{\text{rst}} \subseteq P \times T$ are reset arcs (`NetArcKind::Reset`);
- $F^{\text{bc}} \subseteq P \times P \times T$ are atomic transfer arcs (`NetArcKind::BroadcastTo(dst)`);
- $M_0: P \to \mathbb{N}$ is the initial marking (`PlaceMeta::initial`);
- $K: P \to \mathbb{N}_{>0} \cup \{\infty\}$ is the place capacity (`PlaceMeta::capacity`, `None` denotes $\infty$);
- $\text{role}: P \to \text{PlaceRoleKind}$ and $\text{act}: T \to \text{SemanticAction}$ carry structural observability metadata.

### 1.1 Enabling and Saturating-Capacity Firing Rule

A transition $t \in T$ is **enabled** at marking $M$ (written $M[t\rangle$) iff for all $p \in P$:
1. $M(p) \ge F^-(p, t)$,
2. $M(p) \ge F^R(p, t)$, and
3. $M(p) < F^I(p, t)$ whenever $(p, t) \in \text{dom}(F^I)$.

When $M[t\rangle$, firing $t$ produces $M'$ (`crates/pn-engine/src/explore.rs::CompiledEngineNet::fire_enabled`) in three strictly ordered phases:
1. **Consume inputs**: $M_1(p) = M(p) - F^-(p, t)$.
2. **Apply resets & broadcasts** on $M_1$:
   - For every $(p, t) \in F^{\text{rst}}$: $M_2(p) = 0$.
   - For every $(p_{\text{src}}, p_{\text{dst}}, t) \in F^{\text{bc}}$: atomically move $k = M_2(p_{\text{src}})$ from $p_{\text{src}}$ to $p_{\text{dst}}$ ($M_2'(p_{\text{src}}) = 0$, $M_2'(p_{\text{dst}}) = \min(K(p_{\text{dst}}), M_2(p_{\text{dst}}) + k)$).
3. **Produce outputs with saturating capacity clamping**:
   $$M'(p) = \min\!\big(K(p),\; M_2(p) + F^+(p, t)\big).$$

> **Capacity-overflow tracking**: Whenever $M_2(p) + F^+(p, t) > K(p)$ on a non-intentionally-saturating place (e.g., `ResourcePool` of a Mutex/RwLock/Semaphore, `ChannelUnbounded`, `ChannelLiveSenders`, or `FuncStart(1)`), clamping drops excess tokens. The engine tracks this explicitly rather than hiding capacity violations.

---

## 2. Stage 1: Rust MIR $\to$ Concurrency IR ($\llbracket \cdot \rrbracket_{\text{CIR}}$)

Implemented in `src/frontend/mir_to_cir.rs` assisted by `callgraph.rs`, `blocking.rs`, `coroutine_layout.rs`, `shared_mem.rs`, and k-CFA `src/memory/pta/`.

### 2.1 Execution Units & Function Topology Invariant

- **Entry Requirement**: Every analyzed crate must have an executable `tcx.entry_fn(())` (`fn main()` or `--example`). Standalone library crates and `--test` harnesses are skipped.
- **1-to-1 MIR-Faithful Static Topology**: Each lowered MIR function/closure/coroutine maps to exactly one `CirFunc` and (unless summarized as an acyclic helper leaf) exactly one static subnet with 1-safe `FuncStart(u)` and `FuncEnd(u)` places (`capacity = Some(1)`). Static function cloning/unfolding into multiple subnets is strictly forbidden.

### 2.2 MIR `TerminatorKind` Mapping

| Rust MIR `TerminatorKind` | `CirTerminator` | Semantics / Notes |
| --- | --- | --- |
| `Goto` | `Goto` | Unconditional CFG edge. |
| `SwitchInt` | `Switch` | Non-deterministic branch; attaches `predicate_guard` for tracked bool/enum discriminants; strips `Option::None`/`Result::Err` onto `ChannelRecv::eof_target`. |
| `Return` | `Return` | Normal return, or `is_poll_pending = true` with `suspend_resume_bb` inside `async` coroutines. |
| `Drop` | `LockRelease` / `SemaphoreRelease` / `ChannelClose` / `DropGlueCall` / `Drop` | Priority-dispatched by local/projected coroutine guard/permit/channel/custom-drop classification. |
| `Call` | `Panic`, `LockAcquire`, `LockRelease`, `SemaphoreAcquire`, `SemaphoreRelease`, `CondvarWait`, `CondvarNotify`, `TokioNotifyWait`, `TokioNotifySignal`, `ChannelSend`, `ChannelRecv`, `ChannelClose`, `ChannelClone`, `BarrierWait`, `OnceCall`, `AtomicAccess`, `Spawn`, `Join`, `RayonJoin`, `AsyncCombinator`, `AsyncTimerWait`, `AsyncTimeout`, `CancelUnsafeOp`, `BlockingSyscall`, `DropGlueCall`, or general `Call` | Priority-dispatched by resolved `DefId`, receiver/future type, and `SharedMemRecognizerRegistry`. |
| `UnwindResume` | `Unwind` | Routes to cleanup block, `func_unwind_ends`, or `UnwindSink`. |
| `UnwindTerminate` | `Panic { unwind: None }` | Terminates unit at `UnwindSink`. |
| `CoroutineDrop` | `CoroutineDrop` | Releases guards/permits across coroutine drop variants. |
| `Assert` | `Fallthrough` | Normal continuation only (assertion failure unwind edge omitted). |
| `FalseEdge` / `FalseUnwind` / `Yield` | `Fallthrough` | Normal continuation only. |
| `InlineAsm` | `Fallthrough` (`targets[0]`) or `Terminal` | Side effects abstracted. |
| `Unreachable` / `TailCall` | `Terminal` | Dead-end control sink. |

### 2.3 MIR `StatementKind` Mapping

- `Assign`: Feeds 3-pass copy/ref/future-origin propagation, `SharedMemRecognizerRegistry` (`RawPtrDerefRecognizer`, `InteriorMutCallRecognizer`, `RawPtrCallRecognizer`) $\to$ `CirStmtOp::SharedMemAccess`, and bool/enum predicate tracking $\to$ `CirStmtOp::PredicateAssign`.
- `SetDiscriminant`: Emits lazy enum `CirStmtOp::PredicateAssign` and detects `Poll::Pending` coroutine returns.
- All other non-concurrency statements (`StorageLive`/`Dead`, `FakeRead`, `Retag`, `Coverage`, `Nop`, etc.) are control-preserving no-ops.

---

## 3. Stage 2: Concurrency IR $\to$ Compiled Petri Net ($\llbracket \cdot \rrbracket_{\text{Net}}$)

Implemented in `crates/pn-model/src/{plugin.rs, alias_unifier.rs, summary.rs}` and 7 `PrimitiveModel` plugins.

### 3.1 Resource Identity Unification

- **PTA `AllocId` Resources** (locks, semaphores, condvars, Tokio `Notify`, barriers, `OnceCell`, atomics, shared-memory locations): `resolve_alloc_resources` (`alias_unifier.rs`) allocates one canonical `ResourceId` per non-transitive PTA `AllocId` (pruning twin copies and inclusion-maximal wrapper allocations; multi-target keys branch non-deterministically and track ownership via `HeldGuard`).
- **Type-Paired Channels**: `ChannelModel` unifies endpoints by `(ChannelKind, elem_ty)` independently of PTA `AllocId`.

### 3.2 Canonical Subnet Translation Rules

| Construct | Places Created (`init, cap`) | Transitions & Arcs |
| --- | --- | --- |
| **Function `f`** | `FuncStart(u)` ($1$ if entry else $0$, $1$), `FuncEnd(u)` ($0,1$), per BB `Control(u)` ($0,1$) | `FuncStart(u) -> bb0`; normal `Return -> FuncEnd(u)`. |
| **`Call` (non-summarized)** | `wait_p: Control(u)` ($0,1$) | `enter`: $bb \to \{\text{wait\_p}, \text{FuncStart}(c)\}$; `ret`: $\{\text{wait\_p}, \text{FuncEnd}(c)\} \to \text{target}$. |
| **`FuncSummary`** (`Pure`/`InlineLeaf`/`InlineGraph`/`OpaqueWrapper`) | Fresh inline `Control(caller)` ($0,1$) | Inlines balanced acyclic non-coroutine helper steps into caller's unit to prevent artificial `FuncStart(1)` contention. |
| **`PredicateFlag(id, v)`** | $k$ complementary 1-safe places ($v_0: 1$, others $0$, cap $1$) | `PredicateAssign`: switches $(p_{\text{old}}) \to (p_{\text{new}})$; `Switch`: `Read(1)` on $p_v$. |
| **`Mutex` (`std`/`parking_lot`/`spin`/`tokio`)** | `ResourcePool(r)` ($1,1$; summary: $2,2$), `ContendWait(u,r)` ($0,1$) | 2-step `AcquireTry` ($bb \to \text{ContendWait}$) + `AcquireEnter` ($\{\text{ContendWait}, \text{Pool}(1)\} \to \text{target}$); `Release` ($bb \to \{\text{Pool}(1), \text{target}\}$). |
| **`RwLock` (write-preferring)** | `ResourcePool(r)` ($C,C$), `WriterWaiting(r)` ($0,16$), `ContendWait` ($0,1$) | Write `AcquireTry` outputs `WriterWaiting(1)`; write `AcquireEnter` consumes `Pool(C)` + `WriterWaiting(1)`. Read `AcquireEnter` has `Inhibitor(1)` on `WriterWaiting` and consumes `Pool(1)`. |
| **`Semaphore(N)`** | `ResourcePool(r)` ($N, \max(N,16)$), `ContendWait` ($0,1$) | Acquire consumes `Pool(k)`; drop/release outputs `Pool(k)`. |
| **`Condvar`** | `waiters` ($0,16$), `signal` ($0,16$), `woke_all` ($0,16$), `ParkWait` ($0,1$) | `WaitPark` releases mutex `Pool(w)` + outputs `ParkWait(1), waiters(1)`; `notify_one` moves `waiters(1) -> signal(1)` or misses via `Inhibitor(1)`; `notify_all` uses `BroadcastTo(woke_all)` from `waiters`. |
| **`TokioNotify`** | `waiters` ($0,16$), `permit` ($0,1$), `woke_all` ($0,16$), `ParkWait` ($0,1$) | `notify_one` saturates `permit(1)`; `notify_waiters` uses `BroadcastTo(woke_all)`. |
| **`Barrier(N)`** | `arrived` ($0,N$), `released` ($0,N$), `ParkWait` ($0,1$) | `BarrierArrive` guarded by `Inhibitor(1)` on `released` and `Inhibitor(N)` on `arrived`; global `trip` consumes `arrived(N)` with `Inhibitor(1)` on `released` $\to$ `released(N)`. |
| **`Once` / `OnceLock`** | `idle` ($1,1$), `done` ($0,1$) | Init branch consumes `idle(1)`, runs initializer, produces `done(1)`; fast path guards via `Read(1)` on `done`. |
| **Channels (`mpsc`/`oneshot`)** | `items_ready` ($0, C$), optional `slots_free` ($C,C$) / `rendezvous_ack` ($0,16$), `closed_flag` ($0,1$), `live_senders` ($1,32$) | `Send` consumes `slots_free` (if bounded) and produces `items_ready`; `Recv` consumes `items_ready` (and restores `slots_free`/`rendezvous_ack`), or takes `eof_target` under dual `Inhibitor(1)` on `items_ready` & `live_senders`. |
| **`Atomic`** | `ResourcePool(r)` ($1,1$) | SC interleaving self-loop (`Input(1)` + `Output(1)`) tagged with `AtomicLoad`/`Store`/`Rmw` + `AtomicOrd`. |
| **`SharedMem`** | Logical `ResourceDecl` (no pool place) | Splices `SemanticAction::SharedMem(events)` transition between fresh `Control(u)` places. |
| **`Spawn` / `Join` / `RayonJoin`** | Child `FuncStart`/`FuncEnd` | `Spawn` outputs `FuncStart(child)`; `Join` consumes `FuncEnd(child)` (or `unwind_end`). |
| **`tokio::select!` / `timeout`** | `combinator_wait` ($0,1$), `HeldGuard` ($0,1$), `ParkedWaiter` ($0,1$), `UncommittedEffect` ($0,1$) | Winning branch fires `SelectWinCancel` with `Reset` on losing branch places and chains deterministic `rel`/`skip(Inhibitor)` over every `HeldGuard` and `ParkedWaiter`. |

---

## 4. Executable Structural Contracts (`pn_ir::validate`)

Every compiled `CirProgram` and `CompiledNet` must satisfy:
- **`CIR001`–`CIR006`** (`validate_cir`): valid `entry_func`, unique `func.id` and `block.id`, closed CFG targets, valid callee `func_id` references, and in-bounds predicate declarations/variants.
- **`NET001`–`NET008`** (`validate_net`): dense canonical `PlaceId`/`TransId`, valid entry/unwind place IDs, valid arc endpoints with strictly positive weights, `0 < initial <= cap` for capped places, `Input`/`Read` weights `<= cap`, no zero-pre-arc source transitions, valid `DiagnosticDb` references, and strict 1-safe (`capacity == Some(1)`) control places (`FuncStart`, `FuncEnd`, `Control`, `ContendWait`, `ParkWait`).
- **Zero Silent Fallback**: Unresolved concurrency primitives in `lower_default_terminator` must emit `ApproximationWarning::UnresolvedPrimitiveFallback` rather than silently collapsing to `NoopControl`.

---

## 5. Explicit Approximation & Soundness Boundaries

1. **Sequential Consistency (SC) only**: Hardware weak-memory store buffers are not modeled; `PN020` inspects ordering annotations over SC traces.
2. **Single-Instance Static Net (`FuncStart(1)`)**: Concurrent calls to the same non-summarizable MIR function contend on a single 1-safe `FuncStart(1)` place (surfaced via capacity-overflow diagnostics rather than static subnet cloning).
3. **Bounded Artificial Capacities**: Unbounded channels (`cap = 16`), `ChannelLiveSenders` (`cap = 32`), `RwLock` (`cap = 10`), and `WriterWaiting` (`cap = 16`) use finite caps.
4. **Value Abstraction**: Non-predicate branches (`SwitchInt`) and loop counts are abstracted non-deterministically; pure arithmetic loops are cut under default `CycleRetentionPolicy::ResourceTouching`.
5. **Cleanup/Unwind Simplification**: Full unwind edges are included only for explicit `Panic`, unwinding callees, or cleanup blocks with `DropGlueCall`/`LockAcquire`/`LockRelease` unless unwind modeling is explicitly enabled (`CleanupPathSimplified` is emitted when cleanup edges are elided).
6. **Conformance Verification**: All mappings and invariants are exercised continuously on real compiled Rust MIR by `tests/mir_to_net.rs` via `--stop-after petrinet --dump-cir-json --dump-net-json`.
