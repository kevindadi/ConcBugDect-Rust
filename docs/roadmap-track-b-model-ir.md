# Track B Roadmap: IR & Petri Net Modeling Extensibility (`E4`–`E5`)

> **Status**: Proposal / RFC for feasibility review (no Rust code implementation in this PR)  
> **Scope**: `crates/pn-ir/`, `crates/pn-model/`  
> **Non-Scope**: Does **not** address or supersede open bug-fix issues `#45`–`#48` (tracked independently).

---

## 1. Goals & Architectural Invariants

Track B strengthens the compiler-independent IR (`pn-ir`) and Petri net compilation backend (`pn-model`) so cross-cutting concerns—unwind cleanup, hierarchical `select!`/`timeout` cancellation, timer ordering, and multi-variant predicate guards—scale cleanly across new primitives without monolithic pass drift.

Every proposal strictly enforces [`AGENTS.md`](../AGENTS.md) and [`crates/AGENTS.md`](../crates/AGENTS.md):

- **Strict MIR-Faithful Single-Instance Net Topology (Invariant #1 — Non-Negotiable)**: Every non-summarized `CirFunc` compiles to **exactly one** static subnet (`FuncStart(1)` -> basic blocks -> `FuncEnd(1)`). Track B **never** clones, duplicates, or statically unfolds MIR functions or closures inside `pn-model`.
- **Zero Compiler Coupling**: Zero `rustc_*` dependencies inside `crates/pn-ir` and `crates/pn-model`.
- **IR Backward Compatibility**: All new `pn-ir` fields carry `#[serde(default)]` so existing serialized `cir.json` fixtures continue to deserialize cleanly.
- **Channel Modeling Boundary**: Type-paired `ChannelModel` remains decoupled from PTA `AllocSite` unification.

---

## 2. Capability Checklist

- [ ] **[E4]** Cross-cutting `PrimitiveModel` lifecycle hooks, unified `UnwindPlan` consolidation, and hierarchical `CancellationScope` tree with call-site-guarded conditional resets (strictly single-instance static net)
- [ ] **[E5]** Bitmask multi-variant `PredicateMask(u64)` switch guards (supporting multi-arm matches and `_ =>` wildcards up to 64 variants) paired with uniform `FuncStart` predicate re-initialization

---

## 3. Detailed Technical Proposals

### E4. Cross-Cutting `PrimitiveModel` Lifecycle Hooks, Unified `UnwindPlan` & Hierarchical `CancellationScope`

#### Problem Statement
1. **Cross-cutting pass drift in `crates/pn-model/src/plugin.rs`**: Today `compile_cir_to_net` hardcodes knowledge of concrete `CirTerminator` variants in five separate side-passes (`can_unwind` Pass 1.5, `prepare_select_cancellable_resources`, `prepare_timer_epoch_places`, `prepare_multi_target_held_places`, and `finalize_timer_ordering`). Whenever a new primitive (e.g., `AsyncTimeout`, `BarrierWait`, `CondvarWait`, `OnceCall`, or future `tokio::sync::{watch, broadcast, OnceCell}`) is added or extended, one or more side-passes easily fall out of sync.
2. **Fragmented unwind reasoning across `plugin.rs`, `summary.rs`, and plugins**: Unwind capability (`can_unwind_funcs`), caller cleanup inclusion (`calls_unwinding_callee`), summary exclusion (`summary.rs`), and `func_unwind_ends` routing each inspect slightly different subsets of `CirTerminator` variants, and combinators/`OnceCall` lack a unified unwind-target contract.
3. **Flat cancellation scope & shared-helper cross-contamination (`plugin.rs`, `tokio_async.rs`)**:
   - `PendingSelectCancel` uses a flat list of direct/extra cancelled units, so synthetic child units created inside nested `select!`/`timeout` blocks do not automatically propagate upward to outer cancellation scopes.
   - When a losing `select!` branch `B` statically calls a shared non-summarized async helper `H` (e.g., `helper(&mtx).await`) that is also invoked concurrently by an unrelated task `T_other`, unconditionally attaching `Reset` arcs from `B`'s `SelectWinCancel` onto `H`'s single static subnet places can erroneously wipe out `T_other`'s live execution inside `H`!

#### Proposed Architecture
1. **Optional Lifecycle Hooks on `PrimitiveModel` (`crates/pn-model/src/plugin.rs`)**:
   ```rust
   pub trait PrimitiveModel: Send + Sync {
       fn name(&self) -> &'static str;
       fn register_resources(&self, prog: &CirProgram, db: &mut DiagnosticDb, net: &mut NetBuilder, res: &mut ResourceTable, opts: &LowerOptions);
       fn lower_term(&self, ctx: &mut LoweringCtx<'_, '_>, bb: u32, bb_last: PlaceId, term: &CirTerminator) -> bool;

       // New default-empty cross-cutting hooks:
       fn collect_unwind_callees(&self, _term: &CirTerminator, _out: &mut Vec<u32>) {}
       fn collect_cancellable_trackers(&self, _func: &CirFunc, _net: &mut NetBuilder, _res: &mut ResourceTable, _opts: &LowerOptions) {}
       fn collect_timer_sites(&self, _func: &CirFunc, _net: &mut NetBuilder, _res: &mut ResourceTable, _opts: &LowerOptions) {}
       fn collect_multi_target_trackers(&self, _func: &CirFunc, _net: &mut NetBuilder, _res: &mut ResourceTable, _opts: &LowerOptions) {}
   }
   ```
   Each built-in plugin (`SyncLockModel`, `TokioAsyncModel`, `CondvarBarrierOnceModel`, `ChannelModel`, `TaskControlModel`) becomes the single source of truth for its own unwind callees, cancellation trackers, timer urgency resets, and multi-target held places. Adding a new primitive plugin requires zero edits to `plugin.rs`.

2. **Unified `UnwindPlan` Module (`crates/pn-model/src/unwind.rs`)**:
   - Add an accessor `CirTerminator::unwind_target(&self) -> Option<u32>` in `crates/pn-ir/src/cir.rs` (plus backward-compatible `#[serde(default)] unwind: Option<u32>` where needed for `OnceCall`, `AsyncCombinator`, `AsyncTimeout`, `RayonJoin`).
   - Compute a single `UnwindPlan` once before summarization & Pass 3:
     - `can_unwind_funcs: FxHashSet<u32>` (closed transitively using `PrimitiveModel::collect_unwind_callees` + direct `Call`/`DropGlueCall`).
     - `include_cleanup_funcs: FxHashSet<u32>` (shared identically by `FuncSummaryTable` and `compile_cir_to_net`).
     - `unwind_end_of(func_id) -> Option<PlaceId>`.
   - Guarantees `summary.rs`, Pass 1.5, and Pass 3 never disagree on whether a function can unwind.

3. **Hierarchical `CancellationScope` Tree & Call-Site-Guarded Conditional Resets (`crates/pn-model/src/cancellation.rs`)**:
   - Organize cancellation metadata as a tree indexed by enclosing `func_id`:
     ```rust
     pub struct FuncScopeExtras {
         pub synthetic_units: Vec<ExecUnitId>,
         pub synthetic_parked: Vec<ParkedWaiterMeta>,
         pub call_wait_places: Vec<(u32 /*callee_fid*/, PlaceId /*caller_call_wait*/)>,
     }
     ```
   - Outer `select!`/`timeout` scopes automatically inherit `FuncScopeExtras` across the entire transitive callee closure of every losing branch.
   - **Call-Site-Guarded Conditional Reset (Zero Subnet Cloning!)**:
     - Partition callees of a cancelled branch `B` into:
       - *Scope-exclusive callees* (called only from inside `B`'s cancellation subtree): direct `Reset` on `win_t` (zero overhead, unchanged from today).
       - *Shared non-summarized callees `H`* (called from both `B` and at least one call site outside `B`'s scope): instead of blindly resetting `H` on `win_t`, append a deterministic 2-branch cleanup step on `win_t`'s cleanup chain guarded by `B`'s own `call_wait_p(B -> H)`:
         - **Branch 1 (`Read(call_wait_p, 1)` + `Reset(call_wait_p)`)**: `B` is actually suspended inside `H` -> reset `H`'s control/wait places and release `H`'s `HeldGuard`/`ParkedWaiter`.
         - **Branch 2 (`Inhibitor(call_wait_p, 1)`)**: `B` is **not** currently calling `H` -> skip resetting `H`, leaving any concurrent task `T_other` executing `H` completely undisturbed!
     - **Single-Instance Invariant Proof**: `H` remains a single static subnet (`FuncStart(1)` -> `FuncEnd(1)`). Only two extra transitions (`cancel_h_active` / `cancel_h_skip`) attach to `win_t`'s existing sequential cleanup chain.

#### Feasibility, Risks & Mitigations
- **Risk**: Extra sequential cleanup step per shared callee increases path length slightly on `win_t`.
  - *Mitigation*: Only emitted for non-summarized callees that are genuinely shared with call sites outside the cancellation scope; scope-exclusive callees keep zero-step direct `Reset` arcs.

---

### E5. Bitmask Multi-Variant Predicate Guards (`PredicateMask`) & Uniform `FuncStart` Reset

#### Problem Statement
`CirTerminator::Switch::predicate_guard` (`crates/pn-ir/src/cir.rs`) currently uses `Option<(u32, Vec<Option<u8>>)>`, meaning each switch arm can guard at most **one** concrete variant (`Some(v)`). For Rust `match` expressions with:
- Multi-variant arms (`Mode::Read | Mode::Peek => ...`), or
- Wildcard fallback arms on 3+ variant enums (`State::Init => ..., _ => ...`),
the arm's guard drops to `None` (unconstrained non-determinism), leaking infeasible paths and causing avoidable false positives even when CEGAR activates the enum predicate. Additionally, `PredicateFlag` reset semantics on `FuncStart` need a uniform contract across both known (`initial_variant: Some(v)`) and unknown (`None`) predicates.

#### Proposed Architecture
1. **`PredicateMask` in `crates/pn-ir/src/cir.rs`**:
   ```rust
   /// Compact 64-variant bitmask guarding a `Switch` arm (`bit v == 1` iff variant `v` enables this arm).
   #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
   pub struct PredicateMask(pub u64);

   impl PredicateMask {
       pub const UNCONSTRAINED: Self = Self(0);
       pub fn single(variant: u8) -> Self { /* 1u64 << variant if variant < 64 */ }
       pub fn from_variants(vs: &[u8]) -> Self { ... }
       pub fn complement(used: Self, num_variants: u8) -> Self { ... }
       pub fn iter_variants(self, num_variants: u8) -> impl Iterator<Item = u8> { ... }
   }
   ```
   - Add `#[serde(default, skip_serializing_if = "Option::is_none")] pub predicate_masks: Option<(u32, Vec<PredicateMask>)>` to `CirTerminator::Switch` while keeping `predicate_guard` readable via a unified helper `effective_predicate_masks(&self, num_variants: u8)` (100% JSON backward-compatible).
   - Validate mask length (`masks.len() == targets.len()`) and bit bounds (`mask.0 >> num_variants == 0`) in `pn_ir::validate_cir`.

2. **Net Lowering & CEGAR Tag Alignment (`crates/pn-model/src/plugin.rs`)**:
   - When an active predicate guards a `Switch` arm with `mask` having $m \ge 1$ set bits:
     - Emit one transition per `v in mask.iter_variants(num_variants)` guarded by `NetArcKind::Read(pred_place(id, v), 1)`.
     - When the predicate is lazy/inactive, emit a `CirTraceTag::PredGuardMask { func_id, pred_id, mask: u64 }` (extending `CirTraceTag` cleanly so `pn-check::cegar` refutes traces whenever the tracked variant `v` satisfies `(mask & (1 << v)) == 0`).
   - Uniform `FuncStart` re-initialization contract: every active predicate with `num_variants > 1` is reset at `FuncStart` — deterministically (`from_v -> init_v`) when `initial_variant == Some(init_v)`, and non-deterministically (`from_v -> to_v`) when `initial_variant == None`.

#### Feasibility, Risks & Mitigations
- **Risk**: Large masks (e.g., 8 variants) emit up to $k$ parallel guarded transitions for one wildcard arm.
  - *Mitigation*: Enums tracked by predicate abstraction are already capped at `2..=8` variants by default (`MAX_ENUM_VARIANTS = 8`), and only one variant token is ever marked at runtime (`sum_v M[pred_v] == 1`), so branching factor at exploration time remains strictly `1` (zero state-space blowup!).

---

## 4. Planned File Touch Map (Upon Approval)

| Crate / Path | Role |
| --- | --- |
| `crates/pn-ir/src/{cir.rs, net.rs, validate.rs}` | `PredicateMask`, `Switch::predicate_masks`, `CirTerminator::unwind_target()`, `CirTraceTag::PredGuardMask`, CIR validation (E4, E5) |
| `crates/pn-model/src/unwind.rs` *(new)* | Shared `UnwindPlan` pass used by `plugin.rs` & `summary.rs` (E4) |
| `crates/pn-model/src/cancellation.rs` *(new)* | Hierarchical `CancellationScope` tree & call-site-guarded conditional reset builder (E4) |
| `crates/pn-model/src/{plugin.rs, summary.rs, sync_locks.rs, tokio_async.rs, condvar_sync.rs, channels.rs, tasks.rs}` | `PrimitiveModel` lifecycle hooks, `UnwindPlan` integration, `PredicateMask` lowering & uniform `FuncStart` reset (E4, E5) |
| `crates/pn-check/src/cegar.rs` | Bitmask check for `CirTraceTag::PredGuardMask` (E5) |

---

## 5. Verification & Acceptance Criteria (When Implemented)

1. **Unit & Model-Checking Tests (`crates/pn-ir`, `crates/pn-model`)**:
   - Custom external `PrimitiveModel` plugin test exercising all 4 lifecycle hooks without modifying `plugin.rs`.
   - Shared async helper cancellation test: `Task A` cancels a `select!` arm while `Task B` concurrently runs shared helper `H` — assert `H` stays a single static subnet and `Task B` completes without false deadlock or reset corruption.
   - Multi-level nested `select!` / `timeout` cancellation test propagating synthetic `BarrierWait` units cleanly.
   - 4-variant enum `Switch` test with `A | B => safe` and `_ => deadlock` using `PredicateMask`, proving zero false deadlocks under both eager and lazy CEGAR modes.
2. **Regression Gate**:
   - `cargo test -p pn-ir -p pn-model -p pn-engine -p pn-check -p pn-report`
   - `cargo test --test mir_to_net` and `cargo test --test regression`.

---

## 6. Open Design Questions for Reviewers

1. For **E4** call-site-guarded resets: if a shared non-summarized helper `H` is concurrently executed by *two* tasks inside the *same* `select!` branch (impossible in standard sequential async branches, possible only via re-entrant `join!`), should `CancellationScope` emit an explicit `ApproximationWarning` when a shared callee is guarded?
2. For **E5**, should we deprecate `Switch::predicate_guard` once `predicate_masks` lands, or retain both indefinitely for `cir.json` backward compatibility?
3. For **E5** wildcard arms on 64+ variant enums (rare in practice), is falling back to `PredicateMask::UNCONSTRAINED` (sound over-approximation) acceptable, or should we cap tracked enums at `<= 16` variants?
