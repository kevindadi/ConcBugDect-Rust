# Track A Roadmap: PTA & MIR Frontend Extensibility (`E1`–`E3`)

> **Status**: Proposal / RFC for feasibility review (no Rust code implementation in this PR)  
> **Scope**: `src/memory/pta/`, `src/frontend/`, `src/config.rs`, `src/options.rs`, `src/bin/cargo-pn.rs`, `pn.toml`  
> **Non-Scope**: Does **not** address or supersede open bug-fix issues `#38`–`#44` (tracked independently).

---

## 1. Goals & Architectural Invariants

Track A upgrades the `rustc_private` frontend and k-CFA Andersen pointer analysis (`src/`) from ad-hoc per-primitive special cases to composable, contract-driven infrastructure. Every proposal below strictly preserves the core invariants in [`AGENTS.md`](../AGENTS.md) and [`src/AGENTS.md`](../src/AGENTS.md):

- **Two-Tier Isolation**: All `rustc_private` logic remains strictly inside `src/`; no `rustc_*` types leak into `crates/*`.
- **Single-Instance MIR-Faithful Net Boundary**: Frontend lowering continues to emit one `CirFunc` per lowered MIR body; no static function cloning or CPN-to-P/T unfolding is introduced.
- **PTA Expansion Gate**: Whole-program PTA expansion remains gated by `CrateExpansionPolicy::allows_def_for_cir`; stdlib and third-party crates are modeled via `CallModel`s and `pn.toml` regexes rather than expanding stdlib MIR.
- **TOML Convention**: All regex entries in `pn.toml` remain single-quoted literal strings without raw `'r...'` prefixes.

---

## 2. Capability Checklist

- [ ] **[E1]** Declarative PTA `CallModel` contract, interprocedural loop-context summary tagging (closing FP-F4), bounded CTFE static relocation decoding, and unified multi-hop unsize/indirect resolver
- [ ] **[E2]** Unified `PlaceSlot`-keyed intra-procedural `SlotFlowGraph` and pluggable `MirPrimitiveRecognizer` registry with declarative third-party crate configuration
- [ ] **[E3]** `cargo metadata`-driven target & workspace crate-scope discovery (`--bin <NAME>`, custom `[lib] name`, standalone `lib + main`, deterministic `build_script_build` filtering)

---

## 3. Detailed Technical Proposals

### E1. Declarative PTA `CallModel` Contract, Loop-Context Summary Tagging & CTFE Relocation Decoding

#### Problem Statement
1. **Ad-hoc `CallModel` drift (`src/memory/pta/model/*.rs`)**: Today 50+ stdlib models manually emit combinations of `Copy`, `Load`, `dest_field0`, `container_elem_addr`, and `AggregateSpec`. Small omissions repeatedly introduce silent indirection leaks (e.g., spurious `Copy` on deref models, missing `dest_field0` on `Result`/`Option` returns, or dropped composite fields on container extraction).
2. **Intraprocedural-only summary loop tagging (`FP-F4`, `src/memory/pta/builder.rs`)**: `compute_mir_loop_bbs` only marks allocations created directly inside a function's own loop body as `summary_nodes`. Allocations returned by helper factories called inside loops (`for _ in 0..n { locks.push(make_lock()); }`) stay singletons (`cap = 1`), causing false self-deadlocks when locking two items from the collection.
3. **Unresolved `static` / `const` pointer graphs (`src/memory/pta/builder.rs`)**: `static_ref_global` does not inspect CTFE constant-allocation relocations, so static references (`static REF: &Mutex<T> = &GLOBAL;`) and static dispatch tables (`static HANDLERS: [fn(&Mutex<T>); 2] = [h1, h2];`) lose target provenance.
4. **Fragmented multi-hop resolution (`src/memory/pta/analysis.rs`, `builder.rs`)**: Indirect calls, closure env bindings, and `unsize_sites` use separate fixed-depth hop assumptions (1–2 hops), breaking nested smart-pointer/cell stacks (`&Box<dyn FnMut()>`, `&UnsafeCell<dyn Trait>`).

#### Proposed Architecture
1. **Declarative `CallModel` Descriptor (`src/memory/pta/model/mod.rs`)**:
   ```rust
   #[derive(Clone, Copy, Debug, PartialEq, Eq)]
   pub enum ReceiverIndirection {
       ByVal,         // Copy arg0 directly
       Ref1Hop,       // Load(arg0) -> target
       Container2Hop, // Load(arg0) -> container heap; field/inner access
       IndexedElem,   // Offset(Load(arg0), [Index]) -> H_container[*]
   }

   #[derive(Clone, Copy, Debug, PartialEq, Eq)]
   pub enum ReturnShape {
       Direct,         // dest
       OptionOrResult, // dest + dest_field0 (payload)
       Tuple2,         // dest_field0 + dest_field1
       Guard,          // dest + dest_field0 + deref-forwarding
   }

   pub struct DeclarativeModelSpec {
       pub receiver: ReceiverIndirection,
       pub ret: ReturnShape,
       pub aggregate: AggregateSpec,
       pub marks_summary: bool,
   }
   ```
   A reusable `DeclarativeCallModel` adapter lowers `DeclarativeModelSpec` uniformly into `ConstraintSet` + `CallNodes` requirements, eliminating manual `Copy`/`Load`/`dest_field0` wiring for existing stdlib models and making third-party crate support (`flume`, `crossbeam`, `dashmap`, `parking_lot`) compact declarative registrations.

2. **Interprocedural Loop-Context Summary Tagging (`src/memory/pta/{context.rs, builder.rs, analysis.rs}`)**:
   - Extend `KCallSite` / interned `ContextId` metadata with a 1-bit `in_loop: bool` flag (preserving the `MAX_CONTEXTS_PER_FUNC = 32` budget cleanly by inheriting `caller_ctx.in_loop || loop_bbs[caller_func].contains(&call_bb)`).
   - Inside `ConstraintBuilder`, whenever `self.ctx_in_loop` is `true`, tag newly created heap `AllocSite`s as `summary_nodes` (identical to intraprocedural loop allocations).
   - **Soundness & Precision**: Factory calls outside loops keep `in_loop = false` (preserving singleton precision `cap = 1`), while factory calls inside any transitive loop cleanly obtain `is_summary_resource = true` (`cap = 2`, closing FP-F4).

3. **Bounded CTFE Relocation Decoding (`src/memory/pta/builder.rs`)**:
   - Add `seed_static_relocations(global_def_id, depth)` guarded by `MAX_CTFE_RELOC_DEPTH = 4` and `CrateExpansionPolicy`:
     - Query `tcx.eval_static_initializer(def_id)` and iterate `ConstAllocation::provenance().ptrs()`.
     - For `GlobalAlloc::Static(target_did)` emit `AddressOf { dst: slot, obj: Global(target_did) }` and recurse; for `GlobalAlloc::Function { instance }` emit `AddressOf { dst: slot, obj: FnObj(instance) }`; for `GlobalAlloc::Memory(alloc)` walk nested relocations up to depth 4.
     - Catch/ignore unevaluable or generic statics cleanly without panicking.

4. **Unified Bounded-BFS Indirect & Unsize Resolver (`src/memory/pta/{builder.rs, analysis.rs}`)**:
   - Store `extra_derefs: u8` + `field_offset` on `UnsizeSite` and share a single bounded-BFS helper (`MAX_RESOLVE_HOPS = 4`) across `solve_in_place`, `resolve_indirect_callees`, and `resolve_virtual_callees`.

#### Feasibility, Risks & Mitigations
- **Risk**: `in_loop` bit could double context count in deep call graphs.
  - *Mitigation*: Enforce existing `MAX_CONTEXTS_PER_FUNC = 32` cap; if a callee already reaches the cap, merge into a fallback context with `in_loop` OR'd soundly.
- **Risk**: CTFE `eval_static_initializer` on huge static byte arrays (e.g. embedded tables) could slow PTA.
  - *Mitigation*: Only iterate `provenance().ptrs()` (sparse relocation table — empty for plain byte arrays!) and cap relocations per static (e.g. `MAX_RELOCS_PER_STATIC = 64`).

---

### E2. Unified `SlotFlowGraph` & Pluggable `MirPrimitiveRecognizer` Registry

#### Problem Statement
1. **Five duplicated local-tracking maps (`src/frontend/mir_to_cir.rs`, `src/frontend/blocking.rs`)**: `local_ref_source`, `local_copy_source`, `assign_forward_from_slot`, `BlockingCollector::def_source`, and `populate_channel_recv_eof_targets::tracked_locals` each re-implement subsets of intra-procedural value forwarding — some keyed by bare `Local`, others by `(Local, Option<u32>)`, causing recurrent mismatches on coroutine-saved `JoinHandle`s, guards, `Semaphore`s, `Barrier`s, and channel EOF switches.
2. **Monolithic terminator lowering (`src/frontend/mir_to_cir.rs`)**: `lower_mir_terminator` exceeds 1,500 lines, coupling MIR pattern recognition tightly with CIR emission and making third-party crate additions (`flume`, `crossbeam_channel`, `tokio::sync::{broadcast, watch, OnceCell}`) invasive.

#### Proposed Architecture
1. **Unified `SlotFlowGraph` (`src/frontend/slot_flow.rs`)**:
   ```rust
   pub type PlaceSlot = (rustc_middle::mir::Local, Option<u32>);

   #[derive(Clone, Copy, Debug, PartialEq, Eq)]
   pub enum SlotEdgeKind {
       AssignMoveOrCopy,
       RefBorrow,
       Deref,
       IntoFuture,
       PinWrap,
       ResultOptionUnwrap,
       ArcRcWrapOrClone,
   }

   pub struct SlotFlowGraph { /* directed edges: dst_slot -> SmallVec<[(PlaceSlot, SlotEdgeKind, BasicBlock); 2]> */ }
   ```
   - Built once per MIR body in linear time over statements and recognized wrapper calls, canonicalizing coroutine saved-local projections via `CoroutineLayoutResolver`.
   - Provides uniform, cycle-safe BFS/DFS queries (`resolve_unique_origin`, `all_origins`, `canonical_slot`, `find_origin_where`) consumed by `BlockingCollector`, 2-hop Tokio future tracking, `JoinHandle` tracking, `Semaphore`/`Barrier` constructor tracking, and channel EOF discovery.
   - Detects multi-source merges (`origins.len() > 1`) explicitly instead of silently overwriting a `HashMap` entry.

2. **Pluggable `MirPrimitiveRecognizer` Registry (`src/frontend/primitive_recognizer.rs`)**:
   - Mirror the proven `SharedMemRecognizerRegistry` architecture (`src/frontend/shared_mem.rs`):
     ```rust
     pub trait MirPrimitiveRecognizer: Send + Sync {
         fn name(&self) -> &'static str;
         fn recognize_call<'tcx>(&self, ctx: &PrimitiveRecogCtx<'_, 'tcx>, call: &CallSiteInfo<'tcx>) -> Option<RecognizedPrimitive>;
     }
     ```
   - Built-in recognizers wrap the existing `pn.toml`-driven `KeyApiRegex` tables (locks, async locks, condvars, barriers, semaphores, notify, channels, timers, atomics, tasks), while third-party or custom internal wrappers (`flume`, `tokio::sync::{broadcast, watch, OnceCell}`, `crossbeam_channel`) register cleanly via `PrimitiveRecognizerRegistry::register(...)` or extended `[api_patterns.*]` TOML sections (including optional `nonblocking = true` / `timed = true` metadata flags).

#### Feasibility, Risks & Mitigations
- **Risk**: Big-bang rewrite of `mir_to_cir.rs` risks regressions on `tests/regression.rs`.
  - *Mitigation*: Roll out incrementally — land `SlotFlowGraph` and `MirPrimitiveRecognizer` as standalone tested modules first, then migrate one primitive family at a time (`JoinHandle` -> `Semaphore`/`Barrier` -> `BlockingCollector` -> channels -> async futures) with differential `cir.json` checks on `bench/`.

---

### E3. `cargo metadata`-Driven Target & Crate-Scope Discovery

#### Problem Statement
`src/frontend/crate_scope.rs` currently parses `Cargo.toml` by hand (`discover_workspace_crates`), which misses `**` workspace globs, implicit path-dependency members, standalone packages containing both `src/lib.rs` and `src/main.rs`, and custom `[lib] name` overrides. Meanwhile `src/bin/cargo-pn.rs` lacks `--bin <NAME>` support and relies on heuristic path filtering to skip build scripts.

#### Proposed Architecture
- Query `cargo metadata --no-deps --format-version 1` once inside `cargo-pn` (and pass serialized workspace/target metadata via an internal env var such as `PN_CARGO_METADATA_CRATES`, with graceful fallback to existing TOML parsing when `pn` is invoked directly without `cargo-pn` or offline without a manifest).
- Extract directly from Cargo's authoritative metadata:
  1. All workspace member package names and normalized library crate names (including custom `[lib] name`).
  2. Current package's own `[lib]` target crate name so standalone `src/lib.rs + src/main.rs` and `--example` targets automatically expand their own library crate.
  3. Available `bin` and `example` targets, enabling `--bin <NAME>` in `cargo-pn` and `Options::target_kind` (`TargetKindFilter::Bin(String)`).
  4. Authoritative exclusion of `custom-build` (`build_script_build`) targets via target kind + crate name + rustc's `--out-dir` (instead of checking `--pn-analysis-dir`).

#### Feasibility, Risks & Mitigations
- **Risk**: `cargo metadata --no-deps` adds a subprocess invocation in `cargo-pn`.
  - *Mitigation*: `--no-deps` does not resolve network registries or build crates (~30–60ms once per `cargo pn` run, zero overhead per `rustc` callback), and gracefully falls back to local TOML parsing on failure.

---

## 4. Planned File Touch Map (Upon Approval)

| Crate / Path | Role |
| --- | --- |
| `src/memory/pta/model/mod.rs`, `std_sync.rs`, `arc_rc.rs` | `DeclarativeModelSpec` & `DeclarativeCallModel` adapter (E1) |
| `src/memory/pta/{context.rs, builder.rs, analysis.rs}` | Interprocedural `in_loop` summary tagging, bounded CTFE relocations, unified 4-hop resolver (E1) |
| `src/frontend/slot_flow.rs` *(new)* | Unified `PlaceSlot`-keyed intra-procedural `SlotFlowGraph` (E2) |
| `src/frontend/primitive_recognizer.rs` *(new)* | Pluggable `MirPrimitiveRecognizer` trait & registry (E2) |
| `src/frontend/crate_scope.rs`, `src/bin/cargo-pn.rs`, `src/options.rs`, `src/config.rs`, `pn.toml` | `cargo metadata` discovery, `--bin <NAME>`, extended `[api_patterns.*]` metadata (E2, E3) |

---

## 5. Verification & Acceptance Criteria (When Implemented)

1. **Unit & MIR Integration Tests**:
   - Declarative PTA model contract tests covering all `(ReceiverIndirection, ReturnShape)` pairs.
   - End-to-end MIR-PTA test proving loop-called factory locks receive `is_summary_resource = true` while non-loop calls remain singleton (`cap = 1`).
   - CTFE static reference & static fn-pointer table PTA test.
   - `SlotFlowGraph` unit tests across coroutine slots, `Pin`/`IntoFuture`, `Result`/`Option` unwraps, and multi-origin merges.
   - `CargoMetadataDiscovery` JSON fixture tests covering `**` globs, custom `[lib] name`, standalone `lib + main`, `--bin <NAME>`, and `build_script_build` exclusion.
2. **Regression Gate**:
   - `cargo test -p pn-ir -p pn-model -p pn-engine -p pn-check -p pn-report`
   - `cargo test --lib`, `cargo test --test mir_to_net`, and `cargo test --test regression` (with zero new FPs/FNs across `bench/`).

---

## 6. Open Design Questions for Reviewers

1. For **E1**, should `in_loop` summary tagging be enabled by default (directly resolving `FP-F4`), or gated behind a `pn.toml` toggle (e.g. `interproc_loop_summary = true`)?
2. For **E2**, do you prefer migrating `mir_to_cir.rs` onto `MirPrimitiveRecognizer` in one pass after #41–#44 land, or incrementally per primitive family?
3. For **E3**, should `cargo pn -p <pkg>` without `--bin` analyze **all** `[[bin]]` targets of `<pkg>` (into separate `<analysis-dir>/<bin_name>/` folders), or require `--bin <NAME>` when multiple binaries exist?
