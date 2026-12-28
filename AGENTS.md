# AGENTS.md — ConcBugDect-Rust Guide for AI Agents

ConcBugDect-Rust is a Petri-net-based static concurrency bug detector and temporal model checker for Rust. It runs as a `rustc_private` compiler wrapper (`pn` / `cargo pn`), lowers Rust MIR and whole-program k-CFA pointer analysis into a compiler-independent Concurrency IR (`CirProgram` + `PointsToIndex`), compiles concurrency primitives into a bounded Place/Transition (P/T) Petri net (`CompiledNet`), explores the reachable state graph (`CsrStateGraph`), verifies structural/temporal/automata properties (`PN001`–`PN050`), and emits multi-format diagnostics.

---

## 1. Two-Tier Architecture & Isolation Boundary

The codebase is strictly split across two boundaries:

| Tier | Path | Compiler Dependency | Responsibilities |
| --- | --- | --- | --- |
| **Driver & MIR Frontend** | [`src/`](src/) | **Depends on `rustc_private`** (`nightly-2026-11-30`) | `RUSTC_WRAPPER` CLI (`pn`, `cargo-pn`), `PTACallbacks`, `CallGraph`, `CoroutineLayoutResolver`, `BlockingCollector`, `mir_to_cir`, k-CFA `pta/` |
| **Formal Analysis Backend** | [`crates/pn-backend/`](crates/pn-backend/) | **Pure Rust (NO `rustc_private`)** | Single consolidated crate with 6 submodules: `ir` (IR, `CompiledNet` backed by `unipn::Net<ConcBugSchema>` + `unipn::Marking<usize>`, & UniPN `NodeLabel` `PlaceLabel`/`TransLabel`), `model` (`AllocId` resource plan, `Pure`/`OpaqueWrapper`/`InlineLeaf`/`InlineGraph` summaries, & 7 primitive plugins), `engine` (`CompactMarkingView` impl `CountMarkingView`/`CountMarkingMut`, reduction impl `NetReducer<ConcBugSchema>`/`NetReducer<UniversalSchema<PlaceLabel, TransLabel>>`/`ModelReducer`, `StaticPor` impl `IndependenceRelation`, `CompiledNetSystem` impl `ObservableTransitionSystem`, `PnEngineExplorer` impl `StateExplorer` + `explore_with_stop`, `CsrStateGraph` impl `StateGraph`/`BidirStateGraph` delegating SCCs to `unipn::compute_sccs_in`), `check` (Farkas `p_semiflows_within`/`t_semiflows`/`p_invariant_status`, `StateEquationPruner` delegating to `check_net_state_equation_reachability`, `MicroLpSolver` impl `LinearSolver`, `SiphonTrapProver` impl `NetStructuralProver<ConcBugSchema>`/`StructuralProver`, CEGAR, CTL/LTL/ptLTL/DFAs impl `AtomEvaluator`/`ActionAtomEvaluator`/`CtlChecker`/`LtlChecker`/`PastLtlChecker`, detectors with `VerificationBasis`), `report` (Foata refinement, HTML/SARIF/text), `unipn_bridge` (UniPN v0.5 `LiftToUniversal<ConcBugSchema>`, `UniversalModel::lift_with`, `QuerySpec::DeadlockFreedomOutside`, `export_typed_json`/`export_typed_model_format`/`verify_typed_with_builtin_data`, `json`/`pnml`/`tina`/`lola` codecs & `IdMap` witness resolver) |

**Architectural rule**: Never import `rustc_*` crates inside `crates/pn-backend/`. All compiler-specific information must cross the boundary serialized inside `pn_backend::ir::CirProgram` and `pn_backend::ir::DiagnosticDb`.

---

## 2. Exact Codebase Terminology (Anti-Hallucination Reference)

Do not assume names from older notes or comments. Always use the actual Rust symbols in the current workspace:

| Concept | Actual Symbol & Location | Common Misconception / Trap |
| --- | --- | --- |
| Concurrency IR program | `pn_backend::ir::CirProgram` (`crates/pn-backend/src/ir/cir.rs`) | Not `MirCir` |
| IR function / stmt / resource | `CirFunc`, `CirStmtOp`, `ResourceDecl` (`crates/pn-backend/src/ir/`) | Not `CirFunction`, `CirStatement`, `ResourceMeta` |
| Modeling plugin trait | `PrimitiveModel` (`crates/pn-backend/src/model/plugin.rs`) | Not `ModelPlugin` |
| `PN007` / `PN008` / `PN009` | `Livelock`, `ResourceLeak`, `OrphanedTask` (`CheckMode::Soundness`) | **Implemented & tested** via BSCC condensation + WF-net proper termination in `detectors.rs`, `tests/mir_to_net.rs`, & `sarif.rs` |
| `PN011` / `PN012` / `PN031` | `CapacityOverflow`, `DeadSyncTransition`, `OverRelease` | **Implemented & tested** via `CapacityOverflowEvent`, `detect_token_pumps`, `fired_transitions`, & `over_release_events` |
| `CIR`/`Net` contracts & MIR tests | `validate_cir`, `validate_net`, `--dump-cir-json`, `--dump-net-json`, `tests/mir_to_net.rs` | White-box MIR-to-Net conformance & differential P-invariant/reduction/POR verification (mapping specs in module doc comments of `mir_to_cir.rs`, `plugin.rs`, `net.rs`, `explore.rs`) |
| `PN041` rule | `FindingKind::ChannelClosedSendOrDeadlock` | **Implemented & tested** in `channels.rs`, `detectors.rs`, & `sarif.rs` |
| `PN042` / `PN043` / `PN044` | `CancelSafetyViolation`, `BlockingInAsync`, `ChannelShutdownHang` | **Implemented and tested** in `crates/pn-check` & `tests/regression.rs` |
| `RuntimeWorkerPool` | *(Does not exist)* | Not implemented in `pn-ir` or `pn-model` |
| `NetArcKind::BroadcastTo` / `ChannelClosed` | Defined in `crates/pn-ir/src/net.rs` | **Wired** in `condvar_sync.rs`, `tokio_async.rs`, `channels.rs`, & `explore.rs` |
| `AliasUnknownPolicy` | `src/config.rs` -> `LowerOptions::conservative_unknown_alias` | **Wired** in `PointsToIndex::may_alias` (`cir.rs`) & `resolve_alloc_resources` (`alias_unifier.rs`); emits `UnknownAliasConservative` |
| Unwind / panic / cleanup filtering | `prune_unwind_panic_and_cleanup_blocks` (`src/frontend/mir_to_cir.rs`) | MIR `unwind`, `panic`, and `cleanup` blocks are filtered strictly during MIR→CIR→Net lowering (preserving surviving MIR `bb_id`s so PTA and CIR share the exact same unmodified MIR); `UnwindSink`/`UnwindPanic` were removed so LPN semantics align 100% with UniPN |
| UniPN generic schema & analysis traits | `ConcBugSchema`/`ConcBugNet`/`PlaceLabel`/`TransLabel`/`ConcBugToUniversalLifter` (`crates/pn-backend/src/ir/unipn_labels.rs`), `CompactMarkingView`/`CsrStateGraph`/`CompiledNetSystem`/`PnEngineExplorer`/`StaticPor`/`PropertyPreservingReducer` (`crates/pn-backend/src/engine/`), `EvalContext`/`PnCtlChecker`/`PnLtlChecker`/`PnPastLtlChecker`/`MicroLpSolver`/`SiphonTrapProver` (`crates/pn-backend/src/check/unipn_traits.rs`) | Pinned to UniPN v0.5.0 `1c238a8` (PR #34 + v0.5.0 + PR #35 + `ff0ee16`): `CompiledNet` wraps `unipn::Net<ConcBugSchema>` + `unipn::Marking<usize>` directly; lifts via `LiftToUniversal<ConcBugSchema>` (`UniversalModel::lift_with`); deadlock checks normalize to `QuerySpec::DeadlockFreedomOutside { allowed_places }`; deduplicates Farkas `p_semiflows_within`/`t_semiflows`/`p_invariant_status`, `check_net_state_equation_reachability`, and `compute_sccs_in`; implements `NetReducer<ConcBugSchema>`, `NetReducer<UniversalSchema<PlaceLabel, TransLabel>>`, `ModelReducer`, `NetStructuralProver<ConcBugSchema>`, `StructuralProver`, `CountMarkingView`/`CountMarkingMut`, `ObservableTransitionSystem`, `StopCondition`, `StateGraph`/`BidirStateGraph`, `StateExplorer`, `IndependenceRelation`, `AtomEvaluator`/`ActionAtomEvaluator`, `CtlChecker`/`LtlChecker`/`PastLtlChecker`, and `LinearSolver` |
| Modular summaries & CEGAR | `FuncSummaryTable` (`crates/pn-backend/src/model/summary.rs`), `find_spurious_predicates` (`crates/pn-backend/src/check/cegar.rs`) | `Pure`/`OpaqueWrapper`/`InlineLeaf`/`InlineGraph` helper inlining (`--no-summaries`) and lazy enum/coroutine predicate CEGAR (`--cegar-iters` / `--no-cegar`) |
| Structural deadlock check | `analyze_deadlock_structurally` (`crates/pn-backend/src/check/symbolic.rs`) | Siphon/Trap prover over cyclic closure `N*` (`--symbolic-check` or truncated fallback) |
| DataRace frontend plugins | `SharedMemRecognizerRegistry` (`src/frontend/shared_mem.rs`) | Built-in `RawPtrDerefRecognizer`, `InteriorMutCallRecognizer`, `RawPtrCallRecognizer`; extensible via `register()` |
| Weak-memory semantics | *(Removed — SC interleaving only)* | Hardware `StoreBuffer`/`OrderingSeg`/`SeqCstGlobal`/`AtomicFlush` were removed; `PN020` checks Release/Acquire annotations on SC traces |

---

## 3. Core Architectural Invariants & Scope Boundaries

These invariants represent deliberate design decisions and MUST be preserved:

1. **Strict MIR-Faithful Static Net Topology — NO Multi-Instance Modeling (`FuncStart(1)`)**:
   - The compiled Petri net (`CompiledNet`) MUST remain a faithful, 1-to-1 structural mirror of Rust MIR: every MIR function/closure compiles to **exactly one** static subnet (`FuncStart(1)` → basic blocks → `FuncEnd(1)`).
   - **NEVER** clone, duplicate, or statically unfold a MIR function/closure into multiple static subnet copies in the net model (`crates/pn-backend/src/model`) to represent concurrent multi-instance calls (including prohibiting CPN-to-P/T static function unfolding).
   - **Simulation-Only Multi-Instance Boundary**: If concurrent multi-instance execution of the same MIR function is ever supported in the future, it MUST NOT appear in the static net topology/modeling; multi-instance identity may ONLY be represented dynamically during **simulation / execution** (e.g., via tokens carrying instance identity/context over the single MIR-faithful net structure).
   - *(Clarification: `FuncSummary` in `summary.rs` only performs sound control-flow compression for small acyclic non-coroutine helper leaves.)*
2. **Selective MIR Lowering & Extensible `DataRace` Plugins**: Full MIR translation is intentionally out of scope. The frontend lowers concurrency primitives (`Type.api`), locks, atomics, `unsafe` raw-pointer operations, and cross-thread interior mutability (`Cell`/`RefCell`/`Rc::clone`/`core::ptr::*`) via the extensible `SharedMemRecognizer` code-plugin registry (`src/frontend/shared_mem.rs`).
3. **Channel Modeling Boundary**: Type-paired `ChannelModel` (`(ChannelKind, elem_ty)`) is intentionally kept independent of PTA `AllocSite` unification.
4. **Sequentially Consistent (SC) Interleaving Semantics Only**: ConcBugDect-Rust does not model hardware weak-memory store buffers (`StoreBuffer`/`OrderingSeg`/`SeqCstGlobal`/`AtomicFlush` were removed). `PN020` inspects Release/Acquire ordering annotations over SC traces.
5. **Entry-Function Requirement (Executable Targets Only)**: ConcBugDect-Rust requires an executable entry function (`tcx.entry_fn(())`, e.g., `fn main()` in a binary or `--examples` / `--example <NAME>` target). Standalone library crates and `--test` / `#[test]` harnesses are skipped cleanly; library code is analyzed via cross-crate MIR expansion (`--expand-scope workspace` / `--expand-crates`) from an executable caller.
6. **PTA Expansion Boundary**: Whole-program PTA expansion (`src/memory/pta/analysis.rs`) is gated strictly by `CrateExpansionPolicy::allows_def_for_cir`, relying on explicit stdlib `CallModel`s (`src/memory/pta/model/std_sync.rs`, `arc_rc.rs`, `atomic.rs`, `index.rs`), `Result`/`Option` unwrap forwarding (`src/memory/pta/builder.rs`), and external `Future::poll`/`IntoFuture::into_future` handling rather than expanding stdlib MIR.
7. **Lazy Predicate CEGAR Limitation**: `find_spurious_predicates` (`crates/pn-check/src/cegar.rs`) currently refines reachability/safety counterexamples (e.g., `PN001`/`PN010`). Existential/liveness properties (`PN002`/`PN003`/`PN005`) and non-reset `PredicateFlag` places in loops remain known limitations.

---

## 4. Build, Environment & Test Commands

Toolchain is pinned in [`rust-toolchain.toml`](rust-toolchain.toml) (`nightly-2026-11-30`, components `rustc-dev`, `rust-src`).

### Fast Backend Tests (No `rustc_private` Runtime DLL Needed)
```bash
cargo test -p pn-backend
```

### Build Driver & Run Full Regression Tests
Running `pn`, `cargo test --lib`, or `cargo test --test regression` requires the rustc sysroot shared libraries on the dynamic library path:
- **Linux**: `export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib:$LD_LIBRARY_PATH"`
- **macOS**: `export DYLD_LIBRARY_PATH="$(rustc --print sysroot)/lib:$DYLD_LIBRARY_PATH"`
- **Windows (PowerShell)**:
  ```powershell
  $sysroot = (rustc --print sysroot).Trim()
  $env:PATH = "$sysroot\bin;$env:PATH"
  ```

Commands:
```bash
cargo build --bin pn --bin cargo-pn
cargo test --lib
cargo test --test mir_to_net -- --nocapture
cargo test --test regression -- --nocapture
```

### Batch Detection Scripts
- Linux/macOS/Git-Bash: `./detect.sh bench/tokio-async -m all --pn-analysis-dir=tmp/tokio`
- Windows PowerShell: `.\detect.ps1 bench\tokio-async -m all --pn-analysis-dir tmp\tokio`

### Remote Build & Test Offload (`kevin@192.168.188.1`, Mutagen + SSH)
- **Division of labor**: Keep editing, `cargo check`, quick `cargo test -p pn-backend`, and fast iteration local. Offload heavy `rustc_private` builds (`cargo build --release --bin pn`), full integration/regression suites (`--lib`, `mir_to_net`, `regression`), `bench/real-bugs/` (39 crates), 47-crate core sweeps, and `bench/pta/` (105 runs) to the remote 64-core / 125 GiB Linux host (`kevin@192.168.188.1`). **Agents decide autonomously** whether to run locally or offload remotely based on expected build/test duration.
- **Prerequisites**: Native Windows `mutagen` (`scoop install mutagen`, or via Kiri/Docker) and passwordless OpenSSH access to `kevin@192.168.188.1`.
- **Sync model**: Top-level [`remote-run.ps1`](remote-run.ps1) (local/untracked via `.gitignore`) manages a Mutagen `one-way-replica` session (`concbugdect-remote`, local repo root → `~/ConcBugDect-Rust`, ignoring `.git`, `target/`, and `tmp/`), flushing automatically before each remote execution (pass `-NoSync` to skip flush).
- **Commands**:
  ```powershell
  .\remote-run.ps1 setup
  .\remote-run.ps1 sync
  .\remote-run.ps1 status
  .\remote-run.ps1 test-backend
  .\remote-run.ps1 test-all
  .\remote-run.ps1 real-bugs --tier core
  .\remote-run.ps1 pta --k 0,1,2 --strict-soundness
  .\remote-run.ps1 exec "cargo test --test mir_to_net -- --nocapture"
  .\remote-run.ps1 exec "rustc --version" -NoSync
  .\remote-run.ps1 stop
  ```
- **Environment overrides**: `PN_REMOTE_HOST` (default `kevin@192.168.188.1`), `PN_REMOTE_DIR` (default `~/ConcBugDect-Rust`), `PN_MUTAGEN_SESSION` (default `concbugdect-remote`).
- **Environment note**: The wrapper automatically exports `$HOME/.cargo/bin` and `LD_LIBRARY_PATH="$(rustc --print sysroot)/lib:$LD_LIBRARY_PATH"` on remote. Never pass `/build/` inside `--pn-analysis-dir` or `--out-dir`.

---

## 5. Critical Repository Invariants & Pitfalls

1. **`/build/` Path Exclusion**: `PTACallbacks::after_analysis` (`src/callback.rs`) skips any invocation where `output_directory` contains `"/build/"` (intended to skip Cargo build scripts). Never pass a `--pn-analysis-dir` path containing `/build/`.
2. **Offline HTML Invariant**: `tests/regression.rs` asserts that `report.html` contains **no** `http://` or `https://` URLs anywhere. Keep `crates/pn-backend/src/report/html.rs` 100% self-contained.
3. **Root `pn.toml` Auto-Loading Behavior**: `Options::parse_from_args` auto-loads `./pn.toml` from CWD if `--config` is not passed. Keep `pn.toml` regexes free of raw-string `'r...'` prefixes so repository-root runs match standard-library and user concurrency paths cleanly.
4. **Debug Taps**: Use `--stop-after <mir|callgraph|pointsto|petrinet|stategraph>` paired with `--viz-mir`, `--viz-callgraph`, `--viz-pointsto`, `--viz-cir`, `--dump-cir-json`, `--dump-net-json`, `--export-unipn <json|pnml|tina|lola>` (`--unipn-profile <lpn|data>`), `--viz-petrinet`, and `--viz-stategraph` to isolate bugs to a single stage.
5. **Git Workflow**: Commit each logical change atomically as you work on a feature branch, then merge into `main` and push when the task completes.
6. **Repository Language Convention**: All repository files (source code, comments, canonical `README.md` and `docs/*.md`, `AGENTS.md`, commit messages) MUST be written in English. Optional Simplified Chinese translations live exclusively under `README.zh-CN.md` and `docs/zh-CN/`.

---

## 6. Common Development Playbooks

- **Adding a Concurrency Primitive**:
  1. Add detection / MIR lowering in `src/frontend/` (`api_regex.rs`, `callgraph.rs`, `blocking.rs`, `mir_to_cir.rs`) -> emit new or existing `CirTerminator` / `PrimitiveLocalTag` in `crates/pn-backend/src/ir/cir.rs`.
  2. Add resource modeling & template lowering in `crates/pn-backend/src/model/` (or implement a `PrimitiveModel`), registering `PlaceRoleKind` / `SemanticAction` in `crates/pn-backend/src/ir/net.rs`.
  3. Add unit tests in `crates/pn-backend/src/model` and an end-to-end crate under `bench/` + `tests/regression.rs`.
- **Adding a Detector / Rule Code**:
  1. Ensure needed `PlaceRoleKind` / `SemanticAction` / `ResourceKind` metadata exists in `pn_backend::ir` and is preserved by `VisibleSet` (`crates/pn-backend/src/engine/reduce.rs`).
  2. Implement the detector in `crates/pn-backend/src/check/detectors.rs` (`FindingKind` + `CheckMode` wiring).
  3. Register rule metadata in `crates/pn-backend/src/report/sarif.rs` (`sarif_rule_meta`) and trace formatting in `crates/pn-backend/src/report/refiner.rs` (`describe_action`).

---

## 7. Deeper Guides

- **Frontend (`src/`)**: [src/AGENTS.md](src/AGENTS.md)
- **Backend (`crates/`)**: [crates/AGENTS.md](crates/AGENTS.md)
- **Detailed Design & Soundness Docs**: [docs/README.md](docs/README.md) (especially [docs/false-positives-and-negatives.md](docs/false-positives-and-negatives.md))
