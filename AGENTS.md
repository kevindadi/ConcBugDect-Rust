# AGENTS.md — ConcBugDect-Rust Guide for AI Agents

ConcBugDect-Rust is a Petri-net-based static concurrency bug detector and temporal model checker for Rust. It runs as a `rustc_private` compiler wrapper (`pn` / `cargo pn`), lowers Rust MIR and whole-program k-CFA pointer analysis into a compiler-independent Concurrency IR (`CirProgram` + `PointsToIndex`), compiles concurrency primitives into a bounded Place/Transition (P/T) Petri net (`CompiledNet`), explores the reachable state graph (`CsrStateGraph`), verifies structural/temporal/automata properties (`PN001`–`PN050`), and emits multi-format diagnostics.

---

## 1. Two-Tier Architecture & Isolation Boundary

The codebase is strictly split across two boundaries:

| Tier | Path | Compiler Dependency | Responsibilities |
| --- | --- | --- | --- |
| **Driver & MIR Frontend** | [`src/`](src/) | **Depends on `rustc_private`** (`nightly-2026-11-30`) | `RUSTC_WRAPPER` CLI (`pn`, `cargo-pn`), `PTACallbacks`, `CallGraph`, `CoroutineLayoutResolver`, `BlockingCollector`, `mir_to_cir`, k-CFA `pta/` |
| **Formal Analysis Backend** | [`crates/`](crates/) | **Pure Rust (NO `rustc_private`)** | `pn-ir` (IR & net topology), `pn-model` (alias unification & primitive plugins), `pn-engine` (reduction, POR, exploration), `pn-check` (LP pruning, CTL/LTL/ptLTL/DFAs, detectors), `pn-report` (Foata refinement, HTML/SARIF/text) |

**Architectural rule**: Never import `rustc_*` crates inside `crates/*`. All compiler-specific information must cross the boundary serialized inside `pn_ir::CirProgram` and `pn_ir::DiagnosticDb`.

---

## 2. Exact Codebase Terminology (Anti-Hallucination Reference)

Do not assume names from older notes or comments (`src/frontend/mod.rs` still mentions `MirCir` in a doc comment). Always use the actual Rust symbols in the current workspace:

| Concept | Actual Symbol & Location | Common Misconception / Trap |
| --- | --- | --- |
| Concurrency IR program | `pn_ir::CirProgram` (`crates/pn-ir/src/cir.rs`) | Not `MirCir` |
| IR function / stmt / resource | `CirFunc`, `CirStmtOp`, `ResourceDecl` (`crates/pn-ir/src/`) | Not `CirFunction`, `CirStatement`, `ResourceMeta` |
| Modeling plugin trait | `PrimitiveModel` (`crates/pn-model/src/plugin.rs`) | Not `ModelPlugin` |
| `PN041` rule | `FindingKind::ChannelClosedSendOrDeadlock` | Defined in `detectors.rs` & `sarif.rs`, **never emitted** anywhere |
| `PN042` / `PN043` / `PN044` | `CancelSafetyViolation`, `BlockingInAsync`, `ChannelShutdownHang` | **Implemented and tested** in `crates/pn-check` & `tests/regression.rs` |
| `RuntimeWorkerPool` | *(Does not exist)* | Referenced in roadmap prose, **not** implemented in `pn-ir` or `pn-model` |
| `NetArcKind::BroadcastTo` / `ChannelClosed` | Defined in `crates/pn-ir/src/net.rs` | Defined in `pn-ir`, **not wired** by `pn-model` yet |
| `AliasUnknownPolicy` | `src/config.rs` -> `LowerOptions::conservative_unknown_alias` | Parameter `_conservative_on_empty` is currently **ignored** in `alias_unifier.rs`; `PointsToIndex::may_alias` also returns `false` |
| Unwind / cleanup modeling | `UnwindCompat::unwind_enabled_compat` (`src/callback.rs`) | Currently hardcoded to `false`; `pn-model` ignores `unwind` arcs on calls/locks |

---

## 3. Build, Environment & Test Commands

Toolchain is pinned in [`rust-toolchain.toml`](rust-toolchain.toml) (`nightly-2026-11-30`, components `rustc-dev`, `rust-src`).

### Fast Backend Tests (No `rustc_private` Runtime DLL Needed)
```bash
cargo test -p pn-ir -p pn-model -p pn-engine -p pn-check -p pn-report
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
cargo test --test regression -- --nocapture
```

### Batch Detection Scripts
- Linux/macOS/Git-Bash: `./detect.sh bench/tokio-async -m all --pn-analysis-dir=tmp/tokio`
- Windows PowerShell: `.\detect.ps1 bench\tokio-async -m all --pn-analysis-dir tmp\tokio`

---

## 4. Critical Repository Invariants & Pitfalls

1. **Roadmap Probe Automation**: [`docs/roadmap-pt-soundness.md`](docs/roadmap-pt-soundness.md) and [`docs/roadmap-sound-refinement-and-detectors.md`](docs/roadmap-sound-refinement-and-detectors.md) contain `<!-- probe: ... -->` comments evaluated by [`scripts/sync_roadmap_checklist.py`](scripts/sync_roadmap_checklist.py) and `.github/workflows/roadmap-auto-check.yml`. Never rename probed symbols/tests or alter probe comments without running `python scripts/sync_roadmap_checklist.py`.
2. **`/build/` Path Exclusion**: `PTACallbacks::after_analysis` (`src/callback.rs`) skips any invocation where `output_directory` contains `"/build/"` (intended to skip Cargo build scripts). Never pass a `--pn-analysis-dir` path containing `/build/`.
3. **Offline HTML Invariant**: `tests/regression.rs` asserts that `report.html` contains **no** `http://` or `https://` URLs anywhere. Keep `crates/pn-report/src/html.rs` 100% self-contained.
4. **Root `pn.toml` Auto-Loading Caveat**: `Options::parse_from_args` auto-loads `./pn.toml` from CWD if `--config` is not passed. The checked-in [`pn.toml`](pn.toml) has `'r...'` literal prefixes on 11 regexes (lines 32–60) which fail to match standard library paths when loaded from repo root; `tests/regression.rs` passes or avoid loading it when analyzing external directories unless `--config` is set.
5. **Debug Taps**: Use `--stop-after <mir|callgraph|pointsto|petrinet|stategraph>` paired with `--viz-mir`, `--viz-callgraph`, `--viz-pointsto`, `--viz-cir`, `--viz-petrinet`, and `--viz-stategraph` to isolate bugs to a single stage.
6. **Git Workflow**: Commit each logical change atomically as you work on a feature branch, then merge into `main` and push when the task completes.
7. **Repository Language Convention**: All repository files (source code, comments, canonical `README.md` and `docs/*.md`, `AGENTS.md`, commit messages) MUST be written in English. Optional Simplified Chinese translations live exclusively under `README.zh-CN.md` and `docs/zh-CN/`.

---

## 5. Common Development Playbooks

- **Adding a Concurrency Primitive**:
  1. Add detection / MIR lowering in `src/frontend/` (`api_regex.rs`, `callgraph.rs`, `blocking.rs`, `mir_to_cir.rs`) -> emit new or existing `CirTerminator` / `PrimitiveLocalTag` in `crates/pn-ir/src/cir.rs`.
  2. Add resource modeling & template lowering in `crates/pn-model/src/` (or implement a `PrimitiveModel`), registering `PlaceRoleKind` / `SemanticAction` in `crates/pn-ir/src/net.rs`.
  3. Add unit tests in `crates/pn-model` and an end-to-end crate under `bench/` + `tests/regression.rs`.
- **Adding a Detector / Rule Code**:
  1. Ensure needed `PlaceRoleKind` / `SemanticAction` / `ResourceKind` metadata exists in `pn-ir` and is preserved by `VisibleSet` (`crates/pn-engine/src/reduce.rs`).
  2. Implement the detector in `crates/pn-check/src/detectors.rs` (`FindingKind` + `CheckMode` wiring).
  3. Register rule metadata in `crates/pn-report/src/sarif.rs` (`sarif_rule_meta`) and trace formatting in `crates/pn-report/src/refiner.rs` (`describe_action`).

---

## 6. Deeper Guides

- **Frontend (`src/`)**: [src/AGENTS.md](src/AGENTS.md)
- **Backend (`crates/`)**: [crates/AGENTS.md](crates/AGENTS.md)
- **Detailed Design & Soundness Docs**: [docs/README.md](docs/README.md) (especially [docs/false-positives-and-negatives.md](docs/false-positives-and-negatives.md))
