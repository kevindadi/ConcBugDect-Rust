# ConcBugDect-Rust

ConcBugDect-Rust is a Petri-net-based static concurrency bug detector and temporal model checker for Rust. It runs as a `rustc_private` compiler driver, extracts a Concurrency Intermediate Representation (`MirCir`) from MIR, compiles concurrency primitives (sync locks, atomics, channels, condvars, tasks, and first-class **Tokio async** primitives) into an optimized Petri net, explores the reachable state graph, verifies structural invariants and temporal logic formulas, and produces rich multi-format diagnostics.

The root crate name is `conc_bug_detector`, exposing the `pn` driver binary and `cargo-pn` subcommand wrapper (`cargo pn`).

## Workspace & `src/` Architecture

ConcBugDect-Rust combines a modular 5-crate analysis backend under `crates/` with a lean `rustc_private` MIR frontend under `src/`:

### Workspace Crates (`crates/`)

| Crate | Role |
| ----- | ---- |
| [`crates/pn-ir`](crates/pn-ir/src/lib.rs) | `MirCir` intermediate representation, `AliasKey`, `PointsToIndex`, `DiagnosticDb` source anchors, `CompiledNet`, `NetBuilder`, DOT export |
| [`crates/pn-model`](crates/pn-model/src/lib.rs) | `ena` union-find + `RoaringBitmap` alias unification and extensible primitive modeling plugins (`std::sync`, `parking_lot`, `spin`, `rayon`, `std::sync::atomic`, `tokio::sync` / tasks / timers) |
| [`crates/pn-engine`](crates/pn-engine/src/lib.rs) | Bit-packed `CompactMarking`, property-preserving net reduction, static Ample/Sleep-set POR (`--por`), CSR reachability graph (`CsrStateGraph`), optional parallel exploration (`--threads <N>`) |
| [`crates/pn-check`](crates/pn-check/src/lib.rs) | Farkas `i128` P-semiflows, `microlp` state-equation pruning, `INV` / `CTL` / `Fair-CTL` / `State-Event LTL` / `ptLTL` / trace-automata detectors (`PN001`–`PN050`), and `--spec` temporal DSL parser |
| [`crates/pn-report`](crates/pn-report/src/lib.rs) | Foata minimum-context-switch trace refinement, `ariadne` multi-span terminal/text snippets, Wait-For cycles, 1-hop DOT counterexample slices, offline self-contained `report.html`, and SARIF 2.1.0 (`report.sarif`) |

### Driver & MIR Frontend (`src/`)

| Path | Role |
| ---- | ---- |
| [`src/bin/pn.rs`](src/bin/pn.rs) & [`src/bin/cargo-pn.rs`](src/bin/cargo-pn.rs) | `RUSTC_WRAPPER` compiler driver (`pn`) and `cargo pn` CLI subcommand |
| [`src/frontend/mir_to_cir.rs`](src/frontend/mir_to_cir.rs) | `rustc_private` MIR + pointer-analysis lowering into `MirCir` & `DiagnosticDb` |
| [`src/frontend/callgraph.rs`](src/frontend/callgraph.rs), [`coroutine_layout.rs`](src/frontend/coroutine_layout.rs), [`blocking.rs`](src/frontend/blocking.rs), [`api_regex.rs`](src/frontend/api_regex.rs), [`mir_utils.rs`](src/frontend/mir_utils.rs) | Monomorphized call graph, exact `tcx.coroutine_layout` state mapping, sync guard/condvar collection, concurrency API matching, MIR helpers |
| [`src/memory/`](src/memory/mod.rs) | Whole-program field-sensitive k-CFA pointer analysis (`pta/`) and `AliasEngine` |
| [`src/callback.rs`](src/callback.rs), [`config.rs`](src/config.rs), [`options.rs`](src/options.rs), [`lib.rs`](src/lib.rs) | End-to-end compiler callback pipeline, TOML configuration (`pn.toml`), CLI options |
| [`src/util/`](src/util/mod.rs) | MIR DOT export (`--viz-mir`), memory watcher, `rustc` formatting helpers |

## Supported Concurrency Primitives

- **Synchronous locks & barriers**: `std::sync::{Mutex, RwLock, Condvar, Barrier, Once, OnceLock}`, `parking_lot::{Mutex, RwLock}`, `spin::{Mutex, RwLock}`
- **Tokio async ecosystem**: `tokio::spawn`, `JoinHandle` / `Vec<JoinHandle>`, `tokio::join!`, `tokio::select!` (including mid-suspend branch cancellation and `CoroutineDrop` cleanup), `tokio::task::yield_now`, `tokio::time::{sleep, interval, timeout}` (with opt-in `--timer-order` deadline-epoch ordering), `tokio::sync::{Mutex, RwLock, Semaphore, Notify, mpsc, oneshot}`
- **Cross-domain & lock-free concurrency**: `std::thread::{spawn, scope}` + `tokio::spawn` shared-lock interaction, `rayon` parallel scopes, `std::sync::atomic::Atomic*`, raw pointers and `static mut`
- **Channels**: `std::sync::mpsc::{channel, sync_channel}` and Tokio `mpsc` / `oneshot`

## Detectors, Formula Engine & Bug Classes

Select built-in modes via `-m, --mode`: `deadlock` (default), `datarace`, `atomic`, `async`, `starvation`, `order`, `check`, `all`, or `pointsto`. You can also supply custom temporal specifications via `--spec "<FORMULA>"`.

| Code | Rule / Bug Pattern | Default Mode(s) |
| ---- | ------------------ | --------------- |
| `PN001` | `GlobalDeadlock` — no enabled transitions remain | `deadlock`, `all` |
| `PN002` | `CycleDeadlock` — non-empty wait-for resource cycle | `deadlock`, `all` |
| `PN003` | `PartialDeadlock` — non-terminating waiting execution units | `deadlock`, `all` |
| `PN004` | `DoubleLock` — non-reentrant re-acquisition by the same unit | `deadlock`, `all` |
| `PN005` | `LostWakeup` — wait condition unreachable due to missed notification (`Condvar` / `tokio::sync::Notify`) | `deadlock`, `async`, `all` |
| `PN006` | `Starvation` — Fair-CTL (`FAIR(scheduled(t)) => AG(...)`) starvation check | `starvation`, `all` |
| `PN010` | `DataRace` — co-enabled unprotected conflicting memory accesses | `datarace`, `all` |
| `PN020` | `AtomicityViolation` — parametric `AV1` / `AV2` / `AV3` & async `.await` interruption trace automata | `atomic`, `async`, `all` |
| `PN030` | `OrderViolation` — past-time LTL (`ptLTL` `Y`/`O`/`H`/`S`) protocol checks | `order`, `all` |
| `PN040` | `SyncLockAcrossAwait` — synchronous mutex/rwlock guard held across coroutine `.await` suspend | `async`, `all` |
| `PN041` | `ChannelClosedSendOrDeadlock` — blocked send / channel close liveness | `async`, `all` |
| `PN050` | `SpecViolation` — custom temporal specification (`--spec`) falsification | `check`, any mode with `--spec` |

### Temporal Specification DSL (`--spec`)

Supported prefixes and operators:
- State invariants: `--spec "INV: !deadlocked"`, `--spec "INV: holds(U0, R0) -> !holds(U1, R0)"`
- Branching-time CTL & Fair-CTL: `--spec "CTL: AG(EF(!deadlocked))"`, `--spec "FAIR(scheduled(T0)) => CTL: AG(trying(T0) -> AF(holds(T0, R0)))"`
- Linear-time LTL & Fairness: `--spec "LTL: G(F(completed))"`
- Past-time LTL (`ptLTL`): `--spec "INV: past(H(unlocked -> O(locked)))"`

## Requirements & Build

This repository uses `rustc_private`, pinned via [`rust-toolchain.toml`](rust-toolchain.toml) (`nightly-2026-11-30`, components `rustc-dev`, `rust-src`).

```bash
cargo build --bin pn --bin cargo-pn
# or install both binaries
cargo install --path .
```

> **Platform shared library paths**:
> - **Linux / macOS**: `export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib:$LD_LIBRARY_PATH"` (or `DYLD_LIBRARY_PATH` on macOS)
> - **Windows (PowerShell)**:
>   ```powershell
>   $sysroot = (rustc --print sysroot).Trim()
>   $env:PATH = "$sysroot\bin;$env:PATH"
>   ```

## Usage Examples

### Analyze a Cargo crate with `cargo pn`

```bash
cargo pn -m all -p my_crate --por --timer-order --format text,html,sarif
```

### Batch-detect crates with `detect.sh` / `detect.ps1`

Linux / macOS / Git-Bash ([`detect.sh`](detect.sh)):

```bash
./detect.sh bench/tokio-async -m all --pn-analysis-dir=tmp/tokio
./detect.sh bench/deadlock/intra -m check --spec 'INV: !deadlocked' --pn-analysis-dir=tmp/spec
```

Windows PowerShell ([`detect.ps1`](detect.ps1)):

```powershell
.\detect.ps1 bench\tokio-async -m all --pn-analysis-dir tmp\tokio
.\detect.ps1 bench\deadlock\intra -m check --spec "INV: !deadlocked" --pn-analysis-dir tmp\spec
```

### Run directly with `RUSTC_WRAPPER=pn`

```bash
RUSTC_WRAPPER=target/debug/pn \
PN_FLAGS="-p tokio-mutex-deadlock -m deadlock --pn-analysis-dir tmp/out" \
  cargo build --manifest-path bench/tokio-async/tokio-mutex-deadlock/Cargo.toml
```

## Key CLI Flags

| Flag | Meaning |
| ---- | ------- |
| `-m, --mode <MODE>` | `deadlock`, `datarace`, `atomic`, `async`, `starvation`, `order`, `check`, `all`, `pointsto` (comma-separated allowed) |
| `--spec <FORMULA>` | Temporal logic formula to verify (repeatable) |
| `--format <FMT>` | Output formats: `text`, `html`, `sarif`, `json` (default: `text,html,sarif`) |
| `-p, --pn-crate <NAME>` | Logical target crate / output directory name |
| `--pn-analysis-dir <PATH>` | Output root directory (avoid `/build/` in path when using Cargo wrapper) |
| `--por` | Enable static Ample/Sleep-set partial-order reduction |
| `--timer-order` | Enable explicit timer-epoch deadline ordering for `tokio::time::sleep` and `interval` |
| `--threads <N>` | Enable parallel lock-free state exploration across `N` worker threads |
| `--no-reduce` | Disable property-preserving Petri net reduction |
| `--no-state-eq-prune` | Disable `microlp` state-equation LP reachability pruning |
| `--state-limit <N>` | Max reachable states (`0` = unlimited) |
| `--viz-callgraph` / `--viz-petrinet` / `--viz-stategraph` / `--viz-mir` / `--viz-cir` | Emit intermediate graph/IR artifacts (`callgraph.dot`, `petrinet*.dot`, `stategraph.dot`, `mir/*.dot`, `cir.txt`) |
| `--stop-after <STAGE>` | Stop early after `mir`, `callgraph`, `pointsto`, `petrinet`, or `stategraph` |

## Output Artifacts

Under `<pn-analysis-dir>/<crate_name>/`:

| File | Description |
| ---- | ----------- |
| `report.txt` | Primary diagnostic report with `ariadne` multi-span source snippets, Wait-For graphs, and Foata swimlane traces |
| `report.html` | Strictly offline self-contained interactive HTML report (inline SVG timeline, counterexample stepper, no external CDN/URLs) |
| `report.sarif` | SARIF 2.1.0 report with `codeFlows.threadFlows` for IDE and GitHub Code Scanning integration |
| `incident_<k>_slice.dot` | 1-hop counterexample subnet DOT slice per finding |
| `summary.json` | Net metrics, state counts, P-invariants count, LP pruning count, timings, and finding summary |
| `deadlock_report.txt` / `datarace_report.txt` / `atomicity_report.txt` | Legacy-compatible report files (with `.json` summaries) |

## Benchmark Suites & Tests

Standalone benchmark crates live under [`bench/`](bench/):
- `bench/deadlock/` — synchronous, closure, coroutine `async`, and negative (no-deadlock) benchmarks
- `bench/data-race/` — unsafe raw-pointer data-race benchmarks
- `bench/atomic-violation/` — `AV1` / `AV2` / `AV3` atomicity violation benchmarks
- `bench/tokio-async/` — Tokio mutex AB-BA deadlock, ordered Tokio mutex safe baseline, `Notify` lost wakeup, bounded `mpsc` deadlock, sync lock held across `.await`, `tokio::select!` cancellation & branch deadlock, cross-domain `std::thread` + `tokio::spawn` shared locks, and `sleep` / `interval` `--timer-order` benchmarks

Run workspace unit tests and full end-to-end regression suite ([`tests/regression.rs`](tests/regression.rs)):

```bash
# Workspace libraries (no rustc_private runtime DLL needed)
cargo test -p pn-ir -p pn-model -p pn-engine -p pn-check -p pn-report

# Root library + end-to-end RUSTC_WRAPPER regression suite (with sysroot lib/bin on PATH)
cargo test --lib
cargo test --test regression -- --nocapture
```

## Documentation & License

Additional architecture notes live in [`docs/`](docs/). Licensed under MIT — see [LICENSE](LICENSE).
