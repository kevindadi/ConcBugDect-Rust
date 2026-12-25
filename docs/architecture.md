# Architecture & Execution Pipeline

> Language: **English** | [简体中文](zh-CN/architecture.md)

ConcBugDect-Rust enforces a strict two-tier boundary: the compiler driver and MIR frontend (`src/`) encapsulate all `rustc_private` compiler internals, while the formal analysis workspace (`crates/`) consists of pure, compiler-independent Rust libraries operating solely on serialized Concurrency IR (`CirProgram` + `DiagnosticDb`) and compiled Petri nets (`CompiledNet`).

## 1. Two-Tier System Architecture

Standalone Mermaid source: [diagrams/architecture.mmd](diagrams/architecture.mmd)

```mermaid
flowchart LR
    subgraph DRIVER["rustc_private Driver & MIR Frontend (src/)"]
        CLI["cargo-pn / pn (RUSTC_WRAPPER)"]
        CB["PTACallbacks::after_analysis (src/callback.rs)"]
        CG["CallGraph & BlockingCollector (src/frontend/)"]
        CORO["CoroutineLayoutResolver & mir_to_cir"]
        PTA["AliasEngine & k-CFA PTA Solver (src/memory/)"]
        CLI --> CB
        CB --> CG
        CB --> PTA
        CG --> CORO
        PTA --> CORO
    end

    subgraph BACKEND["Compiler-Independent Analysis Workspace (crates/)"]
        IR["pn-ir: CirProgram, PointsToIndex, DiagnosticDb, CompiledNet"]
        MODEL["pn-model: AliasUnifier + 7 PrimitiveModel Plugins"]
        ENGINE["pn-engine: PropertyPreservingReducer, CompactMarking, StaticPor, BFS/Parallel Explorer, CsrStateGraph"]
        CHECK["pn-check: Farkas p_semiflows, microlp StateEquationPruner, EvalContext, CTL/SE-LTL/ptLTL, Trace Automata, PN001-PN050"]
        REPORT["pn-report: Foata refiner, ariadne report.txt, offline report.html, SARIF 2.1.0, 1-hop slice.dot, report.json"]
        IR --> MODEL --> ENGINE --> CHECK --> REPORT
    end

    CORO -->|"extract_mir_cir()"| IR
    PTA -->|"export_points_to_index()"| IR
```

### 1.1 Compiler Driver & MIR Frontend (`src/`)

| Module Path | Key Symbols | Responsibility |
| --- | --- | --- |
| `src/bin/pn.rs`, `src/lib.rs` | `run()` | `RUSTC_WRAPPER` entry point; injects `--sysroot` and `-Zalways-encode-mir`, parses `PN_FLAGS`, invokes `rustc_driver` |
| `src/bin/cargo-pn.rs` | `in_cargo_pta()` | `cargo pn` subcommand wrapper; sets `RUSTC_WRAPPER=pn`, configures platform sysroot library paths, normalizes `--pn-analysis-dir` |
| `src/callback.rs` | `PTACallbacks` | Compiler callback orchestrator; enforces `OptLevel::No` / `DebugInfo::None` and drives the full frontend-to-report pipeline |
| `src/options.rs` | `Options`, `DetectorKind`, `StopAfter` | Parses CLI flags (`-m`, `--spec`, `--por`, `--timer-order`, `--cegar-iters`, `--no-cegar`, `--no-summaries`, `--symbolic-check`, `--viz-*`, `--stop-after`, etc.) |
| `src/config.rs` | `PnConfig`, `CycleRetentionPolicy`, `AliasUnknownPolicy` | Deserializes `pn.toml` and manages state limits, cycle retention, k-CFA depth, CEGAR/summary/symbolic toggles, and concurrency API regexes |
| `src/frontend/` | `CallGraph`, `CoroutineLayoutResolver`, `BlockingCollector`, `extract_mir_cir()` | Builds monomorphized call graph, maps coroutine state layouts, tracks sync/async primitives, and lowers MIR to `CirProgram` |
| `src/memory/` | `AliasEngine`, `PtaAliasAnalysis`, `PointerAnalysis` | Whole-program field-sensitive k-CFA Andersen pointer analysis & summary-resource tagging, exporting `PointsToIndex` |
| `src/util/` | `write_mir_dot()`, `MemoryWatcher` | MIR DOT graph dumper and process RSS memory watcher |

### 1.2 Compiler-Independent Analysis Workspace (`crates/`)

| Crate | Key Symbols | Responsibility |
| --- | --- | --- |
| `crates/pn-ir` | `CirProgram`, `PointsToIndex`, `DiagnosticDb`, `CompiledNet`, `NetBuilder` | Compiler-independent Concurrency IR, source-anchor/warning database, and multi-arc P/T Petri net representation |
| `crates/pn-model` | `unify_alias_keys()`, `FuncSummaryTable`, `screen_library_candidates()`, `PrimitiveModel`, `ModelRegistry`, `compile_cir_to_net()` | `ena` union-find + `RoaringBitmap` unification (with `find_bridge_keys`), bottom-up `Pure`/`OpaqueWrapper`/`InlineLeaf`/`InlineGraph` helper summaries, two-stage `lib_audit` & `#[test]` slicing, and priority-ordered lowering via 7 plugins |
| `crates/pn-engine` | `CompactMarking`, `PropertyPreservingReducer`, `StaticPor`, `PorMode`, `explore()`, `CsrStateGraph` | Bit-packed markings, sound 3-pass net reduction (`cir_trace_tags` & `spec` preservation), `PorMode` C0–C4/C3-cycle POR, sequential/parallel exploration, dual CSR state graph |
| `crates/pn-check` | `p_semiflows()`, `StateEquationPruner`, `analyze_deadlock_structurally()`, `find_spurious_predicates()`, `run_checks()` | Farkas `i128` P-semiflows, LP pruning, Siphon/Trap structural deadlock prover on `N*`, lazy CEGAR conflict detection, CTL/SE-LTL/ptLTL/DFAs, and `PN001`–`PN050` |
| `crates/pn-report` | `refine_finding_trace()`, `emit_all_outputs()` | Foata min-context-switch trace refinement, Wait-For cycles, `ariadne` text snippets, strictly offline `report.html`, SARIF 2.1.0, and 1-hop DOT slices |

---

## 2. End-to-End `PTACallbacks::analyze_with_pta` Dataflow

Standalone Mermaid source: [diagrams/pipeline-dataflow.mmd](diagrams/pipeline-dataflow.mmd)

```mermaid
flowchart TD
    START["cargo pn / RUSTC_WRAPPER=pn (OptLevel::No, -Zalways-encode-mir)"]
    MONO["tcx.collect_and_partition_mono_items() -> MonoItem::Fn"]
    CG["CallGraph::analyze(instances, KeyApiRegex)"]
    VIZ_MIR["Dump mir/*.dot (--viz-mir) & callgraph.dot (--viz-callgraph)"]
    STOP_CG{"--stop-after mir | callgraph?"}

    PTA1["AliasEngine::new() -> PtaAliasAnalysis::with_k(pta_k)"]
    IND["CallGraph::collect_indirect_callees_via_pta()"]
    PTA2{"Discovered indirect callees?"}
    REBUILD["resolve_indirect_callees_via_pta() + Rebuild AliasEngine"]

    CIR["extract_mir_cir() -> (CirProgram, DiagnosticDb)"]
    VIZ_CIR["Dump cir.txt (--viz-cir) & points_to_report.txt (--viz-pointsto)"]
    STOP_PTA{"--stop-after pointsto or -m pointsto?"}

    SPECS["Parse --spec, pn.toml [specs], #[pn::spec]"]
    COMPILE["pn_model::compile_cir_to_net(&cir, &mut db, &registry, &lower_opts)"]
    VIZ_RAW["Dump petrinet_raw.dot (--viz-petrinet)"]
    REDUCE{"reduce_net enabled?"}
    REDUCER["PropertyPreservingReducer::reduce(&raw_net, &VisibleSet)"]
    STOP_PN{"--stop-after petrinet?"}

    EXPLORE["pn_engine::explore(&net, &ExploreConfig) -> CsrStateGraph"]
    TRUNC{"csr_graph.truncated?"}
    WARN_TRUNC["db.push_warning(StateSpaceTruncated)"]
    STOP_SG{"--stop-after stategraph?"}

    CHECKS["pn_check::run_checks(&net, &db, &csr_graph, &check_cfg)"]
    SUMMARY["write_summary() -> summary.json"]
    REPORT["pn_report::emit_all_outputs() -> report.txt / report.html / report.sarif / slice.dot / report.json"]

    START --> MONO --> CG --> VIZ_MIR --> STOP_CG
    STOP_CG -->|"Yes"| END_EARLY["Stop Early"]
    STOP_CG -->|"No"| PTA1 --> IND --> PTA2
    PTA2 -->|"Yes (1 round)"| REBUILD --> CIR
    PTA2 -->|"No"| CIR
    CIR --> VIZ_CIR --> STOP_PTA
    STOP_PTA -->|"Yes"| END_EARLY
    STOP_PTA -->|"No"| SPECS --> COMPILE --> VIZ_RAW --> REDUCE
    REDUCE -->|"Yes"| REDUCER --> STOP_PN
    REDUCE -->|"No"| STOP_PN
    STOP_PN -->|"Yes"| END_EARLY
    STOP_PN -->|"No"| EXPLORE --> TRUNC
    TRUNC -->|"Yes"| WARN_TRUNC --> STOP_SG
    TRUNC -->|"No"| STOP_SG
    STOP_SG -->|"Yes"| SUMMARY --> END_EARLY
    STOP_SG -->|"No"| CHECKS --> SUMMARY --> REPORT
```

Key pipeline details:
1. **Build-Script & Non-Target Filtering**: `PTACallbacks::after_analysis` returns `Compilation::Continue` immediately whenever `output_directory` contains `"/build/"` (skipping Cargo `build.rs` scripts), when `no_codegen` is active, or when the current invocation does not match `options.targets_invocation(...)`.
2. **Forced Compiler Options**: `PTACallbacks::config` sets `OptLevel::No` and `DebugInfo::None` so MIR preserves full local scopes, temporary bindings, and basic-block structure (note that `OptLevel::No` also emits `TerminatorKind::Assert` on arithmetic and bounds checks; see [False Positives & Negatives](false-positives-and-negatives.md)).
3. **Cross-Crate Scope, Polymorphic Libs & One-Round Indirect-Call Expansion**: `CallGraph::analyze_with_mode` applies `CrateExpansionPolicy` (`--expand-scope workspace` by default) and supplements standalone library crates with uninstantiated polymorphic generic MIR via `tcx.mir_keys(())` (unless `--no-polymorphic-lib`). After solving initial PTA, `CallGraph::collect_indirect_callees_via_pta` resolves `FnPtr` and `Fn`/`FnMut`/`FnOnce` targets; if any new callees are found, `AliasEngine` is dropped, `CallGraph` is expanded once, and `AliasEngine` is rebuilt from scratch before `extract_mir_cir_with_options`.
4. **POR Gating, Library/Test Slicing & Lazy CEGAR Loop**: Whenever `--por` is disabled or `DataRace` / `All` is active (`needs_shared_mem_for_race`), `src/callback.rs` forces `PorMode::Off`; otherwise it chooses `PorMode::Branching` (`CTL` specs or `Deadlock` / `Starvation` / `Async` / `Check`) or `PorMode::Liveness` (remaining modes). For `#[test]` crates (`discover_test_entry_defs`) or standalone libraries (`should_run_lib_audit`), `PTACallbacks` dispatches to `run_targets_audit_pipeline`, screening candidates via `screen_test_candidates` / `screen_library_candidates` and verifying each `RayonJoin` slice independently. When `cegar_max_iters > 0`, `PTACallbacks` restores `DiagnosticDb::checkpoint()` across iterations and activates lazy enum/negated/coroutine predicates identified by `find_spurious_predicates`.

---

## 3. Configuration & Confidence Reporting

### 3.1 `PnConfig` & `pn.toml`

`Options::parse_from_args` auto-loads `./pn.toml` from CWD unless `--config <FILE>` is specified. Key fields in `src/config.rs`:
- `state_limit`: defaults to `Some(50_000)` (`--state-limit 0` sets `None`).
- `entry_reachable` (default `true`, disabled by `--full`) and `translate_concurrent_roots` (default `true`, disabled by `--no-concurrent-roots`).
- `cycle_retention_policy`: `break_all`, `resource_touching` (default), or `keep_all` (if `break_cfg_cycles = false` is set with the default policy, `effective_cycle_policy()` resolves to `KeepAll`).
- `reduce_net` (default `true`, `--no-reduce`), `por_enabled` (default `false`, `--por`), `state_eq_prune` (default `true`, `--no-state-eq-prune`), `threads` (default `1`, `--threads <N>`), `timer_ordering` (default `false`, `--timer-order`).
- `cegar_max_iters` (default `4`, `--cegar-iters <N>` / `--no-cegar`), `enable_modular_summaries` (default `true`, `--no-summaries`), `enable_symbolic_check` (default `false`, `--symbolic-check`).
- `pta_k` (default `1`, `--pta-k <N>`) and `alias_unknown_policy` (default `conservative`, `--alias-unknown-policy`, honored by `PointsToIndex::may_alias` and `unify_alias_keys_tracked`).
- `expand_scope` (`workspace` default or `local`, `--expand-scope`) and `expand_crates` (`--expand-crates`), governing cross-crate MIR expansion alongside `-l`/`-b`.
- `lib_audit` (`auto` default, `always`, or `never`; `--lib-audit` / `--no-lib-audit`), `lib_audit_max_targets` (default `64`, `--lib-audit-max-targets`), and `enable_polymorphic_lib` (default `true`, `--no-polymorphic-lib`).
- `specs`: `BTreeMap<String, String>` of named temporal specifications merged with CLI `--spec` and source-level `#[pn::spec("...")]` attributes.

### 3.2 `DiagnosticDb` & `ConfidenceLevel`

`DiagnosticDb` (`crates/pn-ir/src/db.rs`) interns source files, `SourceAnchor`s, `ResourceDecl`s, `ExecUnitDecl`s, and deduplicated `ApproximationWarning`s (`crates/pn-ir/src/warning.rs` defines 6 variants: `StateSpaceTruncated`, `DegradedSelectMacro`, `UnknownAliasConservative`, `OpaqueCalleeSkipped`, `UnresolvedJoinTarget`, and `CleanupPathSimplified`, all actively emitted). `DiagnosticDb::confidence()` returns `ConfidenceLevel::Medium` if `StateSpaceTruncated` or `DegradedSelectMacro` is recorded or `warnings.len() > 4`, and `ConfidenceLevel::High` otherwise.

---

## 4. Output Artifacts

Artifacts are written under `<pn-analysis-dir>/<crate_name>/` (default `./tmp/<crate_name>/`):

| File | Trigger | Description |
| --- | --- | --- |
| `report.txt` | `--format text` (default) | Primary report with `ariadne` multi-span source snippets, Wait-For cycles, Foata swimlanes, spec notes, and approximation warnings |
| `report.html` | `--format html` (default) | Strictly offline self-contained HTML report (embedded JSON, inline SVG net slice, step debugger, ±8-line source preview, zero `http://`/`https://` URLs) |
| `report.sarif` | `--format sarif` (default) | SARIF 2.1.0 output registering `PN001`–`PN050` with `codeFlows.threadFlows` |
| `report.json` | `--format json` | Machine-readable JSON containing `findings` and `refined_traces` |
| `summary.json` | Completed run or `--stop-after stategraph` | Net sizes, graph metrics, phase timings, `p_invariants`, `lp_pruned`, `cegar_iterations`, `cegar_refined_predicates`, `symbolic_deadlock`, `confidence`, and artifact manifest |
| `incident_<k>_slice.dot` | Default (`emit_slice_dots`) | 1-hop counterexample Petri net DOT slice per finding with `[#step]` badges |
| `deadlock_report.txt` / `datarace_report.txt` / `async_report.txt` / `starvation_report.txt` / `order_report.txt` / `atomicity_report.txt` / `spec_report.txt` | `--format text` matching mode label | Legacy-compatible per-mode text files (`atomicity_report.txt` emits only when mode label contains `atomic`; `spec_report.txt` only when it contains `check`) |
| `mir/*.dot`, `callgraph.dot`, `points_to_report.txt`, `cir.txt`, `petrinet*.dot`, `stategraph.dot` | Corresponding `--viz-*` flags | Intermediate stage visualizations and debug dumps (`petrinet_reduce_{1_loop,2_sequence,3_intermediate}.dot` emitted when reduction & `--viz-petrinet` are both enabled) |
