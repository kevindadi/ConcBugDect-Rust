# crates/AGENTS.md — Compiler-Independent Petri Net Backend

The six crates under `crates/` have **zero dependency on `rustc_private`**. They compile on standard Rust (2024 edition) and can be tested quickly without setting sysroot library paths:

```bash
cargo test -p pn-ir -p pn-model -p pn-engine -p pn-check -p pn-report -p pn-unipn
```

---

## 1. Crate Map & Data Flow

```text
CirProgram + DiagnosticDb (pn-ir)
  ──▶ compile_cir_to_net (pn-model) ──▶ CompiledNet (pn-ir)
  ──▶ PropertyPreservingReducer + explore (pn-engine) ──▶ CsrStateGraph (pn-engine)
  ──▶ run_checks (pn-check) ──▶ CheckReport (pn-check)
  ──▶ refine_finding_trace + emit_all_outputs (pn-report)
```

| Crate | Key Modules & Entry Points | Core Contracts |
| --- | --- | --- |
| `pn-ir` | `cir.rs` (`CirProgram`, `CirFunc`, `CirTerminator`, `AliasKey`, `AliasPath`, `AliasProj`, `PointsToIndex`), `db.rs` (`DiagnosticDb`, `ResourceDecl`), `net.rs` (`CompiledNet`, `NetBuilder`, `PlaceRoleKind`, `NetArcKind` [6 variants], `SemanticAction`), `unipn_labels.rs` (`PlaceLabel`, `TransLabel`, `TypedUnipnModel`, `CompiledNet::{to_typed_unipn, from_typed_unipn}`), `warning.rs` | `AliasKey` carries inline `Copy` `AliasPath` (`Field`/`ConstIndex`/`Index`/`Deref`/`CoroutineSlot`/`Truncated`, cap 16) + optional SSA `site_bb`. `PlaceRoleKind::is_resource()` & `is_terminal()` (`FuncEnd` only) determine what `is_deadlock_marking` considers stuck. `PlaceLabel`/`TransLabel` implement `unipn::NodeLabel` so typed net metadata merges directly into `UniversalModel<PlaceLabel, TransLabel>`. |
| `pn-model` | `alias_unifier.rs` (`resolve_alloc_resources`, `AllocResourcePlan`, `InvertedAliasLookup`), `summary.rs` (`FuncSummaryTable`), `plugin.rs` (`ModelRegistry::with_builtins()`, `compile_cir_to_net`), 7 primitive plugins | Evaluates `FuncSummary::{Pure, OpaqueWrapper, InlineLeaf, InlineGraph}` first (unless `--no-summaries`) to avoid `FuncStart(1)` contention on pure/leaf/acyclic helpers, filters out any `is_cleanup`/`Unwind`/`Panic` blocks cleanly, allocates canonical resources directly per non-transitive PTA `AllocId` (with twin collapsing and inclusion-maximal Sperner owner-set subsumption, routing multi-target keys through `multi_guard_held`/`multi_permit_held`), then runs 7 plugins in fixed priority order and lowers `CirTraceTag`s onto active/lazy predicate transitions. |
| `pn-engine` | `marking.rs` (`CompactMarking`, `CompactMarkingView`, `CompactMarkingViewMut` impl `unipn::CountMarkingView`/`CountMarkingMut`), `reduce.rs` (`VisibleSet`, `PropertyPreservingReducer` impl `unipn::NetReducer`/`ModelReducer`), `por.rs` (`StaticPor` impl `unipn::IndependenceRelation`, `PorMode`), `explore.rs` (`CompiledNetSystem` impl `unipn::ObservableTransitionSystem`, `PnEngineExplorer` impl `unipn::StateExplorer` + `explore_with_stop`), `csr_graph.rs` (`CsrStateGraph` impl `unipn::StateGraph` with `truncated_states` + `BidirStateGraph`) | `OneSafe` vs `Multi` counts; zero-copy `CountMarkingView`/`CountMarkingMut`; two-phase atomic firing (`Input -> capture/zero Broadcast -> Reset -> Output -> deliver Broadcast`) matches UniPN's canonical LPN semantics exactly; `CapacityClampEvent` observation; reduction tracks `place_map`/`trans_map`, skips unsupported profiles in `ModelReducer`, and preserves `Reset`/`BroadcastTo`, sole self-loops, `cir_trace_tags`, Data-guarded transitions, and `spec_places`/`spec_trans`; `PorMode::{Safety, Liveness, Branching}` enforces C0–C4 and strong C3 cycle proviso. |
| `pn-check` | `algebraic.rs`, `symbolic.rs` (`analyze_deadlock_structurally`), `cegar.rs` (`find_spurious_predicates`), `eval_ctx.rs`, `ctl.rs`, `ltl.rs`, `ptltl.rs`, `unipn_traits.rs` (`EvalContext` impl `AtomEvaluator`/`ActionAtomEvaluator`, `PnCtlChecker`, `PnLtlChecker` with `FairnessExpr`/`check_ltl_steps`, `PnPastLtlChecker` impl `PastLtlChecker`, `MicroLpSolver` impl `LinearSolver`, `SiphonTrapProver` impl `StructuralProver`), `trace_automata.rs`, `dsl.rs`, `detectors.rs` | `StateEquationPruner` and `MicroLpSolver` via `microlp`; structural Siphon/Trap deadlock prover on `N*` wrapped by `SiphonTrapProver`; `collect_spec_observables` preserves `--spec` targets; `PN001`–`PN050` detectors with explicit `VerificationBasis` (`PetriNetModelCheck` vs `StaticPatternLint` vs `HeuristicPatternCheck`); pluggable Fair-CTL, State-Event Fair-LTL, and bit-packed past-time LTL over any UniPN `StateGraph`/`BidirStateGraph`. |
| `pn-report` | `refiner.rs` (`refine_finding_trace`, `commute_for_min_switches`), `terminal.rs`, `html.rs`, `sarif.rs`, `slice_dot.rs` | `report.html` must have **zero** `http://`/`https://` URLs. Reports disclose per-finding `VerificationBasis` and split `formal_findings_count` vs `static_lint_findings_count`. `crates/pn-report/tests/snapshots.rs` uses `insta` snapshot tests. |
| `pn-unipn` | `convert.rs` (`compiled_net_to_typed_unipn`, `compiled_net_to_unipn`, `UnipnProfileMode::{Lpn, Data}`), `export.rs` (`UnipnExportFormat::{Json, Pnml, Tina, Lola}`, `export_typed_json`, `export_typed_model_format`, `write_unipn_exports`), `backend.rs` (`resolve_backend_witness`, `verify_typed_with_builtin_lpn`, `verify_typed_with_builtin_data`, `verify_with_builtin_lpn`, `verify_with_builtin_data`) | Discrete-only UniPN v0.4 adapter pinned to `049aaa5` (`default-features = false, features = ["json"]`). Strictly limited to `Lpn` (`Pt \| Labeled \| ExtendedArcs`) and optional `Data` profiles (no timed/stochastic/colored/multi-instance/parametric profiles). Builds `TypedUnipnModel` directly (lossless `JsonCodec::{export_typed, import_typed}` and zero-copy `PnBackend::verify_labeled` for both LPN and Data backends) and exports cross-tool formats via `ExternalCodec::export_labeled` with explicit `DegradationReport` and bidirectional `IdMap` witness resolution. |

---

## 2. Critical Invariants When Editing `crates/`

1. **Strict MIR-Faithful Net Topology (NO Multi-Instance Modeling)**: Every MIR function/closure MUST map to a single static subnet in `CompiledNet`. Never clone, duplicate, or statically unfold MIR functions into multiple static net instances inside `pn-model`; if multi-instance execution is ever supported, instance identity may ONLY live dynamically in tokens during simulation/execution, never in static net topology.
2. **Preserve Observability & `cir_trace_tags` in `pn-ir` & `pn-engine`**: `VisibleSet::from_net` (`crates/pn-engine/src/reduce.rs`) protects `is_resource()`, `is_terminal()`, `FuncStart`, `ContendWait`, `ParkWait`, `initial > 0`, special arc adjacency, `!NoopControl` transitions, plus CLI/TOML `spec_places` and `spec_trans` from `collect_spec_observables`. `fuse_linear_sequences` preserves `cir_trace_tags` and skips fusing past `Reset`/`BroadcastTo` precursors.
3. **Capacity Semantics & `StateEquationPruner`**: Output arcs clamp/saturate silently at `capacity` (`explore.rs`). `StateEquationPruner` (`algebraic.rs`) models bounded capacity via `drain >= 0` slack and skips the entire net (`SkippedNonConservative`) if `Reset` or `BroadcastTo` arcs exist. Keep this invariant intact when adding algebraic checks.
4. **Summary Resources (`is_summary_resource`)**: Mutexes tagged `is_summary_resource = true` get `capacity = 2` in `pn-model` and skip `DoubleLock` checks in `eval_ctx.rs`.
5. **Failing-Fast & Snapshot Tests**: When modifying `crates/pn-report/src/terminal.rs` or `refiner.rs`, check `crates/pn-report/tests/snapshots.rs` (`insta`).
6. **Known Backend Limitations**: Refer to [`../docs/false-positives-and-negatives.md`](../docs/false-positives-and-negatives.md) for remaining documented gaps (e.g., `unwind`/`panic`/`cleanup` paths intentionally filtered out during lowering, `StateEquationPruner` falling back when `Reset`/`BroadcastTo` arcs exist, and `PN041` ignoring `SendError` handling on the return value).

---

## 3. References

- Modeling templates & hardcoded capacities: [`../docs/petri-net-modeling.md`](../docs/petri-net-modeling.md)
- Verification engines, `--spec` DSL & rules `PN001`–`PN050`: [`../docs/verification-and-reporting.md`](../docs/verification-and-reporting.md)
- Full FP/FN catalog: [`../docs/false-positives-and-negatives.md`](../docs/false-positives-and-negatives.md)
