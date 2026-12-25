# crates/AGENTS.md — Compiler-Independent Petri Net Backend

The five crates under `crates/` have **zero dependency on `rustc_private`**. They compile on standard Rust (2024 edition) and can be tested quickly without setting sysroot library paths:

```bash
cargo test -p pn-ir -p pn-model -p pn-engine -p pn-check -p pn-report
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
| `pn-ir` | `cir.rs` (`CirProgram`, `CirFunc` w/ `is_public` / `receiver_mutability` / `receiver_type` / `is_drop_impl` / `is_test_entry`, `CirTerminator`), `db.rs` (`DiagnosticDb`, `ResourceDecl`), `net.rs` (`CompiledNet`, `NetBuilder`, `PlaceRoleKind`, `NetArcKind` [6 variants], `SemanticAction`), `warning.rs` | `PlaceRoleKind::is_resource()` & `is_terminal()` determine what `is_deadlock_marking` considers stuck. `NetBuilder::add_arc` merges parallel `Input`/`Output` arcs only. |
| `pn-model` | `alias_unifier.rs` (`unify_alias_keys_tracked`, `find_bridge_keys`), `summary.rs` (`FuncSummaryTable`), `lib_audit.rs` (`screen_library_candidates`, `screen_test_candidates`, `build_audit_slice`), `plugin.rs` (`ModelRegistry::with_builtins()`, `compile_cir_to_net`), 7 primitive plugins | Evaluates `FuncSummary::{Pure, OpaqueWrapper, InlineLeaf, InlineGraph}` first (unless `--no-summaries`) to avoid `FuncStart(1)` contention on pure/leaf/acyclic helpers, excludes may-alias bridge keys from lock Union-Find (routing them through `multi_guard_held`), then runs 7 plugins in fixed priority order and lowers `CirTraceTag`s onto active/lazy predicate transitions. `lib_audit.rs` implements Two-Stage Library Audit screening (`SingleEntry`, `LockOrderPair`, `SharedResourcePair`), concurrent `#[test]` screening (`screen_test_candidates`, excluding `is_test_entry` from API pairs), and executable `RayonJoin` slicing (with self-concurrent `func_a == func_b` cloning). |
| `pn-engine` | `marking.rs` (`CompactMarking`), `reduce.rs` (`VisibleSet`, `PropertyPreservingReducer`), `por.rs` (`StaticPor`, `PorMode`), `explore.rs`, `csr_graph.rs` | `OneSafe` vs `Multi` counts; reduction preserves `Reset`/`BroadcastTo`, sole self-loops, `cir_trace_tags`, and `spec_places`/`spec_trans`; `PorMode::{Safety, Liveness, Branching}` enforces C0–C4 and strong C3 cycle proviso. |
| `pn-check` | `algebraic.rs`, `symbolic.rs` (`analyze_deadlock_structurally`), `cegar.rs` (`find_spurious_predicates`), `eval_ctx.rs`, `ctl.rs`, `ltl.rs`, `ptltl.rs`, `trace_automata.rs`, `dsl.rs`, `detectors.rs` | `StateEquationPruner` via `microlp`; structural Siphon/Trap deadlock prover on `N*`; `collect_spec_observables` preserves `--spec` targets; `PN001`–`PN050` detectors. |
| `pn-report` | `refiner.rs` (`refine_finding_trace`, `commute_for_min_switches`), `terminal.rs`, `html.rs` (`render_html_report_with_slices`), `sarif.rs`, `slice_dot.rs` | `report.html` must have **zero** `http://`/`https://` URLs. `emit_all_outputs_pre_refined` supports multi-slice library audit findings with per-finding `slice_nets` and pre-refined traces. `crates/pn-report/tests/snapshots.rs` uses `insta` snapshot tests. |

---

## 2. Critical Invariants When Editing `crates/`

1. **Strict MIR-Faithful Net Topology (NO Multi-Instance Modeling)**: Every MIR function/closure MUST map to a single static subnet in `CompiledNet`. Never clone, duplicate, or statically unfold MIR functions into multiple static net instances inside `pn-model`; if multi-instance execution is ever supported, instance identity may ONLY live dynamically in tokens during simulation/execution, never in static net topology.
2. **Preserve Observability & `cir_trace_tags` in `pn-ir` & `pn-engine`**: `VisibleSet::from_net` (`crates/pn-engine/src/reduce.rs`) protects `is_resource()`, `is_terminal()`, `FuncStart`, `ContendWait`, `ParkWait`, `initial > 0`, special arc adjacency, `!NoopControl` transitions, plus CLI/TOML `spec_places` and `spec_trans` from `collect_spec_observables`. `fuse_linear_sequences` preserves `cir_trace_tags` and skips fusing past `Reset`/`BroadcastTo` precursors.
3. **Capacity Semantics & `StateEquationPruner`**: Output arcs clamp/saturate silently at `capacity` (`explore.rs`). `StateEquationPruner` (`algebraic.rs`) models bounded capacity via `drain >= 0` slack and skips the entire net (`SkippedNonConservative`) if `Reset` or `BroadcastTo` arcs exist. Keep this invariant intact when adding algebraic checks.
4. **Summary Resources (`is_summary_resource`)**: Mutexes tagged `is_summary_resource = true` get `capacity = 2` in `pn-model` and skip `DoubleLock` checks in `eval_ctx.rs`.
5. **Failing-Fast & Snapshot Tests**: When modifying `crates/pn-report/src/terminal.rs` or `refiner.rs`, check `crates/pn-report/tests/snapshots.rs` (`insta`).
6. **Known Backend Limitations**: Refer to [`../docs/false-positives-and-negatives.md`](../docs/false-positives-and-negatives.md) for remaining documented gaps (e.g., `UnwindCompat` cleanup simplification when panic paths are excluded, `StateEquationPruner` falling back when `Reset`/`BroadcastTo` arcs exist, and `PN041` ignoring `SendError` handling on the return value).

---

## 3. References

- Modeling templates & hardcoded capacities: [`../docs/petri-net-modeling.md`](../docs/petri-net-modeling.md)
- Verification engines, `--spec` DSL & rules `PN001`–`PN050`: [`../docs/verification-and-reporting.md`](../docs/verification-and-reporting.md)
- Full FP/FN catalog: [`../docs/false-positives-and-negatives.md`](../docs/false-positives-and-negatives.md)
