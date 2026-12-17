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
| `pn-ir` | `cir.rs` (`CirProgram`, `CirTerminator` [34 variants]), `db.rs` (`DiagnosticDb`, `ResourceDecl`), `net.rs` (`CompiledNet`, `NetBuilder`, `PlaceRoleKind` [20 variants], `NetArcKind` [6 variants], `SemanticAction` [29 variants]), `warning.rs` | `PlaceRoleKind::is_resource()` & `is_terminal()` determine what `is_deadlock_marking` considers stuck. `NetBuilder::add_arc` merges parallel `Input`/`Output` arcs only. |
| `pn-model` | `alias_unifier.rs` (`unify_alias_keys`, `InvertedAliasLookup`), `plugin.rs` (`ModelRegistry::with_builtins()`, `compile_cir_to_net`), `sync_locks.rs`, `tokio_async.rs`, `condvar_sync.rs`, `channels.rs`, `atomics.rs`, `shared_mem.rs`, `tasks.rs` | 7 plugins run in fixed priority order; `lower_default_terminator` handles fallback control flow, multi-target `Call` fanout, `DropGlueCall`, and `Switch` guards. |
| `pn-engine` | `marking.rs` (`CompactMarking`), `reduce.rs` (`VisibleSet`, `PropertyPreservingReducer`), `por.rs` (`StaticPor`), `explore.rs` (`explore`), `csr_graph.rs` (`CsrStateGraph`) | `OneSafe` bitset (`capacity == Some(1) && initial <= 1`) vs `Multi` `u16` counts; weak/saturating output capacities (`is_enabled` never blocks on full output). |
| `pn-check` | `algebraic.rs` (`p_semiflows`, `StateEquationPruner`), `eval_ctx.rs`, `ctl.rs`, `ltl.rs`, `ptltl.rs`, `trace_automata.rs`, `dsl.rs`, `detectors.rs` (`run_checks`) | `StateEquationPruner` disables itself globally if any `Reset`/`BroadcastTo` arc exists. Detectors cover `PN001`–`PN050` (including `PN041` for send-after-close / closed-channel deadlock). |
| `pn-report` | `refiner.rs` (`refine_finding_trace`, `commute_for_min_switches`), `terminal.rs`, `html.rs`, `sarif.rs`, `slice_dot.rs` | `report.html` must have **zero** `http://`/`https://` URLs. `crates/pn-report/tests/snapshots.rs` uses `insta` snapshot tests. |

---

## 2. Critical Invariants When Editing `crates/`

1. **Preserve Observability in `pn-ir` & `pn-engine`**: `VisibleSet::from_net` (`crates/pn-engine/src/reduce.rs`) protects places by `PlaceRoleKind::is_resource()`, `is_terminal()`, `FuncStart`, `ContendWait`, `ParkWait`, `initial > 0`, and non-standard arc adjacency (`Read`/`Inhibitor`/`Reset`/`BroadcastTo`), and protects transitions by `SemanticAction::is_observable()` (everything except `NoopControl`). Whenever you add a new `PlaceRoleKind` or `SemanticAction`, verify its `is_resource()`/`is_terminal()`/`is_observable()` classification in `crates/pn-ir/src/net.rs` so the reducer doesn't fold it away.
2. **Capacity Semantics & `StateEquationPruner`**: Output arcs clamp/saturate silently at `capacity` (`explore.rs`). `StateEquationPruner` (`algebraic.rs`) models bounded capacity via `drain >= 0` slack and skips the entire net (`SkippedNonConservative`) if `Reset` or `BroadcastTo` arcs exist. Keep this invariant intact when adding algebraic checks.
3. **Summary Resources (`is_summary_resource`)**: Mutexes tagged `is_summary_resource = true` get `capacity = 2` in `pn-model` and skip `DoubleLock` checks in `eval_ctx.rs`.
4. **Failing-Fast & Snapshot Tests**: When modifying `crates/pn-report/src/terminal.rs` or `refiner.rs`, check `crates/pn-report/tests/snapshots.rs` (`insta`).
5. **Known Backend Limitations**: Refer to [`../docs/false-positives-and-negatives.md`](../docs/false-positives-and-negatives.md) for remaining documented gaps (e.g., `UnwindCompat` cleanup simplification when panic paths are excluded, `StateEquationPruner` falling back when `Reset`/`BroadcastTo` arcs exist, and `PN041` ignoring `SendError` handling on the return value).

---

## 3. References

- Modeling templates & hardcoded capacities: [`../docs/petri-net-modeling.md`](../docs/petri-net-modeling.md)
- Verification engines, `--spec` DSL & rules `PN001`–`PN050`: [`../docs/verification-and-reporting.md`](../docs/verification-and-reporting.md)
- Full FP/FN catalog: [`../docs/false-positives-and-negatives.md`](../docs/false-positives-and-negatives.md)
