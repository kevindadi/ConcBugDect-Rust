# Track D Roadmap: Unified Reporting Provenance, CI Gate, Interactive Offline HTML & Test Governance (`E10`–`E11`)

> **Status**: Proposal / RFC for feasibility review (no Rust code implementation in this PR)  
> **Scope**: `crates/pn-report/`, `tests/`, `src/bin/cargo-pn.rs`  
> **Non-Scope**: Does **not** address or supersede open bug-fix issues `#54`–`#55` (tracked independently).

---

## 1. Goals & Architectural Invariants

Track D unifies verification provenance across all four report formats (`text`, `html`, `sarif`, `json`), adds first-class CI failure gating and macro-callsite/token-level debugging in the offline HTML report, and modernizes the test and benchmark-telemetry harness so regressions are caught deterministically across Linux, macOS, and Windows.

Every proposal strictly preserves [`AGENTS.md`](../AGENTS.md) and [`crates/AGENTS.md`](../crates/AGENTS.md):

- **Strict Offline HTML Invariant (Non-Negotiable)**: `report.html` MUST remain 100% self-contained with **zero** `http://` or `https://` URLs anywhere in HTML, CSS, SVG, or embedded JS/JSON.
- **Zero Compiler Coupling**: Zero `rustc_*` imports inside `crates/pn-report`.
- **Snapshot & Backwards Compatibility**: Legacy report filenames (`deadlock_report.txt`, `datarace_report.txt`, etc.) and `insta` snapshot contracts remain clean and well-tested.

---

## 2. Capability Checklist

- [ ] **[E10]** Unified `ReportSummaryMeta` provenance across all 4 formats, `--fail-on-findings` / `--fail-on-formal-findings` CI gate in `cargo-pn`, `SourceAnchor::macro_callsite` rendering, and interactive offline `report.html` token stepper + directed SVG
- [ ] **[E11]** Exhaustive `FindingKind` completeness test, property-based `refine_finding_trace` invariant suite, decomposed offline-safe regression harness with universal SARIF/HTML/parity checks, and `summary.json` benchmark telemetry diffing

---

## 3. Detailed Technical Proposals

### E10. Unified 4-Format Provenance Contract, CI Failure Gate, Macro Callsites & Interactive Offline HTML

#### Problem Statement
1. **Fragmented provenance across output formats (`crates/pn-report/src/`)**: Exploration truncation (`truncated`), `ConfidenceLevel`, approximation warnings, `spec_vacuous_warnings`, `symbolic_deadlock`, and formal-vs-lint finding splits are exposed inconsistently across `summary.json`, `report.txt`, `report.html`, `report.sarif`, and `report.json`. In particular, CI SARIF consumers cannot distinguish a clean exhaustive proof from a truncated 0-bug run, nor match recurring findings across commits without `partialFingerprints`.
2. **No native CI exit-code gate (`src/bin/cargo-pn.rs`)**: Because `pn` runs as a `RUSTC_WRAPPER` (returning non-zero from `pn` aborts `cargo build` mid-crate), CI pipelines currently have to scrape `report.txt` or `summary.json` manually to fail PRs on detected concurrency bugs.
3. **Unused `SourceAnchor::macro_callsite`**: The frontend already records macro invocation sites (`tokio::select!`, `#[tokio::main]`, custom macros) on `SourceAnchor::macro_callsite`, yet terminal, HTML, and SARIF renderers only show the expanded span.
4. **Static HTML SVG & hidden stats (`crates/pn-report/src/html.rs`)**: The embedded Petri-net SVG draws edges without arrowheads or `NetArcKind` differentiation (`Inhibitor`/`Read`/`Reset`/`BroadcastTo`), does not highlight live token markings as the user steps through a counterexample trace, and omits already-computed `DATA.stats` fields (`pInvariantMutexProofs`, `tokenPumps`, `bsccCount`, `isReversible`, `lpPruned`).

#### Proposed Architecture
1. **Unified `ReportSummaryMeta` (`crates/pn-report/src/model.rs`)**:
   ```rust
   #[derive(Debug, Clone, Serialize, Deserialize)]
   pub struct ReportSummaryMeta {
       pub crate_name: String,
       pub modes_label: String,
       pub truncated: bool,
       pub explored_states: usize,
       pub explored_edges: usize,
       pub confidence: String,
       pub formal_findings_count: usize,
       pub static_lint_findings_count: usize,
       pub p_invariants_found: usize,
       pub t_invariants_found: usize,
       pub p_invariant_mutex_proofs: usize,
       pub token_pumps_found: usize,
       pub bscc_count: usize,
       pub is_reversible: bool,
       pub has_home_state: bool,
       pub lp_pruned_targets: usize,
       pub symbolic_deadlock: Option<String>,
       pub warnings: Vec<String>,
       pub spec_vacuous_warnings: Vec<String>,
   }
   ```
   - **`report.json`**: Embeds `summary: ReportSummaryMeta` alongside `findings` and `refined_traces`.
   - **`report.sarif`**: Populates SARIF 2.1.0 `runs[0].invocations[0]` (`executionSuccessful: true`, `toolExecutionNotifications` at `"warning"` level for truncation/approximation warnings and `"note"` for spec vacuity), deterministic `partialFingerprints` (`primaryLocationLineHash` / `(rule_id, file, line, resource)`), and run-level `properties`.
   - **`report.html` & `report.txt`**: Surface `ReportSummaryMeta` uniformly in the report header and stats strip.

2. **CI Failure Gate in `cargo-pn` (`src/bin/cargo-pn.rs`)**:
   - Add two opt-in CLI flags handled strictly by the outer `cargo-pn` driver (stripped before invoking `cargo build` so `rustc` compilation always completes normally):
     - `--fail-on-findings`: exits with status code `2` after `cargo build` completes if any analyzed crate's `summary.json` reports `findings_count > 0`.
     - `--fail-on-formal-findings`: exits with status code `2` only if `formal_findings_count > 0` (ignoring heuristic/static-lint-only findings like `PN043`).
   - Prints a concise English CI summary listing crates and counts before exiting.

3. **Macro Callsite Attribution**:
   - When `anchor.macro_callsite` is `Some(callsite_id)`:
     - `terminal.rs`: renders an auxiliary `ariadne` secondary label / note (`expanded from macro invocation here`).
     - `html.rs`: renders a clickable callsite badge jumping the snippet viewer between expansion site and user macro callsite.
     - `sarif.rs`: attaches a `relatedLocations` entry referencing the user-site `macro_callsite`.

4. **Interactive Offline `report.html` Token Stepper & Directed SVG**:
   - For each step in `DATA.incidents[*].steps`, serialize a compact map of marked slice places (`{ placeIdx: tokenCount }`) from `CsrStateGraph::state_tokens(step.to_state)`.
   - In inline JS/SVG (100% offline, zero external assets):
     - Define `<defs><marker>` arrowheads and distinct stroke/marker styles for `Input`/`Output` (solid arrow), `Read` (dashed open dot), `Inhibitor` (hollow circle head), `Reset` (double-bar slash), and `BroadcastTo` (purple double arrow).
     - Clicking/stepping through trace steps dynamically updates live token badges on places and highlights the currently fired transition and lasso loop boundary (`loopStartStep`).

#### Feasibility, Risks & Mitigations
- **Risk**: Serializing token counts for every step could bloat `report.html` on large nets.
  - *Mitigation*: Only serialize non-zero token counts for places inside the finding's **1-hop slice** (typically 5–30 places per finding), adding only a few hundred bytes per incident.

---

### E11. Completeness Tests, Refiner Property Suite, Modular Regression Harness & Benchmark Telemetry

#### Problem Statement
1. **Rule-registration drift risk**: Adding a new `FindingKind` currently requires manual updates across `sarif.rs`, `terminal.rs`, `refiner.rs`, and `detectors.rs` with no exhaustive test guarding parity across all 21 variants.
2. **Monolithic regression test (`tests/regression.rs`)**: ~40 crates run sequentially inside a single `#[test]` (`end_to_end_regression_suite`), hindering parallel execution, targeted failure triage, and uniform enforcement of SARIF/HTML/JSON/truncation invariants across every fixture.
3. **No property testing for Foata trace refinement or automated benchmark telemetry tracking**: Subtle graph-replay or commutation regressions can slip past single-fixture snapshots, and `summary.json` metrics across `bench/` are not automatically diffed across commits.

#### Proposed Architecture
1. **Exhaustive `FindingKind` Completeness Test (`crates/pn-report`)**:
   - Construct one representative sample of every `FindingKind` variant (guarded by an exhaustive `match` so adding a 22nd variant is a compile-time error until added to the test) and verify:
     - `sarif_rule_meta` returns a valid registered rule ID matching `kind.rule_id()`.
     - `matches_report_filter` routes the finding to at least one category report.
     - `render_finding_text`, `render_html_report`, `build_sarif`, and `refine_finding_trace` succeed without panicking.
2. **Property / Invariant Suite for `refine_finding_trace` (`crates/pn-report/tests/refiner_invariants.rs`)**:
   - Generate families of synthetic Petri nets (independent parallel tasks, AB-BA deadlocks, diamond interleavings, atomic races, lassos, self-loops, mixed visible/invisible transitions) and assert on every finding:
     1. Every refined step chain replays cleanly on `CsrStateGraph` (modulo elided `NoopControl` segments).
     2. `refined.context_switches <= raw_context_switches`.
     3. Edge-triggered final steps, final deadlock markings, and lasso loop heads are preserved.
     4. Out-of-bounds / malformed traces never panic.
3. **Decomposed Offline-Safe Regression Harness (`tests/regression.rs`)**:
   - Extract a shared `assert_universal_report_invariants(analysis_dir, opts)` helper checking:
     - Valid SARIF 2.1.0 JSON (`$schema`, every `result.ruleId` registered in `tool.driver.rules`, non-empty `locations` with RFC 3986 URIs free of raw backslashes/spaces, valid `invocations`).
     - Strictly offline `report.html` (zero `http://` or `https://`).
     - `!truncated` and `places > 0` on safe zero-bug fixtures.
     - 4-format (`text`, `html`, `sarif`, `json`) finding-count parity.
   - Split monolithic `end_to_end_regression_suite` into category-scoped `#[test]` functions (`regression_sync_deadlocks`, `regression_data_races`, `regression_atomicity`, `regression_tokio_async`, `regression_specs`, `regression_workspace_expansion`) with PID-isolated temp directories and pinned offline `Cargo.lock` fixtures.
4. **Benchmark Telemetry & Diffing Module (`crates/pn-report/src/telemetry.rs`)**:
   - Pure-Rust helper parsing a directory tree of `summary.json` files into `BenchmarkTelemetrySnapshot`, computing baseline-vs-candidate deltas (`places`, `transitions`, `state_classes`, `state_edges`, `lp_pruned`, `cegar_iterations`, `findings_count`, elapsed ms), and emitting a clean Markdown/JSON table for CI PR comments or local perf verification.

---

## 4. Planned File Touch Map (Upon Approval)

| Crate / Path | Role |
| --- | --- |
| `crates/pn-report/src/{model.rs, lib.rs, terminal.rs, html.rs, sarif.rs}` | `ReportSummaryMeta`, SARIF `invocations` + `partialFingerprints`, `macro_callsite` rendering, live offline HTML token stepper & directed SVG (E10) |
| `crates/pn-report/src/telemetry.rs` *(new)* | `summary.json` benchmark telemetry collector & diff renderer (E11) |
| `src/bin/cargo-pn.rs` | `--fail-on-findings` & `--fail-on-formal-findings` CI gate flags (E10) |
| `crates/pn-report/tests/refiner_invariants.rs` *(new)* | Property/invariant suite for `refine_finding_trace` + 21-variant completeness test (E11) |
| `tests/regression.rs` | Shared universal SARIF/HTML/JSON/truncation invariant helper & category-split offline test functions (E11) |

---

## 5. Verification & Acceptance Criteria (When Implemented)

1. **Automated Checks**:
   - `cargo test -p pn-ir -p pn-model -p pn-engine -p pn-check -p pn-report` (including `snapshots.rs` and `refiner_invariants.rs`).
   - Strict assertion in both unit and regression tests that `report.html` contains **zero** `http://` or `https://` substrings.
   - `cargo-pn` unit tests verifying exit code `0` vs `2` under `--fail-on-findings` and `--fail-on-formal-findings`.
   - `cargo test --test regression` verifying 4-format parity and offline execution on Linux, macOS, and Windows (including paths with spaces).

---

## 6. Open Design Questions for Reviewers

1. For **E10** CI gating, is exit code `2` (distinct from Cargo build failure exit code `101`) the preferred convention for `--fail-on-findings` / `--fail-on-formal-findings`, and should truncated 0-bug runs optionally have a `--fail-on-truncated` flag?
2. For **E10** SARIF `partialFingerprints`, should fingerprints hash `(rule_id, relative_file, line, resource_name)` so line-number edits outside the function stay stable, or include symbol/function name `(rule_id, func_name, resource_name)` for shift-resilient tracking?
3. For **E11**, should benchmark telemetry diffing live as a pure library module inside `crates/pn-report/src/telemetry.rs` (consumable by tests/CLI) or also expose a small subcommand/flag (e.g. `cargo pn --diff-telemetry <base> <head>`)?
