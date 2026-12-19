# src/AGENTS.md — Compiler Driver, MIR Frontend & k-CFA PTA

This directory contains everything that links against `rustc_private` (pinned to `nightly-2026-11-30` in [`../rust-toolchain.toml`](../rust-toolchain.toml)). Its sole purpose is to extract a compiler-independent `pn_ir::CirProgram` and `pn_ir::DiagnosticDb`, then drive the `crates/` analysis pipeline.

---

## 1. Module Map

| File / Dir | Key Entry Points | Role |
| --- | --- | --- |
| `src/bin/pn.rs`, `src/lib.rs` | `run()` | `RUSTC_WRAPPER` binary; injects `--sysroot` and `-Zalways-encode-mir`, parses `PN_FLAGS`, enters `rustc_driver` |
| `src/bin/cargo-pn.rs` | `in_cargo_pta()`, `extract_target_mode()` | `cargo pn` subcommand; dispatches `cargo test --no-run` (`--tests`), `cargo build --examples` / `--example <NAME>`, configures sysroot shared-lib env (`PATH`/`LD_LIBRARY_PATH`/`DYLD_LIBRARY_PATH`), and normalizes `--pn-analysis-dir` |
| `src/callback.rs` | `PTACallbacks`, `collect_polymorphic_lib_instances()`, `discover_test_entry_defs()` | Compiler callbacks: forces `OptLevel::No` + `DebugInfo::None`; supports polymorphic MIR supplement for standalone `lib` crates (`tcx.mir_keys(())`), `#[test]` harness discovery via `test::assert_test_result` wrapper closures, automatic `CARGO_PKG_NAME` expansion for integration tests/examples, and unified `run_targets_audit_pipeline()` |
| `src/options.rs`, `src/config.rs` | `Options`, `PnConfig`, `LibAuditMode`, `TargetKindFilter` | CLI flag parsing (`--lib-audit`, `--no-lib-audit`, `--lib-audit-max-targets`, `--no-polymorphic-lib`, `--tests`, `--examples`, `--example <NAME>`, `--expand-scope`, `--expand-crates`, `-l/--crate-whitelist`, `-b/--crate-blacklist`, etc.), `targets_invocation()`, `analysis_output_dir_for()`, and `pn.toml` deserialization |
| `src/frontend/crate_scope.rs` | `CrateExpansionPolicy`, `WorkspaceInfo`, `discover_workspace_crates()`, `discover_workspace_info()`, `should_ignore_function_in_mode()` | Layered cross-crate MIR expansion policy, standalone-lib vs workspace-lib / mixed-`bin+lib` target gating, and mode-aware `::tests::` filtering |
| `src/util/mod.rs` | `safe_instantiate_mir_ty()`, `safe_normalize_ty()`, `safe_resolve_instance()` | Panic-free normalization and instance resolution helpers supporting uninstantiated polymorphic MIR (`Unnormalized::new_wip` / `skip_normalization`) |
| `src/frontend/callgraph.rs` | `CallGraph` | Monomorphized CGU `MonoItem::Fn` BFS gated by `CrateExpansionPolicy`, spawn/join classification (`classify_async_join_by_ty` on `JoinHandle::poll`), nested callable discovery, policy-aware custom `Drop` glue discovery, 1-round PTA indirect callee expansion |
| `src/frontend/coroutine_layout.rs` | `CoroutineLayoutResolver` | Maps coroutine `Downcast(variant).field` via `tcx.coroutine_layout` into `COROUTINE_SAVED_FIELD_TAG` (`0x8000_0000`) canonical slots and inspects `body.coroutine_drop()` |
| `src/frontend/blocking.rs` | `BlockingCollector` | Detects sync `MutexGuard` / `RwLock*Guard` / `Condvar` (`std` and `parking_lot`, peeling `TyKind::Ref`, excluding async/tokio/loom paths), queues projected `Assign` moves, and traces receiver lock objects |
| `src/frontend/mir_to_cir.rs` | `extract_mir_cir()`, `compute_func_api_metadata()` | Reachability scoping, public API visibility & receiver borrow metadata (`is_public`, `receiver_mutability`, `receiver_type`, `is_drop_impl`), 3-pass 2-hop Tokio Future tracking, `select!`/`join!` `poll_fn` lowering, `DetectedChannelBounds` & tracked-local EOF discovery, `Barrier::new` / `Semaphore::new(0)` / `condvar_wait_results` tracking, `CycleRetentionPolicy`, `PredicateFlag` bool tracking, `SharedMemAccess` (via `shared_mem.rs`) & guarded atomic lowering |
| `src/frontend/shared_mem.rs` | `SharedMemEvent`, `SharedMemRecognizer`, `SharedMemRecognizerRegistry` | Extensible code-plugin registry for `DataRace` recognition (`RawPtrDerefRecognizer`, `InteriorMutCallRecognizer`, `RawPtrCallRecognizer`) |
| `src/frontend/api_regex.rs`, `mir_utils.rs` | `KeyApiRegex`, `atomic_api_from_name` | Regex API matchers and MIR helper utilities |
| `src/memory/pointsto.rs`, `alias_engine.rs` | `AliasId`, `AliasEngine` | Query interface & eager wrapper over `PtaAliasAnalysis` |
| `src/memory/ownership.rs` | `is_arc_or_rc_clone`, `is_lock_acquire`, etc. | Path-string recognizers used by `BlockingCollector` and PTA models |
| `src/memory/pta/` | `PointerAnalysis`, `PtaAliasAnalysis`, `ConstraintBuilder`, `Solver`, `export_points_to_index()` | Andersen inclusion k-CFA pointer analysis (`builder.rs`, `analysis.rs`, `solver.rs`, `loc.rs`, `model/*.rs`, `adapter.rs`); strictly gated by `CrateExpansionPolicy::allows_def_for_cir` with explicit stdlib `CallModel`s (`model/std_sync.rs`, `arc_rc.rs`, `atomic.rs`, `index.rs`), `Result`/`Option` unwrap forwarding, and external `Future::poll`/`IntoFuture::into_future` handling; uses `CallNodes::fresh_ptr` for cycle-free `UnknownModel` `&mut` writes, guards `stored_into` fallback on empty `base_pointees`, guards `type_param_groups` on unresolved pointees with wrapper-inner ADT keys, and supports `&self.field` / `static` indirect projection fallback (`derive_indirect_resource_group_key`) |

---

## 2. Critical Contracts & Known Traps When Editing `src/`

1. **Compiler Settings**: `PTACallbacks::config` sets `OptLevel::No` and `DebugInfo::None`. Because `OptLevel::No` emits `TerminatorKind::Assert` on arithmetic/bounds checks, `mir_to_cir.rs` retains `SharedMemAccess` statements inside `Assert` blocks and requires `ProjectionElem::Deref` on `dest.projection` for raw-pointer writes.
2. **Indirect Call Expansion Ordering**: `callback.rs:222-231` runs `AliasEngine::new`, discovers `FnPtr` / `Fn*` targets once, drops `AliasEngine`, updates `CallGraph`, and rebuilds `AliasEngine`. Any change to `CallGraph` reachability must happen before `extract_mir_cir`.
3. **Coroutine Environment vs Closure Environment**: In `src/memory/pta/analysis.rs`, closures bind `_1.field_i ⊇ clo_heap.field_i`, whereas coroutines (`tcx.is_coroutine(def_id)`) bind `_1.0` (`Pin<&mut State>`) to `clo_heap` so `(*_1.0 as variant#N).k` resolves correctly.
4. **Coroutine Guard Encoding**: `CoroutineLayoutResolver` encodes saved locals with `COROUTINE_SAVED_FIELD_TAG = 0x8000_0000` so they never collide with upvar indices (`0, 1, 2, ...`).
5. **POR Gating**: `callback.rs` selects `PorMode` (`PorMode::Branching` when starvation/CTL or `--spec` are active without shared-memory race checking; `PorMode::Safety` otherwise; `PorMode::Liveness` is available in `pn-engine` for strong C3 cycle provisos) and disables POR (`use_por = false`) whenever `needs_shared_mem` (`DataRace` / `All` / `Check`) is active. Verification uses SC interleaving semantics only (no hardware weak-memory store-buffer modeling).
6. **CEGAR & Specs Replay**: `PTACallbacks` takes a `DiagnosticDb::checkpoint()` before the `0..=cegar_max_iters` loop, activates `CirPredicateDecl { lazy: true }` predicates flagged by `find_spurious_predicates`, and protects custom `--spec` observables via `collect_spec_observables` before reduction and POR exploration.
7. **Known Frontend/PTA Limitations**: Before diagnosing unexpected analysis results or modifying `mir_to_cir.rs` / `pta/`, check Sections 2.1 and 3.1 of [`../docs/false-positives-and-negatives.md`](../docs/false-positives-and-negatives.md) (e.g., `seen_defs` monomorphization dedup, `Mutex<Vec<T>>` field-insensitive element collapse, and remaining external-FFI approximations).

---

## 3. Testing `src/`

Ensure the `rustc` sysroot library directory is on `PATH` / `LD_LIBRARY_PATH` / `DYLD_LIBRARY_PATH`:
```bash
cargo test --lib
cargo test --test regression -- --nocapture
```
Use `cargo test --test regression` after any change to `src/` — it builds `pn` and runs end-to-end checks across `bench/deadlock/`, `bench/data-race/`, `bench/atomic-violation/`, and `bench/tokio-async/`.
