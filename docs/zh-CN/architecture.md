# 总体架构与执行管线

> Language: [English](../architecture.md) | **简体中文**

ConcBugDect-Rust 采用严格的双层解耦设计：上层驱动与 MIR 前端（`src/`）封装所有依赖 `rustc_private` 内部 API 的编译器交互；下层分析工作空间（`crates/`）则是完全编译器无关的纯 Rust 库，面向并发中间表示（`CirProgram`）与编译期 Petri 网（`CompiledNet`）执行建模、状态空间探索、形式化检验与诊断输出。

## 1. 系统双层架构

独立源文件：[diagrams/architecture.mmd](../diagrams/architecture.mmd)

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

### 1.1 编译期前端与入口（`src/`）

| 模块路径 | 核心符号 | 职责 |
| --- | --- | --- |
| `src/bin/pn.rs`、`src/lib.rs` | `run()` | `RUSTC_WRAPPER` 入口；补全 `--sysroot` 与 `-Zalways-encode-mir`，解析 `PN_FLAGS` 后启动 `rustc_driver` |
| `src/bin/cargo-pn.rs` | `in_cargo_pta()` | Cargo 子命令包装器；注入 `RUSTC_WRAPPER=pn`、配置平台 sysroot 动态库路径并规范化 `--pn-analysis-dir` |
| `src/callback.rs` | `PTACallbacks` | 编译器回调核心：强制 `OptLevel::No` / `DebugInfo::None`，编排前端、建模、约简、探索、检验与报告全链路 |
| `src/options.rs` | `Options`、`DetectorKind`、`StopAfter` | 解析 CLI 参数（`-m`、`--spec`、`--por`、`--timer-order`、`--cegar-iters`、`--no-cegar`、`--no-summaries`、`--symbolic-check`、`--viz-*`、`--stop-after` 等） |
| `src/config.rs` | `PnConfig`、`CycleRetentionPolicy`、`AliasUnknownPolicy` | 加载 `pn.toml`，管理状态上限、循环保留策略、k-CFA 深度、CEGAR/摘要/符号开关与并发 API 正则 |
| `src/frontend/` | `CallGraph`、`CoroutineLayoutResolver`、`BlockingCollector`、`extract_mir_cir()` | 构建单态化调用图、解析协程状态机布局、追踪锁/通道/异步 Future 并将 MIR 降维为 `CirProgram` |
| `src/memory/` | `AliasEngine`、`PtaAliasAnalysis`、`PointerAnalysis` | 全程序字段敏感 k-CFA Andersen 指针分析与摘要资源判定，导出 `PointsToIndex` |
| `src/util/` | `write_mir_dot()`、`MemoryWatcher` | MIR DOT 导出与内存占用监控 |

### 1.2 编译器无关分析后端（`crates/`）

| Crate | 核心符号 | 职责 |
| --- | --- | --- |
| `crates/pn-ir` | `CirProgram`、`PointsToIndex`、`DiagnosticDb`、`CompiledNet`、`NetBuilder` | 定义编译器无关 IR、源码锚点与近似警告数据库，以及支持多弧种类的 Petri 网拓扑表示 |
| `crates/pn-model` | `unify_alias_keys()`、`FuncSummaryTable`、`screen_library_candidates()`、`PrimitiveModel`、`ModelRegistry`、`compile_cir_to_net()` | 基于 `ena` 并查集（含 `find_bridge_keys`）统一资源身份、自底向上生成 `Pure`/`OpaqueWrapper`/`InlineLeaf`/`InlineGraph` 摘要、执行两阶段 `lib_audit`/`#[test]` 切片，并通过 7 个插件编译为 `CompiledNet` |
| `crates/pn-engine` | `CompactMarking`、`PropertyPreservingReducer`、`StaticPor`、`PorMode`、`explore()`、`CsrStateGraph` | 位压缩标记、保护 `cir_trace_tags` 与 `--spec` 可观测量、支持 `PorMode`（C0–C4/强 C3 环路条件）与无锁并行探索 |
| `crates/pn-check` | `p_semiflows()`、`StateEquationPruner`、`analyze_deadlock_structurally()`、`find_spurious_predicates()`、`run_checks()` | Farkas `i128` P-半流、LP 剪枝、`N*` Siphon/Trap 结构死锁证明、惰性 CEGAR、时序引擎与 `PN001`–`PN050` |
| `crates/pn-report` | `refine_finding_trace()`、`emit_all_outputs()` | Foata 最小上下文切换迹精化、Wait-For 环提取、`ariadne` 文本、纯离线 `report.html`、SARIF 2.1.0 与 1-hop DOT 切片 |

---

## 2. `PTACallbacks::analyze_with_pta` 全链路数据流

独立源文件：[diagrams/pipeline-dataflow.mmd](../diagrams/pipeline-dataflow.mmd)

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

关键阶段说明：
1. **构建脚本防护与目标过滤**：`PTACallbacks::after_analysis` 会在输出目录路径包含 `"/build/"` 时直接返回 `Compilation::Continue`，以跳过 Cargo build script（`build.rs`），并在 `no_codegen` 或当前调用不匹配 `options.targets_invocation(...)` 时跳过建模。
2. **编译器选项强制覆盖**：`PTACallbacks::config` 固定设置 `OptLevel::No` 与 `DebugInfo::None`，保证 MIR 保留完整的局部作用域、临时变量与基本块结构（同时会在基础运算/索引块中插入大量 `TerminatorKind::Assert`，见 [误报与漏报分析](false-positives-and-negatives.md)）。
3. **跨 crate 范围、多态库补充与间接调用一轮扩展**：`CallGraph::analyze_with_mode` 应用 `CrateExpansionPolicy`（默认 `--expand-scope workspace`），并为独立库 crate 通过 `tcx.mir_keys(())` 补充未单态化的多态泛型 MIR（可用 `--no-polymorphic-lib` 关闭）。先基于初始 `CallGraph` 求解一遍 PTA，收集 `FnPtr` 与闭包 trait 调用目标并扩充 `CallGraph`，若发现新目标则重建一次 `AliasEngine` 后再执行 `extract_mir_cir_with_options`。
4. **POR 门控、库/测试切片与惰性 CEGAR 闭环**：当未开启 `--por` 或模式含 `DataRace`/`All`（`needs_shared_mem_for_race`）时，`callback.rs` 强制 `PorMode::Off`；其余模式在涉及 `CTL` 规约或 `Deadlock`/`Starvation`/`Async`/`Check` 时选择 `PorMode::Branching`，其余（`Atomic`/`Order`/非 CTL `--spec`）选择 `PorMode::Liveness`。对 `#[test]` crate（`discover_test_entry_defs`）或独立库（`should_run_lib_audit`），调度至 `run_targets_audit_pipeline` 经粗筛后逐切片独立验证。若 `cegar_max_iters > 0`，`PTACallbacks` 通过 `DiagnosticDb::checkpoint()`/`restore` 迭代激活 `find_spurious_predicates` 识别出的惰性枚举/否定布尔/协程谓词。

---

## 3. 配置体系与运行模式

### 3.1 `PnConfig` 与 `pn.toml`

`Options::parse_from_args` 默认自动读取工作目录下的 `pn.toml`（或通过 `--config <FILE>` 指定）。核心配置项（`src/config.rs`）包括：
- `state_limit`：默认 `50000`（`--state-limit 0` 表示不限制）。
- `entry_reachable`（默认 `true`，`--full` 关闭）与 `translate_concurrent_roots`（默认 `true`，`--no-concurrent-roots` 关闭）：控制函数翻译范围。
- `cycle_retention_policy`：支持 `break_all`、`resource_touching`（默认）、`keep_all`（若显式设置 `break_cfg_cycles = false` 且策略仍为默认，则回退为 `keep_all`）。
- `reduce_net`（默认 `true`，`--no-reduce` 关闭）、`por_enabled`（默认 `false`，`--por` 开启）、`state_eq_prune`（默认 `true`，`--no-state-eq-prune` 关闭）、`threads`（默认 `1`，`--threads <N>`）、`timer_ordering`（默认 `false`，`--timer-order` 开启）。
- `cegar_max_iters`（默认 `4`，`--cegar-iters <N>` / `--no-cegar`）、`enable_modular_summaries`（默认 `true`，`--no-summaries` 关闭）、`enable_symbolic_check`（默认 `false`，`--symbolic-check` 开启）。
- `pta_k`（默认 `1`，`--pta-k <N>`）与 `alias_unknown_policy`（默认 `conservative`，`--alias-unknown-policy`，由 `PointsToIndex::may_alias` 与 `unify_alias_keys_tracked` 实际生效）。
- `expand_scope`（默认 `workspace`，可选 `local`，`--expand-scope`）与 `expand_crates`（`--expand-crates`），配合 `-l`/`-b` 控制跨 crate MIR 展开边界。
- `lib_audit`（默认 `auto`，可选 `always`/`never`；`--lib-audit`/`--no-lib-audit`）、`lib_audit_max_targets`（默认 `64`，`--lib-audit-max-targets`）与 `enable_polymorphic_lib`（默认 `true`，`--no-polymorphic-lib`）。
- `specs`：`BTreeMap<String, String>`，支持在 TOML 中配置命名时序规约；与 CLI `--spec` 及代码属性 `#[pn::spec("...")]` 合并验证。

### 3.2 `DiagnosticDb` 与置信度评级

`DiagnosticDb`（`crates/pn-ir/src/db.rs`）维护源码文件文本、`SourceAnchor`、资源声明 `ResourceDecl`、执行单元 `ExecUnitDecl` 与去重的 `ApproximationWarning`（`crates/pn-ir/src/warning.rs` 定义的 6 种变体 `StateSpaceTruncated`、`DegradedSelectMacro`、`UnknownAliasConservative`、`OpaqueCalleeSkipped`、`UnresolvedJoinTarget` 与 `CleanupPathSimplified` 现已全部接入发射）。`DiagnosticDb::confidence()` 在存在状态截断、降级 `select!` 或超过 4 条警告时返回 `ConfidenceLevel::Medium`，其余情况返回 `ConfidenceLevel::High`。

---

## 4. 输出产物清单

产物默认写入 `<pn-analysis-dir>/<crate_name>/`（默认 `./tmp/<crate_name>/`）：

| 文件 | 生成条件 | 用途说明 |
| --- | --- | --- |
| `report.txt` | `--format text`（默认开启） | 统一终端/文本诊断报告，含 `ariadne` 多 span 源码片段、Wait-For 死锁环、Foata 精化泳道迹、规约说明与近似警告 |
| `report.html` | `--format html`（默认开启） | 严格离线自包含 HTML 报告（内嵌 JSON 数据、SVG Petri 网切片、步进反例与源码预览，禁止任何外部 HTTP/HTTPS 链接） |
| `report.sarif` | `--format sarif`（默认开启） | SARIF 2.1.0 结构化报告，含 `PN001`–`PN050` 规则注册与 `codeFlows.threadFlows` 轨迹 |
| `report.json` | `--format json` | 包含 `findings` 与 `refined_traces` 的机器可读 JSON |
| `summary.json` | 非提前终止或 `--stop-after stategraph` | 汇总图规模、阶段耗时、P-不变量数、LP 剪枝数、`cegar_iterations`、`cegar_refined_predicates`、`symbolic_deadlock`、置信度与产物索引 |
| `incident_<k>_slice.dot` | 默认开启 | 每条发现的 1-hop 反例 Petri 网子图（含 `[#step]` 步序标注） |
| `deadlock_report.txt` / `datarace_report.txt` / `async_report.txt` / `starvation_report.txt` / `order_report.txt` / `atomicity_report.txt` / `spec_report.txt` | `--format text` 下按模式名称匹配生成 | 兼容旧版的分模式文本报告（其中 `atomicity_report.txt` 仅在模式标签含 `atomic`、`spec_report.txt` 仅在含 `check` 时输出） |
| `mir/*.dot`、`callgraph.dot`、`points_to_report.txt`、`cir.txt`、`petrinet*.dot`、`stategraph.dot` | 对应 `--viz-*` 开关 | 各阶段中间可视化与调试转储（`petrinet_reduce_{1_loop,2_sequence,3_intermediate}.dot` 在开启约简且开启 `--viz-petrinet` 时生成） |
