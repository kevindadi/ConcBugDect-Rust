# 验证引擎、检测器与报告生成

> Language: [English](../verification-and-reporting.md) | **简体中文**

本文档涵盖 Petri 网约简与状态空间探索（`crates/pn-engine`）、代数/时序模型检验与内置检测器（`crates/pn-check`），以及反例精化与多格式输出（`crates/pn-report`）。

独立源文件：[diagrams/verification-engine.mmd](../diagrams/verification-engine.mmd)

```mermaid
flowchart TD
    NET["CompiledNet (from pn-model)"]
    VIS["VisibleSet::from_net (protects resource, terminal, FuncStart, ContendWait, ParkWait, observable transitions)"]
    RED["PropertyPreservingReducer (Pass 1 Self-Loops -> Pass 2 Linear Sequences <=8 -> Pass 3 Dup Noops)"]
    ENG["CompiledEngineNet (OneSafe bitset + Multi u16 counts + watcher lists)"]

    MODE{"Explore Dispatch"}
    SEQ["explore_sequential (BFS / DFS + optional StaticPor Ample & Sleep-Set)"]
    PAR["explore_parallel (threads > 1, !por: papaya + crossbeam-deque)"]
    CSR["CsrStateGraph (forward/reverse CSR, blocked_states, deadlock_states, truncated)"]

    NET --> VIS --> RED --> ENG --> MODE
    MODE -->|"Sequential or --por"| SEQ --> CSR
    MODE -->|"--threads N (>1, no POR)"| PAR --> CSR

    subgraph CHECK["pn-check Verification Suite"]
        FARKAS["p_semiflows (Farkas i128, <=256 places)"]
        LP["StateEquationPruner (microlp LP pruning for PN003/PN005/PN006)"]
        EV["EvalContext (multi-path held_locks BFS, shared-mem & async hazards)"]
        CTL["CTL & Fair-CTL (bitset fixpoints + Tarjan SCC)"]
        LTL["State-Event LTL (GPWV GBA + Tarjan SCC) & ptLTL (64-bit monitor)"]
        AUTO["Trace Automata (AV1-AV3, AsyncAwaitAV, WeakMP)"]
        DET["Detectors: PN001-PN006, PN010, PN020, PN030, PN040-PN044, PN050"]
        FARKAS --> DET
        LP --> DET
        EV --> DET
        CTL --> DET
        LTL --> DET
        AUTO --> DET
    end

    CSR --> FARKAS
    CSR --> LP
    CSR --> EV
    CSR --> CTL
    CSR --> LTL
    CSR --> AUTO

    subgraph REPORT["pn-report Output Pipeline"]
        FOATA["refine_finding_trace (Foata min-switch commuting + NoopControl elision)"]
        OUT["report.txt (ariadne) / report.html (offline) / report.sarif / slice.dot / report.json"]
        FOATA --> OUT
    end

    DET --> FOATA
```

---

## 1. 状态空间引擎（`crates/pn-engine`）

### 1.1 位压缩标记与执行语义（`marking.rs`, `explore.rs`）

- **`CompactMarking`**：`NetLayout` 将 `capacity == Some(1) && initial <= 1` 的库所划入 1-safe 位图（`bits: SmallVec<[u64; 4]>`，256 个库所内零堆分配），其余库所划入 `counts: SmallVec<[u16; 4]>`。
- **增量使能更新**：`CompiledEngineNet` 为每个变迁预编译按字对齐的使能/抑制/清除/置位掩码及观察者列表 `watchers`。每次点火仅重算受影响变迁的使能位。
- **弱饱和容量语义**：`is_enabled` 仅检查输入、读弧与抑制弧，**不检查输出容量上限**；`fire_enabled` 按“消耗输入（1-safe 位与多令牌输入）→ `Reset` 清零与受目标容量钳位的 `BroadcastTo` 搬移 → 产出输出（1-safe 置位与多令牌输出饱和钳位 `min(cap)` 或 `u16::MAX`）”顺序执行。

### 1.2 保性质净网约简（`reduce.rs`）

`VisibleSet::from_net` 保护初值非零库所、`is_resource()`、`is_terminal()`、`FuncStart`、`ContendWait`、`ParkWait`、特殊弧（`Read`/`Inhibitor`/`Reset`/`BroadcastTo`）邻接库所/变迁、所有可观测变迁（`!NoopControl`），以及 `collect_spec_observables` 提取的 CLI/TOML `--spec` 目标（`spec_places` 与 `spec_trans`）。`PropertyPreservingReducer::reduce` 依次运行 3 趟：
1. `remove_pure_self_loops`：移除无弧或输入输出多重集完全相等的无保护 `NoopControl` 变迁（要求无 `Inhibitor` 弧、无其他库所 `q != p` 的 `Input`/`Read`，且 `p` 存在权值不超过 `w_self` 的其他出边，确保忙等自旋环不被误删）。
2. `fuse_linear_sequences`（最多 8 轮）：对入度/出度均为 1 且 `initial == 0, capacity == Some(1)` 的无保护中间库所，将后继无保护 `NoopControl` 变迁融合进前驱变迁（禁止跨越含 `Reset`/`BroadcastTo` 的 `t_in`，并向融合变迁传递 `cir_trace_tags`）。
3. `eliminate_intermediate_and_dups`：合并相同 `(unit, arc_signature)` 且不带 `cir_trace_tags` 的重复无保护 `NoopControl` 变迁。

### 1.3 性质定制静态偏序约简（`por.rs`）与状态探索

- **静态独立性与 `PorMode` Ample/Sleep 集合**：`StaticPor::build` 将共享同一库所（含 `by_input_place` 中的 `Read`/`Inhibitor`）且至少一方含非 `Read` 弧的变迁对标为依赖（`Read`-`Read` 保持独立），将同资源上冲突的 `SharedMem` 访问对（`w1 || w2`）互标依赖，并将 `--spec` 引用的变迁标记为可见。`explore_sequential` 支持 `PorMode::{Off, Safety, Liveness, Branching, Auto}`，通过单元私有路径 A 与通用路径 B 计算 Ample 子集（`to_fire` 为空时回退、`Safety` 下按 `.any(...)` 判环并去重 `emitted_edges`、`Branching` 下强制单元素 C4、`Branching`/`Liveness` 下实施强 C3 环路条件，并将 Sleep-set 限定在 `Safety` 模式）。CLI（`callback.rs`）在未开启 `--por` 或处于 `DataRace`/`All` 模式（`needs_shared_mem_for_race`）时关闭 POR，在含 `CTL` 规约或 `Deadlock`/`Starvation`/`Async`/`Check` 模式时选用 `PorMode::Branching`，其余模式选用 `PorMode::Liveness`。
- **串行 vs 并行探索与 `CsrStateGraph`**：当 `threads > 1 && !use_por && !fail_fast_deadlock` 时分发至 `explore_parallel`（基于 `papaya::HashMap` 无锁表与 `crossbeam_deque` 工作窃取，通过 `inserted_count` CAS 预留名额以避免竞争碰撞浪费 `state_limit`）。结果收敛为紧凑双向压缩稀疏行图 `CsrStateGraph`（含正/反向邻接表、`bfs_parent` 最短路径树、`blocked_states`、`truncated_states`（将因截断停滞的前沿状态与真实死锁严格隔离）与 `deadlock_states`）。默认 `state_limit = 50_000` 触发时设 `truncated = true`。

---

## 2. 代数分析、时序检验与检测器（`crates/pn-check`）

### 2.1 结构化 Siphon/Trap 死锁证明、P-半流与 LP 剪枝（`algebraic.rs`, `symbolic.rs`, `cegar.rs`）

- **`p_semiflows`**：基于检查溢出的 `i128` Farkas/Fourier-Motzkin 消元计算非负最小支撑 $y^T C = 0$（上限 `MAX_PLACES_FARKAS = 256`、`MAX_ROWS = 2048`，跳过 `Reset`/`BroadcastTo` 非线性部分），统计结果记入 `summary.json` 的 `p_invariants`。
- **`StateEquationPruner`**：调用 `microlp` 求解连续松弛 $M = M_0 + C^T x - s \ge \text{req}$（含容量排空松弛变量 `drain >= 0`；含 `Reset`/`BroadcastTo` 时全局返回 `SkippedNonConservative`）。
- **结构化 Siphon/Trap 死锁证明器（`analyze_deadlock_structurally`）**：面向不含 `Reset`/`Inhibitor`/`BroadcastTo` 且不超过 256 个库所的普通 P/T 网，在循环补全闭包 `N*`（将 `entry_end` 与未 join 的 `FuncEnd` 闭环接回 `entry_start`）上枚举至多 512 个极小 Siphon，结合初始标记极大 Trap 与 `microlp` 排空不可行性检验给出 `ProvenDeadlockFree` / `PotentialDeadlockSiphon` / `Inconclusive`。可通过 `--symbolic-check` 主动开启，或在显式探索截断且未发现死锁时自动触发，并将简明结果写入 `summary.json`（`symbolic_deadlock`）。
- **轻量级惰性 CEGAR（`cegar.rs`）**：`find_spurious_predicates` 沿反例轨迹扫描 `CirTraceTag::PredAssign` 与 `PredGuard` 冲突并回传待细化的惰性谓词给 `PTACallbacks`（默认上限 `--cegar-iters 4`，`--no-cegar` 可关闭）。

### 2.2 时序逻辑与跟踪自动机引擎

- **`INV` / `CTL` / `Fair-CTL`（`ctl.rs`）**：基于 `FixedBitSet` 不动点与迭代 Tarjan SCC 实现公平性检查（`Justice` / `Compassion`，仅评估状态命题；`eval_eg_fair` 保留通往公平 SCC 的前缀路径）。对非截断无出边状态补隐式自环（stuttering）。
- **`State-Event LTL`（`ltl.rs`）**：使用 Gerth-Peled-Vardi-Wolper（GPWV）算法构建广义 Büchi 自动机（GBA，限制 $\le 48$ 个 `U`/`F` 子公式、$\le 512$ 状态），经同步积与迭代 Tarjan SCC 检验反例套索（lasso）；纯 `G(past_only)` 公式直接快速分发至 `ptLTL`。
- **`ptLTL`（`ptltl.rs`）**：64 位位掩码监视器（最多 64 个子节点），支持过去时态算子 `Y`（Yesterday）、`O`（Once）、`H`（Historically）、`S`（Since），在 `(target_state, incoming_trans)` 上迭代不动点验证全局安全不变量。
- **跟踪自动机（`trace_automata.rs`）**：直接在 `CsrStateGraph` 上运行多阶段 BFS DFA，检测同资源跨线程原子破坏模式（`AV1`–`AV3`）、异步协程 `.await` 跨挂起中断（`AsyncAwaitAV`）以及弱内存 `Relaxed` 消息发布竞态（`WeakMP`）。

### 2.3 内置检测规则全表（`detectors.rs`）

| 规则码 | `FindingKind` | 默认模式 | 严重性 | 触发条件与去重策略 |
| --- | --- | --- | --- | --- |
| `PN001` | `GlobalDeadlock` | `deadlock`, `all` | Error | `deadlock_states` 非空；按排序后的阻塞快照去重；**命中时提前返回并跳过 `PN002`** |
| `PN002` | `CycleDeadlock` | `deadlock`, `all` | Error | 仅当 `deadlock_states` 为空时运行；先通过反向 BFS 计算 `trapped_bs = contend_bs \ can_escape` 排除可逃逸循环，再在陷阱子图中查环 |
| `PN003` | `PartialDeadlock` | `deadlock`, `all` | Error | 经 LP 剪枝后验证 `AG(contends -> EF(!contends))`；若证伪终态属于 `deadlock_states` 或可达截断前沿则过滤；按 `(unit, res)` 去重 |
| `PN004` | `DoubleLock` | `deadlock`, `all` | Error | 在 `EvalContext` 单次 BFS 中对同一非摘要（`!is_summary_resource`）锁重入加锁；按 `(unit, res, trans)` 去重 |
| `PN005` | `LostWakeup` | `deadlock`, `all` | Error | 经 LP 剪枝后对 `ParkWait` 验证 `AG(waiting -> EF(!waiting))`（过滤可达截断前沿的路径）；按 `(unit, res)` 去重 |
| `PN006` | `Starvation` | `starvation`, `all` | Warning | 在 `EF(!contends)` 成立前提下，附带弱公平约束 `Justice(!Enabled(u,r) \|\| !Contends)` 验证 `AG(contends -> AF(!contends))` 失败；按 `(unit, res)` 去重 |
| `PN010` | `DataRace` | `datarace`, `all` | Error | 同一状态同时使能两个不同执行单元对同一 `SharedMemLoc` 的访问且至少一方为写 |
| `PN020` | `AtomicityViolation` | `atomic`, `all` | Error | 5 类 DFA：`AV1`(L-S-S)、`AV2`(S-S-L)、`AV3`(L-S-L)、`AsyncAwaitAV`、`WeakMP`（SC Release/Acquire 标注检查） |
| `PN030` | `OrderViolation` | `order`, `all` | Error | 利用 `ptLTL` 验证 `unlock_before_lock`：`fired(unlock) -> O(fired(lock \| read_lock))` |
| `PN040` | `SyncLockAcrossAwait` | `async`, `all` | Error | 在持有同步阻塞锁期间执行 `SuspendAwait` 或 `TimerWait`；按 `(unit, res, span)` 去重 |
| `PN041` | `ChannelClosedSendOrDeadlock` | `async`, `all` | Warning / Error | `ChannelClosed > 0` 时执行 `ChannelSend`（Warning），或 `deadlock_states` 中存在 `ContendWait` 且 `ChannelClosed > 0`（Error）；按 `(unit, res)` 去重 |
| `PN042` | `CancelSafetyViolation` | `async`, `all` | Error | `SelectWinCancel` 触发时，任意被取消分支前置状态存在 `M[UncommittedEffect] > 0` |
| `PN043` | `BlockingInAsync` | `async`, `all` | Error | `AsyncTask` 单元执行 `BlockingSyscall` |
| `PN044` | `ChannelShutdownHang` | `async`, `all` | Error | 在 `deadlock_states` 及局部挂起 `AG(waiting -> EF(!waiting))` 扫描中存在 `ParkWait` 接收者且 `ChannelLiveSenders > 0` 与 `items_ready == 0` |
| `PN050` | `SpecViolation` | `check` 或含 `--spec` | Error | 验证 `--spec`、`pn.toml [specs]` 或 `#[pn::spec]` 公式失败 |

### 2.4 时序规约 DSL（`--spec`）语法（`dsl.rs`, `ast.rs`）

支持通过 CLI `--spec "<FORMULA>"`、TOML `[specs]` 或源码属性 `#[pn::spec("...")]` 传入：
- **顶层前缀**：`INV:`、`CTL:`、`LTL:`，可前缀或后接公平性约束 `FAIR(J(expr), C(trig, resp), ...) =>`。
- **运算符（按优先级从低到高）**：`<->`、`->`、`||` / `\/`、`&&` / `/\`、二元时序 `U` / `R` / `W` / `S`、前缀一元 `!` / `EX` / `AX` / `EF` / `AF` / `EG` / `AG` / `X` / `F` / `G` / `Y` / `O` / `H`，以及路径量词 `E[a U b]`、`A[a U b]`。
- **原子命题**：
  - 状态常量与内建谓词：`true`、`false`、`deadlocked`、`all_finished`、`co_enabled_race`、`sync_lock_at_await`、`double_lock`
  - 资源/单元谓词：`holds(u, r)`、`contends(u, r)`、`waiting(u, r)`、`unit_active(u)`、`unit_finished(u)`
  - 库所计数：`place(p) <cmp> N` 或 `M[p] <cmp> N`（`<cmp> ∈ {==, =, !=, <=, >=, <, >}`）
  - 变迁谓词：`enabled(filter)`、`fired(filter)` / `stepped(filter)`，其中 `filter` 支持 `!`/`&&`/`||` 组合 `any`/`*`、`unit=<u>`、`res=<r>`、`verb=<v>`、`trans=<id>`。

---

## 3. 诊断精化与多格式报告（`crates/pn-report`）

1. **Foata 最小上下文切换精化（`refiner.rs`）**：分别在套索的 `stem` 与 `loop_tail` 段内执行贪心局部冒泡交换（`commute_for_min_switches`），依据 `StaticPor::are_independent` 将相邻独立变迁聚拢以减少上下文切换数，绝不交换两个可观测事件，并在 `graph` 上重放校验边存在性与更新 `(from_state, to_state)`，随后折叠 `NoopControl` 步并基于 `finding.blocked_units` 构造 `WaitForEdge` 等待环。
2. **多格式输出**：
   - `terminal.rs`：利用 `ariadne` 渲染多 span 彩色源码片段、Wait-For 环、泳道时间线、规约说明与近似警告。
   - `html.rs`：生成严格离线的 `report.html`，内置反例步进器、±8 行源码视图与内联 SVG Petri 网切片。
   - `sarif.rs`：输出 SARIF 2.1.0（含 `codeFlows.threadFlows` 轨迹）。
   - `slice_dot.rs`：为每个告警生成 1-hop 反例 Petri 网 DOT 切片 `incident_<k>_slice.dot`。
