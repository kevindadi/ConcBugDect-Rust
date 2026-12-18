# IR 与 Petri 网并发建模

> Language: [English](../petri-net-modeling.md) | **简体中文**

本文档说明编译器无关中间表示（`crates/pn-ir`）与 Petri 网建模编译层（`crates/pn-model`）的精确数据结构、插件机制以及各并发原语的 Petri 网编码模板。

独立源文件：[diagrams/petri-templates.mmd](../diagrams/petri-templates.mmd)

```mermaid
flowchart LR
    subgraph RWLOCK["Write-Preferring RwLock"]
        RW_W_BB["Writer bb_last"] --> RW_TRY["AcquireTry (w_try_t)"]
        RW_TRY -->|"+1"| WW(("WriterWaiting"))
        RW_TRY --> RW_WAIT["ContendWait (writer)"]
        RW_WAIT --> RW_ENT["AcquireEnter (w_enter_t)"]
        WW -->|"-1"| RW_ENT
        RW_POOL(("ResourcePool (cap=10)")) -->|"-10"| RW_ENT
        RW_R_WAIT["ContendWait (reader)"] --> RW_R_ENT["AcquireEnter (r_enter_t)"]
        RW_POOL -->|"-1"| RW_R_ENT
        WW -. "Inhibitor(1)" .-> RW_R_ENT
    end

    subgraph SELECT["tokio::select! Cancel & PN042"]
        SEL_FORK["select! fork_t"] --> BR_A["Branch A Coroutine"]
        SEL_FORK --> BR_B["Branch B Coroutine"]
        BR_A -->|"side effect"| EFF(("UncommittedEffect"))
        BR_A -->|"acquire/wait"| HG_PW(("HeldGuard / ParkedWaiter"))
        BR_B -->|"win"| WIN["SelectWinCancel (win_t)"]
        WIN -. "Reset & check >0 (PN042)" .-> EFF
        WIN -->|"cleanup chain"| CLEAN["Release HeldGuard / Unpark ParkedWaiter"]
        HG_PW -.-> CLEAN
    end

    subgraph CHAN["Channel & EOF Hang (PN044)"]
        CH_SEND["ChannelSend"] -->|"-1"| CH_FREE(("ChannelSlotsFree"))
        CH_SEND -->|"+1"| CH_ITEMS(("items_ready"))
        CH_CLONE["ChannelClone"] -->|"+1"| CH_LIVE(("ChannelLiveSenders"))
        CH_CLOSE["ChannelClose"] -->|"-1"| CH_LIVE
        CH_ITEMS -->|"-1"| CH_RECV["ChannelRecv (wake)"]
        CH_RECV -->|"+1"| CH_FREE
        CH_PARK["ParkWait (recv)"] --> CH_EOF["EOF None Branch"]
        CH_ITEMS -. "Inhibitor(1)" .-> CH_EOF
        CH_LIVE -. "Inhibitor(1)" .-> CH_EOF
    end

    subgraph WEAKMEM["Weak Memory StoreBuffer"]
        ST_REL["AtomicStore (Relaxed)"] -->|"+1"| SB(("StoreBuffer(unit, res)"))
        SB -->|"-1"| FLUSH["AtomicFlush (autonomous)"]
        REL_BAR["Release / AcqRel / SeqCst / FuncReturn"]
        SB -. "Inhibitor(1)" .-> REL_BAR
    end
```

---

## 1. `crates/pn-ir` 核心数据模型

### 1.1 `CirProgram` 中间表示（`crates/pn-ir/src/cir.rs`）

- **`CirProgram`**：顶层程序容器，包含 `crate_name`、`entry_func`、`funcs: Vec<CirFunc>`、`pts: PointsToIndex` 与 `embedded_specs`（`#[pn::spec]`）。
- **`CirFunc` / `CirBlock` / `CirStmtOp`**：每个函数维护 `predicates: Vec<CirPredicateDecl>`（含急切谓词与 `lazy: bool` 惰性谓词）、基本块内的 `CirStmtOp::{SharedMemAccess, PredicateAssign}`（2 个变体）以及 34 种 `CirTerminator`：
  - 控制流：`Goto`、`Switch`、`Return`、`Unwind`、`Panic`、`Call`、`Drop`、`DropGlueCall`、`Fallthrough`、`Terminal`
  - 锁与同步：`LockAcquire`、`LockRelease`、`SemaphoreAcquire`、`SemaphoreRelease`、`CondvarWait`、`CondvarNotify`、`BarrierWait`、`OnceCall`
  - 通道与原子：`ChannelSend`、`ChannelRecv`、`ChannelClose`、`ChannelClone`、`AtomicAccess`
  - 线程与 Tokio 异步：`Spawn`、`Join`、`RayonJoin`、`TokioNotifyWait`、`TokioNotifySignal`、`AsyncCombinator`、`CoroutineDrop`、`AsyncTimerWait`、`AsyncTimeout`、`CancelUnsafeOp`、`BlockingSyscall`

### 1.2 `CompiledNet` 与 `DiagnosticDb`（`crates/pn-ir/src/net.rs`, `db.rs`）

`CompiledNet` 由 `NetBuilder` 构建（自动将同一 `(PlaceId, TransId)` 上的平行 `Input` 或 `Output` 弧权值累加合并）：

- **`PlaceRoleKind`（20 种库所角色）**：
  - **活跃控制/等待库所**（非资源、非终态；若在不可迁移状态仍持有 token 则构成死锁）：`FuncStart(u)`、`Control(u)`、`ContendWait { unit, res }`、`ParkWait { unit, res }`。
  - **终态库所（`is_terminal() == true`）**：`FuncEnd(u)`、`UnwindSink`。
  - **资源/辅助状态库所（`is_resource() == true`）**：`ResourcePool(r)`、`ChannelSlotsFree(r)`、`ChannelClosed(r)`、`ChannelLiveSenders(r)`、`BarrierPhase(r)`、`OrderingSeg { unit, seg }`、`HeldGuard { unit, res }`、`ParkedWaiter { unit, res }`、`WriterWaiting(r)`、`StoreBuffer { unit, res }`、`TimerEpoch(u)`、`PredicateFlag { id, variant }`、`UncommittedEffect { unit, site }`、`SeqCstGlobal`。
- **`NetArcKind`（6 种弧类型）**：`Input(w)`、`Output(w)`、`Read(w)`（非消耗测试 `M[p] >= w`）、`Inhibitor(w)`（抑制测试 `M[p] < w`）、`Reset`（清零库所）、`BroadcastTo(dst)`（原子搬移并钳位全部 token，已接入 `Condvar::notify_all` 与 `TokioNotify::notify_waiters`）。`TransMeta` 同时携带 `cir_trace_tags: Vec<CirTraceTag>`（`PredAssign`/`PredGuard`）并在序列融合后保留，用于 CEGAR 反例冲突识别。
- **`SemanticAction`（29 种变体）**：除 `NoopControl` 外，其余 28 种（`FuncStart`/`FuncReturn`/`Spawn`/`Join`/`AcquireTry`/`AcquireEnter`/`Release`/`WaitPark`/`WaitWake`/`Notify`/`Channel*`/`BarrierArrive`/`OnceRun`/`SuspendAwait`/`ResumeAwait`/`TimerWait`/`TimerWake`/`SelectWinCancel`/`Atomic*`/`BlockingSyscall`/`SharedMem`/`UnwindPanic`）均满足 `is_observable() == true`，在 Net 约简与 POR 中受保护。
- **`ResourceDecl` 与 `ExecUnitKind`（`db.rs`）**：支持 14 种 `ResourceKind`（含 `is_summary_resource: bool` 标记）与 6 种 `ExecUnitKind`（`pn-model` 实际发射 `MainThread`、`OsThread`、`AsyncTask`）。

---

## 2. `crates/pn-model` 编译管线与插件机制

### 2.1 `AliasUnifier` 与 `InvertedAliasLookup`（`crates/pn-model/src/alias_unifier.rs`）

- `unify_alias_keys` / `unify_alias_keys_tracked` 使用 `ena::unify::InPlaceUnificationTable` 和倒排索引将候选 `AliasKey` 合并为统一资源分组：
  1. `by_alloc`：共享任意 PTA `AllocId`（`RoaringBitmap`）的键直接合并（不校验 `field` / `array_idx`）。
  2. `by_local`：同一 `(func_id, local)` 在无 `field` / `array_idx` 冲突时合并。
  3. `by_tparam`：同一 `type_param_groups` 分组在无 `field` 冲突时合并。
  4. `conservative_on_empty`：开启时（`--alias-unknown-policy conservative`），在无 `field` / `array_idx` 冲突的前提下，保守合并跨函数且既无 `points_to` 又无 `type_param_groups` 信息的未知键，并记录 `ApproximationWarning::UnknownAliasConservative`。
- `InvertedAliasLookup<V>` 为下层插件提供精确键优先、`by_alloc` / `by_local` / `by_tparam` 联合兜底的多目标查询 `find_matches`。

### 2.2 `PrimitiveModel` 插件与 5 阶段编译（`crates/pn-model/src/plugin.rs`）

`ModelRegistry::with_builtins()` 按固定优先级依次尝试 7 个插件，首个返回 `true` 者接管降低：
1. `SyncLockModel`（`sync_locks.rs`）
2. `TokioAsyncModel`（`tokio_async.rs`）
3. `CondvarBarrierOnceModel`（`condvar_sync.rs`）
4. `ChannelModel`（`channels.rs`）
5. `AtomicModel`（`atomics.rs`）
6. `SharedMemModel`（`shared_mem.rs`）
7. `TaskControlModel`（`tasks.rs`）

`compile_cir_to_net` 在构建前先通过 `FuncSummaryTable::compute`（除非指定 `--no-summaries`）完成自底向上的模块化摘要判定，将符合条件的非协程辅助函数分类为 `FuncSummary::Pure`、`FuncSummary::InlineLeaf`、无环分支图 `FuncSummary::InlineGraph` 与可重入外部封装 `FuncSummary::OpaqueWrapper` 以便在调用点直接展开，避免共享 `FuncStart(1)` 造成的虚假争用，随后分 5 遍编译：
- **Pass 0–1**：创建全局 `unwind_sink` 与各未摘要 `CirFunc` 的 `ExecUnit`、`FuncStart`（入口函数初始 token=1）与 `FuncEnd`。
- **Pass 2**：对全部 `prog.funcs` 调用各插件 `register_resources`，创建资源库所并登记并查集映射。
- **Pass 2.5**：
  - `prepare_select_cancellable_resources`：沿 `Call`/`DropGlueCall`/`AsyncTimeout`/`AsyncCombinator` 构建调用图，找出所有可被 `tokio::select!` 取消的传递子图（`cancellable_funcs`），预分配 `HeldGuard` 与 `ParkedWaiter` 库所。
  - `prepare_timer_epoch_places`：在 `--timer-order` 下为 `AsyncTimerWait` 与 `select!` 定时器分支分配 `TimerEpoch(unit)`，并识别从 `bb0` 出发的线性前置定时器。
  - 若存在 `AtomicAccess` 且启用排序段，则创建全局 `SeqCst_Global`（`init=1, cap=1`）。
- **Pass 3**：逐一降维非摘要函数。为急切及已激活惰性 CEGAR 谓词生成 1-safe `PredicateFlag`（未激活惰性谓词则打标 `CirTraceTag`）；判定 `include_cleanup`（`model_unwind_cleanup` 或 cleanup 块内含 `DropGlueCall`/`LockAcquire`/`LockRelease`）；依次降维块内 `PredicateAssign`、`SharedMemAccess`（合并为单条 `SemanticAction::SharedMem` 变迁，写优先于读，涵盖裸指针解引用及 `Cell`/`RefCell`/`Rc::clone`/`core::ptr::{read*,write*,replace,swap}`）与终止符（对命中 `Pure`/`InlineLeaf`/`InlineGraph`/`OpaqueWrapper` 的单目标调用经 `lower_inline_summary` 直接内联，其余回退至 `lower_default_terminator`，支持 `Call` 多间接目标非确定扇出与 `DropGlueCall` 同步子网）；最后对 `cancellable_funcs` 中同时含挂起点与不可逆副作用（`AtomicStore`/`AtomicRmw`/`ChannelSend`/`ChannelRecv`/`SharedMem(write)`）的单元绑定 `UncommittedEffect`。
- **Pass 4 / 4b / 4c**：
  - `finalize_select_cancellations`：在 `SelectWinCancel` 上为失败分支添加 `Reset` 弧清理控制/等待/未提交副作用库所，并追加串行确定性清理链释放 `HeldGuard` 与 `ParkedWaiter`。
  - `finalize_timer_ordering`（`--timer-order`）：在 `TimerWake` 上对严格更小持续时间的其他活动 `TimerEpoch` 添加 `Inhibitor(1)` 抑制弧；为 `LockAcquire` / `SemaphoreAcquire` 注入 `PendingContendYield`（竞争失败时重置自身 `TimerEpoch` 并让出调度）；并在函数返回、阻塞、`Join` 与 `select!` 获胜时重置 `TimerEpoch`。
  - `finalize_store_buffer_barriers`：为每个执行单元的 `Release`/`AcqRel`/`SeqCst` 原子写及 `FuncReturn` 添加对其全部 `StoreBuffer` 的 `Inhibitor(1)` 弧。

---

## 3. 并发原语 Petri 网模板与硬编码容量

### 3.1 核心原语建模摘要

| 原语类别 | 核心库所与初值/容量 | 变迁与弧结构 |
| --- | --- | --- |
| **Mutex**（Sync / Tokio） | `ResourcePool`（单例 `init=1, cap=1`；摘要 `init=2, cap=2`）；`select!` 分支附加 `HeldGuard` | `AcquireTry -> ContendWait -> AcquireEnter`（消耗 1 token）；`Release` 归还 1 token |
| **写者优先 RwLock** | `ResourcePool`（`init=cap=10`）、`WriterWaiting`（`init=0, cap=16`）；`select!` 写附加 `ParkedWaiter` | 写者 `AcquireTry` 向 `WriterWaiting` 输出 `+1`，`AcquireEnter` 消耗 `-1` `WriterWaiting` 与 `-10` `ResourcePool`；读者 `AcquireEnter` 带 `Inhibitor(1)` 检测 `WriterWaiting` 为 0 并消耗 `-1` `ResourcePool` |
| **Condvar** | `waiters_p`（`init=0, cap=16`）、`signal_p`（`init=0, cap=1`）、`woke_all_p`（`init=0, cap=16`） | `CondvarWait` 先释放绑定互斥锁、`+1 waiters_p` 并入 `ParkWait`；`notify_one` 设置 `signal_p`；`notify_all` 清空 `signal_p` 并经 `BroadcastTo` 将 `waiters_p` 广播搬移至 `woke_all_p`，唤醒消耗 `signal_p` 或 `woke_all_p` 与互斥锁 |
| **Tokio `Notify`** | `waiters_p`（`init=0, cap=16`）、`permit_p`（`init=0, cap=1`）、`woke_all_p`（`init=0, cap=16`） | `notified().await` 入 `ParkWait` 并 `+1 waiters_p`；`notify_one` 输出 `+1 permit_p`；`notify_waiters` 经 `BroadcastTo` 将 `waiters_p` 全部搬移至 `woke_all_p` |
| **Barrier / Once / Semaphore** | `BarrierPhase`（`init=0, cap=parties`）；`Once` 双库所 `idle(1)+done(0)`；`Semaphore`（`init = max(N, 1), cap = max(N, 16)`） | `BarrierWait` 到达 `+1` 后通过 `Read(parties)` 放行；`OnceCall` 竞争 `idle` 初始化至 `done` 或 `Read(1)` 快速旁路；`Semaphore` 按提取的 `permits`（含 `acquire_many`）消耗与释放 |
| **Channel**（`mpsc`/`oneshot`/`crossbeam`） | `items_ready`（`init=0, cap=bound` 或 `16`）；有界含 `ChannelSlotsFree`（`init=cap`）；`ChannelLiveSenders`（`init=1, cap=32`）；`ChannelClosed`（`init=0, cap=1`） | `ChannelSend`（有界先消耗 `ChannelSlotsFree`）向 `items_ready` `+1`；`ChannelRecv` 消耗 `items_ready`（有界归还 `ChannelSlotsFree`）；`ChannelClone` `+1` / 发送端 `ChannelClose` `-1` `ChannelLiveSenders`；接收端 `ChannelClose` 置位 `ChannelClosed`；`eof_target` 由 `items_ready` 与 `ChannelLiveSenders` 双 `Inhibitor(1)` 守卫 |
| **Atomics & 弱内存** | `ResourcePool(1,1)`、`OrderingSeg(1,1)`、`SeqCstGlobal(1,1)`、按需创建 `StoreBuffer(0,1)` | `Relaxed` 写放入 `StoreBuffer`（由自由变迁 `AtomicFlush` 异步刷出）；`Release`/`AcqRel`/`SeqCst` 以自环形式读写保留 `OrderingSeg` 并受 `StoreBuffer` 抑制弧约束 |
| **Thread / `join!` / `select!` / `CoroutineDrop` / `timeout`** | `FuncStart(1)`、`FuncEnd(1)`、`Control(1)`、共享 `return_join` | 多返回分支函数通过共享 `return_join` 变迁汇聚至 `FuncEnd`；`Spawn`/`RayonJoin`/`tokio::join!` 分叉子单元开始库所并在 `Join` 处汇合结束库所；`select!` 在获胜分支重置失败分支并清理 `HeldGuard`/`ParkedWaiter`；`CoroutineDrop` 释放协程携带的锁与许可；`AsyncTimeout` 非确定选择执行完毕或直接超时返回 |

### 3.2 硬编码常量与容量上限一览

| 常量 / 位置 | 数值 | 语义影响 |
| --- | --- | --- |
| `DEFAULT_RWLOCK_CAPACITY`（`plugin.rs`） | `10` | RwLock 读容量上限，超过 10 个并发读者将阻塞 |
| `DEFAULT_CHANNEL_CAPACITY`（`plugin.rs`、`channels.rs`） | `16` | 无界通道 `items_ready` 模拟上界 |
| 摘要 `Mutex` 容量（`sync_locks.rs`、`tokio_async.rs`） | `2` | 区分不同集合元素锁，避免 2 线程假自死锁 |
| 有界通道最小容量（`channels.rs`） | `bound.max(1)` | `sync_channel(0)` 交会通道被钳位为 1 |
| `WriterWaiting` / `Notify::waiters_p` 容量 | `16` | 最多同时容纳 16 个排队写者或通知等待者 |
| `TokioSemaphore` 容量下限（`tokio_async.rs`） | `init = max(permits, 1), cap = max(init, 16)` | 复用提取的 `Semaphore::new(N)` 许可数（动态/未知时默认 `1`） |
| `ChannelLiveSenders` 容量（`channels.rs`） | `32` | 超过 32 个活跃 `Sender` 克隆会饱和 |
| `Barrier` 默认参与方（`condvar_sync.rs`） | `unwrap_or(2)` | 未知/动态 `Barrier::new(n)` 默认为 2 |
