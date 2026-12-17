# 误报（False Positives）与漏报（False Negatives）分析手册

> Language: [English](../false-positives-and-negatives.md) | **简体中文**

本文档基于当前源码实现，系统梳理 ConcBugDect-Rust 从 MIR 前端、k-CFA 指针分析、Petri 网建模、状态空间探索到检测器与报告层全链路中所有已知的**误报（FP）**与**漏报（FN）**根因，并给出排查调优指南。

---

## 1. 理论基准：无时间 P/T 网的 Soundness 模型与边界

ConcBugDect-Rust 的基础形式化模型是**无时间 Place/Transition（P/T）Petri 网**，其设计基准遵循：
1. **调度时间过近似（Sound Over-Approximation of Timing）**：执行速度、调度延迟与线程抢占被建模为无约束非确定交错（$[0, +\infty)$），不依赖经验性超时或调度启发式。
2. **值无关分支过近似（Value-Insensitive Branching）**：默认不跟踪通用算术值与堆形状。理论上，值无关分支会引入**误报（FP）**，但只要并发控制边与资源身份完备，就不应产生**漏报（FN）**。
3. **工程现实中的偏离**：在实际实现中，为控制状态空间（如默认容量钳位、`state_limit` 截断、单实例函数建模）或尚未补全的语言特性（如 unwind 路径、部分库模型、`UnknownAlias` 策略），当前管线同时存在**结构性 FP** 与 **不完备导致的 FN**。

---

## 2. 误报（False Positive）来源全览

### 2.1 MIR 前端与 k-CFA 指针分析（`src/frontend/`, `src/memory/`）

| 编号 | 机制与源码位置 | 误报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FP-F1** | 非解引用裸指针赋值被标为共享写（`src/frontend/mir_to_cir.rs:1233-1244`） | 仅并发读取 `*p` 却报 `PN010` 数据竞争 | `raw_ptr_locals.contains(&dest.local)` **未检查 `dest.projection` 是否含 `ProjectionElem::Deref`**，导致 `let p = ptr;` 或指针初始化也被发射为 `SharedMemAccess { is_write: true }`。 |
| **FP-F2** | 基于类型的参数别名启发式过宽（`src/memory/pta/adapter.rs:75-137, 205-210, 304-327`） | 独立锁/原子变量合并，触发假死锁或假竞争 | `type_param_groups` 将不同函数同索引、同类型参数视为可能别名；在 `same_func == true` 时更跳过索引检查，直接将同函数的两个同类型参数（如 `fn f(a: &Mutex<T>, b: &Mutex<T>)`）合并。 |
| **FP-F3** | k-CFA 堆分配上下文不敏感（`src/memory/pta/loc.rs:110-116`、`builder.rs:985-992`） | 工厂函数创建的多把锁合并成一把锁 | 即使 `pta_k >= 1`，`LocArena::heap` 始终使用 `Context::empty()`；多次调用 `make_mutex()` 生成的堆对象全部指向同一摘要节点之外的单例堆，造成自死锁。 |
| **FP-F4** | 数组/切片索引折叠与投影深度上限（`src/memory/pta/builder.rs:410-420`、`model/index.rs:28-35`、`loc.rs:20`） | `arr[0]` 与 `arr[1]` 混淆，引发假读写锁死锁或数据竞争 | `Index`/`ConstantIndex`/`Subslice` 统一折叠为 `ProjKind::Index`；`IndexModel` 直接将容器复制给返回值；`FIELD_DEPTH_CAP = 8` 截断更深路径。此外 `RwLock` 即使被标为摘要资源也未放宽写锁权重。 |
| **FP-F5** | 过程内循环检测漏掉跨函数工厂调用（`src/memory/pta/builder.rs:299-357`） | 循环内调用工厂构造多把锁时出现假自死锁 | `compute_mir_loop_bbs` 仅标记**当前函数循环块内部直接分配**的堆为 `summary_nodes`，在 `for` 循环中调用辅助构造函数不会置位 `is_summary_resource`（容量保持为 `1`）。 |
| **FP-F6** | 通道仅按 `(ChannelKind, elem_ty)` 配对及全局首个容量（`mir_to_cir.rs:214-252, 3197-3289`） | 无关通道混用令牌，或大缓冲通道被限流死锁 | `pair_key` 仅由通道种类与元素类型拼接（如 `"tokio_mpsc:i32"`），忽略 PTA 身份；`detect_mpsc_bound` 取整个 crate 内找到的**第一个**常量容量全局套用。 |
| **FP-F7** | 布尔谓词 `PredicateFlag` 覆盖受限（`mir_to_cir.rs:1405-1580`） | 条件加锁/解锁路径不匹配导致假锁泄漏 | 仅跟踪非投影 `bool` 局部变量，忽略 `enum` 判别式、跨 `.await` 保存在协程状态字段中的 `bool` 以及取反/比较表达式（降级为 havoc）。 |
| **FP-F8** | `BarrierWait` 硬编码 `parties: 2`（`mir_to_cir.rs:2665-2676`） | `Barrier::new(1)` 必报假死锁 | 前端未提取 `Barrier::new(n)` 的实际参数，统一硬编码为 2 参与方。 |
| **FP-F9** | 单字段投影截断（`src/frontend/blocking.rs:373-379`、`src/memory/pointsto.rs:53-61`） | 嵌套结构体锁（如 `self.a.mu` 与 `self.b.mu`）误合并 | `DefSource::Borrow` 只保留最后一个 `Field` 索引，而 `AliasId::from_place` 只保留第一个，深层嵌套字段辨识度丢失。 |
| **FP-F10** | `UnknownModel` 全参污染返回值（`src/memory/pta/model/unknown.rs:29-42`） | 外部未知调用导致无关指针与锁发生别名 | 将所有参数保守拷贝至返回值 `dest ⊇ arg_i`。 |
| **FP-F11** | `spawn_blocking` 误匹配为 `TokioTask`（`src/config.rs:231`、`mir_to_cir.rs:2837`） | `spawn_blocking` 内阻塞操作触发 `PN043` 误报 | `default_async_spawn` 正则 `tokio...::spawn` 缺少词尾边界，将 `tokio::task::spawn_blocking` 归类为 `SpawnKind::TokioTask`。 |
| **FP-F12** | 循环内 `Interval::tick()` 恒取 `duration_ns = 0`（`mir_to_cir.rs:948-956`） | `--timer-order` 下周期滴答始终抢占其他定时器 | `interval_tick_site_ord` 按 `(iv_slot, bb_idx)` 计数，循环内单处调用点永远处于 `ord == 0`。 |
| **FP-F13** | 裸名匹配原子操作 & `compare_exchange` 错取 `failure_ord`（`mir_utils.rs:10-19`、`mir_to_cir.rs:2934-2944`） | 非原子类型函数误标或合法 CAS 报弱内存违例 | `atomic_api_from_name` 仅比对路径末段（如 `mem::swap`）；`ReadWrite` 取末参导致 `compare_exchange` 读取 `failure_ord` 而非 `success_ord`。 |
| **FP-F14** | `select!` 非协程/非 `Sleep` 分支降级为 `ExternalReady`（`mir_to_cir.rs:2768-2812, 3743-3773`） | 永久阻塞的 `mpsc::recv` / `Notify` 分支在 `select!` 中无条件获胜 | 未识别为子协程或 `Sleep` 的分支无阻塞前置，可任意抢先取消其余分支。 |

### 2.2 Petri 网建模层（`crates/pn-model/`）

| 编号 | 机制与源码位置 | 误报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FP-M1** | 多 `Return` 基本块共享同一 `return_trans`（`plugin.rs:1423-1438`） | 存在提前返回（`if cond { return; }`）的函数必死锁 | 每个非挂起 `Return` 块都将 `Input(bb_last, 1)` 连向同一 `ctx.return_trans`，变迁点火要求**所有**返回块同时存在 token。 |
| **FP-M2** | 原子 `OrderingSeg` 单调线性推进（`atomics.rs:201-249`、`plugin.rs:447-461`） | 在循环、分支或多次调用的函数中执行 `Acquire`/`Release`/`SeqCst` 原子操作必死锁 | `ctx.seg_place` 按基本块数组顺序单向推进（`seg_0 -> seg_1 -> ...`），循环第 2 轮或另一分支访问旧段时缺少 token。 |
| **FP-M3** | 上下文不敏感单实例函数（`plugin.rs:342-360`、`tasks.rs:39-68`） | 并发调用同一辅助函数或多次 spawn 同一闭包产生死锁/控制流错乱 | 每个 `CirFunc` 仅分配单个 `FuncStart(cap=1)` 与 `FuncEnd(cap=1)`，无法重入或并行实例化。 |
| **FP-M4** | `Semaphore` 初值硬编码 `1`（`tokio_async.rs:175-190`） | `Semaphore::new(N)`（$N \ge 2$）或 `acquire_many(k \ge 2)` 必报死锁 | 忽略实际许可数，永远只投入 1 个初始许可。 |
| **FP-M5** | `Condvar::notify_all` 与 `TokioNotify::notify_waiters` 仅产出 1 个令牌（`condvar_sync.rs:178-213`、`tokio_async.rs:593-609`） | 唤醒 $\ge 2$ 个并发等待线程/任务时第 2 个起永久卡死 | `cv_place` / `permit_p` 容量为 1 且通知仅输出权重 1，未使用多播唤醒弧。 |
| **FP-M6** | 摘要 `RwLock` 写权重不减半 & 摘要 `Mutex` 上限 2（`sync_locks.rs:60-89`、`tokio_async.rs:73-95`） | 集合中同时锁定 2 把 `RwLock` 或 $\ge 3$ 把 `Mutex` 仍报假死锁 | 摘要 `RwLock` 写仍消耗全额 10 令牌；摘要 `Mutex` 容量仅设为 `2`。 |
| **FP-M7** | `Drop` 忽略结构体字段卫兵 & `LockRelease` 缺少兜底查表（`sync_locks.rs:230, 271`） | 保存在结构体字段中的 `MutexGuard` 析构未归还锁 | `CirTerminator::Drop { local }` 仅查询 `field: None`；`LockRelease` 未查 `lock_receiver_lookup`。 |
| **FP-M8** | `ScopedThread` 延后至 `FuncReturn` 才 join（`tasks.rs:69-90`） | 条件 spawn 线程分支导致函数返回阻塞，或作用域外假竞争 | 将所有作用域线程的 `c_end` 挂到函数终结 `return_trans`，而非作用域退出点。 |
| **FP-M9** | 循环内 `Vec<JoinHandle>` 仅弹出首个句柄（`tasks.rs:104-110`） | 循环 `for h in handles { h.await }` 误报死锁 | `vec_spawn_ends.pop_front()` 在降维期静态执行一次，循环体仅绑定第一个子任务 `c_end`。 |
| **FP-M10** | 单线程协作式异步与 `select!` 分支抢占交错（`tokio_async.rs:751-930`） | 单线程执行器上仅在 `.await` 间持有的同步锁被判竞争或假死锁 | 模型假定所有并发单元和 `select!` 分支均可在任意变迁处抢占交错，无单线程非抢占调度约束。 |
| **FP-M11** | `--timer-order` 死锁误报（`plugin.rs:1256-1262, 1310-1335`） | 阻塞在满通道、`Barrier` 或写者优先 `RwLock` 读锁上的任务卡死慢定时器 | 这些阻塞点未重置 `TimerEpoch`；`PendingContendYield` 未检查 `WriterWaiting`，且遗漏了 `TokioRwLockWrite` 的 `ParkedWaiter` 输入。 |
| **FP-M12** | `AsyncTimeout` 未中止悬挂子 Future & `UncommittedEffect` 过度标记（`tokio_async.rs:689-722`、`plugin.rs:1655-1707`） | `timeout(d, hang_fut)` 仍报死锁；最后 `.await` 之后才发生的副作用误报 `PN042` | `timeout` 分支要么完整执行 `inner_func` 要么直接跳过；`attach_uncommitted_effects_for_unit` 按单元全局判断 `has_suspend` 而非副作用之后的路径可达性。 |
| **FP-M13** | 无界通道在 16 处饱和、空 `CoroutineDrop` 死角与 `by_local`/`by_alloc` 过合并 | 发送 >16 条消息后接收端卡死；空析构成终结死点；同局部跨字段传递合并 | `DEFAULT_CHANNEL_CAPACITY = 16`；`CoroutineDrop` 空释放列表无出边；`unify_alias_keys` 的 `by_local` 未投影键（`field: None`）会传递桥接不同字段。 |

### 2.3 状态空间引擎、检测器与报告层（`pn-engine/`, `pn-check/`, `pn-report/`）

| 编号 | 机制与源码位置 | 误报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FP-E1** | `state_limit` 截断边界状态 `out_degree == 0`（`explore.rs:393, 451, 572`、`eval_ctx.rs:146`、`ctl.rs`、`ltl.rs`） | 状态空间截断后误报 `PN003`、`PN005`、`INV: !deadlocked` 及 LTL 活性违例 | 达到 `state_limit` 后停止插入新状态，导致前沿状态在 `CsrStateGraph` 中出度为 0（虽未入 `blocked_states`），但 `EvalContext`、`ctl.rs` 与 `ltl.rs` 将 `out_degree == 0` 视作停机/自环终态。 |
| **FP-E2** | `remove_pure_self_loops` 移除自旋周期（`reduce.rs:116-149`） | 活锁/纯忙等自旋循环被转为 `PN001` 全局死锁 | 移除无保护 `NoopControl` 自环变迁后，若某状态仅靠该自环迁移，则变为无使能变迁的死锁标记。 |
| **FP-E3** | `fuse_linear_sequences` 忽略 `t_in` 的 `Reset` 与空 `VisibleSet` 外部集合（`reduce.rs:151-238`、`callback.rs:338`） | `Reset` 清空融合后的输出令牌；`--spec` 引用已约简 `Control` 库所报错 | 序列融合未检查前驱 `t_in` 是否有 `Reset`（执行顺序 `Output` 先于 `Reset`）；`callback.rs` 传空 `extra_places` 给 `VisibleSet::from_net`。 |
| **FP-C1** | `PN002` `CycleDeadlock` 缺少逃逸检验（`detectors.rs:427-479`） | 某线程等待锁期间，只要另一无关线程存在循环即报 `PN002` | 代码仅寻找 `M[ContendWait] > 0` 状态集合内的环，**并未验证等待单元是否真的无法使能 `AcquireEnter`**。 |
| **FP-C2** | `PN006` `Starvation` 无公平性假设检验（`detectors.rs:706-712`） | 任何存在独立无限循环线程的程序必报饥饿告警 | 对 `AG(contends -> AF(!contends))` 传入 `fairness = &[]`，允许调度器无限饥饿等待线程。 |
| **FP-C3** | `PN020` `AV1`–`AV3` 与 `WeakMP` 纯语法 DFA 误报（`trace_automata.rs:174-706`） | 合法 CAS 循环、无依赖原子读/写或受锁保护的变量触发 `PN020` | `AV1`–`AV3` 无数据流依赖检验、不重置状态机阶段，且将 `AtomicRmw`（如 `compare_exchange`）视作 `Store`；`WeakMP` 忽略互斥锁、栅栏、通道和 `Spawn`/`Join` 同步，任意两线程分别读写两个 `Relaxed` 原子变量即命中。 |
| **FP-C4** | `PN044`、`PN005` 与 `PN030` 触发条件重叠/过宽（`detectors.rs`） | 无关死锁导致滞留 `Sender` 误报 `PN044`；`PN005` 与 `PN001` 重复；外部预持锁触发 `PN030` | `PN044` 扫描所有全局 `deadlock_states`；`PN005` 未剔除全局死锁；`PN030` 未建模调用前已持有锁。 |
| **FP-C5** | `--spec` 名称子串匹配与 `eval_eg_fair` 强连通约束（`eval_ctx.rs:360-402`、`ctl.rs:341`） | `"t1"` 误匹配 `"t10"`；`AF_fair` 误报 | `UnitRef`/`ResRef`/`PlaceRef` 按 `contains` 子串匹配；`eval_eg_fair` 对路径前缀也要求避开 Compassion 剪枝状态，低估 `EG_fair` 从而翻转为 `AF_fair` 误报。 |

---

## 3. 漏报（False Negative）来源全览

### 3.1 MIR 前端与 k-CFA 指针分析（`src/frontend/`, `src/memory/`）

| 编号 | 机制与源码位置 | 漏报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FN-F1** | **仓库根目录 `pn.toml` 正则存在 `'r...'` 前缀笔误**（`pn.toml:32-60`） | 在仓库根目录直接运行时，`std::thread`、`Condvar`、`mpsc`、`atomic::load/store` 全部失配 | 单引号字符串内的 `'rstd::thread...'` 将字母 `r` 作为字面字符编译进正则，覆盖了代码内正确的默认值。 |
| **FN-F2** | **`UnknownModel` 不建模 `&mut` 参数写入**（`src/memory/pta/model/unknown.rs:4-5, 29-42`） | 放入 `Vec`/`HashMap`/`mem::swap` 等容器后的锁/裸指针丢失别名 | 外部调用对 `&mut self` 的写入未生成 `Store` 约束，跨容器传递的并发资源在 PTA 中彼此隔离。 |
| **FN-F3** | **`AtomicPtrStoreModel` 语义错误 & `AtomicPtr::load/swap` 缺失**（`src/memory/pta/model/atomic.rs:33-42`） | 经 `AtomicPtr` 在线程间发布裸指针的数据竞争漏报 | `AtomicPtr::store` 生成 `Copy { dst: arg0, src: arg1 }`（写入临时引用局部变量而非 `*arg0`），且 `load`/`swap`/`compare_exchange` 未建模。 |
| **FN-F4** | **`expand_aggregate_copy` 路径倒序与忽略解引用**（`src/memory/pta/builder.rs:590-621`） | 嵌套结构体、元组或解引用聚合体拷贝丢失指向关系 | 拼接 `src` 前缀时调用 `src_prefix.rev()` 使嵌套字段路径反序；源含 `Deref` 时未解引用；跳过元组与投影左值。 |
| **FN-F5** | **`leaf_field_paths` 跳过 `enum`/`union`/`Coroutine`**（`src/memory/pta/typeutil.rs:50-78`） | `Option<Arc<Mutex<T>>>` 或枚举包装的锁/指针按值移动时丢失内部域 | 枚举与协程类型落入 `_ => out.push(path)` 分支，未扁平化内部变体字段。 |
| **FN-F6** | **`std::sync::Mutex::lock().unwrap()` 跨 `.await` 漏登记投影卫兵**（`src/frontend/blocking.rs:423-461`） | 标准库 `MutexGuard` 经 `.unwrap()` 存入协程状态后漏掉 `Drop` 释放或 `PN040` | `lock()` 返回 `LockResult` 而非卫兵；后续 `Result::unwrap()` 写入协程状态字段时被 `destination.projection.is_empty()` 条件跳过。 |
| **FN-F7** | **`Assert` 结尾的基本块丢弃全部 `SharedMemAccess`**（`mir_to_cir.rs:1201-1202`） | 与算术溢出/数组边界检查处于同一基本块的裸指针读写被静默擦除 | 前端设置 `skip_stmts = matches!(bb.terminator.kind, TerminatorKind::Assert { .. })`，而 `OptLevel::No` 下几乎所有算术/索引块均以 `Assert` 结尾。 |
| **FN-F8** | **Unwind / Cleanup 路径未接通**（`callback.rs:614-618`、`mir_to_cir.rs:2071-2077`、`plugin.rs:1439-1514`） | Panic 栈展开期间在 `Drop` 中二次加锁或释放 `Sender` 的缺陷漏报 | `unwind_enabled_compat()` 硬编码返回 `false`；前端仅保留部分 `unwind` 字段且抑制 cleanup 内 `ChannelClose`；`pn-model` 未在调用/加锁处连出任何向 `unwind` 块迁移的边。 |
| **FN-F9** | **按 `DefId` 对泛型函数单态化去重**（`mir_to_cir.rs:68, 86-88`） | 传入不同闭包/不同类型的泛型函数仅分析第 1 个单态化实例 | `seen_defs.insert(def_id)` 丢弃后续单态化 `Instance`，漏掉其余具体闭包/特质实现里的并发原语。 |
| **FN-F10** | **间接调用与动态分发覆盖有限**（`callgraph.rs:119-223`、`pta/builder.rs:481-527`、`analysis.rs:383-407`） | `dyn Trait`（非 `Fn*`）虚表方法、泛型函数指针或多跳间接调用漏报 | 仅支持 `FnPtr` 与 `Fn`/`FnMut`/`FnOnce`，且最多执行 1 轮调用图展开 + 2 轮求解器推导，跳过非本地或泛型函数项。 |
| **FN-F11** | **`BlockingCollector` 单路径返回 & 识别器覆盖不足**（`blocking.rs`、`ownership.rs`） | 条件分支选择锁、`&Condvar`、`parking_lot::Condvar`、`ptr::read`、`IndexMut` 漏识别 | `resolve_guard_receiver` 命中首个链即返回；`is_ptr_read` 匹配带 `::<` 的路径（`def_path_str` 不含泛型参数故永假）；`is_arc_or_rc_clone` 忽略 `core::clone`；`Condvar` 仅查无引用裸 `std::sync::Condvar`。 |
| **FN-F12** | **复合结构体多自定义 `Drop` 仅取首个 & 深度上限 3**（`mir_to_cir.rs:2214-2231`、`callgraph.rs:569`） | 第 2 个及以上字段上的局部自定义 `Drop::drop` 锁操作漏报 | 循环发现首个局部析构器即 `return`，且忽略外部依赖 crate 中的析构器。 |
| **FN-F13** | **共享内存与原子/通道/异步 API 覆盖缺口** | 非裸指针共享写（直接 `static mut`、`ptr::read/write`、`NonNull`、`UnsafeCell`、`Call` 实参解引用）、`compare_exchange_weak`/`fence`/`fetch_update`、`Semaphore::acquire_many(n)`（硬编码 1）、`crossbeam::channel`/`flume`/`broadcast`/`watch`、`CancelUnsafeIo` 仅 5 个 API、>32 个闭包捕获字段、以及 `::tests::`/`::fmt::`/`serialize` 或外部 crate 内部并发逻辑 | 上述路径在前端阶段未生成对应 CIR 节点或被过滤规则跳过。 |

### 3.2 Petri 网建模层（`crates/pn-model/`）

| 编号 | 机制与源码位置 | 漏报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FN-M1** | **`conservative_unknown_alias` 完全未生效**（`alias_unifier.rs:27`、`cir.rs:104-108`） | 指针分析未覆盖或返回空集合的共享锁/原子/裸指针默认**乐观不别名** | `unify_alias_keys` 忽略 `_conservative_on_empty`；`PointsToIndex::may_alias` 两分支均返回 `false`。 |
| **FN-M2** | **锁/条件变量/通道仅取首个 alias 匹配**（`sync_locks.rs:145`、`tokio_async.rs:238`、`condvar_sync.rs:194`、`channels.rs:301`） | 多目标 may-alias 场景（如条件选锁 `if c { &m1 } else { &m2 }`）漏掉第 2 个目标竞争 | 使用 `.find_matches(...).into_iter().next()` 只取首个资源，未像 `AtomicModel`/`SharedMemModel` 那样扇出非确定分支。 |
| **FN-M3** | **`Condvar` 初始 token=1 & 单阶段 `Barrier` 不重置 & `OnceCall` 无闭包体** | `std::sync::Condvar` 丢失唤醒/未通知等待漏报；第 2 轮 `Barrier` 死锁漏报；`Once` 重入死锁漏报 | `Condvar` 初值 `1` 掩盖了首次缺失通知；`Barrier` 使用 `Read(parties)` 不消耗令牌；`OnceCall` 原子步过，未展开初始化闭包体。 |
| **FN-M4** | **摘要 `Mutex` 容量 2 & `sync_channel(0)` 钳位 1**（`sync_locks.rs:72`、`channels.rs:61`） | 集合内**同一个**元素上的 2 线程 AB-BA/自死锁或零容量交会通道死锁漏报 | 容量 `2` 允许两线程同时持同一把摘要互斥锁；交会通道容量 `1` 允许无接收方先发 1 条。 |
| **FN-M5** | **单实例并发闭包 & `AsyncTimeout` 未入可取消集**（`plugin.rs:342-360, 702`） | 同一工作闭包被 spawn 两次时的自竞争漏报；`timeout` 内的 `PN042` 漏报 | `FuncStart(cap=1)` 无法实例化同一闭包的两个并行副本；`prepare_select_cancellable_resources` 未将 `AsyncTimeout::inner_func` 纳入 `cancellable_funcs`。 |
| **FN-M6** | **`UncommittedEffect` 漏掉子协程挂起与 `AcquireTry` 挂起**（`plugin.rs:1664-1688`） | 副作用在父分支而 `.await` 在子函数或仅 `Mutex::lock().await` 时漏报 `PN042` | 仅检查本函数体是否含 `SuspendAwait`/`TimerWait`/`WaitPark`。 |
| **FN-M7** | **缺少 `RuntimeWorkerPool` & 通道 `pair_key`/闭通道/默认静默降级** | Tokio/Rayon 线程池耗尽死锁、`ChannelClosed` 发送错误、未解析 `Join` 漏报 | 尚未对执行器工作线程数建模；`ChannelClosed` 未连线；未知原语与未解析 `Join` 静默降级为 `NoopControl` 且极少调用 `db.push_warning`。 |
| **FN-M8** | **`--timer-order` 时间语义简化 & `Relaxed` RMW 不入写缓冲** | 顺序 `sleep` 累加超时、主任务前置定时器及 `Relaxed` RMW 弱内存发布漏报 | `--timer-order` 比较单次字面时长而非累计墙钟截止时间，`main` 前置定时器置 `pre_armed=true` 而未武装；`StoreBuffer` 仅拦截 `AtomicOpKind::Store`；`CoroutineDrop` 多释放路径并行放行 `func_end`。 |

### 3.3 状态空间引擎、检测器与报告层（`pn-engine/`, `pn-check/`, `pn-report/`）

| 编号 | 机制与源码位置 | 漏报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FN-E1** | **`state_limit` 截断与并行 ID 空洞**（`explore.rs:393, 572`） | 大状态空间下深层死锁/竞争/时序违例漏报；并行模式提前触发截断 | 默认上限 `50_000`；并行探索在 `try_insert` 前递增 `next_id`，并发冲突浪费 ID 导致尚未存满 `limit` 即提前置 `truncated = true`。 |
| **FN-E2** | **弱饱和容量丢令牌 & `Weight == 0` 边界**（`explore.rs:122, 295-317`） | 上界溢出的重释放/写缓冲丢失，无法检测缓冲区超限 | 超出 `cap` 时静默饱和截断；`BroadcastTo` 不检验目标容量上限。 |
| **FN-E3** | **静态 POR 破坏分支时序（CTL）与强周期条件（LTL）**（`por.rs`、`explore.rs:407-466`） | 开启 `--por` 时 `PN003`/`PN005`/`PN006` 或 LTL 活性环可能漏报 | `StaticPor` 未实现分支时间 C4 条件；`all_hit_existing` 为弱 BFS 环条件且结合 Sleep-set 会剪除成环边（注意：`callback.rs` 在 `Deadlock`/`Starvation`/`Async` 模式下仍允许 `--por` 开启）。 |
| **FN-C1** | **`PN041` 未实现 & `PN001` 抑制 `PN002` & `PN003` 单证过滤**（`detectors.rs:393, 478, 533`） | 存在任意全局死锁时 `PN002`（以及同含全局死锁的 `PN003`）漏报；闭通道发送漏报 | `PN041` 仅定义枚举未发射；命中 `deadlock_states` 直接跳过 `PN002`；`PN002` 找到首个 `ContendWait` 即 `break`；`PN004` 忽略写者优先 RwLock 读-读重入。 |
| **FN-C2** | **`EvalContext` 单次访问 BFS 覆盖替代持锁路径**（`eval_ctx.rs:196-321`） | 多路径汇聚到同一状态时，第 2 条路径携带的锁漏报 `PN004` / `PN040` | `held_locks[d]` 仅记录 BFS 首次到达时的锁集合。 |
| **FN-C3** | **`PN044` 仅扫全局死锁 & `PN020`/`PN030` 覆盖局限**（`detectors.rs`、`trace_automata.rs`） | 局部通道挂起（有其他活跃任务）、多组原子违例、SB/LB 弱内存、跨线程释放漏报 | `PN044` 只检查 `deadlock_states`；`AsyncAwaitAV` 忽略 `CombinatorBranch`；`WeakMP` 仅检查 2 线程 MP；`PN030` 的 `O(lock)` 不区分执行单元与重入次数。 |
| **FN-C4** | **`ltl.rs` 与 `ctl.rs` 时序引擎缺陷与硬上限**（`ltl.rs:452, 197`、`ctl.rs:59-100`） | `G(a U X(b))` 漏报；Fair SE-LTL / Fair-CTL 误剪枝；超限自定义 `--spec` 被跳过 | `satisfies_trivial` 未将 `Nnf::X` 加入 `old` 集合；Compassion 按节点而非边剪枝；GBA >512 状态、>48 个 `U`/`F`、>64 ptLTL 子公式或混合过去/将来算子会跳过验证（仅输出警告）。 |
| **FN-R1** | **Foata 反例精化重排跨库所关键步**（`refiner.rs:128-160`） | `report.txt`/`report.html` 中的 `AsyncAwaitAV`/`WeakMP` 反例顺序失真且 state ID 断档 | `commute_for_min_switches` 仅基于 Petri 网库所静态独立性交换相邻步，既未更新 `from_state`/`to_state`，也可能重排涉及其它资源库所的关键因果事件。 |

---

## 4. 误报 / 漏报快速诊断与调优指南

当怀疑检测结果存在误报或漏报时，建议按以下顺序排查：

| 现象 | 首选诊断命令 / 参数 | 排查要点 |
| --- | --- | --- |
| 怀疑分支不可行导致**死锁/竞争误报** | `--viz-cir --viz-petrinet` | 检查 `cir.txt` 中对应 `Switch` 是否有 `predicate_guard`，以及是否属于 `Select` 的 `ExternalReady`、多 `Return` 块或循环内 `OrderingSeg`。 |
| 怀疑两把独立锁/指针**误合并（误报）** | `--viz-pointsto -m pointsto` | 查看 `points_to_report.txt`，确认是否触发了 `type_param_groups` 同类型参数合并、工厂函数上下文不敏感堆合并或 `Index` 容器折叠。 |
| 怀疑 `--timer-order` 引入的**误报/漏报** | 对比关闭 `--timer-order` 的结果 | 检查是否因通道满/`Barrier`/`RwLock` 写等待未重置 `TimerEpoch`，或循环内 `Interval::tick` 恒为 0ns。 |
| **深度死锁或竞争漏报**，或 `summary.json` 显示 `truncated: true` | `--state-limit 0 --threads 4`（或 `--por` 仅限纯全局死锁） | 消除 `50_000` 状态上限截断；注意不要在 `DataRace`/`CTL`/`Starvation` 下同时依赖 `--por`。 |
| **函数/库代码未进入模型（漏报）** | `--full --viz-callgraph` | 检查 `callgraph.dot` 是否缺失动态分发目标、外部 crate 封装或被 `should_ignore_function` 过滤的函数。 |
| 标准库并发 API **全部未识别（大量漏报）** | 检查工作目录是否存在 `pn.toml` | 若在仓库根目录运行，显式指定无误写正则的自定义 `--config` 或修复本地 `pn.toml` 中的 `'r...'` 前缀。 |
| 怀疑 net 约简误删 `--spec` 库所 | `--no-reduce --viz-petrinet` | 对比 `petrinet_raw.dot` 与 `petrinet.dot`，确认被引用 `Control` 库所是否被 `PropertyPreservingReducer` 融合消除。 |
