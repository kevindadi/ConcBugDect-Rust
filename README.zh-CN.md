# ConcBugDect-Rust

> Language: [English](README.md) | **简体中文**

ConcBugDect-Rust 是面向 Rust 的静态并发缺陷检测器与时序模型检验工具。工具以 `rustc_private` 驱动提取 MIR 控制流与全程序 k-CFA 指针指向信息（`CirProgram` + `PointsToIndex`），应用模块化函数摘要并将并发原语编译为有界 Place/Transition（P/T）Petri 网，经保性质约简、性质敏感偏序约简、线性规划剪枝、结构化 Siphon/Trap 死锁证明与轻量级惰性谓词 CEGAR 精化后探索可达状态图，支持死锁、数据竞争、原子性违例、异步隐患及自定义时序规约验证，并提供 `pn` 驱动与 `cargo pn` 子命令。

## 核心架构

```mermaid
flowchart LR
    SRC["Rust Crate / MIR"] -->|"src/ (rustc_private)"| CIR["pn-ir (CirProgram + PointsToIndex)"]
    CIR -->|"pn-model (7 PrimitiveModel)"| NET["CompiledNet"]
    NET -->|"pn-engine (Reduce / POR / BFS)"| SG["CsrStateGraph"]
    SG -->|"pn-check (LP / CTL / LTL / ptLTL / DFA)"| FIND["PN001-PN050 Findings"]
    FIND -->|"pn-report (Foata / ariadne)"| OUT["text / html / sarif / json / slice.dot"]
```

- **编译器前端（`src/`）**：`pn`（`RUSTC_WRAPPER`）、`cargo-pn`、`PTACallbacks`、`frontend/`（`CallGraph`、协程状态布局、Tokio Future 溯源、`BlockingCollector`）与 `memory/`（k-CFA Andersen PTA）。
- **分析后端（`crates/`）**：`pn-ir`（IR 与诊断库）、`pn-model`（基于 PTA `AllocId` 的无传递折叠资源规划、模块化 `Pure`/`OpaqueWrapper`/`InlineLeaf`/`InlineGraph` 摘要与 7 个建模插件）、`pn-engine`（位压缩标记、净网约简、`PorMode` C0–C4/C3 环路条件静态 POR 与并行探索）、`pn-check`（P-半流/LP 剪枝、Siphon/Trap 死锁证明、惰性 CEGAR、时序引擎与带 `VerificationBasis` 标注的检测器）、`pn-report`（Foata 反例精化、离线 `report.html`、SARIF 2.1.0 等）。

## 支持原语与检测规则

- **同步并发**：`std::sync::{Mutex, RwLock, Condvar, Barrier, Once, OnceLock}`、`parking_lot`、`spin`、`std::thread::{spawn, scope}`、`rayon`、`mpsc` 通道、`std::sync::atomic::Atomic*` 及裸指针。
- **Tokio 异步**：`tokio::spawn`、`JoinHandle`、`tokio::join!`、`tokio::select!`（含中段取消与 `CoroutineDrop`）、`tokio::time::{sleep, interval, timeout}`（可选 `--timer-order`）及 `tokio::sync::{Mutex, RwLock, Semaphore, Notify, mpsc, oneshot}`。

| 规则码 | 缺陷类别 | 默认模式 |
| --- | --- | --- |
| `PN001`–`PN004` | 全局死锁、环路死锁、局部死锁、重入加锁（`DoubleLock`） | `deadlock`, `all` |
| `PN005` / `PN006` | 条件变量 / `Notify` 丢失唤醒（`LostWakeup`）、公平性饥饿 | `deadlock` / `starvation`, `all` |
| `PN010` / `PN020` / `PN030` | 数据竞争（裸指针及 `Cell`/`RefCell`/`Rc`/`ptr::*`）、`AV1`–`AV3`/跨 `.await`/SC `WeakMP` 原子性违例、次序违例 | `datarace` / `atomic` / `order`, `all` |
| `PN040`–`PN044` | 跨 `.await` 持有同步锁、已关闭通道发送/死锁、`select!` 取消安全、异步内阻塞调用、孤儿 `Sender` 关闭挂起 | `async`, `all` |
| `PN050` | 自定义时序规约违例（`--spec "INV: !deadlocked"` / `CTL:` / `LTL:` / `FAIR(...) =>` / `#[pn::spec]`） | `check` 或指定 `--spec` |

## 环境构建与快速开始

工具链已固定在 [`rust-toolchain.toml`](rust-toolchain.toml)（`nightly-2026-11-30`，需 `rustc-dev` 与 `rust-src` 组件）：

```bash
cargo build --bin pn --bin cargo-pn
# 或安装到 PATH
cargo install --path .
```

> 运行依赖 `rustc_private` 动态库：Linux 设置 `LD_LIBRARY_PATH="$(rustc --print sysroot)/lib"`，macOS 设置 `DYLD_LIBRARY_PATH`，Windows PowerShell 将 `$(rustc --print sysroot)\bin` 加入 `PATH`（`cargo pn` 及批量脚本会自动处理）。

```bash
# 分析指定 Cargo crate（支持多格式输出与 --por / --timer-order / --spec）
cargo pn -p my_crate -m all --por --timer-order --format text,html,sarif
cargo pn -p my_crate -m check --spec "INV: !deadlocked"

# 批量检测 bench 目录（Linux/macOS 使用 detect.sh，Windows 使用 detect.ps1）
./detect.sh bench/tokio-async -m all --pn-analysis-dir=tmp/tokio
.\detect.ps1 bench\tokio-async -m all --pn-analysis-dir tmp\tokio
```

常用调试选项：`--state-limit <N>`（`0` 不限）、`--threads <N>`、`--no-reduce`、`--no-state-eq-prune`、`--no-summaries`、`--cegar-iters <N>` / `--no-cegar`、`--symbolic-check`、`--full`、`--viz-cir` / `--viz-petrinet` / `--viz-stategraph` / `--viz-pointsto`、`--stop-after <STAGE>`。产物默认输出至 `<pn-analysis-dir>/<crate_name>/`（`report.txt`、纯离线 `report.html`、`report.sarif`、`incident_<k>_slice.dot`、`summary.json`）。

## 测试验证

```bash
# 后端 5 个纯 Rust crate 单元测试（无需 rustc_private 运行时库）
cargo test -p pn-ir -p pn-model -p pn-engine -p pn-check -p pn-report

# 前端库单测与端到端回归测试（需配置 sysroot 动态库路径）
cargo test --lib
cargo test --test regression -- --nocapture
```

## 文档与 AI Agent 指南

- **架构与设计文档**：[docs/README.md](docs/zh-CN/README.md)（包含 [总体架构](docs/zh-CN/architecture.md)、[MIR 与 PTA 前端](docs/zh-CN/mir-frontend-and-pta.md)、[Petri 网建模](docs/zh-CN/petri-net-modeling.md)、[验证引擎与报告](docs/zh-CN/verification-and-reporting.md)、[误报与漏报分析](docs/zh-CN/false-positives-and-negatives.md) 及 `docs/diagrams/*.mmd`）。
- **LLM 协同指南**：[AGENTS.md](AGENTS.md)、[src/AGENTS.md](src/AGENTS.md)、[crates/AGENTS.md](crates/AGENTS.md)。
- **真实世界缺陷基准**：[bench/real-bugs/README.md](bench/real-bugs/README.md) — 39 个真实世界并发缺陷（可执行入口二进制 driver：31 个核心用例、8 个拓展用例）的严格审计评测结果（核心 `25/31` `DETECTED_CLEAN`、`2` `DETECTED_NOISY`、`4` `MISSED`、`0` 错误/超时）与诚实局限分析。
- **指针分析（PTA）基准套件**：[bench/pta/README.md](bench/pta/README.md) — 23 个零外部依赖独立基准（覆盖域敏感、k-CFA 上下文敏感、所有权/值流、容器与摘要抽象、间接/虚调用、求解器扩展性 6 大维度），内置 `cir.json` RoaringBitmap 精度/完备性评测与优化前后对比工具（`k = 0, 1, 2`）。
- **基准样例产物索引**：[bench/README.md](bench/README.md) — 全部 47 个核心可执行基准样例的预生成 DOT 图（`callgraph.dot`、`petrinet*.dot`、`stategraph.dot`、`incident_*_slice.dot`、本地 `mir/*.dot`）与多格式检测报告（`report.{txt,html,sarif,json}`、`cir.txt`、`points_to_report.txt`），以及 `bench/real-bugs/` 和 `bench/pta/` 子基准套件索引。

License: [MIT](LICENSE)
