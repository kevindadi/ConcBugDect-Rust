# ConcBugDect-Rust 文档中心

> Language: [English](../README.md) | **简体中文**

ConcBugDect-Rust 是面向 Rust 的静态并发缺陷检测器与时序模型检验工具。它以 `rustc_private` 编译器驱动为前端提取并发中间表示（`CirProgram`）与全程序指针指向信息（`PointsToIndex`），在编译器无关的后端将其降维编译为有界 Place/Transition（P/T）Petri 网，利用结构约简、部分序约简（POR）、线性规划（LP）状态方程剪枝与可达状态图探索，执行结构性质检查、CTL/Fair-CTL/SE-LTL/ptLTL 时序验证以及跟踪自动机检测。

## 按角色快速导航

- **工具使用者 / 诊断排查**：先读 [README.md](../../README.zh-CN.md) 了解构建与命令行用法；遇到疑难告警或漏检时，直接查阅 [误报与漏报分析（False Positives & Negatives）](false-positives-and-negatives.md) 的第 4 节调优指南。
- **核心架构与编译管线**：阅读 [总体架构与数据流](architecture.md)（含分层边界、`PTACallbacks` 全链路、配置与产物清单）。
- **MIR 提取与指针分析**：阅读 [MIR 前端与 k-CFA 指针分析](mir-frontend-and-pta.md)。
- **IR 与 Petri 网建模模板**：阅读 [IR 与 Petri 网并发建模](petri-net-modeling.md)。
- **状态空间、时序逻辑与报告**：阅读 [验证引擎、检测器与报告生成](verification-and-reporting.md)。
- **LLM / AI Coding Agent**：从根目录 [AGENTS.md](../../AGENTS.md) 入手，并按修改范围参阅 [src/AGENTS.md](../../src/AGENTS.md) 与 [crates/AGENTS.md](../../crates/AGENTS.md)。

## 文档与图表索引

| 文档 / 图表 | 核心内容 |
| --- | --- |
| [architecture.md](architecture.md) | 2 层解耦架构（`src/` vs `crates/`）、`PTACallbacks` 执行流水线、`PnConfig` 与输出产物 |
| [mir-frontend-and-pta.md](mir-frontend-and-pta.md) | `CallGraph`、`CoroutineLayoutResolver`、Tokio Future 溯源、`BlockingCollector`、k-CFA PTA 与摘要资源标记 |
| [petri-net-modeling.md](petri-net-modeling.md) | `pn-ir` 数据模型（`CirProgram`/`CompiledNet`）、`pn-model` 插件优先级与各类并发原语 Petri 网模板 |
| [verification-and-reporting.md](verification-and-reporting.md) | `CompactMarking`、保性质约简、静态 POR、Farkas/`microlp`、CTL/LTL/ptLTL、`PN001`–`PN050`、`--spec` DSL、Foata 精化与多格式输出 |
| [false-positives-and-negatives.md](false-positives-and-negatives.md) | 无时间 P/T 网 Soundness 边界，以及全链路所有已知 **误报（FP）** 与 **漏报（FN）** 根因与源码定位 |
| [diagrams/architecture.mmd](../diagrams/architecture.mmd) | 总体双层架构图（Mermaid） |
| [diagrams/pipeline-dataflow.mmd](../diagrams/pipeline-dataflow.mmd) | `PTACallbacks::analyze_with_pta` 端到端数据流图（Mermaid） |
| [diagrams/frontend-pta.mmd](../diagrams/frontend-pta.mmd) | 前端 CallGraph、k-CFA PTA 与 MIR→CIR 降低流程图（Mermaid） |
| [diagrams/petri-templates.mmd](../diagrams/petri-templates.mmd) | 写者优先 `RwLock`、`select!` 取消、通道 EOF 与弱内存 `StoreBuffer` 模板图（Mermaid） |
| [diagrams/verification-engine.mmd](../diagrams/verification-engine.mmd) | 约简、状态探索、模型检验与报告输出流程图（Mermaid） |
| [roadmap-pt-soundness.md](../roadmap-pt-soundness.md) | Track A：纯无时间 P/T 网 MIR 翻译完备性路线图（CI 自动探针检查） |
| [roadmap-sound-refinement-and-detectors.md](../roadmap-sound-refinement-and-detectors.md) | Track B：Sound 抽象精化与扩展异步/协议检测器路线图（CI 自动探针检查） |
