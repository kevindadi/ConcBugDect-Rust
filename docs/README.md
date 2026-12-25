# ConcBugDect-Rust Documentation

> Language: **English** | [简体中文](zh-CN/README.md)

ConcBugDect-Rust is a static concurrency bug detector and temporal model checker for Rust. It uses a `rustc_private` compiler driver frontend to extract a Concurrency Intermediate Representation (`CirProgram`) and whole-program points-to index (`PointsToIndex`), compiles concurrency primitives into a bounded Place/Transition (P/T) Petri net in a compiler-independent backend, applies property-preserving net reduction, partial-order reduction (POR), and linear-programming (LP) state-equation pruning, and verifies structural, temporal (`CTL`/`Fair-CTL`/`SE-LTL`/`ptLTL`), and trace-automata properties over the reachable state graph.

## Navigation by Role

- **Users & Triage**: Start with [README.md](../README.md) for build and CLI quick-start instructions; when investigating unexpected warnings or missed bugs, consult Section 4 of [False Positives & Negatives](false-positives-and-negatives.md).
- **Overall Architecture & Pipeline**: Read [Architecture & Pipeline](architecture.md) for the two-tier isolation boundary (`src/` vs `crates/`), `PTACallbacks` execution stages, configuration, and output artifacts.
- **MIR Extraction & Pointer Analysis**: Read [MIR Frontend & k-CFA Pointer Analysis](mir-frontend-and-pta.md).
- **IR & Petri Net Templates**: Read [IR & Petri Net Modeling](petri-net-modeling.md).
- **Engine, Model Checking & Reporting**: Read [Verification Engine, Detectors & Reporting](verification-and-reporting.md).
- **LLM / AI Coding Agents**: Start with root [AGENTS.md](../AGENTS.md), then drill into [src/AGENTS.md](../src/AGENTS.md) and [crates/AGENTS.md](../crates/AGENTS.md).

## Document & Diagram Index

| Document / Diagram | Core Topics |
| --- | --- |
| [architecture.md](architecture.md) | Two-tier boundary (`src/` vs `crates/`), `PTACallbacks` dataflow, `PnConfig`, `DiagnosticDb`, output artifacts |
| [mir-frontend-and-pta.md](mir-frontend-and-pta.md) | `CallGraph`, `CoroutineLayoutResolver`, Tokio Future provenance, `BlockingCollector`, k-CFA PTA & summary resources |
| [petri-net-modeling.md](petri-net-modeling.md) | `pn-ir` types (`CirProgram`/`CompiledNet`), `pn-model` plugin priority order, primitive Petri net templates & capacities |
| [mir-to-petrinet-semantics.md](mir-to-petrinet-semantics.md) | Formal two-stage $\llbracket \text{MIR} \rrbracket_{\text{CIR}} \to \llbracket \text{CIR} \rrbracket_{\text{Net}}$ translation semantics, firing rule, `CIR001`–`NET008` contracts & conformance suite |
| [verification-and-reporting.md](verification-and-reporting.md) | `CompactMarking`, net reduction, `StaticPor`, Farkas/`microlp`, CTL/LTL/ptLTL/DFAs, `PN001`–`PN050`, `--spec` DSL, Foata refinement |
| [false-positives-and-negatives.md](false-positives-and-negatives.md) | Untimed P/T soundness baseline plus exhaustive source-cited **FP** & **FN** root causes and triage guide |
| [diagrams/architecture.mmd](diagrams/architecture.mmd) | High-level two-tier architecture diagram (Mermaid) |
| [diagrams/pipeline-dataflow.mmd](diagrams/pipeline-dataflow.mmd) | End-to-end `PTACallbacks::analyze_with_pta` execution flow (Mermaid) |
| [diagrams/frontend-pta.mmd](diagrams/frontend-pta.mmd) | Frontend CallGraph, k-CFA PTA, and MIR-to-CIR lowering flow (Mermaid) |
| [diagrams/petri-templates.mmd](diagrams/petri-templates.mmd) | Templates for write-preferring `RwLock`, `select!` cancellation, and channel EOF (Mermaid) |
| [diagrams/verification-engine.mmd](diagrams/verification-engine.mmd) | Reduction, state exploration, model checking, and reporting pipeline (Mermaid) |
| [roadmap-pt-soundness.md](roadmap-pt-soundness.md) | Track A: Pure untimed P/T net MIR translation completeness roadmap (CI probe-checked) |
| [roadmap-sound-refinement-and-detectors.md](roadmap-sound-refinement-and-detectors.md) | Track B: Sound abstract refinement & extended async/protocol detectors roadmap (CI probe-checked) |
