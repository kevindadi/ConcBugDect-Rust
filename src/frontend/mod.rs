//! Compiler frontend extracting `pn_ir::MirCir` and `pn_ir::DiagnosticDb` from `rustc` MIR.

pub mod api_regex;
pub mod blocking;
pub mod callgraph;
pub mod coroutine_layout;
pub mod mir_to_cir;
pub mod mir_utils;

pub use api_regex::KeyApiRegex;
pub use callgraph::{CallGraph, CallGraphNode, InstanceId};
pub use mir_to_cir::extract_mir_cir;
