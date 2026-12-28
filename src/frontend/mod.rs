//! Compiler frontend extracting `pn_backend::ir::CirProgram` and `pn_backend::ir::DiagnosticDb` from `rustc` MIR.

pub mod api_regex;
pub mod blocking;
pub mod callgraph;
pub mod coroutine_layout;
pub mod crate_scope;
pub mod mir_to_cir;
pub mod mir_utils;
pub mod shared_mem;

pub use api_regex::KeyApiRegex;
pub use callgraph::{CallGraph, CallGraphNode, InstanceId};
pub use crate_scope::CrateExpansionPolicy;
pub use mir_to_cir::extract_mir_cir;
pub use shared_mem::{SharedMemEvent, SharedMemRecognizer, SharedMemRecognizerRegistry};
