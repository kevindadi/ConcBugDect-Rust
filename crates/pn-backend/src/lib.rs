//! Pure-Rust formal analysis backend for `ConcBugDect-Rust`.
//!
//! # Architectural Isolation
//! This crate intentionally has zero `rustc_private` dependencies. All
//! compiler-specific information crosses the boundary serialized inside
//! [`ir::CirProgram`] and [`ir::DiagnosticDb`].
//!
//! # Submodules
//! - [`ir`]: Concurrency IR (`CirProgram`), `DiagnosticDb`, `CompiledNet`
//!   backed by [`unipn::Net<ir::ConcBugSchema>`], and UniPN typed node labels.
//! - [`model`]: Alias resource planning, modular function summaries, and
//!   concurrency primitive lowering plugins.
//! - [`engine`]: Compact marking storage, CSR reachability state graph,
//!   static partial-order reduction (POR), and property-preserving net reduction.
//! - [`check`]: Structural linear algebra, LP pruning, Siphon/Trap prover,
//!   lazy predicate CEGAR, CTL/LTL/ptLTL/automata checkers, and `PN001`–`PN050` detectors.
//! - [`report`]: Counterexample refinement, terminal/HTML/SARIF/DOT rendering.
//! - [`unipn_bridge`]: UniPN v0.5 discrete LPN/Data lifting, external codecs,
//!   and built-in backend verification helpers.

pub mod check;
pub mod engine;
pub mod ir;
pub mod model;
pub mod report;
pub mod unipn_bridge;

pub use ::unipn;
