//! Formal verification, temporal model checking, structural analysis, and concurrency bug
//! detection backend (`pn-check`).
//!
//! # Module Overview
//! Pure Rust (zero `rustc_private` dependencies) analysis layer over [`crate::ir::CompiledNet`]
//! and [`crate::engine::CsrStateGraph`]:
//! - [`algebraic`]: Farkas P/T-semiflows, structural token-pump LP, and relaxed state-equation
//!   reachability pruning.
//! - [`symbolic`]: Ordinary-net minimal Siphon/Trap deadlock verification over cyclic closure
//!   `N*` with restart-exclusivity soundness checking.
//! - [`ast`] & [`dsl`]: Unified temporal specification AST and `winnow` parser/validator for
//!   `INV:`, `CTL:`, `LTL:`, and `FAIR(...)` formulas.
//! - [`eval_ctx`]: Precomputed state/step atomic-proposition evaluator, multi-path lock
//!   tracking, exact path lock replay, and custom-spec observable extraction.
//! - [`ctl`], [`ltl`], & [`ptltl`]: Fair-CTL fixpoint checker, State-Event Fair-LTL GPWV GBA
//!   checker with edge-level Compassion pruning, and aligned bit-packed past-time monitor.
//! - [`trace_automata`]: Parametric flat-array DFA detectors for AV1/AV2/AV3, cross-`.await`
//!   atomicity interruptions, and weak-memory message-passing hazards.
//! - [`detectors`]: Parallel `PN001`–`PN050` detector suite and custom specification runner.
//! - [`cegar`]: Lazy-predicate counterexample feasibility replay (finite and lasso traces).

pub mod algebraic;
pub mod ast;
pub mod cegar;
pub mod ctl;
pub mod detectors;
pub mod dsl;
pub mod eval_ctx;
pub mod ltl;
pub mod ptltl;
pub mod symbolic;
pub mod trace_automata;
pub mod unipn_traits;

pub use algebraic::{
    PSemiflow, PruneVerdict, StateEquationPruner, TSemiflow, TokenPump,
    are_places_mutually_exclusive, detect_token_pumps, p_semiflows, prove_pair_unreachable,
    t_semiflows,
};
pub use ast::{
    AtomPred, CmpOp, CtlFormula, FairnessConstraint, LtlFormula, PlaceRef, ResRef, SpecFormula,
    TraceKind, TraceStep, TransFilter, UnitRef, WitnessTrace,
};
pub use cegar::{find_spurious_predicates, find_spurious_predicates_with_initial};
pub use ctl::{CtlCheckResult, check_ctl, try_check_ctl};
pub use detectors::{
    BlockedUnitSnapshot, CheckConfig, CheckFinding, CheckMode, CheckReport, CheckStats,
    FindingKind, Severity, SpanLabel, VerificationBasis, run_checks,
};
pub use dsl::{DslParseError, parse_spec, parse_spec_named};
pub use eval_ctx::{EvalContext, collect_spec_observables};
pub use ltl::{LtlCheckResult, check_ltl};
pub use ptltl::{PtLtlMonitor, check_globally_past};
pub use symbolic::{SymbolicDeadlockVerdict, analyze_deadlock_structurally};
pub use trace_automata::{AtomicityPattern, AtomicityWitness, find_atomicity_violations};
pub use unipn_traits::{
    MicroLpSolver, PnCtlChecker, PnLtlChecker, PnPastLtlChecker, SiphonTrapProver,
};
