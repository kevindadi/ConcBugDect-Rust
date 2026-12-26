//! Unified temporal-logic and witness-trace Abstract Syntax Tree (AST).
//!
//! Defines the shared proposition and formula types consumed across the specification DSL
//! parser ([`crate::dsl`]), branching-time CTL/Fair-CTL checker ([`crate::ctl`]), linear-time
//! SE-LTL checker ([`crate::ltl`]), past-time monitor ([`crate::ptltl`]), and built-in
//! concurrency bug detectors ([`crate::detectors`]):
//! - [`AtomPred`]: unified state propositions (`Deadlocked`, `AllFinished`, `PlaceCard`,
//!   `Enabled`, `UnitActive`, `UnitFinished`, `Holds`, `Contends`, `Waiting`, etc.) and
//!   edge propositions (`Fired`, `Stepped`).
//! - [`CtlFormula`] / [`LtlFormula`] / [`FairnessConstraint`] / [`SpecFormula`]: branching
//!   and linear temporal logic formulas with optional Justice (`GF(p)`) and Compassion
//!   (`GF(trigger) -> GF(response)`) fairness assumptions.
//! - [`WitnessTrace`] / [`TraceKind`] / [`TraceStep`]: finite counterexample prefixes and
//!   infinite lasso witnesses (`stem` + repeating `cycle`) returned by all checkers.

use pn_ir::TransId;
use serde::{Deserialize, Serialize};

/// Reference to a place in a formula or query, by numeric ID or symbolic name substring/exact.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum PlaceRef {
    Id(u32),
    Name(String),
}

/// Reference to an execution unit (thread or async task) by numeric ID or name.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum UnitRef {
    Id(u32),
    Name(String),
}

/// Reference to a shared resource (lock, notify, channel, memory location) by ID or name.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ResRef {
    Id(u32),
    Name(String),
}

/// Comparison operator for place token cardinality predicates (`M[p] op k`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    #[inline]
    pub fn eval(self, lhs: u16, rhs: u16) -> bool {
        match self {
            Self::Eq => lhs == rhs,
            Self::Ne => lhs != rhs,
            Self::Lt => lhs < rhs,
            Self::Le => lhs <= rhs,
            Self::Gt => lhs > rhs,
            Self::Ge => lhs >= rhs,
        }
    }
}

/// Transition selector used inside `enabled(...)`, `fired(...)`, and `stepped(...)`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TransFilter {
    Any,
    Unit(UnitRef),
    Resource(ResRef),
    Verb(String),
    TransId(u32),
    And(Box<TransFilter>, Box<TransFilter>),
    Or(Box<TransFilter>, Box<TransFilter>),
    Not(Box<TransFilter>),
}

/// Unified State + Edge atomic propositions for CTL, Fair-CTL, SE-LTL, and ptLTL.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum AtomPred {
    True,
    False,
    /// No enabled transitions AND at least one execution unit has not terminated cleanly.
    Deadlocked,
    /// Every execution unit has terminated cleanly (`FuncEnd` or `UnwindSink`).
    AllFinished,
    /// Marking cardinality check `M[place] op value`.
    PlaceCard {
        place: PlaceRef,
        op: CmpOp,
        value: u16,
    },
    /// State predicate: at least one outgoing transition in state `s` matches `filter`.
    Enabled(TransFilter),
    /// Edge predicate: the transition taken into the current step matches `filter`.
    Fired(TransFilter),
    /// Edge predicate alias for `Fired(filter)`.
    Stepped(TransFilter),
    /// State predicate: execution unit currently has control tokens outside `FuncEnd`/`UnwindSink`.
    UnitActive(UnitRef),
    /// State predicate: execution unit is at `FuncEnd`/`UnwindSink` with no active tokens.
    UnitFinished(UnitRef),
    /// State predicate: `unit` currently holds `res`.
    Holds {
        unit: UnitRef,
        res: ResRef,
    },
    /// State predicate: `unit` is waiting in `ContendWait { unit, res }`.
    Contends {
        unit: UnitRef,
        res: ResRef,
    },
    /// State predicate: `unit` is parked in `ParkWait { unit, res }`.
    Waiting {
        unit: UnitRef,
        res: ResRef,
    },
    /// State predicate: two different execution units have co-enabled conflicting `SharedMem` accesses.
    CoEnabledRace,
    /// State predicate: an async task is suspended at `.await` while holding a blocking sync lock.
    SyncLockAtAwait,
    /// State predicate / edge target: an execution unit attempts to re-acquire an already held lock.
    DoubleLock,
}

/// Computation Tree Logic (CTL) AST supporting branching-time properties.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CtlFormula {
    Atom(AtomPred),
    Not(Box<CtlFormula>),
    And(Box<CtlFormula>, Box<CtlFormula>),
    Or(Box<CtlFormula>, Box<CtlFormula>),
    Implies(Box<CtlFormula>, Box<CtlFormula>),
    EX(Box<CtlFormula>),
    AX(Box<CtlFormula>),
    EF(Box<CtlFormula>),
    AF(Box<CtlFormula>),
    EG(Box<CtlFormula>),
    AG(Box<CtlFormula>),
    EU(Box<CtlFormula>, Box<CtlFormula>),
    AU(Box<CtlFormula>, Box<CtlFormula>),
}

/// Linear Temporal Logic (LTL) AST supporting both future (`X, F, G, U, R, W`) and past (`Y, O, H, S`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum LtlFormula {
    Atom(AtomPred),
    Not(Box<LtlFormula>),
    And(Box<LtlFormula>, Box<LtlFormula>),
    Or(Box<LtlFormula>, Box<LtlFormula>),
    Implies(Box<LtlFormula>, Box<LtlFormula>),
    // Future temporal operators
    X(Box<LtlFormula>),
    F(Box<LtlFormula>),
    G(Box<LtlFormula>),
    U(Box<LtlFormula>, Box<LtlFormula>),
    R(Box<LtlFormula>, Box<LtlFormula>),
    W(Box<LtlFormula>, Box<LtlFormula>),
    // Past temporal operators (pointwise trace & ptLTL)
    /// Yesterday / Previous step (`Y p`)
    Y(Box<LtlFormula>),
    /// Once in the past (`O p`, dual of `F`)
    O(Box<LtlFormula>),
    /// Historically (`H p`, dual of `G`)
    H(Box<LtlFormula>),
    /// Since (`p S q`, dual of `U`)
    S(Box<LtlFormula>, Box<LtlFormula>),
}

/// Fairness assumptions constraining infinite paths in Fair-CTL / Fair-LTL model checking.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum FairnessConstraint {
    /// Weak fairness / Justice: `GF(expr)` (infinitely often satisfied along infinite paths).
    Justice(LtlFormula),
    /// Strong fairness / Compassion: `GF(trigger) -> GF(response)`.
    Compassion {
        trigger: LtlFormula,
        response: LtlFormula,
    },
}

/// Top-level user or built-in specification formula.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SpecFormula {
    Invariant {
        name: String,
        pred: CtlFormula,
    },
    Ctl {
        name: String,
        fairness: Vec<FairnessConstraint>,
        formula: CtlFormula,
    },
    Ltl {
        name: String,
        fairness: Vec<FairnessConstraint>,
        formula: LtlFormula,
    },
}

impl SpecFormula {
    pub fn name(&self) -> &str {
        match self {
            Self::Invariant { name, .. } | Self::Ctl { name, .. } | Self::Ltl { name, .. } => {
                name
            }
        }
    }
}

/// One transition firing step inside a witness or counterexample trace.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceStep {
    pub from_state: u32,
    pub trans: TransId,
    pub to_state: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum TraceKind {
    /// Finite path from initial state `0` to `terminal_state`.
    FiniteCounterexample,
    /// Infinite lasso counterexample: `steps[..stem_len]` reaches loop head,
    /// and `steps[stem_len..]` forms a repeating cycle.
    Lasso { stem_len: usize },
}

/// Witness or counterexample path returned by any model checker or detector.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessTrace {
    pub kind: TraceKind,
    pub steps: Vec<TraceStep>,
    pub terminal_state: u32,
    pub note: String,
}

impl WitnessTrace {
    pub fn finite(steps: Vec<TraceStep>, terminal_state: u32, note: impl Into<String>) -> Self {
        Self {
            kind: TraceKind::FiniteCounterexample,
            steps,
            terminal_state,
            note: note.into(),
        }
    }

    pub fn lasso(
        steps: Vec<TraceStep>,
        stem_len: usize,
        terminal_state: u32,
        note: impl Into<String>,
    ) -> Self {
        Self {
            kind: TraceKind::Lasso { stem_len },
            steps,
            terminal_state,
            note: note.into(),
        }
    }

    pub fn from_path(path: &[(u32, TransId, u32)], note: impl Into<String>) -> Self {
        let steps: Vec<TraceStep> = path
            .iter()
            .map(|&(from_state, trans, to_state)| TraceStep {
                from_state,
                trans,
                to_state,
            })
            .collect();
        let terminal_state = steps.last().map(|s| s.to_state).unwrap_or(0);
        Self::finite(steps, terminal_state, note)
    }
}
