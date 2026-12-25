use serde::{Deserialize, Serialize};

/// Non-fatal over-approximation or truncation recorded during modeling/exploration.
/// Used by `pn-report` to compute transparent confidence levels and notes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ApproximationWarning {
    StateSpaceTruncated {
        explored_states: usize,
        limit: usize,
    },
    DegradedSelectMacro {
        func_name: String,
        reason: String,
    },
    UnknownAliasConservative {
        detail: String,
    },
    OpaqueCalleeSkipped {
        callee: String,
    },
    UnresolvedJoinTarget {
        func_name: String,
    },
    CleanupPathSimplified {
        func_name: String,
    },
    UnresolvedPrimitiveFallback {
        func_name: String,
        bb: u32,
        terminator: String,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ConfidenceLevel {
    High,
    Medium,
    Low,
}
