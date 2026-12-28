//! UniPN v0.5 LPN/Data adapter, external format exporter, and backend bridge
//! for `ConcBugDect-Rust`.
//!
//! # Scope & Architectural Boundary
//! This module lives strictly on the compiler-independent backend side (zero
//! `rustc_private` dependencies). It lifts [`crate::ir::CompiledNet`]
//! (`unipn::Net<ConcBugSchema>`) into UniPN's [`unipn::UniversalModel`] strictly
//! within the discrete **LPN** (`Pt | Labeled | ExtendedArcs`) and optional
//! **Data** (`+ Data`) profiles:
//! - Timed (`Time` / `ArcTime`), stochastic (`Stochastic`), colored/multi-instance
//!   (`Color`), and parametric (`Parametric`) modes are intentionally excluded.
//! - Every [`crate::ir::CompiledNet`] place maps 1-to-1 with `CapacityPolicy::Clamp`,
//!   and deadlock checks normalize to `QuerySpec::DeadlockFreedomOutside` over
//!   resource and `FuncEnd` terminal places.
//! - Lossy external exports (PNML, Tina, LoLA) surface UniPN's explicit
//!   [`unipn::DegradationReport`] alongside bidirectional [`unipn::IdMap`]
//!   provenance so external tool witnesses map back to Rust source locations.

pub mod backend;
pub mod convert;
pub mod export;

pub use unipn;

pub use backend::{
    ResolvedWitnessStep, deadlock_freedom_query, resolve_backend_witness,
    verify_typed_with_builtin_data, verify_typed_with_builtin_lpn, verify_with_builtin_data,
    verify_with_builtin_lpn,
};
pub use convert::{
    ConcBugExportLifter, ConvertError, ConvertedTypedUnipn, ConvertedUnipn, UnipnExportOptions,
    UnipnProfileMode, compiled_net_to_typed_unipn, compiled_net_to_unipn,
    initial_predicate_variants_from_cir,
};
pub use export::{
    ExportError, ExportedUnipnArtifact, UnipnExportFormat, UnipnExportManifest,
    UnipnExportManifestEntry, export_compiled_net, export_model_format, export_typed_json,
    export_typed_model_format, write_unipn_exports,
};
