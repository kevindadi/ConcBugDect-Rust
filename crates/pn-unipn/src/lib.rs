//! UniPN v0.4 LPN/Data adapter, external format exporter, and backend bridge
//! for `ConcBugDect-Rust`.
//!
//! # Scope & Architectural Boundary
//! This crate lives strictly on the compiler-independent backend side (zero
//! `rustc_private` dependencies). It translates [`pn_ir::CompiledNet`] into
//! UniPN's [`unipn::UniversalModel`] strictly within the discrete **LPN**
//! (`Pt | Labeled | ExtendedArcs`) and optional **Data** (`+ Data`) profiles:
//! - Timed (`Time` / `ArcTime`), stochastic (`Stochastic`), colored/multi-instance
//!   (`Color`), and parametric (`Parametric`) modes are intentionally excluded.
//! - Every [`pn_ir::CompiledNet`] place maps 1-to-1 with `CapacityPolicy::Clamp`
//!   and explicit deadlock-aligned [`unipn::PlaceRoleTag`] classification.
//! - Lossy external exports (PNML, Tina, LoLA) surface UniPN's explicit
//!   [`unipn::DegradationReport`] alongside bidirectional [`unipn::IdMap`]
//!   provenance so external tool witnesses map back to Rust source locations.

pub mod backend;
pub mod convert;
pub mod export;

pub use unipn;

pub use backend::{
    ResolvedWitnessStep, resolve_backend_witness, verify_typed_with_builtin_data,
    verify_typed_with_builtin_lpn, verify_with_builtin_data, verify_with_builtin_lpn,
};
pub use convert::{
    ConvertError, ConvertedTypedUnipn, ConvertedUnipn, UnipnExportOptions, UnipnProfileMode,
    compiled_net_to_typed_unipn, compiled_net_to_unipn, initial_predicate_variants_from_cir,
};
pub use export::{
    ExportError, ExportedUnipnArtifact, UnipnExportFormat, UnipnExportManifest,
    UnipnExportManifestEntry, export_compiled_net, export_model_format, export_typed_json,
    export_typed_model_format, write_unipn_exports,
};
