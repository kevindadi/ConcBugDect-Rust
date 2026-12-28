//! External format export (lossless `unipn-model/3` JSON, PNML, Tina, LoLA)
//! and versioned `unipn-report/1` export manifest generation.

use std::fs;
use std::path::Path;

use crate::ir::{CompiledNet, DiagnosticDb};
use serde::{Deserialize, Serialize};
use thiserror::Error;
use unipn::{
    ApproximationKind, CodecError, DegradationReport, ExternalCodec, IdMap, JsonCodec, LolaCodec,
    NodeLabel, PnmlCodec, TinaCodec, UnipnProfile, UnipnReportEnvelope, UniversalModel,
};

use crate::unipn_bridge::convert::{ConvertError, UnipnExportOptions, compiled_net_to_unipn};

/// Discrete/LPN/Data external formats supported by `pn-unipn`.
///
/// Timed/stochastic-only formats (Romeo, TAPAAL, ORIS) are intentionally omitted
/// because `ConcBugDect-Rust` only targets LPN and Data profiles.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum UnipnExportFormat {
    /// Lossless versioned `unipn-model/3` JSON envelope (preserves LPN + Data + metadata).
    Json,
    /// ISO/IEC 15909 Petri Net Markup Language (`.pnml`).
    Pnml,
    /// Tina discrete `.net` format.
    Tina,
    /// LoLA `.lola` format.
    Lola,
}

impl UnipnExportFormat {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Json => "json",
            Self::Pnml => "pnml",
            Self::Tina => "tina",
            Self::Lola => "lola",
        }
    }

    pub fn file_extension(self) -> &'static str {
        match self {
            Self::Json => "unipn.json",
            Self::Pnml => "pnml",
            Self::Tina => "net",
            Self::Lola => "lola",
        }
    }
}

impl std::str::FromStr for UnipnExportFormat {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "json" | "unipn" | "unipn-json" => Ok(Self::Json),
            "pnml" => Ok(Self::Pnml),
            "tina" | "net" => Ok(Self::Tina),
            "lola" => Ok(Self::Lola),
            other => Err(format!(
                "unsupported UniPN export format '{other}' (expected one of: json, pnml, tina, lola)"
            )),
        }
    }
}

/// Errors produced during UniPN export or disk serialization.
#[derive(Debug, Error)]
pub enum ExportError {
    #[error(transparent)]
    Convert(#[from] ConvertError),
    #[error("UniPN codec export failed: {0}")]
    Codec(#[from] CodecError),
    #[error("failed to write UniPN export file: {0}")]
    Io(#[from] std::io::Error),
    #[error("failed to serialize UniPN export manifest: {0}")]
    Json(#[from] serde_json::Error),
}

/// In-memory result of exporting a [`UniversalModel`] to one target format.
#[derive(Debug, Clone)]
pub struct ExportedUnipnArtifact {
    pub format: UnipnExportFormat,
    pub content: String,
    pub id_map: IdMap,
    pub degradations: DegradationReport,
    pub profile: UnipnProfile,
}

/// Per-format export record stored inside [`UnipnExportManifest`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnipnExportManifestEntry {
    pub format: UnipnExportFormat,
    pub file_name: String,
    pub overall_approximation: ApproximationKind,
    pub degradations: DegradationReport,
    pub id_map: IdMap,
}

/// Summary manifest written alongside exported UniPN files inside a versioned
/// [`UnipnReportEnvelope`] (`unipn-report/1`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnipnExportManifest {
    pub profile_mode: String,
    pub profiles: UnipnProfile,
    pub num_places: usize,
    pub num_transitions: usize,
    pub num_arcs: usize,
    pub conversion_degradations: DegradationReport,
    pub exports: Vec<UnipnExportManifestEntry>,
}

/// Exports an already-constructed [`UniversalModel`] using the codec for `format`.
pub fn export_model_format(
    model: &UniversalModel,
    format: UnipnExportFormat,
) -> Result<ExportedUnipnArtifact, ExportError> {
    let (content, id_map, degradations) = match format {
        UnipnExportFormat::Json => JsonCodec.export(model)?,
        UnipnExportFormat::Pnml => PnmlCodec.export(model)?,
        UnipnExportFormat::Tina => TinaCodec.export(model)?,
        UnipnExportFormat::Lola => LolaCodec.export(model)?,
    };
    Ok(ExportedUnipnArtifact {
        format,
        content,
        id_map,
        degradations,
        profile: model.profiles,
    })
}

/// Exports a strongly-typed [`UniversalModel<PL, TL>`] via [`ExternalCodec::export_labeled`].
///
/// External tool formats (PNML, Tina, LoLA) erase labels through UniPN's default
/// implementation; JSON uses [`JsonCodec::export_labeled`] (see [`export_typed_json`]
/// to retain typed `<PL, TL>` payloads losslessly inside `unipn-model/3` JSON).
pub fn export_typed_model_format<PL: NodeLabel, TL: NodeLabel>(
    model: &UniversalModel<PL, TL>,
    format: UnipnExportFormat,
) -> Result<ExportedUnipnArtifact, ExportError> {
    let (content, id_map, degradations) = match format {
        UnipnExportFormat::Json => JsonCodec.export_labeled(model)?,
        UnipnExportFormat::Pnml => PnmlCodec.export_labeled(model)?,
        UnipnExportFormat::Tina => TinaCodec.export_labeled(model)?,
        UnipnExportFormat::Lola => LolaCodec.export_labeled(model)?,
    };
    Ok(ExportedUnipnArtifact {
        format,
        content,
        id_map,
        degradations,
        profile: model.profiles,
    })
}

/// Losslessly exports a strongly-typed [`UniversalModel<PL, TL>`] to
/// `unipn-model/3` JSON via [`JsonCodec::export_typed`] without erasing labels.
pub fn export_typed_json<PL, TL>(
    model: &UniversalModel<PL, TL>,
) -> Result<ExportedUnipnArtifact, ExportError>
where
    PL: Serialize + NodeLabel,
    TL: Serialize + NodeLabel,
{
    let (content, id_map, degradations) = JsonCodec.export_typed(model)?;
    Ok(ExportedUnipnArtifact {
        format: UnipnExportFormat::Json,
        content,
        id_map,
        degradations,
        profile: model.profiles,
    })
}

/// Converts `net` to [`UniversalModel`] and exports it in `format`.
pub fn export_compiled_net(
    net: &CompiledNet,
    db: Option<&DiagnosticDb>,
    opts: &UnipnExportOptions,
    format: UnipnExportFormat,
) -> Result<ExportedUnipnArtifact, ExportError> {
    let converted = compiled_net_to_unipn(net, db, opts)?;
    export_model_format(&converted.model, format)
}

/// Converts `net` once, writes every requested format to `out_dir/<stem>.<ext>`,
/// and writes `out_dir/<stem>_manifest.json` wrapped in [`UnipnReportEnvelope`].
pub fn write_unipn_exports(
    net: &CompiledNet,
    db: Option<&DiagnosticDb>,
    opts: &UnipnExportOptions,
    formats: &[UnipnExportFormat],
    out_dir: &Path,
    stem: &str,
) -> Result<UnipnExportManifest, ExportError> {
    fs::create_dir_all(out_dir)?;
    let converted = compiled_net_to_unipn(net, db, opts)?;
    let mut entries = Vec::with_capacity(formats.len());

    let mut seen = Vec::new();
    for &fmt in formats {
        if seen.contains(&fmt) {
            continue;
        }
        seen.push(fmt);

        let artifact = export_model_format(&converted.model, fmt)?;
        let file_name = format!("{stem}.{}", fmt.file_extension());
        let file_path = out_dir.join(&file_name);
        fs::write(&file_path, &artifact.content)?;

        entries.push(UnipnExportManifestEntry {
            format: fmt,
            file_name,
            overall_approximation: artifact.degradations.overall_kind(),
            degradations: artifact.degradations,
            id_map: artifact.id_map,
        });
    }

    let manifest = UnipnExportManifest {
        profile_mode: opts.profile.as_str().to_string(),
        profiles: converted.model.profiles,
        num_places: converted.model.net.num_places(),
        num_transitions: converted.model.net.num_transitions(),
        num_arcs: converted.model.net.arcs().len(),
        conversion_degradations: converted.model.degradations,
        exports: entries,
    };

    let envelope = UnipnReportEnvelope::new("concbugdect-unipn-export", &manifest);
    let manifest_path = out_dir.join(format!("{stem}_manifest.json"));
    fs::write(&manifest_path, serde_json::to_string_pretty(&envelope)?)?;

    Ok(manifest)
}
