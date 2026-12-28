use std::collections::HashMap;
use std::sync::Arc;

use lasso::{Spur, ThreadedRodeo};
use serde::{Deserialize, Serialize};

use crate::ir::warning::{ApproximationWarning, ConfidenceLevel};

/// Interned source file handle.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct FileId(pub u32);

impl FileId {
    pub const NONE: Self = Self(u32::MAX);
    pub fn is_valid(self) -> bool {
        self.0 != u32::MAX
    }
}

/// Source file path + optional cached source text (captured directly from rustc's SourceMap).
#[derive(Debug, Clone)]
pub struct SourceFileEntry {
    pub id: FileId,
    pub path: Spur,
    pub source: Option<Arc<str>>,
}

/// Interned span & source attribution handle. Replaces raw `String` spans inside nets.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct SourceAnchorId(pub u32);

impl SourceAnchorId {
    pub const NONE: Self = Self(u32::MAX);
    pub fn is_valid(self) -> bool {
        self.0 != u32::MAX
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceAnchor {
    pub file: FileId,
    pub byte_start: u32,
    pub byte_end: u32,
    pub start_line: u32,
    pub start_col: u32,
    pub end_line: u32,
    pub end_col: u32,
    pub enclosing_fn: Spur,
    pub var_name: Option<Spur>,
    pub macro_callsite: Option<SourceAnchorId>,
    pub macro_name: Option<Spur>,
}

impl Default for SourceAnchor {
    fn default() -> Self {
        Self {
            file: FileId::NONE,
            byte_start: 0,
            byte_end: 0,
            start_line: 0,
            start_col: 0,
            end_line: 0,
            end_col: 0,
            enclosing_fn: Spur::default(),
            var_name: None,
            macro_callsite: None,
            macro_name: None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum AtomicOrd {
    Relaxed,
    Release,
    Acquire,
    AcqRel,
    SeqCst,
}

impl AtomicOrd {
    pub fn is_release_or_stronger(self) -> bool {
        matches!(self, Self::Release | Self::AcqRel | Self::SeqCst)
    }

    pub fn is_acquire_or_stronger(self) -> bool {
        matches!(self, Self::Acquire | Self::AcqRel | Self::SeqCst)
    }
}

/// Shared concurrency resource identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ResourceId(pub u32);

impl ResourceId {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ResourceKind {
    SyncMutex,
    SyncRwLock { max_readers: u16 },
    AsyncMutex,
    AsyncRwLock { max_readers: u16 },
    Condvar,
    TokioNotify,
    ChannelBounded { cap: u16 },
    ChannelUnbounded,
    Oneshot,
    Semaphore { permits: u16 },
    Barrier { parties: u16 },
    OnceCell,
    AtomicCell { default_ord: AtomicOrd },
    SharedMemLoc { is_static_mut: bool },
}

impl ResourceKind {
    pub fn is_sync_blocking_lock(self) -> bool {
        matches!(self, Self::SyncMutex | Self::SyncRwLock { .. })
    }

    pub fn is_lock(self) -> bool {
        matches!(
            self,
            Self::SyncMutex | Self::SyncRwLock { .. } | Self::AsyncMutex | Self::AsyncRwLock { .. }
        )
    }

    pub fn short_label(self) -> &'static str {
        match self {
            Self::SyncMutex => "Mutex",
            Self::SyncRwLock { .. } => "RwLock",
            Self::AsyncMutex => "tokio::Mutex",
            Self::AsyncRwLock { .. } => "tokio::RwLock",
            Self::Condvar => "Condvar",
            Self::TokioNotify => "tokio::Notify",
            Self::ChannelBounded { .. } => "BoundedChannel",
            Self::ChannelUnbounded => "UnboundedChannel",
            Self::Oneshot => "Oneshot",
            Self::Semaphore { .. } => "Semaphore",
            Self::Barrier { .. } => "Barrier",
            Self::OnceCell => "Once",
            Self::AtomicCell { .. } => "Atomic",
            Self::SharedMemLoc { .. } => "SharedMem",
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ResourceDecl {
    pub id: ResourceId,
    pub display_name: String,
    pub var_symbol: Option<Spur>,
    pub kind: ResourceKind,
    pub decl_anchor: SourceAnchorId,
    pub initial_tokens: u16,
    pub capacity: u16,
    #[serde(default)]
    pub is_summary_resource: bool,
}

/// Logical thread / async task / combinator branch execution unit identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ExecUnitId(pub u32);

impl ExecUnitId {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ExecUnitKind {
    MainThread,
    OsThread,
    ScopedThread,
    RayonTask,
    AsyncTask,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExecUnitDecl {
    pub id: ExecUnitId,
    pub kind: ExecUnitKind,
    pub name: String,
    pub entry_fn: Spur,
    pub spawn_anchor: SourceAnchorId,
}

/// Central interner and metadata store shared across MIR lowering, net modeling,
/// engine execution, model checking, and rich diagnostic reporting.
pub struct DiagnosticDb {
    rodeo: ThreadedRodeo,
    files: Vec<SourceFileEntry>,
    file_by_path: HashMap<Spur, FileId>,
    anchors: Vec<SourceAnchor>,
    resources: Vec<ResourceDecl>,
    exec_units: Vec<ExecUnitDecl>,
    warnings: Vec<ApproximationWarning>,
}

impl Default for DiagnosticDb {
    fn default() -> Self {
        Self::new()
    }
}

impl DiagnosticDb {
    pub fn new() -> Self {
        Self {
            rodeo: ThreadedRodeo::new(),
            files: Vec::new(),
            file_by_path: HashMap::new(),
            anchors: Vec::new(),
            resources: Vec::new(),
            exec_units: Vec::new(),
            warnings: Vec::new(),
        }
    }

    pub fn intern(&self, s: &str) -> Spur {
        self.rodeo.get_or_intern(s)
    }

    pub fn resolve(&self, spur: Spur) -> &str {
        self.rodeo.resolve(&spur)
    }

    pub fn register_file(&mut self, path: &str, source: Option<Arc<str>>) -> FileId {
        let spur = self.intern(path);
        if let Some(&id) = self.file_by_path.get(&spur) {
            if self.files[id.0 as usize].source.is_none() && source.is_some() {
                self.files[id.0 as usize].source = source;
            }
            return id;
        }
        let id = FileId(self.files.len() as u32);
        self.files.push(SourceFileEntry {
            id,
            path: spur,
            source,
        });
        self.file_by_path.insert(spur, id);
        id
    }

    pub fn file(&self, id: FileId) -> Option<&SourceFileEntry> {
        if !id.is_valid() {
            return None;
        }
        self.files.get(id.0 as usize)
    }

    pub fn files(&self) -> &[SourceFileEntry] {
        &self.files
    }

    pub fn file_path(&self, id: FileId) -> Option<&str> {
        self.file(id).map(|f| self.resolve(f.path))
    }

    pub fn add_anchor(&mut self, anchor: SourceAnchor) -> SourceAnchorId {
        let id = SourceAnchorId(self.anchors.len() as u32);
        self.anchors.push(anchor);
        id
    }

    pub fn anchor(&self, id: SourceAnchorId) -> Option<&SourceAnchor> {
        if !id.is_valid() {
            return None;
        }
        self.anchors.get(id.0 as usize)
    }

    pub fn format_anchor(&self, id: SourceAnchorId) -> String {
        let Some(anchor) = self.anchor(id) else {
            return String::new();
        };
        let path = self.file_path(anchor.file).unwrap_or("unknown");
        if anchor.start_line > 0 {
            format!("{path}:{}:{}", anchor.start_line, anchor.start_col)
        } else {
            path.to_string()
        }
    }

    pub fn add_resource(
        &mut self,
        display_name: String,
        var_symbol: Option<Spur>,
        kind: ResourceKind,
        decl_anchor: SourceAnchorId,
        initial_tokens: u16,
        capacity: u16,
    ) -> ResourceId {
        let id = ResourceId(self.resources.len() as u32);
        self.resources.push(ResourceDecl {
            id,
            display_name,
            var_symbol,
            kind,
            decl_anchor,
            initial_tokens,
            capacity,
            is_summary_resource: false,
        });
        id
    }

    pub fn mark_summary_resource(&mut self, id: ResourceId) {
        if let Some(decl) = self.resources.get_mut(id.0 as usize) {
            decl.is_summary_resource = true;
        }
    }

    pub fn is_summary_resource(&self, id: ResourceId) -> bool {
        self.resources
            .get(id.0 as usize)
            .is_some_and(|r| r.is_summary_resource)
    }

    pub fn resource(&self, id: ResourceId) -> Option<&ResourceDecl> {
        self.resources.get(id.0 as usize)
    }

    pub fn resources(&self) -> &[ResourceDecl] {
        &self.resources
    }

    pub fn add_exec_unit(
        &mut self,
        kind: ExecUnitKind,
        name: String,
        entry_fn: Spur,
        spawn_anchor: SourceAnchorId,
    ) -> ExecUnitId {
        let id = ExecUnitId(self.exec_units.len() as u32);
        self.exec_units.push(ExecUnitDecl {
            id,
            kind,
            name,
            entry_fn,
            spawn_anchor,
        });
        id
    }

    pub fn exec_unit(&self, id: ExecUnitId) -> Option<&ExecUnitDecl> {
        self.exec_units.get(id.0 as usize)
    }

    pub fn exec_units(&self) -> &[ExecUnitDecl] {
        &self.exec_units
    }

    pub fn checkpoint(&self) -> (usize, usize, usize) {
        (self.resources.len(), self.exec_units.len(), self.warnings.len())
    }

    pub fn restore(&mut self, ckpt: (usize, usize, usize)) {
        self.resources.truncate(ckpt.0);
        self.exec_units.truncate(ckpt.1);
        self.warnings.truncate(ckpt.2);
    }

    pub fn push_warning(&mut self, warning: ApproximationWarning) {
        if !self.warnings.contains(&warning) {
            self.warnings.push(warning);
        }
    }

    pub fn warnings(&self) -> &[ApproximationWarning] {
        &self.warnings
    }

    pub fn confidence(&self) -> ConfidenceLevel {
        if self.warnings.iter().any(|w| {
            matches!(
                w,
                ApproximationWarning::StateSpaceTruncated { .. }
                    | ApproximationWarning::DegradedSelectMacro { .. }
            )
        }) {
            ConfidenceLevel::Medium
        } else if self.warnings.len() > 4 {
            ConfidenceLevel::Medium
        } else {
            ConfidenceLevel::High
        }
    }

    /// Exports a self-contained, serde-serializable snapshot of interned symbols, files,
    /// source anchors, resources, execution units, and approximation warnings.
    pub fn snapshot(&self) -> DiagnosticSnapshot {
        let mut symbols: Vec<(Spur, String)> = self
            .rodeo
            .iter()
            .map(|(spur, s)| (spur, s.to_string()))
            .collect();
        symbols.sort_by_key(|(spur, _)| *spur);
        let files = self
            .files
            .iter()
            .map(|f| (f.id, self.resolve(f.path).to_string()))
            .collect();
        DiagnosticSnapshot {
            symbols,
            files,
            anchors: self.anchors.clone(),
            resources: self.resources.clone(),
            exec_units: self.exec_units.clone(),
            warnings: self.warnings.clone(),
        }
    }
}

/// Serializable companion snapshot of [`DiagnosticDb`] used with `--dump-cir-json` and
/// `--dump-net-json` so external tools and MIR-to-Net tests can resolve every interned `Spur`.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct DiagnosticSnapshot {
    pub symbols: Vec<(Spur, String)>,
    pub files: Vec<(FileId, String)>,
    pub anchors: Vec<SourceAnchor>,
    pub resources: Vec<ResourceDecl>,
    pub exec_units: Vec<ExecUnitDecl>,
    pub warnings: Vec<ApproximationWarning>,
}

impl DiagnosticSnapshot {
    pub fn resolve(&self, spur: Spur) -> Option<&str> {
        self.symbols
            .binary_search_by_key(&spur, |(k, _)| *k)
            .ok()
            .map(|idx| self.symbols[idx].1.as_str())
    }

    pub fn symbol_map(&self) -> HashMap<Spur, &str> {
        self.symbols
            .iter()
            .map(|(k, v)| (*k, v.as_str()))
            .collect()
    }

    pub fn resource(&self, id: ResourceId) -> Option<&ResourceDecl> {
        self.resources.get(id.index())
    }

    pub fn exec_unit(&self, id: ExecUnitId) -> Option<&ExecUnitDecl> {
        self.exec_units.get(id.index())
    }

    /// Reconstructs a `DiagnosticDb` preserving resource/unit/warning/file/anchor tables
    /// (for backend checking/validation on deserialized snapshots).
    pub fn to_diagnostic_db(&self) -> DiagnosticDb {
        let mut db = DiagnosticDb::new();
        let mut sym_remap: HashMap<Spur, Spur> = HashMap::with_capacity(self.symbols.len());
        for (old, text) in &self.symbols {
            let new_spur = db.intern(text);
            sym_remap.insert(*old, new_spur);
        }
        let map_spur = |s: Spur| sym_remap.get(&s).copied().unwrap_or(s);
        for (_, path) in &self.files {
            db.register_file(path, None);
        }
        for a in &self.anchors {
            db.add_anchor(SourceAnchor {
                file: a.file,
                byte_start: a.byte_start,
                byte_end: a.byte_end,
                start_line: a.start_line,
                start_col: a.start_col,
                end_line: a.end_line,
                end_col: a.end_col,
                enclosing_fn: map_spur(a.enclosing_fn),
                var_name: a.var_name.map(map_spur),
                macro_callsite: a.macro_callsite,
                macro_name: a.macro_name.map(map_spur),
            });
        }
        for r in &self.resources {
            let rid = db.add_resource(
                r.display_name.clone(),
                r.var_symbol.map(map_spur),
                r.kind,
                r.decl_anchor,
                r.initial_tokens,
                r.capacity,
            );
            if r.is_summary_resource {
                db.mark_summary_resource(rid);
            }
        }
        for u in &self.exec_units {
            db.add_exec_unit(u.kind, u.name.clone(), map_spur(u.entry_fn), u.spawn_anchor);
        }
        for w in &self.warnings {
            db.push_warning(w.clone());
        }
        db
    }
}
