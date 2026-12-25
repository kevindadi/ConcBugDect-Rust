//! Extensible frontend plugin registry for recognizing unsynchronized shared-memory
//! accesses (`unsafe` raw-pointer dereferences/calls and cross-thread interior mutability)
//! lowered into `CirStmtOp::SharedMemAccess` for `PN010` DataRace detection.

extern crate rustc_data_structures;
extern crate rustc_hir;
extern crate rustc_middle;
extern crate rustc_span;

use pn_ir::AliasPath;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Body, BorrowKind, Local, Operand, Place, ProjectionElem, Rvalue};
use rustc_middle::ty::{GenericArgs, Instance, TyCtxt, TypingEnv};
use rustc_span::Spanned;

use crate::frontend::crate_scope::CrateExpansionPolicy;
use crate::frontend::mir_utils::{place_to_post_deref_alias_path, rvalue_read_places};

/// A single recognized unsynchronized shared-memory access emitted by a [`SharedMemRecognizer`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SharedMemEvent {
    pub local: Local,
    /// Post-deref access-path suffix (e.g. `[Field(0)]` for `(*ptr).a`, `[Deref, Field(0)]` for `(**pp).a`).
    pub proj: AliasPath,
    pub is_write: bool,
    /// When `true`, marks `local` as a shared interior-mutability/raw-pointer local
    /// and sets `any_concurrent = true` for the enclosing function.
    pub track_as_shared_local: bool,
    /// Optional formatted type name derived from a projected place (e.g. `*p`).
    /// When `None`, the caller formats `body.local_decls[local].ty`.
    pub ty_name: Option<String>,
}

/// Code-plugin extension point for recognizing unsynchronized shared-memory operations
/// on MIR assignments and call terminators.
pub trait SharedMemRecognizer<'tcx> {
    fn name(&self) -> &'static str;

    #[allow(clippy::too_many_arguments)]
    fn recognize_assign(
        &self,
        _tcx: TyCtxt<'tcx>,
        _instance: Instance<'tcx>,
        _typing_env: TypingEnv<'tcx>,
        _body: &Body<'tcx>,
        _dest: &Place<'tcx>,
        _rvalue: &Rvalue<'tcx>,
        _raw_ptr_locals: &FxHashSet<Local>,
        _const_usize_locals: &FxHashMap<Local, u32>,
        _expansion_policy: &CrateExpansionPolicy,
        _out: &mut Vec<SharedMemEvent>,
    ) {
    }

    /// Pure path/arity matching hook (invoked without needing `TyCtxt`).
    fn recognize_call_path(
        &self,
        _callee_def_path: &str,
        _arg_locals: &[Option<Local>],
        _dest_local: Local,
        _out: &mut Vec<SharedMemEvent>,
    ) {
    }

    /// Full `TyCtxt`-aware matching hook for generic/substitution rules (e.g. `Rc::clone`).
    #[allow(clippy::too_many_arguments)]
    fn recognize_call_tcx(
        &self,
        _tcx: TyCtxt<'tcx>,
        _callee_def_id: DefId,
        _callee_def_path: &str,
        _callee_substs: Option<GenericArgs<'tcx>>,
        _args: &[Spanned<Operand<'tcx>>],
        _destination: &Place<'tcx>,
        _out: &mut Vec<SharedMemEvent>,
    ) {
    }
}

/// Ordered registry invoking every registered [`SharedMemRecognizer`] plugin.
pub struct SharedMemRecognizerRegistry<'tcx> {
    recognizers: Vec<Box<dyn SharedMemRecognizer<'tcx> + 'tcx>>,
}

impl<'tcx> Default for SharedMemRecognizerRegistry<'tcx> {
    fn default() -> Self {
        Self::builtin()
    }
}

impl<'tcx> SharedMemRecognizerRegistry<'tcx> {
    pub fn empty() -> Self {
        Self {
            recognizers: Vec::new(),
        }
    }

    pub fn builtin() -> Self {
        let mut reg = Self::empty();
        reg.register(Box::new(RawPtrDerefRecognizer));
        reg.register(Box::new(InteriorMutCallRecognizer));
        reg.register(Box::new(RawPtrCallRecognizer));
        reg
    }

    /// Register a custom recognizer plugin alongside built-in recognizers.
    pub fn register(&mut self, recognizer: Box<dyn SharedMemRecognizer<'tcx> + 'tcx>) {
        self.recognizers.push(recognizer);
    }

    pub fn recognizer_names(&self) -> Vec<&'static str> {
        self.recognizers.iter().map(|r| r.name()).collect()
    }

    #[allow(clippy::too_many_arguments)]
    pub fn recognize_assign(
        &self,
        tcx: TyCtxt<'tcx>,
        instance: Instance<'tcx>,
        typing_env: TypingEnv<'tcx>,
        body: &Body<'tcx>,
        dest: &Place<'tcx>,
        rvalue: &Rvalue<'tcx>,
        raw_ptr_locals: &FxHashSet<Local>,
        const_usize_locals: &FxHashMap<Local, u32>,
        expansion_policy: &CrateExpansionPolicy,
    ) -> Vec<SharedMemEvent> {
        let mut out = Vec::new();
        for rec in &self.recognizers {
            rec.recognize_assign(
                tcx,
                instance,
                typing_env,
                body,
                dest,
                rvalue,
                raw_ptr_locals,
                const_usize_locals,
                expansion_policy,
                &mut out,
            );
        }
        out
    }

    pub fn recognize_call_path(
        &self,
        callee_def_path: &str,
        arg_locals: &[Option<Local>],
        dest_local: Local,
    ) -> Vec<SharedMemEvent> {
        let mut out = Vec::new();
        for rec in &self.recognizers {
            rec.recognize_call_path(callee_def_path, arg_locals, dest_local, &mut out);
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    pub fn recognize_call(
        &self,
        tcx: TyCtxt<'tcx>,
        callee_def_id: DefId,
        callee_def_path: &str,
        callee_substs: Option<GenericArgs<'tcx>>,
        args: &[Spanned<Operand<'tcx>>],
        destination: &Place<'tcx>,
    ) -> Vec<SharedMemEvent> {
        let arg_locals: Vec<Option<Local>> = args.iter().map(|a| a.node.place().map(|p| p.local)).collect();
        let mut out = Vec::new();
        for rec in &self.recognizers {
            rec.recognize_call_tcx(
                tcx,
                callee_def_id,
                callee_def_path,
                callee_substs,
                args,
                destination,
                &mut out,
            );
            rec.recognize_call_path(callee_def_path, &arg_locals, destination.local, &mut out);
        }
        out
    }
}

/// Built-in recognizer for raw-pointer dereference reads and writes (`*ptr`, `(*ptr).field`).
pub struct RawPtrDerefRecognizer;

impl<'tcx> SharedMemRecognizer<'tcx> for RawPtrDerefRecognizer {
    fn name(&self) -> &'static str {
        "raw_ptr_deref"
    }

    fn recognize_assign(
        &self,
        tcx: TyCtxt<'tcx>,
        instance: Instance<'tcx>,
        typing_env: TypingEnv<'tcx>,
        body: &Body<'tcx>,
        dest: &Place<'tcx>,
        rvalue: &Rvalue<'tcx>,
        raw_ptr_locals: &FxHashSet<Local>,
        const_usize_locals: &FxHashMap<Local, u32>,
        expansion_policy: &CrateExpansionPolicy,
        out: &mut Vec<SharedMemEvent>,
    ) {
        match rvalue {
            // `&mut *raw_ptr` asserts exclusive mutable access (and typically
            // feeds a method call or subsequent `*r = val` write), whereas
            // `&*raw_ptr` is a shared read borrow.
            Rvalue::Ref(_, borrow_kind, place) => {
                if raw_ptr_locals.contains(&place.local)
                    && place
                        .projection
                        .iter()
                        .any(|e| matches!(e, ProjectionElem::Deref))
                {
                    let proj = place_to_post_deref_alias_path(
                        tcx,
                        body,
                        instance,
                        typing_env,
                        place,
                        const_usize_locals,
                        expansion_policy,
                    );
                    out.push(SharedMemEvent {
                        local: place.local,
                        proj,
                        is_write: matches!(borrow_kind, BorrowKind::Mut { .. }),
                        track_as_shared_local: false,
                        ty_name: Some(format!("{:?}", place.ty(body, tcx).ty)),
                    });
                }
            }
            // `&raw const (*ptr)` / `&raw mut (*ptr)` only computes an address
            // without dereferencing memory.
            Rvalue::RawPtr(_, _) => {}
            _ => {
                for read_p in rvalue_read_places(rvalue) {
                    if raw_ptr_locals.contains(&read_p.local)
                        && read_p
                            .projection
                            .iter()
                            .any(|e| matches!(e, ProjectionElem::Deref))
                    {
                        let proj = place_to_post_deref_alias_path(
                            tcx,
                            body,
                            instance,
                            typing_env,
                            read_p,
                            const_usize_locals,
                            expansion_policy,
                        );
                        out.push(SharedMemEvent {
                            local: read_p.local,
                            proj,
                            is_write: false,
                            track_as_shared_local: false,
                            ty_name: Some(format!("{:?}", read_p.ty(body, tcx).ty)),
                        });
                    }
                }
            }
        }
        if raw_ptr_locals.contains(&dest.local)
            && dest
                .projection
                .iter()
                .any(|e| matches!(e, ProjectionElem::Deref))
        {
            let proj = place_to_post_deref_alias_path(
                tcx,
                body,
                instance,
                typing_env,
                dest,
                const_usize_locals,
                expansion_policy,
            );
            out.push(SharedMemEvent {
                local: dest.local,
                proj,
                is_write: true,
                track_as_shared_local: false,
                ty_name: Some(format!("{:?}", dest.ty(body, tcx).ty)),
            });
        }
    }
}

/// Built-in recognizer for unsynchronized interior-mutability APIs (`Rc::clone`, `Cell`, `RefCell`).
pub struct InteriorMutCallRecognizer;

impl<'tcx> SharedMemRecognizer<'tcx> for InteriorMutCallRecognizer {
    fn name(&self) -> &'static str {
        "interior_mut_call"
    }

    fn recognize_call_path(
        &self,
        callee_def_path: &str,
        arg_locals: &[Option<Local>],
        _dest_local: Local,
        out: &mut Vec<SharedMemEvent>,
    ) {
        let method = callee_def_path.rsplit("::").next().unwrap_or("");
        let is_cell = callee_def_path.starts_with("core::cell::Cell")
            || callee_def_path.starts_with("std::cell::Cell");
        if is_cell {
            let is_write = match method {
                "set" | "replace" | "swap" | "take" => Some(true),
                "get" => Some(false),
                _ => None,
            };
            if let Some(w) = is_write {
                if let Some(Some(arg0)) = arg_locals.first().copied() {
                    out.push(SharedMemEvent {
                        local: arg0,
                        proj: AliasPath::EMPTY,
                        is_write: w,
                        track_as_shared_local: true,
                        ty_name: None,
                    });
                }
                if method == "swap"
                    && let Some(Some(arg1)) = arg_locals.get(1).copied()
                {
                    out.push(SharedMemEvent {
                        local: arg1,
                        proj: AliasPath::EMPTY,
                        is_write: true,
                        track_as_shared_local: true,
                        ty_name: None,
                    });
                }
            }
            return;
        }

        let is_refcell = callee_def_path.starts_with("core::cell::RefCell")
            || callee_def_path.starts_with("std::cell::RefCell");
        if is_refcell {
            let is_write = match method {
                "borrow_mut" | "try_borrow_mut" | "replace" | "swap" | "take" => Some(true),
                "borrow" | "try_borrow" => Some(false),
                _ => None,
            };
            if let Some(w) = is_write {
                if let Some(Some(arg0)) = arg_locals.first().copied() {
                    out.push(SharedMemEvent {
                        local: arg0,
                        proj: AliasPath::EMPTY,
                        is_write: w,
                        track_as_shared_local: true,
                        ty_name: None,
                    });
                }
                if method == "swap"
                    && let Some(Some(arg1)) = arg_locals.get(1).copied()
                {
                    out.push(SharedMemEvent {
                        local: arg1,
                        proj: AliasPath::EMPTY,
                        is_write: true,
                        track_as_shared_local: true,
                        ty_name: None,
                    });
                }
            }
        }
    }

    fn recognize_call_tcx(
        &self,
        tcx: TyCtxt<'tcx>,
        callee_def_id: DefId,
        _callee_def_path: &str,
        callee_substs: Option<GenericArgs<'tcx>>,
        _args: &[Spanned<Operand<'tcx>>],
        destination: &Place<'tcx>,
        out: &mut Vec<SharedMemEvent>,
    ) {
        if let Some(substs) = callee_substs
            && crate::memory::ownership::is_rc_clone(callee_def_id, substs, tcx)
        {
            out.push(SharedMemEvent {
                local: destination.local,
                proj: AliasPath::EMPTY,
                is_write: true,
                track_as_shared_local: true,
                ty_name: None,
            });
        }
    }
}

/// Built-in recognizer for `core::ptr::{read,write,...}` and `std::ptr::{read,write,...}` calls.
pub struct RawPtrCallRecognizer;

impl<'tcx> SharedMemRecognizer<'tcx> for RawPtrCallRecognizer {
    fn name(&self) -> &'static str {
        "raw_ptr_call"
    }

    fn recognize_call_path(
        &self,
        callee_def_path: &str,
        arg_locals: &[Option<Local>],
        _dest_local: Local,
        out: &mut Vec<SharedMemEvent>,
    ) {
        let method = callee_def_path.rsplit("::").next().unwrap_or("");
        let is_ptr_api = (callee_def_path.starts_with("core::ptr::")
            || callee_def_path.starts_with("std::ptr::"))
            && !callee_def_path.contains("NonNull")
            && !callee_def_path.contains("Unique");
        if is_ptr_api {
            let is_write = match method {
                "write" | "write_volatile" | "write_unaligned" | "replace" | "swap" => Some(true),
                "read" | "read_volatile" | "read_unaligned" => Some(false),
                _ => None,
            };
            if let Some(w) = is_write
                && let Some(Some(arg0)) = arg_locals.first().copied()
            {
                out.push(SharedMemEvent {
                    local: arg0,
                    proj: AliasPath::EMPTY,
                    is_write: w,
                    track_as_shared_local: true,
                    ty_name: None,
                });
                if method == "swap"
                    && let Some(Some(arg1)) = arg_locals.get(1).copied()
                {
                    out.push(SharedMemEvent {
                        local: arg1,
                        proj: AliasPath::EMPTY,
                        is_write: true,
                        track_as_shared_local: true,
                        ty_name: None,
                    });
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct CustomFfiWriteRecognizer;

    impl<'tcx> SharedMemRecognizer<'tcx> for CustomFfiWriteRecognizer {
        fn name(&self) -> &'static str {
            "custom_ffi_write"
        }

        fn recognize_call_path(
            &self,
            callee_def_path: &str,
            arg_locals: &[Option<Local>],
            _dest_local: Local,
            out: &mut Vec<SharedMemEvent>,
        ) {
            if callee_def_path == "my_ffi::write_shared"
                && let Some(Some(arg0)) = arg_locals.first().copied()
            {
                out.push(SharedMemEvent {
                    local: arg0,
                    proj: AliasPath::EMPTY,
                    is_write: true,
                    track_as_shared_local: true,
                    ty_name: Some("*mut u8".into()),
                });
            }
        }
    }

    #[test]
    fn registry_invokes_custom_plugin_alongside_builtins() {
        let mut reg = SharedMemRecognizerRegistry::builtin();
        reg.register(Box::new(CustomFfiWriteRecognizer));
        assert_eq!(
            reg.recognizer_names(),
            vec![
                "raw_ptr_deref",
                "interior_mut_call",
                "raw_ptr_call",
                "custom_ffi_write",
            ]
        );

        let l0 = Local::from_u32(0);
        let l1 = Local::from_u32(1);
        let l2 = Local::from_u32(2);

        let cell_ev = reg.recognize_call_path("core::cell::Cell::<i32>::swap", &[Some(l1), Some(l2)], l0);
        assert_eq!(cell_ev.len(), 2);
        assert!(cell_ev[0].is_write && cell_ev[0].local == l1 && cell_ev[0].track_as_shared_local);
        assert!(cell_ev[1].is_write && cell_ev[1].local == l2 && cell_ev[1].track_as_shared_local);

        let ptr_ev = reg.recognize_call_path("core::ptr::read_volatile", &[Some(l1)], l0);
        assert_eq!(ptr_ev.len(), 1);
        assert!(!ptr_ev[0].is_write && ptr_ev[0].local == l1);

        let custom_ev = reg.recognize_call_path("my_ffi::write_shared", &[Some(l2)], l0);
        assert_eq!(custom_ev.len(), 1);
        assert_eq!(custom_ev[0].local, l2);
        assert!(custom_ev[0].is_write);
        assert!(custom_ev[0].track_as_shared_local);
        assert_eq!(custom_ev[0].ty_name.as_deref(), Some("*mut u8"));
    }
}
