extern crate rustc_hir;
extern crate rustc_index;

use rustc_middle::mir::{Local, PlaceRef, ProjectionElem};

use pn_backend::ir::{AliasKey, AliasPath, AliasProj};

use crate::frontend::blocking::{CondVarId, LockGuardId};
use crate::frontend::callgraph::InstanceId;

/// Frontend alias location identifier corresponding to a synchronization-primitive
/// place in a specific monomorphized MIR `Instance`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AliasId {
    pub instance_id: InstanceId,
    pub local: Local,
    /// Ordered access-path projection suffix (fields and array/slice indices).
    pub proj: AliasPath,
    /// Optional MIR basic block of the use site when `local` is reassigned and
    /// SSA-split in PTA.
    pub site_bb: Option<u32>,
}

impl AliasId {
    pub fn new(instance_id: InstanceId, local: Local) -> Self {
        Self {
            instance_id,
            local,
            proj: AliasPath::EMPTY,
            site_bb: None,
        }
    }

    pub fn with_proj(instance_id: InstanceId, local: Local, proj: AliasPath) -> Self {
        Self {
            instance_id,
            local,
            proj,
            site_bb: None,
        }
    }

    pub fn with_site(mut self, bb: Option<u32>) -> Self {
        self.site_bb = bb;
        self
    }

    /// Build from a `PlaceRef`, preserving forward-ordered field projections.
    /// Array/slice indexing projections collapse conservatively to wildcard
    /// `AliasProj::Index` here because no `TyCtxt` / `CrateExpansionPolicy` is
    /// available to verify fixed-size array eligibility; MIR lowerers with
    /// full type context should use `mir_utils::place_to_alias_path`.
    pub fn from_place<'tcx>(instance_id: InstanceId, place: PlaceRef<'tcx>) -> Self {
        let mut proj = AliasPath::EMPTY;
        let mut seen_non_deref = false;
        let mut leading_derefs = 0usize;
        for elem in place.projection {
            match *elem {
                ProjectionElem::Field(f, _) => {
                    seen_non_deref = true;
                    proj.push(AliasProj::Field(f.as_u32()));
                }
                ProjectionElem::ConstantIndex { .. } | ProjectionElem::Index(_) => {
                    seen_non_deref = true;
                    proj.push(AliasProj::Index);
                }
                ProjectionElem::Deref => {
                    if seen_non_deref || leading_derefs >= 1 {
                        proj.push(AliasProj::Deref);
                    } else {
                        leading_derefs += 1;
                    }
                }
                ProjectionElem::PhantomDeref
                | ProjectionElem::Downcast(_, _)
                | ProjectionElem::Subslice { .. }
                | ProjectionElem::OpaqueCast(_)
                | ProjectionElem::UnwrapUnsafeBinder(_) => {}
            }
        }
        Self {
            instance_id,
            local: place.local,
            proj,
            site_bb: None,
        }
    }

    pub fn to_alias_key(self) -> AliasKey {
        AliasKey {
            func_id: self.instance_id.index() as u32,
            local: self.local.as_u32(),
            proj: self.proj,
            site_bb: self.site_bb,
        }
    }
}

impl std::convert::From<LockGuardId> for AliasId {
    fn from(lockguard_id: LockGuardId) -> Self {
        let key = AliasKey::with_field(
            lockguard_id.instance_id.index() as u32,
            lockguard_id.local.as_u32(),
            lockguard_id.field,
        );
        Self {
            instance_id: lockguard_id.instance_id,
            local: lockguard_id.local,
            proj: key.proj,
            site_bb: None,
        }
    }
}

impl std::convert::From<CondVarId> for AliasId {
    fn from(condvar_id: CondVarId) -> Self {
        Self::new(condvar_id.instance_id, condvar_id.local)
    }
}
