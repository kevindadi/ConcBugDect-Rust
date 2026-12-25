use super::loc::LocId;
use rustc_data_structures::fx::FxHashSet;

/// Inclusion (Andersen) constraints over interned location ids.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Constraint {
    /// `dst ⊇ { obj }`
    AddressOf { dst: LocId, obj: LocId },
    /// `dst ⊇ src`
    Copy { dst: LocId, src: LocId },
    /// `dst ⊇ *src`
    Load { dst: LocId, src: LocId },
    /// `*dst ⊇ src`
    Store { dst: LocId, src: LocId },
    /// Field projection (GEP): `dst ⊇ { o·suffix : o ∈ pts(src) }`, where
    /// `suffix` is an interned `FieldPath` of Field/Index elems only.
    Offset { dst: LocId, src: LocId, suffix: super::loc::FieldPath },
}

/// A deduplicated, insertion-ordered set of constraints.
///
/// Storing a contiguous append log alongside the dedup hash set keeps solver
/// iteration deterministic/cache-friendly and enables O(ΔC) incremental
/// constraint ingestion via [`Self::slice_from`].
#[derive(Clone, Default)]
pub struct ConstraintSet {
    set: FxHashSet<Constraint>,
    order: Vec<Constraint>,
}

impl ConstraintSet {
    /// Returns `true` if the constraint was newly inserted.
    pub fn add(&mut self, c: Constraint) -> bool {
        if self.set.insert(c) {
            self.order.push(c);
            true
        } else {
            false
        }
    }

    pub fn len(&self) -> usize {
        self.order.len()
    }

    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
    }

    pub fn iter(&self) -> std::slice::Iter<'_, Constraint> {
        self.order.iter()
    }

    /// Returns constraints inserted at or after `offset` for incremental solving.
    pub fn slice_from(&self, offset: usize) -> &[Constraint] {
        self.order.get(offset..).unwrap_or(&[])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dedups_constraints() {
        let mut cs = ConstraintSet::default();
        assert!(cs.add(Constraint::Copy { dst: 1, src: 2 }));
        assert!(!cs.add(Constraint::Copy { dst: 1, src: 2 }));
        assert!(cs.add(Constraint::AddressOf { dst: 1, obj: 9 }));
        assert_eq!(cs.len(), 2);
    }

    #[test]
    fn offset_constraint_is_distinct_and_dedups() {
        let mut cs = ConstraintSet::default();
        assert!(cs.add(Constraint::Offset { dst: 1, src: 2, suffix: 7 }));
        assert!(!cs.add(Constraint::Offset { dst: 1, src: 2, suffix: 7 }));
        assert!(cs.add(Constraint::Offset { dst: 1, src: 2, suffix: 8 }));
        assert_eq!(cs.len(), 2);
    }
}
