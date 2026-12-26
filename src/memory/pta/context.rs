use smallvec::SmallVec;

/// A single call-site (caller instance + basic block of the call terminator).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CallSite {
    pub func: u32,
    pub bb: u32,
}

/// k-limited call-string context. Empty = the single context-insensitive context.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Context(SmallVec<[CallSite; 2]>);

impl Context {
    pub fn empty() -> Self {
        Context(SmallVec::new())
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn as_slice(&self) -> &[CallSite] {
        &self.0
    }
}

/// Strategy for deriving a callee context from a caller context + call-site.
///
/// This is the precision extension point: `KCallSite` implements call-site
/// sensitivity; object-sensitivity can be added later as another impl.
pub trait ContextPolicy {
    fn extend(&self, caller: Context, site: CallSite) -> Context;

    /// Callee-aware context extension supporting recursion preservation and
    /// single-callsite context tunneling.
    fn extend_for_callee(
        &self,
        caller: Context,
        site: CallSite,
        callee_func: u32,
        is_single_callsite: bool,
    ) -> Context {
        let _ = (callee_func, is_single_callsite);
        self.extend(caller, site)
    }
}

/// k-CFA call-site sensitivity. `k = 0` ⇒ context-insensitive.
pub struct KCallSite {
    k: usize,
}

impl KCallSite {
    pub fn new(k: usize) -> Self {
        Self { k }
    }

    #[inline]
    pub fn depth(&self) -> usize {
        self.k
    }
}

impl ContextPolicy for KCallSite {
    fn extend(&self, caller: Context, site: CallSite) -> Context {
        if self.k == 0 {
            return Context::empty();
        }
        let mut v = caller.0;
        v.push(site);
        let len = v.len();
        if len > self.k {
            v.drain(0..len - self.k);
        }
        Context(v)
    }

    fn extend_for_callee(
        &self,
        caller: Context,
        site: CallSite,
        callee_func: u32,
        is_single_callsite: bool,
    ) -> Context {
        if self.k == 0 {
            return Context::empty();
        }
        // 1. Recursion-preserving k-CFA (Whaley & Lam): avoid pushing a
        //    direct or mutual-recursion call site that would evict the outer
        //    caller context without adding distinguishing precision.
        if site.func == callee_func
            || caller
                .as_slice()
                .iter()
                .any(|s| s.func == callee_func || *s == site)
        {
            return caller;
        }
        // 2. Single-callsite context tunneling: when `callee_func` is called
        //    from only one static call site in the call graph, pushing that
        //    constant site adds zero distinguishing power and would only
        //    evict a useful upstream caller context.
        if is_single_callsite {
            return caller;
        }
        self.extend(caller, site)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_context_is_singleton() {
        assert_eq!(Context::empty(), Context::empty());
        assert!(Context::empty().is_empty());
    }

    #[test]
    fn k0_policy_is_insensitive() {
        let p = KCallSite::new(0);
        let c0 = Context::empty();
        let c1 = p.extend(c0.clone(), CallSite { func: 1, bb: 2 });
        assert_eq!(c0, c1);
    }

    #[test]
    fn k1_policy_keeps_last_callsite() {
        let p = KCallSite::new(1);
        let c0 = Context::empty();
        let cs1 = CallSite { func: 1, bb: 2 };
        let cs2 = CallSite { func: 3, bb: 4 };
        let c1 = p.extend(c0, cs1);
        let c2 = p.extend(c1.clone(), cs2);
        assert_ne!(c1, c2);
        assert_eq!(c2, p.extend(Context::empty(), cs2));
    }

    #[test]
    fn recursion_and_single_callsite_preserve_outer_context() {
        let p1 = KCallSite::new(1);
        let outer_a = p1.extend_for_callee(
            Context::empty(),
            CallSite { func: 0, bb: 1 },
            1,
            false,
        );
        let outer_b = p1.extend_for_callee(
            Context::empty(),
            CallSite { func: 0, bb: 2 },
            1,
            false,
        );
        assert_ne!(outer_a, outer_b);

        // Direct self-recursion (`func 1 -> func 1`) preserves outer caller context.
        assert_eq!(
            p1.extend_for_callee(outer_a.clone(), CallSite { func: 1, bb: 9 }, 1, false),
            outer_a
        );
        assert_eq!(
            p1.extend_for_callee(outer_b.clone(), CallSite { func: 1, bb: 9 }, 1, false),
            outer_b
        );

        // Single-callsite helper (`func 1 -> func 2`) tunnels outer caller context.
        assert_eq!(
            p1.extend_for_callee(outer_a.clone(), CallSite { func: 1, bb: 3 }, 2, true),
            outer_a
        );
        assert_eq!(
            p1.extend_for_callee(outer_b.clone(), CallSite { func: 1, bb: 3 }, 2, true),
            outer_b
        );

        // Mutual recursion (`func 1 -> func 2 -> func 1`) preserves context at k=2.
        let p2 = KCallSite::new(2);
        let c_a = p2.extend_for_callee(Context::empty(), CallSite { func: 0, bb: 1 }, 1, false);
        let c_a2 = p2.extend_for_callee(c_a.clone(), CallSite { func: 1, bb: 5 }, 2, false);
        let c_back = p2.extend_for_callee(c_a2.clone(), CallSite { func: 2, bb: 6 }, 1, false);
        assert_eq!(c_back, c_a2);

        // k = 0 always remains context-insensitive.
        let p0 = KCallSite::new(0);
        assert_eq!(
            p0.extend_for_callee(outer_a, CallSite { func: 1, bb: 3 }, 2, true),
            Context::empty()
        );
    }
}
