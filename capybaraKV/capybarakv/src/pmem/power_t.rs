#![cfg_attr(verus_keep_ghost, verus::trusted)]
use crate::pmem::pmcopy_t::*;
use crate::pmem::pmemspec_t::*;
use vstd::invariant::*;
use vstd::prelude::*;
use vstd::resource::frac::*;
use vstd::resource::ghost_var::*;
use vstd::resource::Loc;

pub use crate::pmem::power_v::{PermissionFactory, PoWERPersistentMemoryRegion};

verus! {

pub trait CheckPermission<State> : Sized
{
    type Completion;

    spec fn permits(&self, s1: State, s2: State) -> bool;
    spec fn id(&self) -> Loc;
    spec fn completed(&self, c: Self::Completion) -> bool;

    proof fn apply(tracked self, tracked credit: OpenInvariantCredit, tracked r: &mut GhostVarAuth<State>, new_state: State) -> (tracked complete: Self::Completion)
        requires
            self.id() == old(r).id(),
            self.permits(old(r)@, new_state),
        ensures
            final(r).id() == old(r).id(),
            final(r)@ == new_state,
            self.completed(complete),
        opens_invariants
            any;
}

// PersistentMemoryRegionAtomic wraps a PersistentMemoryRegion in a logically-atomic
// style specification with a ghost resource, which can be used to reason about
// possible crash states using an atomic invariant.  This enforces the soundness
// of the PoWER interface defined in power_v.rs.
pub struct PersistentMemoryRegionAtomic<PM: PersistentMemoryRegion> {
    pub pm: PM,
    pub res: Tracked<GhostVarAuth<Seq<u8>>>,
}

impl<PM: PersistentMemoryRegion> PersistentMemoryRegionAtomic<PM> {
    pub open spec fn inv(self) -> bool {
        &&& self.pm.inv()
        &&& self.pm@.durable_state == self.res@@
        &&& self.res@.id() == self.id()
    }

    pub closed spec fn id(self) -> Loc {
        self.res@.id()
    }

    pub open spec fn view(self) -> PersistentMemoryRegionView {
        self.pm@
    }

    pub open spec fn constants(self) -> PersistentMemoryConstants {
        self.pm.constants()
    }

    pub proof fn agree(tracked &self, tracked r: &GhostVar<Seq<u8>>)
        requires
            self.inv(),
            self.id() == r.id(),
        ensures
            self@.durable_state == r@,
        opens_invariants
            none
    {
        self.res.borrow().agree(r);
    }

    pub exec fn new(pm: PM) -> (result: (Self, Tracked<GhostVar<Seq<u8>>>))
        requires
            pm.inv(),
        ensures
            result.0.inv(),
            result.0.constants() == pm.constants(),
            result.0@ == pm@,
            result.1@.id() == result.0.id(),
            result.1@@ == pm@.durable_state,
    {
        let tracked (r_auth, r) = GhostVarAuth::new(pm@.durable_state);
        let pm_la = Self{
            pm: pm,
            res: Tracked(r_auth),
        };

        (pm_la, Tracked(r))
    }

    pub exec fn write<Perm>(&mut self, addr: u64, bytes: &[u8], Tracked(perm): Tracked<Perm>) -> (result: Tracked<Perm::Completion>)
        where
            Perm: CheckPermission<Seq<u8>>
        requires
            old(self).inv(),
            addr + bytes@.len() <= old(self)@.len(),
            perm.id() == old(self).id(),
            forall |s| can_result_from_partial_write(s, old(self)@.durable_state, addr as int, bytes@)
                    ==> #[trigger] perm.permits(old(self)@.durable_state, s),
        ensures
            final(self).inv(),
            final(self).id() == old(self).id(),
            final(self).constants() == old(self).constants(),
            final(self)@.can_result_from_write(old(self)@, addr as int, bytes@),
            perm.completed(result@),
    {
        self.pm.write(addr, bytes);
        let tracked credit = create_open_invariant_credit();
        let tracked mut complete;
        proof {
            complete = perm.apply(credit, self.res.borrow_mut(), self.pm@.durable_state);
        }
        Tracked(complete)
    }

    pub exec fn serialize_and_write<S, Perm>(&mut self, addr: u64, to_write: &S, Tracked(perm): Tracked<Perm>) -> (result: Tracked<Perm::Completion>)
        where
            S: PmCopy + Sized,
            Perm: CheckPermission<Seq<u8>>,
        requires
            old(self).inv(),
            addr + S::spec_size_of() <= old(self)@.len(),
            perm.id() == old(self).id(),
            forall |bytes: Seq<u8>, s| {
                &&& S::spec_from_bytes(bytes) == Some(*to_write)
                &&& #[trigger] can_result_from_partial_write(s, old(self)@.durable_state, addr as int, bytes)
            } ==> perm.permits(old(self)@.durable_state, s),
        ensures
            final(self).inv(),
            final(self).id() == old(self).id(),
            final(self).constants() == old(self).constants(),
            ({
                let bytes = final(self)@.read_state.subrange(addr as int, addr + S::spec_size_of());
                &&& S::spec_from_bytes(bytes) == Some(*to_write)
                &&& final(self)@.can_result_from_write(old(self)@, addr as int, bytes)
            }),
            perm.completed(result@),
    {
        broadcast use pmcopy_axioms;
        broadcast use crate::common::subrange_v::group_can_result_from_write_effect;

        proof {
            self.pm.lemma_inv_implies_view_valid();
        }
        self.pm.serialize_and_write(addr, to_write);
        let tracked credit = create_open_invariant_credit();
        let tracked mut complete;
        proof {
            complete = perm.apply(credit, self.res.borrow_mut(), self.pm@.durable_state);
        }
        Tracked(complete)
    }

    pub exec fn flush(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).id() == old(self).id(),
            final(self).constants() == old(self).constants(),
            final(self)@ == old(self)@,
            final(self)@.flush_predicted(),
    {
        self.pm.flush()
    }
}

}
