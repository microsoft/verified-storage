use vstd::prelude::*;
use crate::common::subrange_v::*;
use crate::pmem::pmcopy_t::*;
use crate::pmem::pmemspec_t::*;
use crate::pmem::power_t::*;
use super::entry_v::*;
use super::impl_v::*;
use super::spec_v::*;

verus! {

impl <PM> Journal<PM>
where
    PM: PersistentMemoryRegion,
{
    pub open spec fn write_preconditions<Perm>(self, addr: u64, bytes_to_write: Seq<u8>, perm: Perm) -> bool
        where
            Perm: CheckPermission<Seq<u8>>,
    {
        self.write_range_preconditions(addr, bytes_to_write.len(), perm)
    }

    pub open spec fn write_range_preconditions<Perm>(self, addr: u64, len: nat, perm: Perm) -> bool
        where
            Perm: CheckPermission<Seq<u8>>,
    {
        &&& self.valid()
        &&& self@.constants.app_area_start <= addr
        &&& addr + len <= self@.constants.app_area_end
        &&& perm.id() == self@.powerpm_id
        &&& forall|s: Seq<u8>| {
            &&& seqs_match_except_in_range(self@.durable_state, s, addr as int, addr + len)
            &&& Self::recover(s) matches Some(j)
            &&& j.constants == self@.constants
            &&& j.state == s
        } ==> #[trigger] perm.permits(self@.durable_state, s)
        &&& forall|i: int| #![trigger self@.journaled_addrs.contains(i)]
            addr <= i < addr + len ==> !self@.journaled_addrs.contains(i)
    }

    pub open spec fn write_postconditions(self, old_self: Self, addr: u64, bytes_to_write: Seq<u8>) -> bool
    {
        &&& self.valid()
        &&& self@.valid()
        &&& self.recover_idempotent()
        &&& self@ == (JournalView{
                read_state: update_bytes(old_self@.read_state, addr as int, bytes_to_write),
                commit_state: update_bytes(old_self@.commit_state, addr as int, bytes_to_write),
                durable_state: self@.durable_state,
                ..old_self@
            })
        &&& self@.matches_except_in_range(old_self@, addr as int, addr + bytes_to_write.len())
        &&& seqs_match_except_in_range(old_self@.durable_state, self@.durable_state, addr as int,
                                     addr + bytes_to_write.len())
    }

    #[inline]
    pub exec fn write_slice<Perm>(
        &mut self,
        addr: u64,
        bytes_to_write: &[u8],
        Tracked(perm): Tracked<Perm>,
    )
        where
            Perm: CheckPermission<Seq<u8>>,
        requires
            old(self).write_preconditions(addr, bytes_to_write@, perm),
        ensures
            final(self).write_postconditions(*old(self), addr, bytes_to_write@),
    {
        broadcast use broadcast_seqs_match_in_range_can_narrow_range;
        broadcast use broadcast_update_bytes_effect;
        broadcast use group_can_result_from_write_effect;
        
        proof {
            assert forall|s| can_result_from_partial_write(s, self.powerpm@.durable_state, addr as int, bytes_to_write@)
                implies #[trigger] perm.permits(self.powerpm@.durable_state, s) by {
                assert(seqs_match_except_in_range(s, self.powerpm@.durable_state, addr as int,
                                                  addr + bytes_to_write@.len()));
            }
        }
        self.powerpm.write::<Perm>(addr, bytes_to_write, Tracked(perm));
        assert({
            &&& apply_journal_entries(self.powerpm@.read_state, self.entries@, self.sm) == Some(self@.commit_state)
            &&& self@.commit_state == update_bytes(old(self)@.commit_state, addr as int, bytes_to_write@)
        }) by {
            lemma_apply_journal_entries_some_iff_journal_entries_valid(old(self).powerpm@.read_state, self.entries@,
                                                                       self.sm);
            assert forall|i: int| #![trigger self.journaled_addrs@.contains(i)]
                addr <= i < addr + bytes_to_write@.len() implies !self.journaled_addrs@.contains(i) by {
                assert(self.journaled_addrs@.contains(i) <==> old(self)@.journaled_addrs.contains(i)); // trigger
            }
            lemma_apply_journal_entries_commutes_with_update_bytes(
                old(self).powerpm@.read_state, self.entries@, self.journaled_addrs@, addr as int,
                bytes_to_write@, self.sm
            );
        }
    }

    #[inline]
    pub exec fn write_vec<Perm>(
        &mut self,
        addr: u64,
        bytes_to_write: Vec<u8>,
        Tracked(perm): Tracked<Perm>,
    )
        where
            Perm: CheckPermission<Seq<u8>>,
        requires
            old(self).write_preconditions(addr, bytes_to_write@, perm),
        ensures
            final(self).write_postconditions(*old(self), addr, bytes_to_write@),
    {
        self.write_slice::<Perm>(addr, bytes_to_write.as_slice(), Tracked(perm))
    }

    #[inline]
    pub exec fn write_object<S, Perm>(
        &mut self,
        addr: u64,
        object: &S,
        Tracked(perm): Tracked<Perm>,
    )
        where
            S: PmCopy,
            Perm: CheckPermission<Seq<u8>>,
        requires
            old(self).write_range_preconditions(addr, S::spec_size_of(), perm),
        ensures
            ({
                let bytes = final(self)@.read_state.subrange(addr as int, addr + S::spec_size_of());
                &&& S::spec_from_bytes(bytes) == Some(*object)
                &&& final(self).write_postconditions(*old(self), addr, bytes)
            }),
    {
        broadcast use pmcopy_axioms;
        broadcast use group_update_bytes_effect;
        broadcast use broadcast_seqs_match_in_range_can_narrow_range;
        broadcast use group_can_result_from_write_effect;

        proof {
            assert forall|bytes: Seq<u8>, s| {
                &&& S::spec_from_bytes(bytes) == Some(*object)
                &&& #[trigger] can_result_from_partial_write(s, self.powerpm@.durable_state, addr as int, bytes)
            } implies perm.permits(self.powerpm@.durable_state, s) by {
                assert(seqs_match_except_in_range(s, self.powerpm@.durable_state, addr as int,
                                                 addr + bytes.len()));
            }
        }
        self.powerpm.serialize_and_write::<Perm, S>(addr, object, Tracked(perm));
        let ghost bytes = self.powerpm@.read_state.subrange(addr as int, addr + S::spec_size_of());
        assert({
            &&& apply_journal_entries(self.powerpm@.read_state, self.entries@, self.sm) == Some(self@.commit_state)
            &&& self@.commit_state == update_bytes(old(self)@.commit_state, addr as int, bytes)
        }) by {
            lemma_apply_journal_entries_some_iff_journal_entries_valid(old(self).powerpm@.read_state, self.entries@,
                                                                      self.sm);
            assert forall|i: int| #![trigger self.journaled_addrs@.contains(i)]
                addr <= i < addr + bytes.len() implies !self.journaled_addrs@.contains(i) by {
                assert(self.journaled_addrs@.contains(i) <==> old(self)@.journaled_addrs.contains(i));
            }
            lemma_apply_journal_entries_commutes_with_update_bytes(
                old(self).powerpm@.read_state, self.entries@, self.journaled_addrs@, addr as int, bytes, self.sm
            );
        }
    }

    pub exec fn journal_write(
        &mut self,
        addr: u64,
        bytes_to_write: Vec<u8>,
    ) -> (result: Result<(), JournalError>)
        requires
            old(self).valid(),
            old(self)@.constants.app_area_start <= addr,
            addr + bytes_to_write.len() <= old(self)@.constants.app_area_end,
        ensures
            final(self).valid(),
            final(self)@.valid(),
            final(self).recover_idempotent(),
            ({
                let space_needed = spec_journal_entry_overhead() + bytes_to_write@.len();
                match result {
                    Ok(_) => {
                        &&& space_needed <= old(self)@.remaining_capacity
                        &&& final(self)@ == (JournalView{
                               commit_state: update_bytes(old(self)@.commit_state, addr as int, bytes_to_write@),
                               journaled_addrs: old(self)@.journaled_addrs +
                                                Set::<int>::range(addr as int, addr + bytes_to_write.len()),
                               remaining_capacity: old(self)@.remaining_capacity - space_needed,
                               ..old(self)@
                           })
                        &&& final(self)@.matches_except_in_range(old(self)@, addr as int, addr + bytes_to_write.len())
                    },
                    Err(JournalError::NotEnoughSpace) => {
                        &&& space_needed > old(self)@.remaining_capacity
                        &&& *final(self) == *old(self)
                    },
                    Err(_) => false,
                }
            }),
    {
        broadcast use pmcopy_axioms;
        broadcast use broadcast_update_bytes_effect;

        // Compute how much space is needed for this entry, and return an error
        // if there isn't enough space. Do this before doing anything else so that
        // we can ensure `self` hasn't changed if we return this error.
        
        let overhead = Self::journal_entry_overhead();
        if self.sm.journal_entries_end - self.sm.journal_entries_start - self.journal_length < overhead {
            return Err(JournalError::NotEnoughSpace);
        }
        if bytes_to_write.len() as u64 >
           self.sm.journal_entries_end - self.sm.journal_entries_start - self.journal_length - overhead {
            return Err(JournalError::NotEnoughSpace);
        }

        // Update the relevant in-memory fields of `self`:
        // `journal_length`, `journaled_addrs`, and `entries`.
        
        self.journal_length = self.journal_length + overhead + bytes_to_write.len() as u64;
        self.journaled_addrs = Ghost(self.journaled_addrs@ +
                                     Set::<int>::range(addr as int, addr + bytes_to_write.len()));
        let concrete_entry = ConcreteJournalEntry::new(addr, bytes_to_write);
        self.entries.push(concrete_entry);

        assert({
            &&& apply_journal_entries(self.powerpm@.read_state, self.entries@, self.sm) == Some(self@.commit_state)
            &&& self@.commit_state == update_bytes(old(self)@.commit_state, addr as int, bytes_to_write@)
        }) by {
            lemma_apply_journal_entries_some_iff_journal_entries_valid(old(self).powerpm@.read_state,
                                                                       old(self).entries@, self.sm);
            lemma_effect_of_append_on_apply_journal_entries(old(self).powerpm@.read_state, old(self).entries@,
                                                            concrete_entry@, self.sm);
        }

        assert(journaled_addrs_complete(self.entries@, self.journaled_addrs@)) by {
            assert forall|entry, addr| #![trigger self.entries@.contains(entry), self.journaled_addrs@.contains(addr)]
                   self.entries@.contains(entry) && entry.start <= addr < entry.end()
                   implies self.journaled_addrs@.contains(addr) by {
                if !old(self).entries@.contains(entry) { // triggers journaled_addrs_complete(old(self).entries@, ...)
                    assert(entry == concrete_entry@);
                }
            }
        }

        assert(space_needed_for_journal_entries_list(self.entries@) ==
               space_needed_for_journal_entries_list(old(self).entries@) + concrete_entry@.space_needed()) by {
            assert(self.entries@.last() == concrete_entry@);
            assert(self.entries@.drop_last() =~= old(self).entries@);
        }

        proof {
            lemma_apply_journal_entries_some_iff_journal_entries_valid(self.powerpm@.read_state, self.entries@, self.sm);
        }

        broadcast use broadcast_seqs_match_in_range_can_narrow_range;

        Ok(())
    }
}

}

