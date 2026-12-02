#![allow(unused_imports)]
use crate::pmem::crc_t::calculate_crc_bytes;
use vstd::prelude::*;

use crate::common::recover_v::*;
use crate::common::subrange_v::*;
use crate::common::table_v::*;
use crate::journal::*;
use crate::pmem::pmemspec_t::*;
use crate::pmem::pmcopy_t::*;
use crate::pmem::power_t::*;
use crate::pmem::pmemutil_v::*;
use std::hash::Hash;
use super::impl_v::*;
use super::inv_v::*;
use super::spec_v::*;
use super::super::spec_t::*;
use vstd::slice::slice_to_vec;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::hash::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

broadcast use vstd::std_specs::hash::group_hash_axioms;

impl<PM, K> KeyTable<PM, K>
where
    PM: PersistentMemoryRegion,
    K: Hash + PmCopy + Sized + std::fmt::Debug,
{
    pub exec fn read(&self, k: &K, jv: Ghost<JournalView>) -> (result: Option<(u64, KeyTableRowMetadata)>)
        requires
            self.valid(jv@),
            self@.tentative.is_some(),
        ensures
            match result {
                None => !self@.tentative.unwrap().key_info.contains_key(*k),
                Some((key_addr, rm)) => {
                    let tentative = self@.tentative.unwrap();
                    &&& tentative.key_info.contains_key(*k)
                    &&& tentative.key_info[*k] == rm
                    &&& self.key_corresponds_to_key_addr(*k, key_addr)
                },
            }
    {
        match self.m.get(k) {
            None => None,
            Some(concrete_key_info) => Some((concrete_key_info.row_addr, concrete_key_info.rm)),
        }
    }

    proof fn lemma_writing_to_free_slot_doesnt_change_recovery(
        iv: KeyInternalView<K>,
        s1: Seq<u8>,
        s2: Seq<u8>,
        sm: KeyTableStaticMetadata,
        free_list_pos: int,
        row_addr: u64,
        start: int,
        end: int,
    )
        requires
            sm.valid::<K>(),
            iv.consistent_with_state(s1, sm),
            0 <= free_list_pos < iv.free_list.len(),
            iv.free_list[free_list_pos] == row_addr,
            sm.table.validate_row_addr(row_addr),
            row_addr + sm.row_metadata_start <= start <= end <= row_addr + sm.table.row_size,
            seqs_match_except_in_range(s1, s2, start, end),
        ensures
            iv.consistent_with_state(s2, sm),
            Self::recover(s2, sm) == Self::recover(s1, sm),
    {
        broadcast use group_validate_row_addr;
        broadcast use broadcast_seqs_match_in_range_can_narrow_range;
        iv.memory_mapping.as_recovery_mapping().lemma_corresponds_implies_equals_new(s1, sm);
        iv.memory_mapping.as_recovery_mapping().lemma_corresponds_implies_equals_new(s2, sm);
    }

    proof fn lemma_writing_to_free_slot_has_permission_later_forall<PermFactory>(
        iv: KeyInternalView<K>,
        initial_durable_state: Seq<u8>,
        sm: KeyTableStaticMetadata,
        constants: JournalConstants,
        free_list_pos: int,
        row_addr: u64,
        perm_factory: PermFactory,
    )
        where
            PermFactory: PermissionFactory<Seq<u8>>,
        requires
            sm.valid::<K>(),
            iv.consistent_with_state(initial_durable_state, sm),
            Journal::<PM>::state_recovery_idempotent(initial_durable_state, constants),
            0 <= free_list_pos < iv.free_list.len(),
            iv.free_list[free_list_pos] == row_addr,
            sm.table.validate_row_addr(row_addr),
            sm.table.end <= initial_durable_state.len(),
            forall|s1: Seq<u8>, s2: Seq<u8>| {
                &&& Self::state_equivalent_for_me(s1, initial_durable_state, constants, sm)
                &&& Self::state_equivalent_for_me(s2, initial_durable_state, constants, sm)
            } ==> #[trigger] perm_factory.permits(s1, s2),
        ensures
            forall|current_durable_state: Seq<u8>, s: Seq<u8>, start: int, end: int| {
                &&& #[trigger] seqs_match_except_in_range(current_durable_state, s, start, end)
                &&& Self::state_equivalent_for_me(current_durable_state, initial_durable_state, constants, sm)
                &&& iv.consistent_with_state(current_durable_state, sm)
                &&& row_addr + sm.row_metadata_start <= start <= end <= row_addr + sm.table.row_size
                &&& Journal::<PM>::state_recovery_idempotent(s, constants)
            } ==> {
                &&& Self::state_equivalent_for_me(s, initial_durable_state, constants, sm)
                &&& iv.consistent_with_state(s, sm)
                &&& perm_factory.permits(current_durable_state, s)
            },
    {
        assert forall|current_durable_state: Seq<u8>, s: Seq<u8>, start: int, end: int| {
                &&& #[trigger] seqs_match_except_in_range(current_durable_state, s, start, end)
                &&& Self::state_equivalent_for_me(current_durable_state, initial_durable_state, constants, sm)
                &&& iv.consistent_with_state(current_durable_state, sm)
                &&& row_addr + sm.row_metadata_start <= start <= end <= row_addr + sm.table.row_size
                &&& Journal::<PM>::state_recovery_idempotent(s, constants)
            } implies {
                &&& Self::state_equivalent_for_me(s, initial_durable_state, constants, sm)
                &&& iv.consistent_with_state(s, sm)
                &&& perm_factory.permits(current_durable_state, s)
            } by {
            broadcast use group_validate_row_addr;
            broadcast use broadcast_seqs_match_in_range_can_narrow_range;
            Self::lemma_writing_to_free_slot_doesnt_change_recovery(iv, current_durable_state, s, sm,
                                                                    free_list_pos, row_addr, start, end);
        }
    }

    #[inline]
    exec fn create_step1(
        &mut self,
        k: &K,
        item_addr: u64,
        journal: &mut Journal<PM>,
    ) -> (result: Result<u64, KvError>)
        requires
            old(self).valid(old(journal)@),
            old(journal).valid(),
            old(self)@.tentative is Some,
            !old(self)@.tentative.unwrap().key_info.contains_key(*k),
            !old(self)@.tentative.unwrap().item_addrs().contains(item_addr),
        ensures
            final(self).inv(final(journal)@),
            final(journal).valid(),
            final(journal)@.powerpm_id == old(journal)@.powerpm_id,
            final(journal)@.matches_except_in_range(old(journal)@, final(self)@.sm.start() as int, final(self)@.sm.end() as int),
            final(journal)@.durable_state == old(journal)@.durable_state,
            match result {
                Ok(row_addr) => {
                    &&& 0 < final(self).free_list@.len()
                    &&& row_addr == final(self).free_list@.last()
                    &&& *final(self) == (Self{ status: Ghost(KeyTableStatus::Inconsistent), ..*old(self) })
                    &&& recover_cdb(final(journal)@.commit_state, row_addr + final(self).sm.row_cdb_start) == Some(true)
                    &&& seqs_match_except_in_range(old(journal)@.commit_state, final(journal)@.commit_state,
                                                 row_addr as int, row_addr + final(self).sm.table.row_size)
                    &&& final(journal)@.journaled_addrs == old(journal)@.journaled_addrs +
                        Set::<int>::range(row_addr + final(self).sm.row_cdb_start,
                                      row_addr + final(self).sm.row_cdb_start + u64::spec_size_of())
                    &&& final(journal)@.remaining_capacity >= old(journal)@.remaining_capacity -
                           spec_journal_entry_overhead() - u64::spec_size_of()
                },
                Err(KvError::OutOfSpace) => {
                    &&& final(self).valid(final(journal)@)
                    &&& final(self)@ == (KeyTableView { tentative: None, ..old(self)@ })
                    &&& final(journal)@.remaining_capacity == old(journal)@.remaining_capacity
                    &&& {
                           ||| old(journal)@.remaining_capacity <
                                  spec_journal_entry_overhead() +
                                  u64::spec_size_of()
                           ||| final(self)@.used_slots == final(self)@.sm.num_rows()
                    }
                },
                _ => false,
            },
    {
        proof {
            journal.lemma_valid_implications();
            self.lemma_valid_implications(journal@);
            broadcast use pmcopy_axioms;
            broadcast use group_validate_row_addr;
            broadcast use broadcast_seqs_match_in_range_can_narrow_range;
            broadcast use group_update_bytes_effect;
        }

        // Read the last element in the free list but don't pop it
        // yet, to maintain validity of our data structures in case
        // the journal doesn't have enouh space to write. We leave
        // it to our caller to pop that element from the free list.

        let free_list_len = self.free_list.len();
        let ghost free_list_pos = free_list_len - 1;
        if free_list_len == 0 {
            self.must_abort = Ghost(true);
            return Err(KvError::OutOfSpace);
        }
        let row_addr = self.free_list[free_list_len - 1];

        let cdb_addr = row_addr + self.sm.row_cdb_start;
        let cdb = CDB_TRUE;
        let cdb_bytes = cdb.copy_to_bytes();
        match journal.journal_write(cdb_addr, cdb_bytes) {
            Ok(()) => {},
            Err(JournalError::NotEnoughSpace) => {
                self.must_abort = Ghost(true);
                return Err(KvError::OutOfSpace);
            },
            _ => {
                assert(false);
                self.must_abort = Ghost(true);
                return Err(KvError::InternalError);
            }
        };

        self.status = Ghost(KeyTableStatus::Inconsistent);
        Ok(row_addr)
    }

    #[inline]
    exec fn create_step2<PermFactory>(
        &self,
        k: &K,
        item_addr: u64,
        journal: &mut Journal<PM>,
        row_addr: u64,
        Tracked(perm_factory): Tracked<&PermFactory>,
    )
        where
            PermFactory: PermissionFactory<Seq<u8>>,
        requires
            self.inv(old(journal)@),
            self.status@ is Inconsistent,
            old(journal).valid(),
            self@.tentative is Some,
            !self@.tentative.unwrap().key_info.contains_key(*k),
            !self@.tentative.unwrap().item_addrs().contains(item_addr),
            0 < self.free_list@.len(),
            row_addr == self.free_list@.last(),
            forall|addr: int|
                row_addr + self.sm.row_metadata_start <= addr < row_addr + self.sm.table.row_size ==>
                !(#[trigger] old(journal)@.journaled_addrs.contains(addr)),
            perm_factory.id() == old(journal)@.powerpm_id,
            self.perm_factory_permits_states_equivalent_for_me(old(journal)@, *perm_factory),
        ensures
            self.inv(final(journal)@),
            final(journal).valid(),
            final(journal)@.powerpm_id == old(journal)@.powerpm_id,
            final(journal)@.journaled_addrs == old(journal)@.journaled_addrs,
            final(journal)@.matches_except_in_range(old(journal)@, self@.sm.start() as int, self@.sm.end() as int),
            final(journal)@.remaining_capacity == old(journal)@.remaining_capacity,
            recover_object::<K>(final(journal)@.commit_state, row_addr + self.sm.row_key_start,
                                row_addr + self.sm.row_key_crc_start as u64) == Some(*k),
            recover_object::<KeyTableRowMetadata>(
                final(journal)@.commit_state, row_addr + self.sm.row_metadata_start,
                row_addr + self.sm.row_metadata_crc_start
            ) == Some(KeyTableRowMetadata{ item_addr, list_addr: 0 }),
            seqs_match_except_in_range(old(journal)@.commit_state, final(journal)@.commit_state,
                                       row_addr + self.sm.row_metadata_start,
                                       row_addr + self.sm.table.row_size),
    {
        proof {
            journal.lemma_valid_implications();
            broadcast use pmcopy_axioms;
            broadcast use group_validate_row_addr;
            broadcast use broadcast_seqs_match_in_range_can_narrow_range;
            broadcast use group_update_bytes_effect;
        }

        let ghost iv = self.internal_view().apply_undo_records(self.undo_records@, self.sm).unwrap();

        proof {
            let ghost free_list_pos = self.free_list@.len() - 1;
            assert(0 <= free_list_pos < iv.free_list.len() && iv.free_list[free_list_pos as int] == row_addr) by {
                self.internal_view().lemma_apply_undo_records_only_appends_to_free_list(
                    self.undo_records@, self.sm
                );
            }
            Self::lemma_writing_to_free_slot_has_permission_later_forall(
                iv,
                journal@.durable_state,
                self.sm,
                journal@.constants,
                free_list_pos as int,
                row_addr,
                *perm_factory,
            );
        }

        let key_addr = row_addr + self.sm.row_key_start;
        let key_bytes_owned = k.copy_to_bytes();
        let key_bytes = key_bytes_owned.as_slice();
        let tracked perm = perm_factory.grant_permission();
        journal.write_slice::<PermFactory::Perm>(key_addr, key_bytes, Tracked(perm));
        let key_crc_addr = row_addr + self.sm.row_key_crc_start;
        let key_crc = calculate_crc_bytes(key_bytes);
        let tracked perm = perm_factory.grant_permission();
        journal.write_object::<_, PermFactory::Perm>(key_crc_addr, &key_crc, Tracked(perm));

        let rm = KeyTableRowMetadata{ item_addr, list_addr: 0 };
        let rm_bytes_owned = rm.copy_to_bytes();
        let rm_bytes = rm_bytes_owned.as_slice();
        let metadata_addr = row_addr + self.sm.row_metadata_start;
        let tracked perm = perm_factory.grant_permission();
        journal.write_slice::<PermFactory::Perm>(metadata_addr, rm_bytes, Tracked(perm));
        let rm_crc_addr = row_addr + self.sm.row_metadata_crc_start;
        let rm_crc = calculate_crc_bytes(rm_bytes);
        let tracked perm = perm_factory.grant_permission();
        journal.write_object::<_, PermFactory::Perm>(rm_crc_addr, &rm_crc, Tracked(perm));
    }

    pub exec fn create<PermFactory>(
        &mut self,
        k: &K,
        item_addr: u64,
        journal: &mut Journal<PM>,
        Tracked(perm_factory): Tracked<&PermFactory>,
    ) -> (result: Result<(), KvError>)
        where
            PermFactory: PermissionFactory<Seq<u8>>,
        requires
            old(self).valid(old(journal)@),
            old(journal).valid(),
            old(self)@.tentative is Some,
            !old(self)@.tentative.unwrap().key_info.contains_key(*k),
            !old(self)@.tentative.unwrap().item_addrs().contains(item_addr),
            perm_factory.id() == old(journal)@.powerpm_id,
            old(self).perm_factory_permits_states_equivalent_for_me(old(journal)@, *perm_factory),
        ensures
            final(self).valid(final(journal)@),
            final(journal).valid(),
            final(journal)@.powerpm_id == old(journal)@.powerpm_id,
            final(journal)@.matches_except_in_range(old(journal)@, final(self)@.sm.start() as int, final(self)@.sm.end() as int),
            match result {
                Ok(()) => {
                    &&& final(self)@ == (KeyTableView {
                        tentative: Some(old(self)@.tentative.unwrap().create(*k, item_addr)),
                        used_slots: final(self)@.used_slots,
                        ..old(self)@
                    })
                    &&& final(self)@.used_slots <= old(self)@.used_slots + 1
                    &&& final(journal)@.remaining_capacity >= old(journal)@.remaining_capacity -
                           spec_journal_entry_overhead() - u64::spec_size_of()
                },
                Err(KvError::OutOfSpace) => {
                    &&& final(self)@ == (KeyTableView {
                        tentative: None,
                        ..old(self)@
                    })
                    &&& {
                           ||| old(journal)@.remaining_capacity <
                                  spec_journal_entry_overhead() +
                                  u64::spec_size_of()
                           ||| final(self)@.used_slots == final(self)@.sm.num_rows()
                    }
                },
                _ => false,
            },
    {
        let row_addr = match self.create_step1(k, item_addr, journal) {
            Ok(r) => r,
            Err(e) => { return Err(e); },
        };
        self.create_step2::<PermFactory>(k, item_addr, journal, row_addr, Tracked(perm_factory));

        let rm = KeyTableRowMetadata{ item_addr, list_addr: 0 };
        let _ = self.free_list.pop();

        self.memory_mapping = Ghost(self.memory_mapping@.create(row_addr, *k, rm));

        let cki = ConcreteKeyInfo{ row_addr, rm };
        self.m.insert(k.clone_provable(), cki);
        assert(self.m@.remove(*k) =~= old(self).m@);

        let undo_record = KeyUndoRecord::UndoCreate{ row_addr, k: *k };
        assert(self.internal_view().apply_undo_record(undo_record) =~= Some(old(self).internal_view()));
        self.undo_records.push(undo_record);
        assert(self.internal_view().apply_undo_records(self.undo_records@, self.sm) ==
               old(self).internal_view().apply_undo_records(old(self).undo_records@, self.sm)) by {
            assert(self.undo_records@.drop_last() =~= old(self).undo_records@);
            assert(self.undo_records@.last() =~= undo_record);
        }

        self.status = Ghost(KeyTableStatus::Quiescent);

        assert(self.valid(journal@)) by {
            broadcast use broadcast_seqs_match_in_range_can_narrow_range;
            broadcast use group_validate_row_addr;
        }

        assert(self@.tentative =~= Some(old(self)@.tentative.unwrap().create(*k, item_addr)));
        Ok(())
    }

    pub exec fn delete<PermFactory>(
        &mut self,
        k: &K,
        row_addr: u64,
        rm: KeyTableRowMetadata,
        journal: &mut Journal<PM>,
        Tracked(perm_factory): Tracked<&PermFactory>,
    ) -> (result: Result<(), KvError>)
        where
            PermFactory: PermissionFactory<Seq<u8>>,
        requires
            old(self).valid(old(journal)@),
            old(journal).valid(),
            old(self)@.tentative is Some,
            old(self)@.tentative.unwrap().key_info.contains_key(*k),
            old(self)@.tentative.unwrap().key_info[*k] == rm,
            old(self).key_corresponds_to_key_addr(*k, row_addr),
            old(self).perm_factory_permits_states_equivalent_for_me(old(journal)@, *perm_factory),
        ensures
            final(self).valid(final(journal)@),
            final(journal).valid(),
            final(journal)@.powerpm_id == old(journal)@.powerpm_id,
            final(journal)@.matches_except_in_range(old(journal)@, final(self)@.sm.start() as int, final(self)@.sm.end() as int),
            match result {
                Ok(()) => {
                    &&& final(self)@ == (KeyTableView {
                        tentative: Some(old(self)@.tentative.unwrap().delete(*k)),
                        ..old(self)@
                    })
                    &&& final(journal)@.remaining_capacity >= old(journal)@.remaining_capacity -
                           spec_journal_entry_overhead() - u64::spec_size_of()
                },
                Err(KvError::OutOfSpace) => {
                    &&& final(self)@ == (KeyTableView {
                        tentative: None,
                        ..old(self)@
                    })
                    &&& old(journal)@.remaining_capacity <
                           spec_journal_entry_overhead() +
                           u64::spec_size_of()
                },
                _ => false,
            },
    {
        proof {
            journal.lemma_valid_implications();
            self.lemma_valid_implications(journal@);
            broadcast use pmcopy_axioms;
            broadcast use group_validate_row_addr;
            broadcast use broadcast_seqs_match_in_range_can_narrow_range;
            broadcast use group_update_bytes_effect;
        }

        let cdb_addr = row_addr + self.sm.row_cdb_start;
        let cdb = CDB_FALSE;
        let cdb_bytes = cdb.copy_to_bytes();
        match journal.journal_write(cdb_addr, cdb_bytes) {
            Ok(()) => {},
            Err(JournalError::NotEnoughSpace) => {
                self.must_abort = Ghost(true);
                return Err(KvError::OutOfSpace);
            },
            _ => {
                assert(false);
                self.must_abort = Ghost(true);
                return Err(KvError::InternalError);
            }
        };

        assert(self.memory_mapping@.valid(self.sm));
        assert(self.memory_mapping == old(self).memory_mapping);
        self.memory_mapping =
            Ghost(self.memory_mapping@.delete(row_addr, *k, rm, self.pending_deallocations@.len()));
        assert(self.memory_mapping@.undo_delete(row_addr, *k, rm) =~= Some(old(self).memory_mapping@));

        self.m.remove(k);
        assert(self.m@.insert(*k, ConcreteKeyInfo{ row_addr, rm }) == old(self).m@);
        self.pending_deallocations.push(row_addr);

        let undo_record = KeyUndoRecord::UndoDelete{ row_addr, k: *k, rm };
        assert(self.internal_view().apply_undo_record(undo_record) =~= Some(old(self).internal_view()));
        self.undo_records.push(undo_record);
        assert(self.internal_view().apply_undo_records(self.undo_records@, self.sm) ==
               old(self).internal_view().apply_undo_records(old(self).undo_records@, self.sm)) by {
            assert(self.undo_records@.drop_last() =~= old(self).undo_records@);
            assert(self.undo_records@.last() =~= undo_record);
        }

        proof {
            broadcast use broadcast_seqs_match_in_range_can_narrow_range;
            broadcast use group_validate_row_addr;
        }

        assert(self.valid(journal@));
        assert(self@.tentative =~= Some(old(self)@.tentative.unwrap().delete(*k)));
        Ok(())
    }

    #[inline]
    exec fn update_step1(
        &mut self,
        k: &K,
        row_addr: u64,
        new_rm: KeyTableRowMetadata,
        former_rm: KeyTableRowMetadata,
        journal: &mut Journal<PM>,
    ) -> (result: Result<(), KvError>)
        requires
            old(self).valid(old(journal)@),
            old(journal).valid(),
            old(self)@.tentative is Some,
            old(self)@.tentative.unwrap().key_info.contains_key(*k),
            old(self).key_corresponds_to_key_addr(*k, row_addr),
            old(self)@.tentative.unwrap().key_info[*k] == former_rm,
            ({
                ||| new_rm.item_addr == former_rm.item_addr
                ||| !old(self)@.tentative.unwrap().item_addrs().contains(new_rm.item_addr)
            }),
            ({
                ||| new_rm.list_addr == 0
                ||| new_rm.list_addr == former_rm.list_addr
                ||| !old(self)@.tentative.unwrap().list_addrs().contains(new_rm.list_addr)
            }),
        ensures
            final(journal).valid(),
            final(journal)@.powerpm_id == old(journal)@.powerpm_id,
            match result {
                Ok(()) => {
                    &&& *final(self) == Self{ status: Ghost(KeyTableStatus::Inconsistent), ..*old(self) }
                    &&& final(self).inv(final(journal)@)
                    &&& final(self).internal_view().consistent_with_journaled_addrs(final(journal)@.journaled_addrs, final(self).sm)
                    &&& final(journal)@.matches_except_in_range(old(journal)@, row_addr + final(self).sm.row_metadata_start,
                                                       row_addr + final(self).sm.row_metadata_crc_start + u64::spec_size_of())
                    &&& recover_object::<KeyTableRowMetadata>(
                        final(journal)@.commit_state, row_addr + final(self).sm.row_metadata_start,
                        row_addr + final(self).sm.row_metadata_crc_start
                    ) == Some(new_rm)
                    &&& final(journal)@.remaining_capacity >= old(journal)@.remaining_capacity
                          - spec_journal_entry_overhead()
                          - KeyTableRowMetadata::spec_size_of()
                          - spec_journal_entry_overhead()
                          - u64::spec_size_of()
                },
                Err(KvError::OutOfSpace) => {
                    &&& final(journal)@.matches_except_in_range(old(journal)@, final(self)@.sm.start() as int, final(self)@.sm.end() as int)
                    &&& final(self).valid(final(journal)@)
                    &&& final(self)@ == KeyTableView { tentative: None, ..old(self)@ }
                    &&& old(journal)@.remaining_capacity <
                          spec_journal_entry_overhead()
                          + KeyTableRowMetadata::spec_size_of()
                          + spec_journal_entry_overhead()
                          + u64::spec_size_of()
                },
                _ => false,
            },
    {
        proof {
            journal.lemma_valid_implications();
            self.lemma_valid_implications(journal@);
            broadcast use pmcopy_axioms;
            broadcast use group_validate_row_addr;
            broadcast use group_update_bytes_effect;
        }

        self.status = Ghost(KeyTableStatus::Inconsistent);

        let metadata_addr = row_addr + self.sm.row_metadata_start;
        let rm_bytes = new_rm.copy_to_bytes();
        let rm_crc = calculate_crc_bytes(rm_bytes.as_slice());
        match journal.journal_write(metadata_addr, rm_bytes) {
            Ok(()) => {},
            Err(JournalError::NotEnoughSpace) => {
                self.status = Ghost(KeyTableStatus::Quiescent);
                self.must_abort = Ghost(true);
                return Err(KvError::OutOfSpace);
            },
            _ => {
                assert(false);
                self.status = Ghost(KeyTableStatus::Quiescent);
                self.must_abort = Ghost(true);
                return Err(KvError::InternalError);
            }
        };

        let rm_crc_addr = row_addr + self.sm.row_metadata_crc_start;
        let rm_crc_bytes = rm_crc.copy_to_bytes();
        match journal.journal_write(rm_crc_addr, rm_crc_bytes) {
            Ok(()) => {},
            Err(JournalError::NotEnoughSpace) => {
                self.status = Ghost(KeyTableStatus::Quiescent);
                self.must_abort = Ghost(true);
                return Err(KvError::OutOfSpace);
            },
            _ => {
                assert(false);
                self.status = Ghost(KeyTableStatus::Quiescent);
                self.must_abort = Ghost(true);
                return Err(KvError::InternalError);
            }
        };

        Ok(())
    }

    pub exec fn update<PermFactory>(
        &mut self,
        k: &K,
        row_addr: u64,
        new_rm: KeyTableRowMetadata,
        former_rm: KeyTableRowMetadata,
        journal: &mut Journal<PM>,
        Tracked(perm_factory): Tracked<&PermFactory>,
    ) -> (result: Result<(), KvError>)
        where
            PermFactory: PermissionFactory<Seq<u8>>,
        requires
            old(self).valid(old(journal)@),
            old(journal).valid(),
            old(self)@.tentative is Some,
            old(self)@.tentative.unwrap().key_info.contains_key(*k),
            old(self).key_corresponds_to_key_addr(*k, row_addr),
            old(self)@.tentative.unwrap().key_info[*k] == former_rm,
            ({
                ||| new_rm.item_addr == former_rm.item_addr
                ||| !old(self)@.tentative.unwrap().item_addrs().contains(new_rm.item_addr)
            }),
            ({
                ||| new_rm.list_addr == 0
                ||| new_rm.list_addr == former_rm.list_addr
                ||| !old(self)@.tentative.unwrap().list_addrs().contains(new_rm.list_addr)
            }),
            old(self).perm_factory_permits_states_equivalent_for_me(old(journal)@, *perm_factory),
        ensures
            final(self).valid(final(journal)@),
            final(journal).valid(),
            final(journal)@.powerpm_id == old(journal)@.powerpm_id,
            final(journal)@.matches_except_in_range(old(journal)@, final(self)@.sm.start() as int, final(self)@.sm.end() as int),
            match result {
                Ok(()) => {
                    &&& final(self)@ == (KeyTableView {
                        tentative: Some(old(self)@.tentative.unwrap().update(*k, new_rm, former_rm)),
                        used_slots: final(self)@.used_slots,
                        ..old(self)@
                    })
                    &&& final(self)@.used_slots <= old(self)@.used_slots + 1
                    &&& final(journal)@.remaining_capacity >= old(journal)@.remaining_capacity
                          - spec_journal_entry_overhead()
                          - KeyTableRowMetadata::spec_size_of()
                          - spec_journal_entry_overhead()
                          - u64::spec_size_of()
                },
                Err(KvError::OutOfSpace) => {
                    &&& final(self)@ == (KeyTableView {
                        tentative: None,
                        ..old(self)@
                    })
                    &&& old(journal)@.remaining_capacity <
                          spec_journal_entry_overhead()
                          + KeyTableRowMetadata::spec_size_of()
                          + spec_journal_entry_overhead()
                          + u64::spec_size_of()
                },
                _ => false,
            },
    {
        match self.update_step1(k, row_addr, new_rm, former_rm, journal) {
            Ok(()) => {},
            Err(e) => { return Err(e); },
        }

        assert(self.memory_mapping@.valid(self.sm));
        assert(self.memory_mapping == old(self).memory_mapping);
        self.memory_mapping = Ghost(self.memory_mapping@.update(row_addr, *k, new_rm, former_rm));
        assert(self.memory_mapping@.undo_update(row_addr, *k, former_rm) =~= Some(old(self).memory_mapping@));

        self.m.insert(k.clone_provable(), ConcreteKeyInfo{ row_addr, rm: new_rm });
        assert(self.m@.insert(*k, ConcreteKeyInfo{ row_addr, rm: former_rm }) == old(self).m@);

        let undo_record = KeyUndoRecord::UndoUpdate{ row_addr, k: *k, former_rm: former_rm };
        assert(self.internal_view().apply_undo_record(undo_record) =~= Some(old(self).internal_view()));
        self.undo_records.push(undo_record);
        assert(self.internal_view().apply_undo_records(self.undo_records@, self.sm) ==
               old(self).internal_view().apply_undo_records(old(self).undo_records@, self.sm)) by {
            assert(self.undo_records@.drop_last() =~= old(self).undo_records@);
            assert(self.undo_records@.last() =~= undo_record);
        }

        self.status = Ghost(KeyTableStatus::Quiescent);

        assert(journal@.matches_except_in_range(old(journal)@,
                                                self@.sm.start() as int,
                                                self@.sm.end() as int)) by {
            broadcast use group_validate_row_addr;
            journal@.lemma_matches_except_in_range_can_widen(
                old(journal)@,
                row_addr + self.sm.row_metadata_start,
                row_addr + self.sm.row_metadata_crc_start + u64::spec_size_of(),
                self@.sm.start() as int,
                self@.sm.end() as int,
            );
        }

        assert(self.valid(journal@)) by {
            broadcast use broadcast_seqs_match_in_range_can_narrow_range;
            broadcast use group_validate_row_addr;
        }

        assert(self@.tentative =~= Some(old(self)@.tentative.unwrap().update(*k, new_rm, former_rm)));
        Ok(())
    }

    pub exec fn get_keys(
        &self,
        journal: &Journal<PM>,
    ) -> (result: Vec<K>)
        requires
            self.valid(journal@),
            self@.tentative is Some,
        ensures
            result@.to_set() == self@.tentative.unwrap().key_info.dom(),
            result@.no_duplicates(),
    {
        broadcast use vstd::std_specs::hash::group_hash_axioms;

        let mut result = Vec::<K>::new();
        let keys = self.m.keys();
        for k in iter: keys
            invariant
                result@ == iter.seq().take(iter.index@).unref(),
        {
            result.push(*k);
        }

        assert(result@.to_set() =~= self@.tentative.unwrap().key_info.dom()) by {
            assert(keys.remaining().take(keys.remaining().len() as int) == keys.remaining());
//            assert(keys.remaining().to_set() == self.m@.dom());
//            assert(keys@.1.take(keys@.1.len() as int) =~= keys@.1);
            assert(self.m@.dom() =~= self@.tentative.unwrap().key_info.dom());
        }

        result
    }
}

}

