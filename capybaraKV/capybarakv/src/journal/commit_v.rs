use vstd::prelude::*;
use crate::pmem::crc_t::*;
use crate::pmem::pmcopy_t::*;
use crate::pmem::pmemspec_t::*;
use crate::pmem::pmemutil_v::*;
use crate::pmem::power_t::*;
use crate::pmem::power_v::*;
use crate::common::subrange_v::*;
use super::entry_v::*;
use super::impl_v::*;
use super::inv_v::*;
use super::recover_v::*;
use super::spec_v::*;

verus! {

impl <PM> Journal<PM>
where
    PM: PersistentMemoryRegion,
{
    proof fn lemma_write_journal_entry_initial_conditions(
        self,
        current_entry_index: usize,
        current_pos: u64,
        entry: JournalEntry,
    )
        requires
            self.inv(),
            self.status@ is WritingJournal,
            self.sm.journal_entries_start <= current_pos <= self.powerpm@.read_state.len(),
            entry == self.entries.entries[current_entry_index as int]@,
            parse_journal_entries(
                self.powerpm@.read_state.subrange(self.sm.journal_entries_start as int, current_pos as int)
            ) == Some(self.entries@.take(current_entry_index as int)),
            0 <= current_entry_index < self.entries@.len(),
            current_pos == self.sm.journal_entries_start +
                           space_needed_for_journal_entries_list(self.entries@.take(current_entry_index as int)),
        ensures
            current_pos + entry.space_needed() ==
                self.sm.journal_entries_start +
                space_needed_for_journal_entries_list(self.entries@.take(current_entry_index + 1)),
            0 <= current_pos,
            current_pos + entry.space_needed() <= self.sm.journal_entries_start + self.journal_length,
            current_pos + entry.space_needed() == self.sm.journal_entries_start + self.journal_length <==>
                 current_entry_index == self.entries@.len() - 1,
    {
        lemma_space_needed_for_journal_entries_list_increases(self.entries@, current_entry_index as int);
        lemma_space_needed_for_journal_entries_list_at_least_num_entries(self.entries@.take(current_entry_index as int));
        lemma_space_needed_for_journal_entries_list_monotonic(self.entries@, current_entry_index + 1,
                                                              self.entries@.len() as int);
        if current_entry_index < self.entries@.len() - 1 {
            lemma_space_needed_for_journal_entries_list_increases(self.entries@, current_entry_index + 1);
            lemma_space_needed_for_journal_entries_list_monotonic(self.entries@, current_entry_index + 1,
                                                                  current_entry_index + 2);
            lemma_space_needed_for_journal_entries_list_monotonic(self.entries@, current_entry_index + 2,
                                                                  self.entries@.len() as int);
        }
        assert(self.entries@ =~= self.entries@.take(self.entries@.len() as int));
        assert(entry == self.entries@[current_entry_index as int]);
    }

    #[inline]
    exec fn write_journal_entry<PermFactory>(
        &mut self,
        Ghost(original_durable_state): Ghost<Seq<u8>>,
        Ghost(original_read_state): Ghost<Seq<u8>>,
        current_entry_index: usize,
        current_pos: u64,
        crc_digest: &mut CrcDigest,
        Tracked(perm_factory): Tracked<&PermFactory>,
    ) -> (next_pos: u64)
        where
            PermFactory: PermissionFactory<Seq<u8>>,
        requires
            old(self).inv(),
            old(self).status@ is WritingJournal,
            recovers_to(original_durable_state, old(self).vm@, old(self).sm, old(self).constants),
            old(self).sm.journal_entries_start <= current_pos <= old(self).powerpm@.read_state.len(),
            parse_journal_entries(
                old(self).powerpm@.read_state.subrange(old(self).sm.journal_entries_start as int, current_pos as int)
            ) == Some(old(self).entries@.take(current_entry_index as int)),
            0 <= current_entry_index < old(self).entries@.len(),
            current_pos == old(self).sm.journal_entries_start +
                           space_needed_for_journal_entries_list(old(self).entries@.take(current_entry_index as int)),
            seqs_match_in_range(original_durable_state, old(self).powerpm@.durable_state,
                                  old(self).sm.app_area_start as int, old(self).sm.app_area_end as int),
            seqs_match_in_range(original_read_state, old(self).powerpm@.read_state,
                                  old(self).sm.app_area_start as int, old(self).sm.app_area_end as int),
            old(crc_digest).bytes_in_digest() ==
                old(self).powerpm@.read_state.subrange(old(self).sm.journal_entries_start as int, current_pos as int),
            perm_factory.id() == old(self)@.powerpm_id,
            forall|s1: Seq<u8>, s2: Seq<u8>| Self::recovery_equivalent_for_app(s1, s2) ==> #[trigger] perm_factory.permits(s1, s2),
        ensures
            final(self).inv(),
            *final(self) == (Self{
                powerpm: final(self).powerpm,
                ..*old(self)
            }),
            final(self).powerpm.constants() == old(self).powerpm.constants(),
            final(self).powerpm.id() == old(self).powerpm.id(),
            next_pos == current_pos + final(self).entries@[current_entry_index as int].space_needed(),
            seqs_match_in_range(original_durable_state, final(self).powerpm@.durable_state,
                                  final(self).sm.app_area_start as int, final(self).sm.app_area_end as int),
            seqs_match_in_range(original_read_state, final(self).powerpm@.read_state,
                                final(self).sm.app_area_start as int, final(self).sm.app_area_end as int),
            parse_journal_entries(final(self).powerpm@.read_state.subrange(final(self).sm.journal_entries_start as int,
                                                                 next_pos as int))
                == Some(final(self).entries@.take(current_entry_index + 1)),
            current_pos < next_pos <= final(self).sm.journal_entries_start + final(self).journal_length,
            next_pos == final(self).sm.journal_entries_start +
                       space_needed_for_journal_entries_list(final(self).entries@.take(current_entry_index + 1)),
            next_pos == final(self).sm.journal_entries_start + final(self).journal_length
                <==> current_entry_index == final(self).entries@.len() - 1,
            final(crc_digest).bytes_in_digest() ==
                final(self).powerpm@.read_state.subrange(final(self).sm.journal_entries_start as int, next_pos as int),
    {
        broadcast use axiom_bytes_len;
        broadcast use group_can_result_from_write_effect;
        
        let entry: &ConcreteJournalEntry = &self.entries.entries[current_entry_index];
        let num_bytes: u64 = entry.bytes_to_write.len() as u64;

        proof {
            self.lemma_write_journal_entry_initial_conditions(current_entry_index, current_pos, entry@);
        }

        // First, write the `start` field of the entry, which is the address that the entry
        // is referring to, to the next position in the journal.

        let tracked perm = perm_factory.grant_permission();
        self.powerpm.serialize_and_write::<PermFactory::Perm, u64>(current_pos, &entry.start, Tracked(perm));
        crc_digest.write(&entry.start);
        assert(crc_digest.bytes_in_digest() ==
               self.powerpm@.read_state.subrange(self.sm.journal_entries_start as int,
                                              current_pos + u64::spec_size_of())) by {
            lemma_concatenate_subranges(self.powerpm@.read_state, self.sm.journal_entries_start as int,
                                        current_pos as int, current_pos + u64::spec_size_of());
        }
    
        // Next, write the `num_bytes` field of the entry.
    
        let num_bytes_addr = current_pos + size_of::<u64>() as u64;
        let tracked perm = perm_factory.grant_permission();
        self.powerpm.serialize_and_write::<PermFactory::Perm, u64>(num_bytes_addr, &num_bytes, Tracked(perm));
        crc_digest.write(&num_bytes);
        assert(crc_digest.bytes_in_digest() ==
               self.powerpm@.read_state.subrange(self.sm.journal_entries_start as int,
                                              num_bytes_addr + u64::spec_size_of())) by {
            lemma_concatenate_subranges(self.powerpm@.read_state, self.sm.journal_entries_start as int,
                                        num_bytes_addr as int, num_bytes_addr + u64::spec_size_of());
        }
    
        // Next, write the `bytes_to_write` field of the entry.
    
        let bytes_to_write_addr = num_bytes_addr + size_of::<u64>() as u64;
        let bytes_to_write_as_slice = entry.bytes_to_write.as_slice();
        let tracked perm = perm_factory.grant_permission();
        self.powerpm.write::<PermFactory::Perm>(bytes_to_write_addr, bytes_to_write_as_slice, Tracked(perm));
        crc_digest.write_bytes(bytes_to_write_as_slice);
        assert(crc_digest.bytes_in_digest() ==
                  self.powerpm@.read_state.subrange(self.sm.journal_entries_start as int,
                                                 bytes_to_write_addr + num_bytes)) by {
            lemma_concatenate_subranges(self.powerpm@.read_state, self.sm.journal_entries_start as int,
                                        bytes_to_write_addr as int, bytes_to_write_addr + num_bytes);
        }
    
        let next_pos = bytes_to_write_addr + num_bytes;
        assert(parse_journal_entries(self.powerpm@.read_state.subrange(self.sm.journal_entries_start as int,
                                                                    next_pos as int))
                == Some(self.entries@.take(current_entry_index + 1))) by {
            let old_entries_bytes = self.powerpm@.read_state.subrange(self.sm.journal_entries_start as int,
                                                                   current_pos as int);
            let new_entries_bytes = self.powerpm@.read_state.subrange(self.sm.journal_entries_start as int,
                                                                   next_pos as int);
            assert(old_entries_bytes ==
                   old(self).powerpm@.read_state.subrange(self.sm.journal_entries_start as int,
                                                     current_pos as int)) by {
            }
            assert(new_entries_bytes =~= old_entries_bytes + entry.start.spec_to_bytes()
                                         + num_bytes.spec_to_bytes() + entry.bytes_to_write@);
            assert(parse_journal_entries(new_entries_bytes) ==
                   Some(self.entries@.take(current_entry_index as int).push(entry@))) by {
                lemma_parse_journal_entries_append(old_entries_bytes,
                                                   self.entries@.take(current_entry_index as int), entry@);
            }
            assert(self.entries@.take(current_entry_index as int).push(entry@) =~=
                   self.entries@.take(current_entry_index + 1));
        }

        proof {
            lemma_apply_journal_entries_doesnt_change_size(self@.read_state, self.entries@, self.sm);
        }

        next_pos
    }

    #[inline]
    exec fn write_journal_entries<PermFactory>(
        &mut self,
        Tracked(perm_factory): Tracked<&PermFactory>,
    ) -> (journal_entries_crc: u64)
        where
            PermFactory: PermissionFactory<Seq<u8>>,
        requires
            old(self).inv(),
            old(self).status@ is WritingJournal,
            perm_factory.id() == old(self)@.powerpm_id,
            forall|s1: Seq<u8>, s2: Seq<u8>| Self::recovery_equivalent_for_app(s1, s2) ==> #[trigger] perm_factory.permits(s1, s2),
        ensures
            final(self).inv(),
            *final(self) == (Self{
                powerpm: final(self).powerpm,
                ..*old(self)
            }),
            final(self).powerpm.constants() == old(self).powerpm.constants(),
            final(self).powerpm.id() == old(self).powerpm.id(),
            seqs_match_in_range(old(self).powerpm@.durable_state, final(self).powerpm@.durable_state,
                                  final(self).sm.app_area_start as int, final(self).sm.app_area_end as int),
            seqs_match_in_range(old(self).powerpm@.read_state, final(self).powerpm@.read_state,
                                  final(self).sm.app_area_start as int, final(self).sm.app_area_end as int),
            parse_journal_entries(extract_section(final(self).powerpm@.read_state, final(self).sm.journal_entries_start as int,
                                                 final(self).journal_length as nat))
                == Some(final(self).entries@),
            journal_entries_crc ==
                spec_crc_u64(extract_section(final(self).powerpm@.read_state, final(self).sm.journal_entries_start as int,
                                            final(self).journal_length as nat)),
    {
        let mut current_entry_index: usize = 0;
        let mut current_pos = self.sm.journal_entries_start;
        let end_pos = current_pos + self.journal_length;
        let ghost original_durable_state = self.powerpm@.durable_state;
        let ghost original_read_state = self.powerpm@.read_state;
        assert(self.powerpm@.read_state.subrange(self.sm.journal_entries_start as int, current_pos as int)
               =~= Seq::<u8>::empty());
        assert(self.entries@.take(current_entry_index as int) =~= Seq::<JournalEntry>::empty());
        let mut crc_digest = CrcDigest::new();
        proof {
            lemma_space_needed_for_journal_entries_list_zero_iff_journal_empty(self.entries@);
        }
        while current_pos < end_pos
            invariant
                self.inv(),
                self.status@ is WritingJournal,
                self.powerpm.constants() == old(self).powerpm.constants(),
                self.powerpm.id() == old(self).powerpm.id(),
                end_pos == self.sm.journal_entries_start + self.journal_length,
                recovers_to(original_durable_state, self.vm@, self.sm, self.constants),
                parse_journal_entries(
                    self.powerpm@.read_state.subrange(self.sm.journal_entries_start as int, current_pos as int)
                ) == Some(self.entries@.take(current_entry_index as int)),
                0 <= current_entry_index <= self.entries@.len(),
                self.sm.journal_entries_start <= current_pos <= end_pos,
                current_pos == end_pos <==> current_entry_index == self.entries@.len(),
                current_pos == self.sm.journal_entries_start +
                               space_needed_for_journal_entries_list(self.entries@.take(current_entry_index as int)),
                seqs_match_in_range(original_durable_state, self.powerpm@.durable_state,
                                  self.sm.app_area_start as int, self.sm.app_area_end as int),
                seqs_match_in_range(original_read_state, self.powerpm@.read_state,
                self.sm.app_area_start as int, self.sm.app_area_end as int),
                *self == (Self{ powerpm: self.powerpm, ..*old(self) }),
                crc_digest.bytes_in_digest() ==
                    self.powerpm@.read_state.subrange(self.sm.journal_entries_start as int, current_pos as int),
                perm_factory.id() == self@.powerpm_id,
                forall|s1: Seq<u8>, s2: Seq<u8>| Self::recovery_equivalent_for_app(s1, s2) ==> #[trigger] perm_factory.permits(s1, s2),
            decreases
                end_pos - current_pos,
        {
            current_pos = self.write_journal_entry::<PermFactory>(Ghost(original_durable_state), Ghost(original_read_state),
                                                                  current_entry_index, current_pos,
                                                                  &mut crc_digest,
                                                                  Tracked(perm_factory));
            assert(current_entry_index < u64::MAX) by {
                lemma_space_needed_for_journal_entries_list_at_least_num_entries(self.entries@);
            }
            current_entry_index = current_entry_index + 1;
        }
        assert(self.entries@ == self.entries@.take(current_entry_index as int));
        crc_digest.sum64()
    }

    // Writing to the journal metadata area (journal length, its CRC, and
    // the journal entries CRC) doesn't affect recovery when the journal
    // isn't committed, so any crash state such a write can produce is
    // recovery-equivalent for the app.
    proof fn lemma_partial_write_to_journal_metadata_preserves_recovery(
        s1: Seq<u8>,
        s2: Seq<u8>,
        addr: int,
        bytes: Seq<u8>,
        vm: JournalVersionMetadata,
        sm: JournalStaticMetadata,
        constants: JournalConstants,
    )
        requires
            recovers_to(s1, vm, sm, constants),
            can_result_from_partial_write(s2, s1, addr, bytes),
            sm.journal_length_start <= addr,
            addr + bytes.len() <= sm.journal_entries_start,
        ensures
            recovers_to(s2, vm, sm, constants),
            seqs_match_in_range(s1, s2, sm.app_area_start as int, sm.app_area_end as int),
            Self::recovery_equivalent_for_app(s1, s2),
    {
        broadcast use broadcast_can_result_from_partial_write_effect_on_subranges;
        assert(seqs_match_except_in_range(s1, s2, sm.journal_length_start as int, sm.journal_entries_end as int));
        lemma_recovery_doesnt_depend_on_journal_contents_when_uncommitted(s1, s2, vm, sm, constants);
    }

    // Once the journal length, its CRC, and the journal entries CRC have
    // been written after the journal entries, both the journal length and
    // the journal entries are recoverable.
    proof fn lemma_journal_recoverable_after_writing_metadata(
        s: Seq<u8>,
        vm: JournalVersionMetadata,
        sm: JournalStaticMetadata,
        journal_length: u64,
        journal_length_crc: u64,
        journal_entries_crc: u64,
        entries: Seq<JournalEntry>,
    )
        requires
            validate_static_metadata(sm, vm),
            sm.app_area_end == s.len(),
            sm.journal_entries_start + journal_length <= sm.journal_entries_end,
            journal_length_crc == spec_crc_u64(journal_length.spec_to_bytes()),
            journal_entries_crc ==
                spec_crc_u64(extract_section(s, sm.journal_entries_start as int, journal_length as nat)),
            parse_journal_entries(extract_section(s, sm.journal_entries_start as int, journal_length as nat))
                == Some(entries),
        ensures ({
            let s2 = update_bytes(s, sm.journal_length_start as int, journal_length.spec_to_bytes());
            let s3 = update_bytes(s2, sm.journal_length_crc_start as int, journal_length_crc.spec_to_bytes());
            let s4 = update_bytes(s3, sm.journal_entries_crc_start as int, journal_entries_crc.spec_to_bytes());
            &&& recover_journal_length(s4, sm) == Some(journal_length)
            &&& recover_journal_entries(s4, sm, journal_length) == Some(entries)
        }),
    {
        broadcast use group_update_bytes_effect;
        broadcast use pmcopy_axioms;
    }

    // Writes one `u64` field of the journal metadata (the journal length,
    // its CRC, or the journal entries CRC) to `addr`.
    #[inline]
    exec fn write_journal_metadata_field<PermFactory>(
        &mut self,
        addr: u64,
        value: u64,
        Tracked(perm_factory): Tracked<&PermFactory>,
    )
        where
            PermFactory: PermissionFactory<Seq<u8>>,
        requires
            old(self).inv(),
            old(self).status@ is WritingJournal,
            old(self).sm.journal_length_start <= addr,
            addr + u64::spec_size_of() <= old(self).sm.journal_entries_start,
            perm_factory.id() == old(self)@.powerpm_id,
            forall|s1: Seq<u8>, s2: Seq<u8>| Self::recovery_equivalent_for_app(s1, s2) ==> #[trigger] perm_factory.permits(s1, s2),
        ensures
            final(self).inv(),
            final(self).powerpm.constants() == old(self).powerpm.constants(),
            final(self).powerpm.id() == old(self).powerpm.id(),
            *final(self) == (Self{
                powerpm: final(self).powerpm,
                ..*old(self)
            }),
            final(self).powerpm@.read_state ==
                update_bytes(old(self).powerpm@.read_state, addr as int, value.spec_to_bytes()),
            seqs_match_in_range(old(self).powerpm@.durable_state, final(self).powerpm@.durable_state,
                                final(self).sm.app_area_start as int, final(self).sm.app_area_end as int),
            seqs_match_in_range(old(self).powerpm@.read_state, final(self).powerpm@.read_state,
                                final(self).sm.app_area_start as int, final(self).sm.app_area_end as int),
    {
        broadcast use axiom_bytes_len;

        let ghost durable_state = self.powerpm@.durable_state;
        proof {
            assert(recovers_to(durable_state, self.vm@, self.sm, self.constants));
            assert forall|s: Seq<u8>| #[trigger] can_result_from_partial_write(s, durable_state, addr as int,
                                                                              value.spec_to_bytes())
                implies perm_factory.permits(durable_state, s) by {
                Self::lemma_partial_write_to_journal_metadata_preserves_recovery(
                    durable_state, s, addr as int, value.spec_to_bytes(), self.vm@, self.sm, self.constants
                );
            }
        }

        let tracked perm = perm_factory.grant_permission();
        self.powerpm.serialize_and_write::<PermFactory::Perm, u64>(addr, &value, Tracked(perm));

        proof {
            broadcast use broadcast_update_bytes_effect_on_subranges;
            Self::lemma_partial_write_to_journal_metadata_preserves_recovery(
                durable_state, self.powerpm@.durable_state, addr as int, value.spec_to_bytes(),
                self.vm@, self.sm, self.constants
            );
            lemma_apply_journal_entries_doesnt_change_size(self@.read_state, self.entries@, self.sm);
        }
    }

    #[inline]
    exec fn write_journal_metadata<PermFactory>(&mut self, Tracked(perm_factory): Tracked<&PermFactory>)
        where
            PermFactory: PermissionFactory<Seq<u8>>,
        requires
            old(self).inv(),
            old(self).status@ is WritingJournal,
            perm_factory.id() == old(self)@.powerpm_id,
            forall|s1: Seq<u8>, s2: Seq<u8>| Self::recovery_equivalent_for_app(s1, s2) ==> #[trigger] perm_factory.permits(s1, s2),
        ensures
            final(self).inv(),
            final(self).powerpm.constants() == old(self).powerpm.constants(),
            final(self).powerpm.id() == old(self).powerpm.id(),
            *final(self) == (Self{
                powerpm: final(self).powerpm,
                ..*old(self)
            }),
            final(self).powerpm@.flush_predicted(),
            seqs_match_in_range(old(self).powerpm@.durable_state, final(self).powerpm@.durable_state,
                                final(self).sm.app_area_start as int, final(self).sm.app_area_end as int),
            seqs_match_in_range(old(self).powerpm@.read_state, final(self).powerpm@.read_state,
                                final(self).sm.app_area_start as int, final(self).sm.app_area_end as int),
            recover_journal_length(final(self).powerpm@.read_state, final(self).sm) == Some(final(self).journal_length),
            recover_journal_entries(final(self).powerpm@.read_state, final(self).sm, final(self).journal_length) == Some(final(self).entries@),
    {
        let journal_length_crc = calculate_crc(&self.journal_length);
        let journal_entries_crc = self.write_journal_entries::<PermFactory>(Tracked(perm_factory));
        let ghost entries_written_read_state = self.powerpm@.read_state;

        proof {
            assert(validate_static_metadata(self.sm, self.vm@));
        }

        self.write_journal_metadata_field::<PermFactory>(self.sm.journal_length_start, self.journal_length,
                                                         Tracked(perm_factory));
        self.write_journal_metadata_field::<PermFactory>(self.sm.journal_length_crc_start, journal_length_crc,
                                                         Tracked(perm_factory));
        self.write_journal_metadata_field::<PermFactory>(self.sm.journal_entries_crc_start, journal_entries_crc,
                                                         Tracked(perm_factory));
        self.powerpm.flush();

        proof {
            Self::lemma_journal_recoverable_after_writing_metadata(
                entries_written_read_state, self.vm@, self.sm, self.journal_length, journal_length_crc,
                journal_entries_crc, self.entries@
            );
        }
    }

    #[inline]
    exec fn mark_journal_committed<Perm>(
        &mut self,
        Ghost(original_durable_state): Ghost<Seq<u8>>,
        Ghost(original_read_state): Ghost<Seq<u8>>,
        Ghost(original_commit_state): Ghost<Seq<u8>>,
        Tracked(perm): Tracked<Perm>,
    ) -> (result: Tracked<Perm::Completion>)
        where
            Perm: CheckPermission<Seq<u8>>,
        requires
            old(self).inv(),
            old(self).status@ is WritingJournal,
            old(self).powerpm@.flush_predicted(),
            recovers_to(original_durable_state, old(self).vm@, old(self).sm, old(self).constants),
            seqs_match_except_in_range(original_durable_state, original_read_state,
                                       old(self).sm.app_area_start as int, old(self).sm.app_area_end as int),
            seqs_match_in_range(original_durable_state, old(self).powerpm@.durable_state,
                                old(self).sm.app_area_start as int, old(self).sm.app_area_end as int),
            seqs_match_in_range(original_read_state, old(self).powerpm@.read_state,
                                old(self).sm.app_area_start as int, old(self).sm.app_area_end as int),
            apply_journal_entries(original_read_state, old(self).entries@, old(self).sm) == Some(original_commit_state),
            recover_committed_cdb(original_read_state, old(self).sm) == Some(false),
            recovers_to(original_read_state, old(self).vm@, old(self).sm, old(self).constants),
            recover_journal_length(old(self).powerpm@.read_state, old(self).sm) == Some(old(self).journal_length),
            recover_journal_entries(old(self).powerpm@.read_state, old(self).sm, old(self).journal_length) ==
                Some(old(self).entries@),
            perm.id() == old(self)@.powerpm_id,
            forall|s1: Seq<u8>, s2: Seq<u8>| ({
                    &&& spec_recovery_equivalent_for_app(s1, original_durable_state)
                    &&& spec_recovery_equivalent_for_app(s2, original_commit_state)
                } || {
                    &&& spec_recovery_equivalent_for_app(s1, original_durable_state)
                    &&& spec_recovery_equivalent_for_app(s2, original_durable_state)
                })
                ==> #[trigger] perm.permits(s1, s2),
            recovers_to(original_commit_state, old(self).vm@, old(self).sm, old(self).constants),
        ensures
            final(self).inv(),
            final(self).powerpm.constants() == old(self).powerpm.constants(),
            final(self).powerpm.id() == old(self).powerpm.id(),
            *final(self) == (Self{
                status: Ghost(JournalStatus::Committed),
                powerpm: final(self).powerpm,
                ..*old(self)
            }),
            seqs_match_in_range(original_durable_state, final(self).powerpm@.durable_state,
                                final(self).sm.app_area_start as int, final(self).sm.app_area_end as int),
            seqs_match_in_range(original_read_state, final(self).powerpm@.read_state,
                                final(self).sm.app_area_start as int, final(self).sm.app_area_end as int),
            final(self).powerpm@.flush_predicted(),
            recover_committed_cdb(final(self).powerpm@.read_state, final(self).sm) == Some(true),
            recover_journal_length(final(self).powerpm@.read_state, final(self).sm) == Some(final(self).journal_length),
            recover_journal_entries(final(self).powerpm@.read_state, final(self).sm, final(self).journal_length) == Some(final(self).entries@),
            ({
                &&& recover_journal(final(self).powerpm@.read_state) matches Some(j)
                &&& j.constants == final(self).constants
                &&& seqs_match_in_range(j.state, original_commit_state, final(self).sm.app_area_start as int,
                                      final(self).sm.app_area_end as int)
            }),
            perm.completed(result@),
    {
        broadcast use group_update_bytes_effect;
        broadcast use pmcopy_axioms;

        let cdb = CDB_TRUE;
        
        let ghost desired_state = update_bytes(self.powerpm@.durable_state, self.sm.committed_cdb_start as int,
                                               cdb.spec_to_bytes());
        assert({
            &&& recover_journal(desired_state) matches Some(j)
            &&& j.constants == self.constants
            &&& seqs_match_in_range(j.state, original_commit_state, self.sm.app_area_start as int,
                                  self.sm.app_area_end as int)
        }) by {
            let s = desired_state;
            assert(recover_committed_cdb(s, self.sm) == Some(true));
            assert(recover_storage_state(s, self.sm) == apply_journal_entries(s, self.entries@, self.sm));
            lemma_apply_journal_entries_maintains_matching_app_areas(original_read_state, s, self.vm@,
                                                                     self.sm, self.entries@);
        }

        assert forall |s| #[trigger] can_result_from_partial_write(s, self.powerpm@.durable_state,
                                                              self.sm.committed_cdb_start as int,
                                                              cdb.spec_to_bytes())
            implies perm.permits(self.powerpm@.durable_state, s) by {
            assert(s == self.powerpm@.durable_state || s == desired_state) by {
                assert(self.sm.committed_cdb_start as int % const_persistence_chunk_size() == 0);
                lemma_only_two_crash_states_introduced_by_aligned_chunk_write(s, self.powerpm@.durable_state,
                                                                              self.sm.committed_cdb_start as int,
                                                                              cdb.spec_to_bytes());
            }
        }

        let complete = self.powerpm.serialize_and_write::<Perm, u64>(self.sm.committed_cdb_start, &cdb, Tracked(perm));
        self.powerpm.flush();
        assert(self.powerpm@.read_state == desired_state);
        self.status = Ghost(JournalStatus::Committed);
        complete
    }

    #[inline]
    exec fn install_journal_entry_during_commit<PermFactory>(
        &mut self,
        num_entries_installed: usize,
        Ghost(original_read_state): Ghost<Seq<u8>>,
        Ghost(original_commit_state): Ghost<Seq<u8>>,
        Ghost(desired_commit_state): Ghost<Seq<u8>>,
        Tracked(perm_factory): Tracked<&PermFactory>,
    )
        where
            PermFactory: PermissionFactory<Seq<u8>>,
        requires
            old(self).inv(),
            old(self).status@ is Committed,
            num_entries_installed < old(self).entries@.len(),
            recover_version_metadata(original_read_state) == Some(old(self).vm@),
            recover_static_metadata(original_read_state, old(self).vm@) == Some(old(self).sm),
            recover_committed_cdb(original_read_state, old(self).sm) == Some(true),
            recover_journal_length(original_read_state, old(self).sm) == Some(old(self).journal_length),
            recover_journal_entries(original_read_state, old(self).sm, old(self).journal_length)
                == Some(old(self).entries@),
            journal_entries_valid(old(self).entries@, old(self).sm),
            apply_journal_entries(original_read_state, old(self).entries@, old(self).sm) is Some,
            recover_journal(original_read_state) is Some,
            recover_version_metadata(old(self).powerpm@.durable_state) == Some(old(self).vm@),
            recover_static_metadata(old(self).powerpm@.durable_state, old(self).vm@) == Some(old(self).sm),
            recover_committed_cdb(old(self).powerpm@.durable_state, old(self).sm) == Some(true),
            recover_journal_length(old(self).powerpm@.durable_state, old(self).sm) == Some(old(self).journal_length),
            recover_journal_entries(old(self).powerpm@.durable_state, old(self).sm, old(self).journal_length)
                == Some(old(self).entries@),
            recover_journal(old(self).powerpm@.durable_state) == recover_journal(original_read_state),
            seqs_match_except_in_range(original_read_state, old(self).powerpm@.durable_state,
                                       old(self).sm.app_area_start as int, old(self).sm.app_area_end as int),
            seqs_match_except_in_range(original_read_state, old(self).powerpm@.read_state,
                                       old(self).sm.app_area_start as int, old(self).sm.app_area_end as int),
            apply_journal_entries(old(self).powerpm@.read_state, old(self).entries@.skip(num_entries_installed as int),
                                  old(self).sm) == Some(desired_commit_state),
            desired_commit_state == apply_journal_entries(original_read_state, old(self).entries@, old(self).sm).unwrap(),
            seqs_match_in_range(original_commit_state, desired_commit_state,
                                old(self).sm.app_area_start as int, old(self).sm.app_area_end as int),
            recovers_to(original_commit_state, old(self).vm@, old(self).sm, old(self).constants),
            perm_factory.id() == old(self)@.powerpm_id,
            forall|s1: Seq<u8>, s2: Seq<u8>| Self::recovery_equivalent_for_app(s1, s2) ==> #[trigger] perm_factory.permits(s1, s2),
        ensures
            final(self).inv(),
            *final(self) == (Self{
                powerpm: final(self).powerpm,
                ..*old(self)
            }),
            final(self).powerpm.constants() == old(self).powerpm.constants(),
            final(self).powerpm.id() == old(self).powerpm.id(),
            journal_entries_valid(final(self).entries@, final(self).sm),
            apply_journal_entries(original_read_state, final(self).entries@, final(self).sm) is Some,
            recover_version_metadata(final(self).powerpm@.durable_state) == Some(final(self).vm@),
            recover_static_metadata(final(self).powerpm@.durable_state, final(self).vm@) == Some(final(self).sm),
            recover_committed_cdb(final(self).powerpm@.durable_state, final(self).sm) == Some(true),
            recover_journal_length(final(self).powerpm@.durable_state, final(self).sm) == Some(final(self).journal_length),
            recover_journal_entries(final(self).powerpm@.durable_state, final(self).sm, final(self).journal_length) == Some(final(self).entries@),
            recover_journal(final(self).powerpm@.durable_state) == recover_journal(original_read_state),
            seqs_match_except_in_range(original_read_state, final(self).powerpm@.durable_state,
                                       final(self).sm.app_area_start as int, final(self).sm.app_area_end as int),
            seqs_match_except_in_range(original_read_state, final(self).powerpm@.read_state,
                                       final(self).sm.app_area_start as int, final(self).sm.app_area_end as int),
            apply_journal_entries(final(self).powerpm@.read_state, final(self).entries@.skip(num_entries_installed + 1), final(self).sm)
                == Some(desired_commit_state),
    {
        broadcast use group_can_result_from_write_effect;
            
        let entry: &ConcreteJournalEntry = &self.entries.entries[num_entries_installed];
        let ghost entries_bytes = recover_journal_entries_bytes(self.powerpm@.durable_state, self.sm,
                                                                self.journal_length).unwrap();
        assert(parse_journal_entries(entries_bytes) == Some(self.entries@));
        
        proof {
            lemma_addresses_in_entry_dont_affect_recovery(self.powerpm@.durable_state, self.vm@, self.sm,
                                                          entries_bytes, self.entries@, num_entries_installed as int);
            assert(entry@.fits(self.sm)) by {
                lemma_journal_entries_valid_implies_one_valid(self.entries@, self.sm, num_entries_installed as int);
            }
            assert forall|s| can_result_from_partial_write(s, self.powerpm@.durable_state, entry.start as int,
                                                      entry.bytes_to_write@)
                implies #[trigger] perm_factory.permits(self.powerpm@.durable_state, s) by {
                lemma_if_addresses_unreachable_in_recovery_then_recovery_unchanged_by_write(
                    s, self.powerpm@.durable_state, entry.start as int, entry.bytes_to_write@,
                    entry@.addrs(),
                    |s| recover_journal(s),
                );
                assert(recover_journal(s) == recover_journal(self.powerpm@.durable_state));
            }
        }
        let tracked perm = perm_factory.grant_permission();
        self.powerpm.write::<PermFactory::Perm>(entry.start, entry.bytes_to_write.as_slice(), Tracked(perm));
        proof {
            assert(recover_journal(self.powerpm@.durable_state) == recover_journal(old(self).powerpm@.durable_state)) by {
                lemma_if_addresses_unreachable_in_recovery_then_recovery_unchanged_by_write(
                    self.powerpm@.durable_state, old(self).powerpm@.durable_state, entry.start as int, entry.bytes_to_write@,
                    entry@.addrs(),
                    |s| recover_journal(s),
                );
            }
            assert(Some(self.powerpm@.read_state) == apply_journal_entry(old(self).powerpm@.read_state, entry@, self.sm));
            assert(recover_journal(self.powerpm@.durable_state) == recover_journal(old(self).powerpm@.durable_state));
            assert(recover_journal_length(self.powerpm@.durable_state, self.sm) == Some(self.journal_length));
    
            assert(self.entries@.skip(num_entries_installed as int)[0] =~= self.entries@[num_entries_installed as int]);
            assert(self.entries@.skip(num_entries_installed as int).skip(1)
                   =~= self.entries@.skip(num_entries_installed + 1));
            lemma_apply_journal_entries_doesnt_change_size(self@.read_state, self.entries@, self.sm);
        }
    }

    #[inline]
    exec fn install_journal_entries_during_commit<PermFactory>(
        &mut self,
        Ghost(original_commit_state): Ghost<Seq<u8>>,
        Tracked(perm_factory): Tracked<&PermFactory>,
    )
        where
            PermFactory: PermissionFactory<Seq<u8>>,
        requires
            old(self).inv(),
            old(self).status@ is Committed,
            old(self).powerpm@.flush_predicted(),
            recover_journal_length(old(self).powerpm@.read_state, old(self).sm) == Some(old(self).journal_length),
            recover_journal_entries(old(self).powerpm@.read_state, old(self).sm, old(self).journal_length)
                == Some(old(self).entries@),
            ({
                &&& recover_journal(old(self).powerpm@.read_state) matches Some(j)
                &&& j.constants == old(self).constants
                &&& seqs_match_in_range(j.state, original_commit_state, old(self).sm.app_area_start as int,
                                      old(self).sm.app_area_end as int)
            }),
            recovers_to(original_commit_state, old(self).vm@, old(self).sm, old(self).constants),
            perm_factory.id() == old(self)@.powerpm_id,
            forall|s1: Seq<u8>, s2: Seq<u8>| Self::recovery_equivalent_for_app(s1, s2) ==> #[trigger] perm_factory.permits(s1, s2),
        ensures
            final(self).inv(),
            *final(self) == (Self{
                powerpm: final(self).powerpm,
                ..*old(self)
            }),
            final(self).powerpm.constants() == old(self).powerpm.constants(),
            final(self).powerpm.id() == old(self).powerpm.id(),
            final(self).powerpm@.flush_predicted(),
            seqs_match_in_range(final(self).powerpm@.read_state, original_commit_state, final(self).sm.app_area_start as int,
                                final(self).sm.app_area_end as int),
            ({
                &&& recover_journal(final(self).powerpm@.read_state) matches Some(j)
                &&& j.constants == final(self).constants
                &&& j.state == final(self).powerpm@.read_state
            }),
    {
        let mut num_entries_installed: usize = 0;
        let end: usize = self.entries.len();
        let ghost desired_commit_state = apply_journal_entries(self.powerpm@.read_state, self.entries@, self.sm).unwrap();
    
        assert(self.entries@.skip(0) =~= self.entries@);
    
        while num_entries_installed < end
            invariant
                self.inv(),
                self.status@ is Committed,
                num_entries_installed <= end == self.entries@.len(),
                recover_version_metadata(old(self).powerpm@.read_state) == Some(self.vm@),
                recover_static_metadata(old(self).powerpm@.read_state, self.vm@) == Some(self.sm),
                recover_committed_cdb(old(self).powerpm@.read_state, self.sm) == Some(true),
                recover_journal_length(old(self).powerpm@.read_state, self.sm) == Some(self.journal_length),
                recover_journal_entries(old(self).powerpm@.read_state, self.sm, self.journal_length) == Some(self.entries@),
                journal_entries_valid(self.entries@, self.sm),
                apply_journal_entries(old(self).powerpm@.read_state, self.entries@, self.sm) is Some,
                recover_journal(old(self).powerpm@.read_state) is Some,
                recover_version_metadata(self.powerpm@.durable_state) == Some(self.vm@),
                recover_static_metadata(self.powerpm@.durable_state, self.vm@) == Some(self.sm),
                recover_committed_cdb(self.powerpm@.durable_state, self.sm) == Some(true),
                recover_journal_length(self.powerpm@.durable_state, self.sm) == Some(self.journal_length),
                recover_journal_entries(self.powerpm@.durable_state, self.sm, self.journal_length) == Some(self.entries@),
                recover_journal(self.powerpm@.durable_state) == recover_journal(old(self).powerpm@.read_state),
                seqs_match_except_in_range(old(self).powerpm@.read_state, self.powerpm@.durable_state,
                                           self.sm.app_area_start as int, self.sm.app_area_end as int),
                seqs_match_except_in_range(old(self).powerpm@.read_state, self.powerpm@.read_state,
                                           self.sm.app_area_start as int, self.sm.app_area_end as int),
                apply_journal_entries(self.powerpm@.read_state, self.entries@.skip(num_entries_installed as int), self.sm)
                    == Some(desired_commit_state),
                desired_commit_state ==
                    apply_journal_entries(old(self).powerpm@.read_state, self.entries@, self.sm).unwrap(),
                seqs_match_in_range(original_commit_state, desired_commit_state,
                                    self.sm.app_area_start as int, self.sm.app_area_end as int),
                recovers_to(original_commit_state, old(self).vm@, old(self).sm, old(self).constants),
                *self == (Self{ powerpm: self.powerpm, ..*old(self) }),
                self.powerpm.constants() == old(self).powerpm.constants(),
                self.powerpm.id() == old(self).powerpm.id(),
                perm_factory.id() == self@.powerpm_id,
                forall|s1: Seq<u8>, s2: Seq<u8>| Self::recovery_equivalent_for_app(s1, s2) ==> #[trigger] perm_factory.permits(s1, s2),
            decreases
                end - num_entries_installed,
        {
            let ghost durable_state_at_start_of_loop = self.powerpm@.durable_state;
    
            self.install_journal_entry_during_commit::<PermFactory>(num_entries_installed, Ghost(old(self).powerpm@.read_state),
                                                                    Ghost(original_commit_state), Ghost(desired_commit_state),
                                                                    Tracked(perm_factory));
            assert(self.entries@.skip(num_entries_installed as int)
                   =~= seq![self.entries@[num_entries_installed as int]]
                       + self.entries@.skip(num_entries_installed + 1));

            num_entries_installed = num_entries_installed + 1;
        }

        self.powerpm.flush();
    }

    proof fn lemma_commit_initial_conditions(&self)
        requires
            self.valid(),
        ensures
            apply_journal_entries(self.powerpm@.read_state, self.entries@, self.sm) is Some,
            recover_committed_cdb(self.powerpm@.read_state, self.sm) == Some(false),
            recovers_to(self.powerpm@.read_state, self.vm@, self.sm, self.constants),
            recovers_to(self@.commit_state, self.vm@, self.sm, self.constants),
    {
        broadcast use broadcast_seqs_match_in_range_can_narrow_range;
        
        lemma_apply_journal_entries_some_iff_journal_entries_valid(self.powerpm@.read_state, self.entries@, self.sm);
        assert({
            &&& recover_committed_cdb(self.powerpm@.read_state, self.sm) == Some(false)
            &&& recovers_to(self.powerpm@.read_state, self.vm@, self.sm, self.constants)
        }) by {
            assert(recover_version_metadata(self.powerpm@.durable_state) ==
                   recover_version_metadata(self.powerpm@.read_state));
            assert(recover_static_metadata(self.powerpm@.durable_state, self.vm@) ==
                   recover_static_metadata(self.powerpm@.read_state, self.vm@));
            assert(recover_committed_cdb(self.powerpm@.durable_state, self.sm) ==
                   recover_committed_cdb(self.powerpm@.read_state, self.sm));
        }

        assert(recovers_to(self@.commit_state, self.vm@, self.sm, self.constants)) by {
            lemma_apply_journal_entries_only_affects_app_area(self.powerpm@.read_state, self.vm@, self.sm, self.entries@);
            assert(recover_version_metadata(self.powerpm@.read_state) == recover_version_metadata(self@.commit_state));
            assert(recover_static_metadata(self.powerpm@.read_state, self.vm@) ==
                   recover_static_metadata(self@.commit_state, self.vm@));
            assert(recover_committed_cdb(self.powerpm@.read_state, self.sm) ==
                   recover_committed_cdb(self@.commit_state, self.sm));
        }
    }

    pub exec fn commit<PermFactory, Perm>(&mut self, Tracked(perm_factory): Tracked<&PermFactory>, Tracked(perm): Tracked<Perm>) -> (result: Tracked<Perm::Completion>)
        where
            PermFactory: PermissionFactory<Seq<u8>>,
            Perm: CheckPermission<Seq<u8>>,
        requires
            old(self).valid(),
            perm.id() == old(self)@.powerpm_id,
            forall|s1: Seq<u8>, s2: Seq<u8>| ({
                &&& Self::recovery_equivalent_for_app(s1, old(self)@.durable_state)
                &&& Self::recovery_equivalent_for_app(s2, old(self)@.commit_state)
            } || {
                &&& Self::recovery_equivalent_for_app(s1, old(self)@.durable_state)
                &&& Self::recovery_equivalent_for_app(s2, old(self)@.durable_state)
            }) ==> #[trigger] perm.permits(s1, s2),
            perm_factory.id() == old(self)@.powerpm_id,
            forall|s1: Seq<u8>, s2: Seq<u8>| Self::recovery_equivalent_for_app(s1, s2) ==> #[trigger] perm_factory.permits(s1, s2),
        ensures
            final(self).valid(),
            final(self)@.valid(),
            final(self).recover_idempotent(),
            final(self)@.committed_from(old(self)@),
            perm.completed(result@),
    {
        proof {
            self.lemma_commit_initial_conditions();
        }
        self.status = Ghost(JournalStatus::WritingJournal);
        self.write_journal_metadata::<PermFactory>(Tracked(perm_factory));
        let complete = self.mark_journal_committed::<Perm>(
            Ghost(old(self).powerpm@.durable_state), Ghost(old(self).powerpm@.read_state),
            Ghost(old(self)@.commit_state), Tracked(perm));
        assert(perm.completed(complete@));
        self.install_journal_entries_during_commit::<PermFactory>(Ghost(old(self)@.commit_state), Tracked(perm_factory));
        assert forall|s1: Seq<u8>, s2: Seq<u8>| spec_recovery_equivalent_for_app(s1, s2)
                   implies #[trigger] perm_factory.permits(s1, s2) by {
            Self::lemma_recover_doesnt_change_size(s1);
        }
        Self::clear_log::<PermFactory>(&mut self.powerpm, Tracked(perm_factory), self.vm, &self.sm);
        self.status = Ghost(JournalStatus::Quiescent);
        self.journal_length = 0;
        self.journaled_addrs = Ghost(Set::<int>::empty());
        self.entries.clear();
        complete
    }
}

}
