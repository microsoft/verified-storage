//! This file contains the trusted implementation for
//! `VolatileMemoryMockingPersistentMemoryRegions`, a collection of
//! volatile memory regions. It serves as a mock of persistent memory
//! regions by implementing trait `PersistentMemoryRegions`.
//!
//! THIS IS ONLY INTENDED FOR USE IN TESTING! In practice, one should
//! use actually persistent memory to implement persistent memory!

#![cfg_attr(verus_keep_ghost, verus::trusted)]
use crate::pmem::pmemspec_t::*;
use crate::pmem::pmcopy_t::*;
use rand::Rng;
use std::convert::*;
use vstd::prelude::*;

#[cfg(test)]
mod serialization_tests {
    use super::*;
    use crate::pmem::pmemutil_v::{calculate_crc, calculate_crc_bytes};
    use crate::pmem::traits_t::*;
    use pmcopy::PmCopy;

    #[repr(C)]
    #[derive(PmCopy, Copy)]
    struct Padded {
        small: u8,
        wide: u64,
    }

    #[test]
    fn serialization_writes_initialized_bytes_without_changing_neighbors() {
        let value = Padded { small: 0xab, wide: 0x0123_4567_89ab_cdef };
        let mut pm = VolatileMemoryMockingPersistentMemoryRegion::new(64);
        pm.write(0, &[0x55; 64]);
        pm.serialize_and_write(8, &value);
        let bytes = pm.read_unaligned(0, 64).unwrap();
        let expected = value.copy_to_bytes();
        assert_eq!(&bytes[..8], &[0x55; 8]);
        assert_eq!(&bytes[8..8 + expected.len()], expected.as_slice());
        assert_eq!(&bytes[8 + expected.len()..], vec![0x55; 64 - 8 - expected.len()]);
        assert_eq!(calculate_crc(&value), calculate_crc_bytes(&bytes[8..8 + expected.len()]));
    }
}

verus! {

    // The `VolatileMemoryMockingPersistentMemoryRegion` struct
    // contains a vector of volatile memory to hold the contents, as
    // well as a ghost field that keeps track of the virtual modeled
    // state. This ghost field pretends that outstanding writes remain
    // outstanding even though in the concrete `contents` field we
    // actually overwrite all data in place immediately.
    pub struct VolatileMemoryMockingPersistentMemoryRegion
    {
        contents: Vec<u8>,
    }

    impl VolatileMemoryMockingPersistentMemoryRegion
    {
        #[verifier::external_body]
        fn new(region_size: u64) -> (result: Self)
            ensures
                result.inv(),
                result@.valid(),
                result@.len() == region_size,
        {
            let contents: Vec<u8> = vec![0; region_size as usize];
            Self { contents }
        }
    }

    impl PersistentMemoryRegion for VolatileMemoryMockingPersistentMemoryRegion
    {
        #[verifier::external_body]
        uninterp spec fn view(&self) -> PersistentMemoryRegionView;

        closed spec fn inv(&self) -> bool
        {
            // We maintain the invariant that our size fits in a `u64`.
            &&& self.contents.len() <= u64::MAX
            &&& self.contents.len() == self@.len()

            // We also maintain the invariant that the contents of our
            // volatile buffer matches the result of flushing the
            // abstract state.
            &&& self.contents@ == self@.read_state
            &&& self.contents@ == self@.durable_state

            &&& self.constants().valid()
        }

        uninterp spec fn constants(&self) -> PersistentMemoryConstants;

        proof fn lemma_inv_implies_view_valid(&self)
        {
        }

        fn get_region_size(&self) -> (result: u64)
        {
            self.contents.len() as u64
        }

        #[verifier::external_body]
        fn read_aligned<S>(&self, addr: u64) -> (bytes: Result<MaybeCorruptedBytes<S>, PmemError>)
            where 
                S: PmCopy 
        {
            let pm_slice = &self.contents[addr as usize..addr as usize + S::size_of() as usize];
            let ghost addrs = Seq::new(S::spec_size_of() as nat, |i: int| addr + i);
            let ghost true_bytes = self@.read_state.subrange(addr as int, addr + S::size_of());
            let ghost true_val = S::spec_from_bytes(true_bytes);

            let mut maybe_corrupted_val = MaybeCorruptedBytes::new();
            maybe_corrupted_val.copy_from_slice(pm_slice, Ghost(true_val), Ghost(addrs),
                                                Ghost(self.constants()));

            Ok(maybe_corrupted_val)
        }

        #[verifier::external_body]
        fn read_unaligned(&self, addr: u64, num_bytes: u64) -> (bytes: Result<Vec<u8>, PmemError>)
        {
            let pm_slice = &self.contents[addr as usize..addr as usize + num_bytes as usize];
            let unaligned_buffer = copy_from_slice(pm_slice);
            Ok(unaligned_buffer)
        }

        #[verifier::external_body]
        fn write(&mut self, addr: u64, bytes: &[u8])
        {
            let addr_usize: usize = addr.try_into().unwrap();
            self.contents.splice(addr_usize..addr_usize+bytes.len(), bytes.iter().cloned());
        }

        #[verifier::external_body]
        fn serialize_and_write<S>(&mut self, addr: u64, to_write: &S)
            where
                S: PmCopy + Sized
        {
            crate::pmem::traits_t::with_serialized_bytes(to_write, |bytes| self.write(addr, bytes));
        }

        #[verifier::external_body]
        fn flush(&mut self)
        {
        }
    }
}
