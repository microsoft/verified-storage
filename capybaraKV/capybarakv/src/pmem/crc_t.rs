// This file defines the `CrcDigest` structure, which provides functionality for computing
// CRC64 checksums over sequences of bytes or `PmCopy` objects. It integrates with the
// `crc64fast` crate for efficient CRC computation while maintaining ghost state for
// verification purposes using Verus.
//
// This file is in the trusted computing base (hence the `_t.rs` extension) because
// it relies on the unverified `crc64fast` crate and makes assumptions about its behavior.
// As such, it needs to be audited manually to have confidence in its correctness.

#![cfg_attr(verus_keep_ghost, verus::trusted)]
use crate::pmem::pmemspec_t::*;
use crate::pmem::pmcopy_t::*;
use vstd::bytes::*;
use vstd::prelude::*;

use crc64fast::Digest;

verus! {

    // Helper struct to hide the external crc64fast Digest type
    // from Verus while still keeping ghost state associated with it
    #[verifier::external_body]
    struct ExternalDigest
    {
        digest: Digest
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn crc_and_copy_match_integer_encoding() {
            for value in [0u64, 1, 0x0123_4567_89ab_cdef, u64::MAX] {
                let bytes = value.to_le_bytes();
                assert_eq!(value.copy_to_bytes().as_slice(), bytes.as_slice());
                assert_eq!(calculate_crc(&value), calculate_crc_bytes(bytes.as_slice()));
            }
        }

    }

    // A structure for obtaining CRCs of byte sequences and/or
    // PmCopy objects and writing proofs about them.
    pub struct CrcDigest
    {
        digest: ExternalDigest,
        bytes_in_digest: Ghost<Seq<u8>>,
    }

    impl CrcDigest
    {
        // The ghost state that tracks the bytes that have been digested so far.
        pub closed spec fn bytes_in_digest(self) -> Seq<u8>
        {
            self.bytes_in_digest@
        }

        // Creates a new `CrcDigest` object with an empty digest.
        #[verifier::external_body]
        pub fn new() -> (output: Self)
            ensures
                output.bytes_in_digest() == Seq::<u8>::empty(),
        {
            Self {
                digest: ExternalDigest{ digest: Digest::new() },
                bytes_in_digest: Ghost(Seq::<u8>::empty())
            }
        }

        // u64 has a unique representation; other values must be serialized
        // once and passed to write_bytes so their padding is kept consistent.
        pub fn write(&mut self, val: &u64)
            ensures
                final(self).bytes_in_digest() == old(self).bytes_in_digest() + spec_u64_to_le_bytes(*val),
        {
            broadcast use pmcopy_axioms;
            self.write_bytes(u64_to_le_bytes(*val).as_slice());
        }

        // Writes a slice of bytes to the digest and updates the ghost state
        // accordingly.
        #[verifier::external_body]
        pub fn write_bytes(&mut self, val: &[u8])
            ensures 
                final(self).bytes_in_digest() == old(self).bytes_in_digest() + val@,
        {
            self.digest.digest.write(val);
        }

        // Computes and returns the CRC for the sequence of bytes in the digest.
        #[verifier::external_body]
        pub fn sum64(&self) -> (output: u64)
            ensures
                output == spec_crc_u64(self.bytes_in_digest()),
                vstd::bytes::spec_u64_to_le_bytes(output) == spec_crc_bytes(self.bytes_in_digest()),

        {
            self.digest.digest.sum64()
        }
    }

    // Computes a CRC without making a byte copy. A separate serialization
    // of a padded value may have different bytes and hence a different CRC.
    #[verifier::external_body]
    pub fn calculate_crc<S: PmCopy>(val: &S) -> (out: u64)
        ensures
            exists |bytes: Seq<u8>| {
                &&& S::spec_from_bytes(bytes) == Some(*val)
                &&& out == #[trigger] spec_crc_u64(bytes)
            },
    {
        // TODO: Eliminate UB from reading potentially uninitialized padding.
        let ptr = val as *const S as *const u8;
        let bytes = unsafe { core::slice::from_raw_parts(ptr, S::size_of() as usize) };
        let mut digest = Digest::new();
        digest.write(bytes);
        digest.sum64()
    }

    pub fn calculate_crc_bytes(val: &[u8]) -> (out: u64)
        ensures
            out == spec_crc_u64(val@),
            vstd::bytes::spec_u64_to_le_bytes(out) == spec_crc_bytes(val@),
    {
        let mut digest = CrcDigest::new();
        digest.write_bytes(val);
        proof {
            lemma_auto_spec_u64_to_from_le_bytes();
        }
        digest.sum64()
    }

    // The existing layout stores data first, then its CRC. These are two
    // writes, so a crash can expose the intermediate state.
    #[verifier::external_body]
    pub fn serialize_and_write_with_crc<PM: PersistentMemoryRegion, S: PmCopy>(
        pm: &mut PM,
        addr: u64,
        val: &S,
    )
        requires
            old(pm).inv(),
            addr + S::spec_size_of() + u64::spec_size_of() <= old(pm)@.len(),
            addr + S::spec_size_of() + u64::spec_size_of() <= u64::MAX,
        ensures
            final(pm).inv(),
            final(pm).constants() == old(pm).constants(),
            ({
                let bytes = final(pm)@.read_state.subrange(addr as int, addr + S::spec_size_of());
                &&& S::spec_from_bytes(bytes) == Some(*val)
                &&& final(pm)@.read_state == update_bytes(
                    old(pm)@.read_state, addr as int, bytes + spec_crc_bytes(bytes))
                &&& exists |intermediate: PersistentMemoryRegionView| {
                    &&& #[trigger] intermediate.can_result_from_write(old(pm)@, addr as int, bytes)
                    &&& final(pm)@.can_result_from_write(
                        intermediate, addr + S::spec_size_of(), spec_crc_bytes(bytes))
                }
            }),
    {
        // TODO: Eliminate UB from reading potentially uninitialized padding.
        // Compute and write from this same local slice; never serialize val twice.
        let ptr = val as *const S as *const u8;
        let bytes = unsafe { core::slice::from_raw_parts(ptr, S::size_of() as usize) };
        let crc = calculate_crc_bytes(bytes);
        pm.write(addr, bytes);
        pm.serialize_and_write(addr + S::size_of() as u64, &crc);
    }
}
