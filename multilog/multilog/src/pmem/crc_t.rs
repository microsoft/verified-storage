#![allow(dead_code)]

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

    // A structure for obtaining CRCs of byte slices and writing proofs about them.
    pub struct CrcDigest
    {
        digest: ExternalDigest,
        bytes_in_digest: Ghost<Seq<Seq<u8>>>,
    }

    impl CrcDigest
    {
        pub closed spec fn bytes_in_digest(self) -> Seq<Seq<u8>>
        {
            self.bytes_in_digest@
        }

        #[verifier::external_body]
        pub fn new() -> (output: Self)
            ensures
                output.bytes_in_digest() == Seq::<Seq<u8>>::empty()
        {
            Self {
                digest: ExternalDigest{ digest: Digest::new() },
                bytes_in_digest: Ghost(Seq::<Seq<u8>>::empty())
            }
        }

        #[verifier::external_body]
        pub fn write_bytes(&mut self, val: &[u8])
            ensures 
                final(self).bytes_in_digest() == old(self).bytes_in_digest().push(val@)
        {
            self.digest.digest.write(val);
        }

        // Compute and return the CRC for all bytes in the digest.
        #[verifier::external_body]
        pub fn sum64(&self) -> (output: u64)
            requires
                self.bytes_in_digest().len() != 0
            ensures
                ({
                    let all_bytes_seq = self.bytes_in_digest().flatten();
                    &&& output == spec_crc_u64(all_bytes_seq)
                    &&& spec_u64_to_le_bytes(output) == spec_crc_bytes(all_bytes_seq)
                })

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
            spec_u64_to_le_bytes(out) == spec_crc_bytes(val@),
    {
        let mut digest = CrcDigest::new();
        digest.write_bytes(val);
        proof {
            lemma_auto_spec_u64_to_from_le_bytes();
            digest.bytes_in_digest().lemma_flatten_one_element();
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
            old(pm)@.no_outstanding_writes_in_range(
                addr as int, addr + S::spec_size_of() + u64::spec_size_of()),
        ensures
            final(pm).inv(),
            final(pm).constants() == old(pm).constants(),
            ({
                let bytes = final(pm)@.flush().committed().subrange(addr as int, addr + S::spec_size_of());
                &&& S::spec_from_bytes(bytes) == Some(*val)
                &&& final(pm)@ == old(pm)@.write(addr as int, bytes).write(
                    addr + S::spec_size_of(), spec_crc_bytes(bytes))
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

    #[verifier::external_body]
    pub fn serialize_and_write_with_crc_regions<PM: PersistentMemoryRegions, S: PmCopy>(
        pm: &mut PM,
        index: usize,
        addr: u64,
        val: &S,
    )
        requires
            old(pm).inv(),
            index < old(pm)@.len(),
            addr + S::spec_size_of() + u64::spec_size_of() <= old(pm)@[index as int].len(),
            addr + S::spec_size_of() + u64::spec_size_of() <= u64::MAX,
            old(pm)@.no_outstanding_writes_in_range(
                index as int, addr as int, addr + S::spec_size_of() + u64::spec_size_of()),
        ensures
            final(pm).inv(),
            final(pm).constants() == old(pm).constants(),
            ({
                let bytes = final(pm)@[index as int].flush().committed().subrange(
                    addr as int, addr + S::spec_size_of());
                &&& S::spec_from_bytes(bytes) == Some(*val)
                &&& final(pm)@ == old(pm)@.write(index as int, addr as int, bytes).write(
                    index as int, addr + S::spec_size_of(), spec_crc_bytes(bytes))
            }),
    {
        // TODO: Eliminate UB from reading potentially uninitialized padding.
        // Compute and write from this same local slice; never serialize val twice.
        let ptr = val as *const S as *const u8;
        let bytes = unsafe { core::slice::from_raw_parts(ptr, S::size_of() as usize) };
        let crc = calculate_crc_bytes(bytes);
        pm.write(index, addr, bytes);
        pm.serialize_and_write(index, addr + S::size_of() as u64, &crc);
    }
}
