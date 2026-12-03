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
        use crate::pmem::pmemutil_v::{calculate_crc, calculate_crc_bytes};

        #[test]
        fn crc_and_copy_match_integer_encoding() {
            for value in [0u64, 1, 0x0123_4567_89ab_cdef, u64::MAX] {
                let bytes = value.to_le_bytes();
                assert_eq!(value.copy_to_bytes().as_slice(), bytes.as_slice());
                assert_eq!(calculate_crc(&value), calculate_crc_bytes(bytes.as_slice()));
            }
        }
    }

    // A structure for obtaining CRCs of multiple PmCopy objects
    // and writing proofs about them.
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
        pub fn write<S>(&mut self, val: &S)
            where
                S: PmCopy,
            ensures
                final(self).bytes_in_digest() == old(self).bytes_in_digest().push(val.spec_to_bytes())
        {
            // Stream initialized fields and zeroed padding into the digest.
            // The crc64fast crate that we use computes the CRC iteratively and does
            // not store copies of the bytes we write to the digest, so this
            // does not allocate a byte buffer.
            let digest = &mut self.digest.digest;
            crate::pmem::traits_t::for_each_serialized_chunk(val, |bytes| digest.write(bytes));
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
                    &&& output.spec_to_bytes() == spec_crc_bytes(all_bytes_seq)
                })

        {
            self.digest.digest.sum64()
        }
    }
}
