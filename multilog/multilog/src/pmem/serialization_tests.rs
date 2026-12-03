use super::*;
use crate::pmem::crc_t::{calculate_crc, calculate_crc_bytes};
use crate::pmem::pmcopy_t::*;
use crate::pmem::pmemmock_t::VolatileMemoryMockingPersistentMemoryRegions;
use crate::pmem::pmemspec_t::PersistentMemoryRegions;
use core::mem::{offset_of, size_of, MaybeUninit};
use pmsafe::{PmSafe, PmSerialize, PmSized};

#[repr(C)]
#[derive(PmSafe, PmSized, PmSerialize, Copy, Clone, PartialEq)]
struct Padded {
    small: u8,
    wide: u64,
    tail: u8,
}

impl PmCopy for Padded {}

#[repr(C)]
#[derive(PmSafe, PmSized, PmSerialize, Copy, Clone, PartialEq)]
struct Nested {
    prefix: u8,
    values: [Padded; 2],
    empty: [u64; 0],
    flag: bool,
}

impl PmCopy for Nested {}

fn check_encoding<S: PmCopy + PartialEq>(value: &S, expected: &[u8]) {
    let check_bytes = |bytes: &[u8]| {
        assert_eq!(bytes, expected);
        let mut decoded = MaybeUninit::<S>::uninit();
        decoded.as_bytes_mut().write_copy_of_slice(bytes);
        let decoded = unsafe { decoded.assume_init() };
        assert!(decoded == *value);
    };

    let bytes = value.copy_to_bytes();
    check_bytes(&bytes);
    with_serialized_bytes(value, check_bytes);
    assert_eq!(calculate_crc(value), calculate_crc_bytes(expected));
}

fn put_padded(bytes: &mut [u8], offset: usize, small: u8, wide: u64, tail: u8) {
    bytes[offset + offset_of!(Padded, small)] = small;
    let wide_offset = offset + offset_of!(Padded, wide);
    bytes[wide_offset..wide_offset + 8].copy_from_slice(&wide.to_ne_bytes());
    bytes[offset + offset_of!(Padded, tail)] = tail;
}

#[test]
fn serialization_initializes_struct_and_array_padding() {
    let value = Padded {
        small: 0x11,
        wide: 0x0123_4567_89ab_cdef,
        tail: 0x22,
    };
    let mut expected = vec![0u8; size_of::<Padded>()];
    put_padded(&mut expected, 0, value.small, value.wide, value.tail);
    check_encoding(&value, &expected);

    let value = Nested {
        prefix: 0x33,
        values: [
            value,
            Padded {
                small: 0x44,
                wide: u64::MAX,
                tail: 0x55,
            },
        ],
        empty: [],
        flag: true,
    };
    let mut expected = vec![0u8; size_of::<Nested>()];
    expected[offset_of!(Nested, prefix)] = 0x33;
    let array_offset = offset_of!(Nested, values);
    put_padded(
        &mut expected,
        array_offset,
        0x11,
        0x0123_4567_89ab_cdef,
        0x22,
    );
    put_padded(
        &mut expected,
        array_offset + size_of::<Padded>(),
        0x44,
        u64::MAX,
        0x55,
    );
    expected[offset_of!(Nested, flag)] = 1;
    check_encoding(&value, &expected);
}

#[test]
fn serialization_initializes_read_buffers() {
    let buffer = MaybeCorruptedBytes::<Padded>::new();
    assert_eq!(buffer.as_slice(), vec![0u8; size_of::<Padded>()]);
}

#[test]
fn serialization_writes_initialized_bytes_without_changing_neighbors() {
    let value = Padded {
        small: 0xab,
        wide: 0x0123_4567_89ab_cdef,
        tail: 0xcd,
    };
    let mut pm = VolatileMemoryMockingPersistentMemoryRegions::new(&[64]);
    pm.write(0, 0, &[0x55; 64]);
    pm.serialize_and_write(0, 8, &value);
    let bytes = pm.read_unaligned(0, 0, 64).unwrap();
    let expected = value.copy_to_bytes();
    assert_eq!(&bytes[..8], &[0x55; 8]);
    assert_eq!(&bytes[8..8 + expected.len()], expected.as_slice());
    assert_eq!(
        &bytes[8 + expected.len()..],
        vec![0x55; 64 - 8 - expected.len()]
    );
    assert_eq!(
        calculate_crc(&value),
        calculate_crc_bytes(&bytes[8..8 + expected.len()])
    );
    let decoded = pm.read_aligned::<Padded>(0, 8).unwrap();
    assert_eq!(decoded.as_slice(), expected);
}
