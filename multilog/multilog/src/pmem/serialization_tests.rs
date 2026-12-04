use super::*;
use crate::pmem::pmemutil_v::{calculate_crc, calculate_crc_bytes};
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

#[repr(C)]
#[derive(PmSafe, PmSized, PmSerialize, Copy, Clone, PartialEq)]
struct Dense {
    id: u64,
    count: u32,
    flags: [u8; 4],
    data: [u8; 256],
}

impl PmCopy for Dense {}

#[repr(C)]
#[derive(PmSafe, PmSized, PmSerialize, Copy, Clone, PartialEq)]
struct PaddedArray {
    tag: u8,
    data: [u16; 8],
    tail: u32,
}

impl PmCopy for PaddedArray {}

#[repr(C)]
#[derive(PmSafe, PmSized, PmSerialize, Copy, Clone)]
struct LargePadded {
    small: u8,
    data: [u64; 32 * 1024],
}

impl PmCopy for LargePadded {}

fn chunk_count<S: PmSerialize>(value: &S) -> usize {
    let mut count = 0;
    value.visit_initialized_bytes(&mut |_, _| count += 1);
    count
}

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
fn serialization_handles_large_padded_values_on_small_stack() {
    let mut expected = vec![0xab; size_of::<LargePadded>()];
    let mut value = Box::<LargePadded>::new_uninit();
    value.as_bytes_mut().write_copy_of_slice(&expected);
    // SAFETY: The fields contain only integers, so every bit pattern is valid.
    let value = unsafe { value.assume_init() };
    expected[1..offset_of!(LargePadded, data)].fill(0);

    std::thread::Builder::new()
        .stack_size(64 * 1024)
        .spawn(move || {
            with_serialized_bytes(value.as_ref(), |bytes| {
                assert_eq!(bytes, expected.as_slice());
            });
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn serialization_visits_padding_free_values_as_single_chunks() {
    let value = Dense {
        id: 0x0123_4567_89ab_cdef,
        count: 0x89ab_cdef,
        flags: [1, 2, 3, 4],
        data: core::array::from_fn(|index| index as u8),
    };
    assert_eq!(chunk_count(&value), 1);
    let expected = [
        &value.id.to_ne_bytes()[..],
        &value.count.to_ne_bytes(),
        &value.flags,
        &value.data,
    ]
    .concat();
    check_encoding(&value, &expected);

    // The array is one chunk, but the padding before `tail` keeps the struct in pieces.
    let value = PaddedArray {
        tag: 0x11,
        data: core::array::from_fn(|index| 0x0101 * index as u16),
        tail: 0x2233_4455,
    };
    assert_eq!(chunk_count(&value), 3);
    let mut expected = vec![0u8; size_of::<PaddedArray>()];
    expected[offset_of!(PaddedArray, tag)] = 0x11;
    let data_offset = offset_of!(PaddedArray, data);
    let data: Vec<u8> = value.data.iter().flat_map(|element| element.to_ne_bytes()).collect();
    expected[data_offset..data_offset + data.len()].copy_from_slice(&data);
    let tail_offset = offset_of!(PaddedArray, tail);
    expected[tail_offset..tail_offset + 4].copy_from_slice(&value.tail.to_ne_bytes());
    check_encoding(&value, &expected);

    let padded = Padded {
        small: 1,
        wide: 2,
        tail: 3,
    };
    assert_eq!(chunk_count(&[padded; 2]), 6);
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
