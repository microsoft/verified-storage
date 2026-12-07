use super::*;
use crate::pmem::pmemutil_v::{calculate_crc, calculate_crc_bytes};
use crate::pmem::pmcopy_t::*;
use core::mem::{offset_of, size_of, MaybeUninit};
use pmcopy::PmCopy;

#[repr(C)]
#[derive(PmCopy, Copy)]
struct Padded {
    small: u8,
    wide: u64,
    tail: u8,
}

#[repr(C)]
#[derive(PmCopy, Copy)]
struct Pair(u8, u32);

#[repr(C)]
#[derive(PmCopy, Copy)]
struct Nested {
    prefix: u8,
    values: [Padded; 2],
    pair: Pair,
    empty: [u64; 0],
    flag: bool,
}

#[repr(C)]
#[derive(PmCopy, Copy)]
enum Choice {
    Empty,
    Small(u8),
    Nested { prefix: u8, value: Padded },
    Large([u64; 32]),
}

#[repr(C)]
#[derive(PmCopy, Copy)]
enum Fieldless {
    Negative = -7,
    Positive = 42,
}

#[repr(C)]
#[derive(PmCopy, Copy)]
struct Dense {
    id: u64,
    kind: Fieldless,
    count: u32,
    data: [u8; 256],
}

#[repr(C)]
#[derive(PmCopy, Copy)]
struct PaddedArray {
    tag: u8,
    data: [u16; 8],
    tail: u32,
}

#[repr(C)]
#[derive(PmCopy, Copy)]
struct LargePadded {
    small: u8,
    data: [u64; 32 * 1024],
}

fn chunk_count<S: PmSerialize>(value: &S) -> usize {
    let mut count = 0;
    value.visit_initialized_bytes(&mut |_, _| count += 1);
    count
}

fn check_encoding<S: PmCopy>(value: &S, expected: &[u8]) {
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
fn serialization_initializes_nested_and_array_padding() {
    let value = Nested {
        prefix: 0x11,
        values: [
            Padded {
                small: 0x22,
                wide: 0x0123_4567_89ab_cdef,
                tail: 0x33,
            },
            Padded {
                small: 0x44,
                wide: u64::MAX,
                tail: 0x55,
            },
        ],
        pair: Pair(0x66, 0x1234_5678),
        empty: [],
        flag: true,
    };
    let mut expected = vec![0u8; size_of::<Nested>()];
    expected[offset_of!(Nested, prefix)] = 0x11;
    let array_offset = offset_of!(Nested, values);
    put_padded(
        &mut expected,
        array_offset,
        0x22,
        0x0123_4567_89ab_cdef,
        0x33,
    );
    put_padded(
        &mut expected,
        array_offset + size_of::<Padded>(),
        0x44,
        u64::MAX,
        0x55,
    );
    let pair_offset = offset_of!(Nested, pair);
    expected[pair_offset] = 0x66;
    let wide_offset = pair_offset + offset_of!(Pair, 1);
    expected[wide_offset..wide_offset + 4].copy_from_slice(&0x1234_5678u32.to_ne_bytes());
    expected[offset_of!(Nested, flag)] = 1;
    check_encoding(&value, &expected);
}

#[test]
fn serialization_zeros_inactive_enum_payload_and_preserves_tags() {
    let mut expected = vec![0u8; size_of::<Choice>()];
    check_encoding(&Choice::Empty, &expected);

    expected[..4].copy_from_slice(&1i32.to_ne_bytes());
    let value = Choice::Small(0xab);
    let Choice::Small(field) = &value else {
        unreachable!()
    };
    let offset = (field as *const u8).addr() - (&value as *const Choice).addr();
    expected[offset] = 0xab;
    check_encoding(&value, &expected);

    expected.fill(0);
    expected[..4].copy_from_slice(&2i32.to_ne_bytes());
    let value = Choice::Nested {
        prefix: 0xcd,
        value: Padded {
            small: 0xef,
            wide: 0x1234_5678_9abc_def0,
            tail: 0x42,
        },
    };
    let Choice::Nested {
        prefix,
        value: field,
    } = &value
    else {
        unreachable!()
    };
    let base = (&value as *const Choice).addr();
    expected[(prefix as *const u8).addr() - base] = 0xcd;
    put_padded(
        &mut expected,
        (field as *const Padded).addr() - base,
        0xef,
        0x1234_5678_9abc_def0,
        0x42,
    );
    check_encoding(&value, &expected);

    expected.fill(0);
    expected[..4].copy_from_slice(&3i32.to_ne_bytes());
    let value = Choice::Large([0x1234_5678_9abc_def0; 32]);
    let Choice::Large(field) = &value else {
        unreachable!()
    };
    let offset = (field as *const [u64; 32]).addr() - (&value as *const Choice).addr();
    for index in 0..32 {
        expected[offset + index * 8..offset + (index + 1) * 8]
            .copy_from_slice(&0x1234_5678_9abc_def0u64.to_ne_bytes());
    }
    check_encoding(&value, &expected);
}

#[test]
fn serialization_handles_fieldless_enums_and_initialized_read_buffers() {
    check_encoding(&Fieldless::Negative, &(-7i32).to_ne_bytes());
    check_encoding(&Fieldless::Positive, &42i32.to_ne_bytes());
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
        kind: Fieldless::Positive,
        count: 0x89ab_cdef,
        data: core::array::from_fn(|index| index as u8),
    };
    assert_eq!(chunk_count(&value), 1);
    let expected = [
        &value.id.to_ne_bytes()[..],
        &42i32.to_ne_bytes(),
        &value.count.to_ne_bytes(),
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

    assert_eq!(chunk_count(&Choice::Large([7; 32])), 2);
    let padded = Padded {
        small: 1,
        wide: 2,
        tail: 3,
    };
    assert_eq!(chunk_count(&[padded; 2]), 6);
}
