use crate::verified_block_stm::reads::{read, Entry, Origin, Read};
use std::collections::BTreeMap;

pub fn run() {
    let initial = Some(Some(7u64));
    let mut writes = BTreeMap::new();
    assert!(matches!(
        read(&writes, &initial, 0),
        Read::Value {
            origin: Origin::Initial,
            value: Some(&Some(7))
        }
    ));
    writes.insert(
        0,
        Entry {
            incarnation: 2,
            value: Some(10),
            estimate: false,
        },
    );
    writes.insert(
        3,
        Entry {
            incarnation: 4,
            value: None,
            estimate: true,
        },
    );
    writes.insert(
        u32::MAX,
        Entry {
            incarnation: 1,
            value: Some(99),
            estimate: false,
        },
    );
    assert!(matches!(
        read(&writes, &initial, 3),
        Read::Value {
            origin: Origin::Published {
                writer: 0,
                incarnation: 2
            },
            value: Some(&Some(10))
        }
    ));
    assert!(matches!(
        read(&writes, &initial, u32::MAX),
        Read::Dependency(3)
    ));
    writes.get_mut(&3).unwrap().estimate = false;
    assert!(matches!(
        read(&writes, &initial, u32::MAX),
        Read::Value {
            origin: Origin::Published {
                writer: 3,
                incarnation: 4
            },
            value: Some(&None)
        }
    ));
    writes.remove(&3);
    assert!(matches!(
        read(&writes, &initial, u32::MAX),
        Read::Value {
            origin: Origin::Published {
                writer: 0,
                incarnation: 2
            },
            value: Some(&Some(10))
        }
    ));
    let absent = None;
    assert!(matches!(
        read(&writes, &absent, 0),
        Read::Value {
            origin: Origin::Initial,
            value: None
        }
    ));
    println!("BlockSTM read origins: passed");
}
