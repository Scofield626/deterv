use crate::verified_block_stm::reads::{read, Entry, Origin, Read};
use crate::verified_block_stm::versions::{mark_estimate, publish, remove};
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
    publish(&mut writes, 3, 5, None);
    assert_eq!(writes[&3].incarnation, 5);
    assert!(!writes[&3].estimate);
    assert!(matches!(
        read(&writes, &initial, u32::MAX),
        Read::Value {
            origin: Origin::Published {
                writer: 3,
                incarnation: 5
            },
            value: Some(&None)
        }
    ));
    mark_estimate(&mut writes, 3);
    assert!(matches!(
        read(&writes, &initial, u32::MAX),
        Read::Dependency(3)
    ));
    assert_eq!(writes[&3].value, None);
    assert_eq!(writes[&3].incarnation, 5);
    remove(&mut writes, 3);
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
