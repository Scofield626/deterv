use crate::verified_block_stm::captured_reads::CapturedReads;
use crate::verified_block_stm::reads::Origin;
use crate::verified_block_stm::versions::{mark_estimate, publish};
use std::collections::BTreeMap;
use std::sync::Arc;

pub fn run() {
    let mut writes = BTreeMap::new();
    let initial = None;
    let mut reads = CapturedReads::<u64>::new(3);
    let absent = reads.get(7, &writes, &initial).ok().unwrap();
    assert_eq!(absent.origin, Origin::Initial);
    assert!(absent.value.is_none());
    publish(&mut writes, 1, 0, Arc::new(10));
    let repeated = reads.get(7, &writes, &initial).ok().unwrap();
    assert_eq!(repeated.origin, Origin::Initial);
    assert!(repeated.value.is_none());
    let first = reads.get(8, &writes, &initial).ok().unwrap();
    mark_estimate(&mut writes, 1);
    assert!(matches!(reads.get(9, &writes, &initial), Err(1)));
    let cached = reads.get(8, &writes, &initial).ok().unwrap();
    assert_eq!(cached.origin, first.origin);
    assert!(Arc::ptr_eq(
        cached.value.as_ref().unwrap(),
        first.value.as_ref().unwrap()
    ));
    publish(&mut writes, 1, 1, Arc::new(20));
    let resumed = reads.get(9, &writes, &initial).ok().unwrap();
    assert_eq!(
        resumed.origin,
        Origin::Published {
            writer: 1,
            incarnation: 1
        }
    );
    assert_eq!(*resumed.value.unwrap(), 20);
    let mut retry = CapturedReads::new(3);
    let fresh = retry.get(7, &writes, &initial).ok().unwrap();
    assert_eq!(
        fresh.origin,
        Origin::Published {
            writer: 1,
            incarnation: 1
        }
    );
    assert_eq!(*fresh.value.unwrap(), 20);
    println!("BlockSTM captured reads: passed");
}
