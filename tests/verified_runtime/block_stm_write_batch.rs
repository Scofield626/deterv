use crate::framework::types::ObjId;
use crate::verified_block_stm::write_batch::prepare;
use std::collections::BTreeSet;

pub fn run() {
    // Cover every four-write key sequence over three keys and every prior key set.
    for sequence in 0..81u64 {
        for mask in 0..8u64 {
            let mut previous = Vec::new();
            for key in 0..3 {
                if mask & (1 << key) != 0 {
                    previous.push((ObjId { id: key }, 90u64));
                    previous.push((ObjId { id: key }, 99));
                }
            }
            let mut code = sequence;
            let mut writes = Vec::new();
            for value in 0..4 {
                writes.push((ObjId { id: code % 3 }, value));
                code /= 3;
            }
            let (values, obsolete, added) = prepare(&previous, &writes);
            let mut expected_obsolete = BTreeSet::new();
            let mut expected_added = false;
            for key in 0..3 {
                let expected = writes.iter().rev().find(|(obj, _)| obj.id == key);
                assert_eq!(values.get(&key).copied(), expected.map(|(_, value)| value));
                if mask & (1 << key) != 0 && expected.is_none() {
                    expected_obsolete.insert(key);
                }
                if mask & (1 << key) == 0 && expected.is_some() {
                    expected_added = true;
                }
            }
            assert_eq!(obsolete, expected_obsolete);
            assert_eq!(added, expected_added);
            assert_eq!(
                writes.iter().map(|(_, value)| *value).collect::<Vec<_>>(),
                vec![0, 1, 2, 3]
            );
        }
    }
    let previous = vec![(ObjId { id: 0 }, Some(10u64))];
    let writes = vec![
        (ObjId { id: u64::MAX }, Some(20)),
        (ObjId { id: u64::MAX }, None),
    ];
    let (values, obsolete, added) = prepare(&previous, &writes);
    assert_eq!(values.get(&u64::MAX), Some(&&None));
    assert_eq!(obsolete, BTreeSet::from([0]));
    assert!(added);
    let empty = Vec::new();
    let (values, obsolete, added) = prepare(&previous, &empty);
    assert!(values.is_empty());
    assert_eq!(obsolete, BTreeSet::from([0]));
    assert!(!added);
    let (values, obsolete, added) = prepare(&empty, &empty);
    assert!(values.is_empty() && obsolete.is_empty() && !added);
    println!("BlockSTM write batches: passed");
}
