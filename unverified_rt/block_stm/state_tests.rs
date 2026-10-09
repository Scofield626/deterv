use super::*;

const FLAG: ObjId = ObjId { id: 0 };
const X: ObjId = ObjId { id: 1 };
const Y: ObjId = ObjId { id: 2 };

// T1 and T2 validate before T0 changes FLAG. Both must then abort.
fn aborted_chain() -> BlockStmState<u64, u64> {
    let mut state = BlockStmState::new(3);
    assert_eq!(state.next_execution(), Some((0, 0)));
    assert_eq!(state.next_execution(), Some((1, 0)));
    assert_eq!(state.next_execution(), Some((2, 0)));
    assert!(state.publish_attempt(1, 0, vec![(FLAG, None)], vec![(X, 10)], 10));
    assert_eq!(state.next_execution(), None);
    let (version, value) = state.read(X, 2).unwrap();
    assert_eq!(value, Some(10));
    assert!(state.publish_attempt(2, 0, vec![(X, version)], vec![(Y, 10)], 10));
    assert_eq!(state.next_execution(), None);
    assert!(!state.all_accepted());
    assert!(state.publish_attempt(0, 0, vec![], vec![(FLAG, 1)], 1));
    assert_eq!(state.next_execution(), Some((1, 1)));
    assert_eq!(state.next_execution(), Some((2, 1)));
    assert_eq!(state.read(X, 2), Err(1));
    assert_eq!(state.stats.aborts, 2);
    state
}

#[test]
fn shrinking_writes_remove_estimates_and_wake_dependents() {
    let mut state = aborted_chain();
    state.suspend(2, 1, 1);
    assert_eq!(state.next_execution(), None);
    assert!(state.publish_attempt(1, 1, vec![(FLAG, Some((0, 0)))], vec![], 20));
    assert_eq!(state.next_execution(), Some((2, 1)));
    assert_eq!(state.read(X, 2), Ok((None, None)));
    assert!(!state.publish_attempt(1, 0, vec![], vec![(X, 99)], 99));
    assert!(state.publish_attempt(2, 1, vec![(X, None)], vec![(Y, 0)], 0));
    assert_eq!(state.next_execution(), None);
    assert!(state.all_accepted());
    assert_eq!(state.stats.executions, 6);
    assert_eq!(state.stats.dependency_waits, 1);
    assert!(state.stats.validations >= 5);
    assert_eq!(
        state.into_accepted_outputs(),
        [(1, vec![(FLAG, 1)]), (20, vec![]), (0, vec![(Y, 0)])]
    );
}

#[test]
fn publication_before_wait_registration_cannot_lose_a_wakeup() {
    let mut state = aborted_chain();
    assert!(state.publish_attempt(1, 1, vec![(FLAG, Some((0, 0)))], vec![(X, 20)], 20));
    state.suspend(2, 1, 1);
    assert_eq!(state.next_execution(), Some((2, 1)));
    assert_eq!(state.read(X, 2), Ok((Some((1, 1)), Some(20))));
}

#[test]
fn all_observations_of_a_repeated_read_are_validated() {
    let mut state = BlockStmState::new(2);
    assert_eq!(state.next_execution(), Some((0, 0)));
    assert_eq!(state.next_execution(), Some((1, 0)));
    let first = state.read(X, 1).unwrap().0;
    assert!(state.publish_attempt(0, 0, vec![], vec![(X, 1)], 1));
    let second = state.read(X, 1).unwrap().0;
    assert!(state.publish_attempt(1, 0, vec![(X, first), (X, second)], vec![], 99));
    assert_eq!(state.next_execution(), Some((1, 1)));
    assert_eq!(state.stats.aborts, 1);
    assert!(state.publish_attempt(1, 1, vec![(X, second)], vec![], 1));
    assert_eq!(state.next_execution(), None);
    assert_eq!(
        state.into_accepted_outputs(),
        [(1, vec![(X, 1)]), (1, vec![])]
    );
}

#[test]
fn reads_ignore_later_writers_and_preserve_tombstones() {
    let mut state = BlockStmState::new(3);
    for index in 0..3 {
        assert_eq!(state.next_execution(), Some((index, 0)));
    }
    assert!(state.publish_attempt(2, 0, vec![], vec![(X, Some(100))], ()));
    assert_eq!(state.read(X, 1), Ok((None, None)));
    assert!(state.publish_attempt(0, 0, vec![], vec![(X, Some(7)), (X, None)], ()));
    assert_eq!(state.read(X, 1), Ok((Some((0, 0)), Some(None))));
    assert_eq!(state.read(X, 0), Ok((None, None)));
    assert!(state.publish_attempt(1, 0, vec![], vec![], ()));
    assert_eq!(state.next_execution(), None);
    assert!(state.all_accepted());
}

#[test]
fn stop_and_empty_block_do_not_schedule_execution() {
    let mut empty = BlockStmState::<u64, ()>::new(0);
    assert!(empty.all_accepted());
    assert_eq!(empty.next_execution(), None);
    let mut stopped = BlockStmState::<u64, ()>::new(1);
    stopped.stopped = true;
    assert_eq!(stopped.next_execution(), None);
}
