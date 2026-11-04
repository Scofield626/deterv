// sequential_exec.rs: is a log of reads/writes on a shared key-value map a valid
// sequential execution?
//
// "Sequential" means: replay the log on a map that starts empty, one op at a
// time; every read must return the current value of its key (or None if the
// key was never written).
//
//   W(0,7) R(0,7)   sequential: the read sees the last write
//   W(0,7) R(0,0)   NOT sequential: a stale read
//   R(5,-)          sequential: key 5 was never written, the read saw None
//
// Why start empty? A map that starts non-empty is the same as a log that
// begins with writes, so nothing is lost, and nothing needs an initial map.
//
// The file has five parts:
//   Part 1  Spec (trusted): what "sequential" means. Read this part carefully.
//   Part 2  Lemmas: two facts about the spec, one proved by induction.
//   Part 3  Case 1, a trace checker: decides `sequential` for a given trace.
//   Part 4  Case 2, a shared map whose history (its log of ops) is ghost:
//           that history is always sequential.
//   Part 5  Spec checks: spec tests and a client.
//
// Three kinds of state appear below:
//   physical (exec)  real runtime data: HashMap, usize. Compiled and executed.
//   ghost            proof-only data that the program updates: Ghost<T>.
//                    Erased before compilation, so it costs nothing at runtime.
//   spec             pure math: Seq, Map, spec fn. Describes the other two;
//                    never runs.
// Information flows one way only: ghost and spec code may read physical values,
// but physical code can never read ghost values. So proofs add facts, never
// behavior.
//
// A note on prefixes. Most proofs below are about prefixes of a log ("the ops
// before op i"). We name a prefix by its LENGTH: replay(log, n) is the state
// after ops 0 to n-1 of the SAME log. The alternative, building a new sequence
// log.take(n), costs proof effort: Verus does not see that two differently
// built sequences are equal (say log.take(3).drop_last() and log.take(2))
// until you ask with `assert(a =~= b)` (extensional equality), which checks
// every index. With lengths, prefix n + 1 is prefix n plus log[n], and the
// definition of `replay` says exactly that. No proof below needs `=~=`.
//
// Run with:   verus docs/tutorial/sequential_exec.rs --no-cheating
// (--no-cheating rejects assume, admit and external_body, so nothing is
// skipped. The only trust is the spec and the vstd axioms named below.)
use std::collections::HashMap;
use std::hash::Hash;
use vstd::prelude::*;
use vstd::std_specs::hash::obeys_key_model;

verus! {

// Trusted: vstd's axioms about std's HashMap; `broadcast use` makes them
// available in every proof below. E.g. the default hasher is valid, and
// u64's Hash and Eq agree with spec equality (`obeys_key_model::<u64>()`).
// Generic code below does not assume this for its key type K: it REQUIRES
// obeys_key_model::<K>(). `main` picks K = u64; these axioms discharge it.
broadcast use vstd::std_specs::hash::group_hash_axioms;

/// What we need from the key and value types: executable equality and clone,
/// each tied to spec equality (`==` in spec code is mathematical equality).
/// Rust's `==` and `clone()` promise neither for a generic type, hence this
/// trait. It is NOT trusted: every impl must prove these `ensures`.
pub trait Data: Sized {
    fn exec_eq(&self, other: &Self) -> (b: bool)
        ensures
            b == (*self == *other),
    ;

    fn exec_clone(&self) -> (r: Self)
        ensures
            r == *self,
    ;
}

impl Data for u64 {
    fn exec_eq(&self, other: &Self) -> (b: bool) {
        *self == *other
    }

    fn exec_clone(&self) -> (r: Self) {
        *self
    }
}

// ===========================================================================
// Part 1. Spec (trusted)
//
// A small state machine. The state is a Map<K, V>: the abstract shared map,
// one value per key that has been written. If these definitions do not say
// what you mean, the proofs prove the wrong property, so this is the part a
// reviewer must read.
// ===========================================================================
/// One logged operation. For a write, `val` is the value written.
/// For a read, `res` is the read's result, what it OBSERVED: Some(v), or
/// None if the key was absent.
pub enum Op<K, V> {
    Read { key: K, res: Option<V> },
    Write { key: K, val: V },
}

/// The effect of one op on the abstract state. A read changes nothing; a
/// write inserts or overwrites its key.
/// Spec functions cannot mutate, so `step` returns a new state.
pub open spec fn step<K, V>(state: Map<K, V>, op: Op<K, V>) -> Map<K, V> {
    match op {
        Op::Read { .. } => state,
        Op::Write { key, val } => state.insert(key, val),
    }
}

/// Is one op legal in `state`, the state just BEFORE it runs?
/// This is the heart of the spec: a read is legal only if it observed the
/// current value of its key. `Map::get` is None for a missing key, so a read
/// of a missing key must have observed None. A write is always legal.
pub open spec fn op_ok<K, V>(state: Map<K, V>, op: Op<K, V>) -> bool {
    match op {
        Op::Read { key, res } => state.get(key) == res,
        Op::Write { .. } => true,
    }
}

/// The abstract state after the first n ops of `log`, replayed from the
/// empty map. The recursion peels off the LAST op, yet the ops still apply
/// from the front:
///   replay(log, 3) = step(step(step(empty, log[0]), log[1]), log[2])
pub open spec fn replay<K, V>(log: Seq<Op<K, V>>, n: int) -> Map<K, V>
    decreases n,
{
    if n <= 0 {
        Map::empty()
    } else {
        step(replay(log, n - 1), log[n - 1])
    }
}

/// The first n ops of `log` form a sequential execution: every op i < n is
/// legal in the state that the ops before it produce, replay(log, i).
///
/// This recomputes `replay` for every i, so running it would be quadratic.
/// That does not matter: spec functions never run. The checker gets the same
/// answer in linear time by keeping `mem` as a running copy of `replay`.
///
/// `#[trigger]` tells Verus when to use this `forall` as a fact: whenever a
/// term `replay(log, i)` appears in a proof, Verus learns that op i was legal
/// there. Triggers guide the solver; they never change the meaning.
pub open spec fn sequential_upto<K, V>(log: Seq<Op<K, V>>, n: int) -> bool {
    forall|i: int| 0 <= i < n ==> op_ok(#[trigger] replay(log, i), log[i])
}

/// THE PROPERTY. The whole log is a sequential execution.
pub open spec fn sequential<K, V>(log: Seq<Op<K, V>>) -> bool {
    sequential_upto(log, log.len() as int)
}

// ===========================================================================
// Part 2. Lemmas
//
// A lemma is a `proof fn`: `requires` are the hypotheses, `ensures` the
// conclusion. Verus unfolds a definition one level on its own but never does
// induction, so a fact about EVERY n needs a lemma proved by recursion.
//
// Only Case 2 needs these: its log grows, so facts about `log` must be
// re-proved for log.push(op) (vstd's name for append).
// ===========================================================================
/// Appending `op` leaves the state after any old prefix n unchanged.
/// Verus sees the two sides as different terms, equal only after n
/// unfoldings, so this needs induction on n.
pub proof fn lemma_prefix_state_unchanged_by_append<K, V>(log: Seq<Op<K, V>>, op: Op<K, V>, n: int)
    requires
        0 <= n <= log.len(),
    ensures
        replay(log.push(op), n) == replay(log, n),
    decreases n,
{
    if n > 0 {
        lemma_prefix_state_unchanged_by_append(log, op, n - 1);  // induction hypothesis
    }
}

/// Case 2's proof step, written once for `read` and `write`: appending a
/// legal op keeps the history sequential and advances the state by one `step`.
pub proof fn lemma_append<K, V>(log: Seq<Op<K, V>>, op: Op<K, V>)
    requires
        sequential(log),
        op_ok(replay(log, log.len() as int), op),
    ensures
        sequential(log.push(op)),
        replay(log.push(op), log.len() as int + 1) == step(replay(log, log.len() as int), op),
{
    // Prove the `forall` inside sequential(log.push(op)), one index at a time.
    // For each op i, lemma_prefix_state_unchanged_by_append says the state
    // before it is the same as in `log`. An old op (i < log.len()) is then
    // legal by `requires` 1, and the new op (i == log.len()) by `requires` 2.
    assert forall|i: int| 0 <= i < log.push(op).len() implies op_ok(
        #[trigger] replay(log.push(op), i),
        log.push(op)[i],
    ) by {
        lemma_prefix_state_unchanged_by_append(log, op, i);
    }
    // For the second `ensures`: replay(log.push(op), len + 1) unfolds once to
    // step(replay(log.push(op), len), op), and
    // lemma_prefix_state_unchanged_by_append at n = len finishes.
    lemma_prefix_state_unchanged_by_append(log, op, log.len() as int);
}

// ===========================================================================
// Part 3. Case 1: a verified trace checker (sound AND complete)
//
// This checks a trace someone GIVES us. It cannot tell whether the trace
// faithfully records what an implementation did; Case 2 closes that gap by
// having the implementation produce the log itself.
//
// Physical state: `mem` (a HashMap), `i` (a usize), and the input `trace`.
// No ghost variables are needed: the checked prefix is named by its length,
// and that length is the physical `i`.
// ===========================================================================
/// Returns true exactly when `trace` is a sequential execution.
///
/// The postcondition is an EQUALITY, not an implication:
///   ok == true   =>  the trace is sequential      (soundness)
///   ok == false  =>  the trace is not sequential  (completeness)
/// With only `ok ==> sequential`, a checker that always returns false would
/// verify. The equality rules that out.
///
/// The precondition says K's Hash and Eq agree with spec equality, so
/// HashMap<K, V> behaves like Map<K, V>. Without it, HashMap's specs
/// promise nothing.
pub fn check_trace<K: Data + Eq + Hash, V: Data>(trace: &[Op<K, V>]) -> (ok: bool)
    requires
        obeys_key_model::<K>(),
    ensures
        ok == sequential(trace@),
{
    let mut mem: HashMap<K, V> = HashMap::new();
    let mut i: usize = 0;
    while i < trace.len()
        invariant
            obeys_key_model::<K>(),  // a loop sees only its invariant
            i <= trace.len(),
            // (I1) Abstraction relation: the physical map equals the spec
            //      state after the checked prefix. This says what `mem` MEANS.
            mem@ == replay(trace@, i as int),
            // (I2) The target property, restricted to the checked prefix.
            sequential_upto(trace@, i as int),
        decreases trace.len() - i,
    {
        match &trace[i] {
            Op::Read { key, res } => {
                // HashMap::get's spec agrees with Map::get on mem@ (None for a
                // missing key), so `seen` is exactly op_ok for this read.
                let seen = match (mem.get(key), res) {
                    (Some(cur), Some(v)) => cur.exec_eq(v),
                    (None, None) => true,
                    _ => false,
                };
                if !seen {
                    // By (I1), mem@ = replay(trace@, i), so op i breaks the
                    // `forall` in sequential(trace@). That term is the trigger
                    // and (I1) already mentions it, so no lemma is needed.
                    return false;
                }
            },
            Op::Write { key, val } => {
                // HashMap::insert is specified as Map::insert, which is
                // exactly what `step` does for a write.
                mem.insert(key.exec_clone(), val.exec_clone());
            },
        }
        // No proof code is needed to keep the invariants at i + 1:
        //   (I1) replay(trace@, i + 1) unfolds once to
        //        step(replay(trace@, i), op i), and the match above just did
        //        that step to mem.
        //   (I2) adds op i, which is legal: a read passed the check above,
        //        and a write is always legal.
        i += 1;
    }
    // Here i == trace.len(), so (I2) is exactly the postcondition.
    true
}

// ===========================================================================
// Part 4. Case 2: a shared map that carries its history as ghost state
//
// Unlike Case 1, the history is NOT in the physical state: `mem` holds only
// current values, so once key 1 is overwritten, the earlier write is gone.
// The theorem is about the history, so the history must be ghost state.
// Rule of thumb: ghost state = what the proof needs but the runtime forgets.
// ===========================================================================
pub mod shared {
    use super::*;

    /// The fields are private, so a client cannot forge or edit the log.
    /// The only way to extend it is through `read` and `write`.
    pub struct SharedMap<K, V> {
        mem: HashMap<K, V>,  // physical: the current values
        log: Ghost<Seq<Op<K, V>>>,  // ghost: every op so far, oldest first
    }

    impl<K: Data + Eq + Hash, V: Data> SharedMap<K, V> {
        /// Spec view for clients. It is `closed`: clients can use it in specs
        /// without seeing the private field.
        pub closed spec fn log(&self) -> Seq<Op<K, V>> {
            self.log@
        }

        /// wf = "well-formed": the representation invariant. It has the
        /// same shape as the checker's loop invariants (I1) and (I2):
        ///   1. obeys_key_model: HashMap's specs need it. `new` requires it
        ///      once; keeping it here spares `read` and `write` from
        ///      requiring it again.
        ///   2. Like (I1): physical map = spec state after the whole history.
        ///   3. Like (I2): the ghost history is a sequential execution.
        pub closed spec fn wf(&self) -> bool {
            &&& obeys_key_model::<K>()
            &&& self.mem@ == replay(self.log@, self.log@.len() as int)
            &&& sequential(self.log@)
        }

        /// The payoff theorem: the recorded history is sequential.
        ///
        /// Why we need it. `wf` is closed: outside this module nobody can see
        /// what it says, so nobody can get `sequential` out of it. That is on
        /// purpose, since clients should rely on the promise, not on private
        /// fields. This lemma is the one public door: it hands clients
        /// exactly the promised fact, and nothing else about the inside.
        /// The empty body works because, inside this module, Verus can see
        /// `wf`'s definition, and its last conjunct is the ensures.
        pub proof fn lemma_history_sequential(&self)
            requires
                self.wf(),
            ensures
                sequential(self.log()),
        {
        }

        /// Starts empty: the state after no ops is the empty map, and an empty
        /// history is trivially sequential.
        pub fn new() -> (s: Self)
            requires
                obeys_key_model::<K>(),
            ensures
                s.wf(),
                s.log() == Seq::empty(),
        {
            SharedMap { mem: HashMap::new(), log: Ghost(Seq::empty()) }
        }

        /// `&mut self` even for a read: the read appends to the ghost log.
        ///
        /// Note the contract says nothing about the VALUE of `r`. It only says
        /// that `r` is recorded in the log. Clients learn what `r` must be from
        /// the history being sequential (see `main` below).
        pub fn read(&mut self, key: K) -> (r: Option<V>)
            requires
                old(self).wf(),
            ensures
                final(self).wf(),
                final(self).log() == old(self).log().push(Op::Read { key, res: r }),
        {
            let r = match self.mem.get(&key) {
                Some(v) => Some(v.exec_clone()),
                None => None,
            };
            // `r` is what mem holds, and mem@ is the state after the whole
            // history, so this read is legal. lemma_append gives wf() for the
            // new history. It must use the OLD self.log@, so it comes before
            // the assignment below.
            proof {
                lemma_append(self.log@, Op::Read { key, res: r });
            }
            // Ghost update: the op takes effect here, in the sequential order.
            // No physical update: a read does not change mem.
            self.log = Ghost(self.log@.push(Op::Read { key, res: r }));
            r
        }

        pub fn write(&mut self, key: K, v: V)
            requires
                old(self).wf(),
            ensures
                final(self).wf(),
                final(self).log() == old(self).log().push(Op::Write { key, val: v }),
        {
            proof {
                lemma_append(self.log@, Op::Write { key, val: v });
            }
            // Ghost update first, only because `insert` below moves `key`
            // and `v`.
            self.log = Ghost(self.log@.push(Op::Write { key, val: v }));
            // Physical update. lemma_append said the state after the new history
            // is step(old mem, Write) = old mem with key set to v = new mem,
            // so wf() holds again.
            self.mem.insert(key, v);
        }
    }

}

// ===========================================================================
// Part 5. Spec checks and client
//
// A passing proof shows the code meets the spec; it does not show the spec is
// right. The checks below attack the spec from two sides:
//   - run it on small examples, good and bad;
//   - use it as a client would, and get a real guarantee out of it.
// Also try mutations: each should make Verus fail.
//   Drop the exec_eq check           -> invariant (I2) fails after a read
//   Drop invariant (I2)              -> the checker's ensures fails
//   Return true for a stale read     -> the checker's ensures fails (soundness)
//   Reject reads of missing keys     -> the checker's ensures fails
//     ((None, None) => false)           (completeness)
//   Skip the ghost append in read    -> read's log ensures fails
//   Delete the induction hypothesis  -> the Part 2 lemma's ensures fails
//   op_ok for reads: always true     -> the checker, spec_test_examples and
//                                       main all fail
// If a mutation still verifies, the spec or the invariant is too weak.
// ===========================================================================
/// The three examples from the top of the file.
///
/// Why we need it. A test checks the spec against examples whose answer we
/// already know. It is a proof fn because the spec exists only for the
/// prover: there is nothing to run.
proof fn spec_test_examples() {
    let w = Op::Write { key: 0u64, val: 7u64 };
    // W(0,7) R(0,7) is sequential: build it one legal op at a time.
    lemma_append(Seq::empty(), w);
    lemma_append(seq![w], Op::Read { key: 0u64, res: Some(7u64) });
    assert(sequential(seq![w, Op::Read { key: 0u64, res: Some(7u64) }]));
    // W(0,7) R(0,0) is not: op 1 is a counterexample. Mentioning the term
    // replay(bad, 1) fires the trigger of `sequential`'s forall at i = 1.
    let bad = seq![w, Op::Read { key: 0u64, res: Some(0u64) }];
    assert(!op_ok(replay(bad, 1), bad[1]));
    assert(!sequential(bad));
    // R(5,-) is sequential: a read of a never-written key observes None.
    lemma_append(Seq::empty(), Op::Read { key: 5u64, res: None::<u64> });
    assert(sequential(seq![Op::Read { key: 5u64, res: None::<u64> }]));
}

/// Read-your-writes for free. `read`'s contract says nothing about the value
/// of x, yet the client proves x == Some(42). The fact comes from the spec:
/// the last op is R(1, x), and op_ok says it must observe the state after
/// W(1, 42). This is also a sanity check: a vacuous spec could not give this.
fn main() {
    let mut m = shared::SharedMap::<u64, u64>::new();
    m.write(1, 42);
    let x = m.read(1);  // m.log() = [W(1,42), R(1,x)]
    proof {
        m.lemma_history_sequential();
        // Instantiate `sequential` at op 1, the read: mentioning the trigger
        // term replay(m.log(), 1) hands us op_ok for it. The state after the
        // first op is {1: 42}, so the read must have observed Some(42).
        assert(op_ok(replay(m.log(), 1), m.log()[1]));
        assert(x == Some(42u64));
    }
}

} // verus!
