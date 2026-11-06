# IronKV in Verus: The Mental Model

What verified-ironkv proves, the ideas it is built from, and what they teach
us about verifying a distributed deterministic runtime. Read against
verified-ironkv `7e35ed0` (November 2026). File pointers are at the end.

**In short:** verified-ironkv proves that each host *follows its
protocol*. Whether those protocols *together* make a correct key-value store
is left to IronFleet's original Dafny proof.

______________________________________________________________________

## 1. A distributed proof is two proofs, glued at the host protocol

IronFleet splits a distributed proof into two independent proofs that meet at
one artifact, the **host protocol**: a state machine saying what one host may
do in one step.

```
   service spec          "the cluster behaves like one hash table"
        ▲
        │  distributed reasoning: invariants over all hosts and packets
   distributed protocol  every host protocol, run together over the network
        ▲
        │  composition
   host protocol         what one host may do in one step   ◄── the seam
        ▲
        │  systems reasoning: one host, one step at a time
   host implementation   loops, buffers, maps, serialization
```

Above the seam, the proof is about *ideas*: who owns a key, why a stale
redirect is harmless, why the cluster acts like one table. Below it, the proof
is about *engineering*: does this loop, map, or serializer do what the step
says? Neither half needs the other's details.

The Verus port takes the seam at its word. It re-proves only the lower half
and keeps the host protocol as a **trusted spec**, hand-translated from
IronFleet's Dafny. Its README says so plainly. That the lower half could be
redone in another language and tool, against essentially the same protocol,
is good evidence the seam is real.

The price is that nothing in the repository checks the upper half: no global
state, no ownership invariant, no service spec. The Verus code alone shows
"each host obeys its rules", not "the store is correct".

## 2. A host is a step function; the world is a log

Below the seam, a host is a single-threaded loop, and each iteration is one
protocol step. A step reads some packets, reads the clock at most once,
updates local state, and sends some packets. Every interaction with the
outside world is appended to a ghost **IO history**.

Each iteration owes one commuting square: the abstract old state, the abstract
new state, and the IO events just appended must form one legal protocol step.
With no shared memory or interleaving inside a host, the bridge from code to
protocol is one abstraction function and one postcondition, with no tokens.

This is IronFleet's bet: keep each host sequential, so the only hard
concurrency lies *between* hosts, above the seam.

## 3. Atomic steps are earned by a discipline, and the discipline is a type

The step function is a fiction, and the port earns it with a type. Real hosts'
receives and sends interleave with every other host's. IronFleet's reduction
argument says that if every step receives everything before sending anything,
receives can slide earlier and sends later until each step looks atomic.

The port makes that ordering a **typestate** on the network handle. Each step
starts *Receiving*. A send moves the handle to *Sending*, and only the trusted
main loop can move it back, using a capability verified code cannot forge.
Verified code therefore *cannot* write a step that sends and then receives.

The pattern generalizes: **turn a global proof precondition into a local,
unforgeable capability**, so verified code cannot break it even by accident.
Note the limit: the port enforces the discipline, but the reduction theorem
that relies on it is not proved in the repository.

## 4. Ownership moves as data; uniqueness is a global invariant

The first fact a per-host proof cannot see is that every key has exactly one
owner. IronKV moves ownership as plain data and leaves uniqueness to a global
invariant.

Keys are sharded and rebalanced by moving key ranges: the owner sends a range,
keys and values together, in a `Delegate` message. Each host keeps a possibly
stale **local belief** about who owns what; a stale host redirects the client,
which retries.

Nothing in a message is ghost, so nothing carries uniqueness. In IronFleet it
is a **global invariant** over every host's state and every packet in flight:
each key is owned by one host or by one in-flight `Delegate`. The Verus port
has no global state, so this invariant does not appear there.

That is one of two ways to prove "exactly one owner":

| | Ownership as data (IronFleet) | Ownership as a token (VerusSync, Iris) |
|---|---|---|
| A message carries | the data | the data plus a linear ghost resource |
| Uniqueness lives in | an invariant over the global state | the linearity of the token |
| Checked by | one proof over the whole protocol | the type checker, at every transfer |
| Fails if | some step breaks the invariant | a trusted primitive copies or invents a token |

A useful way to hold both: **a token is the global invariant pre-split into
pieces each party can carry; the invariant is the tokens put back together.**
They state the same fact. Tokens are cheaper when something enforces
linearity, such as one type checker over one process. When nothing does, as
between independent machines, the invariant is the only option.

## 5. Reliability is its own protocol layer

Moving ownership as data works only if a `Delegate` is neither lost nor
applied twice, and IronKV gets that from a separate layer. The network may
drop, delay, and duplicate packets. The application logic is written as if
channels were reliable, and **SingleDelivery** makes them so: per-destination
sequence numbers, a record of the last number accepted from each sender,
cumulative acks, and retransmission of anything unacknowledged. Duplicates are
dropped, and gaps are waited out.

The layer's real effect is to *move the network assumption*. Instead of
trusting "exactly once", you trust "lossy but authenticated", with sender
identity taken from TLS, and prove the rest. The port proves the
SingleDelivery code against its trusted spec; the end-to-end claim that each
message is processed at most once belongs to the missing upper half.

## 6. Trusting a spec moves the risk into the spec

A trusted spec is never checked, so its quirks become the system's behavior,
invisible to verification. Two in the host protocol are worth knowing:

- A host may silently ignore any packet. The port added this because its
  serializer cannot prove that unparseable bytes are not a message, and it is
  acceptable only because the port does not prove liveness.
- A failed step is barely constrained: by reporting no IO events, it escapes
  the history clause, so its sends go unaccounted for. The porters call this a
  bug in IronFleet's spec and keep it for fidelity.

Both are tolerable in a key-value store, where retransmission repairs lost
packets and a failed host stops. Both would be bugs in a system that moves
linear resources: a dropped packet carrying the only token destroys the
resource, and a send whose fate is unknown leaves it nowhere. The general
lesson: **the larger the trusted spec, the more the remaining risk lies in
reading it, not in the code.**

## 7. With the protocol trusted, the effort goes into engineering

Most of the roughly 8,000 verified lines are plain engineering: serialization,
a range-based delegation map, and SingleDelivery bookkeeping. The serializer's
injectivity lemma is what lets a proof say "the bytes received parse to
exactly the message that was sent". The port uses no VerusSync and no
`Tracked` state; a comment in the protocol spec leaves translating it into
Verus's state-machine form as a TODO.

______________________________________________________________________

## Lessons for Remora

**We need exactly the half IronKV-Verus left out.** Our contribution sits
above the seam: a global protocol with a conservation invariant, stated and
proved in Verus. IronKV-Verus offers no template for that layer. IronFleet's
Dafny proofs are the closest precedent, and Anvil's cluster model is the
nearest relative in Verus.

**Determinism makes our upper half smaller than theirs.** In IronKV,
ownership moves whenever a client asks, hosts act on stale beliefs, and the
invariant must tolerate races and redirects. In Remora, the coordinator fixes
every handoff before execution: each slot (o, v) has one producer and one
consumer, and the owner map is exact, not a belief. Conservation becomes a
per-slot fact with no races.

**Choose the ownership view by what enforces linearity.** Inside one process,
tokens on channels are cheap and natural; that is our in-process cluster plan.
Across machines nothing enforces linearity. Either we trust the network
primitive never to copy or invent a permit, or we take the IronFleet view and
state conservation as an invariant over proxies plus messages in flight.

**Borrow the patterns, not the proof.**

- The Receiving/Sending typestate enforces the atomic-step discipline on a
  proxy's network loop at little cost.
- SingleDelivery moves the trust from "exactly once" to "lossy but
  authenticated". We would still owe the end-to-end lemma.
- Injective serialization lets us say "the bytes received are the `Reply`
  that was sent".

**Read our trusted spec with permits in mind.** "May ignore any packet" and
"failed sends go unaccounted for" are tolerable for IronKV and fatal for
permits. A dropped or failed `Reply` must leave its permit in flight, never
destroy it. A duplicated `Reply` must never mint a second permit. A `Reply`
should be accepted only from the producer the coordinator named, not from any
known proxy.

______________________________________________________________________

## Where to look

In `verified-ironkv/ironsht/src/` unless noted:

- Scope statement: `README.md`, opening section
- The seam (per-step contract): `host_impl_t.rs`; host protocol: `host_protocol_t.rs`
- Typestate network handle: `io_t.rs`; trusted main loop: `main_t.rs`
- Delegation: `next_shard` and `next_delegate` in `host_protocol_t.rs`; `delegation_map_v.rs`
- SingleDelivery: `single_delivery_t.rs`, `single_delivery_model_v.rs`
- Serialization: `marshal_v.rs`
