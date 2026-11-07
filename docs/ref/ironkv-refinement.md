# IronKV in Verus: The Mental Model

What verified-ironkv proves, the ideas it is built from, and what they teach
us about verifying a distributed deterministic runtime. Read against
verified-ironkv `7e35ed0` (November 2026). File pointers are at the end.

**In short:** verified-ironkv proves that each host *follows its protocol*.
Whether those protocols *together* make a correct key-value store is left to
IronFleet's original Dafny proof.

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
   host protocol         what one host may do in one step   ◄── where the halves meet
        ▲
        │  systems reasoning: one host, one step at a time
   host implementation   loops, buffers, maps, serialization
```

Above the host protocol, the proof is about *ideas*: who owns a key, why a stale
redirect is harmless, why the cluster acts like one table. Below it, the proof
is about *engineering*: does this loop, map, or serializer do what the step
says? Neither half needs the other's details.

The Verus port relies on this split. It re-proves only the lower half:
about 8,000 verified lines, mostly serialization, a range-based delegation
map, and delivery bookkeeping, with no VerusSync and no `Tracked` state. The
host protocol, which IronFleet verified, becomes a hand-translated trusted
spec. That the lower half could be redone in another language and tool,
against essentially the same protocol, is good evidence the split is real.
Nothing in the repository checks the upper half: there is no global state, no
ownership invariant, and no service spec.

## 2. A host is a step function; the world is a log

Below the host protocol, a host is a single-threaded loop, and each iteration is one
protocol step. A step reads some packets, reads the clock at most once,
updates local state, and sends some packets. Every interaction with the
outside world is appended to a ghost **IO history**.

Each iteration owes one commuting square: the abstract old state, the abstract
new state, and the IO events just appended must form one legal protocol step.
With no shared memory or interleaving inside a host, the bridge from code to
protocol is one abstraction function and one postcondition, with no tokens.

This is IronFleet's bet: keep each host sequential, so the only hard
concurrency lies *between* hosts, in the upper half.

## 3. Atomic steps are earned by a discipline, and the discipline is a type

Real hosts' receives and sends interleave with every other host's, so
treating a step as atomic needs an argument. IronFleet's is reduction: if
every step receives everything before sending anything, its receives can be
slid later and its sends earlier until the step's events sit together. A
receive can always wait, because a sent packet stays available. A send can
always go sooner, because nobody can receive it before it exists.

IronFleet checked this ordering on the events each step recorded. The port
also makes the wrong order impossible to write. Each step starts with the
network handle *Receiving*; a send ends that phase and moves the handle to
*Sending*. Only the trusted main loop can move it back, using a capability
verified code cannot forge.

The pattern: **move a check on what a step did into a precondition on each IO
call**, so a bad step fails to type-check instead of failing a later proof.
The reduction theorem itself is not proved in the repository.

## 4. Ownership moves as data; uniqueness is a global invariant

IronKV shards keys across hosts and rebalances by moving key ranges: the owner
sends a range, keys and values together, in a `Delegate` message. Each host
keeps a possibly stale **local belief** about who owns what; a stale host
redirects the client, which retries.

Nothing in a message is ghost, so uniqueness must come from a **global
invariant** over every host's state and every packet in flight. IronFleet's
Dafny proof states it as each key being claimed in exactly one place: one host,
or one in-flight `Delegate`.

That is one of two ways to prove a single owner:

| | Ownership as data (IronFleet) | Ownership as a token (VerusSync, Iris) |
|---|---|---|
| A message carries | the data | the data plus a linear ghost resource |
| Uniqueness comes from | an inductive invariant over all hosts and packets | an inductive invariant on the token protocol, plus linearity at each transfer |
| Guarantees | exactly one owner | at most one owner; a dropped token is lost |
| Fails if | some step breaks the invariant | a trusted transport copies or invents a token |

A useful way to hold both: **a token is a piece of the global invariant that
its holder can carry.** Tokens let the verifier check ownership locally, at
each transfer, rather than over the whole system. That is cheap when the
verifier sees every transfer, as inside one process. Across machines, tokens
need more: a logic proved sound over a network model (Aneris, Grove), or a
transport trusted to move them. Otherwise, the global invariant is what is
left.

## 5. Reliability is its own protocol layer

Moving ownership as data works only if a `Delegate` is neither lost nor
applied twice, and IronKV gets that from a separate layer. The network may
drop, delay, and duplicate packets. The application logic is written as if
channels were reliable, and **SingleDelivery** makes them so: sequence numbers
per sender–receiver pair, cumulative acks, and retransmission of anything
unacknowledged. Duplicates are dropped, and gaps are waited out.

The layer's real effect is to *move the network assumption*. Instead of
trusting "exactly once", you trust "lossy but authenticated", with sender
identity taken from TLS, and prove the rest.

## 6. Trusting a spec moves the risk into the spec

By trusting the host protocol and the per-step contract, the port makes their
quirks invisible to verification. Two matter:

- **A host may silently ignore any packet.** The port needs this because its
  serializer cannot prove that unparseable bytes are not a message. It costs
  only liveness, which the port does not claim. IronFleet's network is a set
  of sent packets that only grows, so an ignored packet still counts as in
  flight.
- **A failed step can escape its obligations.** By reporting no sends, a
  failing step skips both the history clause and the protocol step, so packets
  it did send match no protocol step. The porters call this a bug in
  IronFleet's spec and keep it for fidelity. This one is a safety gap, for any
  application.

The general lesson: **the larger the trusted spec, the more the remaining
risk lies in reading it, not in the code.**

______________________________________________________________________

## Lessons for Remora

**We need exactly the half IronKV-Verus left out.** Our contribution sits
in the upper half: a global protocol with a conservation invariant, stated and
proved in Verus. IronKV-Verus offers no template for that layer. IronFleet's
Dafny proofs are the closest precedent, and Anvil's cluster model is the
nearest relative in Verus.

**Determinism makes our upper half smaller than theirs.** In IronKV,
ownership moves whenever a client asks, hosts act on stale beliefs, and the
invariant must tolerate races and redirects. In Remora, the coordinator fixes
every handoff before execution: each slot (o, v) has one producer and one
consumer, and the owner map is exact, not a belief. Conservation becomes a
per-slot fact with no races.

**Keep permits as tokens in one process; decide what crosses machines.** Our
in-process cluster gets conservation from linearity for free. Over TCP we
either trust the transport to move permits or restate conservation as an
invariant over proxies plus messages in flight.

**Borrow the patterns, not the proof.** The typestate (§3) fits only if one
sequential loop owns a proxy's network IO, since proxies run a concurrent
runtime. SingleDelivery (§5) and the injective serializer, which lets a proof
say the bytes received are the `Reply` that was sent, each still leave us an
end-to-end lemma.

**Write our trusted spec with permits in mind.** An ignored `Reply` must keep
its permit in flight, never destroy it. A failed send must still be accounted
for. A duplicated `Reply` must never mint a second permit, and a `Reply` should
be accepted only from the producer the coordinator named, not from any known
proxy.

______________________________________________________________________

## Where to look

In `verified-ironkv/ironsht/src/` unless noted:

- Scope statement: `README.md` at the repository root
- The per-step contract: `host_impl_t.rs`; host protocol: `host_protocol_t.rs`
- Typestate network handle: `io_t.rs`; trusted main loop: `main_t.rs`
- Delegation: `next_shard` and `next_delegate` in `host_protocol_t.rs`; `delegation_map_v.rs`
- SingleDelivery: `single_delivery_t.rs`, `single_delivery_model_v.rs`
- Serialization: `marshal_v.rs`
- IronFleet's ownership invariant: `EachKeyClaimedInExactlyOnePlace` in Ironclad's `ironfleet/src/Dafny/Distributed/Protocol/SHT/RefinementProof/InvProof.i.dfy`
