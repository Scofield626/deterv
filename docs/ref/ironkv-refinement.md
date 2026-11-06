# How verified-ironkv (IronSHT in Verus) Connects Its Verification Layers

**Scope:** what the Verus port of IronFleet's IronSHT actually proves, how the
exec host binds to its protocol spec, and how network, ownership transfer, and
single delivery are modeled. IronKV-only except the last section.
**Source:** `~/verified-ironkv/ironsht/src/` (and `ironsht/csharp/` for the trusted
IO), commit `7e35ed097c4089b9fbda483ea2629a0033f4d874`, read on 2026-11-06. Read
only; not re-verified locally. Paths below are relative to `ironsht/src/` unless
prefixed.

______________________________________________________________________

## The stack at a glance

```
C# IoFramework (TCP + TLS, sender/receiver threads)   ← trusted, unverified C#
   │   FFI callbacks, `#[verifier(external)]` glue (lib.rs:171-196)
   ▼
NetClient   (io_t.rs)                 ← trusted: external_body send/receive; ghost history + Receiving/Sending
   │
exec HostState::real_next_impl        ← VERIFIED (_v): host_impl_v, CSingleDelivery, DelegationMap, marshal
   │   next_ensures: host_protocol_t::next(view(pre), view(post), parse(ios))  ∧  history' = history ++ ios
   ▼
host_protocol_t::next  (one host)     ← TRUSTED spec (_t). In IronFleet this was Protocol/SHT/Host.i.dfy
   ┊
   ┊   distributed system (all hosts + packet set)      ┐
   ┊   reduction theorem (atomic host steps)            │  NOT IN THIS REPO
   ┊   protocol ⇒ SHT service spec (one hash table)     ┘  (IronFleet Dafny only)
   ▼
(no service spec: abstract_service_t.rs = AppRequest/AppReply enums, 28 lines)
```

**The most important fact:** the Verus port re-verifies only the implementation
layer against a **trusted per-host protocol spec**. README.md:7-12: "this
repository only verifies the 'host program' … doesn't replicate that layer of
proof". There is no global state, no cross-host invariant, no service spec, and
no reduction proof. The host protocol and SingleDelivery spec were `.i` (verified)
files in IronFleet, per the source comments (host_protocol_t.rs:19,
single_delivery_t.rs:73, delegation_map_t.rs:2); here they are `_t` (trusted). So
the TCB is **larger** than IronFleet's (inference from IronFleet's `.s`/`.i`
naming convention).

| Obligation | `file:line` | Connects | Status |
|---|---|---|---|
| `next_impl` ensures `next_ensures` | host_impl_t.rs:126-146 | exec step ↔ one `host_protocol_t::next` step + IO history | **proved** (host_impl_v.rs:1780-1837) |
| `init_impl` ensures `init_ensures` | host_impl_t.rs:91-113 | exec init ↔ `host_protocol_t::init` | **proved** (host_impl_v.rs:398-432) |
| `HostState::next` | host_impl_t.rs:149-152 | raw byte IOs ↔ typed IOs via `abstractify_raw_log_to_ios` | definitional; parse defined in `_v` (host_impl_v.rs:139, net_sht_v.rs:68) |
| main loop | main_t.rs:29-93 | runs `next_impl` forever, restates the ensures, `netc.reset()` | trusted code, Verus-checked |
| NetClient ghost state machine | io_t.rs:225-421 | receive-before-send per step (reduction obligation) | trusted `external_body` specs |
| host protocol ⇒ distributed ⇒ service | — | — | **absent** |

Like vNR, there is no fused theorem. Unlike vNR, the chain also has no upper
layers: the top of what Verus checks is "every iteration of the trusted main loop
took one `host_protocol_t::next` step and appended exactly its IOs to the network
history" (main_t.rs:77-85).

______________________________________________________________________

## Layer 1 — exec ↔ host protocol: abstraction function + per-step ensures

Classic IronFleet style, not tokens. `HostState` (host_impl_v.rs:198-211) holds
concrete fields; a closed `view()` (host_impl_v.rs:228-244) maps it to
`AbstractHostState` (host_protocol_t.rs:38-48). The step contract
(host_impl_t.rs:126-136):

```rust
next_ensures(old_self, old_netc, new_self, new_netc, (ok, res)) =
    ok == new_netc.ok()
 && ok ==> new_self.invariants(..)
 && ok ==> HostState::next(old_self@, new_self@, res@.ios)        // protocol step on view()
 && ok ==> res@.event_seq() == res@.ios                           // what we did == what we claim
 && (ok || res@.sends.len() > 0) ==> new_netc.history() == old_netc.history() + res@.event_seq()
 && res@.well_typed_events()                                      // recvs ++ ≤1 clock ++ sends
```

- `HostState::next` = `host_protocol_t::next(pre, post, abstractify_raw_log_to_ios(ios))`
  (host_impl_t.rs:149-152): raw `Seq<u8>` IOs are parsed into
  `SingleMessage<Message>` IOs by `sht_demarshal_data` (net_sht_v.rs:68-73, a
  `choose` over marshalable values whose serialization equals the bytes).
- `host_protocol_t::next` (host_protocol_t.rs:575-580) = `wf` ∧ constants fixed ∧
  `exists step. next_step` ∧ no invalid sends. `Step` (:505-512):
  `ReceivePacket | ProcessReceivedPacket | SpontaneouslyRetransmit | Stutter |
  IgnoreUnparseablePacket | IgnoreNonsensicalDelegationPacket`.
- Exec scheduler `real_next_impl` (host_impl_v.rs:1780-1837) round-robins
  `next_action_index ∈ {0,1,2}` → receive / process buffered packet / maybe
  retransmit, and supplies the `Step` witness for each branch.
- **Failure branch.** On `!ok` the history clause is weak. host_impl_v.rs:626-638
  documents this as a bug in IronFleet's `Host.s.dfy` that the port preserves on
  purpose: a failed send batch is not tracked against the history.

### Trusted/verified split

- `_t` files carry `#![verus::trusted]`; no `_v` file does, and `_v` files contain
  no `assume`, `admit`, `external`, or `axiom` (grep over `*_v.rs`, `verus_extra/`).
- Trust escapes live only in `_t`: `NetClient` ops (`external_body`, io_t.rs:284-399),
  `CKeyHashMap` wraps std `HashMap` with three `axiom fn`s (hashmap_t.rs:129,141,149),
  the endpoint `HashMap` (endpoint_hashmap_t.rs), and FFI glue in lib.rs.
- **Trusted depends on verified.** host_impl_t.rs:24-27 admits it: the trusted
  `impl HostState` needs the `_v` type `HostState` and `abstractify_raw_log_to_ios`
  (host_impl_t.rs:15). So the meaning of the trusted step statement depends on
  the verified marshalling library (`ghost_serialize`). host_protocol_t.rs:27 also
  re-exports `LSHTPacket` from `net_sht_v`.

______________________________________________________________________

## Layer 2 — network and environment model

**There is no global network model.** What exists:

| Piece | `file:line` | Role |
|---|---|---|
| `LPacket`, `LIoOp` (Send/Receive/TimeoutReceive/ReadClock) | environment_t.rs:6-17 | IO event vocabulary |
| `LEnvironment { sent_packets: Set<LPacket>, host_info, next_step }` | environment_t.rs:32-37 | **dead code**: declared, never referenced (grep) |
| `NetEvent = LIoOp<AbstractEndPoint, Seq<u8>>`, `History = Seq<NetEvent>` | io_t.rs:84-86 | per-host raw IO log |
| `NetClient { state: Ghost<State>, history: Ghost<History>, .. }` | io_t.rs:188-194 | the only network state |
| `Packet { dst, src, msg: SingleMessage<Message> }` | network_t.rs:18-22 | typed packet in the protocol |

- **Per-host history only.** `receive` appends `Receive{dst: me, src: sender, msg}`
  (io_t.rs:337-377); `send` appends `Send{..}` on `Ok` (io_t.rs:401-421). The
  protocol sees outgoing packets as a `Set<Packet>` extracted from send IOs
  (host_protocol_t.rs:145-166), so order and multiplicity are dropped at spec level.
- **Trusted about send/receive.** `send` = enqueue in C# and return `true`
  (csharp/Common/IoFramework.cs:1316-1333). Delivery is async, retried up to
  `maxSendTries`, then dropped (:1335-1340). So the network is lossy, and
  reconnect plus resend can duplicate (inference). `src` is the TLS peer's
  public-key hash (IoFramework.cs:821, 920, 1293). Authenticity of `src` is a
  C#/TLS assumption. Receive polls with timeout 0 (net_sht_v.rs:195).
- **No ghost crosses the wire.** No `Tracked`, no tokens anywhere (grep).
  Messages carry data only (message_t.rs:12-36). The one ghost log,
  `received_requests: Ghost<Seq<AppRequest>>` (host_impl_v.rs:210), is per host
  and feeds nothing, because no service spec consumes it.

### The reduction obligation

IronFleet checked `LIoOpOrderingOKForAction` / `LIoOpSeqCompatibleWithReduction`
on the history. The port deletes them (environment_t.rs:49-52) and **enforces the
order in the NetClient type**:

```
Receiving ──receive: Received──▶ Receiving
Receiving ──receive: TimedOut / get_time──▶ Sending     (≤1 time-dependent event)
any ¬Error ──send Ok──▶ Sending                          (no receive after a send)
Sending ──reset()──▶ Receiving                           requires from_trusted_code()
```

- `receive` and `get_time` require `state is Receiving` (io_t.rs:285-291, 338-341).
  `send` moves to `Sending` (io_t.rs:407).
- `next_requires` demands `Receiving` at step start (host_impl_t.rs:120-124).
- Only the trusted main loop may `reset()` (io_t.rs:225-233, main_t.rs:89), because
  `from_trusted_code()` is a **closed** `spec fn` returning `true` (io_t.rs:104).
  Verified code cannot prove it. `sht_main` gets it as a precondition and keeps
  it in the loop invariant (main_t.rs:33, 56). This is a capability pattern.
- `well_typed_events` (host_impl_t.rs:63-68): recvs, then ≤1 clock, then sends.
- The *reduction theorem* (such steps can be treated as atomic in the distributed
  system) is **not** proved here. Only the obligation that would feed it is enforced.

______________________________________________________________________

## Layer 3 — ownership transfer: Shard / Delegate

Each host keeps a **local belief** `delegation_map: AbstractDelegationMap`, a
total `IMap<Key, EndPoint>` (delegation_map_t.rs:20, host_protocol_t.rs:40).
Initially every key maps to `host_ids[0]` (host_protocol_t.rs:541-545,
delegation_map_t.rs:23-26).

| Step | `file:line` | Effect |
|---|---|---|
| `Shard{range, recipient}` received, from **any** src | host_protocol_t.rs:363-379 | rejected if recipient == me, unknown, invalid, range empty, I don't own all of `kr`, or `|extract_range| ≥ 62` (:350-360) |
| `next_shard` | host_protocol_t.rs:317-348 | `send_single_message(Delegate{kr, extract_range(h,kr)})`. If sent: `map[kr] := recipient`, `h := bulk_remove(h,kr)`. If seqno space exhausted: nothing moves |
| `next_delegate` | host_protocol_t.rs:293-314 | if `src ∈ host_ids`: `map[kr] := me`, `h := bulk_update(h, kr, m.h)`. No reply, `sd` unchanged |
| Get/Set | host_protocol_t.rs:202-273 | serve if `map[k] == me`, else `Redirect{k, map[k]}` (possibly stale) |

- Ownership moves as **data in a SingleDelivery message**, not as ghost state.
  Exactly-once processing of a `Delegate` comes only from SingleDelivery:
  `received_packet` is set only when `new_single_message` holds
  (host_protocol_t.rs:126-133).
- `next_delegate` does not check that the receiver believed `src` owned `kr`.
  It trusts any member of `host_ids`.
- Payload bound: `max_hashtable_size() = 62` (host_protocol_t.rs:58-61; exec
  check host_impl_v.rs:1480). This keeps a `Delegate` marshalable.
- Exec: `host_model_next_shard` (host_impl_v.rs:1439-1557: ownership check :1472,
  send :1496, `set` :1507, `bulk_remove` :1517) and `host_model_next_delegate`
  (:1378-1437: `set` :1415, `bulk_update` :1417).

**The ownership invariant** ("each key owned by exactly one host or one in-flight
`Delegate`") is **not stated or proved anywhere in this repo**. It is a
distributed invariant over all hosts' maps plus the packet set, and neither
exists here. `DelegationMap::valid` (delegation_map_v.rs:1037-1047) is local
well-formedness only (range array ↔ ghost map, complete, valid endpoints). The
only protocol-level fact is `wf = delegation_map.is_complete()`
(host_protocol_t.rs:51-53).

______________________________________________________________________

## Layer 4 — SingleDelivery (exactly-once over a lossy network)

Trusted spec `single_delivery_t.rs`, verified impl `CSingleDelivery`
(single_delivery_state_v.rs:303-341, single_delivery_model_v.rs).

| Mechanism | `file:line` |
|---|---|
| `SingleMessage = Message{seqno, dst, m} \| Ack{ack_seqno} \| InvalidMessage` | single_message_t.rs:15-25 |
| state: `receive_state: Map<src, last seqno>` (tombstones), `send_state: Map<dst, AckState{num_packets_acked, un_acked}>` | single_delivery_t.rs:19-65 |
| send: `seqno = acked + |un_acked| + 1`, append to `un_acked`. Refuse past `max_seqno = 2^64-1` | single_delivery_t.rs:163-184, abstract_parameters_t.rs:17 |
| receive: fresh iff `seqno == tombstone[src] + 1`, then tombstone++ | single_delivery_t.rs:74-78, 101-109 |
| ack any `seqno ≤ tombstone[src]` (fresh or duplicate) | single_delivery_t.rs:112-140 |
| cumulative ack: `ack_seqno > acked` truncates the `un_acked` prefix | single_delivery_t.rs:81-98 |
| retransmit = send exactly `un_acked_messages` | host_protocol_t.rs:455-458, single_delivery_t.rs:236-239 |

- Per (src, dst) channel: FIFO, gap-free acceptance, with dedup by tombstone.
  Out-of-order packets are ignored and wait for retransmit.
- One-slot buffer: while `received_packet is Some`, incoming packets are dropped
  (host_protocol_t.rs:136-141). Retransmit makes up for it.
- **Spec weakening:** `okay_to_ignore_packets()` is an opaque `true`
  (host_protocol_t.rs:107-122). Any received packet may be dropped, because the
  marshalling library cannot prove "demarshal failed ⇒ no message serializes to
  these bytes".
- Exec retransmits only when `resend_count` wraps mod 10^8 (host_impl_v.rs:1813-1821),
  so liveness gets little attention. No liveness is proved, and none is claimed
  (host_protocol_t.rs:46-47).
- No crash recovery: tombstones are in memory (README.md:111).

**Proved:** `CSingleDelivery` refines each spec transition: `receive_impl`
(single_delivery_model_v.rs:347-358), `send_single_cmessage` (:398-418),
`retransmit_un_acked_packets` (:535-545). The `CAckState::valid` list invariants
(contiguous seqnos, first = acked+1) are at single_delivery_state_v.rs:91-124.
**Not proved:** any end-to-end exactly-once theorem, i.e. "each sent `Message`
is processed by its destination at most once, in order, and (liveness)
eventually". Per-host at-most-once per (src, seqno) follows by inspection from the
monotone tombstone. Matching a processed message to a sent one needs network and
src authenticity, which is assumed (C#/TLS).

______________________________________________________________________

## Proof engineering facts

- **No VerusSync.** No `tokenized_state_machine!`, no `Tracked` (grep).
  host_protocol_t.rs:22: `// TODO Try translating this into *_state_machine!{} form`.
  The protocol is open `spec fn`s with `exists` witnesses.
- **Line counts** (`wc -l`):

| Group | Lines | Largest files |
|---|---|---|
| trusted spec (`host_protocol`, `single_delivery`, `keys`, `delegation_map`, `message`, …) | 1391 | host_protocol_t 582, keys_t 251, single_delivery_t 242 |
| trusted IO/exec shims (`io_t`, `hashmap_t`, `endpoint_hashmap_t`, `host_impl_t`, `main_t`, `args_t`) | 1090 | io_t 424, hashmap_t 233 |
| `lib.rs` FFI glue (external) | 198 | |
| verified `_v` + `verus_extra` (exec + proof mixed) | 8191 | host_impl_v 1841, marshal_v 1757, delegation_map_v 1741, single_delivery_model_v 628 |
| trusted C# IO (`csharp/Common`) | 1662 | IoFramework.cs 1354 |

- **Marshalling.** A generic `Marshalable` trait (marshal_v.rs:34-87) provides
  `ghost_serialize`, `serialize`/`deserialize` contracts,
  `lemma_serialize_injective` (:80-86), and `lemma_serialization_is_not_a_prefix_of`
  (:66-71). Derive macros: `derive_marshalable_for_struct` (:1205),
  `derive_marshalable_for_enum` (:1385), `marshalable_by_bijection` (:1670), used in
  marshal_ironsht_specific_v.rs:32-316. Injectivity bridges spec parse and exec
  parse (net_sht_v.rs:76-86, 130-167). The send side proves bytes re-parse to the
  sent message (net_sht_v.rs:304-309).
- **Delegation map.** A range-based `StrictlyOrderedMap` of lower bounds `lows`
  plus a ghost total `IMap` view (delegation_map_v.rs:454-476, 1024-1047).
  `set(lo, hi, dst)` (:1110-1117) and `range_consistent_impl` (:1430) back
  `delegate_for_key_range_is_host`.
- **Line-by-line Dafny port.** Almost every function names its `.dfy` source.
  Dafny quirks are kept deliberately: e.g. a garbage `ack` value
  (host_impl_v.rs:759-764, 821) and the `!ok` history weakness (:626-638).

______________________________________________________________________

## One-paragraph summary

verified-ironkv proves one refinement: the exec host loop refines a **trusted
per-host protocol** `host_protocol_t::next`. Each iteration takes exactly one
protocol step on `view()` and appends exactly its IOs to a ghost per-host network
history (host_impl_t.rs:126-152, main_t.rs:54-89). The binding uses an
abstraction function plus per-step ensures, not tokens. The reduction obligation
(receives, then ≤1 clock, then sends) is enforced by a ghost state machine inside
the trusted `NetClient`, which only trusted code can reset via the closed
`from_trusted_code()` capability. Above that there is nothing: no distributed
state, no packet set in use (`LEnvironment` is dead code), no reduction theorem,
no service spec. As a result there is no proof of key-ownership uniqueness and
no end-to-end exactly-once theorem. Shard/Delegate move ownership as plain data
inside SingleDelivery messages (per-pair seqnos, tombstones, cumulative acks),
and the port verifies only that the exec SingleDelivery and DelegationMap match
their trusted local specs. The README states this scope directly (README.md:7-12).

______________________________________________________________________

## Anchored index

- Scope statement: `README.md:7-12`; no crash recovery `README.md:111`
- Trusted main loop: `main_t.rs:29-93` (`from_trusted_code` :33,56; per-step asserts :77-85; `reset` :89); FFI entry `lib.rs:171-196`
- Step contract: `host_impl_t.rs:91-152` (`EventResults` :44-78; `next_ensures` :126-136; `next` :149-152); trusted→verified import `:15, :24-27`
- Exec host: `HostState` `host_impl_v.rs:198-211`; `view` :228-244; `invariants` :270-280; `real_next_impl` :1780-1837; receive path :553-832; process :1627-1718; retransmit :1722-1778; `!ok` spec-bug note :626-638
- Host protocol: `host_protocol_t.rs` — state :38-53; `receive_packet` :124-142; `okay_to_ignore_packets` :107-122; Get/Set :202-290; `next_delegate` :293-314; `next_shard` :317-379; `process_message` :412-432; retransmit :455-473; `Step` :505-512; `init` :536-553; `next` :556-580
- NetClient: `io_t.rs:188-421` (`from_trusted_code` :104; `reset` :225-233; `get_time` :284-297; `receive` :337-377; `send` :401-421)
- Environment (unused): `environment_t.rs:6-52`; `Packet` `network_t.rs:18-22`
- Parse / marshal: `net_sht_v.rs:68-113, 130-243, 276-425`; `Marshalable` `marshal_v.rs:34-87`
- SingleDelivery spec: `single_delivery_t.rs:19-239`; impl `single_delivery_model_v.rs:203-545`, `single_delivery_state_v.rs:91-341`
- Delegation: spec `delegation_map_t.rs:20-58`; impl `delegation_map_v.rs:1024-1117, 1342-1434`
- Trusted axioms: `hashmap_t.rs:129,141,149`; C# transport `csharp/Common/IoFramework.cs:821,920,1273-1340`

______________________________________________________________________

## Lessons for a distributed deterministic runtime (Remora)

*Separate from the IronKV material above. Points marked (inference) are my
reasoning, not read from code.*

1. **Nothing to borrow for the conservation proof.** IronKV-Verus stops at the per-host step. The analogue of our "one live permit per object" lives only in IronFleet's Dafny. A VerusSync `RemoraDist` already goes beyond what this repo proves: in-process, linearity of `Tracked<Permit>` *is* the conservation argument, where IronFleet needs an invariant over host states ∪ packet set (inference).
2. **Reuse: the NetClient pattern** (io_t.rs:104, 188-421). It combines a ghost history, a `Receiving/Sending` ghost state, and a closed `from_trusted_code()` capability so only the trusted loop can reset. This gives a cheap, auditable receive-before-send discipline for a proxy's TCP loop.
3. **Reuse: SingleDelivery** (single_delivery_t.rs plus its verified impl). With per-pair seqnos, tombstones, cumulative acks, and retransmit of `un_acked`, our "trusted exactly-once wire" could shrink to a trusted *lossy, authenticated* wire plus verified dedup. IronKV gives only the local refinement; the end-to-end at-most-once lemma would be ours.
4. **Reuse: `Marshalable`** with `lemma_serialize_injective` (marshal_v.rs:80). We need parse(bytes) = sent `Reply`. Unlike IronKV, keep the parse in a `_t`-visible place (see 7).
5. **Key difference: ghost across the wire.** IronKV moves ownership as data (`Delegate{range,h}`) and would recover uniqueness from a global invariant. We move a token. Across processes the trusted wire must *mint* a `Tracked<Permit>` on `recv_reply`. That axiom is sound only if each permit-carrying message is accepted at most once, so it assumes what SingleDelivery would otherwise prove. Make it a ghost in-flight map in `RemoraDist` keyed by (src, dst, seqno): `send_reply` inserts, `recv_reply` removes. The trusted part then reduces to "these bytes were sent with this seqno" (inference).
6. **Risk: duplicates after restart.** Tombstones are in memory with no crash recovery (README.md:111). A restarted proxy would re-accept a retransmitted `Reply` and mint a second permit. This needs persistent tombstones or epoch-tagged seqnos before we claim exactly-once (inference).
7. **Risk: copied spec weakenings.** `okay_to_ignore_packets() == true` (host_protocol_t.rs:113-141) lets any packet be dropped. For permits, a drop must leave the permit *in flight*, never destroyed. The `!ok` history hole (host_impl_v.rs:626-638) leaves a failed mid-batch send untracked, so we must decide where a permit goes when its send fails. IronKV's trusted step spec also depends on `_v` code (host_impl_t.rs:24-27); keep `RemoraDist` and the wire spec in `_t` only.
8. **Risk: sender authenticity.** `src` is trusted from C# TLS (IoFramework.cs:1293), and `next_delegate` accepts any `host_ids` member (host_protocol_t.rs:299). `recv_reply` must require that the in-flight entry's (src, o, v) matches, not just that src is a known proxy.
9. **Threading mismatch.** IronKV's reduction assumes a single-threaded host event loop. deterv proxies are multi-threaded, so a cross-proxy `send_reply` must be one atomic VerusSync transition that consumes the local permit. IronKV's per-step history argument does not cover that (inference).
