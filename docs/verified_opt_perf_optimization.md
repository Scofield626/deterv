# Verified optimistic runtime under contention

The verified optimistic runtime (OPT) trails Block-STM under contention.
This note tests whether a hot-object set closes that gap, and records what helped instead.

## Mental model

OPT speculates every transaction in parallel against the epoch-start state.
It then validates and commits in input order, rerunning each stale transaction one at a time.
Skipping a doomed speculation saves about t/P of wall-clock time with P workers, but the transaction still costs a full t in the sequential phase.
Under contention the sequential phase dominates, so a hot set has little to save.
Sequential reruns grow with conflicts inside an epoch, and those grow with epoch size, so small epochs keep most work parallel.

## Variants

- **OPT now**: each rerun is a pool round-trip that wakes a worker, then the coordinator.
- **Inline reruns**: the coordinator runs each rerun itself.
- **Hot set**: inline reruns, and transactions touching a key written more than twice in the previous epoch skip speculation.
- **Oracle**: inline reruns, and exactly the transactions that would fail validation skip speculation; no predictor can do better.
- **Block-STM**: the unverified runtime in `unverified_rt/block_stm`.

A deferred transaction runs only at commit, against the committed prefix, so the correctness proof does not depend on the hint.
These runs used an experimental build with inline reruns, the deferral hint, and a YCSB benchmark; that code is not part of this note.

## Setup

YCSB with 1M keys and 4 distinct Zipfian keys per transaction.
Each key is rewritten with probability 0.5, using a value derived from every earlier read, so the final store depends on the serialization order.
16 workers on a 24-core machine, 200k transactions, 10 µs of calibrated work per transaction, all transactions available at once.
Each cell is the median of 3 rounds in transactions per second.
Every run checks the final store against a sequential reference.

## Results

Epoch and block size 1000:

| skew | OPT now | Inline reruns | Hot set | Oracle | Block-STM |
|---|---|---|---|---|---|
| uniform | 780k | 801k | 721k | 690k | 440k |
| zipf-0.6 | 494k | 616k | 531k | 553k | 426k |
| zipf-0.8 | 133k | 223k | 205k | 227k | 423k |
| zipf-0.9 | 78k | 138k | 134k | 146k | 372k |
| zipf-0.99 | 58k | 106k | 107k | 113k | 277k |

OPT at epoch size 50, against Block-STM at block size 1000:

| skew | OPT now | Inline reruns | Hot set | Oracle | Block-STM @1000 |
|---|---|---|---|---|---|
| uniform | 631k | 632k | 588k | 571k | 440k |
| zipf-0.6 | 613k | 620k | 571k | 556k | 426k |
| zipf-0.8 | 351k | 447k | 410k | 421k | 423k |
| zipf-0.9 | 171k | 262k | 231k | 262k | 372k |
| zipf-0.99 | 96k | 162k | 146k | 168k | 277k |

The hot-set and oracle columns include computing the deferral flags before each epoch, which costs 7–14% at low skew.
Block-STM at block size 1000 waits for 20 times more transactions per batch, so a latency comparison would favor OPT more.

## Takeaways

- The hot set does not pay off: −8% to +1% at zipf-0.8 and above with epoch size 1000, and −7% to −12% at 50. Even the oracle gains at most 7%.
- Inline reruns give +68–81% at zipf-0.8 and above with epoch size 1000, and +27–69% at 50.
- OPT does best with small epochs, Block-STM with large blocks. At those sizes, OPT leads up to zipf-0.8 and trails by 1.4× at zipf-0.9 and 1.7× at zipf-0.99.
- The remaining gap is structural: Block-STM reruns conflicting transactions in parallel and overlaps each hot key's chain with other work.
- A rerun-rate signal is more useful for choosing the epoch size than for skipping speculation, and that controller sits outside the verified code.
