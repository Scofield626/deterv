# Mutation tests

Run `scripts/verus-mutation-tests.sh` from the repository root. The runner verifies the baseline and applies each patch to a fresh copy. A rejection must match the expected file, diagnostic and optional clause. For a patch with a `# control` configuration, the same code must first verify with the fault switched off.

## Production bug analogues

The patches model root causes in this runtime. The extra write set and cache exist only in the patched copies.

| Case | Mutant | What rejects it |
| --- | --- | --- |
| Polygon #2290 | [Value-only validation](opt/value_only_validation.patch) accepts an overwrite if the buffered value equals the epoch-start value. | The validation loop must establish `reads_unwritten` for the checked prefix. |
| Erigon | [Incomplete write set](opt/incomplete_write_set.patch) applies every write to the buffer but records only the first key of each transaction for validation. | The write loop must keep the added key set equal to the buffer's domain. |
| Polygon #2270 | [Mixed reads](opt/mixed_read_cache.patch) cache a key's presence at epoch start with its payload from the commit buffer for a later retry. | The added `fill_cache` postcondition requires that the cached entry agree with the current state. |
| Aptos | [Speculative write](opt/speculative_write.patch) tries to publish a buffered write before validation. | Rust denies mutable access through the worker's shared `Arc`. |
| Sui | [Undeclared reads](pes/undeclared_reads.patch) skips the check that the task's reads stay within its declared access set. | The task cannot establish that its declared inputs determine its output. |
| Solana | [Wrong release order](pes/wrong_release_order.patch) visits cells in the opposite order to the permits. | The publication capability must belong to the destination cell. |

## One epoch that distinguishes the three optimistic faults

[`equal_overwrite_and_new_key`](../verified/opt.rs) starts with `x = 7` and no `y`. The first transaction writes `x = 7` and then `y = 9`. Two transactions each read `y`, then a fourth reads `x`. All three readers normally retry.

| Variant | Reads of `y` | Read of `x` | Attempts in log order |
| --- | --- | --- | --- |
| Baseline and controls | 9, 9 | 7 | 1, 2, 2, 2 |
| Value-only validation | 9, 9 | 7 | 1, 2, 2, 1 |
| Incomplete write set | absent, absent | 7 | 1, 1, 1, 2 |
| Mixed reads | 9, absent | 7 | 1, 2, 2, 2 |

The equal overwrite preserves all values. It satisfies the value-based history condition `traced_task_ok` while violating the stronger retry policy of `validate_reads`. The other two mutants return stale values even though the buffer contains both writes. The cache test has no intervening write between the two readers.
