#!/usr/bin/env bash
# Positive controls must verify; unsound callers must fail at their precondition.
set -euo pipefail
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

output="$(mktemp)"
trap 'rm -f "$output"' EXIT
run_verus --crate-type lib tests/verus/block_stm_reads.rs
for case in reject_blockstm_future_writer reject_blockstm_wrong_value \
    reject_blockstm_wrong_incarnation reject_blockstm_skip_estimate reject_blockstm_absence_origin; do
    if run_verus --crate-type lib tests/verus/block_stm_reads.rs \
        --cfg "$case" >"$output" 2>&1; then
        echo "error: $case unexpectedly verified" >&2
        exit 1
    fi
    grep -q 'assertion failed' "$output" || { cat "$output"; exit 1; }
    echo "$case: rejected"
done

run_verus --crate-type lib tests/verus/block_stm_versions.rs
for case in reject_blockstm_estimate_value reject_blockstm_same_incarnation \
    reject_blockstm_retained_estimate reject_blockstm_removed_writer \
    reject_blockstm_incarnation_regression reject_blockstm_missing_entry; do
    if run_verus --crate-type lib tests/verus/block_stm_versions.rs \
        --cfg "$case" >"$output" 2>&1; then
        echo "error: $case unexpectedly verified" >&2
        exit 1
    fi
    grep -Eq 'assertion failed|precondition not satisfied' "$output" || { cat "$output"; exit 1; }
    echo "$case: rejected"
done

run_verus --crate-type lib tests/verus/block_stm_captured_reads.rs
for case in reject_blockstm_recaptured_value reject_blockstm_recaptured_origin \
    reject_blockstm_cached_dependency reject_blockstm_omitted_absence reject_blockstm_retry_absence; do
    if run_verus --crate-type lib tests/verus/block_stm_captured_reads.rs \
        --cfg "$case" >"$output" 2>&1; then
        echo "error: $case unexpectedly verified" >&2
        exit 1
    fi
    grep -q 'assertion failed' "$output" || { cat "$output"; exit 1; }
    echo "$case: rejected"
done

run_verus --crate-type lib tests/verus/block_stm_write_batch.rs
for case in reject_blockstm_first_write reject_blockstm_keep_obsolete \
    reject_blockstm_duplicate_added reject_blockstm_missing_new_key reject_blockstm_missing_tombstone; do
    if run_verus --crate-type lib tests/verus/block_stm_write_batch.rs \
        --cfg "$case" >"$output" 2>&1; then
        echo "error: $case unexpectedly verified" >&2
        exit 1
    fi
    grep -q 'assertion failed' "$output" || { cat "$output"; exit 1; }
    echo "$case: rejected"
done

run_verus --crate-type lib tests/verus/pool_preconditions.rs
for case in reject_submit reject_detached; do
    if run_verus --crate-type lib tests/verus/pool_preconditions.rs \
        --cfg "$case" >"$output" 2>&1; then
        echo "error: $case unexpectedly verified" >&2
        exit 1
    fi
    if ! grep -q 'precondition not satisfied' "$output"; then
        cat "$output" >&2
        exit 1
    fi
    echo "$case: rejected at the submission precondition"
done

if run_verus --crate-type lib tests/verus/pool_preconditions.rs --cfg reject_join_result >"$output" 2>&1; then
    echo "error: wrong join result unexpectedly verified" >&2
    exit 1
fi
grep -q 'assertion failed' "$output" || { cat "$output"; exit 1; }
echo "wrong join result: rejected"

run_verus --crate-type lib tests/verus/vdc_ownership.rs
for case in reject_contradiction reject_unproven_controller_match reject_double_close \
    reject_closed_allocation reject_double_harvest reject_unowned_cleanup \
    reject_repeated_first_access; do
    if run_verus --crate-type lib tests/verus/vdc_ownership.rs \
        --cfg "$case" >"$output" 2>&1; then
        echo "error: $case unexpectedly verified" >&2
        exit 1
    fi
    grep -Eq 'assertion failed|precondition not satisfied' "$output" || { cat "$output"; exit 1; }
    echo "$case: rejected"
done

run_verus --crate-type lib tests/verus/access_contract.rs
if run_verus --crate-type lib tests/verus/access_contract.rs --cfg reject_unpermitted_write >"$output" 2>&1; then
    echo "error: unpermitted write unexpectedly verified" >&2
    exit 1
fi
grep -q 'precondition not satisfied' "$output" || { cat "$output"; exit 1; }
echo "unpermitted write: rejected"

for case in reject_missing_completion reject_foreign_terminal reject_wrong_terminal_version; do
    if run_verus --crate-type lib tests/verus/completion.rs \
        --cfg "$case" >"$output" 2>&1; then
        echo "error: $case unexpectedly verified" >&2
        exit 1
    fi
    grep -q 'precondition not satisfied' "$output" || { cat "$output"; exit 1; }
    echo "$case: rejected at the completion precondition"
done

run_verus --crate-type lib tests/verus/predecessor.rs
for case in reject_stale_predecessor reject_stale_version; do
    if run_verus --crate-type lib tests/verus/predecessor.rs \
        --cfg "$case" >"$output" 2>&1; then
        echo "error: $case unexpectedly verified" >&2
        exit 1
    fi
    grep -q 'assertion failed' "$output" || { cat "$output"; exit 1; }
    echo "$case: rejected"
done

run_verus --crate-type lib tests/verus/gsm.rs
for case in reject_foreign_authority reject_version_jump reject_reused_permit reject_overflow; do
    if run_verus --crate-type lib tests/verus/gsm.rs \
        --cfg "$case" >"$output" 2>&1; then
        echo "error: $case unexpectedly verified" >&2
        exit 1
    fi
    grep -Eq 'precondition not satisfied|assertion failed|use of moved value' "$output" || {
        cat "$output"; exit 1;
    }
    echo "$case: rejected"
done

run_verus --crate-type lib tests/verus/async_contract.rs
for case in reject_async_token_identity reject_async_token_reuse reject_async_precondition \
    reject_initial_reuse reject_initial_version; do
    if run_verus --crate-type lib tests/verus/async_contract.rs \
        --cfg "$case" >"$output" 2>&1; then
        echo "error: $case unexpectedly verified" >&2
        exit 1
    fi
    grep -Eq 'assertion failed|precondition not satisfied|use of moved value' "$output" || {
        cat "$output"; exit 1;
    }
    echo "$case: rejected"
done

run_verus --crate-type lib tests/verus/application.rs
for case in reject_foreign_store reject_wrong_empty_task reject_reordered_writes reject_reused_application; do
    if run_verus --crate-type lib tests/verus/application.rs \
        --cfg "$case" >"$output" 2>&1; then
        echo "error: $case unexpectedly verified" >&2
        exit 1
    fi
    grep -Eq 'precondition not satisfied|use of moved value' "$output" || { cat "$output"; exit 1; }
    echo "$case: rejected at application release"
done

run_verus --crate-type lib tests/verus/optimistic_contract.rs
if run_verus --crate-type lib tests/verus/optimistic_contract.rs \
    --cfg reject_optimistic_precondition >"$output" 2>&1; then
    echo "error: optimistic callback precondition unexpectedly verified" >&2
    exit 1
fi
grep -q 'precondition not satisfied' "$output" || { cat "$output"; exit 1; }
echo "optimistic callback precondition: rejected"

run_verus --crate-type lib tests/verus/optimistic_phase.rs
for case in reject_commit_during_read reject_relabel_read; do
    if run_verus --crate-type lib tests/verus/optimistic_phase.rs --cfg "$case" >"$output" 2>&1; then
        echo "error: $case unexpectedly verified" >&2
        exit 1
    fi
    grep -Eq 'assertion failed|precondition not satisfied' "$output" || { cat "$output"; exit 1; }
    echo "$case: rejected"
done
