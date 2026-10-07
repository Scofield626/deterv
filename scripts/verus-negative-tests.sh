#!/usr/bin/env bash
# Positive controls must verify; unsound callers must fail at their precondition.
set -euo pipefail
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

output="$(mktemp)"
trap 'rm -f "$output"' EXIT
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

# The real worker path must preserve task semantics through application and join.
for case in reject_task_output reject_external_input reject_task_model \
    reject_task_precondition reject_applied_value; do
    if run_verus --crate-type bin tests/verified_runtime/suite.rs \
        --cfg "$case" >"$output" 2>&1; then
        echo "error: $case unexpectedly verified" >&2
        exit 1
    fi
    grep -Eq 'postcondition not satisfied|precondition not satisfied|assertion failed' "$output" || {
        cat "$output"; exit 1;
    }
    echo "$case: rejected"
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

if run_verus --crate-type lib tests/verus/access_contract.rs --cfg reject_snapshot_handoff >"$output" 2>&1; then
    echo "error: snapshot outlived its permits" >&2
    exit 1
fi
grep -q 'cannot move out of .* because it is borrowed' "$output" || { cat "$output"; exit 1; }
echo "snapshot handoff: rejected by permit borrowing"

if run_verus --crate-type lib tests/verus/completion.rs --cfg reject_missing_completion >"$output" 2>&1; then
    echo "error: missing completion unexpectedly verified" >&2
    exit 1
fi
grep -q 'precondition not satisfied' "$output" || { cat "$output"; exit 1; }
echo "missing completion: rejected"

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
