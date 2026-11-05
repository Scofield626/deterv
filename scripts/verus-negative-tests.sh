#!/usr/bin/env bash
# Positive controls must verify; unsound callers must fail with the expected error.
set -euo pipefail
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

logs="$(mktemp -d)"
trap 'rm -rf "$logs"' EXIT
prepare_verus_deps

# check FILE [CFG PATTERN]: without CFG, FILE must verify; with it, Verus must report PATTERN.
check() {
    local log="$logs/$1.${2:-control}"
    if [[ -z "$2" ]]; then
        run_verus --crate-type lib "tests/verus/$1.rs" >"$log" 2>&1 || { cat "$log" >&2; return 1; }
    elif run_verus --crate-type lib "tests/verus/$1.rs" --cfg "$2" >"$log" 2>&1; then
        echo "error: $1 $2 unexpectedly verified" >&2
        return 1
    else
        grep -Eq "$3" "$log" || { cat "$log" >&2; return 1; }
        echo "$1 $2: rejected"
    fi
}

pre='precondition not satisfied'
assert='assertion failed'
moved='use of moved value'
while read -r file cfg pattern; do
    spawn check "$file" "$cfg" "$pattern"
done <<EOF
pool_preconditions
pool_preconditions reject_submit $pre
pool_preconditions reject_detached $pre
pool_preconditions reject_join_result $assert
vdc_ownership
vdc_ownership reject_contradiction $assert|$pre
vdc_ownership reject_double_close $assert|$pre
vdc_ownership reject_closed_allocation $assert|$pre
vdc_ownership reject_double_terminal_claim $assert|$pre
vdc_ownership reject_repeated_first_access $assert|$pre
access_contract
access_contract reject_unpermitted_write $pre
completion
completion reject_missing_completion $pre
completion reject_foreign_terminal $pre
completion reject_wrong_terminal_version $pre
completion reject_join_before_producer $pre
completion reject_record_before_producer $pre
completion reject_pessimistic_pool_success $pre
completion reject_run_handle_coverage $pre
completion reject_run_terminal_coverage $pre
predecessor
predecessor reject_stale_predecessor $assert
predecessor reject_stale_version $assert
gsm
gsm reject_foreign_authority $pre|$assert|$moved
gsm reject_version_jump $pre|$assert|$moved
gsm reject_reused_permit $pre|$assert|$moved
gsm reject_overflow $pre|$assert|$moved
async_contract
async_contract reject_async_token_identity $assert|$pre|$moved
async_contract reject_async_token_reuse $assert|$pre|$moved
async_contract reject_async_precondition $assert|$pre|$moved
async_contract reject_initial_reuse $assert|$pre|$moved
async_contract reject_initial_version $assert|$pre|$moved
application
application reject_foreign_store $pre|$moved
application reject_wrong_empty_task $pre|$moved
application reject_reordered_writes $pre|$moved
application reject_reused_application $pre|$moved
optimistic_contract
optimistic_contract reject_optimistic_precondition $pre
optimistic_contract reject_uncleared_epoch_local_committed $pre
optimistic_contract reject_optimistic_pool_success $pre
optimistic_contract reject_optimistic_callback_success $pre
optimistic_read_set
EOF
wait_jobs
