#!/usr/bin/env bash
# Positive controls must verify; unsound callers must fail with the expected error.
set -euo pipefail
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

prepare_verus_deps

# check FILE [CFG PATTERN]: without CFG, FILE must verify; with it, its root module must fail with PATTERN.
check() {
    local out
    if out="$(run_verus --crate-type lib "tests/verus/$1.rs" ${2:+--cfg "$2" --verify-root} 2>&1)"; then
        [[ -z "$2" ]] && return
        echo "error: $1 $2 unexpectedly verified" >&2
    elif [[ -z "$2" ]]; then
        echo "error: $1 failed to verify" >&2
    elif grep -Eq "$3" <<<"$out"; then
        echo "$1 $2: rejected"
        return
    else
        echo "error: $1 $2 did not report $3" >&2
    fi
    echo "$out" >&2
    return 1
}

pre='precondition not satisfied'
assert='assertion failed'
post='postcondition not satisfied'
while read -r file cfg pattern; do
    spawn check "$file" "$cfg" "$pattern"
done <<EOF
pool_preconditions
pool_preconditions reject_submit $pre
pool_preconditions reject_detached $pre
completion
completion reject_detached_finish $pre
predecessor
task_semantics
task_semantics reject_wrong_body_task $post
task_semantics reject_foreign_store $assert
optimistic_contract
versioned_dependency
versioned_dependency reject_unheld_read holds\(self.id\(\), \(\*obj, permit.version\(\)\), permit.auth_id\)
versioned_dependency reject_release_before_update holds\(store.id\(\), self.slot\(\), self.auth_id\(\)\)
versioned_dependency reject_relay_across_stores b.can_release\(store, cap\)
versioned_dependency reject_relabeled_permit authority.constant\(\) == \(obj, permit.auth_id\)
genesis
genesis reject_relabeled_read holds\(self.id\(\), \(\*obj, permit.version\(\)\), permit.auth_id\)
genesis reject_later_authority holds\(self.id\(\), \(\*obj, permit.version\(\)\), permit.auth_id\)
genesis reject_chained_genesis holds_initial\(self.id\(\)\)
genesis reject_stale_read holds\(self.id\(\), \(\*obj, permit.version\(\)\), permit.auth_id\)
genesis reject_stale_value $assert
genesis reject_contradiction $assert
proxy
proxy reject_missing_initial_permit has_initial_permits\(spec.view\(\), initial@, old\(self\).auth_ids\(\)\)
proxy reject_unknown_object old\(self\).auth_ids\(\).contains_key\(request.obj\)
proxy reject_other_value carries\(old\(self\).store_view\(\), old\(self\).auth_ids\(\), message\)
proxy reject_instance_without_genesis setup_ok\(\*store, requests@, links@, authorities@, auth_ids@\)
EOF
wait_jobs
