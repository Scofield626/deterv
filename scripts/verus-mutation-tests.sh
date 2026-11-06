#!/usr/bin/env bash
# Check that invalid source changes fail at the intended proof obligation.
set -euo pipefail
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

mutation_dir="$(mktemp -d)"
trap 'wait; rm -rf "$mutation_dir"' EXIT
baseline="$mutation_dir/baseline"
mkdir -p "$baseline"
cd "$ROOT/tests/mutations"

# Each patch starts with `# expect: <file>: <message>`, the error Verus must report in that file.
# A trait's postcondition fails at the trait, so `# verify: <file>` then names the failing function's file.
expect_rejection() {
    local crate_root="$1" patch_file="$2" case_dir="$3" output="$3.out" file message module scope
    local name="${patch_file%.patch}"
    read -r _ _ file message <"$patch_file"
    # Verify only the failing function's module; other modules cannot change whether it is reported.
    module="$(sed -n 's/^# verify: //p' "$patch_file")"
    module="${module:-${file%:}}"
    [[ "$module" != "$crate_root" ]] || module=""
    module="${module%.rs}"
    module="${module%/mod}"
    scope=(--verify-module "${module//\//::}")
    [[ -n "$module" ]] || scope=(--verify-root)
    if ! patch --batch --forward --fuzz=0 -p1 -d "$case_dir" <"$patch_file" >"$output" 2>&1; then
        echo "error: $name patch no longer applies" >&2
        cat "$output" >&2
        exit 1
    fi
    if run_verus --crate-type lib "$case_dir/$crate_root" "${scope[@]}" >"$output" 2>&1; then
        echo "error: $name unexpectedly verified" >&2
        cat "$output" >&2
        exit 1
    fi
    if ! grep -A1 -F "$message" "$output" | grep -Fq -- "--> $case_dir/$file"; then
        echo "error: $name did not report $file $message" >&2
        cat "$output" >&2
        exit 1
    fi
    echo "$name: rejected at $file $message"
}

# Snapshot the baseline per patch, since later stages extend it while earlier cases still run.
expect_rejections() {
    local crate_root="$1" patch_file case_dir
    shift
    for patch_file in "$@"; do
        case_dir="$mutation_dir/cases/${patch_file%.patch}"
        mkdir -p "$case_dir"
        cp -R "$baseline/." "$case_dir"
        spawn expect_rejection "$crate_root" "$patch_file" "$case_dir"
    done
}

# Verify a copy of the baseline alongside its cases; the suite fails if it does not verify.
verify_baseline() {
    local dir
    dir="$(mktemp -d -p "$mutation_dir" baseline.XXX)"
    cp -R "$baseline/." "$dir"
    spawn run_verus --crate-type lib "$dir/$1"
}

# A witness must describe this application, before its input permits advance.
cp -R "$ROOT/framework" "$ROOT/shared" "$baseline/"
printf 'pub mod framework;\n' >"$baseline/probe.rs"
verify_baseline probe.rs
expect_rejections probe.rs {application,task_refinement}/*.patch

# Task contracts must reject incorrect outputs, substituted application, and missing branch reads.
mkdir -p "$baseline/tests/verus"
cp "$ROOT/tests/verus/task_semantics.rs" "$baseline/tests/verus/"
verify_baseline tests/verus/task_semantics.rs
expect_rejections tests/verus/task_semantics.rs task/*.patch

# Verify both runtimes before changing their storage or scheduling operations.
cp -R "$ROOT/verified_rt" "$ROOT/verified_optimistic_rt" "$baseline/"
printf 'pub mod framework; pub mod verified_rt; pub mod verified_optimistic_rt;\n' >"$baseline/probe.rs"
verify_baseline probe.rs
expect_rejections probe.rs {signal,allocation,cells,registration,optimistic,liveness}/*.patch

# The read-set property must reject a predicate that ignores written objects or earlier reads.
cp "$ROOT/tests/verus/optimistic_read_set.rs" "$baseline/tests/verus/"
verify_baseline tests/verus/optimistic_read_set.rs
expect_rejections tests/verus/optimistic_read_set.rs validation/*.patch

# The helper applies writes, but its contract guarantees only version advancement.
# Verify the helper before checking that callers require its application guarantees.
patch --batch --forward --fuzz=0 -p1 -d "$baseline" <controls/version_only_commit.patch
verify_baseline probe.rs
expect_rejections probe.rs caller/*.patch

# Workers cannot construct completion without passing the application check,
# and cannot prove their stored values without the read check or the storage claim.
expect_rejections probe.rs completion/*.patch
wait_jobs
