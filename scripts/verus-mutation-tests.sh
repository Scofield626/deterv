#!/usr/bin/env bash
# Check that invalid source changes fail at the intended proof obligation.
set -euo pipefail
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

mutation_dir="$(mktemp -d)"
trap 'rm -rf "$mutation_dir"' EXIT
baseline="$mutation_dir/baseline"
mkdir -p "$baseline"
cd "$ROOT/tests/mutations"

expect_rejections() {
    local expected="$1"
    local crate_root="$2"
    shift 2
    local patch_file name
    local case_dir="$mutation_dir/case"
    local output="$mutation_dir/output"

    for patch_file in "$@"; do
        name="${patch_file%.patch}"
        rm -rf "$case_dir"
        cp -R "$baseline" "$case_dir"
        if ! patch --batch --forward --fuzz=0 -p1 -d "$case_dir" <"$patch_file" >"$output" 2>&1; then
            echo "error: $name patch no longer applies" >&2
            cat "$output" >&2
            exit 1
        fi
        if run_verus --crate-type lib "$case_dir/$crate_root" >"$output" 2>&1; then
            echo "error: $name unexpectedly verified" >&2
            cat "$output" >&2
            exit 1
        fi
        if ! grep -Eq "$expected" "$output"; then
            echo "error: $name failed without the expected diagnostic: $expected" >&2
            cat "$output" >&2
            exit 1
        fi
        echo "$name: rejected ($expected)"
    done
}

postcondition='postcondition not satisfied'
precondition='precondition not satisfied'
assertion='assertion failed'

# A witness must describe this application, before its input permits advance.
cp -R "$ROOT/framework" "$ROOT/shared" "$baseline/"
printf 'pub mod framework;\n' >"$baseline/probe.rs"
run_verus --crate-type lib "$baseline/probe.rs"
expect_rejections "$postcondition" probe.rs application/*.patch

# Verify both runtimes before changing their storage or scheduling operations.
cp -R "$ROOT/verified_rt" "$ROOT/verified_optimistic_rt" "$baseline/"
printf 'pub mod framework; pub mod verified_rt; pub mod verified_optimistic_rt;\n' >"$baseline/probe.rs"
run_verus --crate-type lib "$baseline/probe.rs"

expect_rejections "$postcondition|$assertion" probe.rs storage/*.patch
expect_rejections "invariant|$assertion" probe.rs signal/*.patch
expect_rejections "$postcondition" probe.rs allocation/*.patch
expect_rejections "$postcondition|$precondition|$assertion" probe.rs cells/*.patch
expect_rejections "$postcondition|$precondition|$assertion" probe.rs registration/*.patch
expect_rejections "$postcondition|$precondition|$assertion|invariant not satisfied" probe.rs optimistic/*.patch

# The read-version property must reject a predicate that ignores observed versions.
mkdir -p "$baseline/tests/verus"
cp "$ROOT/tests/verus/optimistic_read_versions.rs" "$baseline/tests/verus/"
run_verus --crate-type lib "$baseline/tests/verus/optimistic_read_versions.rs"
expect_rejections "$assertion" tests/verus/optimistic_read_versions.rs validation/*.patch

# The helper applies writes, but its contract guarantees only version advancement.
# Verify the helper before checking that callers require its application guarantees.
patch --batch --forward --fuzz=0 -p1 -d "$baseline" <controls/version_only_commit.patch
run_verus --crate-type lib "$baseline/probe.rs"
expect_rejections "$precondition" probe.rs caller/*.patch

# Workers cannot construct completion without passing the application check.
expect_rejections 'constructor for an opaque datatype|are private' probe.rs completion/*.patch
