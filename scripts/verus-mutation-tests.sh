#!/usr/bin/env bash
# Check that invalid source changes fail at the intended proof obligation.
set -euo pipefail
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

mutation_dir="$(mktemp -d)"
trap 'rm -rf "$mutation_dir"' EXIT
baseline="$mutation_dir/baseline"
mkdir -p "$baseline"
cd "$ROOT/tests/mutations"

# Each patch starts with `# expect: <file>: <message>`, the error Verus must report in that file.
expect_rejections() {
    local crate_root="$1"
    shift
    local patch_file name file message
    local case_dir="$mutation_dir/case"
    local output="$mutation_dir/output"

    for patch_file in "$@"; do
        name="${patch_file%.patch}"
        read -r _ _ file message <"$patch_file"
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
        if ! grep -A1 -F "$message" "$output" | grep -Fq -- "--> $case_dir/$file"; then
            echo "error: $name did not report $file $message" >&2
            cat "$output" >&2
            exit 1
        fi
        echo "$name: rejected at $file $message"
    done
}

# A witness must describe this application, before its input permits advance.
cp -R "$ROOT/framework" "$ROOT/shared" "$baseline/"
printf 'pub mod framework;\n' >"$baseline/probe.rs"
run_verus --crate-type lib "$baseline/probe.rs"
expect_rejections probe.rs application/*.patch

# Verify both runtimes before changing their storage or scheduling operations.
cp -R "$ROOT/verified_rt" "$ROOT/verified_optimistic_rt" "$baseline/"
printf 'pub mod framework; pub mod verified_rt; pub mod verified_optimistic_rt;\n' >"$baseline/probe.rs"
run_verus --crate-type lib "$baseline/probe.rs"
expect_rejections probe.rs {signal,allocation,cells,registration,optimistic}/*.patch

# The read-version property must reject a predicate that ignores observed versions.
mkdir -p "$baseline/tests/verus"
cp "$ROOT/tests/verus/optimistic_read_versions.rs" "$baseline/tests/verus/"
run_verus --crate-type lib "$baseline/tests/verus/optimistic_read_versions.rs"
expect_rejections tests/verus/optimistic_read_versions.rs validation/*.patch

# A copy task's specified result and writes must reach the epoch output.
mkdir -p "$baseline/tests/verified_runtime"
cp "$ROOT/tests/verified_runtime/copy_task.rs" "$baseline/tests/verified_runtime/"
printf '#[path = "tests/verified_runtime/copy_task.rs"] mod copy_task;\n' >>"$baseline/probe.rs"
run_verus --crate-type lib "$baseline/probe.rs"
expect_rejections probe.rs task/*.patch

# The helper applies writes, but its contract guarantees only version advancement.
# Verify the helper before checking that callers require its application guarantees.
patch --batch --forward --fuzz=0 -p1 -d "$baseline" <controls/version_only_commit.patch
run_verus --crate-type lib "$baseline/probe.rs"
expect_rejections probe.rs caller/*.patch

# Workers cannot construct completion without passing the application check.
expect_rejections probe.rs completion/*.patch
