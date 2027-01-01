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
# Optional `# clause: <text>` identifies the specific obligation in the diagnostic.
# Optional `# control: <cfg>` enables the correct version of an added mechanism.
expect_rejection() {
    local crate_root="$1" patch_file="$2" case_dir="$3" output="$3.out" file message module scope
    local name="${patch_file%.patch}" control clause
    read -r _ _ file message <"$patch_file"
    control="$(sed -n 's/^# control: //p' "$patch_file")"
    clause="$(sed -n 's/^# clause: //p' "$patch_file")"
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
    if [[ -n "$control" ]]; then
        if ! run_verus --crate-type lib "$case_dir/$crate_root" --cfg "$control" >"$output" 2>&1; then
            echo "error: $name control $control failed" >&2
            cat "$output" >&2
            exit 1
        fi
        echo "$name: control $control verified"
    fi
    if run_verus --crate-type lib "$case_dir/$crate_root" "${scope[@]}" >"$output" 2>&1; then
        echo "error: $name unexpectedly verified" >&2
        cat "$output" >&2
        exit 1
    fi
    # Match within one diagnostic, so an unrelated failure cannot supply the clause.
    if ! awk -v RS='' -v msg="$message" -v path="--> $case_dir/$file" -v clause="$clause" '
        index($0, msg) && index($0, path) && (clause == "" || index($0, clause)) { found = 1 }
        END { exit !found }
    ' "$output"; then
        echo "error: $name did not report $file $message ${clause}" >&2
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
expect_rejections probe.rs framework/*.patch

# Verify both runtimes before changing their storage or scheduling operations.
cp -R "$ROOT/verify.rs" "$ROOT/theorems.rs" "$ROOT/verified" "$baseline/"
verify_baseline verify.rs
expect_rejections verify.rs {pes,opt}/*.patch

wait_jobs
