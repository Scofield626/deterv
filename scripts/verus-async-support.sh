#!/usr/bin/env bash
# Keep the async workarounds tied to reproducible limitations of the pinned release.
set -euo pipefail
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

output="$(mktemp)"
trap 'rm -f "$output"' EXIT
run_verus --crate-type lib tests/verus/async_support.rs
for probe in probe_async_block probe_async_parameter probe_future_send; do
    case "$probe" in
        probe_async_block) expected='generator types' ;;
        probe_async_parameter) expected='ill-formed unwrap_parameter header' ;;
        probe_future_send) expected='VerusErasureCtxt has not been initialized' ;;
    esac
    if run_verus --crate-type lib tests/verus/async_support.rs --cfg "$probe" >"$output" 2>&1; then
        echo "error: $probe is now supported; review the async workaround" >&2
        exit 1
    fi
    if ! grep -Fq "$expected" "$output"; then
        cat "$output" >&2
        exit 1
    fi
    echo "$probe: pinned compiler limitation reproduced"
done
