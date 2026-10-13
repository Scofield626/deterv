#!/usr/bin/env bash
# Build ordinary dependencies once, then emit only Verus JSON on stdout.
set -euo pipefail
# shellcheck source=/dev/null
source scripts/verus-common.sh
export VERUS="$1"
export VERUS_DEPS_TARGET_DIR="$2"
shift 2
run_verus --crate-type lib --output-json --error-format=json "$@"
