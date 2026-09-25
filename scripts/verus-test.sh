#!/usr/bin/env bash

set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

compile_verus_bin tests/verified_runtime/suite.rs smoke

cd "$ROOT"
"$VERUS_BIN_DIR/smoke" "$@"
"$ROOT/scripts/verus-negative-tests.sh"
"$ROOT/scripts/verus-mutation-tests.sh"
