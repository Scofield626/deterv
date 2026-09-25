#!/usr/bin/env bash

set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

compile_verus_bin benches/verified/throughput.rs throughput

cd "$ROOT"
exec "$VERUS_BIN_DIR/throughput" "$@"
