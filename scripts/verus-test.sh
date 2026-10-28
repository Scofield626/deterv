#!/usr/bin/env bash

set -euo pipefail

# Block-STM runs from the Cargo library, which needs the Aptos submodule.
VERUS_DEPS_FEATURES=aptos-block-stm
source "$(cd "$(dirname "$0")" && pwd)/verus-common.sh"

compile_verus_bin tests/verified_runtime/suite.rs smoke

cd "$ROOT"
"$VERUS_BIN_DIR/smoke" "$@"

compile_verus_bin benches/compare.rs compare
"$VERUS_BIN_DIR/compare" --requests 30 --dists uniform,zipf-0.9 --rates 50000
"$VERUS_BIN_DIR/compare" --requests 30 --workers 1 --objs-per-req 1 --obj-store-size 1 --dists uniform --rates 50000 --lat-stride 1
"$VERUS_BIN_DIR/compare" --runtimes verified-optimistic,unverified-optimistic,block-stm --requests 30 --epoch-sizes 1,7,100 --workers 2 --objs-per-req 1 --obj-store-size 1 --dists uniform --rates 50000 --lat-stride 4

"$ROOT/scripts/verus-negative-tests.sh"
"$ROOT/scripts/verus-mutation-tests.sh"
