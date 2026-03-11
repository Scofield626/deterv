#!/usr/bin/env bash
# Run Verus verification on the deterv crate.
#
# Usage:
#   ./scripts/verus-check.sh          # verify all
#   ./scripts/verus-check.sh --help   # pass extra flags to verus
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

# 1. Build external crate deps with Verus-compatible rustc (1.91.0)
CARGO_TARGET_DIR=target/verus-deps cargo +1.91.0 build --lib --quiet 2>/dev/null

# 2. Locate rlibs
DASHMAP_RLIB=$(find target/verus-deps -name 'libdashmap-*.rlib' | head -1)
CROSSBEAM_RLIB=$(find target/verus-deps -name 'libcrossbeam_channel-*.rlib' | head -1)
DEPS_DIR=$(dirname "$DASHMAP_RLIB")

if [[ -z "$DASHMAP_RLIB" || -z "$CROSSBEAM_RLIB" ]]; then
    echo "error: could not find rlibs in target/verus-deps" >&2
    exit 1
fi

# 3. Run Verus
exec verus --crate-type lib mod.rs \
    --extern dashmap="$DASHMAP_RLIB" \
    --extern crossbeam_channel="$CROSSBEAM_RLIB" \
    -L dependency="$DEPS_DIR" \
    "$@"
