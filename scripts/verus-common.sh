#!/usr/bin/env bash

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
VERUS_DEPS_TARGET_DIR="$ROOT/target/verus-deps"

prepare_verus_deps() {
    (
        cd "$ROOT"
        CARGO_TARGET_DIR="$VERUS_DEPS_TARGET_DIR" cargo +1.91.0 build --lib --quiet 2>/dev/null
    )

    DASHMAP_RLIB="$(find "$VERUS_DEPS_TARGET_DIR" -name 'libdashmap-*.rlib' | head -1)"
    CROSSBEAM_RLIB="$(find "$VERUS_DEPS_TARGET_DIR" -name 'libcrossbeam_channel-*.rlib' | head -1)"
    DEPS_DIR="$(dirname "$DASHMAP_RLIB")"

    if [[ -z "$DASHMAP_RLIB" || -z "$CROSSBEAM_RLIB" ]]; then
        echo "error: could not find rlibs in $VERUS_DEPS_TARGET_DIR" >&2
        exit 1
    fi
}

run_verus() {
    prepare_verus_deps
    (
        cd "$ROOT"
        verus \
            --extern dashmap="$DASHMAP_RLIB" \
            --extern crossbeam_channel="$CROSSBEAM_RLIB" \
            -L dependency="$DEPS_DIR" \
            "$@"
    )
}

compile_verus_bin() {
    local crate_root="$1"
    shift

    local stem
    stem="$(basename "$crate_root" .rs)"

    rm -f "$ROOT/$stem"
    run_verus --crate-type bin "$crate_root" --compile "$@"

    if [[ ! -x "$ROOT/$stem" ]]; then
        echo "error: expected compiled binary at $ROOT/$stem" >&2
        exit 1
    fi
}
