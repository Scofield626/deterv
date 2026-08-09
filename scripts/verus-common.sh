#!/usr/bin/env bash

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
VERUS_DEPS_TARGET_DIR="$ROOT/target/verus-deps"

prepare_verus_deps() {
    # Build dependency rlibs OPTIMIZED (--release). The runnable benchmark
    # binaries link against these, so a debug (opt-level=0) build of tokio /
    # dashmap silently caps measured throughput by ~4-5x (see commit message).
    # Release rlibs are also fine for verification-only linking via run_verus.
    (
        cd "$ROOT"
        CARGO_TARGET_DIR="$VERUS_DEPS_TARGET_DIR" cargo +1.91.0 build --lib --release --quiet 2>/dev/null
    )

    local rel="$VERUS_DEPS_TARGET_DIR/release"
    DASHMAP_RLIB="$(find "$rel" -name 'libdashmap-*.rlib' | head -1)"
    CROSSBEAM_RLIB="$(find "$rel" -name 'libcrossbeam_channel-*.rlib' | head -1)"
    TOKIO_RLIB="$(find "$rel" -name 'libtokio-*.rlib' | head -1)"
    DEPS_DIR="$(dirname "$DASHMAP_RLIB")"

    if [[ -z "$DASHMAP_RLIB" || -z "$CROSSBEAM_RLIB" || -z "$TOKIO_RLIB" ]]; then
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
            --extern tokio="$TOKIO_RLIB" \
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
    # `-C opt-level=3` is passed through to the post-verification rustc compile.
    # Without it the produced binary is unoptimized (verus --compile defaults to
    # opt-level=0), which is the dominant cause of artificially low throughput.
    run_verus --crate-type bin "$crate_root" --compile -C opt-level=3 -C codegen-units=1 "$@"

    if [[ ! -x "$ROOT/$stem" ]]; then
        echo "error: expected compiled binary at $ROOT/$stem" >&2
        exit 1
    fi
}
