// Upstream algorithm bodies stay unchanged; this build maps dependency paths only.
use sha2::{Digest, Sha256};
use std::{env, fs, path::PathBuf};

fn between<'a>(source: &'a str, start: &str, end: &str) -> &'a str {
    let offset = source.find(start).expect("upstream start marker");
    let rest = &source[offset..];
    &rest[..rest.find(end).expect("upstream end marker")]
}

fn licensed(source: &str, body: &str) -> String {
    format!(
        "{}\n\n{body}",
        source.lines().take(2).collect::<Vec<_>>().join("\n")
    )
}

fn main() {
    if env::var_os("CARGO_FEATURE_APTOS_BLOCK_STM").is_none() {
        return;
    }
    let root = PathBuf::from("third_party/aptos-core");
    let output = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let manifest = "unverified_rt/block_stm/aptos/upstream.sha256";
    println!("cargo:rerun-if-changed={manifest}");
    for line in fs::read_to_string(manifest).unwrap().lines() {
        let (hash, name) = line.split_once("  ").unwrap();
        let path = root.join(name);
        println!("cargo:rerun-if-changed={}", path.display());
        let bytes = fs::read(&path).unwrap_or_else(|_| {
            panic!("missing Aptos source; run git submodule update --init --depth 1")
        });
        assert_eq!(
            format!("{:x}", Sha256::digest(bytes)),
            hash,
            "changed upstream source: {name}"
        );
    }
    let mappings = [
        (
            "use crate::explicit_sync_wrapper",
            "use super::explicit_sync_wrapper",
        ),
        ("use aptos_infallible::Mutex", "use super::mutex::Mutex"),
        ("use aptos_mvhashmap::types::", "use super::types::"),
        ("use aptos_types::error::", "use super::error::"),
        ("use aptos_types::{", "use super::{"),
        ("use crate::types::", "use super::types::"),
        ("use crate::{", "use super::{"),
        (
            "use crossbeam::utils::CachePadded",
            "use crossbeam_utils::CachePadded",
        ),
        ("use dashmap::DashMap", "use aptos_dashmap::DashMap"),
    ];
    for (file, path) in [
        ("scheduler", "aptos-move/block-executor/src/scheduler.rs"),
        (
            "explicit_sync_wrapper",
            "aptos-move/block-executor/src/explicit_sync_wrapper.rs",
        ),
        (
            "versioned_data",
            "aptos-move/mvhashmap/src/versioned_data.rs",
        ),
        (
            "registered_dependencies",
            "aptos-move/mvhashmap/src/registered_dependencies.rs",
        ),
        ("mutex", "crates/aptos-infallible/src/mutex.rs"),
    ] {
        let mut source = fs::read_to_string(root.join(path)).unwrap();
        if file == "versioned_data" {
            // These tests require Move metadata. Scheduler and dependency tests stay enabled.
            source.truncate(source.find("#[cfg(test)]\nmod tests {").unwrap());
        }
        for (from, to) in mappings {
            source = source.replace(from, to);
        }
        fs::write(output.join(format!("{file}.rs")), source).unwrap();
    }
    let source = fs::read_to_string(root.join("aptos-move/mvhashmap/src/types.rs")).unwrap();
    // Import only the data-version types; group/delayed-field types need the Move VM.
    let types = [
        between(&source, "pub type TxnIndex", "// TODO: Find better"),
        between(
            &source,
            "pub type Version",
            "#[derive(Debug, PartialEq, Eq)]\npub enum MVGroupError",
        ),
        between(&source, "/// Returned as Err(..)", "// TODO[agg_v2]"),
        between(
            &source,
            "// In order to store base",
            "#[derive(Clone, Debug)]\npub enum UnknownOrLayout",
        ),
    ]
    .concat();
    fs::write(output.join("types.rs"), licensed(&source, &types)).unwrap();
    let source = fs::read_to_string(root.join("types/src/block_executor/value.rs")).unwrap();
    fs::write(
        output.join("value.rs"),
        licensed(
            &source,
            between(
                &source,
                "pub trait SpeculativeValue",
                "/// Value representation",
            ),
        ),
    )
    .unwrap();
    let source = fs::read_to_string(root.join("types/src/write_set.rs")).unwrap();
    fs::write(
        output.join("write_kind.rs"),
        licensed(
            &source,
            between(
                &source,
                "#[derive(Eq, Clone, Debug, PartialEq)]\npub enum WriteOpKind",
                "#[derive(Serialize, Deserialize)]",
            ),
        ),
    )
    .unwrap();
}
