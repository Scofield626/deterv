# Documentation Index

## Documents

| Document | Description |
|----------|-------------|
| [design.tex](design.tex) | Formal design: ghost state, boundary contract, refinement proof |
| [precondition-driven-determinism.md](precondition-driven-determinism.md) | Precondition-driven determinism approach notes |
| [verified_impl_plan.md](verified_impl_plan.md) | Tracking plan for the verified implementation (`verified_rt/`), the unverified implementation (`unverified_rt/`), and the intended TCB scope |
| [verified-impl-perf-plan.md](verified-impl-perf-plan.md) | Static performance plan for `verified_rt/`, including TCB guidance for pool/map substrate upgrades |
| [verified-impl-perf-detached-pass.md](verified-impl-perf-detached-pass.md) | Detached execution perf pass for `verified_rt/`: no per-task result channel, detached benchmark mode, and `TrustedNotify` layout cleanup |
| [verified-rt-proof-ratio-plan.md](verified-rt-proof-ratio-plan.md) | Conservative proof-LOC reduction plan for `verified_rt/`, prioritizing low-risk local cleanup over architectural flattening |
| [verified-rt-unified-state-design.md](verified-rt-unified-state-design.md) | Planned `VerifiedRtState` API refactor to surface `commit_effects` ghost-state evolution at the public spawn boundary |
| [concurrent-commit-effects-design.md](concurrent-commit-effects-design.md) | Exec-level concurrent `commit_effects` API using per-object `AtomicInvariant`, adapted from PoWER (OSDI'25) |
| [verified-rt-concurrent-integration.md](verified-rt-concurrent-integration.md) | Plan for integrating `commit_effects_concurrent` into `verified_rt`'s worker path |
| [verified_rt_design.md](verified_rt_design.md) | Proof architecture: layered refinement diagram, trust model, and verification status for `verified_rt/` |
| [verus-resource.md](verus-resource.md) | Curated reference list of Verus-verified systems and common verification patterns |
| [verus-style.md](verus-style.md) | Style guide for agents writing Verus/Rust here, with a strict simplicity-first rule |
| [verified_rt_trust_reduction_plan.md](verified_rt_trust_reduction_plan.md) | Plan for shrinking the trusted boundary in `verified_rt/` using lessons from other Verus systems |
| [verus-listing-style.tex](verus-listing-style.tex) | LaTeX style for Verus code listings |

## Quick Start

```bash
cd /home/ubuntu/deterv
verus --crate-type lib mod.rs
```

## External Resources

- **Verus Guide**: <https://verus-lang.github.io/verus/guide/>
- **vstd API**: <https://verus-lang.github.io/verus/verusdoc/vstd/>
- **Project README**: [../README.md](../README.md)
