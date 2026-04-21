# Documentation Index

## Documents

| Document | Description |
|----------|-------------|
| [design-new.md](design-new.md) | Design document: per-object ghost mechanism, boundary contract, refinement proof, store-integrated exec API |
| [concurrent-commit-effects-design.md](concurrent-commit-effects-design.md) | Concurrent `commit_effects` design: `CommitStore` trait, per-object `AtomicInvariant` ghost, PoWER mapping, verification chain |
| [pessimistic-authority-cell-design.md](pessimistic-authority-cell-design.md) | Detailed design of the verified pessimistic authority-transfer substrate used by `verified_rt/` |
| [verified_rt_design.md](verified_rt_design.md) | Current runtime architecture for `verified_rt/`: layering, task lifecycle, and trust boundary |
| [precondition-driven-determinism.md](precondition-driven-determinism.md) | Precondition-driven determinism approach notes |
| [verus-resource.md](verus-resource.md) | Curated reference list of Verus-verified systems and common verification patterns |
| [verus-style.md](verus-style.md) | Style guide for agents writing Verus/Rust here, with a strict simplicity-first rule |
| [coding-style.md](coding-style.md) | General coding style guidance |

## Historical / Superseded

| Document | Status |
|----------|--------|
| [design.tex](design.tex) | Formal design (original LaTeX) |
| [project-motivation.tex](project-motivation.tex) | Paper-style motivation notes |
| [verified_impl_plan.md](verified_impl_plan.md) | *(Completed)* Implementation tracking plan |
| [verified-impl-perf-plan.md](verified-impl-perf-plan.md) | *(Completed)* Static performance plan for `verified_rt/` |
| [verified-impl-perf-detached-pass.md](verified-impl-perf-detached-pass.md) | *(Superseded)* Detached execution perf pass — removed with sequential path |
| [verified-rt-proof-ratio-plan.md](verified-rt-proof-ratio-plan.md) | *(Completed)* Proof-LOC reduction plan |
| [verified-rt-arch.svg](verified-rt-arch.svg) | *(Historical)* Pre-authority-cell architecture snapshot |
| [verified-rt-unified-state-design.md](verified-rt-unified-state-design.md) | *(Superseded)* `VerifiedRtState` design — replaced by `ConcurrentRtState` |
| [tsm-authority-refactor-metrics.md](tsm-authority-refactor-metrics.md) | *(Historical)* Metrics captured during the authority-cell rollout |
| [verified_rt_trust_reduction_plan.md](verified_rt_trust_reduction_plan.md) | *(Reference)* Trust reduction plan using lessons from other Verus systems |
| [verus_wisdom.md](verus_wisdom.md) | Verus tips and gotchas |
| [verus-tcb.md](verus-tcb.md) | Verus TCB notes |

## Quick Start

```bash
cd /home/ubuntu/deterv
scripts/verus-check.sh
```

## External Resources

- **Verus Guide**: <https://verus-lang.github.io/verus/guide/>
- **vstd API**: <https://verus-lang.github.io/verus/verusdoc/vstd/>
- **Project README**: [../README.md](../README.md)
