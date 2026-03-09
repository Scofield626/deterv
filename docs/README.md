# Documentation Index

## Documents

| Document | Description |
|----------|-------------|
| [design.tex](design.tex) | Formal design: ghost state, boundary contract, refinement proof |
| [precondition-driven-determinism.md](precondition-driven-determinism.md) | Precondition-driven determinism approach notes |
| [verus-resource.md](verus-resource.md) | Curated reference list of Verus-verified systems and common verification patterns |
| [sync_rt_trust_reduction_plan.md](sync_rt_trust_reduction_plan.md) | Plan for shrinking the trusted boundary in `sync_rt/` using lessons from other Verus systems |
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
