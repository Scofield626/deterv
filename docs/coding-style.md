# Verus Style Guide for Agents

This guide is for agents writing or editing Verus/Rust in this repository.
References:

- `docs/ref/verus-resource.md`
- `docs/ref/verus_wisdom.md`
- `docs/architecture.md`
- `docs/verus-tcb.md`

The goal is not "more proof code". The goal is the smallest auditable proof
story that captures the real property.

## Core Requirements

- Simplicity is mandatory. Do not generate AI rubbish: no decorative
  abstractions, speculative helper layers, one-off generic frameworks, or proof
  scaffolding that does not discharge a real obligation.
- Prefer the smallest correct change over a clever rewrite.
- Preserve the existing proof story unless there is a concrete verification or
  trust-boundary reason to change it.
- Keep the protocol single-sourced. Do not create a second semantically
  independent explanation of the same lifecycle or state transition.
- Keep proof-only machinery internal. Public API complexity is not proof
  quality.
- Verify the minimal code that could violate the target property. Wrap
  everything else with explicit specs, trusted shells, or `external_body`
  boundaries.
- Ghost state should mirror concrete state directly. Avoid ghost models that
  require their own translation layer unless that layer is the property being
  proved.

## Structure the Code for Verus

- Separate sequential reasoning from concurrent reasoning. Most functions should
  verify as ordinary sequential code over locally owned state.
- Isolate concurrency at narrow interfaces such as atomics, locks, tracked
  permissions, and tokenized state-machine transitions.
- Split state into thread-local and shared. Only atomically accessed state
  should be shared.
- Use VerusSync for protocol reasoning, not as a container for unrelated
  data-structure facts.
- Prefer normalized boundary types that establish shape invariants once, rather
  than pushing raw tuple or `Vec` obligations onto every caller.
- Keep modules small and focused. Verus benefits from aggressive context
  pruning; large monolithic proof modules make SMT queries worse.
- Split a component with its own ghost state or contract, or over about 300 lines of mixed code, by role.
  `spec.rs` holds ghost state, views, `wf`, and contract vocabulary; `proof.rs` holds free-standing lemmas; exec files keep their inline `proof { }` blocks.
  Keep a type with private fields or `closed` views beside the code that constructs or mutates it; never widen visibility only to split files.
  For ghost state, put those writes in `spec.rs` as proof-fn transitions that callers use.
- When a proof mirrors exec flow, keep the same order and shape. The proof
  should explain the code, not compete with it.
- Break long functions into clear phases with short comments.
  Extract helper functions when they make the operation easier to follow.

## Proof Style

- Start from the contract. Write or inspect `requires`, `ensures`, and the key
  invariant before adding proof code.
- Treat the inductive invariant as the main design artifact. Make it precise,
  local, and no stronger than necessary.
- Add assertions as targeted proof hints, not as commentary. If an assertion
  only restates the branch condition or loop guard, it is probably noise.
- Reuse existing `vstd` lemmas and existing project lemmas before adding new
  proof helpers.
- Keep proof blocks close to the obligation they justify.
- Prefer localized edits. Do not refactor unrelated proof blocks just because a
  nearby obligation changed.
- Add helper lemmas only when they remove real repetition or package a
  genuinely nontrivial fact. Do not add a helper used once just to look tidy.
- Remove dead proof subtrees, proof-only identity chains, redundant case
  splits, and wrappers that add no semantics.
- Do not widen genericity or future-proof the design without an immediate need.

## Boundaries and Unsupported Features

- Do not try to verify async/await, channels, or thread pools directly when the
  toolchain does not support them. Model them as state machines or keep them
  behind trusted wrappers with explicit specs.
- For hardware, FFI, or opaque libraries, verify the logic around the boundary
  and keep the boundary itself small, explicit, and auditable.
- Unsafe code belongs at narrow, well-specified boundaries. It should not leak
  into proof-heavy modules.
- If something cannot be verified directly, prefer a small trusted shell around
  a verified core rather than spreading assumptions through the codebase.
- Give each wholly trusted file `#![cfg_attr(verus_keep_ghost, verus::trusted)]`; `scripts/verus-line-count.sh` must pass.
  Do not add item-level `verus::trusted` markers or `$line_count$` comments; list trusted spec in mixed files in the [trust inventory](verus-tcb.md#counting-trusted-lines) instead.

## Anti-Patterns

- Witness structs that merely repackage existing data with no new semantics.
- Multiple equivalent proof paths for the same lifecycle step.
- Large bundled predicates that hide detail without reducing proof surface.
- Public APIs that expose proof transport objects to ordinary callers.
- Re-proving standard arithmetic, sequence, set, or map facts already available
  in `vstd`.
- Introducing concurrency into code that could stay sequential.
- Abstracting for hypothetical reuse when the abstraction has exactly one call
  site.

## Agent Workflow

1. State the exact property and the trusted boundary.
1. Identify the smallest code that could violate that property.
1. Keep as much of the implementation as possible in simple sequential Verus.
1. Add the smallest invariant or helper needed to connect the code to the
   contract.
1. Reuse existing lemmas, state machines, and boundary types before inventing
   new ones.
1. Verify the change, then trim any proof noise introduced along the way.

## Final Check Before You Stop

- Is this the simplest code that still proves the property?
- Did I add any wrapper, helper, witness, or abstraction that only makes the
  code look sophisticated?
- Does each ghost object have a direct concrete counterpart?
- Did I preserve a single, auditable proof story?
- Can any proof hint now be deleted without weakening the argument?
