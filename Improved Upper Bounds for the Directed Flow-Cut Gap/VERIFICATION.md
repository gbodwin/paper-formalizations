# Verification of the integrated Directed Flow-Cut Gap library

The [statement map](STATEMENT_MAP.md) links the paper's statements to the
current Lean interfaces and describes the premises of each executable
entry. The [corrections](CORRECTIONS.md) record changes to the printed
arguments. The [companion](https://directed-flow-cut-gap.greg-bodwin.chatgpt.site)
links the exact published commit to its kernel, axiom, native and hosted
evidence.

## Reproduce the checks on an exact checkout

The repository pins Lean and mathlib in `lean-toolchain` and
`lake-manifest.json`. From the repository root, run:

```sh
lake exe cache get
lake build DirectedFlowCutGap
bash scripts/CheckFlowLibrary.sh
```

The library script checks the import index, audits project declarations
against `propext`, `Classical.choice` and `Quot.sound`, runs the core
executable checks and requires stock `leanchecker` to replay every module
listed by the aggregate and the aggregate itself. The
[library workflow](../.github/workflows/flow-library-verification.yml)
also runs the specialized regression and proof-interface checks. The
[preserved-reference workflow](../.github/workflows/lean.yml) checks
the recovered source closure and its reference gates. Match GitHub
Actions results to the exact checkout using
`gh run list --commit "$(git rev-parse HEAD)"`.

A layered local receipt binds fresh replays and reused verified objects
to the exact source and import inventory. A fresh whole-library replay
checks the full compiled inventory in one stock checker run. Native
receipts exercise the listed inputs and verify their recorded results.
Hosted completion requires the corresponding workflows to report
success at the exact commit.

## Scope still open

Complete deterministic addressed-machine bit time, efficient general
exact-factor and certificate generation, and the vertex-near-linear
uniform edge-family horizon at the original budget factor on
unrestricted dense graphs remain open. The weak-decomposition
construction's randomized polynomial-time interpretation uses the
paper's premise of a randomized polynomial-time cut oracle at the stated
factor.

---

## Historical verification gates for the 193-component candidate

Lean: 4.34.0. Mathlib: 5ed2965256430c3649e86755f9576b54eca72435.
Only propext, Classical.choice and Quot.sound are allowed axioms.

The previously verified 174-component source is commit
fc11ede6a4c581c35163dba0698128057895c34d, CI 38011321856. It passed the clean
repository build, module-index checks, recursive audit of 11,053 owned
declarations, every component kernel replay, binary-cover execution and final
independent source reconciliation. Its import-only root was built and indexed;
a separate root replay is not inferred from that historical run.

This candidate adds nineteen components. Fourteen have standalone strict
compilation results. The final five graph-bound/cost components completed
development elaboration with zero diagnostics; this is not standalone build
verification. No aggregate pass is asserted at publication.

Required gates for this exact candidate:

- Clean full repository build and complete module index.
- Exhaustive recursive audit of all owned declarations under the allowed axioms.
- Official kernel replay of every component, with explicit replay output.
- Existing binary-cover regression: sixteen complete input states and a
  stopped-state case, retaining events, stopping scans and charge checks.
- Weighted regression: 125 integer-mass lists, 64 rational triples and 1,032
  padded binary draws, empty/zero/duplicate/out-of-range inputs, five wide
  80-bit/129-padding cases, and four actual varying-oracle packing traces.
- Independent exact-source semantic reconciliation. The six new finite-data
  routines and binary graph execution also require their dedicated execution
  checks before the candidate can be promoted.

Reproduce from the repository root:

```sh
lake exe cache get
lake build
bash scripts/CheckModuleIndex.sh
lake env lean scripts/AxiomAudit.lean
bash scripts/KernelCheck.sh
lake env lean -DautoImplicit=false -DwarningAsError=true "Improved Upper Bounds for the Directed Flow-Cut Gap/verification/BinaryCoverEntrySmoke.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true "Improved Upper Bounds for the Directed Flow-Cut Gap/verification/WeightedCombinedSmoke.lean"
```

These are source-specific mathematical and execution checks. They do not
establish the still-unfinished full paper, native compiler/allocator correctness,
or an unproved substitution of word operations by binary operations. Exact CI
may discharge aggregate gates without an identical full local replay.
