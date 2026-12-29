# Verification guide

The project pins Lean 4.34.0 and mathlib 5ed2965256430c3649e86755f9576b54eca72435. The single Lake library lists all 112 proof modules. Audit drivers are separate.

## Evidence in this edition

The release preserves the checked source bytes from three builds. The [manifest](Audit/manifest.json) links every module to its import list, SHA-256 and evidence group. Each archived group retains its original internal path conventions.

| Evidence group | Proof modules | Recursively audited declarations |
|---|---:|---:|
| [Frozen paper](Audit/Core/manifest.json) | 110 | 1,643 |
| [Per-layer fraction](Audit/Fraction/manifest.json) | 1 | 18 |
| [Endpoint counts](Audit/Counts/manifest.json) | 1 | 35 |
| **Combined** | **112** | **1,696** |

Strict runs used autoImplicit=false and warningAsError=true. Every module passed LeanChecker.replayFromImports against its imports. The release check reuses those strict runs and kernel replays. It also imports all 112 checked objects together in [one new audit](Audit/Audit.lean). The [combined log](Audit/combined.log) lists declarations by exact defining module, including private and generated names. The recursive axiom check permits only propext, Classical.choice and Quot.sound. Its declaration set equals the union of the three recorded audits. The import-only Amplification root has zero declarations. No empty-environment replay of upstream dependencies is claimed.

The [source ledger](Record/crosswalk.json) covers 60 entries and 448 declaration anchors including repeated references. [Lineage](Record/lineage.json) identifies the predecessor archives. The [frozen-source review](Record/frozen-review.md), [fraction review](Record/fraction-review.md) and [counterexample review](Record/counts-review.md) are historical assessments. The [integration review](Record/integration-review.md) covers the final assembly. The [approved p. 851 note](PAGE-851.md) records the mathematical scope. The counted endpoint model and finite graph tests have different proof boundaries.

## Reproduction

From this directory, Python 3.11 or later can verify the archived evidence without recompilation.

```sh
sha256sum -c SHA256SUMS
python3 Record/verify.py
python3 Evidence/examples.py
python3 Evidence/Page851/example.py
```

For an optional fresh run, install the pinned toolchain and locked dependencies. The cache command retrieves mathlib artifacts if required. The current checker uses a temporary output directory with only dependency objects on the initial search path. It compiles the full local import graph, replays every module and repeats the recursive audit. It uses three workers by default. Set JOBS=1 for serial operation. The captured historical scripts under the three evidence groups document the earlier runs. Use the top-level checker below for this integrated edition.

```sh
lake exe cache get
lake env python3 Audit/check.py
```
