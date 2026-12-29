# Verification record | Private C20

The verification run completed on 27 December 2026 UTC. It used Lean 4.34.0 and the [pinned dependency manifest](lake-manifest.json). The build began with an empty project build directory and reused the pinned dependency checkouts. A separate work tree with identical Lean sources, scripts and configuration ran the empty-environment replay. The clean build supplied the module replay, recursive audit, example tests and signature listing. All 93 original C19 library files were compared byte for byte with the reviewed snapshot.

| Check | Result | Evidence |
|---|---|---|
| Compilation | 94 proof modules and the root compiled with automatic implicit variables disabled and warnings treated as errors. | [Build log](verification.log) |
| Trust | The project placeholder scan passed. The audit checked 1,934 project declarations, including generated and private ones. Only propext, Classical.choice and Quot.sound were allowed. | [Audit](Audit.lean) and [build log](verification.log) |
| Reachability and dependencies | The root reaches all 94 modules. All nine package checkouts matched the manifest and had no tracked changes. | [Revisions](dependencies.log) |
| Module replay | leanchecker replayed each proof module and the root. The script checked all 95 module names. | [Replay at the end of the build log](verification.log) |
| Fresh replay | leanchecker --fresh replayed the root with its transitive imports starting in an empty environment. | [Fresh replay log](fresh.log) |
| Examples | The simple-witness theorem and the [q = 37 specialization](examples/LengthCheck.lean) compiled. Their axiom lists appear in the example log. The solver outputs, inspection counts and full list work examples matched the recorded outputs. | [Example log](examples.log) |
| Theorem references | 186 checked names resolved against the clean build. | [CheckNames.lean](CheckNames.lean) and [signatures](signatures.log) |

The C20 module adds nine reference checks. The [source ledger](LEDGER.md) was cross-checked against all 41 numbered definitions, results and open questions extracted from v2. The ledger classifies scope separately from kernel validation.

The four C19 modules add 25 named entry points to the signature listing. See the [proof map](STATEMENTS.md#lemma-71-in-c19) and the [3,645 four-vertex checks](examples/FourCheck.lean). The test outputs are included in [examples.log](examples.log).

The six C18 modules contributed 32 named entry points. The graph construction and the quantifier-level counterexample are ordinary theorem proofs. Their validity does not depend on a computation at sampled primes or a numerical extrapolation. See the [final theorem](EpicFail/NoUniform.lean) and [statement map](STATEMENTS.md#lemma-63-in-c18).

The examples and the name checks are separate clients. They are outside the 1,934-declaration count. Kernel verification establishes the Lean statements. The [statement map](STATEMENTS.md), [independent review](REVIEW.md) and [register of corrections](CORRECTIONS.md) explain their relation to the paper.

Run `sha256sum -c SHA256SUMS` in this directory to check every archived file other than the checksum list itself. The archive digest is provided separately. See the [README](README.md#reproduce-the-checks) for the build and replay commands.
