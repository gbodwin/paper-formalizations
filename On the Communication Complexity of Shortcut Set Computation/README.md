# On the Communication Complexity of Shortcut Set Computation

Gregory Bodwin and Luba Samborska, [arXiv:2611.08978v1](https://arxiv.org/pdf/2611.08978v1). The PDF SHA-256 is `dd6c686a177c624e595c848c3829b7b1f27b9264018634523560dc743ad1ecbc`. This directory concerns that version only. The [coverage guide](Coverage.md) maps the results, supporting claims and overview calculations to Lean declarations.

## Reading the results

The namespace is `ShortcutComm`. Start with `Shared.lean` for Theorem 3 and `Lower.lean` and `Profiles.lean` for Theorems 4 and 25. The ordered import index is `ShortcutComm.lean`. Every module listed there is part of the strict check. The bit model permits unrestricted local computation. No execution-time or space guarantee is claimed.

* `upper_shared` has a single finite uniform public draw from a nonempty set fixed before the inputs. For each fixed natural t the constant C is independent of n and D. For 1 ≤ D and D³ ≤ n the cost times D² and the common output size times D³ are both bounded on every run by C n² (1 + ⌈log₂(n+1)⌉)². Every output edge is off-diagonal and reachable. The failure probability on each input is at most 1/nᵗ. Take t positive for a high probability guarantee.
* `lower_dag` and `lower` permit arbitrary laws on finite seeds. `lower_tapes` uses arbitrary tapes and the induced distribution on their joint success vectors. With c ≥ 1 an integer and 0 ≤ ρ < 1/2, the positive constants δ and b and the threshold n₀ precede all choices of n, D, protocol and bit cap q. For n ≥ n₀ and 1 ≤ D ≤ δn, q ≥ b n^(2c/(c+1)) / D^(c−1). Agreement and validity are simultaneous on the success event. Input parts may overlap. Output size is unrestricted.
* Section 4's DAG and path-length assumptions are local to its intermediate constructions. The general upper bound discharges them by Appendix B. Lemma 24 uses the cited path-system estimate only for the path budgets actually chosen in that lemma. Both this estimate and the disjointness lower bound are proved in the project.

The [page 5 clarification](Coverage.md#author-approved-clarification-to-page-5) proves the expected reverse-BFS cost and a public cap for bounded-error worst-case communication. See `SampleCost.lean`.

The phrase “below D” in the second observation on page 21 means “at most D”, as in Definition 1 and the very next conclusion. No stricter assumption is used.

## Reproduction

Use a POSIX host with Bash, Git, Python 3.9+ and Lean 4.34.0 including `leanchecker`. Start at the directory containing `lean-toolchain`, `lake-manifest.json` and `lakefile.toml`. The manifest pins mathlib to `5ed2965256430c3649e86755f9576b54eca72435` and includes all transitive package revisions.

When dependencies are absent, prepare their pinned local checkouts and compiled library files with `lake exe cache get`. Run the following in an unpacked source distribution or clean checkout with those dependencies present.

```bash
paper="On the Communication Complexity of Shortcut Set Computation"
bash "$paper/verification/check.sh"
```

An existing cache of those exact packages can be used without touching another project's build.

```bash
bash "$paper/verification/check.sh" --packages /absolute/path/to/.lake/packages
```

The script validates the toolchain, manifest, package revisions, tracked package sources and module index. It creates a new directory under `.lake`, compiles each project module from source with automatic implicits disabled and warnings fatal, replays each defining module with `leanchecker`, compiles the imports-only index and runs `verification/AxiomAudit.lean`. It records the search path in `lean-path` in the printed build directory. The audit traverses every project declaration by defining module, including private and generated declarations. Its permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Imports from Lean and mathlib are ordinary pinned dependencies. No compiled object of this project is distributed.

The final line must report a passing strict build, replay and audit. The package-local dependency cache is separate from the newly built paper. The compiler and standard library are trusted. No independent implementation of the Lean kernel is claimed.


## Additional checks

The overview and sampled-cost modules are part of the strict build. To check the expanded statements separately, run the commands below from the repository root in the same shell as the strict build. Set `build` to the absolute build directory printed by the script. The independent finite checks require Python 3.9+.

```bash
export LEAN_PATH="$(cat "$build/lean-path")"
(
  cd "$paper/verification"
  lean -DautoImplicit=false -DwarningAsError=true -o "$build/out/SourceCheck.olean" SourceCheck.lean
  leanchecker -v SourceCheck
  python3 -B OverviewFinite.py
)
```
