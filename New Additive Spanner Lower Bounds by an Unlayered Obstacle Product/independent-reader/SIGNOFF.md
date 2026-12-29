# Independent second-reader review of Unlayered 124R

**Decision — signed off for the documented reconstructed scope.** I found no open proof obligation in Theorems 1–6 or in the nine additions as described in the 124R crosswalk. Theorems 2, 4, 5 and 6 retain the claimed lower bounds. The finite hypotheses, corrections and alternative proofs below matter when describing the result. I recommend preserving this exact candidate and distributing the review separately. No edit to any of the 115 predecessor modules or the candidate was necessary.

I am the separate Codex reviewer assigned as independent_reader. This is a second model-based mathematical and evidence review, separate from the reconstruction author's review. No external human review or publication approval is implied.

## Exact object reviewed

| Object | Identifier |
|---|---|
| Git commit | `cff0aa48146054323b89a4b281cbd436ccd7784d` |
| Git tree | `0127f595763aca9e885ae522337ac8f207c3dedb` |
| Unlayered-2207.11832v2-124R.tar.gz | `783c1f5e428605d259b66e8c5065bc4a7984e78d22c73e690e18e6923a7d16a4` |
| Unlayered-2207.11832v2-124R-receipt.sha256 | `1b64e60a2b7c052a8d0b801189d05182e4872f9b7f6ef96d150c8f4d836bfe29` |
| Complete SHA256SUMS | `5dfdde00367708147e1639aa2d84aa919a5f70309f498ce844c63db36f229522` |
| Proof manifest evidence/source.sha256 | `251f36b854ba56affea8a1a41246e5adad2406d791ce6848114ae6ded293bc0c` |
| Build and replay log evidence/verify.log | `aa14792763e2e56428ecf3172f28486f1fb2e6916cf9c9d28f257150ce85ceb4` |
| Lean115 predecessor archive | `535c4b767cc34fa79638731bed5d507a688dbcaf3ed5490f0feb321b150f6057` |
| Historical audit | `ff45eeeba789253a7d8b11153f818410c49361aa90b3f4456276bf3db2ca21ff` |
| Historical receipt | `781f21b22887a13345eb469f57d63886e13b65dd8e8f918c4de0050aa9c71363` |

The 11 receipt entries checked. All 172 file contents agree across Git blobs, disk, compressed archive and extraction. The nested Lean115 archive, both source manifests and all predecessor module bytes checked. The root aggregator gained imports. The verifier, audit, build configuration, package manifest and toolchain stayed identical. All 2,131 predecessor dependency rows survived unchanged.

The historical archive identified by `bb00a10355610aa74d6a638f680bcb5a866b5d42082f53b5859e5bdd18f45156` was unavailable. Each of the nine replacement file hashes differs from the corresponding historical entry. The audit lists 54 theorem names, and 124R contains each of them plus Subdivision.ends, adj and extend. This establishes coverage of the documented targets. Historical signatures and proof terms cannot be authenticated from those names. The historical count of 2,362 declarations and 1,700 theorems differs from the present 2,328 and 1,674.

## Correspondence and scope

I compared the [original v2 paper](https://arxiv.org/pdf/2207.11832v2) with the Lean files and inspected the 43-page reader text marked 5 October 2022. I also checked the rendered equation on printed page 25. The reader-text SHA-256 is `0f270466734853c8c6239311c4af05fb436e46168358bd91414274a558c312d3`. This is an extraction identifier only. I have no PDF-byte checksum. The paper is excluded from this review package.

* [Numbered register](numbered.tsv) covers all 11 definitions, six theorems, 20 lemmas and 18 propositions. The 137 source links point to the named declarations. I marked 38 matches, 14 scoped readings and three repairs.
* [Supporting register](supporting.tsv) preserves the page and heading of each of the 61 historical claim groups. I marked 30 matches, 13 scoped readings, nine repairs, five alternative arguments and four context entries.
* [Additions register](additions.tsv) gives the second-reader interpretation of every one of the 57 theorem names, including the three extra helpers. All were found in the compiled audit with the expected module.

A match covers the mathematical statement through the named results, possibly by a different argument. A scoped reading calls out needed hypotheses or an informal statement. A repair identifies a literal statement requiring correction. An alternative replaces a source argument with another proof. Context covers outside work and discussion. This is a review of the indexed mathematical claims and their interpretation. It does not certify every sentence of the paper or external references.

### Mathematical checks that determined the decision

1. **Graph model and quantifiers.** The graphs are finite, simple, unweighted and undirected. The distance tests require a subgraph on the same vertices. Disconnection of a formerly connected request witnesses failure. Finite sets of ordered requests satisfy p≤n². For T4, the strict choice of budget parameter makes the gap exceed the floor of the allowed error and gives a hard set small enough to pad exactly. The fixed-error and sub-seventh results use arbitrarily large sizes. T5 has constants uniform in the budget. T6 fixes the budget before the demand-count comparison constant and gives at least that budget as a gap.
2. **Geometry and integer scales.** A zero-weight vector cannot constrain a signed representation. Antipodes break signed extremality. A single point obstructs the literal all-width proportional sector estimate. The first-octant construction yields the corrected count ≤1+ψt²/6 at radius t³, including wraparound. Stripe size β is integral and jointly chosen with the radius. The width test is on the outer side itself. Dividing the inner area by the number of requests gives 4m+2/c. The floor 4m is the edge length, so the connector has 4m−1 interior vertices. These choices satisfy the estimates on the actual family.
3. **Canonical paths.** Generic L4 proves pre-pruning size, disjointness, length, density and simplicity for its admissible bijections. The actual matching and positive gap are important for uniqueness. In a no-longer competing walk, shortestness implies simplicity. Expensive moves would contradict the gap. Saturating projected progress forces the canonical chains. Applying the short-walk invariant to the graph of the competitor's edges forces all reference block edges. Containment of a simple path between fixed endpoints in another simple path forces equality. The active-graph inclusion is injective. This explains why composed_unique proves equality of walks, including after pruning.
4. **Inner distance and LP.** Write the reference direction as (X,Y), the displacement difference as (dx,dy), and the integral extra length as d. For b=dx−dX, signed steps yield dy−dY≤−ib and dy−dY≤−(i−1)b. For d≤0 use the first bound. For d≥1 use the second and dx≤r/2≤X−Y to obtain dy≤−ib. This proves P13–15 and L15 without a nonexistent endpoint neighbor. The first-direction negative optimum and the zero-horizontal, vertical −1 example concern actual shortest distances. They disprove intermediate inferences while leaving the final inequalities intact. A zero column permits nonsparse optimizers. P12 and P17–18 require existence only. The coordinate update in P10 follows from equal inner translations, with XΔy=YΔx.
5. **Budget and growth.** The projected advance, potential, and connector counts yield the claimed bounds for the simple-path cases. The headline proofs independently contract walks and charge missing inner blocks. With d=s² and outer width 4dT³, the bound on total size has a factor c⁵³⁴s¹⁴. Increasing that power to c⁵⁶⁰ gives the seventh power of a constant times c⁸⁰d. For T6, holding the radius fixed and increasing the width keeps the squared demand count comparable to total size. Rounding up real budgets changes only absolute constants for T5.
6. **Limits of supporting material.** Visiting requests give two available incidence slots each. The injection from actual incidences follows by recording request and arrival or departure, since a ray cannot revisit a cell. The Lean bound counts slots. The load lower bound is on average. A corner has zero visits. The negative raw-cost example is local. The lattice count assumes injective differences. The hull, cap and greedy arguments are bypassed in the proof used. The clustering, alternation, historical comparisons, and alternate terminal-port variant are outside the formal conclusions.

## Verification and replay scope

I ran a separate Lean 4.34.0 import of the compiled project using [Reader.lean](Reader.lean). It recorded the transitive axiom sets via Lean.collectAxioms and independently exported local references from the compiled constant information. The [axiom table](reader-axioms.tsv) covers all 2,328 declarations. Every set is a subset of {propext, Classical.choice, Quot.sound}. The 1,674 theorem entries agree with the archive log. The [dependency table](reader-deps.tsv) matches the archived export byte-for-byte, SHA-256 `060098bdb49628b2c00036a9cd2bade869fb73f1e45ca7a418616d5a572cde0a`.

I checked the recorded strict clean build and kernel replay against the build options, pinned revisions, verifier, root imports and Lean checker implementation. The evidence records an absent project build directory at the start, compiled dependencies, all 124 module builds plus the root, ordinary replay of each of the 125 modules, and a completed aggregate `leanchecker --fresh -v Unlayered`. The latter uses a fresh kernel environment for the imported aggregate. This is Lean's kernel checker. I did not rerun the full build or kernel replay in this independent pass.

**Replay qualification.** Lean 4.34.0 source `Lean/Replay.lean` lines 176–183 excludes unsafe and partial constants. Constructors and recursors are compared with the regenerated inductive declarations. [ReplayScope.lean](ReplayScope.lean) found one filtered project constant, the generated partial implementation `Unlayered.Stretch.ball._unsafe_rec` for the recursive definition at Clusters.lean line 29. Only itself references it among the project constants. It is absent from every headline closure. All 1,674 theorem declarations pass the filter. Thus 2,327 local declarations are eligible for replay, and the recursive axiom audit covers all 2,328. This distinction affects reporting only.

## Exclusions

I computed the transitive closures by fixed-point iteration over compiled references and compared each to its archived file. All stay in the predecessor, excluding the two conditional reductions. T2, T4, T5 and T6 each reach the corresponding Round.Pruned theorem.

| Root | Local declarations | Modules |
|---|---:|---:|
| Unlayered.theorem1 | 64 | 9 |
| Unlayered.RealBounds.theorem2 | 839 | 55 |
| Unlayered.theorem3 | 565 | 29 |
| Unlayered.RealBounds.theorem4 | 837 | 54 |
| Unlayered.RealBounds.theorem5 | 828 | 54 |
| Unlayered.RealBounds.theorem6 | 826 | 53 |

None of the 2,240 declarations outside Parameters and Forcing refers to either module. Any local dependency path entering either module would require a first such edge. Both are included in the root imports for checking. Their abstract inputs remain conditional and are unnecessary for the six conclusions. All 197 new declarations are also outside those reductions.

## Reproduction

[inspect124.py](inspect124.py) and [inspection.log](inspection.log) record the independent file, roster, axiom and closure checks. The Python check expects the workspace layout with rebuild at the pinned commit, the archive, receipt and extraction in scratch/verify-124R, and this directory at scratch/independent-reader. It skips only the page-number check when the reader text is absent. The two Lean inspection scripts use the existing build. The following commands regenerate the sidecar tables in a working copy.

```bash
cd /workspace
export PATH="/workspace/lean-4.34.0-linux/bin:$PATH"
export LEAN_PATH="$(cd rebuild && lake env printenv LEAN_PATH)"
(
  cd scratch/independent-reader
  lean -DautoImplicit=false -DwarningAsError=true Reader.lean
  lean -DautoImplicit=false -DwarningAsError=true ReplayScope.lean > replay-scope.log
  python3 register.py
)
python3 scratch/independent-reader/inspect124.py
```
