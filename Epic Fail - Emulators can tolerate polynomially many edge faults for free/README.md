# Epic Fail | Private Lean companion C20

Greg Bodwin, Michael Dinitz and Yasamin Nazari  
*Epic Fail: Emulators can tolerate polynomially many edge faults for free*  
[arXiv:2209.03675v2](https://arxiv.org/abs/2209.03675v2) · 15 November 2022 · [Pinned PDF](https://arxiv.org/pdf/2209.03675v2)

This companion formalizes finite versions of the main upper and lower bounds. Several intermediate statements need repairs. The most important one concerns the fault test in Algorithm 1. The literal test can insert too many edges for Lemma 3.2. The candidate-survival condition from §2.1 restores the proof. The main existence bounds hold.

The sources target the pinned paper as read via the public arXiv PDF reader. The PDF itself is outside this package. The files are for private review. No publication or website update is authorized.

## New in C20

The [source ledger](LEDGER.md) gives a single entry for each of the 31 numbered results, eight definitions and two open questions in v2. The [detailed map](STATEMENTS.md) links the mathematical reductions and repairs to Lean. The ledger separates conditional statements and counterexamples from proofs of the original assertions.

[FixedWeights](EpicFail/FixedWeights.lean) checks the remaining edge-failure argument in Appendix B.1. If an allowed fault disconnects a previously finite pair, a fixed weighted graph cannot approximate all fault states at any finite integer stretch. Keeping one unused shortcut at infinity still allows exact distances when other edges can update. The [register](CORRECTIONS.md#fixed-weights-in-appendix-b1) gives both readings and an exact criterion without a size constraint.

All 93 C19 modules are unchanged. The C19 archive SHA-256 is `5996db03204f56512597dc552685092e8ea24d7b79ff3e73ca12940b923d05d5`. No main existence bound uses the new module.

## Earlier work in C19

[Section 7.1](https://arxiv.org/pdf/2209.03675v2#page=20) tests a failed edge in both directions by computing four shortest paths with all failed edges removed. C18 checked another implementation of Lemma 7.1. This supplement checks the paper's own path concatenation and its completeness. It shows exactly when the printed rule can violate the minimum length of two. Skipping a failed edge joining the terminals fixes the test and never changes a candidate check in Algorithm 2.

Start with [Search.Segments.correct](EpicFail/FourSearch.lean), the [proof map](STATEMENTS.md#lemma-71-in-c19) and the [repair](CORRECTIONS.md#four-searches-in-lemma-71). Four new proof modules extend the 89 unchanged C18 modules. The C18 archive has SHA-256 `debb3f669c6897f99c0615b9b590f8cc8e7d5a384233deee711b63db3df01393`. The main results and implementations from C18 remain unchanged.

## Earlier work in C18

[Pack.no_uniform](EpicFail/NoUniform.lean) disproves the reading of Lemma 6.3 in which a single constant works for all second lengths. The proof fixes k = 3, f = 1, L₁ = 0 and allows arbitrarily large L₂. Every positive density constant from §4.1 is covered. [Pack.counterexample](EpicFail/NoUniform.lean) gives explicit finite witnesses above any proposed bound and starting size.

[Odd.mean_legs](EpicFail/Average.lean) retains the dependence on the second length and suffices for all bounded-length applications in the main paper. C18 supplies the converse obstruction in Lean. See the [proof guide](STATEMENTS.md#lemma-63-in-c18) and [quantitative argument](CORRECTIONS.md#length-dependence-in-lemma-63).

All 83 C17 proof modules remain byte-identical. The C17 archive SHA-256 is `7ccdcd600653629e30355b638479f06f1f22b1064be0abbf214eafb9b5ab55d0`. The six new modules depend on the earlier library. No main existence theorem depends on this counterexample.

## Earlier work in C17

Ten new modules extend the original 73 unchanged C16 library modules. The reviewed C16 archive has SHA-256 `d4c2681bd8ae4ca322c0e5d296044889cd69f04cec2e3f7926fc8ba3f912fd98`. The [additional reductions](STATEMENTS.md#additional-reductions-checked-in-c17) cover the free-exponent argument after Question 1.9, fault weights and the spanner distinction, iterative deletion, the counting arguments for either middle edge and the work of the full list algorithm. See the [correction register](CORRECTIONS.md) for the limits at k = 1, sparse inputs and unbounded second path lengths.

## What to read first

1. [Correction register](CORRECTIONS.md) gives the counterexamples, parameter qualifications and proof repairs.
2. [Statement map](STATEMENTS.md) links the paper's numbered results to their Lean declarations and explains the proof dependencies.
3. [Review record](REVIEW.md) gives the independent auditor's findings and the scope of computational verification.
4. [Signature listing](signatures.log) shows the exact Lean types of 186 definitions and results cited in this companion.
5. [Validation record](VALIDATION.md) links the build, example and kernel replay logs.
6. [Reproduction instructions](#reproduce-the-checks) cover integrity, build, audit, replay and examples.

## Main results

All graphs have a finite vertex set. An edge is an unordered pair. Weights are nonnegative extended reals, so disconnected distances can be infinite. For each allowed fault set F, every emulator edge receives its shortest-path distance in the input after removing F. The emulator retains its edge set. The Lean statements check both distance inequalities for all vertex pairs, including disconnected pairs. See [WalkEFT and walk_iff](EpicFail/Statements.lean) for the connection to ordinary mathlib walks.

Let n be the number of vertices, f the fault budget and M the emulator edge count. Inequalities below are finite, with constants exposed.

| Result | Checked guarantee |
|---|---|
| Theorem 1.2 | Stretch five with M ≤ 96(n^(4/3) + n^(6/5) f^(3/5) + nf). |
| Corollary 1.3 | For any integer K ≥ 1 and f ≤ K n^(2/9), M ≤ 96 K n^(4/3). |
| Unconditional comparison at stretch five | For every n ≥ 16, some simple unit-weight graph forces n^(4/3) ≤ 240 M for every f, including zero. Arbitrary simple shortcut edges are allowed. |
| Theorem 1.4 | For every positive odd k, stretch 2k−1 with M ≤ P(k) times the four-term sum below. |
| Corollary 1.5 | For f ≤ K n^(2/(k(k+1))), the bound has order n^(1+1/k) for fixed positive odd k and positive integer K. |
| Theorem 1.6 | At stretch three, M ≤ 16 n^(3/2) √f for f ≥ 1. For every 1 ≤ f < n some graph forces n^(3/2) √f ≤ 272 M. |
| Theorem 1.7 | For n ≥ 2, at every finite integer stretch, some graph forces n min(f,n−1) ≤ 8 M. |

For k = 2h+1 the four-term sum in Theorem 1.4 is

$$
n^{1+1/k} + n^{1+1/(k+2)} f^{k/(k+2)}
+ n^{1+1/(k+1)} f^{1/2} + nf.
$$

[Review.one_four_poly](EpicFail/PolyReview.lean) proves the estimate with the explicit coefficient

$$
P(k) = 480(h+1) + 6635520\,(24+120h(h+1)^2)(h+1).
$$

[Odd.polynomial_identity](EpicFail/Boundary.lean) checks the expansion. These constants prioritize simple proofs over numerical optimization. The theorem covers f = 0 and k = 1. The tighter k = 3 estimate has its own proof.

## Algorithmic scope

[Work.construct](EpicFail/Ram.lean) takes an unsorted, duplicate-free list of m non-loop edges, a list of length n containing all vertices, integers k ≥ 1 and f ≥ 0, and a Boolean comparator agreeing with the weight ordering on input edges. It sorts the edges, processes them in increasing order and computes all tests by list operations. Work.end_to_end proves a polynomial budget for this same output, stretch 2k−1, and a double-blocking certificate with at most (2k−1) f M pairs. Work.odd, Work.five and Work.three give the accompanying finite size bounds with the algorithmic loss.

Work.polynomial expands the exact upper bound Work.total, of order O((n+1)³(m+1)⁴). Each charged step uses boundedly many word operations, pointer accesses, comparisons or list constructors in the comparison model. The work recurrence includes membership scans, list traversal, sorting and duplicate removal. Representation of arbitrary weights, bit costs, compilation and the computational overhead of the counter itself are outside this model. The word-operation interpretation and asymptotic simplification describe the checked recurrence. Lean checks the explicit polynomial and the inequalities against it.

### Earlier inspection bound

[Search.build](EpicFail/Executable.lean) implements Algorithm 2 for a complete vertex list and a duplicate-free list of edges ordered latest first. It processes that list from the end. Lean verifies sorted-order existence for the abstract weights. A caller of the executable function supplies the order.

[Search.build_with_cost](EpicFail/Boundary.lean) checks the edge bound with the extra 2k−1 factor, the stretch guarantee and a polynomial count of table inspections. For m input edges and a vertex list of length n, the count is bounded by

$$
m(m+1)^2(2n^2(n+1)+n+1).
$$

An inspection tests vertex equality or edge membership. This model leaves finite-set implementation, list manipulation, sorting, arithmetic and machine-level bit costs outside the count. The executable functions are separate from the choice-based existence arguments. The allowed foundational axioms include classical choice.

## Reproduce the checks

Use a clean copy with Lean 4.34.0, Lake, Git, Bash, GNU coreutils, grep, diff and the pinned dependencies. The original build used mathlib revision `5ed2965256430c3649e86755f9576b54eca72435`. The manifest pins all nine packages. Commands below start in the directory containing this README.

```bash
sha256sum -c SHA256SUMS
lake exe cache get
bash verify.sh
bash verify-examples.sh
lake env lean -DautoImplicit=false -DwarningAsError=true CheckNames.lean
bash verify-fresh.sh
```

The first dependency setup can require network access. No Lean binaries, dependency caches or project oleans are bundled. The clean build in this workspace reused the pinned dependency checkout and started without project oleans.

* [verify.sh](verify.sh) checks for placeholders, compiles each project module with implicit variables disabled and warnings fatal, checks [Audit.lean](Audit.lean), replays each project module with leanchecker and verifies that every module appeared in the replay.
* [verify-examples.sh](verify-examples.sh) checks the simple-witness theorem and a specialization of Lemma 6.3 at q = 37 and compares executable outputs with the recorded examples. The [four-search tests](examples/FourCheck.lean) compare both implementations with the five possible simple terminal paths on four vertices. The proof library does not import these examples.
* [verify-fresh.sh](verify-fresh.sh) replays the root and its imported declarations from an empty kernel environment. This additional check can take substantially longer.

This project was developed separately from the existing paper repository. Its toolchain, dependency manifest and module-based audit pattern derive from gbodwin/paper-formalizations at `dc376e8efac8c1bc236abbe68d296060d7ba4142`. The [license](LICENSE) accompanies the reused code.
