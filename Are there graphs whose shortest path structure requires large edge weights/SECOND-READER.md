# Independent second-reader report

A separate AI agent received the pinned paper, proof checkout and review brief in a fresh context. The agent did not author the Lean files. This report summarizes that reader’s findings and the resulting changes. The independent review was read-only. The authoring agent ran Lean and the kernel replay. There is no human sign-off or separate proof kernel.

## Source and semantics

The reader matched all 33 files of the original checkpoint 3 archive to the staged content, verified the PDF extraction, read the 16 proof modules and audit driver, and checked the 37 register entries, 43 PDF locations and 38 original declaration references. The reader found no mathematical defect in the four definitions, six numbered theorems or eleven lemmas. Relevant conventions are finite simple paths, the direction of Definition 1.2, a literal quotient only on nonempty supports, and fixed αH and αG in Theorem 1.10.

The reader requested that Equation (3) appear explicitly instead of only as an intermediate inequality. Growth.equation3 now states it and Growth.grow invokes it. The reader rechecked the formula, its use, the 39 current declaration links and the 17-module audit list. Four unnumbered prose corrections are in CORRECTIONS.md. The original registers are retained for comparison.

## Footnote 3

The second reader independently enumerated simple paths by permutations for both C = 105 and C = 150. The directed minima were valid for every ordered pair. Summation failed only at the two orientations of the terminal pair. This invalidates the unrestricted summation step and leaves the existence implication intact.

The reader separately reviewed the new Perturb.lean, SHA-256 37a4eedac137905d7399c691633855360985573ad428b25bbcce0fa88ff88690. The finite perturbation is legitimate for ordered endpoints because paths are simple and support is a relation. Every strict comparison survives. Every distinct equal-cost pair is separated. A unique new optimum therefore selects one of the original optima. Reversal and summation preserve that selection under the stated hypothesis. Arbitrary unperturbed directed outputs have no such guarantee. The reader found no defect in the corrected reduction. Its conclusion preserves Definition 1.2 and does not promise retention of all original ties.

## Evidence

The reader inspected the preexisting replay and reran the standalone Python examples. The authoring agent separately checked the new Lean proof, the modified growth lemma, their dependencies and all theorem signatures. The final audit covers 494 declarations. The import closure of the paper results has 15 modules, excluding Ties and Perturb. The test suite includes the separate review_tests.py witness enumeration. No proxy proof or external graph theorem is assumed.
