# Independent source-fidelity review

## Result for the integrated edition

The independent reviewer found no outstanding mathematical blocker within the approved scope. The review covered the original ICALP source, all 39 dispositions and 497 references in the frozen core map, the actual declarations and the material intermediate steps. The reviewer independently enumerated the example below and checked the exact 46-declaration addendum. A final read-only review matched Local18.lean and Approved.lean to their expected hashes and compared SCOPE.md and rows 18, 19 and 26 with the approved changes. The integrated map has 505 references. This is a distinct fresh-context agent assessment. No human certification is implied.

## Approved clarifications

**Lemmas 18 and 19, L462–472 and L500–514.** Let u be the last upper vertex and z the first lower vertex. Choose the two offshoot endpoints within the open interval P(u,z). If this interval is empty, retain the single crossing edge. Using the first and last offshoot vertices on the entire replacement may include later visits in its tree suffix.

A witness uses eight vertices s,x,y,z,t,o,p,b and undirected edges with weights as follows.

| Weight | Edges |
|---|---|
| 1 | sx, xy, zo, ot, pz, tb |
| 3 | yz, yt |
| 4 | xo, xp |
| 6 | sp |

Take S = {s,t}, Q = (s,x,y,t,b), and delete x. The upper set is {s}, the lower set is {y,z,t,b} and the offshoots are {p,o}. The unique replacement (s,p,z,o,t) has weight nine and four edges, exactly n/|S|. The endpoints p and o enclose z, a lower vertex. Hence the segment from p through o is not contained in the offshoots, and the prefix through o is not confined to the upper set and offshoots. The correct middle is [p], with crossing edges sp and pz and suffix (z,o,t). The general v20 proof already uses the local split in Crossing.crossPath, Offshoot.lemma18 and Assembly.group19. Its size bounds are unchanged.

The integrated certificate uses the numbering 0 through 7 in the order given above. Check18.partition verifies the heavy path, singleton branches and non-LCA failure. Check18.witness constructs the compatible unique refinement, intact tree and forced replacement. Check18.badRule checks the two failed global inclusions and the valid local middle.

**Section 3.1, L793–815.** Write s = |S|. Compared with applying the single-pair construction separately at cost O(n^(3/2) s), the printed O(n^(3/2) s^(3/4) log n) estimate improves the target exponent from 1 to 3/4 up to a logarithmic factor. The ratio to n^(3/2) s is O(log n / s^(1/4)). Thus the printed estimate guarantees strict little-o when s / log⁴ n tends to infinity. A fixed multiple of log⁴ n does not by itself yield that conclusion. No strict improvement at fixed target count is asserted.

Approved.printedThreshold checks the fourth-power inequality with arbitrary logarithmic factor L. If m⁴ ≤ C⁴ n⁶ s³ L⁴ and s > (kC)⁴ L⁴, then (km)⁴ < n⁶ s⁴ for n positive. Approved.printedComparison specializes to the floor of log₂ n and gives the eventual comparison for every positive integer k. The premise about growth applies only to this comparison. Theorem 26 retains arbitrary target sets.

The stronger formal estimates in Cyclic.theorem26 and Cyclic.theorem10 have no logarithmic factor. Local18.growing uses the latter to obtain strict little-o as s tends to infinity, even for both fault models at once. Local18.fixed shows why the numerical estimate alone cannot give a vanishing ratio at fixed s. It supplies no graph lower bound.

## Numbered source findings

The following grouped findings carry forward the reviewed core. References follow the file and declaration convention in map.tsv. The full itemized ledger is in SCOPE.md.

| Items | Review findings |
|---|---|
| 1–2, 11–13 | Basic.Preserves and Single.General include intact and single-fault queries, with exact reachability and threshold distances. Consistency.theorem11 constructs a consistent optimal selector. Separator.separator12 and Halving.partition establish the structural separator and the parent-relative halving partition with 1 + floor(log₂ n) intersecting paths at most. The runtime remains cited to [33]. |
| 3–6, 35–37 | OneLog.theorem14, Ties.two_terminals, Lower.subset_lower, Validation.singleton, DagSix.signedTwo and Signed.signed33 retain the upper bounds. Positive subset lower bounds use the approved 2 ≤ σ ≤ n, with exact zero edges at σ = 1. The separate-root result 35 starts at n = 2 and still allows a singleton target. Asymptotic.sequence5and6, sequence37 and the attachment proofs use exactly the stated rectangle premises and return exact output sizes. The DAG analogue in 6 is explicit. Hypothesis 36 uses a positive denominator. Hypothesis 4 includes the +1 and permits gap zero. |
| 7–10, 38–39 | MultiTarget.theorem7, SinglePair.theorem7_single and Cyclic.theorem10 preserve vertex and arc faults in one graph, including cycles. Conditional.theorem9 and theorem39 retain the directed hardness premise. Padding, recovery, Ordered.passes and Remarks.spineScale support the exact reduction, forced visits and spine length. |
| 14–23, 34 | Assembly15.assemble15, Random16.random16, Offshoot.observation17, Offshoot.lemma18, Assembly.group19, Exhaustive.exhaustive21, ListLeftovers.charge and Incidence.leftoverEdges support the selected unions and original rates. Keep the generating fault for classification, the local crossing above, and the head count for synthetic collisions. Paper23.paper23and34, Compute.theorem23 and Repair34.theorem34 preserve the rectangular rates and computability. Intact routes, BFS trees and the smaller base side are explicit. |
| 24–31 | Detour.lemma24, FitBands.weighted25, Cyclic.theorem26, ChosenTree.instantiate, Validation.repaired27, allCharged, localCompletion, Sampled29.sampled29, SinglePair.corollary30 and Many.theorem31 retain general directed scope. Under approved 27 every partial-detour vertex avoids the later subtree. Every selected replacement arc missing from the fixed initial subgraph has its head in the block region. Tails can lie outside. The 31-vertex refutation and all downstream bounds remain intact. |
| 32–33 | SlopeBound.not_linear rules out the unrestricted positive-weight linear claim. TreeConnector.lastConnector, Signed.signed32, signedJoint and Random33.signedSample support the approved weighted DAG scope, arbitrary labels, signed weights, both tree directions and a hop cutoff. No DAG restriction is propagated to the general cyclic results. |

Explicit hypotheses and conjectures are outside the unconditional results. Literature claims and cited external results remain external. The corrected numbered conclusions have no identified further internal assumption. Proved alternative arguments, counterexamples to printed steps, and qualifications are distinguished from literal validation of all prose.

## Verification boundary

The 217 unchanged core modules retain their strict build and kernel replay receipts. Both added modules passed strict compilation and fresh kernel replay against the matched core. The combined recursive audit admitted only propext, Classical.choice and Quot.sound across 3,654 declarations. The packaging check verified file identity and source locations without repeating the core build.
