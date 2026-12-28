# Scope and correction log

These decisions concern [arXiv:2102.10174v4](https://arxiv.org/pdf/2102.10174v4). Page numbers count physical PDF pages. The integrated proof snapshot is `9fb7f8b143836e8f7e89c703630bfef21093c050`. Earlier supplemental checks refer to `3fa92a07eeba00814aec020de952a307cfcba5e4`. The paper and earlier receipts remain unchanged.

## Observation 1(a)

**Printed proof and approved correction.** [Appendix B, v4 PDF p. 24](https://arxiv.org/pdf/2102.10174v4#page=24) states depth(f,d) = O(d). The proof writes depth(f,d) = d + depth(f−1,√d) ≤ 2d in its recursive step. The recurrence holds. The last inequality fails at f=3, d=1, where the depth is 3. Under the approved case split, depth(f,1) = f. For d ≥ 2 the bound remains depth(f,d) ≤ 2d on the admissible domain. This preserves the asymptotic statement for fixed f.

**Domain.** Take f ≥ 1 positive integral levels. Their widths are positive integers d₁,…,d_f with d₁=d and dᵢ=(dᵢ₊₁)² at every recursive step. Equivalently, the last width is a positive integer t and d=t^(2^(f−1)). This includes every positive d at f=1. For d=1 all f entries are one. For d ≥ 2 the last width t is at least two, exactly the hypothesis of [widths_depth](AppendixCounts.lean#L144). The graph representation itself accepts arbitrary lists. The restriction concerns the numerical bound on the recursive construction.

**What Lean checks.** [uniform_path_length](AppendixTree.lean#L286) gives the sum of the widths for each leaf. The external check DepthAudit.observation1a in depth-review/Depth.lean proves that a leaf exists and that the finite graph distance to every leaf equals this sum, with both numerical cases above. IndependentDepth.all_terminals checks the same claim at every represented terminal. For comparison, taking floor roots at d=2, f=4 gives [2,1,1,1], total 5 > 4. DepthAudit.floor_example checks that this list is outside the exact domain and that the finite distance is five. No floor-root extension is asserted.

The proof snapshot, equal-depth result, Theorem 27 and distributed bounds remain unchanged. These external checks import the integrated project at 9fb7f8b. The companion distributes them separately together with their replay instructions.

## Observation 1(c)

**Printed and verified.** [Appendix B, v4 PDF p. 24](https://arxiv.org/pdf/2102.10174v4#page=24) prints “N(f, d) = 2f · d²”. Read this as “N(f, d) ≤ 2f · d²”. This is a typographical correction under the author's standing authorization. The proof ends with that inequality. The one-source and multiple-source size arguments on [p. 25](https://arxiv.org/pdf/2102.10174v4#page=25) and [p. 26](https://arxiv.org/pdf/2102.10174v4#page=26) require only an upper estimate. No equality receives verification credit. At f=1 the base graph has 2d + d(d−1)/2 vertices. For d=2 this is five, whereas the printed equality gives eight.

**Base count immediately before Observation 1.** The printed line N(1,d) = 2d + d² ≤ 2d² also overcounts. The d branches have d−i interior vertices each for i from 1 to d. The spine and the terminals together contribute 2d. Thus N(1,d) = 2d + d(d−1)/2 ≤ 2d² for positive d. At d=1 the actual count is two, while the printed middle expression is three.

**Separate counting errors in the proof.** For f ≥ 2, “yielding d · N(f, d)” should read “yielding d · N(f−1, √d)”, as in the very next formula. Each of the d copies already includes its root. Connector i has d−i+1 edges and d−i internal vertices. Outside the copies, the spine plus the interiors therefore contribute d + ∑ᵢ₌₁ᵈ(d−i) = d(d+1)/2 ≤ d². The phrase “of total d² vertices” is inaccurate as an exact count. It also cannot be used as a bound on a sum counting the child roots again. The printed recurrence with “+ d²” must use ≤. For example, at f=2 and d=4 the count is 4·5+10=30, whereas 4·5+16=36. The induction remains the same. Substituting the child estimate gives d·2(f−1)·d + d² = (2f−1)d² ≤ 2fd².

**Lean scope.** Write f=k+1 and d=t^(2^k) for integral t ≥ 1 so that every required square root is integral. No rounding convention is assumed. [nodes_bound](AppendixCounts.lean#L33) counts proper prefixes and bounds the union. [widths_vertices](AppendixCounts.lean#L94) gives the stronger (f+1)d² upper bound. Since f ≥ 1, this implies the corrected estimate even at t=1. The statement applies to the actual finite node set. [Theorem 27](Refinement27.lean#L232) uses this stronger estimate under its own choice of t. The proof does not need the printed equality, and the exact-order proof also handles f=0 separately from the positive-fault statement here.

## Authorized typo in Appendix B

[Lemma 38(2), p. 24](https://arxiv.org/pdf/2102.10174v4#page=24) fixes the target zⱼ,ᵢ. Write L(k,ℓ) for the label of zₖ,ℓ.

* Printed ranges, transcribed in the paper's index order, are ⋃_{i≥j} L(j,i) ∪ ⋃_{k≥j, all ℓ} L(k,ℓ). The first range binds the target index again. The second includes every earlier leaf in copy j.
* Corrected ranges are ⋃_{ℓ≥i} L(j,ℓ) ∪ ⋃_{k>j, all ℓ} L(k,ℓ). The target path survives deletion of the whole union, including its own label.

For the second leaf of a copy, the printed second union includes that copy's first label. Part (3) requires that very label to cut the path. The corrected ranges use exactly the complement of the earlier labels in part (3). The induction compares copies first and leaves within a copy second.

[Suffix38.lean](Suffix38.lean) enumerates the leaves, filters by rank and checks both directions of membership, the surviving walk and finite reachability. Zero-based ranks preserve both comparisons. The external review separately enumerates the two ranges and checks equality of the actual failed-edge sets, including after collapsing repetitions and opposite orientations. This is a tree statement. The terminal-label convention and integer widths are documented separately in the new construction.

## Approved domains and representations

| v4 location | Printed scope or omission | Checked reading and reason |
|---|---|---|
| Theorem 11, p. 8 | A surviving middle edge for every pair | Distinct endpoints connected after deletion. Both optimal factors are universal. On the diagonal the empty path is optimal even when the only edge of K₂ fails. |
| Theorem 21, p. 11 | An arbitrary set of paths | A nonempty family with distinct unsigned incidence vectors. Reversal of a single edge always ties under unsigned weights. Fixed ordered endpoints and simple paths suffice. |
| Lemma 32, pp. 17–18 | The size formula allows f = 0 if unqualified | Use f ≥ 1 and 1 ≤ σ ≤ n. A singleton demand has an empty zero-fault preserver, so the zero-fault formula could force an empty spanner. The positive-f proof gives at most g + ⌊2fn²/σ⌋ edges. |
| Theorems 3 and 29, Algorithm 1 | The output representation is implicit in the time bound | Store defaults and exceptions. All queried distances, including disconnection, are exact. The preprocessing bound charges O(σm + σ² n log(n+1)) visits with exact unit-cost arithmetic. Explicit expansion writes σ²m entries. The word model has a separate high-probability guarantee. |

## Corollary 22, pp. 11–12

The printed n^(f+2) count gives 64 trials on K₄ at f = 1. Distinct ordered endpoints alone give 12·7 = 84. The verified count is at most n²(m+1)^f, using sorted edge IDs padded to length f. Opposite arcs receive opposite perturbations from one draw. Three possible coefficient classes give at most three pairwise crossings per coordinate. The failure bound per family is 3m/R for R consecutive integer values.

For n ≥ 2, f ≥ 1 and fixed confidence exponent c, use b = 1 + (2 min(f,m)+4+c)(⌊log₂ n⌋+1) independent bits per edge and R = 2^b. The cap drops no fault set. The denominator 2^(b+⌊log₂ m⌋+2) exceeds 2mR. Thus a simple path's total shift has magnitude below 1/2. The printed bound below 1/(2n) for the entire path does not follow from the per-edge scale. The integer comparison preserves hop order. SamplerSetup.corollary22 proves simultaneous failure probability at most n^(−c), polynomial bit-operation cost on every tape and at most (40+4c)f⌊log₂ n⌋ bits per edge including the denominator. For n ≤ 1 there are no edges. No downstream fault budget, success exponent or asymptotic representation bound is reduced.

## Distributed checks, pp. 18–19

* Lemma 34 now requires hop-preserving tiebreaking weights on a common fixed-point scale with polynomially bounded integer numerators. The tie choice is unique. If each numerator is nonnegative and below 2^b, a simple shortest path needs at most b + L accumulator bits, where L = ⌊log₂ n⌋+1. The parent is identified by the receiving port. CoreWire.lean bounds the source, hops and scaled distance packet by 2⌊log₂ n⌋+4 plus the accumulator width. The predecessor rule, O(D) rounds and one broadcast per oriented port are unchanged.
* For one-fault weights and confidence exponent r, the smaller endpoint sends one word of 2+(6+r)L bits per edge in one round after naming. Both endpoints use the same power-of-two scale computed from n. The accumulator uses 2+(9+r)L bits. CoreLocalWeights.lean verifies the scale and failure count. CoreSetup.lean verifies local reconstruction.
* **Theorem 35 is a cited external dependency.** The paper cites [Ghaffari, Near-Optimal Scheduling of Distributed Algorithms, PODC 2015, Theorem 1.3](https://groups.csail.mit.edu/tds/papers/Ghaffari/PODC15-scheduling.pdf#page=4). The general theorem receives no Lean proof credit. The archived declaration `Schedule.theorem35` covers a bounded implementation only. The source-job application below has its own proof using that implementation.
* [Ghaffari, PODC 2015, §§2.1 and 4.2](https://groups.csail.mit.edu/tds/papers/Ghaffari/PODC15-scheduling.pdf) assumes local causal jobs with fixed random inputs, known constant-factor estimates of dilation and congestion, and unique job IDs from a polynomial-size range. Advance knowledge of traffic is unnecessary. The Lean scheduler also uses m,d,C ≤ n^a for fixed a, with m the job-ID range. Only the ID condition is explicit among those polynomial bounds in the cited sections.
* **Lemma 36 is verified for each fixed source set S.** It uses n possible source IDs. Each processor needs its own source bit. Inactive IDs are silent. The aggregate load per directed port is at most σ, or at most 2σ across an undirected edge. The existing startup supplement learns the count from those bits. For connected networks with n ≥ 2, unique short IDs and true diameter D, startup takes at most 28D+3 rounds and yields a common d between D and 4D, with d ≤ n³. The scheduler needs O(d log² n) setup and O(σ+d log n) execution. The checked output consists of local parent choices. At most σn selected arcs preserve every source-pair distance simultaneously under all legal sets of at most one edge failure. Both-endpoint notification and simultaneous guarantees across source sets belong to the separate direct pipeline proof. Using exponent c+1 for both the weight draw and conditional scheduling gives total failure at most n^(−c). [Schedule36](Schedule36.lean) and [Application36](Application36.lean) verify the interfaces, output and product bound. Naming, counting and the scheduled run are separate Lean statements. No initial list of sources is assumed.

## Theorem 27 · New proof

**Approved construction and proof correction.** The [statement on p. 14](https://arxiv.org/pdf/2102.10174v4#page=14) is unchanged. The following proof additions are separate from the Lemma 38(2) typo. [Refinement27.lean](Refinement27.lean) at `2f724d5431e9381eba2fe1b728c3a7467302a322` imports the frozen DirectedOverlay library.

**Single-source discrepancy.** On [p. 23](https://arxiv.org/pdf/2102.10174v4#page=23) the spine has d vertices, branch i has d−i+1 edges, and only indices i<d receive a successor-edge label. [Page 25](https://arxiv.org/pdf/2102.10174v4#page=25) connects the final spine vertex directly to all targets. At f=1, n=16, d=2, with the spine intact, the route u₁→u₂→x has two hops. The prescribed route u₁→u₂→z₂→x has three. No choice among equal-hop paths can force the latter. In general these two lengths are d and d+1. This refutes the stated forcing step with the intact spine, without ruling out other failure sets or disproving the existential theorem.

The extra v* occurs in the single-source vertex union and χ=n−N(f,d)−1, with no incident edges specified there. Earlier multiple-source paragraphs in [v1, p. 19](https://arxiv.org/pdf/2102.10174v1#page=19), [v2, p. 19](https://arxiv.org/pdf/2102.10174v2#page=19) and [v3, p. 20](https://arxiv.org/pdf/2102.10174v3#page=20) explicitly put v* between the spine ends and X. This does not establish the intended single-source graph. The [v4 multiple-source paragraph, p. 26](https://arxiv.org/pdf/2102.10174v4#page=26) describes X joined to leaf sets only. The existing [Lean adjacency](LowerGraph.lean#L16) since `876aa50` follows that paragraph even at σ=1. It has neither the direct shortcut nor an extra hub. [The tight-path proof](LowerGraph.lean#L100) requires first entry into X at x. The approved construction uses the p. 26 graph also at σ=1. Relative to the p. 25 text, it removes every direct edge (u_d^f,x) for x∈X, omits the unused v* and assigns all remaining vertices to X. For a positive-depth single copy this makes χ=n−N(f,d). No change to Lean adjacency was needed. All checks below concern the leaf-only graph.

**Printed argument.** [Page 25](https://arxiv.org/pdf/2102.10174v4#page=25) gives the bridge weight (λ−j)/n⁴, zero at j=λ, and also describes the weights as lying strictly between 1 and 1+1/n². Uniqueness for the displayed root-to-X queries alone leaves other demands and failures unspecified. [Page 26](https://arxiv.org/pdf/2102.10174v4#page=26) uses the decreasing order W(z₁,x) > ⋯ > W(zⱼ,x). Figure 3 on p. 27 says increasing. We follow the displayed decreasing order. The prefix of reachable leaves refers to tree paths before the first bridge. Traversing X can reconnect leaves in the full undirected graph.

**One order for all queries.** For λ leaves per tree, let M=nλ. Every tree edge has penalty zero. A bridge from one-based leaf j has penalty λ−j in either direction. Fix a covering list E of undirected edge identities once. A traversal contributes the sum of 3^i over its matching list positions, counting i from the right starting at zero. For a route P write T(P) for their sum. Minimize

    3^|E| · ((M+1) · hops(P) + penalty(P)) + T(P).

All edges have positive score. For simple paths the penalty lies in [0,M] and twice the absolute value of T is below 3^|E|. Therefore [the ordering](Refinement27.lean#L36) first minimizes hops, then bridge penalty, then T. The ternary digits identify the undirected edge set. A simple path with given ordered endpoints is determined by that set. Additivity and uniqueness give subpath consistency, since a cheaper or equally good different segment would contradict the optimum of the whole walk. Deleting unused edges leaves the same optimum. Reversing a route preserves its score. For the directed version orient every edge up one level. If an upward route exists, every shortest surviving undirected route must increase one level at every step. Hence it is legal for the directed query and the same score has a [unique directed minimum](Refinement27.lean#L103). Only upward arcs can fail.

**Strict selection.** At each recursive level the witness cuts the next spine edge if one exists, taking no fault there on the last branch. Thus at most f real edges fail. The designated path to leaf j survives and reaches x in exactly the level difference. Equality forces every competing shortest walk to stay inside that same copy until its single final bridge. This rules out detours via X and other copies. Its leaf index is at most j by tree survival. Equality gives the identical path by tree uniqueness. Any different shortest route therefore has [strictly larger penalty](Refinement27.lean#L58), independently of T. Injectivity of the bridges yields a lower bound for the actual selected overlays. No claim about every possible preserver is needed.

**Exact orders.** Write A=2^f and B=f+1. When σ>0 and 2σB≤n use the greatest integer t≥1 with 2σBt^A≤n. The widths are t^(2^(f−1)), …, t, with an empty sequence at f=0. Each tree has t^(A−1) leaves and at most Bt^A vertices. Put every remaining vertex in X. If 2σB>n, use a complete bipartite graph with min(σ,⌊n/2⌋) roots and extend the sources to cardinality σ. For σ=0 take n outside vertices and no sources. These are witness choices for this theorem. They neither assert the equality in Observation 1(c) nor resolve all printed label conventions.

For every n≥2, 0≤σ≤n and f≥0, [Both](Refinement27.lean#L117) gives two schemes from one order with the required properties, exact sizes and at least m edges or arcs apiece. [Theorem 27](Refinement27.lean#L272) proves n^(2A−1)σ ≤ (C_f m)^A with C_f=4B(6B+2^(A−1)2^A). Taking the positive A-th root gives the claimed Ω(n^(2−1/A)σ^(1/A)) for each fixed f. This proof makes no assertion about randomized perturbations.

The root module now imports Refinement27, Suffix38 and Application36, which brings in Schedule36 and Startup. The latter comes from the frozen review. The archived external checks retain their historical names and dispositions. From the integrated checkout with the pinned dependencies, run

```bash
lake --no-cache --wfail --no-ansi build RestorableShortestPaths
lake env leanchecker -v RestorableShortestPaths
lake env leanchecker -v --fresh RestorableShortestPaths
```

## Reproduce the earlier scope supplement

Use the two archived audit tarballs, the built clean 3fa92a0 checkout and the pinned Lean 4.34.0 binaries. Extract the earlier supplement at 458b2b8 and run its external script from the checkout, with a fresh output directory outside it.

```bash
bash ../supplement/checks/replay_scope.sh ../audit-c9d07df.tar.gz ../audit-3fa92a0.tar.gz ../scope-run
```

The script compares the 270 reviewed signatures and all 35,650 declarations in their dependency closures. It checks the three-axiom allowlist, rechecks Startup from the audit archive, compiles the new external tests with warnings as errors and replays each module with leanchecker. The checker uses Lean's own kernel implementation. The separate review bundles include exact inputs and replay instructions.
