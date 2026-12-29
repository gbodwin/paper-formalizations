# Final source ledger for arXiv 2102.11360v1

The line numbers below use the [pinned reader representation](source.json). The [statement map](Map.md) and [review](Review.md) cover the named results and their proof steps. The overview pass added three proof modules. The subsequent [author correction crosswalk](Author.md) adds the complete splitting and exact-rate arguments and the reverse raw size estimates. The 67 proof modules from the overview pass are unchanged.

## The two exact greedy rules agree

At L281–282 the comparison distance comes from the full surviving input. At L414 the comparison is the weight of the current edge. [Overview.lean](PartialEFT/Overview.lean) proves equality of the entire outputs in Graph.same_scan for every positive integer stretch, every natural fault budget and every common order refining the nonnegative weights. Ties, zero weights, infinite distances, and faults at the current edge in the overview test are included.

* A successful weight test uses faults among the earlier accepted edges. The new edge survives in the full input, so the input distance is at most its weight.
* If the weight test fails, every allowed deletion leaves a route in the current output of cost at most stretch times the new weight. This covers any surviving input route at least as costly as the candidate.
* Every edge on a strictly cheaper input route must be strictly cheaper than the candidate, hence earlier. Graph.prefix_bound applies the stretch guarantee for the earlier input under the same deletion. Taking the infimum covers all routes, including the case of an empty collection.
* This proves Graph.overview_iff on the actual prefixes. A least disagreement between scans would have identical prefixes. The conclusion concerns the specified common order, with no invariance across different tie orders assumed.

Arbitrary partial subgraphs would invalidate the comparison. Give a direct edge weight 7, two internally disjoint detours of lengths 2 and 6 and retain only the length-6 detour. At stretch one with no faults the overview would add the edge and the weight test would skip it. This state cannot be the scan prefix. At L285 the claim that girth can be three is witnessed by Graph.triangle_survives. A single fault at the other incident edge would isolate an endpoint of any omitted unit edge. This works at every positive k.

## What the structural argument would imply

L329–333 calls the observation at L369–402 an auxiliary result. Its precise conclusion is conditional. It neither excludes all structural proofs nor establishes the proposed structural estimate. The main EFT upper bounds do not imply that estimate. The estimate refers directly to an extremal function.

In [Structural.lean](PartialEFT/Structural.lean), gamma n k denotes the paper's γ(n,2k). High forbids a bypass of length less than 2k when any one edge is removed. Cutting a simple cycle at that edge gives such a bypass for cycle length at most 2k, and high_iff permits restricting the test to simple detours. Closing one by the removed edge reverses the argument. Realized quantifies over actual finite simple graphs. The edgeless graph supplies a lower candidate and injecting edges into endpoint pairs bounds the search by n². Theorems attained and maximal certify that the maximum exists and has a witness.

Write n for the desired high-girth order and N for the spanner input order. The argument uses N = nt and f = t² with 1 ≤ t ≤ n. Then N/√f = n exactly. With k fixed and odd, the following constants are independent of n and t.

1. Hypothesis asks that all sufficiently large inputs on this slice, with unit weights, have an EFT (2k−1)-spanner with m ≤ b(t²γ(n,2k) + Nt²). The hypothetical greedy estimate at L387 would suffice, since an existence claim on these inputs already suffices.
2. Hard asks for a unit-weight hard instance at every sufficiently large such pair satisfying n ≤ t^(2k). Every spanner there must satisfy f^⌊k/2⌋ N^(k+1) ≤ a m^k. Only the leading term is used. An arbitrary infinite sequence of hard pairs would not justify this premise. If one uses weighted hard instances instead, the upper estimate must apply to those same instances. The Lean implication uses the unit case throughout, as supplied by the construction here.
3. Set u = a(2b)^k. For every n above both input thresholds and u²2^(2k), choose the least positive t with n ≤ t^(2k). Then t ≤ n. For t > 1, minimality gives (t−1)^(2k) < n and t ≤ 2(t−1). Hence (ut^k)² ≤ u²2^(2k)n < n². The proof handles t = 1 separately.
4. Apply both estimates to the same graph and spanner. Odd parity gives 2⌊k/2⌋ + k + 1 = 2k. Cancelling the positive t^(2k) yields n^(k+1) ≤ a[b(γ(n,2k)+nt)]^k. If γ(n,2k) < nt then n ≤ ut^k, a contradiction. Thus n^(k+1) ≤ u γ(n,2k)^k.
5. Structural.implication produces Extremal k, a graph of girth strictly greater than 2k and the required density at **every sufficiently large target n**. Attainment matters here. The result is stronger in order coverage than merely producing arbitrarily large graphs.

For k = 7, n ≤ t¹⁴ implies N ≤ t¹⁵ ≤ t²² = f¹¹ and t ≤ n implies f ≤ N. Structural.hard_seven therefore follows directly from Incidence.all_orders with C = 1. Structural.seven has only the hypothetical upper estimate as its mathematical premise. There is no independent lower-bound hypothesis for this specialization. This is the conditional conclusion at L400–402. The [dependency inspection](verification/Dependencies.log) follows it through the exact-order proof to the actual geometric construction.

In the forward direction, Structural.via_moore at L387–390 takes g^k ≤ u y^(k+1) and m ≤ b(fg + Nf) as explicit inputs with y²f ≤ 4N². For odd k it concludes m ≤ 2bNf or m^k ≤ (2b)^k u 4^(⌊k/2⌋+1) f^⌊k/2⌋ N^(k+1). Structural.rounded derives the order condition from (y−1)²f ≤ N² for positive N and f ≤ N, covering rounding up as well as down. No Moore estimate is assumed in Structural.seven.

## The vertex-fault comparison

At L380–383 the paper makes a parallel observation about VFT. [VertexAside.lean](PartialEFT/VertexAside.lean) removes all edges incident to a failed vertex and compares surviving endpoints. VertexUpper uses the numerical estimate attributed to [7] as an explicit premise on orders N = nf with n ≥ 2 and positive f. VertexHard requires at least one such f per sufficiently large n, with a finite nonnegative weighted input satisfying the hypothetical lower bound. The order thresholds and constants are uniform. Structural.vertex_implication cancels f^(2k) between f^(k−1) N^(k+1) and a(b f²γ(n,2k))^k. This uses k ≥ 1 without a parity restriction.

The quotient restriction is essential to a plausible premise. At n = 1 the simple extremum is zero. Taking N = f arbitrarily large and retaining a single input edge would already contradict an upper bound of zero, even for the empty failure set. An independent source reviewer identified this issue in the first formulation. The corrected proof starts at target order at least two. Neither [7] nor the hypothetical hard inputs are imported as axioms.

## Disposition of the other passages

| Reader lines | Disposition |
|---|---|
| 1–184 | Motivation, definitions, comparisons and attributed results. The linear lower term and the regular-graph isolation argument at L160–162 are proved in Regular.lean. Table tightness at L147–153 retains its conditional readings and stated exceptions. |
| 185–256 | Graph.both and the work bound cover the original upper claims. The gap comparisons at L201–219 divide the displayed leading powers by the applicable lower powers. They inherit the cited hypotheses and require uniform constants for varying k. The log-scale observation is motivation for the parameter choice. Conjecture 1.5 is open. |
| 259–327 | The nonfaulty analysis, Moore estimates, earlier algorithms and earlier blocking-set barrier are background from named works. The extremum, exact greedy comparison and triangle are treated above. Strong blocking implies ordinary blocking by forgetting the maximum requirement. |
| 328–368, 475–485 | L351–358 is a heuristic with restrictions supplied in Section 4. The candidate bound concerns unblocked paths after pruning. The phrase “middle-heavy” at L359–365 cannot require two nonempty pieces. Weights 1,3,2,4 on a four-edge path satisfy Definition 4 and peak at the last edge. Peak.odd and Good.parts give the actual invariant, an odd prefix and a possibly empty suffix for lengths at least two. With maximum degree at most Dd the crude bound n(Dd)^k on all ordered k-paths and Lemma 4.4 give a fraction at least (c/(Dk))^k under its hypotheses. The formal proof uses the absolute count directly. |
| 369–402 | Conditional implications above, with the new k = 7 lower bound discharged. Historical assessments and the proposed structural bound itself are outside the theorem set. |
| 403–474, 1042–1072 | Both algorithm specifications, stretch proofs, ordered blocking witnesses, cut search and its polynomial work bound are checked. Enumerating fault subsets has exponential worst-case search space when f varies. The cited hardness discussion is not an unconditional time lower bound on every implementation. L425 uses the corrected test in the repair register. |
| 486–827 | The approved counting and dispersion proofs use both-role pruning, equitable splits, the projected trail, exact expectations, positive-length maxima and both orientations. The alternative omits splitting. See the detailed review for the false splitting assertion, correlated blocks, empty suffixes, path-count parity and constants. |
| 828–885 and illustrations | Bibliography, historical attribution and illustrations have no independent proof obligations. |
| 886–1041 | The [geometry review](Return.md), [sharp parameter review](Scope.md) and [eight notes](Repairs.md) specify line distinctness, girth, rounding, projection and both budget ceilings. The sharp theorem and its construction are preserved. |

## Checks and limits

The [crosswalk](verification/crosswalk.json) links the source claims to the proof files. The [independent finite checks](verification/overview_test.py) compare 73,728 pairs of complete scans, with 331,776 prefix comparisons, on all four-vertex graphs with edge states absent, 0, 1 or 3, both tie orders, budgets 0 through 2 and stretches 1, 3 and 5. They also enumerate the small extrema by cycles and check 600 integer scale cases. See the [output](verification/overview_test.log). They corroborate the interpretation independently of Lean.

A separate Codex reviewer examined the structural argument, scan induction and boundary conventions. The review is distinct from the finite tests and the fresh official-kernel replay. It gives no human sign-off or validation of bibliographic history. I found no remaining original theorem requiring an unacknowledged premise under the documented readings. The prose comparisons and counterexamples above are mathematical commentary unless tied to a named Lean declaration.
