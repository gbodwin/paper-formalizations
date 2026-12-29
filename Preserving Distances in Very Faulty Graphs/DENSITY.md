# A density obstruction for the sphere construction in B.8

**Earlier checkpoint.** ROUTING.md now proves the original near-full density with δ = 1/90000, using additional routing around this product. This note records the earlier specialization.

**Result.** No choice of canonical demands from the reviewed bounded-dimensional sphere construction attains the printed subpolynomial density loss when the terminal product is polynomially superlinear in the vertex budget. A related bound also applies to the integer encoding of the sphere directions in the cited appendix. This is a limitation of a construction. At that checkpoint the bound left other families open. ROUTING.md resolves the existential question. Both proofs of Theorem 3.6 are unchanged.

## What the manuscript asks for

In arXiv 1703.10293v1, reader L1805–1817, B.8 asks for some fixed δ > 0, n vertices, |S| of order n^(1/2−δ), |T| of order n^(2/3−δ), and |P| = |S||T| n^−o(1). All demands have distance L and all cross pairs have distance at least L. Assigned edge sets are disjoint. Removing the edges assigned to a demand raises its distance by at least n^δ. The independent-bit proof at L1818–1860 also needs the critical route of a retained pair to survive the other deletions.

Write p = |S||T| and m = |P|. Along growing sizes with 0 < m ≤ p, the near-full condition requires p^k ≤ n m^k eventually for every fixed positive integer k. This is `Density.NearFull`. The product has order n^(7/6−2δ). Obtaining a superlinear number of independent bits this way needs δ < 1/12. The printed existential lemma itself has no such restriction. The δ = 1/6 subdivision example in the earlier archive explains why these are separate questions.

At n = h^1902 with h ≥ 2^60, `Density.template` proves **n m^756 < p^756** for any subrelation of the canonical endpoint pairs indexed by the reviewed sources and targets. Thus m/p < n^−(1/756). Even changing the number and choice of directions on a single sphere cannot recover the desired density. `Density.sequenceLoss` refutes the power test for every such sequence, allowing the direction set, radius and subrelation to vary with the index.

The upper bound m/p < n^−(1/756) need not be sharp. The specific earlier choice has density Θ(n^−(45/317)). The new argument leaves room for better choices while ruling out a vanishing loss exponent.

## Why an interior junction matters

Combine both tracks into one integer vector of length 2D. Write x for its start, d for the direction and y = x + hd for its target position. Every designated pair has the same squared displacement r. The copy index is retained at every positive even layer. At the first such layer a vertex identifies the copy and x+d, hence the vector (h−1)x+y.

Suppose two active pairs (x,y) and (u,v) meet there. Then (h−1)x+y = (h−1)u+v. The two crossed squared distances sum to 2r − 2(h−1)‖x−u‖². For h > 1, if both crossed distances also have square r, the sources agree, and then so do the target positions. The copy label distinguishes coincident target positions in different copies. This is `rigid`. The crossed pairs only have to satisfy the sphere equation. They need not be active demands.

The zero test ‖x−y‖²−r = 0 has a bilinear representation with a = 2D+2 coordinates. Its two lists are (‖x‖²,1,−2x) and (1,‖y‖²−r,y). Here a denotes the number of coordinates in the test. The argument uses exact integer arithmetic.

## The finite counting argument

Suppose p ≤ b m for an integer b, and U labels suffice to distinguish two active pairs whenever both crossed tests vanish. Then `density` gives p ≤ (4b)^(a+2) U. There is no restriction on which incidences of the zero test are active.

First discard target columns of degree below |S|/(2b). At least |T|/(2b) columns remain. On these columns either the sources whose coefficient rows vanish already account for at least |S| times the number of remaining columns divided by 4b active pairs, or some nonzero source row has neighbors in at least a 1/(4b) fraction of the remaining columns. In the first case every crossed test between those pairs vanishes, so the labels are injective on them.

In the second case restrict to that source’s neighbors. Its dot product vanishes on all these columns. Pivot on a nonzero coefficient k of that row z, sending each row x to zₖx−xₖz. The k coordinate vanishes and the dot products on these columns are multiplied by zₖ. All zero tests, including crossed ones, are preserved exactly. Each restriction removes one coordinate, and the retained columns keep all their source neighbors. Induction gives the displayed bound. See `prune`, `eliminate`, `flatCount` and `bound`.

Take b minimal with p ≤ b m. For a positive integer l with n^(l+1) ≤ p^l, and U ≤ n, `loss` yields n m^k < p^k once n > 8^k, with k = 2(2D+4)l. This uses integer powers throughout. At the reviewed scales take D = 25 and l = 7, since 1902·8 ≤ 2217·7. Every fixed δ < 1/12 with the stated terminal orders eventually permits some fixed l by taking 1/l < 1/6−2δ.

`active` permits arbitrary injectively indexed terminal subsets and only counts distinct occupied first interior junctions. Each such junction uses at least one vertex of the incidence-clique construction. Unused ports, extra grid points, extension vertices and padding cannot improve the bound. The dimension may vary below a fixed cap B, replacing D by B. `gridDim` gives D ≤ B whenever a full position grid fits into n and n ≤ h^B. This includes the full-grid model with polynomially many layers. Without a full grid the proof requires a bound on dimension or the corresponding low-rank zero test.

## Can integer carries change the count?

Abboud–Bodwin, arXiv 1511.00700 Appendix, reader L1569–1599 and L1729–1738, encodes a direction by evaluating its digits in base Q = (h+1)M. For starts from 1 through Q^D, subtract one from every scalar location on the track and supply the D digits of the translated start. The positive direction digits stay unchanged. The two tracks have fixed combined squared direction norm. The Lean theorem takes these normalized embeddings and the scalar position readings as inputs. `pack_line` checks that evaluation agrees with scalar addition.

Raw digits xᵢ+jaᵢ can exceed Q−1, even when the direction digits satisfy aᵢ ≤ M. They are always below 2Q for j ≤ h. Record one bit per coordinate saying whether the raw digit is below Q. Equality of packed values fixes the least significant digit modulo Q. Its bit fixes the digit itself. Subtract and divide by Q, then repeat. This proves `recover_digits` even through cascades of carries.

Let c = 2^(2D). Clone each target into c colors and assign each demand to its actual final color. `massClone` proves that the number of active demands stays m. Attach the first interior color to each of the U scalar labels. The count becomes cp ≤ (4bc)^(2D+4)cU. Cancel c to get `scalarBound`. With D ≤ B and n sufficiently large, `Scalar.encoded` gives the same strict density inequality with k = 4(2B+4)l. The explicit thresholds are n > 8^k and n ≥ (2^(2B))^((2B+4)(2l+1)). At B = 25 and l = 7 this gives k = 1512. The same n = h^1902 and h ≥ 2^60 clear both thresholds. In a full scalar grid Q^D ≤ n, and Q ≥ h when M ≥ 1. Thus n ≤ h^B again bounds D by B. For a compressed scalar grid a uniform dimension bound is an explicit condition.

## Consequences and limits

The argument rules out a sharper count or a denser selection of these canonical pairs. Changing the number of copies, choosing subsets, suppressing empty junctions, and carrying out the bounded-dimensional digit encoding do not suffice under the stated hypotheses. The count precedes any choice of owned edges. It uses no deletion assumption.

The use of shared terminals is important. In the vector template each source has a distinct start and each target a distinct copy-position label. The scalar version has the analogous normalized indexing. The proof does not cover arbitrary average-free sets, general graph metrics, unbounded-dimensional compressed grids without a fixed cap, or demands unrelated to the canonical lines. It assumes that a first interior label retains the copy and both positions. It says nothing about which other graph families might achieve the full B.8 conclusion at small fixed δ.

**Minimal amendment for Theorem 3.6.** Replace near-full density by a lower bound m ≥ n^(1+ε) for some fixed ε > 0. Specify a surviving shortest witness for each retained pair after all other blocks are deleted. Keep the common cross lower bound, unbalanced terminal orders, polynomial gap and disjoint ownership. The precise proved instance in OBSTACLE.md has m = n^(1+45/1902) and δ = 1/1902. Its identified selectors already prove Theorem 3.6.

## Checks

The proof files are in Density under the namespace VeryFaulty.Unit.Density. The scalar results are in its Scalar namespace. A separate mathematical review checked the vector and digit arguments against the pinned text. The trace follows the new sequence and scalar bounds without either earlier proof of Theorem 3.6. The finite checks cover all 65,536 subrelations of a 16-demand common-sphere instance, independent intersection and pivot identities, and raw digit strings with and without overflow information. The digit tests cover 10,368 raw strings, 7,562 repeated values before adding bits, no repeated augmented values and 60,011 normalized positions. The finite checks exercise ingredients only. The scale conclusions use the Lean proofs.
