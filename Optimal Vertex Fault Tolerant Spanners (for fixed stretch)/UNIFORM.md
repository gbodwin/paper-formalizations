# One lower constant fails for unweighted stretch-three edge-fault oracles

**Result.** For every sufficiently large integer h, fix f=h⁴. There is a deterministic oracle scheme for all finite simple undirected graphs with unit edge lengths whose bit budget satisfies b(n)² ≤ K h² n³ for **every sufficiently large n**. The constant K is absolute. The size threshold may depend on h. This gives O(h n^(3/2)) bits and removes the extra logarithmic term in the earlier proposal.

## What the statement means

In [arXiv 1710.03164v1](https://arxiv.org/pdf/1710.03164v1), printed page 3, lines 167–184, Theorem 5 specifies F ⊆ E and |F| ≤ f. The decoder may take unlimited time. Appendix C.3, printed page 24, lines 1750–1751, refers back to the spanner proof. A fault set chosen to distinguish two inputs must belong to both query domains to force different answers. This condition is essential in the rectangle argument below.

The precise strengthening at issue is Transfer.Uniform. An admissible b permits a bit string of length at most b(n) for every input on n vertices and a single reader for that vertex type and budget. The reader receives the string, two terminals and the faults. Its answer lies between the surviving distance and three times that distance, with infinity allowed.

    ∃ C ≥ 1, ∀ f ≥ 1, ∀ admissible b, ∀ M, ∃ n ≥ M, f n³ ≤ C b(n)².

The comparison uses natural numbers. Any strictly positive uniform lower coefficient in ordinary units would imply this inequality for some integer C by rounding its reciprocal square upward. Transfer.unweighted_oracle proves

    ∃ K H, ∀ h ≥ H, ∃ N b, Fits .edge 3 (h⁴) b ∧ ∀ n ≥ N, b(n)² ≤ K h² n³.

Given C, choose one h ≥ H with C K < h². Then C b(n)² < f n³ on the entire positive tail for this **one fixed f**. The ratio b(n)/(√f n^(3/2)) is bounded by √K/h. This proves Transfer.not_uniform. The fixed-f little-o lower bound in theorem5_real remains valid. Making the ratio arbitrarily small by changing h with C does not make it tend to zero in n for that fixed h.

No girth hypothesis or known host is assumed. This result concerns the unweighted, deterministic information model. The proof gives existence of encoders and readers by finite choices and distance comparisons. There is no verified executable or efficiency claim. The result gives no refutation for weighted graphs, k≥3, graph spanners or an interface accepting arbitrary failure labels.

**Distinction from an implementation.** As an informal effectiveness check on standard labels 1 through n, the reader and encoder can both search through the same finite list of encoding tables in length order up to the literal adjacency matrix. For each table, check all graph pairs sharing a string and every query legal on both. For each pair of compatible distances, the larger must be at most three times the smaller. These comparisons use natural distances or infinity. A literal table always works. Choose the first passing table and answer by the compatible maximum. This argument needs no numerical threshold and adds no input-specific advice if n and f are public. The Lean result itself concerns existence in Fits, with no formal computation model.

## From local records to one answer

Use the full ordered square X × X on n vertices, including both orientations and the diagonal. A residual set P of m positions describes which entries still need attention. The actual graph G is arbitrary on X, even outside P. A local code using b₀ bits settles a nonempty set Z ⊆ P common to its entire code class. For two graphs G and G′ with this code and any legal deletions in G, each surviving edge of G in Z has a walk of length at most three in G′ after the same deletions. This is Transfer.Settled.

Choose one such Z for each code, recurse on P minus Z and concatenate using the available budget. Unused indices can take any affordable Z since they impose no comparison. The exact proof counts the possible pairs of fields and embeds them into a fixed number of bits. Hence two equal strings have matching residuals throughout. Concatenate the replacement walks for every edge on a surviving path. For a query return the supremum of the distances in all compatible graphs for which its failures are legal. The true input is included and the comparison bounds every term, including for disconnected pairs. This gives one reader independent of the input graph. Below the threshold the construction uses the earlier all-graphs code.

## An integer budget with an absolute coefficient

Let s=⌊√n⌋+1, G₀=ns, L=2²⁰, a₀=262144, aᵢ=64ⁱa₀, a=a₃=2³⁶ and A=36a. For positive n we have n³ ≤ G₀² ≤ 4n³. Define

    Φ(m) = min(m,L h G₀) + ∑ᵢ₌₀ⁿ ⌊ A h min(m,L (2ⁱ)¹⁰ G₀) / (2ⁱ)¹¹ ⌋.

For m ≤ L h G₀ store the entries literally. Otherwise choose the first i with m ≤ L (2ⁱ)¹⁰ G₀. Since m ≤ n², i ≤ n. Writing u=2ⁱ, minimality gives

    h ≤ u¹⁰,      1024 u¹⁰ G₀ ≤ m ≤ L u¹⁰ G₀.

It suffices to settle Z at a cost satisfying b₀ u¹¹ ≤ A h |Z|. The ith summand alone drops by at least b₀, even after rounding down. Every other term is monotone. Each term is at most A h L G₀ / 2ⁱ. Therefore

    Φ(n²) ≤ (L + 2 A L) h G₀,      K = 4 (L + 2 A L)².

Neither the number of scales nor the threshold enters K. This dyadic sum replaces the proposed integral. The next steps prove the local estimate uniformly over every eligible u.

## Parameters and the order of thresholds

Write w(x)=⌊log₂ x⌋+1 for positive x. Put

    r=u¹²,   c=32a(f+1),   B=8+⌊s/(c r²)⌋,   D=r³ c B,   p=r² B,
    g=1+2rc,   T=u²⁰,   t=w(n)².

First raise the absolute threshold H. Because h ≤ u¹⁰, we may require u ≥ 1+128a, 8a w(r) u¹¹ ≤ r and w(T)⁴ ≤ u. For fixed h require s ≥ (8c)³. The scale inequalities imply m² ≥ 512 n³ T and m ≥ 2r. Also u¹⁰ ≤ s, so cubing gives 8c u⁶ ≤ s. Thus D ≤ 2u³⁰s and D n⁴ ≤ m³. When h⁴ < u⁵ we have g ≤ T and use the packing argument directly.

Otherwise u⁵ ≤ h⁴ and u ≤ h. Set Q=L h¹⁰(1+2h¹²c), d=Qs and J=c(Qh²⁰+2). Increase N(h) so that simultaneously for every such u

    w(T) T + w(n) 2f T² ≤ t,    g ≤ s,    m g ≤ n d,    2ᴶ t J ≤ s.

The first inequality follows by bounding T by h²⁰ and then taking w(n) large. The third follows from the cap on m. For the last one, J is fixed once h is fixed and every fixed power of the bit width is eventually smaller than n times any fixed positive coefficient. Since s ≤ c p, we have dT + 2ᴶ t J < J p. These conditions tolerate a very large threshold. No size is chosen separately for individual graphs or queries.

## A local rectangle record

In the case u⁵ ≤ h⁴, look for a T by t rectangle inside P in either orientation. Write U for its side of size T and W for the other side. Let q=u¹⁰, so T=q². Two labels in U are near if they have more than 2f common neighbors in the **whole input graph**. Test self-pairs too. Extract disjoint groups of more than q pairwise near labels until impossible. There are at most q groups. Record the assignment of each label to a group or the leftover set.

For each ordered pair in U, store all its common neighbors when it is not near, and an empty list otherwise. For each y in W store each group's number of neighbors of y. Also store every leftover neighbor of y near to all neighbors of y in U. At most q such labels exist by maximality. This costs at most

    w(T) T + w(n) 2f T² + 2 w(T) q t.

Suppose xy survives in G. A leftover x is either listed individually or y is on a stored common-neighbor list witnessing xy. Hence xy also survives in G′. For grouped x, if every neighbor of y in that group in G′ were deleted, they would all be neighbors in G by legality in G. Equal counts force the same neighbor set, contradicting survival of xy. Thus some group member z has zy surviving in G′. Nearness in G′ supplies a two-step walk from x to z since at most 2f middle labels are excluded. Transposed rectangles use reversed walks. These arguments permit overlap of U and W. Finally w(T)u ≤ h follows by taking fourth powers. The cost is at most 3 w(T) q t, so the required local estimate holds for |Z|=Tt.

## Packing ordered boxes

In all remaining cases choose a maximum-cardinality family S of distinct ordered boxes in P. A box has top row α,β and bottom row γ,δ on two distinct rows and two distinct columns. Assign roles 0,1,2,3 to β,δ,γ,α. A position in any one role has load at most D. A pair in specified adjacent roles has load at most p. Opposite positions already determine a box, as do three positions in distinct roles. We prove mD ≤ a₀ |S|.

Remove positions at load D in any role. At most 4|S|/D positions are removed, so losing at least m/2 suffices. Otherwise at least m/2 remain. Forbid equal positions on each axis, and forbid an ordered horizontal pair if saturated in the top or bottom roles. Apply the corresponding rule to vertical pairs in the left or right roles. Each position has at most g forbidden successors per axis since D/p=rc. Every box on remaining entries avoiding these conflicts belongs to S by maximality.

The ordered moment bound for M positions on v rows and z columns, with at most j forbidden successors per axis, gives at least M⁴/(8v²z²) allowed boxes when 2vj ≤ M and 8vz²j ≤ M². It counts allowed ordered horizontal pairs by a sum of squared row sizes, then pairs these by their column labels, discounting either forbidden vertical pair. Thus M ≥ m/8 suffices whenever the two inequalities hold, since D n⁴ ≤ m³ and 8⁵ ≤ a₀. For g ≤ T apply this directly with v=z=n and j=T, using m² ≥ 512 n³ T and m ≤ n².

In the remaining case no rectangle exists in either orientation. On either axis call labels of original degree at least d heavy. Their number times g is at most n by m g ≤ n d. If the positions still incident with heavy labels on one axis number at least m/8, restrict that axis to these labels and use j=g. The first moment condition uses g ≤ s and m ≥ 1024 ns. The second uses vz²g ≤ n³.

Otherwise remove both heavy portions. For each light row x its neighborhood in P has size at most d. A saturated vertical pair with another row forces at least p common columns, since the other column determines the whole ordered box for that role pair. Fewer than J rows can have overlap at least p with x. Indeed, among J such rows, columns of x meeting at least T of them number at most 2ᴶ t by absence of a rectangle, taking a union over subsets. Counting incidences would give J p ≤ d T + 2ᴶ t J, a contradiction. Applying the same subset count to the fewer than J rows, at most 2ᴶ t positions of x can have more than T forbidden vertical successors including self. Repeat on columns. These exceptional losses total at most 2ns. At least m/8 positions remain with both conflict degrees at most T. This completes the packing estimate.

## Three rounds and the last role

At the start of round i=0,1,2 the first i roles are certified edges for every graph sharing the record. Put Dᵢ=D/rⁱ. The pool has size at least mDᵢ/aᵢ. Each remaining role has singleton cap Dᵢ. Specified pairs of remaining roles have cap r^(2−i)B, and a certified role paired with a remaining role has cap 2r^(3−i)B. No bound is needed on two certified roles.

Scan P in a fixed public order for role i. Start with an empty selected pool. Give it the next caps, treating role i as certified, and total cap mDᵢ₊₁. Call a box available if unselected and each cell containing it is below half its next cap. At position x, take all available boxes with x in role i if x is an edge and the group has size at least ⌊Dᵢ/(4aᵢ)⌋. Record just the set F of positions taken. Replaying these choices in public order reconstructs the pool.

Every cell in the old pool has at most r times its next cap. A single group contributes at most half a new cap. For the total use m ≥ 2r. For a singleton and a newly mixed pair use the old two-remaining cap, which is at most half the next singleton cap and exactly half the new mixed cap. Other pairs fix three roles when combined with the scanned position, so even the relaxed bound of four occurrences suffices since B ≥ 8. Each box belongs to at most eleven cells counting total, singletons and pairs.

Every admission adds at least Dᵢ/(8aᵢ) boxes. Thus r|F| ≤ 8aᵢm. At termination, the set Z of positions still having at least the threshold number of available boxes consists entirely of absences. Availability only decreases and an admitted position lost all its available boxes. A cell reaching half its cap blocks at most 2r times its selected load. If the selected pool is U, the old size is bounded by

    |Z| Dᵢ + m ⌊Dᵢ/(4aᵢ)⌋ + (1+22r)|U|.

Consequently either m ≤ 4aᵢ |Z| and we settle those absences, or mDᵢ₊₁ ≤ 64aᵢ |U| and the next round applies. When a continuation is needed, every graph with that record satisfies its certified-edge condition.

After three transfers, summing role 3 loads gives at least m/(2a) positions each in at least D₃/(2a) boxes. For each such position (x,y), every box provides a walk x–v–z–y through the three certified roles, traversing role 1 in reverse. A single unordered fault affects at most 3·2·2B boxes for this position, allowing both orientations of each certified role. Even overlapping row and column labels are covered. Since 24afB < cB=D₃, at least one walk survives. This settles all those positions.

## Encoding the selections

Set ℓ=u¹¹ and b₁=⌊2m/ℓ⌋+1. The number W of subsets F with r|F| ≤ 8aᵢm obeys W^ℓ ≤ 2^(2m). To see this put b=2^w(r) and j=min(m,⌊8aᵢm/r⌋). Weight each subset by b raised to the size of its complement. Then W b^(m−j) ≤ (1+b)^m. We have (1+b)^ℓ ≤ 2 b^ℓ since 2ℓ ≤ b, and b^(jℓ) ≤ 2^m by the width condition. Raising the count to ℓ and cancelling proves the inequality.

Thus each of three fields costs at most b₁ bits, including allocated space on early exit. The settled set has size at least m/(4a) in every case. Since ℓ ≤ m, we get 3b₁ ℓ ≤ 9m ≤ 36a |Z|. This proves the local estimate and completes the budget argument.

## Verification guide

The mathematical extension is separate from the paper's fixed-f result. The 47 prior proof modules remain unchanged, including the historical description of LocalBounds as unresolved in Protocol. The new proof of that exact condition is in Uniform.lean under the name FixedStretch.Transfer.localBounds. No axiom postulates the local estimate.

| Files under FixedStretch | Proof obligations |
|--|--|
| Protocol, Compression | Local composition, common reader and target quantifiers |
| BudgetSum, Tail | Integer bands, deduction, geometric sum and all-size budget |
| PatchCode, PatchPrice | Full-graph lists and counts, legal queries, either orientation and cost |
| Panels, Maximal, Shares | Ordered roles, saturation, overlap injection and conflict degrees |
| Wedges, Patches, Lights, PackCore | Moments, exceptional positions, heavy labels and density |
| Transfer, Contraction, Round | Reproducible selection, loss, progress and subset count |
| Cells, Cascade, LastRole, ThreeRounds | Cap checks, conditional records, surviving walks and three transfers |
| PayPack, Numeric, Thresholds, Uniform | Parameter instantiation, absolute and per-h thresholds, unconditional conclusions |

The separate consumer in checks/Fidelity.lean exposes the reader, actual-edge failure set, bit list, unit distances and order of quantifiers. Another contract derives the strict tail violation for arbitrary C from the negated statement. The recursive audit allows only propext, Classical.choice and Quot.sound. Fresh replay uses Lean's own kernel. The initial checks were followed by a separate automated review of this result. Human peer review is not claimed.

The small Python tests give additional diagnostics. They cover ordered counts, 512 three-round inputs, 31,500 terminal path checks and 612 maximal packing examples. The original transfer tests retain illustrative caps. The separate account_test.py tests 1,000 integer budgets, 3,875 deductions and 12 larger parameter examples for the new proof. It substitutes proven threshold inequalities for the largest terms in the small-u case. It does not construct an entire example beyond the eventual threshold. None of the tests supplies a premise.

A separate test of the one-sided rectangle fields enumerates all 32,768 simple graphs on six vertices, with an overlapping row and column set. It obtains 14,967 records and checks 5,328 missing-edge replacements, including 160 cases where the failure belongs only to the source graph. A seven-vertex negative control takes a clique on labels 0,1,2,3,5,6 and attaches label 4 only to 0 in one graph and only to 1 in the other. The two local records agree for rows 0,1,2,3 and columns 2,3,4. Deleting {1,4} isolates 4 in the second graph and leaves {0,4} intact in the first. This would break the local guarantee if arbitrary deletions were required. The deletion is illegal in the first graph.
