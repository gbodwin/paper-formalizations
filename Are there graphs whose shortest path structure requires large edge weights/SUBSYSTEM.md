# Definition 1.2 and the pointwise interpretation

Source is Bernstein, Bodwin and Wein, arXiv:2308.13054v4, 27 June 2025. Page numbers below count the PDF cover. Locations use pdftotext -layout, with line numbers restarting on each page.

## Source and scope

Page 3, lines 30–32 (printed page 2), after the formal main questions, reads

> We can now formally point out that these questions are complements: a graph G that resists a low aspect ratio shortest-paths preserver is precisely one that cannot be realized by a low aspect ratio graph.

Footnote 2 defines the system as **all** shortest vertex sequences. Definition 1.2 asks only that every shortest path in H be shortest in G. Thus H may discard ties. For the same support, equality of systems implies preservation, and a graph with no low-aspect preserver cannot have its full system realized at low aspect. The pointwise converse fails, even for polynomial budgets. This finding concerns the word “precisely” with the all-sequences reading. It does not contradict the overall answers to the two questions.

**Approved interpretation of the pointwise statement**

> A graph G admits a shortest-paths preserver of aspect ratio at most B precisely when, on the same vertex and edge sets, some weighting of aspect ratio at most B induces a shortest-paths system contained in that of G. In particular, nonexistence of such a preserver rules out realization of the entire system on that support.

The same-support equivalence is proved by Extra.subsystem, and Extra.complement checks the corresponding logical alternatives for any fixed budget. Extra.singleton proves that a unique original optimum at each reachable pair suffices for full preservation. Greg Bodwin approved the subsystem interpretation. The wording above records its mathematical content. Footnote 2 still defines the entire original system. The six numbered theorems and eleven numbered lemmas are unchanged. None uses the disputed converse.

## Counterexample and proof

Take N+1 directed triangles on 3(N+1) vertices, indexed from 0 through N. Use the alternating orientations and matching edges of §2. Give every crossing cost 1. At level i give every triangle edge cost 2^(N−i) in G and N−i+1 in H. These new costs produce ties in the alternating triangles from §2. Every H-shortest path is G-shortest and H has aspect N+1. On the same support **every** weighting retaining all G optima has aspect at least 2^N. This applies to full equality in particular. See Split.separation.

For a direct check, fix a destination in level j. A path from level i ≤ j must pay for j−i crossings. For i = j the remaining optimum uses 0, 1 or 2 cycle steps. For i = j−1, the three possible targets are reached by crossing alone, taking a step in level j and paying its edge price p, or taking a step before crossing at price q. Here p ≤ q ≤ 2p. At any earlier level, taking a cycle edge costs strictly more than q. Crossing immediately is therefore forced. Each locally optimal H step is optimal in G, where q = 2p. The Lean proof uses costs to the target as labels, with a tight continuation whenever needed. A positive tight route has strictly decreasing labels, hence cannot repeat a vertex. Transfer of optimality from H to G follows by induction, including the tied case. Reflection of alternate levels accounts for the doubling permutation in Lean.

In G the red and blue alternatives on adjacent levels tie. Keeping the three blue paths shortest forces each cycle total to be at least twice the next, by Lemma 2.2. Hence the exponential bound holds for the full system despite the linear preserver.

Allowing another support on the same labelled vertices does not rescue the biconditional. If weights on that support have maximum M and aspect r and realize all G optima, use those weights on shared arcs, and charge (n+1)M for missing arcs of G. Any original optimum can be copied, and its new cost is at most nM by simplicity. A route using a missing arc cannot beat it. The resulting aspect is at most (n+1)r. Consequently every full realization has (n+1)r ≥ 2^N. Extra.pointwisePolynomial proves that for any fixed C > 0 and natural d, all sufficiently large N require r > C n^d. Extra.systemClasses separately gives the proper-subclass result of §1.4 for every sufficiently large size, in both directed and undirected settings.
