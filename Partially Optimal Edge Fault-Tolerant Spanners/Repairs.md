# Repair register for 2102.11360v1

Line references use the pinned reader extraction. See the [author correction crosswalk](Author.md) for the proof declarations.

## L410–425 · Decision test

**Original.** The prose asks for a deletion under which a non-strict upper bound holds.

**Lean treatment.** Follow Algorithm 1 at L414. Keep the new edge if some permitted deletion leaves its endpoints farther apart than (2k−1) times its weight.

**Reason.** The inequality in the prose can hold even when the edge is redundant. Two disjoint unit detours of length two suffice at k=2 and f=1.

## L487–506 · Equitable splitting

**Original.** The proof says splitting a high-degree vertex cannot create cycles.

**Lean treatment.** Keep equitable splitting. A new cycle projects to an edge-simple closed trail. Cut at the maximum and shorten the remaining walk to recover a simple cycle with the same maximum.

**Reason.** Two triangles sharing a hub can become a six-cycle. Its heaviest edge still has its blocking partner on the new cycle.

## L552–613 · Direct expectation

**Original.** The proof invokes a Chernoff bound on surviving blocks and subtracts exactly one edge per block.

**Lean treatment.** Use p = 8k/d. The expected cleaned edge count is at least 3nk. Every cleaned graph has at least its edge count minus kn unblocked alternating trails, giving expectation at least 2nk.

**Reason.** Blocks can share their first edge. Their joint survival probability can be p³ and deleting their common edge costs only one edge.

## L515–529, L617–637 · Boundary conventions

**Original.** The weak path lemma uses only an edge threshold. The maximum-edge discussion includes lengths up to k.

**Lean treatment.** Require a positive vertex count and use maxima only on nonempty paths. Empty subpaths have their own counting case.

**Reason.** The zero-vertex graph meets a zero threshold without giving an edge. An empty edge list has no maximum.

## L900–931 · Polygon repair

**Original.** Successive distinct points need a common line. The wording permits reusing a line.

**Lean treatment.** Require pairwise distinct line witnesses as well as pairwise distinct points around a polygon.

**Reason.** A single line through two points would otherwise give a forbidden 2-gon. A simple cycle in the incidence graph visits distinct vertices on each side.

## L948–957 · Rounding

**Original.** The proof treats the two copy counts as integral, describing the effect as lower order.

**Lean treatment.** At scale q use a = ⌊√(f/q)⌋ and b = qa. Check qa² ≤ f ≤ 4qa² explicitly.

**Reason.** At f = 2q the ideal value of a is √2 at every scale. Rounding to 1 is a constant relative change. Constant factors suffice for the claimed asymptotics.

## L397–399, L888–895 · Parameter scope

**Original.** The larger lower bound is described for f growing at least as fast as the eleventh root of the vertex count.

**Lean treatment.** The approved Theorem 2.1 range uses f ≤ N and includes fN. The broader uniform limit is f = O(N). B.1 asks only for the leading term, valid through f = O(N²).

**Reason.** At f=N² the first term has order N², while fN has order N³. A simple graph cannot have that many edges. At f=N³ even the first term exceeds quadratic order. Use the final vertex count to evaluate each budget.

## L1030–1041 · Projection convention

**Original.** The repeated-vertex step refers to the original cycle after taking its image.

**Lean treatment.** Remove the distinguished edge and project its bypass. Shorten the projected walk to a simple path.

**Reason.** The simple cycle upstairs need not have repeated vertices. They can arise when distinct copies project to the same base vertex.
