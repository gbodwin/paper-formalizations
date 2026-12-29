# Near-full demand density in Lemma B.8

**The original density is attainable.** For arXiv 1703.10293v1 L1805–1817, take δ = 1/90000. Along an unbounded family of simple undirected unit graphs, the three exponents hold exactly. The proof also supplies the independent survival used at L1818–1839. See `VeryFaulty.Unit.Switch.lemmaB8` in Switch/Family.lean.

For parameters a sufficiently large, set h = (2a)^a, n = h^180000 and g = h². Then |S| = h^89998, |T| = h^119998, g = n^δ, |S| = n^(1/2−δ) and |T| = n^(2/3−δ). The number of distinct demands is |S||T| n^−o(1), eventually at least n^(11/10).

Every demand owns a set of edges. The sets are disjoint. Delete the union for any subset of the demands. Every S-to-T distance is at least L. Each retained demand is at distance exactly L, and each deleted demand is at distance exactly L+g. Take the empty set for the original graph and a singleton for the printed deletion property. Take all demands except one for a shortest witness that avoids all other owned edges.

This is an existence proof on a sequence, as in v1’s “a family”. The old Theorem 3.6 proofs still cover their stated size ranges. No inference from an unspecified positive δ to a superlinear count is needed here.

## The construction in one paragraph

Use the Abboud–Bodwin alternating product, long links, incidence cliques and canonical turns inside each of many disjoint copies. Each external terminal can reach more than one copy. A dense union of induced matchings makes the two endpoints of a demand agree on exactly one copy. Additional source and destination coordinates specify complementary parts of the direction inside that copy. Two stages of private paths keep the number of vertices below the budget. The new routing and counting argument is additional to AB16. The cited construction alone was not shown to have this density.

## One track

Let q = a·(2a)^34999. Let C be the box [0,q)^a and U the box [0,2q)^a. Choose |R| = q^(a−3) distinct vectors f(r) of equal squared norm in C. This is possible since (a q²+1)|R| < q^a. For each c in C form the matching of marks

`left(c,r) = c + f(r),    right(c,r) = c + (q−1)1 − f(r).`

If left(c,r) = left(d,u) and right(c,r) = right(d,v), adding the rearranged equations gives 2f(r) = f(u)+f(v). Equal squared norms force u = v = r, then d = c. In particular an endpoint on one side may have several choices of row, but a demanded pair has only one common row. This is the induced matching property in `Matching.build`.

Choose I and J of sizes h^9999 and h^24999. A track demand is (c,r,i,j). Its external marks are (left(c,r),i) and (right(c,r),j). A full demand consists of two independently chosen track demands. Its copy is the ordered pair of rows. Each endpoint is the ordered pair of its two external marks.

## Splitting the direction

Use two further equal-norm sets u(i) and v(j) in dimensions 103 and 253, both with side m = h^100. Their concatenation is a direction on one sphere. Embed R injectively as vectors w(r) in [0,m)^356, possible since |R| ≤ h^35000 ≤ m^356. Write w = (w₁,w₂). Within each copy take

`start(r,i) = (w₁ + g(m·1 − u(i)), w₂)`

`finish(r,j) = (w₁ + gm·1, w₂ + gv(j)).`

Here m·1 is the constant vector with all entries m. Adding g times (u(i),v(j)) to the start gives the finish. The start recovers r when i is given. Thus the copy and the two internal starts and directions recover the entire demand. Inside a copy the obstacle product uses g steps on each track and assigns its usual interior clique turns. Unused routes keep their turns. The route injection and the established uniqueness of turns give disjoint ownership. The existing `AB.repaired` applies to every simultaneous deletion mask inside this copy.

## How terminals reach the product

On either side an entry (c,r,i) or (c,r,j) has a mark as above and a key consisting of its row and its internal start or finish. From a pair of external marks, choose an entry with the first mark and pass to (first key, second mark). Now choose an entry with the second mark and go to the indicated product vertex using both keys. Each step is a private undirected path of length g+1. With two stages per side the common length is L = 2g(6g+2)+1+4(g+1).

The graph in the middle is a disjoint union. A walk there has matching row pairs at its endpoints. On a demand this forces both entries on each track by the induced matching property, even if multiple entries have the same key. This proves the required lower bound on all choices for those marks.

For walks that change their choices by backtracking, `Shell.bound` proves a one-stage bound. Suppose inner distances are at least l on all cross pairs and at least l+d on entries with the specified two marks, with d ≤ g. Give the chosen left mark cost zero and the other left marks cost d. On inner vertices use the minimum of l+d and all left entry costs plus walk lengths, shifted by g+1. Give outer right marks potential l+2(g+1), raised by d at the chosen mark. These potentials change by at most the length of each private path and by at most one across each inner edge. Interpolation proves the bound for every walk. Use d = 0 for separation and d = g for deletion, twice each. The canonical routes attain L when retained.

To give even deleted demands finite distance exactly L+g, attach one fresh hub on each side, join the hubs by an edge and use private paths of length (L+g−1)/2 to every terminal on its own side. The parity works since g is even. The truncated distance potentials extend across these paths with the hub potentials one apart. This fixed bypass preserves the lower bounds and attains L+g for every cross pair as a walk. See `Bypass.code` and `Bypass.path`.

## Counts

The two-track demand count is (|C||R||I||J|)². The terminal product is (|U|²|I||J|)², with |U| = h^35000. The exact ratio of product to demand count is (4^a q³)². For every fixed positive integer k, eventually 4^(2k) ≤ 2a and 35000·6k ≤ a. Thus (4^a)^(2k) ≤ h and q^(6k) ≤ h. The kth power of the ratio is at most h² ≤ n. This is the full power test `Density.NearFull`, including arbitrarily large k. The k = 20 test and |S||T| = h^209996 give |P|^20 ≥ n^22.

For h ≥ 2^712 the padded position box has size at most ((g+1)² h^100)^356 ≤ h^37025. There are at most h^70000 copies and h^34998 directions. Counting every clique port and every subdivision vertex costs at most h^179055 for all copies. On each side there are at most h^59999 marks, h^72025 keys and h^94999 entries per track. The two stages use one path per entry and second mark, then one per first key and entry. Their counts fit with the copies in h^179056 vertices. Including both hubs and all bypass paths stays below h^180000. Add isolated vertices to reach n exactly. The proof uses the full boxes.

## Why the earlier obstruction still holds

In DENSITY.md each source had one start and each target one copy-position label for the low-dimensional sphere test. Here a single external mark offers several row choices. The compatible copy, hence the relevant internal pair, depends on both external endpoints. The matching dimension a grows while the geometric dimension 356 inside a copy stays fixed. The density obstruction for the old indexing is unchanged.

The supplementary `Switch.packing` explains the use of induced matchings. For a code on N vertices, with N < b^k and 2kℓ < g, all but at most 2kbN demands belong to at least ℓ members of a collection of N induced matchings. The old scale test `test1902` gives a concrete lower bound on the largest such matching. This diagnostic is separate from the proof of B.8.

## Scope and verification

The matching trick and split directions are a new proof for the pinned statement. The fixed-loss specialization in OBSTACLE.md remains sufficient for the verified theorem with the paper’s three faults. The separate direct proof and the older counterexample to inferring survival from disjointness also remain intact. No new claim about what follows from the published AB16 lemmas alone is made.

The archive preserves all 114 earlier Lean modules byte for byte. The two new dependency traversals are in routing-trace.log. The main trace requires the actual sphere, matching, port survival, deletion gap, both connector bounds, literal pruning, bypass, budget and density proofs. The independent Python tests contract private chains to their lengths and use small active alphabets with extra unused ports. Five instances give 256 extreme deletion checks and 11,300 cross-distance checks. These tests exercise finite ingredients. The asymptotic conclusion comes from Lean.
