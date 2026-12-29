# Approved repairs to arXiv:2309.07964v2

Greg Bodwin authorized L1–L3 on 22 December 2026. This record distinguishes the mathematical claims from the printed arguments. The archived Questions.md records the original diagnostic evidence.

## L1 • Proposition 12, Lemma 14, Proposition 13 and Corollary 15, pp. 7–10

Definition 1 permits arbitrary deletions. The two half-arcs of the 63-vertex diagnostic example on the original outer chain both become shortest with four deletions, despite six chords. The failure is independent of the printed f − 4 counting slip. The new simple graph uses no restriction on the witness sets.

Write r = floor(f/k), M = 4·2ʳ + 1. The chain has k consecutive blocks of 2M links. Each link has r + 1 internally disjoint two-edge routes. The designated path uses route zero. Chords are single unweighted edges. The extra unused terminal link in the Lean encoding lets the path indexing functions be total. Heights increase along the chosen chain by one per edge, and all nonchord edges change height by exactly one. This certifies shortestness after removing the kr ≤ f chords. Strictly increasing endpoint heights rule out loops. Distinct route vertices and distinct chord offsets ensure simplicity, verified by Net.simple.

In each block the jth chord, 0 ≤ j < r, uses s = 2^floor(j/2). Its offsets from the left and right ends in links are (s,4s) for even j and (4s,s) for odd j. This indexes exactly r chords, including odd r. A deletion set of size at most r misses some route index everywhere on the chain. Lean assigns every rail deletion to its own route index and every chord deletion to index zero. The complement of the image contains a usable route. Protected links therefore remain traversable at cost two, including outside the half under consideration.

For a shortest left half, an available even chord would take a vertex at offset s to the opposite side. Returning to the midpoint costs 1 + 2(M − 4s), strictly below 2(M − s). Two odd chords at scales s < t would give length 2 + 2(t − s) between vertices separated by 8(t − s). The right half has the reflected proof. Hence at most one chord per block survives a deletion set certifying either half, so its size is at least r − 1. The proof of this statement counts actual deleted chords among arbitrary deletions. See Gadget.half_bound.

A half-arc spans 2M steps. If no piece contains a whole half-arc, the ith internal boundary must fall strictly before step i·2M, by induction from the first piece. The terminal boundary cannot then reach the end with 2k pieces. The proof uses every natural index, including the middle of a protected link. Gadget.lemma14 handles intervals on this designated path for Proposition 13. Gadget.lemma14_any handles every containing path in either direction. Path.Contains.transfer uses the shortest-subinterval principle, unit lengths and the actual sequence of edges. The copied blocks need only kr failures, so no interpolation between two different gadgets is needed. The signed threshold in theorem4_lower handles r = 1 without truncation to zero.

## L2 • Upper bounds on pp. 10, 13 and 17

With three augmented lengths 2, 3, 2 only one interval is pre-light and one post-light. Instead count the m − 1 adjacencies of m = q − 1 augmentations. Each pays through the right-oriented charges of its left interval or the left-oriented charges of its right interval. Each orientation at an interval is used for at most one adjacency. For r = floor(f/k), each payment is at least r + 1. The individual caps are both 4f. Thus (m − 1)(r + 1) ≤ 8f, using truncated subtraction when m = 0. Since k(r + 1) > f, m ≥ 8k + 1 is impossible. The result is q ≤ 8k + 1. See Rows.adjacencies, strict_count and Greedy.size_bound.

## L3 • Algorithm 2 and Theorem 26 on p. 17

A nonminimum FaultReduce output need not certify the largest possible prefix. The corrected binary search maintains a passing lower endpoint and a failing upper endpoint, initialized to the current start and a sentinel beyond the terminal vertex. Testing a midpoint preserves both facts independently of any pattern between them. After floor(log₂ n) + 1 rounds for n positive path steps the bracket is adjacent. The zero-step case also takes one round. A tight bracket may repeat the lower query. The returned endpoint either ends the path or has a failing successor. The corrected algorithm does not promise the largest passing endpoint. Theorem 26 concerns correctness of the decomposition and polynomial time, both retained.

Search.run constructs the ordered endpoint list. The ordinary case advances because one unit edge passes, while the weighted case advances over an exceptional edge after any nonfinal accepted interval. The final ordinary or weighted piece may be empty. The records function attaches each actual deletion set by one repeated query. The charged trace uses one midpoint test per round plus one witness call per output. The simple-path input bound yields at most |V|(|V| + 1) calls. Search.runtime multiplies that bound by the explicit fault-reduction price envelope. Representation costs of lists, cuts and equality tests are polynomial in this oracle model. No executable implementation of real arithmetic, matching or shortest-distance preprocessing is claimed.

## L4 • Approved additional order, Lemma 25, p. 16

Greg approved computing the missing prefix case for an arbitrary valid deletion set. When the generator e is outside the original F, it can occur before the first F-edge b. Minimize over both orders and both orientations of each edge. Both portions on either side of e before b must avoid F. No finite candidate denotes unreachability. See Fidelity.md for the formula, Ordered.exact_minimum and Reading.scan_minimum for its two specifications, and Ordered.lemma25_general for the two directional tests with at most 40 distance computations combined. The original matrix budget suffices by Ordered.algorithm1.

## L5 • Approved unrestricted witnesses in the overview, p. 4

Greg approved choosing an unrestricted minimum witness for an unrestricted longest prefix in the overview. Ordered.overview derives the counting goal using these minima. The correction applies to this sketch only. Algorithm 1 starts with F and operates on subsets of F. Theorems 7 and 8 still return subsets of F with the original size and shortestness guarantees, as checked directly on output records in Reading.output_witness. See verification/scope_check.py for the example that requires the distinction.

## L6 • Which sets does enumeration test? §1.3, p. 3

Greg approved this clarification to the introductory motivation. For r = ⌊f/k⌋, enumerating F′ ⊆ F with |F′| ≤ r tests whether a witness of that size exists among the original failures. Exhaustive testing of Definition 1 on a finite graph would instead range over D ⊆ E with |D| ≤ r. In either enumeration the path must survive the deletions and be shortest in the resulting graph. The full enumeration can involve the sum of binom(|E|, j) over 0 ≤ j ≤ r candidate sets. The restricted search does not establish the same running time for unrestricted recognition, or a lower bound for that problem.

Take the undirected unit path π = s–a–b–c–t and add the two shortcuts s–x–z–t and s–y–z–t. Let F = {sx, sy} and f = k = 2, so the budget is one. Deleting F leaves π shortest at length four. Deleting zt alone also works, since any simple path through x or y would have to return to s to reach t. With neither original failure deleted, or with only sx or only sy deleted, at least one three-edge shortcut survives. Thus the restricted test misses a valid witness.

Theorems 4 and 6 retain arbitrary existential witnesses. The §1.4 sketch uses unrestricted minima under L5. Algorithm 1 and Theorems 7 and 8 retain Fᵢ ⊆ F and their polynomial guarantee. They use matching and reduction without exhaustive recognition. The extra order in Lemma 25 remains available for arbitrary generators. This clarification is explanatory and adds no Lean premise or theorem.
