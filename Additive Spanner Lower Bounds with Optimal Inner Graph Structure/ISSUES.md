# Discrepancies in the pinned v1

These concern the printed proofs and intermediate claims. No counterexample to either headline lower bound is claimed. The examples explain why the repairs are needed. See REPAIRS.md for scope and current status.

## Emulator, pp. 14–15, Lemmas 5.3 and 5.4

The subgraph H′ on p. 15 realizes only emulator edges whose two endpoints lie together on a critical path. Equality for those edges does not give an upper bound on H′ distances even at critical endpoints. For the inference alone, take a tree s–a–t with a leaf z at a and designate s–a–t as critical. The metric star centered at z with weights 2,1,2 to s,a,t has additive error 2. No star edge qualifies, so H′ has no s–t path. This example refutes the general inference, without purporting to satisfy the paper's size bound or be its obstacle graph.

The stated upper bound of 2a/r outer edges also needs attention. With r=8, a=64, s=(1,1,1), x=y=4 the endpoint after 15 pairs is (61,61,481), still inside the grid. Pair 16 would exceed 64 in the first two coordinates. This surviving path has 30 edges, exceeding 16. The z bound alone gives 4a/r. On p. 14 the symbol k at the end of 5.3 is undefined. A precise comparison charges at least one inner edge per transition between distinct incident subdivision ports on a simple path.

The corrected construction expands all emulator edges used by short critical-pair routes, controlling clique costs via the full route. Exact lengths and the missing-edge argument preserve the original 1/32 threshold. Routes may leave the critical path.

## Inner graph, pp. 32–38, Lemmas 6.7 and A.1

* The grid height on p. 32 is a/√c. Page 33 translates the sink rectangle vertically by f w² ≥ a√c/400 when w ≥ c/2. For c>400 this already exceeds the entire height. For instance take c=1024 and a=100c^(3/2) times any positive integer. No rounding helps.
* The two p. 33 directions (w,2w) and (w,−1/(2w)) have dot product w²−1. Also (w,2w) evaluates (u,u²) as wu+2wu², strictly increasing in positive u. It cannot single out an interior w as required on p. 37 in A.9. The projection must also be constant across alternative leaf choices.
* In A.5, p. 35, multiplying √a·c by ν of order √a/c^(1/4) gives a c^(3/4), whereas the statement uses a√c. Fixed-c constants do not justify uniform c scaling. The sum for a depth-d tree should stop at parent depth d−1. The core path has f edges, not f−1, between its specified leaves.
* Page 37 prunes noncritical edges including the unit grid edges. The diameter argument on p. 38 invokes A.4's unit steps after pruning. A.6 gives nondecrease, whereas an equality case with an intervening tree still needs exclusion in A.9.

The corrected construction transposes grid dimensions, uses band direction (1,2w) and supporting normal (2w,−1), revisits offsets and dimensions, rescales the tree lengths and retains auxiliary grid edges until the outer product is pruned. The statement review gives the resulting counts, distance bounds and integral range.

## Spanner, pp. 20–21 and 29–30, Theorems 6.9 and 7.20

The last sentence of the private-edge argument on p. 20 and the partition argument on p. 30 use disjointness of all inner edges. Distinct pairs from a fixed source to two sinks can use leaves in the same root subtree (ν at least four for a full binary tree). Their tree paths share the first edge. Claim A.10 gives private grid edges only. Sharing one subdivided path in the outer graph is allowed. The proof of 6.9 computes vertex and edge exponents −35/3 and −34/3 in c, giving density exponent 1/3, while the statement uses −23/2 and 1/4. The c³ substitution in 7.20 needs 1/3. Exact vertex count uses ψ−1 new vertices per subdivided edge.

The corrected construction uses only the disjoint private grid portions to force many affected internal copies. The checked argument charges the balanced segment and allows all subdivision edges for free. The density bounds confirm the proof’s powers.

## Other local discrepancies

* Theorem 4.1 and 6.6 have unrestricted parameters. For the construction, a much smaller than r leaves no nontrivial surviving paths. See REVIEW.md for the explicit finite range. The proposed start box in 4.7 has an extraneous coordinate.
* On p. 11 a left-to-right step and reverse step can differ on a single axis, outside the four families in 4.3. For example X(5)−X(4) has y=0. The actual two-step cases require W₁−W₁ and W₂−W₂. The same supporting-score bounds apply. Also shorter walks must be excluded, and 4.5 needs i=0 and the other parity.
* In 4.6 the printed inclusive range has r/2+1 choices for even r. With a=64, r=8, s=(1,1,1), x=4 and all y from 4 through 8 the five paths survive and share the first edge. A half-open convention would have to agree with the indexing on p. 13.
* In 6.1 and 6.3 the adjacent starts are r/(2c) apart, not the nearest points. At c=2, r=256 the first two printed intervals are [128,130] and [192,194]. Their gap is 62, and even dropping the last point gives 63, below 64. The revised gap is sufficient for 7.11. The last ratio estimate there also fails since (8c³−2c)/(8c³−1) exceeds 1−1/(4c²) for c>1.
* In 7.2 an s–t path may first enter the last copy at another source, leaving a terminal segment. In 7.8 and 7.13 dropping the first subdivision to start at a source leaves an odd number of moves in a path originally with an even number. The exact two-move ratio needs balanced endpoints. In 7.10 the projection is bounded above, and the asserted nonnegativity of the net projection dᵢ does not follow from the forward contribution. In 7.16 and 7.18 alternate inner walks may exceed the matched length. The charge proof includes both boundaries.

## Budget quantifiers on pages 2, 4, 15 and 29

Theorems 1.3 and 1.5 both say there exists an infinite family for which any spanner or emulator on O(n) edges has the indicated lower bound. Theorem 7.20 chooses a family after fixing the linear budget. The page 15 proof also needs the hidden budget constant before choosing the ratio of paths to vertices. There is a difference between these two readings if the same family is required to work for every hidden constant.

For example, fixing the large stripe count in the spanner proof fixes an upper bound on the graph density. Taking the graph itself as a spanner then uses O(n) edges and has zero error. This shows that the particular fixed-parameter family cannot establish the stronger quantifier order. It is not a counterexample to the headline lower bound. The emulator calculation likewise supplies a family for each fixed constant, with no assertion here that the same family fails at larger budgets.

For each fixed real C > 0 one can choose an infinite family depending on C, with the constant in the error bound also allowed to depend on C. The exponents remain 3/17 and 1/14. A single family that works simultaneously for all budgets is outside this reading.

## Further checks during the statement review

On pages 17 and 31–32 the uniform unrestricted parameter reading of the inner-graph lemma is impossible by the edge-count example in REVIEW.md. The analogous endpoint-pair obstruction for Theorems 4.1 and 6.6 is also recorded there. These are domain limits on the supporting statements. They do not affect the fixed-budget conclusions.

On page 34, Claim A.4(3) restricts the common index to [ν], although indexing a whole band requires [ν²]. Take ν = 2 and both factors numbered 2. The second row contains indices 3 and 4, and the second residue class contains 2 and 4. Their unique intersection is 4, outside [2]. The checked version uses the full index set. A.4(4) concerns the original band indices. The application to local indices in the sink tree on page 36 needs the additional factor ν in their spacing, included in Attach.endpoint_gap.
