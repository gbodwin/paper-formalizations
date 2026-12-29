# Uniform witnesses for both distance-preserver bounds

**Error Amplification for Pairwise Spanner Lower Bounds** · Amir Abboud and Greg Bodwin · SODA 2016, pp. 841–854

## Exact conclusions

For every pair of integers n ≥ s ≥ 2, Geometry.uniform produces one simple unweighted undirected graph on Fin n and a set T of exactly s vertices. Every spanning subgraph H preserving the distances for T × T satisfies

    max(n^(10/11) s^(4/11), n^(9/11) s^(6/11)) ≤ 2^24 |E(H)|.

The choice of graph precedes the quantifier over H. We choose the construction for the larger scale at the given budgets. Padding uses isolated vertices and enlarges the subset. Extended distances include disconnected pairs.

For each integer k ≥ 1 take N ≥ 10(k+k²) 10^k 2^k. With additive allowance 2k−1, the exact-target applications force

    max(N^(10/11) X^((k+3)/(11u)), N^(9/11) X^((2k+4)/(11u))) ≤ R |E(H)|.

* Geometry.pair_bounds takes u = k+1. For any fixed real c > 0, the range is 1 ≤ X ≤ N² and X ≤ c N^(1+1/k), with exactly X ordered pairs. Diagonals are allowed.
* Geometry.subset_bounds takes u = k. The range is 2 ≤ X ≤ N, with exactly X terminals.

R is positive and independent of N,X. It can depend on k and, in the pairwise version, c. The explicit 2^24 applies to the input preserver bound. Geometry.barrier gives the p. 844 consequence across 1 ≤ X ≤ N². For every fixed k ≥ 1 and B > 0 there is A > 0 such that N above the same onset, A < N² and A N^(k+1) < X^(k+3) imply an instance requiring strictly more than BN edges.

These results use no external geometric family. The original paper cites [Coppersmith–Elkin 2006](https://doi.org/10.1137/050630696). We still cannot infer that journal paper's exact quantifiers from its abstract or the earlier [conference statement](https://citeseerx.ist.psu.edu/document?doi=4dd851a400f595628a442d6e58fa7c64f064d65f&repid=rep1&type=pdf). The construction below independently supplies the two numerical inputs. It is a proof adaptation for this project.

## A smaller integer construction

### The core

Use q ≥ 1 and directions d = (a,b) with 0 ≤ a,b < q. In the plane b = 0. The graph's coordinates describe vertices, and all edges have unit cost. A step in direction d is

    v(d) = (a, b, 4q²−a²−b²).
    M(d) = 4q²+a²+b².

For a point (x,y,z) take the label 2ax+2by+z−4Fq². A step in direction e increases this label by M(d)−‖d−e‖². The increase is positive and attains M(d) exactly for e = d. This gives strict separation using an elementary integer identity. There is no random translation or lattice-point theorem in the checked proof.

A track is determined by d, a level h in [0,q²) and row and column keys in [0,rk). Here r is the number of directions and k in the local construction denotes a digit width, unrelated to amplification depth. Each key consists of a coarse digit in [0,r) and a fine digit in [0,k). Write x,y for the encoded horizontal coordinates. The starting point is

    (x, y, 4Fq²+h−2ax−2by).

Draw F steps. In a fixed direction the label at step j equals h+jM(d), so it recovers h and j. The horizontal coordinates then recover the keys. Thus the tracks in one direction are disjoint, and strict separation makes all the indexed core edges distinct across directions too. A box with side lengths 2Fq, 2Y, 12Fq² contains every point. In the plane Y = 1 and the serial coordinate is x = row·(rk)+column with y = 0. In space Y = Fq and x,y are the two keys.

### Attaching terminals without losing the chosen edge

For each direction and level, place a terminal at each row on the start side and at each column on the end side. Group a row's starts by the coarse column digit, and a column's ends by the coarse row digit. Give each group a hub. Each foot has a private chain of length 4J to its hub. Each hub has a private chain of length 12F to its terminal. Unused subdivision slots are isolated vertices and already included in the count.

For the edge at position j on a chosen track, take the supporting label for its direction. On the selected level include in the cut every track of its row except that on the chosen column we retain only the prefix through j. Exclude all other core vertices. There is exactly one forward saturated crossing. The selected row's feet are all inside, the selected column's all outside.

On these two terminal trees use slope M toward the core on the left and away from the core on the right. The cut stays constant along each chosen attachment. For an unrelated hub choose one incident foot's label as anchor. Change in the supporting label between any two feet at that hub is ≤ 4J(M−1), by their common coarse digits. Absolute label at a foot is ≤ 12F(M−1), so unrelated roots can be assigned zero. On a chain with endpoint labels x,y, length N and allowed slope m, the label at step i is

    min(x + i m, y + (N−i) m).

Use m = M−1 on unrelated chains. They have no saturated steps. The two applications of Bundle.transfer therefore preserve the unique outward saturated crossing. The terminal-to-terminal walk has length F+2(4J+12F) and realizes the full label difference. Every shortest walk must cross the designated edge. Grid.expose supplies the witness to Final.Exposure and Grid.supply assembles the injection for every edge at once.

### Counts and integer budgets

Assume rJ = F, r ≤ k, FqY = (rk)². Put m = q²(rk)²F. The box costs 48m vertices. Short subdivisions cost 8m. The remaining roots, hubs and long subdivisions cost at most 28m. There are 2r q²(rk) terminals and rm forced core edges.

| Range | q | r | F | J | k (digit width) |
|---|---|---|---|---|---|
| Plane | t² | t² | t⁸z² | t⁶z² | t³z |
| Space | t³ | t⁶ | t¹²z | t⁶z | t⁹z |

| Construction | Vertex budget | Terminal budget | Forced edges |
|---|---|---|---|
| Plane | 84t²²z⁴ | 2t¹¹z | t²⁴z⁴ |
| Space | 84t⁴⁸z³ | 2t²⁷z | t⁵⁴z³ |

For s² ≤ n take the largest integer t with 84n t²² ≤ s⁴. For s¹⁶ ≤ n⁹ in the spatial application take the largest integer t with 84n t³³ ≤ s³. If no positive t fits, the path on n vertices certifies n−1 forced edges using prefix cuts. Otherwise choose maximal positive z fitting the indicated vertex budget. The corresponding inequality on s implies that z = 1 fits. The two inequalities together give the terminal bound. Replacing each successor by at most twice its predecessor bounds the eleventh-power loss by 84¹²·2⁶⁶ and 84¹³·2⁹⁹ respectively, both ≤ (2²⁴)¹¹.

Geometry.planar_all and Geometry.spatial_all supply the two hypotheses of Final.windows. The path covers the small-size fallback and the clique handles the upper outer range. Comparing the two terms at s² = n and applying the earlier padding theorem proves Geometry.families. Geometry.uniform states the resulting joint guarantee directly. The order and demand constants are intentionally conservative.
