# What fails if s is real

[arXiv:2510.10227v1](https://arxiv.org/html/2510.10227v1), Definitions 2.2–2.13 and Theorems 4.1 and 5.1. The statements quantify over s ≥ 2 without an explicit integrality clause. Section 3 discusses even and odd s. The following concerns the all-real reading only.

## A general test

Use unit edge capacities and unit node weights on a finite simple graph with n vertices, m > 0 edges, no isolates and girth at least g. Give every edge length L with 0 < L < h and (g−1)L > hs. Fix φ = 1. Thus |A| = n and the degree cap holds. All cut entries are nonnegative. If the direct edge is unavailable, each path between its endpoints needs at least g−1 edges. Nonnegative lengths permit deletion of loops.

* **Decomposition.** Suppose after applying a proposed decomposition some edge still has length ≤ h. A further cut of value 1 on this edge and 0 elsewhere has cost 1 and separates its endpoints strictly above hs. The direct edge now costs at least L + hs. Every detour still costs at least (g−1)L. Even a single ordered unit is a valid integral demand, giving sparsity ≤ 1. This contradicts expansion. Each edge must therefore receive more than (h−L)/(hs) cut value, so cost exceeds m(h−L)/(hs). Theorem 5.1 would require cost ≤ c s n^(1+2/s).
* **Union.** Cut every edge singly, once, with value 1. At its own turn an edge still has direct length L, and the preceding argument gives separation. Both directions simultaneously are allowed by the separate row and column constraints, so stage volume is at least 2. The ratio of sums is at most 1/2. The prescribed union has cost q m for q = s/(s−1). Its output scale is h(s−1), so each edge now has length L + hs. Output volume is positive and at most n. Thus the loss relative to the input ratio is at least 2qm/n. Theorem 4.1 would bound it by c s n^(2/s).

These are genuine cut statements. The argument does not infer that a false auxiliary arboricity estimate makes its applications false.

## The small family in Lean

Take K(a,a), h = 10, L = 9, s = 5/2. A typical detour is

    left u  ─────9─────  right x
       │                    │
    9 + 25                  9
       │                    │
    right v ─────9─────  left y

Here 27 > 25. With n = 2a and m = a², the cost exceeds a²/25 and the loss is at least 5a/3 for the explicit singleton sequence. The claimed growth rates are a^(9/5) and a^(4/5), respectively.

The Lean theorem SharpCuts.sharp_cut_counterexamples quantifies over every constant and cutoff. It uses a possibly different sparse sequence, supplied by the existing finite maximality theorem. Its unscaled cost is at least a²/25 by expansion. Its input ratio is at most 1. Scaling cannot decrease cost, and output volume is at most 2a. Positive output volume follows from the existing rounded union theorem. Hence the claimed sharp bound fails even for this maximal sequence. The proof does not use expansion monotonicity. This instance evaluates the printed output formula at s′ = 3/4 as in the verified formalization.

## Both slacks at least 2, independent mathematical argument

For any prime p take two disjoint copies of the triples over the field modulo p, points (x,y,z) and lines (t,b,c). Join them exactly when y+b = xt and z+c = x²t. Each point has p neighbors by choosing t, each line has p by choosing x. Thus n = 2p³ and m = p⁴.

Two distinct points on one line have distinct x. Two distinct lines through one point have distinct t. A pair of points determines at most one line since their first two coordinates determine t by subtraction, then b and c are forced. This rules out 4-cycles. In a 6-cycle the three points have pairwise distinct xᵢ. Subtracting the two lines through each point yields a line-coordinate difference Δtᵢ(1,xᵢ,xᵢ²), with Δtᵢ nonzero. Orient these differences cyclically. They telescope to zero, impossible since the determinant is a product of three nonzero pairwise differences. Bipartiteness rules out odd cycles, so g ≥ 8.

Take h = 20, L = 19, s = 13/2 and s′ = 11/4. Then 7L = 133 > 130 = hs. The decomposition cost exceeds p⁴/130, and the union loss is at least 13p/11. The printed rates are O(p^(51/13)) and O(p^(12/13)), respectively. Primes are unbounded. This second family requires no interpretation of small output slacks. Its general proof is on paper only. The separate Python test checks detour lengths at small sizes.

Neither example contradicts the integer-s theorem, the repaired all-real 4/s estimates, or the simplified degree-weight statements with unspecified exponent constants.
