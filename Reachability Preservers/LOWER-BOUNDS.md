# Two elementary replacements for the lower-bound proofs

These arguments explain the Lean constructions for the feasible readings of Theorems 5 and 6 in [arXiv 1710.11250v3](https://arxiv.org/pdf/1710.11250v3). They use integer grids and sums of squares. They make no claim about the validity of every step in the original constructions.

Write [a] for the integers 0 through a−1 and write m for the number of edges in an arbitrary reachability preserver. Assume n ≥ 2. Demands are distinct ordered pairs, and the designated set of allowed sources may include unused vertices.

## Common bookkeeping

A lower-bound instance using at most n vertices, at most σ sources and at most p demands can be enlarged to the exact sizes when 1 ≤ σ ≤ n and 1 ≤ p ≤ nσ. Add isolated vertices, enlarge the allowed source set, and extend the demands inside its product with the vertex set. Every preserver for the extended demands still satisfies the original demands. This uses Definition 1, which permits unreachable pairs. The Lean proof is Parabola.pad.

Two endpoint cases will be useful.

* A directed chain on n vertices with one end-to-end demand forces n−1 edges.
* A one-way complete bipartite graph with a = min(σ,⌊n/2⌋) starts and b = ⌊n/2⌋ sinks accommodates min(p,ab) distinct demanded edges. Use just those edges. Each is its demand's only route. Since σ ≤ 3a and n ≤ 3b this forces at least p/9 edges.

See Parabola.sparse and Parabola.dense. In the unrestricted problem use σ=n.

## Theorem 5

Fix d ≥ 1 and put r=d−1. Choose positive integers l and q. A path is specified by a direction a in [q]^r, a start x in [lq]^r, and a start height y in [lq²]. At layer j it visits

    (j, x + ja, y + j‖a‖²),      0 ≤ j ≤ l.

Take precisely the union of these directed paths, with one demand per endpoint pair. The first spatial coordinates are below 2lq and the last is below (r+1)lq². Writing F=2·2^r·(r+1), the vertex count is at most F·(lq)^(r+2). The number of path specifications is (lq²)^(r+1).

For a route between the designated endpoints with directions b₁,…,b_l, spatial displacement gives ∑b_j=la and height gives ∑‖b_j‖²=l‖a‖². Therefore ∑‖b_j−a‖²=0. Every step uses direction a. Lean expresses this as an increasing score with an equality condition at every step. An edge fixes its layer and direction by subtraction, hence the start of the path using it. Thus all l(lq²)^(r+1) edges are forced and distinct. This includes r=0, with the unique empty vector. See Directions.trace, Directions.inject, Directions.lower and Directions.construction.

Choose u and v maximal with F u^(r+2) ≤ n and v^(r+1) ≤ p. In particular v ≥ 1. The following cases prove

    (u+1)² v^r ≤ (36 + 16·4^r) m.

* If u² ≤ v, then (u+1)² ≤ 4v and the bipartite construction suffices.
* If v ≤ u and u² > v, then (u+1)² v^r ≤ 4u^(r+2) ≤ 4n. Use the chain.
* Otherwise u ≤ v < u². Set q=⌊v/u⌋ and l=⌊u/q⌋. Then 1 ≤ q ≤ u, lq ≤ u and lq² ≤ v. These give the two budget conditions. The floor bounds imply u+1 ≤ 4lq and v ≤ 4lq². Consequently (u+1)²v^r ≤ 16·4^r l(lq²)^(r+1).

The last step uses n < F(u+1)^(r+2) and p < (v+1)^(r+1) ≤ (2v)^(r+1). With D=d(d+1), raising to integer powers yields

    n^(2d) p^((d−1)(d+1)) ≤ [F² 2^r (36+16·4^r) m]^D.

Directions.regimes and Directions.scale implement these cases and powers. The constant is uniform in n,p for each d.

## Theorem 6

Choose positive l,q,w with lq ≤ w. Put h=lq², W=2w and M=2h. Use the two-dimensional grid paths

    (j, x+ji, y+ji²),      i in [q], x in [w], y in [h].

Use a separate source layer. Prepend to each path the source with label

    (i, (y+2i(W−x)) mod M).

The demand runs from this source to the path's last vertex. There are at most 2qh sources, at most qwh demands, and at most 2qh+(l+1)·2w·2h vertices. The source determines i but can lead to multiple starts.

For fixed i consider the score Y+ji²+2i(W−X) at a vertex (j,X,Y). A step of direction d increases this score by (d−i)². The total increase is at most lq² < M. At the designated target the score equals the designated initial score. Every candidate start adjacent to the same source has the same score residue modulo M. The increase must therefore be zero. All directions are i, and the target determines the start. The lqwh grid edges are distinct and forced. No source-access edge needs to be counted. This is the content of Parabola.cost_step, trace, mod_tight, forced and grid_lower.

For n⁴σ⁶ ≤ p⁹ take q maximal with nq⁵ ≤ pσ. It suffices to force n(q+1) ≤ 180m since n⁴pσ < (n(q+1))⁵. If q=0 use the chain. If q ≥ 1 and nq < 10p use the bipartite graph, since n(q+1) ≤ 2nq < 20p. In the remaining case put

    l=⌊nq/(10p)⌋,     h=lq²,     w=⌊p/(qh)⌋.

The range assumption implies n²q⁶ ≤ p³ by raising to the fifth power and using n⁴(nq⁵)⁶ ≤ n⁴p⁶σ⁶ ≤ p¹⁵. Hence l²q⁴ ≤ p and w ≥ lq. For the source count, p·2qh = 2lpq³ ≤ nq⁴ ≤ pσ. For the vertex count, 2qh+(l+1)4wh ≤ 10lwh ≤ n by the definitions of l,w. Finally qwh ≤ p ≤ 2qwh and nq ≤ 20lp, so n(q+1) ≤ 80lqwh ≤ 180m. See Parabola.dimensions, parametric and theorem_six.

The modulo operation occurs only in a source label. The paths themselves are ordinary integer paths, and the proof never needs to unroll a torus.

## Separate audit of the printed parameters

The arXiv v3 construction starts on page 17 with 3ℓr<h≤w and uses that restriction on page 19. On page 22 the choice ℓ=⌈h/r⌉−1 gives ℓr<h≤(ℓ+1)r. In the stated regime 4r≤h this implies ℓr≥h−r≥3h/4, contradicting 3ℓr<h. See length_incompatible. A different constant in the length choice could address this particular mismatch when h/r is large.

There is also an exponent issue. Raising 4r≤h to the tenth power and substituting the page 22 formulas gives 4¹⁰p⁸≤n⁸σ², or equivalently 4⁵p⁴≤n⁴σ. The reduction to 4p≤nσ on page 22 is invalid. For n=σ=512 and p=1024, h=w=16 and r=8 are exact integers. The length is 1. Although n⁴σ⁶=p⁹ and 4p≤nσ, both 4r≤h and 3ℓr<h fail.

The mismatch persists at arbitrary scale. For any integer x≥2 use

    n=σ=x²⁰,  p=x³⁰,  h=x⁵,  w=x¹⁹,  r=x⁹.

All three parameter equations hold, with n⁴σ⁶≤p⁹, 4p≤nσ and h≤w. Yet r=x⁴h, so ℓ=0 is the only nonnegative integer satisfying ℓr<h. Even a fixed constant adjustment to r or h cannot bound this ratio as x grows. The Lean theorem zero_length also checks n⁴pσ≤p⁵ here. In particular the bipartite lower bound already suffices up to constants. These are counterexamples to intermediate parameter claims. The finite replacement theorem establishes the desired lower bound over the feasible domain.
