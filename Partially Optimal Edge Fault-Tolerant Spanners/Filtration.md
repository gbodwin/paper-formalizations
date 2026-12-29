# A coordinate formula for the global distance layers

For the proposed 26-dimensional action, the previous certificate asked for a closed local cone and an entire distance labeling. **The new Lean theorem derives the labeling.** It assumes a closed local cone in a generated group action with specified sparse reflections and lifts of local coordinate operations. The output supplies the previous Geometry input at every field size where these hypotheses hold. The [subsequent matrix proof](Return.md) now supplies the action, closure, both degrees and the stabilizer factorizations directly.

The motivating statement is [arXiv 2102.11360v1, Appendix B, Theorem B.2](https://arxiv.org/pdf/2102.11360v1). The filtration and reduction here are auxiliary arguments for the geometric input, beyond the text of that theorem. The matrices follow R. A. Wilson, [A simple construction of the Ree groups of type ²F₄](https://doi.org/10.1016/j.jalgebra.2009.11.015), reference [25] in v1, using the basis and generators in §§1 and 4 of the [author's draft](https://webspace.maths.qmul.ac.uk/r.a.wilson/pubs_files/ReeF4alg.pdf). The local equations use [Coolsaet §10](https://msp.org/iig/2005/1-1/iig-v1-n1-p04-s.pdf#page=60) in the order of coordinates specified in [Algebra.md](Algebra.md). This package uses only the pinned reader extraction for the claims of the spanner paper.

## The labeling

Let a, b, c denote Wilson's three families of basis vectors, with zero indices represented by a₀ and b₀ in the quotient. The code writes a-4 for a₋₄. The 26 coordinates are listed in [Bands.lean](PartialEFT/Bands.lean), with A = a-4 and C = c-4 first. The flag at the origin consists of the line spanned by A,C and the point spanned by A. We use the spanner orientation in Lean. A geometric line is a left vertex, a geometric point a right vertex.

Assign to a vector the highest weight among its nonzero coordinates. The weights are determined by the following nested spaces.

| Threshold | Included basis vectors | Dimension |
|---|---|---|
| 1 | A, C | 2 |
| 3 | All a, b, c with indices −4, −3 or −2 | 9 |
| 5 | Everything except a4, b2, b3, b4, c4 | 21 |
| 7 | All coordinates | 26 |

A right vertex gets the minimum weight of a nonzero vector in it. In the intended linear model all such vectors represent the same projective point. The initial left vertex gets zero. Each other left vertex gets one plus its minimum nonzero weight. The precise predicate in [Height.lean](PartialEFT/Height.lean) uses containment in the first space for the zero test, then existence of nonzero vectors up to thresholds 1, 3 and 5. The initial two-space is the only orbit member of its size contained in itself. The proof of uniqueness of level zero also follows from the orbit argument below.

No distance appears in this formula. The theorem proves that the values are admissible Layers for the actual diagonal flag orbit, including flags produced by words of arbitrary length. These labels agree with distance by unit changes along edges and descent to the root. At level eight every incident edge descends, and an orbit vertex is always incident to some flag. Lean proves the Layers conditions used by the earlier girth proof. The interpretation in terms of shortest distances is also tested independently.

## Why only nine representatives suffice

In [Apartment.lean](PartialEFT/Apartment.lean), let x be the starting left vertex and y the right vertex. Write o₀ = x and o₁ = y and take s₀ = σ fixing x, s₁ = ρ fixing y. Right multiplication by elements fixing either endpoint generates the acting group. Define w₀ = w₁ = 1 and w(i+1) = w(i) s(i mod 2) for 1 ≤ i ≤ 7, where the subscript means i modulo 2. The representative vᵢ is wᵢ applied to o of parity i. For the indicated matrices the path is

| Level | Geometric point or line, given by spanning vectors |
|---|---|
| 0 | A, C |
| 1 | A |
| 2 | A, c-3 |
| 3 | c-3 |
| 4 | c-3, a2 |
| 5 | a2 |
| 6 | a2, c4 |
| 7 | c4 |
| 8 | c4, a4 |

Let P be the subgroup preserving the coordinate spaces. For either b = 0 or 1 the stabilizer factorization used by [Filtration.lean](PartialEFT/Filtration.lean) states that a g fixing oᵦ sends the other endpoint either to itself or to

    u sᵦ o₁₋ᵦ

with u a product of maps of the allowed root support on side b. It is an identity of images of one vertex. It does not assert an equality of group elements. This distinction avoids assuming a presentation, order formula, faithful abstract group identification or Bruhat decomposition.

The proof examines a flag incident with p vᵢ where p belongs to P. Pulling it back by (p wᵢ)⁻¹ gives an element fixing the base vertex of that parity. The first branch of the factorization gives the previous representative with exactly the same p. The second branch gives the next representative translated by p times wᵢ u wᵢ⁻¹, still in P. At i = 0 and 8 the reflected element wᵢ sᵦ wᵢ⁻¹ is also in P. Thus all neighbors there have the single allowed adjacent level, respectively 1 and 7. At levels 1 through 7 the two branches have different levels, so only the first branch can descend.

The set of all these translated representatives contains the initial flag and is closed under taking neighbors. Induction on products of endpoint stabilizers proves full coverage. The computed heights separate the levels even when an element has multiple word representations. The proof of descent fixes one representation of the vertex before it quantifies over **all** incident flags. Hence the unique previous neighbor is independent of a choice of representation. Edge uniqueness comes from the diagonal pair orbit itself. [Galleries.lean](PartialEFT/Galleries.lean) constructs Layers at the initial vertex and transports them to every left root. Its girth conclusion does not assume a Chart or a size formula.

## Verification of the matrix step

[Transport.lean](PartialEFT/Transport.lean) uses the implication that a nonzero output coordinate comes from some nonzero input coordinate linked by an allowed matrix entry. It permits cancellation. This support statement is enough to transport the threshold subspaces. The root entries are listed as pairs (column,row), with the diagonal also allowed. The two reflections permute coordinates outside the block at indices 5 and 14, which may mix. Keeping this block matters for the action on the quotient.

The nine rows of weights are candidates for pullback along wᵢ. Lean checks the reflection table in both directions, checks equality of the two zero-block weights, and checks the nonincrease inequality for every allowed root entry at the appropriate parity. The check uses kernel reduction on finite enumerations. For a root map the implication gives forward invariance. The set of vectors below each threshold is finite and the action is injective, so its restriction is surjective. This gives the inverse implication as well. Products preserve these equivalences. Conjugating by wᵢ now gives the required membership in P for every positive product, even under the more general support assumptions.

The pullback at the first two coordinates gives the level of each standard vertex. Lean verifies the nine resulting numbers directly, with the empty word used at levels 0 and 1. Theorems Data.track and Data.rank connect the finite tables to actual sets of vectors over **any** finite field satisfying Data. The finite computation only concerns indices, support relations and integer inequalities. No finite-field samples are used to prove the general result.

## Deriving the two stabilizer identities from the cone

[Lifts.lean](PartialEFT/Lifts.lean) uses the earlier Chart structure. The assumptions of Lifts specify the anchors, two involutions with their support and fixed vertices, generation by the endpoint stabilizers, the images of the two initial reflections, and the following actions on the embedded labels.

* The short-root move sends (x,y) to (x+1,y+x). The diagonal allows (x,y) to move to (a x,a θ(a)y) for every a ≠ 0.
* On the opposite panel the long-root move sends 0 to 1. A diagonal sends 1 to each a ≠ 0.
* These lifts obey the indicated sparse entry bounds. Their words are actual group elements in the ambient action.

The short-root move conjugated by the dilation gives (x+a,y+θ(a)x). Repeating it gives (x,y+aθ(a)). Choosing a = θ(y)/y when y ≠ 0 reaches (0,y) from the origin. The final translation reaches (x,y). The identity aθ(a) = y for this choice uses the earlier Twist.dial theorem. There is no division in the y = 0 case. Thus every listed direction except infinity is obtained by a positive product after the reflection. The second panel works by the long-root move and scaling. Closure at the apex and on the initial line excludes additional neighbors. Lifts.factor then proves both stabilizer identities for arbitrary group elements.

The theorem from_lifts takes, at each natural i, a subgroup H of permutations of the vectors over Binary i, a closed Chart inside model i H and the specified Lifts. It returns Incidence.Geometry. In particular the assumptions do not contain a labeling, a bound on diameter, a polygon exclusion or a girth conclusion. This theorem is strictly a sufficient route. We have not proved that the cited existence theorem implies this particular presentation in Lean.

## The return condition and its resolution

For a concrete linear realization, a useful target is a **return condition**. Take the subgroup generated by Wilson's two reflections, two root maps and torus. For every word g that sends A to a nonzero multiple of A, remove the A component of g C. The remainder must lie in the block (c-3,b-3,b-4,c-4), be nonzero, and satisfy Twist.Equations in that order. The exceptional chart at first coordinate zero is indispensable.

Here is the original suggested route for those matrices. The final Lean proof uses the two degrees and the factorizations directly, bypassing the intermediate Chart.

1. Each generator fixes at least one initial endpoint. The two reflections and the root maps have the stipulated sparse entries. On the four-coordinate quotient the diagonal with β = 1 and α = 1/(aθ(a)) gives the required short-panel dilation. On the initial two-space the diagonal with β = 1 and α = a scales the A coefficient relative to C by a.
2. With the actual linear matrices, the short moves and diagonals used to reach the directions fix the apex. The long moves and diagonals used to reach all points of the initial line preserve that line. Transporting the latter flags by a word reaching a direction gives all flags on the prescribed generator. Each generator is a two-space containing A and that ray. The previously checked projective normalization gives the injective cone labels.
3. The return condition would exclude any further line incident with the apex by the earlier decode theorem. No additional point of any listed line is possible because every flag is nested, and each projective line is already exhausted. Incidence reflection within the chart then follows by span membership.

The [stabilizer theorem](PartialEFT/Stabilizer.lean) proves this return condition by word induction. [OctagonFamily.lean](PartialEFT/OctagonFamily.lean) uses the resulting factorizations and degrees to construct the family. In particular the statement from_lifts keeps the entire Chart as a hypothesis. The return condition alone, for an arbitrary group of permutations without the linear construction and specified generators, is insufficient.

## Skeptical checks

* The [earlier counterexample](Algebra.md) is a connected transitive action with a closed combinatorial chart and an eight-cycle. It cannot satisfy the new hypotheses, since Apartment.girth would forbid its seven-edge bypass. A chart alone is still insufficient.
* [filtration_test.py](verification/filtration_test.py) reconstructs the support rows in the old basis order, checks the local action formulas over fields of size 2, 8 and 32 and samples transported neighborhoods at all nine levels for sizes 2 and 8. It tests all 4,680 binary labels against breadth-first distances and all 8,775 flags for adjacent levels and descent. See [filtration_test.log](verification/filtration_test.log). In an early diagnostic, only one side of a projective equality had been normalized relative to the 26-coordinate order. Both sides are now normalized identically.
* The binary graph test recomputes the formula using the stored basis masks. Interchanging the weights of a4 and a2 changes 192 geometric point labels and 768 geometric line labels. The graph remains unchanged. Its nine level sizes in order are 1, 3, 12, 24, 96, 192, 768, 1536 and 2048. See [filtration_test.log](verification/filtration_test.log).
* [return_test.py](verification/return_test.py) encodes all 26 coordinates as parallel bit planes. Its state is the pair consisting of a normalized first vector and a normalized second vector after removing the first pivot. This canonical form represents a point and its incident line. Invertible linear actions preserve that equivalence, so merging equal flags is valid for all subsequent generator applications. The full binary orbit matches all 8,775 incidences. At order eight the search includes every word of length at most 14 over the four binary matrices and the two diagonal generators, each counted in the forward direction. It reaches 4,731,091 distinct flags. There are exactly 65 different lines on return to the apex, each satisfying the block and equation tests. See [return_test.log](verification/return_test.log). Generator length and graph distance are distinct quantities. The search also rejects a shear sending C to C+b1 while fixing A.
* For each visited flag the second implementation computes the level of its two-space by projecting both columns modulo each threshold space. The two-space meets that threshold space in a nonzero vector exactly when the projected columns are linearly dependent. Every tested flag joins consecutive levels, including 759,924 flags at levels 7 and 8 over the field of order eight. This test alone cannot establish uniqueness of descent, which quantifies over all neighbors. The counts in this truncated search do not give the sizes of full distance layers.

These are independent computational checks and a mathematical review of the supplied arguments, without separate human sign-off. The [theorem signatures](verification/Statements.log) and [strict receipt](verification/final.log) record both the intermediate implications and the unconditional results.
