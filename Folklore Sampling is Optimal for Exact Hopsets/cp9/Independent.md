# Independent review and response

## What was independently examined

A second AI reviewer started with a fresh context and read the v3 PDF extraction, the CP8 proof sources and the existing notes. The reviewer checked both definitions, all thirty results and the mathematical corrections, then inspected the new weighted load, chain, boundary and multiplier modules. The reviewer independently proposed the same minimum-scale specialization, which the primary worker implemented in LocalRepair.lean. The second review was read-only and had access to the earlier review notes. It involved no additional kernel implementation, human referee or review of later literature. It does not establish novelty. The reviewer checked the PDF extraction against a fresh Poppler run. The primary worker ran the Lean and executable checks.

## Main statements and graph semantics

D1. Shortcut requires reachability in the original directed graph for every added arc and a bounded directed walk for each reachable pair. Removing cycles gives the path formulation. Loops or redundant arcs cannot improve the optimum.

D2. ExactDirected and Approx use real weighted directed networks. The folklore theorem assumes nonnegative weights. Single gives at most one weight per ordered pair in the attainment lemma. A finite multigraph can first retain its minimum parallel weights. For symmetric inputs, use each sampled ordered edge as an undirected edge and drop duplicate orientations. This costs at most the original budget. These changes of representation are mathematical observations. The nonnegative-weight convention matters. On a lone directed arc of weight −1, no path can have weight ≤−1−ε for positive ε. V3 does not explicitly state this convention in D2. The lower examples use positive integer undirected weights, a valid subclass. Disconnected pairs impose no constraint.

T1 and T3. The explicit sampling estimates apply to every n,p≥1. The proof treats reachability as zero cost and yields one exact choice that also works for all nonnegative ε. Substituting p=n gives the soft square-root upper bound. The sample is chosen by finite counting. There is no running-time or high-probability implementation claim.

T2, T4 and L8. External statements are formal propositions with no proof assumed. For T4, literal shortcut sets and intended approximate hopsets are recorded separately. Only the implication from T2 to the literal version is proved.

T5, T6, T7, T8 and C1. The reviewer found the deterministic construction, incidence charging and transfer sound. No probability assumption, prior geometric result, disputed auxiliary or unproved mathematical premise enters these proofs. The graph precedes every admissible augmentation. T7 gives n²≤10240pD². T8 gives n⁴≤Ap³D⁴ with A=64⁴·160³. When n≤ap, it also gives n⁵≤Aap⁴D⁴. For p≥n/(α ln n) take a=ceil(α ln n). The fourth-root logarithmic loss is smaller than the paper requires. Both finite inequalities hold for every n≥2 and integer p≥1, including the dense and transition ranges. At p=Cn, T5 and T6 follow with each fixed positive integer C. C1 uses at most 2Cn directed shortcuts after symmetrizing the original layered arcs with unit weights.

For one family independent of all fixed implicit budget constants, use Multipliers.lean. Choose t=floor(log₂ n)+1. The same witness handles Cp for every C≤t, and eventual_factor certifies this for every fixed C once n≥2^C. Uniform7 gives D≥n/√(10240pt). Uniform8 gives D≥n/(A^(1/4)p^(3/4)t^(3/4)). When n≤atp it gives D≥n^(5/4)/((Aa)^(1/4)pt). Take a fixed integer a≥α for the second regime. UniformC1 yields the corresponding soft unit lower bound. Rounding a fixed real budget factor up to an integer only enlarges the adversary. Translation of these finite inequalities to asymptotic notation remains mathematical prose.

## The sixteen auxiliary scopes

P1. Simultaneous uniqueness is almost sure over all finitely many layers and directions. Measurable atomless marginals suffice. Independence is unnecessary here.

P2. In integer rows, 4LC≤M, 1≤s and 2s≤M imply that every permitted increment fits from a nonfinal path vertex. Restoring the offset through the current layer gives the source coordinates.

P3. The result includes equality exactly when all absolute deviations agree. Centering and equal sums cancel the linear terms.

P4 and P8. Equal directions give the same increment sequence. Distinct paths with the same direction have different starts. Cancellation proves disjointness through the common lifetime, including unequal stopping times for P8.

P5. Positive coordinates, slope order and the four needed strict exposure comparisons give the printed dot-product inequalities. No existence theorem for W is assumed.

P6. Coordinate monotonicity bounds the sum of the adjacent chord lengths by 2r³ and gives the stated 16r³/q upper bound. The expression on the right has order r when q has order r². There is no separate lower bound on the expectation.

P7. The Lean statement is a cardinality inequality. Its probability interpretation needs a nonempty finite uniform sample space. Take L=ceil(ℓ̂)−1 attempted transitions for ℓ̂ vertices, where ℓ̂=ℓq/(128r²). The box side is R=n^(1/3)r^(1/3)=ℓr. Then L·16r³/q≤R/8. P7 controls every prefix by the sum of norms, including any step that would exit. The informal margin with r^(2/3) on PDF 21 needs r^(1/3).

L2. Integer increment vectors encode paths through all successive layers. The common shifts cancel at the endpoints. Almost sure uniqueness of the minimizer follows for all finite directions and admissible starts. The correspondence to the source graph is a coordinate identification outside the Lean model.

L3. The fresh shift is uniform on the open unit interval after fixing a meeting prefix. The nearest-integer hypotheses come from half_step. For a null prefix, use the fresh-draw law directly instead of division by its probability.

L4. The row difference is monotone until the horizon. First meeting and the next trial are treated separately. The tail retains constant 8 with the floor on the number of steps for n≥3. At a gap of at least one, consistent rounding at half-integers makes the deterministic assertion valid, also on ties.

L5 and L12. The pair count is conditional on parallel disjointness, the joint overlap bound and a common subpath of z+1 vertices. Use positive finite z. The index is q times the slope in L5 and the direction rank in L12. Uniqueness explains the common segment. No claim is made that one Lean theorem constructs the whole random graph and discharges all three conditions.

L9. Binary choices are determined by strict projection inequalities once endpoint sums agree. The chosen nonzero chord is c indexed by λᵢ. The formal statement makes the needed projection inequalities explicit.

L10. The printed actual-successor interpretation needs correction. Projection counts proposed choices. Boundary proves that the two paths split or at least one stops with the claimed fresh-draw lower bound under the distinct-successor condition. On a step where both moves are available, this is an actual split. Index the trials strictly before the retained last layer. Conditioning first on successful retention can bias a fresh draw.

L11. Use positive rank gap and compare the actual intersection with the coincidences of the virtual second coordinates. The fresh unconditioned process gives the printed tail. Boundary.simultaneous intersects the survival event of mass at least one half with the complements of at most n⁴ bad events of mass at most n⁻⁸. This proves existence of a simultaneous outcome. It does not assert an unchanged tail after conditioning. The process laws and the inclusion of actual hits in virtual hits are explicit premises.

## A reproducible boundary objection

The reviewer supplied a local example before the parameter tuning of §5.6. The primary worker reproduced it in boundary_example.py. Set r=q=500, ℓ=312000 and box side 156000000. Use the 500 integer vectors obtained by rounding radius r³−1 at angles 0.1, 0.5, 0.501, 0.9 and 1+0.001i for 0≤i≤495. The script checks every radius, order and strict exposure inequality using integers. For directions 2 and 4, the specified two central starts and draws 2 then 1 meet at (37322299,151449015). Draws 2 and 3 separate proposals. Draw 3 leaves the box at (5385708,189327018). Only draw 2 yields two different actual successors. Thus the local actual split probability 1/499 is below 2/500, while the proposal probability is 2/499. This addresses the local argument. It is not a counterexample to T8.

## Scope decisions for the remaining lemmas

L1 and L6. The reviewer confirmed the two uniform obstructions and the minimum-scale repair. The correction register gives the finite inequalities and actual uses. Neither printed statement is certified.

L7. The deterministic spaced construction has exactly p unique endpoint pairs. Its explicit range contains the source range for sufficiently large α. The height difference fixes the hop count. This proof avoids the appeal in §5.6 to analogy with Appendix A.

L13. The reviewer checked the worst-case definition, cheapest-copy projection, floor on the budget, prefix sampling, distance descent and the factor 16 for real x≥1. The original statement only requires the indicated integer range.
