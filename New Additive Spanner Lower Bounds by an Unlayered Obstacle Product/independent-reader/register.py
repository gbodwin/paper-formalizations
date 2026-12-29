from pathlib import Path
import re
d=Path('/workspace/rebuild/notes')
items=re.findall(r'^\| ((?:Theorem|Definition|Proposition|Lemma) \d+) \| (\d+) \| (.*?) \|', (d/'index.md').read_text(),re.M)
checks="""Match|Spanning subgraph, stretch tested on originally connected pairs. Real version explicitly requires continued reachability.
Match|All ordered pairs via univ. Extended distance allows an originally disconnected pair, while losing a connection fails.
Match|Finite subset of ordered pairs. Meets and the floor argument preserve the fixed real allowance for integer distances.
Repair|Signed coefficients have total absolute value at most one. Only nonzero terms must match. Adding a distinct point at zero weight defeats the literal formulation.
Scoped|A nonempty segment between marked ports with no marked vertex in its interior. Classification uses simple paths. Positive length removes degenerate zero moves.
Match|Next outer location minus current location, with integer coordinates cast to reals.
Match|Dot product divided by the norm of the reference direction, with sign retained. projection_delta connects this to the graph price.
Match|Length divided by the outer span. unit_total uses K times the direction norm because the endpoints differ by K copies of that direction.
Match|Length minus priced projection. In the ledger this is the edge-list length less the difference of outer charges.
Match|Subtract terminal minus initial potential. The coordinates of the two endpoint inputs agree.
Match|Componentwise difference of actual and reference inner displacements, defined for the forward situation with a specified output.
Match|2n edges and factor 2(log₂ n rounded down + 1). The lower statement rules out sublog stretch for each fixed budget even eventually at every size. The real version assumes the sublog condition on the ceiling.
Match|Arbitrary fixed budget and nonnegative sub-seventh real function. The eventual strict inequality with every positive factor rules out a linear-size family. Arbitrarily large witnesses suffice.
Scoped|At most n+p² edges give exact distances. The lower statement instantiates zero error and requires p≤n², inherent for sets. Its dependency is the independent integer pairwise construction.
Scoped|For any fixed real error and budget, p²/n tending to infinity and realizable p. The hard set is padded to exactly p after choosing the strict error slack.
Match|Uniform constants precede the real budget b. For every threshold there is a graph with n≤(A b⁸⁰ d)⁷ and gap ≥d. Positive n forces positive d and A.
Match|Fixed sufficiently large real b precedes the comparison constant. Both n≤Bp² and p²≤Bn hold on unbounded sizes. Gap ≥b, with a larger budget parameter used for strict failure in T4.
Scoped|Informal existence made precise by actual products with growing size and gap, local costs, canonical forward moves and a budget obstruction. No historical comparison theorem.
Match|Angular constraints supply nonnegative vertical increments and 2w dy≤h dx. Maximal horizontal advance lands in the target strip. No Euclidean length cap is needed.
Scoped|Grid.size, Grid.canonical and exact_partition supply all five properties. Pair factors lie in [1/9,1/4] and edge factors in [1/18,1/2] for radius and height at least two.
Scoped|Pre-pruning on active vertices. Any plug equivalence, positive integral length z including 1, z times direction count at most inner area, dimensions for floor counts. Length factors [1/4,22], density factor ≥1/648, simplicity and disjointness. No generic uniqueness conclusion.
Match|c≥2. Explicit box, signed support, angular cap arctan(2/c¹⁰⁰), and maximum at index 1. Stronger than checking ordinary concavity.
Scoped|On the selected divisible inner grids, 4p²=c¹⁰⁶ times area and edge count is proportional to c times area. Apply the base partition and uniqueness to these grids.
Repair|Uniform circular count is at most 1+ψt²/6 for r=t³≥10⁹, allowing wraparound. A sector through one point forbids the literal uniform bound. Strict dot inequality and signed support hold.
Scoped|Joint scale 10¹⁵ c⁶β≤t²≤2·10¹⁵ c⁶β with c≥10000. Suitable supplies the annulus and first octant. Rank gaps yield c⁻¹⁰ separation inside a c⁻⁵ arc. Equal positive stripe size needs compatible parameters.
Scoped|Width n, height 2n, radius T³≤n/4. Counts are proportional to T² n²/c⁵ and T⁵ n/c⁵. Apply L3 for path properties. The area test alone is insufficient.
Repair|Retain all inner vertices and active subdivision slots. Apply live_bounds with area_scale, live_pairs with pair_scale, active_density, pruned_partition, pruned_disjoint and pruned_total. Connector length is the positive floor of the ratio.
Match|Backward excess ≥L, where L=2³⁰ c²⁰ d and T²=(1.4·10¹²)² c¹³⁰ d. This gives the claimed T²/c¹¹⁰ scale.
Match|Zigzag excess ≥4m=4L/c, hence the T²/c¹¹¹ scale. The separate chord estimate improves the radial contribution to 1/t.
Match|Different stripes give distinct inner directions by plug_iff. Projection loss and the crossing lower bound give raw excess ≥d, proportional to T²/c¹³⁰.
Match|The stationary potential change is at most the internal walk length. The small coordinate is vertical.
Match|Any reachable incident output in any inner subgraph. After multiplying by positive iX the result is dy+i dx≤d iX. Negative d is allowed.
Match|Equality of directions forces equality of reference inner lengths. The displacement bound and advance cap yield nonnegative adjusted excess.
Scoped|For an expensive decomposition, twice the excess is at least d. Cuts exist for all simple pair competitors. The graph representation includes isolated reserve vertices.
Scoped|For a quiet decomposition one foreign connector edge forces an extra whole length 4m. The inner contribution is bounded separately without counting a partial connector as a full one.
Scoped|For simple competitors one foreign connector edge suffices for excess ≥d/2. The competing-walk lower bound in the main proof also has a separate contraction argument.
Scoped|Every nonnegative radius admits a set. The asymptotic lower bound starts at cube root 1000 and smaller radii may use the empty set. No assertion that citation [11] itself proves signed convexity.
Match|Half-open support pieces are pairwise disjoint and recover the walk on appending the final endpoint. Four classes are exhaustive, exclusive for positive interior count. Own records the reference connectors.
Match|Telescoping outer charges gives the actual excess. Amounts enforces cuts of the given walk, and summation is universal on such cuts.
Match|Potential differences telescope to zero for the demand endpoints, so adjusted and raw sums agree.
Scoped|Divisibility yields common horizontal displacement w−⌊r/2⌋. Even c makes the half integral in the actual family. A further step overshoots because the starting coordinate is positive.
Match|The inverse matching gives equal inner directions if and only if the outer vectors lie in a common stripe.
Match|Crossing gives w−2r≤length·r. Canonical length obeys length·(r−c)≤w. The aspect equation translates both into the stated units.
Match|The upper fraction has numerator w/(r−c)+4m and denominator T³−1/T. unit_scale separately gives the asymptotic bound.
Match|Projection ≤t³(1−1/(4c²⁰)) uses the narrow arc and interstripe separation. The relevant paper item is L8(5b).
Match|For raw excess at least d, the adjusted value lies between 1/2 and 3/2 times it. All three expensive cases meet the threshold.
Match|Equality of plug direction gives equal inner translations in both coordinates. This proves the update without the printed missing horizontal denominator.
Match|The vertical difference between (k+d) and k copies of the reference generator is dY, with twiceY identifying the triangular sum.
Match|For feasible LP1, one optimum has at most one nonzero weight in total. Valid zero-weight indices supply unused terms. Walk counts ensure feasibility.
Match|Both support inequalities hold for all walks and feasible real weights. A positive horizontal residual does not require assuming an endpoint neighbor.
Match|The negative case has the same stated upper bound. A negative optimum can occur at i=1, so the proof avoids the claimed nonnegative optimum.
Match|The zero case gives an upper bound. strict_zero realizes residual −1 at true shortest length. Equality in the printed proof is unnecessary.
Match|Neighbor transfer preserves the other family, the exact horizontal sum and nonnegativity, with no objective loss. A missing neighbor receives zero.
Match|Existence for feasible data follows from the single-column optimum. Direct cancellation preserves the horizontal difference in either ordering.
Match|The stronger one-column existence result suffices. Direct second-family compression at j=c has the correct sign for the negative denominator.""".splitlines()
assert len(items)==len(checks)==55
with open('numbered.tsv','w') as f:
    print('Item','Page','Source file and line','Finding','Second-reader assessment',sep='\t',file=f)
    for (name,page,ref),row in zip(items,checks):
        print(name,page,', '.join(k+':'+l for k,l in re.findall(r'Unlayered/(\w+).lean#L(\d+)',ref)),*row.split('|'),sep='\t',file=f)
supp=[line.split('\t')[:2] for line in (d/'claims.tsv').read_text().splitlines()[1:]]
notes="""Match|Multiplicative and RealStretch cover both rates internally, with ceiling convention on real lower stretch.
Context|Bibliographic, historical and algorithmic comparisons were checked for scope only. No reliance on their truth.
Match|Preservers.preserver has the stronger explicit finite bound n+p².
Match|two_of_five takes the sub-seventh threshold at the chosen budget coefficient. floor_error handles nonintegral allowances.
Scoped|four_of_six uses a budget parameter exceeding the floor of the allowance. The count cap comes from cardinality of Fin n × Fin n.
Scoped|Grid.canonical and WalkEdges.exact_partition realize the two assumed outer properties for the base graph.
Match|Subdivision.amplification yields (k+1)(length+1) after a missing link on a used edge. expand supplies the comparison walk. k=0 yields the original step.
Scoped|An arbitrary missing edge must be covered. The grid has this property. sparse bounds edges by 2N for k≥1. The limiting proportion of new vertices is explanatory arithmetic.
Scoped|The plug is global per direction. shared_point ensures one visitor per direction at a cell. The two signed incidences per visitor are an interpretation of the slot count.
Scoped|composed_unique applies to every demand of the actual pruned product. It is stronger than shortestness and requires the concrete setup.
Scoped|The chosen density dominates a fixed budget. many_absent proves more than half of the relevant inner blocks are damaged on some route. There is no arbitrary-budget statement for a fixed graph.
Scoped|copy_penalty and aligned_gap account for missing inner edges. For a foreign connector use L19. This gives lower bounds and allows disconnection.
Context|At most one common edge rules out a shared two-edge turn. Realizing distinct assignments needs enough inner paths. No formal theorem about a hypothetical alternation implementation.
Scoped|Main.lemma1 gives the positive existence result. In the archived counterexample the direct cost 9 exceeds the two-step cost 8. This is a general framework example outside the grid theorem.
Context|A cluster of size m can afford O(√m) demands by T3. Specific clustering and path choices are outside the statement.
Repair|A corner at (1,h) has no visitor. mean_load gives the right scale for nonterminal visits averaged over cells via ∑ length. No universal per-copy lower bound follows.
Context|Open problems, possible future implementations and comparisons with earlier work. No internal lemma is needed for a conjecture.
Repair|Use nonzero coefficients for signed representations. The factorial divisibility choice makes the actual dimensions legal.
Match|AngleGrid supplies the slope bound. The coordinate cap is enough, even though the legal vector (2,2) has norm greater than radius 2.
Scoped|Positive dimensions for the floor comparison are essential. The direction-and-source index injects into pairs and w/(2r)≤length≤2w/r.
Match|Unique edge ownership and signed-step rigidity are separate facts. The former counts edges, while the latter forces every no-longer walk to agree stepwise.
Scoped|Use the product before deleting unused inner edges. incidence slots count potential ends. The size estimate itself follows directly from the reserved-slot representation.
Match|Simple paths cut at input ports. The connector count and outer abscissa distinguish the four cases. Own identifies canonical steps in the setup with internal subdivision vertices.
Match|projection_delta links the signed geometric formula to the ledger. totals is an actual decomposition identity.
Scoped|The short crossing and long crossing share a target. A shortest connection yields a negative simple move, relative to the reference charge. No embedding into a complete competitor for that demand is asserted.
Match|twiceY handles parity, parabola controls successive differences, and the maximum angle is attained at index 1. Signed exposure uses the opposite orientations too.
Scoped|Widths.widths uses an even parameter and factorial stride. equal_x gives the last in-bounds point and translate fixes the vertical shift at fixed direction.
Match|InnerCounts gives finite estimates in the aspect-ratio family, including the exact squared pair formula.
Repair|The shell has angular separation and signed exposure. The uniform count includes one point for arbitrarily narrow sectors.
Alternative|Arc uses a common angular bin in the first octant. Ribbons selects alternating blocks of ranks to leave enough separation. The reflection procedure is bypassed.
Repair|The 12k by 24k example with radius 4k passes the area comparison. RoundGrid instead requires width at least four radii.
Match|The address map and counting produce a bijection. Its inverse matches inner directions with the stripe equivalence classes exactly.
Repair|Positive floor 4m with 4m−1 private vertices. The residual 2β is nonzero. Pruning removes unused inner edges and reserved slots, retaining all inner vertices. The suggested alternate terminal is outside scope.
Match|pruned_partition, pruned_disjoint and pruned_total certify the edge partition. active_density and live_bounds transport the scale from reserved to active vertices.
Match|Ports.crossing and canonical_length, the signed backward advance and unit_scale give the stated direction and orders.
Match|Two connectors cost 8m. The difference of advances leaves excess at least 4m. The independent chord estimate includes the annulus thickness.
Match|RadiusProjection handles the coefficient 1/4. RoundPrices and LocalMoves pay for crossing slack directly. absorbs_two also verifies the printed constant scale.
Match|Potential lies between zero and d/2. Its change has absolute value at most d/2.
Repair|The vertical increment has absolute value at most c² for a signed step. The horizontal component in the printed justification cannot supply that bound.
Match|translate implies both coordinates of the update. slope_repair distinguishes cross multiplication from the incorrect printed product.
Match|Incident.lemma15 accepts independently chosen reference and output labels. Actual distance is used only for reachable pairs.
Match|Same direction fixes the translation, and the projection cap gives the raw-cost comparison used by lemma16.
Scoped|count_steps aggregates signed steps along any walk, preserving both translated sums. LP1 omits the total count. The general tuple-to-count observation follows by the same summation, with no separate IP1 optimum theorem.
Match|The two supporting lines prove all three conclusions. The negative and zero examples exclude only faulty intermediate inferences.
Match|With at least one costly move, the total adjusted excess is ≥d/2.
Match|quiet_links counts edge occurrences. quiet_totals bounds both subtotals, and equality in the progress bound forces alignment. The separate direct argument uses Prices.short.
Match|The two decomposition cases cover simple paths. For a lower bound against arbitrary subgraphs it suffices to choose a shortest reachable walk.
Match|half_route uses a strict half-budget. The proof in the main closure counts only inner edges and invokes the aligned penalty.
Match|Choosing width 4dT³ bounds size by a constant times c⁵³⁴s¹⁴. Since d=s², replacing 534 by 560 gives the stated powered inequality.
Match|With fixed parameter the outer radius and gap are fixed while width grows. The comparison constant for the squared demand count can depend on budget.
Alternative|The shell supplies annular lattice points independently. The paper’s interpretation of the earlier bibliography has no role in this proof.
Repair|Nonzero antipodes violate the signed condition. First-octant strict exposure suffices and restricting the set preserves the support property.
Alternative|The production construction bypasses the polygon argument. The short-difference count assumes injectivity. The separate explanation of distinct successive differences is mathematical prose.
Match|The nonzero lattice square has size 4⌊m⌋(⌊m⌋+1)≤8m². Substitute the cutoff to recover the discard budget for injective differences.
Repair|Nonwrapping angular order, positive x and width below one force coordinate monotonicity. A cycle through (4,3) and (3,4) reverses signs. skipped_gap uses the nonwrapping hypotheses.
Alternative|Direct angular separation gives the wrapped count. A singleton can have arbitrarily small angular span, so the original perimeter estimate needs care. No hull certificate is claimed.
Alternative|The squared chord dominates radial spread for every selected pair. This avoids the cap computation and order-dependent thinning. Those steps have prose discussion only.
Repair|Adding positive mass on the zero column leaves the constraint and objective unchanged. The explicit nonsparse optimum is a counterexample to universal sparsity, consistent with P12.
Match|The two masses are weighted horizontal sums. Reassign proves that the second-family coordinates are unchanged and the objective cannot decrease.
Match|Subtracting the smaller adjacent mass from each keeps the difference unchanged and increases objective by the removed amount. cancel_pair proves the required weak inequality.
Match|X(c)≤X(j)<0 and Y(j)≤Y(c)≤0. The replacement coefficient is nonnegative and preserves the horizontal sum. The independent sparse optimum proof gives the existence conclusion.""".splitlines()
assert len(supp)==len(notes)==61
with open('supporting.tsv','w') as f:
    print('ID','Page','Heading in notes/claims.tsv','Finding','Second-reader assessment',sep='\t',file=f)
    for i,((page,name),row) in enumerate(zip(supp,notes),1):
        print(f'S{i:02}',page,name,*row.split('|'),sep='\t',file=f)
add=re.findall(r'^\| (\w+) \| \[(\w+)\]\(\.\./Unlayered/\w+.lean#L(\d+)\) \| (.*?) \|',(d/'additions.md').read_text(),re.M)
desc="""path_eq|Edge inclusion determines a simple path with the same fixed ordered endpoints.
combine|Equality for the concatenated charge forces equality in both adjacent pieces.
step|A quiet step contributes zero or one forward count. Saturation in the latter forces the canonical chain.
force|Induction over the quiet cut propagates the forced-chain property.
all_chains|A simple walk at most as long as the reference has no costly step for positive gap. Equal progress then forces every chain.
all_blocks|Pass to the graph of the competitor’s edges. Any missing reference block contradicts the aligned penalty.
unique|Shortestness supplies simplicity. Inclusion of all canonical edges then gives equality of walks.
composed_unique|Injective mapping from the active induced graph transfers uniqueness for every demand in the round setup.
long_direction|The example (2,2) passes the grid hypotheses but has squared length 8>4.
outer_width|The scaled example satisfies the area condition while violating the four-radius width condition.
shared_point|Equal position and direction force the same demand and the same step, including endpoints.
copy_load|The direction projection is injective on requests visiting one outer cell.
incident_bound|The visitor-by-Boolean product bounds possible incidence slots. Interpreting actual connectors as slots needs the injection argument.
empty_corner|No visitor can reach the top-left cell, even when counting terminal visits.
mean_load|Summed nonterminal visits are between area times direction count divided by 18 and by 2.
stationary_component|Both orientations have absolute vertical increment ≤c².
largest_angle|Index 1 has the greatest angle by monotone comparison of positive-denominator slopes.
half_route|For disjoint finite route sets, retaining strictly less than half their union leaves some route strictly below half.
quiet_links|For positive interior count, the filtered list counts exactly k times the connector length. It handles repeated edge occurrences.
quiet_totals|At least K reference inner lengths remain after subtracting connectors. Lack of coverage forces at least K+1 connectors.
zigzag_chord|The cosine identity and radial thickness give length ≤1/t+ψt³.
cancel_pair|Subtract the common minimum from opposite weights, preserving the difference without decreasing objective.
compress_second|The extreme reversed column at c reproduces the horizontal contribution with weakly better vertical value.
case_bounds|Both linear upper bounds hold simultaneously for every feasible vector of nonnegative real weights.
nonsparse_optimum|At i=1 and b=1, two positive weights, including the zero column, attain the optimum.
negative_endpoint|A negative residual at i=1 forces positive reversed mass, making the entire objective strictly negative.
count_obstructions|Arithmetic witnesses for the failed small-radius sum and the mismatch between Euclidean and taxicab cutoffs.
short_vectors|Bounding by the integral square with zero removed gives the Euclidean count for every m≥0.
short_differences|Injectivity and nonzero differences are explicit hypotheses. The cutoff gives at most αt²/2.
cyclic_signs|Checks radii and opposite signs for the two-point cycle. The supporting dot calculation 24<25 is separate.
radial_step|Raising both nonnegative integer coordinates strictly increases the norm by at least one.
ordered_signs|With positive x, nonnegative y and radial difference below one, larger angle forces weak x decrease and weak y increase.
skipped_gap|Coordinate monotonicity suffices to bound the earlier gap by the later one.
negative_piece|Cutting a negative simple walk produces a negative same-stripe move. Costly and stationary moves cannot be responsible.
cheap_start|A shortest connection between marked endpoints preserves the strict loss and supplies a simple cut.
collision|Two different inner demands end together. Index 1 takes more than L steps and index c takes L.
negative_move|Use the short crossing and the reference connector from a common outer source. The certified witness is local.
slope_repair|For positive k,y and x>1 the valid identity is x(ky)=y(kx). The unscaled left side is smaller.
absorbs_two|The chosen length 4m is at least 8c²⁰, providing room for the constant crossing loss.
ratio_remainder|Area divided by cβ leaves exactly 2β>0. This justifies the floor qualification.
radius_large|For fixed positive integer budget both radius and gap can exceed the same arbitrary bound.
infeasible_count|The finite universe of ordered requests has size n², ruling out n²+1.
zero_coefficient|A representation using coefficients 1 and 0 can list a distinct unused point.
ends|Recombining the chosen ordered representatives recovers the original undirected edge.
adj|Each oriented representative is adjacent in the input graph.
step|Each original adjacency gives a walk of exactly k+1 edges irrespective of representative orientation.
expand|Concatenation multiplies the length of a given walk by k+1.
extend|An intact edge extends an original walk avoiding the cut at cost k+1.
slot_iff|The two-sided reach invariant agrees with the node invariant at each slot, including both endpoints.
across|Either orientation of an uncut link propagates the invariant in one step.
track|The invariant advances by the length of an arbitrary link-avoiding walk.
amplification|A missing link on a used edge of a unique shortest route adds at least k+1 over its expanded length, including k=0.
sparse|For k≥1 the graph has V+kE vertices and at most (k+1)E≤2(V+kE) edges.
tail_walk|A suffix from a ray point to its target has the exact remaining length.
two|The inner ray has at least two edges under the standing width and start conditions.
strict_zero|The actual shortest distance equals the reference length despite zero horizontal and −1 vertical residual, for c≥3 and h≥10.
actual_negative|At index 1, a reachable critical target has negative residual at the true distance and an attained negative LP optimum, for c≥2 and h≥4.""".splitlines()
assert len(add)==len(desc)==57
with open('additions.tsv','w') as f:
    print('Module','Name','Source line','Origin','Second-reader assessment',sep='\t',file=f)
    for (m,n,k,origin),row in zip(add,desc):
        a,b=row.split('|')
        assert a==n
        print(m,n,k,origin,b,sep='\t',file=f)
