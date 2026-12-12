# Source notes

These notes concern [arXiv:2410.20471v1](https://arxiv.org/pdf/2410.20471v1).
The SODA abstract agrees on the displayed rates. The full proceedings text was
unavailable for comparison.

## Theorem 9's demand parameters

The printed proof passes projected demands to the DAG algorithm and uses
the budget at the original demand and endpoint counts. Projection can
lower the source count while keeping every demand pair distinct. On the
four-vertex example, two distinct requests with sources 0 and 1 project
to two distinct requests with source 0. Monotonicity of the budget in
the projected counts supplies the comparison for the contracted variant.
[Checked source-count example](OnlineReachabilityPreservers/DagOriginalLabels.lean#L124)
· [Contracted variant](OnlineReachabilityPreservers/DagReduction.lean#L202).

For an arbitrary pointwise budget, use the original vertex labels and
make each condensation edge available between all original vertex pairs
in its endpoint components. Each auxiliary edge projects to a condensation
edge, so the auxiliary graph is acyclic. The DAG algorithm receives the
original arrival list, preserving `n`, `p`, and the source or sink count.
The fixed original connectors handle requests within components. The
lift of the selected auxiliary edges costs at most one original edge per
selected edge, with at most `2n` connector edges. The prefix guarantee
and the stated edge bound both hold with this construction.
[Auxiliary DAG](OnlineReachabilityPreservers/DagOriginalLabels.lean#L38)
· [Prefix guarantee](OnlineReachabilityPreservers/DagOriginalLabels.lean#L66)
· [Exact edge bound](OnlineReachabilityPreservers/DagOriginalLabels.lean#L108).

## Path-system conventions

Section 2.2 describes a set of nonempty vertex sequences. The path-system
definition in [8] uses a multiset and requires each vertex to occur at most
once on a path. Separate copies can participate in a 2-bridge. Lean uses
indexed simple paths and permits empty positions as padding of mass zero.
At positive vertex budgets, every maximizing family has nonempty paths.
Filling an empty position with a singleton increases the incidence mass
and preserves the bridge exclusions at the same cutoff.
[Bridge Girth, Definition 6](https://arxiv.org/pdf/2212.11944v4)
· [Checked nonemptiness](OnlineReachabilityPreservers/LocalOrderExtremal.lean).

## The exact path count needs the indexed convention

With distinct nonempty simple input paths, the exact budget \(p=n^2\) is
already impossible for \(n\ge3\) under half-bridge exclusion through size
three. Section 2.2 explicitly counts degenerate bridges. At most \(n\) rows
can be singletons. Every longer row has a different first ordered pair,
since equal first pairs give a half-2-bridge.
The budget would force every off-diagonal ordered pair to occur. Choose
three distinct vertices \(x,y,z\). Whichever of the rows starting with
\((x,z)\) and \((y,z)\) arrives later is the river of a half-3-bridge.
The first step goes between \(x\) and \(y\), and the other row gives the
last step. Full exclusion through size three also forbids the witness.

For positive \(n,p\), if repeated labels are allowed within a path,
distinct constant rows of increasing lengths have unbounded mass and
exclude every full bridge. The cited simple indexed convention avoids
both problems. With distinct simple paths and an *at most* budget, deleting
empty and singleton rows from any simple indexed system preserves either
exclusion at cutoffs of at least two and loses at most \(p\) incidences.
Every retained row is distinct and the arrival order is inherited.
[Exact count obstruction, budget comparison, and unbounded sequence mass](OnlineReachabilityPreservers/DistinctPathBudgets.lean).

When the positive exact counts admit a distinct nonempty simple family, a literal
maximum exists. An unused vertex could extend one path. A bridge cannot
use the added vertex, since each bridge corner occurs on two distinct
paths. Hence the maximum reaches both original counts. At input mean
length above four, the frozen lower length cap forces each output row
to have at least two vertices. Half-two exclusion makes these rows
distinct. At mean length at most four, disjoint paths, distinct
singletons, and directed bipartite blocks give distinct witnesses.
In the odd vertex boundary case, one singleton at each block vertex
supplies the extra unit of degree. This gives the frozen caps relative
to the original mass, including at the literal exact-count maximum
for half cutoff four and full cutoffs three through six.
[Feasible literal maximum](OnlineReachabilityPreservers/DistinctPathBudgets.lean)
· [Literal cleaning](OnlineReachabilityPreservers/FrozenDistinctCleaning.lean).

## Lemma 25 has a false denominator

For an upper bound \(m\), mean at least \(a\), and threshold \(t<a\), the printed
proportion \((a-t)/(m-a)\) can exceed 1. Take \(x=(1,1,2,2)\), \(m=2\),
\(a=3/2\), and \(t=0\). The printed proportion is 3. The corrected denominator is \(m-t\).
If \(k\) values meet the threshold, the total is at most \(km+(n-k)t\).
Thus \(n(a-t)\le k(m-t)\). Lemma 26 only requires a constant fraction in its
uses, for which the corrected bound suffices.

## Theorem 38 prints two different recurrences

The numerator of the update read from Lemma 37 is \(7b-2b^2-2\).
Theorem 38 defines its update with numerator \(7b-b^2-2\) and otherwise the
same denominator \(11b-4b^2-3\). From \(b=2/3\) they give \(16/23\) and
\(20/23\), respectively. The latter exceeds the stated upper endpoint
\(0.701\) in one step. The intended numerator gives the printed cubic
\(4b^3-13b^2+10b-2\) by clearing the denominator in the fixed-point equation.
The last paragraph also requests an exponent strictly above the limiting
exponent. Approximation for convergence should be from below. Its proposed
exponent slack changes signs between the two consecutive displays.
[ExponentLimits](OnlineReachabilityPreservers/ExponentLimits.lean) verifies
the root bracket, the increase of the corrected sequence from below, and
the limits of both online exponents. The limiting incidence theorem absorbs
each finite coefficient into a positive vertex power in the middle range
of path counts. The initial cubic bound handles the two other ranges.
[Unrestricted limit](OnlineReachabilityPreservers/LocalOnlineLimit.lean).

## Lemma 42 doubles the displayed vertex exponent

Write \(M=\ell p=dn\) and \(h=Cp/(\ell d^2)\). The third term of the
comparison \(\ell^2d^2\lesssim\ell^{1/b}d^2h^{1/b}\) yields
\(M^{2b+2}\lesssim n^2p^{2b+1}\). The resulting vertex exponent is
\(1/(b+1)\). Lemma 42 prints \(2/(b+1)\) in the statement and the
concluding rearrangement. Theorem 43 uses the correct value through
\(2-2b'\) for \(b'=(2b+1)/(2b+2)\).
[BootstrapArithmetic](OnlineReachabilityPreservers/BootstrapArithmetic.lean)
checks the rearrangement from that term, with explicit positive parameters,
and its agreement with the recurrence.
[OfflineArithmetic](OnlineReachabilityPreservers/OfflineArithmetic.lean)
checks the full three-term rearrangement over the iteration's exponent range.

## The displayed derivative in Lemma 31 has overlapping cases

Take \(n_1=16\), \(\ell=1\), \(d=4\), \(a=8/11\), \(b=7/10\), and \(x=8\).
The first and third intervals both contain \(x\). Their values are
\(C\) and \((6/11)2^{17/11}C\), respectively. The preceding envelope
is \(Cx\) near \(x=8\).
[SourceAudit](OnlineReachabilityPreservers/SourceAudit.lean) checks the overlap
and the two values for positive \(C\). The [acyclic moment proof](OnlineReachabilityPreservers/SecondMoment.lean)
orders the lengths and bounds clipped powers directly.

## The displayed derivative in Lemma 40 has overlapping cases

Take \(n_1=256\), \(\ell=4\), \(d=16\), \(h=4\), \(b=7/10\), and \(x=24\).
The first and third intervals both contain \(x\) and give slopes \(4C\)
and \(32C/\sqrt{24}\). The preceding envelope is \(4Cx\) near \(x=24\).
The [checked overlap](OnlineReachabilityPreservers/SourceAudit.lean) and
[offline moment proof](OnlineReachabilityPreservers/OfflineMoment.lean)
give the discrepancy and a derivation of the estimate from a subcritical power.

## The path split can create a forbidden bridge

Take the ordered path family `[(0,1,2,3), (3,0), (2,1)]`.
There is no 2-, 3-, or 4-bridge. Splitting the first path into the consecutive
halves `(0,1)` and `(2,3)`, before the other two paths, creates a 4-bridge.
Its arcs are `(2,3)`, `(3,0)`, `(0,1)`, and its river is `(2,1)`. The last
arc precedes the river. This disproves preservation under the displayed split
in the general path-system scope of Lemmas 23 and 39. The example has no common
vertex order.
[SplitAudit](OnlineReachabilityPreservers/SplitAudit.lean) checks both the absence of
any original bridge and the presence of the new half-4-bridge.
[SplitPreservation](OnlineReachabilityPreservers/SplitPreservation.lean) proves
that disjoint consecutive splits preserve the bridge condition at every size
in the acyclic scope. [Regularization](OnlineReachabilityPreservers/Regularization.lean)
uses this to prove the upper caps with at most twice the ambient budgets.

Lemma 10 of the cited *Bridge Girth* measures regularity against the
cleaned witness's own averages. The proof of Lemma 23 here fixes the
averages of the starting maximizer, and Lemma 39 refers to the same
argument. Appendix B of *Bridge Girth* also asserts that its path split
preserves bridge exclusion. The checked example above disproves that
intermediate assertion for arbitrary local orders. The existence of a
cleaned witness is a separate claim.
[Bridge Girth, Lemma 10](https://arxiv.org/pdf/2212.11944v4#page=15)
· [Bridge Girth, Appendix B](https://arxiv.org/pdf/2212.11944v4#page=62).

The midpoint counterexample can also run to termination under the printed
averages. Start on eight vertices with the paths
`[(0,4,5,1,2,6,7,3),(3,0),(2,1),(7,6,5,4)]`. Every vertex has degree two,
the mean path length is four, and every bridge is excluded. The lower caps
already hold. Only the first path is longer than the mean. Replacing it by
its two consecutive halves gives the chain \(2\to3\to0\to1\) and river
\((2,1)\), with the last arc earlier than the river. After the split every
vertex still has degree two and every path has length at most four.
The split increases the path count from four to five.
The same chain occurs in the evaluated factor-four block construction on
a padded, fully bridge-free input with eight vertices, 37 paths, and 46
incidences. Its exact block widths are 23 for degrees and four for lengths.
The padded system uses repeated singleton rows under the indexed convention.
Both inputs admit larger fully bridge-free systems at their original budgets.
The examples refute pointwise bridge preservation under the displayed
operations. The original-average existence conclusion at half cutoff four
has a replacement proof for indexed simple paths. Higher half cutoffs and
the remaining finite full cutoffs are tracked in the statement map.
[Checked average-width examples](OnlineReachabilityPreservers/AverageSplitAudit.lean).

The printed Lemma 23 split can also fail on a maximizing input. On four
vertices, take the three distinct rows `[(0,1,2,3),(2,1),(3,1,0)]` in
that order. They exclude all last-arc half bridges and attain mass nine.
Three half-two-free rows can have at most one vertex in all three, since
two common vertices would have the same order in two of the rows. Thus
nine is the exact half maximum at these budgets.

The frozen means are degree \(9/4\) and length three, and the first
deletion step removes nothing. The only overdegree vertex is 1. Keep its
first two incidences on one copy and assign its incidence on the third
row to a new copy 4. This legal balanced split preserves half-four
exclusion. The only row longer than three then splits into the equal
halves \((0,1)\), \((2,3)\) in place. The shortened system has the
half-four bridge with chain \(2\to3\to0\to1\) and river \((2,1)\).
Counterexamples to this preservation step leave the replacement
cutoff-four cleaning theorem applicable.
[Exact half maximum](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L86)
· [Degree split](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L108)
· [Midpoint split](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L132)
· [Forbidden bridge](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L146).

There is also an exact full maximizer for which the split can fail when
the two subpaths may be arbitrary disjoint subsequences. On four vertices,
the rows `[(0,1,2,3),(3,2,1,0),(1)]` attain the full maximum nine with
three distinct nonempty paths. No initial deletion applies. Assign the
singleton to a new copy of vertex 1, retaining full exclusion. Split the
first row into `(0,1)` and `(2,3)`, and the reverse row into its two
disjoint subsequences `(3,0)` and `(2,1)`. The same chain and river form
a full four-bridge. Section 2 of [8] permits a subpath to be a
noncontiguous subsequence. Its Appendix B proof additionally requires
the two pieces to concatenate to the original row.
[Exact full maximum](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L169)
· [Degree copies preserve full exclusion](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L216)
· [Disjoint subsequences](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L232)
· [Full four-bridge](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L247).

For Lemma 23 at cutoff four, let \(M\) be the mass of the simple indexed
input, \(L=\lfloor4M/p\rfloor\), \(S\) the incidence mass on paths longer
than \(L\), and \(T\) the sum of length excesses above \(L\). Low mass,
small excess, and \(S\ge29M/50\) with large excess have separate
constructions. In the remaining case, each surviving nested reversal
requires two incidences at one vertex. The first is in a late piece of
an overlong path. It has at most one target by the later reverse-partner
bound. Either removing the targets leaves enough mass on the overlong
pieces alone, or one color of a two-color conflict cover leaves enough
mass after selecting the heaviest shorter pieces within the remaining
path budget. The final degree split preserves half exclusion through
four. Quadratic trimming with the exact original vertex width and
peeling at the original means give both budgets, all four original caps,
and at least \(M/5000\). The two budgets are positive and \(M\) is at
least each of them, as at the unrestricted indexed maximum.
[Nested conflict accounting](OnlineReachabilityPreservers/FrozenHalfFourConflicts.lean)
· [Checked half-four cleaning](OnlineReachabilityPreservers/FrozenHalfFourCleaning.lean).

For a fixed collection of ordered, disjoint pieces of a half-4-free family,
half exclusion through size four is equivalent to excluding a retained
nested reversal. Two partners must reverse strictly nested intervals, the
inner partner must arrive later than the central path, and all four steps
must survive, with the two central steps in different pieces. Among
repeated parents, a repeated river parent forces a forbidden parallel pair.
The remaining repeat forces the nested pattern. For simple paths with
positive budgets and mass at least both counts, the stated exclusion lets
the two splits, restriction, and peeling give all four fixed caps, both
original budgets, and at least one sixteenth of the mass. The midpoint example exhibits
the nesting in an eligible original family.
Reordering arrivals does not always remove this pattern. The four paths
`[(0,1,2,3),(3,0),(4,2,1,5),(5,4)]` exclude every full bridge in every
arrival order. Each of the two length-four paths is the inner partner of
the other. Whichever arrives first has a later inner partner. This
six-vertex family also admits a larger bridge-free competitor at the same
budgets.
[Conditional half-bridge cleaning](OnlineReachabilityPreservers/ContiguousHalfCleaning.lean).

Even reordering individual pieces after the midpoint split can fail.
The paths `[(1,6,0),(2,5),(0,2,4,6,3,1),(5,3,4)]` exclude half-bridges
through size four in this order. Every vertex has degree two and the
original mean path length is \(7/2\). The only path above that mean splits
into \(A=(0,2,4)\) and \((6,3,1)\). Write \(B=(5,3,4)\) for the unchanged
last path. The 3-bridge \(2\to5\to4\) has river \(A\) and last arc on \(B\),
so half exclusion requires \(A\) before \(B\). The 4-bridge
\(3\to1\to0\to4\) has river \(B\) and last arc on \(A\), requiring the
opposite order. Both bridges persist after every other printed operation
has terminated. The two constraints obstruct this split and every arrival
permutation of its pieces. A separate cleaned witness meets both original
budgets and all four frozen caps.
[Checked split and order obstruction](OnlineReachabilityPreservers/HalfFourSplitOrderAudit.lean#L103).

Mirroring cuts between adjacent shared vertices gives another way to keep
the original caps. Full exclusion through size three makes the reversed
intervals into chains and pairs a cut with at most one other cut. Projecting
back from these pieces preserves the last-arc arrival condition through
half-bridge size five. A collision during degree splitting would erase at
least two arcs in the projected chain. At half cutoff five this would leave
a full bridge of size at most three, which the input excludes. Using these
splits in the dense case and a separate bridge-free witness in the sparse
case keeps both original budgets, all four frozen caps, and at least
\(M/119\) for simple inputs with full exclusion through size three and a
half cutoff between three and five.
[Mirrored cuts](OnlineReachabilityPreservers/SynchronizedPathSplits.lean)
· [Projection with a collision](OnlineReachabilityPreservers/BridgeVertexProjection.lean)
· [Frozen half-bridge cleaning](OnlineReachabilityPreservers/LocalFrozenCleaning.lean).

The pruning argument in [8], Lemma 20 also works for the half-bridge
condition when processed in arrival order. An omitted incidence marks a
retained earlier incidence at the same vertex. Reusing a mark would give a
2-bridge or a 3-bridge whose last arc was earlier than the river. Lean proves
that at least half the incidences at each vertex survive and that each pair
of surviving paths has at most one common vertex. Under this last condition,
disjoint order-preserving path splits keep both bridge conditions through
size four, even when the paths have no common vertex order. Disjoint
order-preserving pieces suffice through size three without unique
intersections. The half-bridge statements keep the parent path order.
Locally ordered vertex copies preserve unique intersections. They also
preserve full exclusion at every size by erasing repeated vertices on the
projected chain. They preserve half exclusion through size four because
identifying opposite corners of a projected four-bridge would imply a
2-bridge. Neither vertex-split preservation claim needs unique intersections.
The two splits retain all mass
of the pruned system, at most double the ambient counts, and give the
upper caps used in the bootstrap. Restricting the copies back to the
original budgets and pruning low incidences gives the four caps
relative to the pruned input averages. Those averages are at least
half of the original averages.
[Checked pruning](OnlineReachabilityPreservers/OppositeIntersectionPruning.lean)
· [Checked splits](OnlineReachabilityPreservers/CyclicSplits.lean)
· [Local upper caps](OnlineReachabilityPreservers/LocalRegularization.lean)
· [Bridge Girth, Lemma 20](https://arxiv.org/pdf/2212.11944v4).

For actual contiguous pieces, the mirrored-cut argument also lifts a
size-six bridge when the input excludes full bridges through size three.
The slot argument first distinguishes parents of neighboring slots and
slots separated by one other step. The three antipodal pairs of slots
remain. In each pair, the two possible orders of disjoint contiguous
pieces would both give an original full 3-bridge if the parents agreed.
This applies to the actual consecutive width blocks under unique
intersections, where opposite-cut constraints are vacuous. For positive
budgets and mass at least both counts, the cleaned witness meets both
budgets and all four frozen caps and retains at least one sixteenth of
the input mass. In the half-six argument with unique intersections,
full exclusion through size three suffices for the vertex-copy
projection. A repeated projected terminal at position two would make
a full three-bridge with the river and the first two steps. A repeat
at position three would make a projected two-step return, which
unique intersections preclude. The other positions are excluded by
strictness or by the absence of parallel comparisons. The last arc
keeps its label during projection. The indexed and literal witnesses
retain at least \(M/16\) and keep both budgets and the four original
caps. If arbitrary intersections are allowed, pruning before the
rectangle construction and these width splits gives the four
output-average caps with retention \(M/392\) or \(M/7056\),
respectively. The input still excludes half-six and full-three bridges.
[Vertex projection](OnlineReachabilityPreservers/HalfSixProjection.lean#L21)
· [Both splits](OnlineReachabilityPreservers/HalfSixProjection.lean#L62)
· [Starting-average witnesses](OnlineReachabilityPreservers/HalfSixProjection.lean#L113)
· [Output-average witnesses](OnlineReachabilityPreservers/HalfSixProjection.lean#L130).
For half cutoff six with full-three exclusion and arbitrary
intersections, the same two-support crop used at half cutoff five
leaves at least \(K-4K^2/(31M)\) incidences before peeling in the dense
case, where \(K\) is the mass after opposite pruning. At \(K\ge M/2\)
this pays for lower coefficients with sum at most \(7/15\) and
retention \(M/930\). At \(K\ge13M/24\) it pays for both exact
one-quarter lower coefficients and retention \(M/288\). Both choices
keep the original factor-four upper caps and both budgets. There
are indexed and distinct nonempty literal versions.
[Crop score](OnlineReachabilityPreservers/StartingLowerCaps.lean#L20)
· [Prescribed fractions](OnlineReachabilityPreservers/HalfSixStartingLowerCaps.lean#L30)
· [Exact starting caps](OnlineReachabilityPreservers/HalfSixStartingLowerCaps.lean#L71).
The earlier packing that can reorder positions need not make contiguous
pieces in the original order. The six-vertex noncontiguous example
remains a counterexample to using only the opposite-cut constraints.
[Six-bridge lift](OnlineReachabilityPreservers/CyclicSplits.lean)
· [Six-bridge cleaning with unique intersections](OnlineReachabilityPreservers/ContiguousSixCleaning.lean)
· [Noncontiguous example](OnlineReachabilityPreservers/CyclicSplitLimits.lean).

An incidence-girth criterion gives a different proof for arbitrary
cutoffs. For simple rows whose bipartite incidence graph has girth
greater than \(k\), each of the ordinary width splits
preserves the input exclusion at cutoff \(k\), in either mode. Each
bridge of size \(s\le k\) uses exactly \(2s\) incidences. The projection
is injective on those incidences and gives a closed trail. If a label
repeats before the trail closes, splitting there leaves two nonempty
closed trails of total length \(2s\). Each contains a cycle so each
has length greater than \(k\), which is impossible. Comparisons and
half-mode arrival therefore transport with the projected labels.
Forests satisfy the girth bound at every finite cutoff. With both
positive budgets and enough mass, the same proof supplies indexed and
literal witnesses at the original or the output averages.
[Incidence graph](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L207)
· [Bridge projection](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L565)
· [Starting-average cleaning](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L813)
· [Output-average cleaning](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L899).

For the more general incidence condition, consider two edge-disjoint
simple cycles based at any one row or vertex label. Require the sum of
their lengths to exceed \(2k\). Taking the segment between two visits
to a repeated label and the complementary segment gives edge-disjoint
closed trails at that label. Each can be shortened to a cycle there,
preserving the edge disjointness. The converse appends the two cycles,
so the condition is equivalent to injectivity before closure on short
closed trails. Restrictions to rectangles preserve the condition by
injective graph homomorphisms. The starting- and output-average witnesses
therefore keep the same constants and scopes as in the girth argument.
[Cycle-pair condition](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L27)
· [Trail equivalence](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L148)
· [Starting caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L799)
· [Output caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L873).

Checking each incidence cycle against the cutoff separately fails.
Use the river \(0\to3\), the path \(0\to1\to2\to3\) built from three
other rows, and rows \(3\to4\) and \(4\to3\). Add four outgoing
rows from \(3\) to private leaves. The mass and the ambient vertex
budget are both twenty, with nine vertices used, so the degree width
is four.
The original row order places the three-step detour's final row after
the river. Lean checks all original half exclusions. The copies of
\(3\) make the two-step return usable at the end of a new half-six
detour. In the incidence graph, the short and long cycles share only
the terminal and have lengths four and eight. The finite search also
checks that all cycles of length at most six use one edge of the
four-cycle.
[Rows](OnlineReachabilityPreservers/IncidenceCyclePairAudit.lean#L17)
· [Original widths](OnlineReachabilityPreservers/IncidenceCyclePairAudit.lean#L65)
· [New half bridge](OnlineReachabilityPreservers/IncidenceCyclePairAudit.lean#L76)
· [Combined length](OnlineReachabilityPreservers/IncidenceCyclePairAudit.lean#L134)
· [Separate length check](OnlineReachabilityPreservers/IncidenceCyclePairAudit.lean#L206).

The projection uses the cycle-pair condition only at a repeated
original label. Its two occurrences come from distinct occupied
expanded labels, since the bridge uses distinct rows and vertices.
In a consecutive block of a row of length at most the width, every
occupied position has block index zero. Likewise, every occurrence
of a vertex of degree at most the width has incident-row rank below
that width. The pointwise tests therefore use only overlength rows
and overdegree vertices. At the original factor-four widths these
tests give the same starting-average witnesses in both modes and
both path conventions.
[Pointwise condition](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L16)
· [Occupied labels](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L521)
· [Original widths](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L673)
· [Starting caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L778).

A projection that identifies no occupied incidences sends a bridge to
a closed trail of length at most \(2k\). If the trail revisits a label
before closure, cut it at the two visits and shorten both circuits
while keeping their first edges. The marked test keeps these edges
with the same copy, so a bridge projects with distinct arc and river
rows and distinct corners. Check the degree test on the original
graph and the row test on the degree-copied graph.
For simple admissible indexed input with positive budgets and
\(M\ge\max(n,p)\), tests at the original widths give both budgets,
all four starting caps and \(M/16\). For output-average caps the
marked tests are at widths \(\lfloor 2m/n\rfloor\) and
\(\lfloor 2m/p\rfloor\) in rectangles of mass \(m\) when
\(M\le49m\) and \(M>392\max(n,p)\). This gives both budgets,
all four output-average caps and \(M/392\).
[Marked edges after a revisit](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L59)
· [Short-cycle projection](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L20)
· [Bridge projection](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L137)
· [Degree and row splits](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L265)
· [Starting-average caps](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L278)
· [Output-average caps](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L298).

For the row test after degree copying, it suffices to impose the
marked pair condition in the original graph. Mapping a cycle may identify vertices.
Orient each short cycle with its root-incident marked edge first, so
shortening the resulting circuit retains that edge. Edge injectivity
keeps the two cycles disjoint, and their total length does not increase.
The test still uses the incidences of the actual copied row pieces.
[Marks under injective projection](OnlineReachabilityPreservers/MarkedCyclePairTransport.lean#L10)
· [Marks under edge-injective projection](OnlineReachabilityPreservers/MarkedCyclePairTransport.lean#L90)
· [Original graph test after degree copying](OnlineReachabilityPreservers/MarkedCyclePairTransport.lean#L110).

The marked incidences may be packed into the first block at each
vertex and row. Projecting a copied row back to its original row
injects its marked vertices into the original marked vertices, so
both size hypotheses can be checked on the original system. For
simple admissible indexed input of mass \(M\ge\max(n,p)\) and positive
budgets, the marked sets must fit the original widths
\(\lfloor4M/n\rfloor\) and \(\lfloor4M/p\rfloor\). This gives both
budgets, all four starting-average caps and at least \(M/16\).
For supplied simple admissible rows of mass \(K\le M\) on the same
budgets, the fixed-width form gives \(M/R\) under \(8(R+2)M\le9RK\)
when their marked supports fit at the widths determined by \(M\).
[Marked rows at a vertex](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L700)
· [Marked vertices in a row](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L622)
· [Protected degree packing](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L720)
· [Protected row packing](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L650)
· [Bounding marks after degree packing](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L774)
· [Original widths and caps](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L843)
· [Retained mass at fixed widths](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L805).

There is a joint deletion when some marked support exceeds its
width. Select enough incidences to remove the excess on each side
and take their union. Each remaining marked pair was present before
deletion, so both surviving marked supports fit. If the sum of
the original overflows is at most \(M/18\), the protected packing
and trimming keep at least \(M/32\) with both original budgets and
all four starting-average caps. This works at any finite cutoff
in either bridge mode for simple admissible indexed input with
positive budgets and \(M\ge\max(n,p)\). For distinct nonempty input,
cutoff at least two suffices for a distinct nonempty witness.
[Total marked overflow](OnlineReachabilityPreservers/MarkedCycleSupportErasure.lean#L13)
· [One deletion mask fits both widths](OnlineReachabilityPreservers/MarkedCycleSupportErasure.lean#L35)
· [Frozen caps with an explicit overflow charge](OnlineReachabilityPreservers/MarkedCycleSupportErasure.lean#L92)
· [Indexed witness](OnlineReachabilityPreservers/MarkedCycleSupportErasure.lean#L124)
· [Distinct nonempty witness](OnlineReachabilityPreservers/MarkedCycleSupportErasure.lean#L140).

Whole connected components of a finite incidence constraint graph
can be packed consecutively, keeping all labels of each component
in one bin. At capacity \(W\) and maximum component size \(b\le W\),
each bin after the first has at least \(W-b+1\) labels. For original
width \(W=\lfloor4M/n\rfloor\) with \(n>0\) and \(4b\le W\), the bound
on the number of extra bins sums within the one-third budget allowance.
[Width and number of component bins](OnlineReachabilityPreservers/IncidenceComponentPacking.lean#L208)
· [A component stays in one bin](OnlineReachabilityPreservers/IncidenceComponentPacking.lean#L256)
· [Quarter-width budget allowance](OnlineReachabilityPreservers/IncidenceComponentPacking.lean#L126).

Apply component packing to the graph of marked pairs on the
incidences at each original row and vertex. If each component
has at most a quarter of the applicable original width, both
splits preserve the cutoff and all incidences. Each degree-copied row
component injects into an original row component, so the size bounds
can both be checked before splitting. Comparisons inside each piece
keep their original direction, and the pieces follow the parent arrival order.
For positive budgets, simple admissible indexed input and
\(M\ge\max(n,p)\), the one-third allowances give both original
budgets, all four starting-average caps and at least \(M/16\) in either
bridge mode. The distinct nonempty version uses cutoff at least two.
[Degree component graph](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L15)
· [Row component graph](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L24)
· [Vertex copy budget](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L372)
· [Row piece budget](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L413)
· [Component size after degree copying](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L540)
· [Indexed component cleaning](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L618)
· [Distinct nonempty component cleaning](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L637).

If supplied simple admissible rows retain mass \(K\le M\), the
same component tests can use the widths determined by \(M\). Both
original budgets and all four caps at the reference averages hold
with retained mass at least \(M/R\) when \(8(R+2)M\le9RK\).
[Vertex copy budget at the reference width](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L365)
· [Retained-mass component cleaning](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L602).

For a simple admissible input of mass \(M\), let \(E\) sum the excess
sizes of the marked components on both axes above their respective
quarter-width limits. One shared deletion mask removes at most \(E\)
occupied incidences and makes every surviving component fit.
With positive budgets at most \(M\), the indexed cleaning retains
at least \(M/32\) when \(18E\le M\), preserving both budgets, the
cutoff and all four original-average caps. The distinct nonempty
version uses cutoff \(k\ge2\).
[Component overflow](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L246)
· [Shared deletion mask](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L252)
· [Indexed cleaning](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L298)
· [Distinct nonempty cleaning](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L314).

A row or vertex that already fits its width can stay in one bin.
The refined charge counts component excess only at endpoints that
exceed their width. It is at most the original charge \(E\), and
the same bound \(M/32\) holds under the corresponding loss test.
[Single-bin case](OnlineReachabilityPreservers/IncidenceComponentPacking.lean#L296)
· [Charge comparison](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L346)
· [Shared deletion mask at overlong endpoints](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L367)
· [Indexed cleaning at the starting averages](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L460)
· [Distinct nonempty cleaning](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L476).

Local separator deletions can split marked components before packing.
Each induced component must fit the original full width if the endpoint already fits,
or one quarter of that width rounded down otherwise.
The union of the local deletions is an occupied mask with size at most their total.
If eighteen times that total is at most \(M\), the same \(M/32\) guarantee holds
within both budgets, at the starting averages and the original cutoff.
[Shared mask from local separators](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L147)
· [Cleaning from a supplied occupied mask](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L405)
· [Indexed separator cleaning](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L560)
· [Distinct nonempty separator cleaning](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L579).

An occupied mask can also break a marked pair by deleting an incidence
anywhere on either of its two cycles. At each root still over its
original width after erasure, hit every edge-disjoint pair of total length at most \(2k\).
At cutoff five it suffices to hit the squares at those roots. For
simple admissible input and positive budgets at most its mass \(M\),
if eighteen times the mask size is at most \(M\), the cleaned system retains
at least \(M/32\) with both budgets, the original cutoff, and all four starting-average caps.
[Cycle-pair survival](OnlineReachabilityPreservers/MarkedCycleTransversal.lean#L53)
· [Cutoff-five square test](OnlineReachabilityPreservers/MarkedCycleTransversal.lean#L103)
· [Indexed cleaning from a cycle-pair mask](OnlineReachabilityPreservers/MarkedCycleTransversal.lean#L162)
· [Distinct nonempty cleaning from a cycle-pair mask](OnlineReachabilityPreservers/MarkedCycleTransversal.lean#L180).

For caps measured at the output averages, let \(K\) be the mass
after an occupied mask of size at most \(M/2\) is erased.
The mask must hit every original short cycle pair rooted at a retained
row longer than \(\lfloor2K/(49p)\rfloor\) and, in half mode, at a
retained vertex of degree above \(\lfloor2K/(49n)\rfloor\).
These thresholds are bounded by the splitting widths of every
rectangle used by the output-average proof. For simple admissible
input and positive budgets at most \(M\), the indexed output retains
at least \(M/392\). The distinct nonempty version starts with distinct
nonempty paths at cutoff \(k\ge2\) and retains at least \(M/7056\).
Both keep the budgets, the cutoff and all four output-average caps.
[Exact cycle-pair survival test](OnlineReachabilityPreservers/MarkedCycleTransversal.lean#L231)
· [Indexed output-average cleaning](OnlineReachabilityPreservers/MarkedCycleTransversalOutputAverage.lean#L21)
· [Distinct nonempty output-average cleaning](OnlineReachabilityPreservers/MarkedCycleTransversalOutputAverage.lean#L95).

On a quarter-sized rectangle of mass \(m\), use widths
\(\lfloor2m/n\rfloor\) and \(\lfloor2m/p\rfloor\). An endpoint can fit
in one bin or have marked components of size at most one quarter
of its width rounded down. Packing and peeling keep both budgets,
all four output-average caps, the original cutoff and at least \(m/12\).
For positive budgets at most \(M\) and supplied simple admissible rows
with retained mass \(M/2\le K\le M\), test every supported quarter-sized
rectangle of mass at least \(K/49\) in the dense case \(M>392\max(n,p)\).
The output keeps at least
\(M/1176\) indexed or \(M/21168\) for distinct nonempty inputs and
outputs at cutoffs \(k\ge2\), using sublists as the supplied rows
in the distinct nonempty version.
[Packing budget and peeling charge](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L13)
· [Quarter-rectangle cleaning](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L259)
· [Indexed retained-rectangle cleaning](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L347)
· [Distinct nonempty retained-rectangle cleaning](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L406).

The rectangle test follows from a test on the retained system of mass \(K\).
Use reference widths \(\lfloor2K/(49n)\rfloor\) and \(\lfloor2K/(49p)\rfloor\).
Each retained endpoint must fit its reference width or have marked
components no larger than its rounded-down quarter width. Restriction
and relabeling preserve these bounds, and eligible rectangles have
splitting widths at least the reference widths. This supplies the
same indexed and distinct nonempty output-average guarantees.
[Original retained component test](OnlineReachabilityPreservers/MarkedComponentRetainedOutput.lean#L48)
· [Transport to the rectangle](OnlineReachabilityPreservers/MarkedComponentRetainedOutput.lean#L127)
· [Indexed original-label cleaning](OnlineReachabilityPreservers/MarkedComponentRetainedOutput.lean#L138)
· [Distinct nonempty original-label cleaning](OnlineReachabilityPreservers/MarkedComponentRetainedOutput.lean#L154).

Exact rounded quarter budgets give a rectangle of mass at least
\(t=\lceil K\lfloor n/4\rfloor\lfloor p/4\rfloor/(np)\rceil\).
When \(M>392\max(n,p)\), test the retained endpoints at widths
\(\lfloor2t/n\rfloor\) and \(\lfloor2t/p\rfloor\), using the same
one-bin or quarter-component condition. For positive budgets at most
\(M\), simple admissible rows and retained mass between \(M/2\) and
\(M\), the indexed output retains at least \(M/396\). The distinct
nonempty version retains \(M/7128\) from distinct nonempty input
after a repair by same-index sublists, at cutoff \(k\ge2\).
Both budgets, the cutoff and all four output-average caps are retained.
[Exact rectangle mass](OnlineReachabilityPreservers/MarkedComponentExactQuarterOutput.lean#L11)
· [Original-label test at exact fractions](OnlineReachabilityPreservers/MarkedComponentExactQuarterOutput.lean#L107)
· [Indexed exact-quarter cleaning](OnlineReachabilityPreservers/MarkedComponentExactQuarterOutput.lean#L180)
· [Distinct nonempty exact-quarter cleaning](OnlineReachabilityPreservers/MarkedComponentExactQuarterOutput.lean#L215).

For full bridges, ordinary degree copying preserves the cutoff, and
the component test is needed only on retained rows. The degree charge
is at most \(3m/8\) and the packed row charge at most \(11m/24\).
The quarter rectangle keeps at least \(m/6\) when \(2n\le m\),
which holds in the dense case \(M>392\max(n,p)\). There the
retained rows are tested at \(\lfloor2t/p\rfloor\).
With simple full-free rows of mass between \(M/2\) and \(M\), the
dense indexed witness retains at least \(M/198\). For positive
budgets at most \(M\), including the low-mass branch gives \(M/392\)
indexed and \(M/7056\) for distinct nonempty original input and output
with a same-index sublist repair at cutoff \(k\ge2\). The cutoff,
both budgets and all four output-average caps are preserved.
[Full row-component rectangle](OnlineReachabilityPreservers/FullMarkedExactQuarterOutput.lean#L165)
· [Dense full exact-quarter cleaning](OnlineReachabilityPreservers/FullMarkedExactQuarterOutput.lean#L195)
· [Indexed full retained-row cleaning](OnlineReachabilityPreservers/FullMarkedExactQuarterOutput.lean#L235)
· [Distinct nonempty full retained-row cleaning](OnlineReachabilityPreservers/FullMarkedExactQuarterOutput.lean#L254).

Take a quarter rectangle of simple full-free paths with mass
\(m\ge2n\) and positive budgets \(n,p\). After ordinary degree copying,
a same-index sublist repair leaves mass \(K\ge m-E\). Each repaired
row must fit the width \(L=\lfloor2m/p\rfloor\) or have marked
components of size at most \(\lfloor L/4\rfloor\).
The degree peel costs at most \(3m/8\) and the row peel at most
\(m/8+K/3\). The result has mass \(X\) with \(m\le6X+4E\), obeys both
original budgets and all four caps at its own averages, and preserves
full exclusion at the supplied cutoff. If one fitting rectangle also
satisfies \(M\le33m\), a copied-row component charge at most \(m/8\)
gives \(X\ge M/396\). In the dense branch, exact quarter selection
supplies the mass condition when the retained input carries at least
\(M/2\). Bounding the charge on every fitting rectangle meeting this
mass condition suffices. The indexed theorem uses the existing
low-mass witness for \(M\le392\max(n,p)\). The distinct nonempty version
gives \(M/7128\) with a same-index sublist of the original input and
\(k\ge2\).
[Peeling charge](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L175)
· [Additive quarter bound](OnlineReachabilityPreservers/FullMarkedExactQuarterOutput.lean#L121)
· [Copied row-component charge](OnlineReachabilityPreservers/FullMarkedQuarterCharge.lean#L19)
· [Exact quarter selection](OnlineReachabilityPreservers/FullMarkedQuarterCharge.lean#L87)
· [Indexed output-average cleaning](OnlineReachabilityPreservers/FullMarkedQuarterCharge.lean#L105)
· [Distinct nonempty output-average cleaning](OnlineReachabilityPreservers/FullMarkedQuarterCharge.lean#L124).

The copied-row charge can be large even for a dense, regular
quarter rectangle that already satisfies all four output-average caps.
Take reverse-order pairs on regular high-girth supports with even
width \(w\ge8\). At cutoff \(k\ge4\) the family is full-free, each
row has length \(w\), and each vertex has degree \(2w\). With budgets
\(4n,8n\), copying at degree width \(w\) preserves the equal supports
of the two rows in each pair. Two edge-disjoint squares then link every
pair of occupied vertices in each copied row. At row width
\(\lfloor w/2\rfloor\), the summed charge is at least \(7m/8\) for
rectangle mass \(m\). The example concerns the charge of this fixed
rectangle.
[Complete marked graph for overlapping rows](OnlineReachabilityPreservers/FullMarkedQuarterChargeAudit.lean#L62)
· [Adjacent pairs after copying](OnlineReachabilityPreservers/FullMarkedQuarterChargeAudit.lean#L200)
· [Regular full-free example](OnlineReachabilityPreservers/FullMarkedQuarterChargeAudit.lean#L394).

Full exclusion is preserved under injective reindexing of the rows.
A permutation can therefore be chosen before degree copying, with
the original mass, budgets, and cutoff unchanged. For a simple full-free
quarter with positive budgets and \(m\ge2n\), the additive bound
\(m\le6X+4E\) holds with the charge \(E\) measured in the chosen order.
A charge of at most \(M/18\) at the original widths after reordering
gives a frozen witness of mass at least \(M/32\) for simple full-free
input with \(M\) at least both positive budgets. For output-average
cleaning, a dense family only needs one permutation with a fitting
quarter of small charge. The indexed bound is \(M/396\) and the
distinct nonempty bound at \(k\ge2\) is \(M/7128\) with a supplied
same-index sublist. The low-mass witness remains part of both
output-average theorems.
[Full exclusion under reindexing](OnlineReachabilityPreservers/FullMarkedRowOrder.lean#L14)
· [Quarter bound in a prescribed order](OnlineReachabilityPreservers/FullMarkedRowOrder.lean#L23)
· [Frozen caps in a prescribed order](OnlineReachabilityPreservers/FullMarkedRowOrder.lean#L42)
· [Indexed cleaning with a chosen order](OnlineReachabilityPreservers/FullMarkedRowOrder.lean#L66)
· [Distinct nonempty cleaning with a chosen order](OnlineReachabilityPreservers/FullMarkedRowOrder.lean#L89).

For the regular reverse-pair example, one order has copied-row
charge at least \(7m/8\) and another has zero. Place all first rows of
the pairs before all second rows. Each vertex has \(w\) occurrences in
each group, so copying at degree width \(w\) gives the groups separate
copies. Each group's occupied incidences then project injectively
to the original high-girth supports, which exclude short cycle pairs.
The grouped order has no marked row edges and hence zero charge at
row width \(\lfloor w/2\rfloor\). This is a change of order on the same
rectangle with the same rows, lengths, and budgets. The quarter bound
then gives a witness of mass at least \(m/6\) with output-average caps.
[Degree-copy tags of grouped rows](OnlineReachabilityPreservers/FullMarkedGroupedRowOrder.lean#L97)
· [No short pairs after grouping](OnlineReachabilityPreservers/FullMarkedGroupedRowOrder.lean#L172)
· [Both charges on the same family](OnlineReachabilityPreservers/FullMarkedGroupedRowOrder.lean#L225).

Other fitting quarter rectangles have large copied-row charge in
every order. If the vertices of one row already fit the degree width,
copying leaves each of them in block zero. A containing partner row
then still shares the whole copied support. Put reverse pairs of
width \(w\) on regular high-girth supports and add a disjoint regular
component of width \(6w\). The rectangle has \(2N\) labels, \(3N\)
rows and mass \(m=8Nw\). At budgets \(8N,24N\), the degree width is
\(2w\) and row width \(\lfloor2w/3\rfloor\). For \(w,k\ge4\), the
family is full-free through \(k\) and already satisfies all four
output-average caps. Its copied-row charge is at least \(5m/24\)
after every row permutation. This controls the charge of the
specified rectangle.
[Containment after degree copying](OnlineReachabilityPreservers/FullMarkedLowDegreePairAudit.lean#L14)
· [Lower bound in every order](OnlineReachabilityPreservers/FullMarkedLowDegreePairAudit.lean#L82)
· [Full-free rectangle with large charge in every order](OnlineReachabilityPreservers/FullMarkedLowDegreePairAudit.lean#L128).

A simple family excluding half bridges of size two has at most two
rows on any support of size at least two. Choose one row on each
such support and keep every short row. All original supports remain
represented and the retained mass is at least half. If unequal
original supports meet in at most one label, the retained rows have
unique intersections. Their incidence graph has no square, so its
cycles have length at least six and there is no short cycle pair
through cutoff five. The sublists preserve the original half-bridge
cutoff, which may be larger.
[Multiplicity of long supports](OnlineReachabilityPreservers/SameSupportRowSelection.lean#L13)
· [Retention with one long row per support](OnlineReachabilityPreservers/SameSupportRowSelection.lean#L48)
· [No square from unique intersections](OnlineReachabilityPreservers/SameSupportRowSelection.lean#L165)
· [Half-mass selection with no short pairs through five](OnlineReachabilityPreservers/SameSupportRowSelection.lean#L244).

First give each quarter vertex up to two colors without erasing
incidences. This separates reverse intersections when the full cutoff
is at least three. For positive budgets \(n,p\) and positive mass \(m\),
degree blocks of width \(\lceil 2m/n\rceil\) still fit the original
vertex budget. The additive quarter bound at input mass \(m\) and
output mass \(X\) is \(m\le24X+16E+3n\), where \(E\) is the marked-row
charge after both vertex splits at length width \(\lfloor2m/p\rfloor\).
The output preserves the full cutoff and satisfies both original
count budgets and all four output-average caps. The copied graph has
no short cycle pairs through five for input cutoff at least three.
The charge is therefore zero at cutoffs three through five when the
length width is at least four. At any cutoff, \(12n\le m\) and
\(128E\le3m\) suffice to retain \(m/64\). For the whole input,
when \(M>396\max(n,p)\), a quarter of mass at least \(M/33\) with
the same charge bound gives a witness of mass at least \(M/2112\).
At lower reference mass an elementary witness gives that bound.
[Copied vertex budget](OnlineReachabilityPreservers/FullSeparatedQuarterOutput.lean#L14)
· [Additive loss after both splits](OnlineReachabilityPreservers/FullSeparatedQuarterOutput.lean#L63)
· [No short pairs through five](OnlineReachabilityPreservers/FullSeparatedQuarterOutput.lean#L125)
· [Zero charge at short cutoffs](OnlineReachabilityPreservers/FullSeparatedQuarterOutput.lean#L137)
· [Small-charge quarter cleaner](OnlineReachabilityPreservers/FullSeparatedQuarterOutput.lean#L147)
· [Indexed whole-input cleaner](OnlineReachabilityPreservers/FullSeparatedQuarterOutput.lean#L165).

For full bridges, a separate ranking of the vertices for each row
can justify both ordinary width splits at every cutoff. That ranking
strictly increases along its own row and never increases along another
row. Such rankings exist exactly when no forward comparison of a row
has a matching walk using only other rows, including walks that revisit
a row. After consecutive splitting, a comparison within another piece
of the river's parent cannot cross the threshold set by the river's
starting vertex. Under this hypothesis the indexed cleaners keep
at least one thirty-second of the mass at the original averages
for cutoffs of at least two, and one 392nd at the output averages
at any cutoff. Both require simple input rows, positive budgets,
and mass at least both budgets. The family with independently chosen private returns
has these ranks even when the graph of protected pairs on its
distinguished row is arbitrary. The existing splitting counterexample
has a forward walk that uses one other row twice, so full-bridge
exclusion alone does not supply this certificate.
[Ranking characterization](OnlineReachabilityPreservers/FullRowRankSplitting.lean#L23)
· [Both width splits](OnlineReachabilityPreservers/FullRowRankSplitting.lean#L165)
· [Original averages](OnlineReachabilityPreservers/FullRowRankSplitting.lean#L188)
· [Output averages](OnlineReachabilityPreservers/FullRowRankSplitting.lean#L202)
· [Ranks for private returns](OnlineReachabilityPreservers/FullSevenArbitraryReturns.lean#L87)
· [Limit of the rank condition](OnlineReachabilityPreservers/FullRowRankSplitting.lean#L223).

For simple inputs there is an exact finite-cutoff test for preserving
full exclusion under every consecutive partition of the rows. A
forward comparison on one row must have no comparison walk of at
most \(k-1\) steps that avoids that row. Other rows may be reused.
A bridge after a split gives such a walk between consecutive visits
to the river's original row that cross its starting position.
Conversely, on a shortest competing walk a repeated row is used in
strictly descending disjoint intervals. Keep those intervals as
pieces and keep the compared endpoints on their common river.
Any remaining incidences can be kept in singleton pieces.
The ordinary width split is among the covered partitions, and
ordinary vertex copying preserves the walk test by projection.
This criterion concerns safety of all consecutive partitions.
A bridge uses at most the cutoff number of pieces. A covering partition
can require additional singletons. The criterion allows arbitrary
widths and no prescribed total piece budget.
[Walk recovered from a bridge](OnlineReachabilityPreservers/FullContiguousSplitWalks.lean#L267)
· [Bridge recovered from a shortest walk](OnlineReachabilityPreservers/FullContiguousSplitWalks.lean#L278)
· [All partitions preserving the incidences](OnlineReachabilityPreservers/FullContiguousSplitWalks.lean#L394)
· [Both ordinary width splits](OnlineReachabilityPreservers/FullContiguousSplitWalks.lean#L505).

When distinct rows meet at most once, a repeated row in a shortest
competing walk needs at least two intervening comparisons and a
total of at least two comparisons before its first or after its
second selected appearance. With fewer extensions the input would
already contain a full bridge of size three or violate unique
intersections. For input already full-free at cutoff \(k\), the walk
test is automatic when \(k\le6\). For input already full-seven-free,
the test excludes exactly six-step walks with a repeat at positions \((0,3),(1,4),(2,5)\).
Two such repeats in a shortest walk can only use the two outer pairs.
The finite two-repeat example excludes full bridges at every size
and has unique intersections. Its common length-two split creates
a full bridge of size seven.
[Minimum gaps and extensions](OnlineReachabilityPreservers/FullContiguousWalkNormalForms.lean#L46)
· [Automatic test through six](OnlineReachabilityPreservers/FullContiguousWalkNormalForms.lean#L146)
· [Exact test at seven](OnlineReachabilityPreservers/FullContiguousWalkNormalForms.lean#L171)
· [Two repeated rows](OnlineReachabilityPreservers/FullContiguousWalkNormalForms.lean#L204)
· [Failure of the common length-two split](OnlineReachabilityPreservers/FullContiguousWalkNormalForms.lean#L272).

For a prescribed consecutive partition of simple full-seven-free
rows with unique intersections, any new bridge through cutoff seven
has size seven. Its whole chain avoids the original river row. The
partition is safe exactly when no six-step competing walk with a
repeat at one of the three positions keeps its six comparisons on
distinct pieces and its river comparison on a single piece.
The same criterion applies after arbitrary incidence deletions within
the pieces. A deletion mask works exactly when each candidate before
erasure loses an endpoint incidence of the river or one of its six arcs.
[The whole chain avoids its original river](OnlineReachabilityPreservers/FullSevenRetainedWalk.lean#L14)
· [Exact test after deleting from the pieces](OnlineReachabilityPreservers/FullSevenRetainedWalk.lean#L64)
· [Exact incidence-mask test](OnlineReachabilityPreservers/FullSevenRetainedWalk.lean#L180).

The exact six-step mask test also gives cleaning at the original
averages under a cut and deletion budget. For simple full-seven-free
rows with unique intersections, choose consecutive cuts in the
original row orders. If the cut count is at most \(16p/31\), each
piece has length at most \(4M/p\), and a mask hitting the retained
repeats costs at most \(M/5\) actual incidences, the cleaner
retains at least \(M/104\) with both original count budgets and
all four original-average caps. Positive budgets and \(M\ge n,p\)
suffice in the indexed version. The distinct nonempty version takes
distinct nonempty input, which supplies \(M\ge p\).
[Consecutive cut certificate](OnlineReachabilityPreservers/FullSevenContiguousRepair.lean#L67)
· [Indexed cleaning with a supplied mask](OnlineReachabilityPreservers/FullSevenContiguousRepair.lean#L85)
· [Distinct nonempty cleaning](OnlineReachabilityPreservers/FullSevenContiguousRepair.lean#L122).

A sufficient test records only the four endpoint incidences
of each repeated row in an actual six-step obstruction. The four
incidences are on two distinct pieces of one original row. Hitting
every such set breaks every obstruction. The union of a maximum
pairwise disjoint packing of the sets hits them all and costs four
incidences per packed set. Packing bounds for individual original
rows add. Under the same indexed input, cut, and width assumptions,
if every disjoint packing has size at most \(M/20\), this gives the required mask of
cost at most \(M/5\) and the indexed frozen \(M/104\) witness.
[One original row per set](OnlineReachabilityPreservers/FullSevenRepeatPacking.lean#L54)
· [Four distinct endpoint incidences](OnlineReachabilityPreservers/FullSevenRepeatPacking.lean#L71)
· [Mask from a packing bound](OnlineReachabilityPreservers/FullSevenRepeatPacking.lean#L117)
· [Adding bounds by original row](OnlineReachabilityPreservers/FullSevenRepeatPacking.lean#L136)
· [Frozen cleaning under the packing bound](OnlineReachabilityPreservers/FullSevenRepeatPacking.lean#L174).

A count on the original rows can supply the cutoff-seven repair
budget before the cuts are chosen. Let \(Q\) count distinct ordered
pairs of original rows supporting comparisons on the same directed
triangle of three distinct rows. The two intervening comparisons in
a realized repeat give two distinct such pairs and two endpoint
incidences of the repeated row. In a disjoint packing of these
two-incidence sets, a pair of rows cannot be charged twice. The union
of a maximum packing therefore gives a successful mask of cost at most
\(Q\). When \(5Q\le M\), ordinary consecutive cuts at width
\(\lfloor4M/p\rfloor\) supply the path-count and length budgets.
This gives the frozen \(M/104\) result for simple inputs that already
exclude full bridges through seven, have unique intersections, and
have mass at least both positive budgets. The literal version takes
distinct nonempty input paths.
[Both contacts on a cyclic triangle](OnlineReachabilityPreservers/FullSevenRepeatContacts.lean#L162)
· [Mask cost at most the row-pair count](OnlineReachabilityPreservers/FullSevenRepeatContacts.lean#L334)
· [Indexed cleaning with ordinary cuts](OnlineReachabilityPreservers/FullSevenRepeatContacts.lean#L403)
· [Distinct nonempty cleaning](OnlineReachabilityPreservers/FullSevenRepeatContacts.lean#L430).

Consecutive cuts can also be shifted independently on each long
row. Rows of length at most \(L\) stay together, and pieces on longer
rows still have length at most \(L\). For \(p>0\), \(8p\le M\), and
\(L=\lfloor4M/p\rfloor\), every choice of offsets uses at most \(16p/31\)
cuts. On a long row, an interval of rank span \(b-a\) crosses a block
boundary for at most \(\min(L,b-a)\) offsets. For a fixed finite
family of labelled intervals, there are offsets with total crossing
count at most the sum of these truncated spans divided by \(L\).
[Piece widths with shifted cuts](OnlineReachabilityPreservers/FullSevenShiftedRankCuts.lean#L146)
· [Cut count under frozen widths](OnlineReachabilityPreservers/FullSevenShiftedRankCuts.lean#L188)
· [Crossings of one interval](OnlineReachabilityPreservers/FullSevenShiftedRankCuts.lean#L210)
· [Independent offsets by row](OnlineReachabilityPreservers/FullSevenShiftedRankCuts.lean#L423).

For specified pieces the mask only needs to count ordered cyclic row
pairs that admit a closing comparison with endpoints in different
pieces of the first row. Each realized repeat has two such contacts. For each pair
whose first row is longer than \(L\), take the rank span containing all
its possible closing comparisons and charge its length truncated at
\(L\). Let \(C\) be the sum of these charges. With
\(L=\lfloor4M/p\rfloor\), there are choices of row offsets for which
\(L\) times the number of exposed pairs is at most \(C\).
Take simple, unique-intersection inputs excluding full bridges through
seven, with positive budgets \(n,p\) and \(M\ge n,p\). If \(5C\le LM\)
whenever \(M>8\max(n,p)\), there is a frozen \(M/104\) witness. The
result includes the elementary low-mass case and a distinct nonempty
version for literal input paths.
[Contacts exposed by the pieces](OnlineReachabilityPreservers/FullSevenRepeatContacts.lean#L79)
· [Deletion bound using exposed pairs](OnlineReachabilityPreservers/FullSevenRepeatContacts.lean#L353)
· [Shift selection by span](OnlineReachabilityPreservers/FullSevenExposedTriangleSpans.lean#L147)
· [Indexed frozen regularization](OnlineReachabilityPreservers/FullSevenExposedTriangleSpans.lean#L207)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenExposedTriangleSpans.lean#L234).

For an ordered cyclic pair, unique intersections give one shared
label, which is an endpoint of every closing comparison for that
pair. Thus on long rows the containing span crosses a shifted cut
exactly when some closing comparison crosses one. One short rank
interval per row can also protect every span it contains. Let
\(L=\lfloor4M/p\rfloor\) and suppose each chosen interval has span
less than \(L\). In the dense range \(M>8\max(n,p)\), all spans on
long rows must fit their intervals except for at most \(M/5\) ordered
pairs. Offsets can expose only those exceptional pairs. For simple,
unique-intersection inputs excluding full bridges through seven, this
gives the same frozen \(M/104\) guarantee with positive budgets
\(n,p\) and \(M\ge n,p\), including an elementary low-mass case
and a distinct nonempty version for literal inputs.
[The shared label is a closing endpoint](OnlineReachabilityPreservers/FullSevenExactExposedSpans.lean#L14)
· [Exact exposure test](OnlineReachabilityPreservers/FullSevenExactExposedSpans.lean#L110)
· [Offsets protecting short intervals](OnlineReachabilityPreservers/FullSevenExactExposedSpans.lean#L136)
· [Indexed frozen regularization](OnlineReachabilityPreservers/FullSevenExactExposedSpans.lean#L177)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenExactExposedSpans.lean#L202).

The preceding cutoff-seven budgets are sufficient conditions. A dense
family of two-hub templates embedded into regular high-girth supports
has \(n=N\), \(p=502N\), \(M=4502N\), and \(L=35\). Its paths are
distinct, simple, and nonempty, have unique intersections, and exclude
full bridges through seven. The local template excludes full bridges
at all cutoffs. Each support contributes at least 932 distinct ordered
hub-satellite pairs whose closing span is at least 35. Consequently
the total span charge is at least \(32620N\), and every choice of
shifted cuts at width 35 exposes at least \(932N\) pairs. Both lower
bounds exceed the respective sufficient budgets. This example concerns
the two numerical tests for repair. The general regularization
conclusion remains open.
[Local template](OnlineReachabilityPreservers/FullSevenTriangleFanSpanAudit.lean#L33)
· [Local full bridge exclusion](OnlineReachabilityPreservers/FullSevenTriangleFanSpanAudit.lean#L193)
· [Local cyclic comparisons](OnlineReachabilityPreservers/FullSevenTriangleFanSpanAudit.lean#L326)
· [Dense counterexample to both budgets](OnlineReachabilityPreservers/FullSevenTriangleFanSpanAudit.lean#L897).

A different repair counts original incidences shared by several
triangles. A split cyclic triangle uses three distinct original
rows. Its closing comparison spans two pieces, and the other two
comparisons each stay in one piece. Deleting one of its six original
endpoint incidences destroys that triangle. A cover of all such
triangles hits every retained six-step repeat through cutoff seven.
The lifted mask charges an original incidence at most once because
pieces of a row are disjoint. Assume simple, unique-intersection
inputs excluding full bridges through seven, positive budgets
\(n,p\), \(M\ge n,p\), at most \(16p/31\) cuts, and piece lengths
at most \(\lfloor4M/p\rfloor\). A cover of at most \(M/5\) incidences
gives the indexed frozen \(M/104\) bound. Distinct nonempty inputs
also give a distinct nonempty output at the same bound.
[Split cyclic triangle](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L16)
· [Incidence charge after splitting](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L108)
· [Cover hits each six-step obstruction](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L232)
· [Indexed frozen regularization](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L247)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L282).

On the dense family with \(N\) supports above, the same mask of
\(N\) original incidences works for every width-35 shift, even though
both numerical pair budgets fail. Each local directed triangle uses
both hubs and their shared label. Erasing that label's incidence on
the first hub removes every local triangle. The high-girth supports
keep triangles within a single support, so the global mask removes
every directed triangle from the original rows. In any consecutive
partition, a surviving split triangle would project to a surviving
original triangle. Consequently the lifted mask hits every retained
six-step obstruction at every shift.
[Local erasure](OnlineReachabilityPreservers/FullSevenTriangleFanSpanAudit.lean#L742)
· [From original erasure to a split-triangle cover](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L68)
· [The same budget-sized mask works at every shift](OnlineReachabilityPreservers/FullSevenTriangleFanSpanAudit.lean#L842).

An initial original-incidence mask can also leave some split
triangles for a second repair. Count only ordered pairs formed by the
parent of a surviving split comparison and the parent of either of its
two surviving legs. Each surviving split triangle supplies a two-cell
set from the endpoints of its split comparison. A maximum disjoint
packing of these sets uses two distinct ordered pairs per packed
set. Its union therefore covers the remaining split triangles with
at most one additional original-incidence deletion per counted pair.
Take simple input rows with unique intersections and full-bridge
exclusion through seven, with mass \(M\) at least both positive
starting budgets and consecutive cuts meeting the width and cut-count
bounds. If five times the initial mask size plus five times the
residual pair count is at most \(M\), this gives the frozen \(M/104\)
result. The literal version takes and returns distinct nonempty paths.
[Surviving ordered row pairs](OnlineReachabilityPreservers/FullSevenResidualTrianglePairs.lean#L28)
· [Monotonicity under deleting incidences](OnlineReachabilityPreservers/FullSevenResidualTrianglePairs.lean#L38)
· [Combined incidence and pair cover](OnlineReachabilityPreservers/FullSevenResidualTrianglePairs.lean#L127)
· [Indexed frozen regularization](OnlineReachabilityPreservers/FullSevenResidualTrianglePairs.lean#L178)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenResidualTrianglePairs.lean#L205).

The cuts can also be chosen after fixing the initial mask. A split
triangle surviving the mask projects to a directed triangle in the
erased original rows. For each ordered row pair in those triangles
whose first row was longer than \(L\), take the rank span over all
its original closing comparisons, truncated at \(L\). A closing
comparison can contribute to this span even if the mask removes it.
Write \(C\) for the sum. There is a choice of shifts with at most
\(C/L\) residual split-triangle
pairs. The charge is zero if the mask eliminates all original
directed triangles. For simple, unique-intersection input excluding
full bridges through seven, take positive original budgets \(n,p\)
with \(M\ge n,p\) and \(L=\lfloor4M/p\rfloor\). If
\(5(L|D|+C)\le LM\) when \(M>8\max(n,p)\), where \(D\) is the
initial mask, the chosen widths and cut budget give a frozen
\(M/104\) witness. The low-mass branch needs no span test, and the
literal version takes and returns distinct nonempty paths.
[Project surviving split triangles](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L62)
· [Zero charge after triangle erasure](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L93)
· [Choose shifts by the surviving spans](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L175)
· [Indexed frozen regularization](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L190)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L232).

The final trim can use the actual cut count. If \(C\) cuts give
\(p+C\) pieces, and deletion leaves mass \(K\), keeping the heaviest
\(p\) pieces pays the row-trimming charge with at least
\(pK/(p+C)\) mass. For simple original rows with positive budgets
\(n,p\), \(8n\le M\), and \(p\le M\), assume \(31C\le8p\) and
pieces of length at most \(\lfloor4M/p\rfloor\). If the repaired
pieces are full-bridge-free at the requested cutoff, deleting up to a
third of the original mass still gives the frozen \(M/104\) witness.
For ordinary original-width cuts at cutoff seven, the exact
six-step mask supplies this repair for simple inputs with unique
intersections and full-bridge exclusion through seven, positive
original budgets \(n,p\), and \(M\ge n,p\). In the dense case
\(M>8\max(n,p)\), the mask must cost at most \(M/3\) occupied
incidences. In the low-mass case the elementary witness applies.
The literal version takes and returns distinct nonempty paths.
[Exact tradeoff between cut count and surviving mass](OnlineReachabilityPreservers/SynchronizedFullReturnErasure.lean#L24)
· [One-third deletion budget](OnlineReachabilityPreservers/SynchronizedFullReturnErasure.lean#L80)
· [Exact ordinary-cut mask](OnlineReachabilityPreservers/FullSevenContiguousRepair.lean#L149)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenContiguousRepair.lean#L195).

Each eligible internal boundary is cut at exactly one of the
\(L\) offsets. Averaging therefore controls cuts and crossings
together. After an initial mask \(D\), give cuts weight \(62M\)
and the ordered pairs in surviving split triangles weight \(117p\).
The chosen original-rank shifts pay for both the extra pieces and
the repair. Let \(S\) be the truncated span sum over surviving
triangle pairs, still using their original envelopes. At positive
budgets \(n,p\) and mass \(M\ge n,p\), take simple rows with unique
intersections and full-bridge exclusion through seven. If
\(3(L|D|+S)\le LM\) in the dense case \(M>8\max(n,p)\), with
\(L=\lfloor4M/p\rfloor\), the weighted selection gives a frozen
\(M/104\) witness. The one-third test uses the averaged span charge.
The actual deletion cost and chosen cut count satisfy a joint
budget. The low-mass case uses the elementary witness, and the
literal version takes and returns distinct nonempty paths.
[One phase per eligible boundary](OnlineReachabilityPreservers/FullSevenShiftedRankCuts.lean#L243)
· [Average cuts and crossings together](OnlineReachabilityPreservers/FullSevenShiftedRankCuts.lean#L358)
· [Weighted shifted repair budget](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L139)
· [Use the actual cut and pair counts](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L351)
· [Indexed one-third span budget](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L408)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L451).

The surviving pairs can also use only the closing endpoints of
triangles that remain after the initial mask. Positions are still
measured in the original rows, where the shifted cuts are placed.
For simple original rows, each surviving endpoint span is at most
the previous span of that pair. The same one-third test and joint
budget therefore also give the frozen \(M/104\) guarantee with this
smaller charge, under the same input and count assumptions.
[Project the surviving closing comparisons](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L45)
· [Charge surviving endpoints in original ranks](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L541)
· [Compare with the original envelopes](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L580)
· [Choose shifts with the tighter charge](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L670)
· [Indexed one-third endpoint span budget](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L742)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L765).

At shifted width \(L\), each of a split triangle’s two comparisons
outside its closing row lies within a single piece. Its endpoints therefore
differ by less than the width \(L\) in the original row, even after
incidence erasure. Restricting the surviving endpoint envelopes to
triangles meeting both width bounds can only lower their charge.
With this narrower charge, the same one-third span test gives a
frozen \(M/104\) witness under the same input and count assumptions.
[Original rank gap in a single piece](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L788)
· [Project both comparisons with their width bounds](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L846)
· [Charge only triangles with two feasible legs](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L881)
· [Compare with the surviving endpoint charge](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L887)
· [Select cuts with the smaller charge](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L916)
· [Indexed one-third width-feasible span budget](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L934)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L956).

For each surviving directed triangle, distinguish its closing row
and count phases that cut its closing comparison while keeping each
of the other two comparisons whole in its own row. The rows are
distinct, so the count is the product of three phase-set sizes.
An overlong row has exactly \(\min(L,b-a)\) crossing phases for
original ranks \(a\le b\), and a short row is uncut. Each surviving
split triangle contributes at most two ordered row pairs. Let \(W\)
be the sum of these products over surviving directed triangles with
a distinguished closing row, and let \(D\) be the initial mask of
original incidences. In the dense case \(M>8\max(n,p)\), the test
\(3(L^3|D|+2W)\le L^3M\) pays for a frozen \(M/104\) witness under
the same input and count assumptions.
[Exact crossing phase count](OnlineReachabilityPreservers/FullSevenJointTrianglePhases.lean#L36)
· [Exact same-piece phase count](OnlineReachabilityPreservers/FullSevenJointTrianglePhases.lean#L71)
· [Count joint phase assignments](OnlineReachabilityPreservers/FullSevenJointTrianglePhases.lean#L80)
· [Weighted cut and triangle phase average](OnlineReachabilityPreservers/FullSevenJointTrianglePhases.lean#L361)
· [Indexed one-third joint phase budget](OnlineReachabilityPreservers/FullSevenJointTrianglePhases.lean#L485)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenJointTrianglePhases.lean#L506).

For an ordered row pair, consider surviving triangles whose closing
row is the first and whose other rows include the second. Both
non-closing comparisons must be able to fit in a piece at some
phase. The pair receives the smaller of two charges. One counts
the union of its closing phases and multiplies by \(L^2\). The
other sums the products of phase-set sizes over its triangles.
The sum \(P\) of these pair charges is at most each of the two
previous charges on the same \(L^3\) scale. In the dense case
\(M>8\max(n,p)\), the test \(3(L^3|D|+P)\le L^3M\) gives a frozen
\(M/104\) witness under the same input and count assumptions,
where \(D\) is the initial original-incidence mask.
[Closing phases for one ordered pair](OnlineReachabilityPreservers/FullSevenJointPairPhases.lean#L131)
· [Sum the caps over ordered pairs](OnlineReachabilityPreservers/FullSevenJointPairPhases.lean#L144)
· [Compare with the joint triangle sum](OnlineReachabilityPreservers/FullSevenJointPairPhases.lean#L150)
· [Compare with the width-feasible spans](OnlineReachabilityPreservers/FullSevenJointPairPhases.lean#L193)
· [Weighted cut and pair phase average](OnlineReachabilityPreservers/FullSevenJointPairPhases.lean#L229)
· [Indexed one-third pair phase budget](OnlineReachabilityPreservers/FullSevenJointPairPhases.lean#L277)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenJointPairPhases.lean#L297).

With unique intersections, each ordered pair with a surviving
triangle has one shared label. Group the pair charges by the
incidence of that label on the closing row. A group can pay its
remaining pair charges, or erase that occupied incidence for a
charge of \(L^3\). Erase the incidence when the group costs more.
The smaller charges sum to \(B\), and the added mask and its
remaining pair charge together cost at most \(B\) on top of the
initial mask \(D\). For \(M>8\max(n,p)\), the test
\(3(L^3|D|+B)\le L^3M\) therefore gives a frozen \(M/104\)
witness at the same cutoff, under the same input and count assumptions.
[Shared original closing-row contact](OnlineReachabilityPreservers/FullSevenContactPhaseRepair.lean#L54)
· [Charge at most one deletion per contact](OnlineReachabilityPreservers/FullSevenContactPhaseRepair.lean#L104)
· [Choose the extra occupied incidences](OnlineReachabilityPreservers/FullSevenContactPhaseRepair.lean#L131)
· [Compare with the per-pair phase charge](OnlineReachabilityPreservers/FullSevenContactPhaseRepair.lean#L193)
· [Indexed one-third contact budget](OnlineReachabilityPreservers/FullSevenContactPhaseRepair.lean#L200)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenContactPhaseRepair.lean#L219).

The repair can also wait until the shifted cuts are chosen. After
the initial original-incidence mask \(D\), collect the closing
contacts of the remaining split triangles. Erasing the collected
cells and \(D\) covers every split triangle. A contact is counted
once if any of its ordered pairs is active. Before choosing shifts,
cap its charge by the smaller of the sum of its eligible pair caps
and \(L^2\) times the number of phases in the union of those pairs’
closing-phase sets. The latter charge is at most \(L^3\), so the
sum \(A\) of the caps is at most the previous charge for deciding deletions in
advance. In the dense case \(M>8\max(n,p)\), the test
\(3(L^3|D|+A)\le L^3M\) gives the frozen \(M/104\) witness under
the same input and count assumptions.
[Actual closing contact cells](OnlineReachabilityPreservers/FullSevenRealizedContactPhases.lean#L59)
· [Cap the phase count for each contact](OnlineReachabilityPreservers/FullSevenRealizedContactPhases.lean#L145)
· [Compare with the advance deletion charge](OnlineReachabilityPreservers/FullSevenRealizedContactPhases.lean#L152)
· [Cover every split triangle](OnlineReachabilityPreservers/FullSevenRealizedContactPhases.lean#L225)
· [Choose shifted cuts and a contact cover](OnlineReachabilityPreservers/FullSevenRealizedContactPhases.lean#L316)
· [Indexed one-third realized-contact budget](OnlineReachabilityPreservers/FullSevenRealizedContactPhases.lean#L491)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenRealizedContactPhases.lean#L511).

For each surviving split triangle, erasing either endpoint of its
split closing comparison suffices. Before choosing shifts, fix the
earlier or later side separately for each closing row. The pair events use
only the other row meeting that endpoint. The charge of a closing
contact depends on the choice for its own row, so the earlier and
later charges can be minimized separately on each row. Let \(A\)
be the sum of those minima. It is at most the charge for collecting
contacts at both endpoints. With the initial original-incidence mask
\(D\), the dense case \(M>8\max(n,p)\) uses the sufficient condition
\(3(L^3|D|+A)\le L^3M\) for a frozen \(M/104\) witness at the same
cutoff and under the same input and count assumptions.
[Cover via either closing endpoint](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L131)
· [Charge the cheaper side on each row](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L194)
· [Realize the individual row choices](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L214)
· [Compare with both-endpoint charges](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L232)
· [Choose cuts and the resulting contact cover](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L246)
· [Indexed one-third oriented contact budget](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L281)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L301).

The earlier or later side of a closing row can depend on that row’s
shift. Fix one possible closing phase and charge the two other phases
only for surviving events that can occur at it. Group their charges
by closing contact, then choose the cheaper side for that row and
phase. Summing these minima over all rows and phases gives \(A\),
which is at most the charge obtained by fixing one side per row
before the shifts. For the initial original-incidence mask \(D\)
and the dense case \(M>8\max(n,p)\), the condition
\(3(L^3|D|+A)\le L^3M\) pays for a frozen \(M/104\) witness under
the same input and count assumptions.
[Fix one phase of an ordered pair](OnlineReachabilityPreservers/FullSevenPhaseDependentOrientation.lean#L52)
· [Bound a realized contact at a fixed phase](OnlineReachabilityPreservers/FullSevenPhaseDependentOrientation.lean#L226)
· [Charge the cheaper side at each phase](OnlineReachabilityPreservers/FullSevenPhaseDependentOrientation.lean#L286)
· [Compare with a side fixed before shifting](OnlineReachabilityPreservers/FullSevenPhaseDependentOrientation.lean#L291)
· [Choose shifts and the phase-dependent cover](OnlineReachabilityPreservers/FullSevenPhaseDependentOrientation.lean#L309)
· [Indexed one-third phase-dependent budget](OnlineReachabilityPreservers/FullSevenPhaseDependentOrientation.lean#L370)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenPhaseDependentOrientation.lean#L390).

After fixing a possible closing phase, choose a side separately
for each surviving directed triangle with a distinguished closing
row. The choices may differ between triangles on the same row.
Minimize the sum of the conditional contact charges over these
assignments and sum the minima over all rows and closing phases.
This sum \(A\) is at most the charge for assigning a common side
to all triangles on a row at a given phase. The selected endpoints
cover the surviving split triangles. Their union with the initial
original-incidence mask \(D\) covers every original split triangle.
The dense test
\(3(L^3|D|+A)\le L^3M\) for \(M>8\max(n,p)\) gives a frozen
\(M/104\) witness under the same input and count assumptions.
[Cover each triangle by its selected endpoint](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L27)
· [Minimize each row and phase over endpoint assignments](OnlineReachabilityPreservers/FullSevenComparisonOrientation.lean#L21)
· [Compare with one side per row and phase](OnlineReachabilityPreservers/FullSevenComparisonOrientation.lean#L47)
· [Choose shifts and the endpoint cover](OnlineReachabilityPreservers/FullSevenComparisonOrientation.lean#L60)
· [Indexed one-third triangle endpoint budget](OnlineReachabilityPreservers/FullSevenComparisonOrientation.lean#L118)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenComparisonOrientation.lean#L138).

For each possible closing row and phase, take a set of labels meeting
one endpoint of each surviving triangle whose closing comparison crosses
that phase and whose two legs can fit at some phases. The conditional
charge is at most \(L^2\) times the size of this set. For \(M>8\max(n,p)\) and \(L=\lfloor4M/p\rfloor\),
the sum of the sizes across rows and phases can supply the orientation budget.
If that sum plus \(L|D|\) is at most \(LM/3\), the same
indexed frozen \(M/104\) guarantee follows. Partial sets can also
be charged at \(L^2\) per label plus the residual orientation charge.
For each row and phase, the residual uses the original ranks and width
and adds only the labels selected for that row and phase to its mask.
[Full endpoint cover](OnlineReachabilityPreservers/FullSevenPhaseEndpointCover.lean#L37)
· [Sum the phase bounds](OnlineReachabilityPreservers/FullSevenPhaseEndpointCover.lean#L85)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenPhaseEndpointCover.lean#L104)
· [Partial endpoint cover](OnlineReachabilityPreservers/FullSevenPhaseEndpointCover.lean#L178)
· [Sum the partial phase bounds](OnlineReachabilityPreservers/FullSevenPhaseEndpointCover.lean#L247).

A split triangle used by a six-step repeat must extend forward from
the earlier closing endpoint and backward from the later one, each in
its own piece. The shifted cut must leave the neighboring ranks on those
sides in the same pieces as their endpoints. For closing rank gap \(g\),
there are at most \(\min(L,g-2)\) eligible phases, with no eligible phase
for gaps one and two. Endpoint sets need only cover these eligible
triangles when both other comparisons can fit. In the dense range
\(M>8\max(n,p)\) at width \(L=\lfloor4M/p\rfloor\), if their total size
over rows and phases plus \(L|D|\) is at most \(LM/3\), the indexed
witness retains \(M/104\) with the same original budgets and caps.
[Both extensions are necessary for a repeat](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L212)
· [Rank conditions for shifted pieces](OnlineReachabilityPreservers/FullSevenExtensionPhaseCovers.lean#L25)
· [Bound the eligible phases](OnlineReachabilityPreservers/FullSevenExtensionPhaseCovers.lean#L64)
· [Cover the extended split triangles](OnlineReachabilityPreservers/FullSevenExtensionPhaseCovers.lean#L195)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenExtensionPhaseCovers.lean#L211).

The initial mask can erase the extension vertices while leaving all six
incidences of the triangle itself. For each possible closing phase,
check that a surviving successor of the earlier endpoint and a
surviving predecessor of the later endpoint still fit in their pieces.
The test uses original rank positions and the same width. The cover
can omit phases lacking either extension. The same bound on the
total cover size plus \(L|D|\) yields the indexed frozen \(M/104\) theorem.
[An erased extension can already hit the repeat](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L137)
· [Phases with both surviving extensions](OnlineReachabilityPreservers/FullSevenMaskedExtensionPhases.lean#L13)
· [Hit every six-step repeat](OnlineReachabilityPreservers/FullSevenMaskedExtensionPhases.lean#L64)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenMaskedExtensionPhases.lean#L87).

The closest surviving forward and backward extensions suffice to test
all masked closing phases. There must be a cut between their ranks
\(a\) and \(b\), with both extensions still in their respective endpoint
pieces. If either side has no surviving extension, the phase set is empty.
For ordered endpoints it is also empty when \(b\le a\). When the original comparison
spans at most one block width and \(a\le b\), the phase count on a row
that needs cutting is exactly \(b-a\).
[Exact phase set from the closest surviving ranks](OnlineReachabilityPreservers/FullSevenClosestExtensions.lean#L53)
· [No surviving extension on one side](OnlineReachabilityPreservers/FullSevenClosestExtensions.lean#L132)
· [Exact count for a short comparison](OnlineReachabilityPreservers/FullSevenClosestExtensions.lean#L147)
· [Overlapping extension spans](OnlineReachabilityPreservers/FullSevenClosestExtensions.lean#L207).

At each closing phase, choose an endpoint separately for each triangle
with both remaining extensions. Count the two other rows' phase choices
and charge each selected contact at most once when it is realized.
The minimized total \(A\) is bounded by the earlier orientation
charge and by \(L^2\) times the sum of cover sizes for the eligible closing
edges that survive the mask. In the dense range \(M>8\max(n,p)\) at
\(L=\lfloor4M/p\rfloor\), the test \(3(L^3|D|+A)\le L^3M\) gives an indexed
witness retaining at least \(M/104\) within the original budgets and
average caps. The distinct nonempty version also takes distinct
nonempty input rows.
[Average cuts and weighted endpoint contacts](OnlineReachabilityPreservers/FullSevenMaskedContactOrientation.lean#L171)
· [Compare with the unfiltered orientation charge](OnlineReachabilityPreservers/FullSevenMaskedContactOrientation.lean#L245)
· [Compare with complete endpoint covers](OnlineReachabilityPreservers/FullSevenMaskedContactOrientation.lean#L285)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenMaskedContactOrientation.lean#L318)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenMaskedContactOrientation.lean#L341).

For a chosen row pair \((i,j)\), each assigned triangle has a comparison
on row \(j\) that must fit in a shifted piece. At a fixed phase of the
closing row \(i\), take the union of the phases that fit those comparisons.
Its size times \(L\) is a second
upper bound for the pair charge. This can be smaller than the sum
of the individual triangle charges when they use overlapping phases.
Minimizing with this bound gives a charge \(A\) no larger than the
previous masked orientation charge. For \(M>8\max(n,p)\) at the
original width \(L=\lfloor4M/p\rfloor\), the same test
\(3(L^3|D|+A)\le L^3M\) yields an indexed witness retaining at least
\(M/104\) within the original budgets and caps. The distinct nonempty
version takes distinct nonempty input rows.
[Bound each pair by its shared leg](OnlineReachabilityPreservers/FullSevenMaskedSharedLegPhases.lean#L44)
· [Combine pairs meeting the same contact](OnlineReachabilityPreservers/FullSevenMaskedSharedLegPhases.lean#L91)
· [Compare with the earlier masked charge](OnlineReachabilityPreservers/FullSevenMaskedSharedLegPhases.lean#L180)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenMaskedSharedLegPhases.lean#L253)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenMaskedSharedLegPhases.lean#L276).

Fix phases on a closing row and a supporting row shared by the
candidate triangles. Group the remaining triangle events by their
third row. For each such row, avoiding all events requires its phase
to lie outside the union of the allowed phases in the group.
The number of avoiding assignments is the product of those complement
sizes. Subtract from the size of the fixed phase set and sum over the
shared supporting row's phases to count all activations at the closing
phase. Rounding up on the earlier charge scale gives a safe cap no
larger than the shared-leg bound for the same pair and patterns.
[Exact number of avoiding assignments](OnlineReachabilityPreservers/FullSevenExactSharedLegUnion.lean#L76)
· [Exact count at a fixed closing phase](OnlineReachabilityPreservers/FullSevenExactSharedLegUnion.lean#L174)
· [Round the count to a safe charge](OnlineReachabilityPreservers/FullSevenExactSharedLegUnion.lean#L218)
· [Compare with the earlier shared-leg bound](OnlineReachabilityPreservers/FullSevenExactSharedLegUnion.lean#L226).

Use the rounded exact activation count for each pair in the
mask-aware repair. The sum across pairs is still an upper bound on
their combined contact charge. Minimizing over endpoint choices at each
closing phase gives a total \(A\) no larger than the shared-leg bound.
The input rows are simple, have unique pairwise intersections, and
are full-seven-free, with positive vertex and row budgets \(n,p\).
For \(M>8\max(n,p)\) and width \(L=\lfloor4M/p\rfloor\), a supplied
original-incidence mask \(D\) satisfying \(3(L^3|D|+A)\le L^3M\)
gives a full-seven witness retaining at least
\(M/104\) within the original budgets and caps. The distinct nonempty
version takes distinct nonempty input rows.
[Use exact pair counts to bound a contact](OnlineReachabilityPreservers/FullSevenExactSharedLegContacts.lean#L36)
· [Compare the minimized charges](OnlineReachabilityPreservers/FullSevenExactSharedLegContacts.lean#L101)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenExactSharedLegContacts.lean#L107)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenExactSharedLegContacts.lean#L134).

Count the union of all eligible triangle events assigned to a contact
at a fixed closing-row phase. Put both supporting rows of each pattern
in the same group. The count is the size of the fixed-phase fiber
minus the product of the individual group avoidance counts.
Rounding up bounds the contact charge on its existing scale.
The new minimized charge is no larger than the sum-based charge.
For simple full-seven-free rows with unique pairwise intersections,
positive budgets \(n,p\), \(M>8\max(n,p)\), and \(L=\lfloor4M/p\rfloor\),
the supplied original-incidence mask \(D\) and new charge \(A\) give
a frozen \(M/104\) witness under \(3(L^3|D|+A)\le L^3M\).
[Exact group product](OnlineReachabilityPreservers/FullSevenExactContactUnion.lean#L152)
· [Bound the realized contact](OnlineReachabilityPreservers/FullSevenExactContactUnion.lean#L177)
· [Compare minimized charges](OnlineReachabilityPreservers/FullSevenExactContactUnion.lean#L219)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenExactContactUnion.lean#L224)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenExactContactUnion.lean#L251).

Fix one original-rank cut on a closing row and take any family of
surviving triangles crossing it. Assume simple original rows, unique
pairwise intersections, and full exclusion through five. Connect the
two supporting rows of each triangle. Every nonempty subset of these
edges has a supporting row
incident to just one edge. Within a supporting row, the corners
follow the order of the opposite contacts on the closing row. If
a corner has both an earlier and a later neighbor on its row, its
opposite supporting row is a leaf.
[Order on the first supporting row](OnlineReachabilityPreservers/FullSevenCutTriangleSupport.lean#L64)
· [Order on the second supporting row](OnlineReachabilityPreservers/FullSevenCutTriangleSupport.lean#L81)
· [Interior corner on the first row](OnlineReachabilityPreservers/FullSevenCutTriangleSupport.lean#L292)
· [Interior corner on the second row](OnlineReachabilityPreservers/FullSevenCutTriangleSupport.lean#L303)
· [Leaf in every nonempty subset](OnlineReachabilityPreservers/FullSevenCutTriangleSupport.lean#L487).

At a single original closing contact, assume simple original rows,
unique pairwise intersections, and full exclusion through three.
The supporting row at the contact is the center of a star, and the
supporting rows of distinct centers are disjoint. This remains true
when one center participates in both closing orientations.
Consequently the exact masked contact count factors by the supporting
centers, with one avoidance count for each independent group.
[Disjoint supports](OnlineReachabilityPreservers/FullSevenContactStars.lean#L61)
· [Project a masked pair](OnlineReachabilityPreservers/FullSevenContactStars.lean#L108)
· [Group by center](OnlineReachabilityPreservers/FullSevenContactStars.lean#L143)
· [Exact count by centers](OnlineReachabilityPreservers/FullSevenContactStars.lean#L179).

The fraction of phase assignments that activate a masked contact
is one minus the product of the individual pairs' avoidance fractions.
Each factor uses the exact count for its shared supporting row,
divided by the number of assignments at the fixed closing phase.
Inactive pairs contribute a factor of one. This formula uses
simplicity, unique pairwise intersections, and full exclusion through
three to separate the supports of different pairs.
[Grouped fractions](OnlineReachabilityPreservers/FullSevenContactProduct.lean#L39)
· [Exact pair product](OnlineReachabilityPreservers/FullSevenContactProduct.lean#L215)
· [Apply to masked patterns](OnlineReachabilityPreservers/FullSevenContactProduct.lean#L259).

For simple original rows with unique pairwise intersections and full
exclusion through five, every nonempty family of triangles on a fixed
closing row has fewer triangles than occupied supporting roles. Each
supporting row counts separately in the two roles. The bound applies
to families whose closing comparisons span different cuts.
At width \(L=\lfloor4M/p\rfloor\), count the occupied supporting roles
of triangles that survive the supplied original-incidence mask \(D\)
and close on a row of original length greater than \(L\). Charge
the role count minus one per such row, with zero charge if there
are no surviving triangles.
For full-seven-free input in the dense range \(M>8\max(n,p)\), if
the total charge plus \(|D|\) is at most \(M/3\), cleaning retains
at least \(M/104\) within both original budgets and all four
original-average caps. The literal version takes distinct nonempty rows.
[Role with one incident edge](OnlineReachabilityPreservers/FullSevenCutTriangleSupport.lean#L243)
· [Count occupied supporting roles](OnlineReachabilityPreservers/FullSevenCutTriangleSupport.lean#L507)
· [Support-role budget](OnlineReachabilityPreservers/FullSevenLongSupportBudget.lean#L20)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenLongSupportBudget.lean#L74)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenLongSupportBudget.lean#L116).

At each closing-row phase, keep only surviving triangles with both
closing extensions available. Each supporting comparison must fit
at some phase of its own row. The tagged support graph admits a
vertex cover of the same size as a matching. Mapping the selected
roles to closing labels gives a cover costing at most that matching size.
For a supplied original-incidence mask \(D\), let \(B\) be the sum
of these matching numbers across closing rows and phases at
\(L=\lfloor4M/p\rfloor\). Assume simple full-seven-free input with
unique pairwise intersections and positive budgets \(n,p\) at most \(M\).
In the dense range \(M>8\max(n,p)\), the test \(3(L|D|+B)\le LM\)
retains at least \(M/104\) within both original budgets and all four
original-average caps.
The distinct nonempty version takes distinct nonempty input rows.
[Tagged cover and matching](OnlineReachabilityPreservers/FullSevenRoleMatchingBudget.lean#L119)
· [Project the cover to labels](OnlineReachabilityPreservers/FullSevenRoleMatchingBudget.lean#L171)
· [Compare to the raw role count](OnlineReachabilityPreservers/FullSevenRoleMatchingBudget.lean#L260)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenRoleMatchingBudget.lean#L325)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenRoleMatchingBudget.lean#L353).

At cutoff \(k\), join two vertex labels when a simple incidence
cycle of length at most \(2k\) contains both. Group each simple row by
the resulting components, retaining the relative order inside
each component. Every candidate bridge through the cutoff lies
inside one component, so both modes of bridge exclusion are
preserved at their selected cutoff. Each regrouped row is a
permutation of the original, preserving all incidence counts.
[Preserve bridge exclusion](OnlineReachabilityPreservers/IncidenceCycleStableReorder.lean#L31)
· [Preserve every row's incidence list up to permutation](OnlineReachabilityPreservers/IncidenceCycleStableReorder.lean#L114)
· [Canonical short-cycle grouping](OnlineReachabilityPreservers/IncidenceCycleStableReorder.lean#L174).

Assign each vertex to an owner and record which rows meet each owner.
If this incidence support has girth greater than \(2k\), all corners
of a bridge through cutoff \(k\) belong to one owner. This gives a
packing rule that preserves either bridge exclusion. Keep the visits
to each owner from a given parent row on one piece and retain their
relative order. Order the pieces by their parents so that the half
mode retains the arrival order of distinct parents.
If the rows are simple and full-free through \(k\), both positive
budgets are at most the original mass \(M\), and every row's visits
to a single owner fit the width \(\lfloor4M/p\rfloor\), standard
degree copying and packing retain at least \(M/4\) within both
original budgets and all four original-average caps. For distinct
nonempty input at cutoff at least two, the literal witness keeps at least \(M/8\).
[Localize the bridge corners](OnlineReachabilityPreservers/HighGirthRowSupportPacking.lean#L18)
· [Preserve exclusion under packing](OnlineReachabilityPreservers/HighGirthRowSupportPacking.lean#L141)
· [Pack owner groups to width](OnlineReachabilityPreservers/HighGirthRowSupportPacking.lean#L193)
· [Indexed frozen witness](OnlineReachabilityPreservers/HighGirthRowSupportPacking.lean#L229)
· [Distinct nonempty frozen witness](OnlineReachabilityPreservers/HighGirthRowSupportPacking.lean#L278).

A rectangular high-girth support can group several copies of a
template path system into common arrival layers. Each owner uses
one row per layer, and each global row meets one owner of each
owner color. High girth localizes short bridges to an owner, where
rows and corners project to the original template. A girth greater
than four, at least two owners per row, and nonempty template rows
make the glued rows distinct. Simplicity is inherited from the template.

At each incidence, the glued row has the exact predecessor rank of
its local row. Consequently any safe shift of the glued degree blocks
induces a safe shift in each template copy. The occupied copy counts
add over owners, so a local lower bound on the required support
scales by the number of owners. The original degree width is
unchanged, and the numerator of the path width is multiplied by
the number of owners per row.
[Rectangular high-girth support](OnlineReachabilityPreservers/ColoredRectangularOwnerSupport.lean#L73)
· [Distinct rows](OnlineReachabilityPreservers/ColoredRectangularOwnerSupport.lean#L218)
· [Half-bridge projection](OnlineReachabilityPreservers/ColoredRectangularOwnerSupport.lean#L261)
· [Exact arrival ranks](OnlineReachabilityPreservers/ColoredRectangularOwnerSupport.lean#L330)
· [Project a safe degree shift](OnlineReachabilityPreservers/ColoredRectangularOwnerSupport.lean#L374)
· [Copy-budget lower bound](OnlineReachabilityPreservers/ColoredRectangularOwnerSupport.lean#L461)
· [Original widths](OnlineReachabilityPreservers/ColoredRectangularOwnerSupport.lean#L480).

Layering the 37-petal example gives a dense, distinct half-five-free
input at its original widths 37 and 77. For a finite group of size
\(H\), it has \(1792H\) vertex labels, \(851H\) rows, and \(16576H\)
incidences. The rows already satisfy the length cap. Every permitted
offset at a center leaves 36 petals requiring a cut at a private
auxiliary label. Together with the occupied center copies, a
half-five-preserving shift of the full input requires at least
\(2704H\) labels, exceeding the three-halves allowance of \(2688H\).
This bounds the unchanged-incidence shift method. The general
half-five cleaning theorem below permits deletions.
[Original template exclusion](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L248)
· [Active petals require an auxiliary cut](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L467)
· [Local copy lower bound](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L562)
· [Dense original input](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L679)
· [Original-width copy obstruction](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L708).

The same dense input has an explicit cleaning. Retain each owner's
center, skip the 37 layers without centers, and make one center
copy per 37 remaining arrivals. Forgetting the copy indices gives
subsequences of the original rows. The cleaned rows are distinct,
nonempty, and exclude full bridges through five. Each row has
length 16 and each copied center has degree 37. This uses \(352H\)
labels and \(814H\) rows, satisfies all four original-average caps,
and retains \(13024H\) incidences, more than half the original mass.
[Projection to original rows](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L767)
· [Full-bridge exclusion through five](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L823)
· [Distinct rows](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L858)
· [Exact copy degree](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L890)
· [Both budgets and all four caps](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L920).

A separate dense, distinct example rules out every shift of the
consecutive degree blocks at the original width 51 that retains
all incidences. In the shared auxiliary-vertex construction,
each auxiliary vertex occurs in four pairs of adjacent arrival
ranks, one pair per owner color. A shift can cut at most one of
the four pairs. Each owner has 50 active petals requiring such
a cut. If the inner support group has size \(H\), there are
\(200H\) obligations and only \(153H\) auxiliary vertices.
Chronological layering preserves this obstruction, gives rows
of length 32, and raises the original length width to 128.
Adding a multiple of the width to a vertex offset only relabels
that vertex's copies, so arbitrary offsets give the same impossibility.
The obstruction applies to shifted splitting with every incidence
retained. The unrestricted half-five theorem below permits deletions.
[Half-five exclusion in the shared core](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L94)
· [Exact helper arrival ranks](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L285)
· [Counting obstruction at width 51](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L491)
· [Dense original input and widths](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L596)
· [No safe shift at the original degree width](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L659).

On this width-51 input, keeping the two-helper prefix layers gives a
distinct simple cleaning with degree four, row length 32 and exactly one
fifth of the original mass. It meets both original budgets and all four
original-average caps. Full bridges through size five are excluded because
the high-girth supports confine them to one tile, where every retained
comparison runs from a start helper to a join helper.
[Projection to original rows](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L768)
· [Distinct retained rows](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L783)
· [Exact degree four](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L901)
· [Both budgets, four caps, and one fifth of the mass](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L921)
· [Full bridge exclusion through five](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1031).

A second cleaning of the same width-51 family keeps all rows and
uses the original vertex budget exactly. Each center has four copies.
Put the two incidences of each opposite comparison in the same
copy at that center. Keeping their endpoint together preserves
half-bridge exclusion through five even though the copy groups are
nonconsecutive. Delete twelve middle-helper layers to pay for the
extra copies. The resulting degrees are eight and 51, the distinct
simple rows have lengths 16 or 32, and all four original-average caps
hold. The retained mass is exactly \(81M/85\).
[Pairs stay in one copy](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1083)
· [Half-five exclusion in the packed core](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1264)
· [Exact row projection](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1403)
· [Dense half-five exclusion](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1414)
· [Distinct retained rows](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1427)
· [Degrees eight and 51](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1433)
· [Exact mass and original caps](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1457).



















For cleaning at the original averages in full mode, ordinary degree
copying leaves only the rows to test. At width \(L=\lfloor4M/p\rfloor\),
charge each marked component in an overlong row for its size above
\(\lfloor L/4\rfloor\). A single occupied erasure mask makes the remaining
components fit and costs at most this sum. The row charge is at most the
previous charge on both axes. If eighteen times the row charge is at most
\(M\), the cleaned family retains at least \(M/32\) within both original
budgets and all four original-average caps at the same cutoff. The indexed
input is simple and full-free, with mass at least both positive budgets.
The distinct nonempty version uses \(k\ge2\). This is a sufficient
condition on the input.
[Retained row test](OnlineReachabilityPreservers/FullMarkedFrozen.lean#L41)
· [Charge comparison](OnlineReachabilityPreservers/FullMarkedFrozen.lean#L90)
· [Row erasure](OnlineReachabilityPreservers/FullMarkedFrozen.lean#L144)
· [Indexed frozen cleaning](OnlineReachabilityPreservers/FullMarkedFrozen.lean#L187)
· [Distinct nonempty frozen cleaning](OnlineReachabilityPreservers/FullMarkedFrozen.lean#L204).

For full bridges the row charge can also be measured after ordinary
degree copying. Each copied row graph maps injectively into its original
marked row graph. If an original component breaks into several pieces,
the sum of those pieces' excess sizes is at most its original excess.
The copied-row charge is therefore at most the original-row charge.
With copied-row charge at most \(M/18\), the same \(M/32\) guarantee holds
at the original averages and cutoff within both original budgets. The
indexed theorem uses simple full-free paths and \(M\) at least both
positive budgets. The literal theorem takes and gives distinct nonempty
paths and uses \(k\ge2\). The copied-row bound is a sufficient condition.
[Overflow under injective homomorphisms](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L613)
· [Charge after copying](OnlineReachabilityPreservers/FullMarkedCopiedRows.lean#L12)
· [General copied-row cleaning](OnlineReachabilityPreservers/FullMarkedCopiedRows.lean#L30)
· [Indexed copied-row bound](OnlineReachabilityPreservers/FullMarkedCopiedRows.lean#L87)
· [Distinct nonempty copied-row bound](OnlineReachabilityPreservers/FullMarkedCopiedRows.lean#L103).

For the full mode, apply the unrestricted degree projection first.
After copying, the path-piece projection has the identity map on
vertices, so any label repeated before the incidence trail closes is a row.
An overlong-row test in the copied incidence graph suffices. The
original-row version follows by mapping the copied incidence edges
injectively. Two edge-disjoint cycles based at one copied row map
to edge-disjoint circuits, and each contains a simple cycle through
the projected row. Thus the pointwise bound on combined length
transfers to the copies. Both tests give the same complete four
starting caps within the original budgets.
[Edge-injective transport](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L171)
· [Copied row test](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L999)
· [Original row test](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1012)
· [Frozen cleaning](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1041).

The same localized tests apply to output averages. Use a linear-mass
witness for \(M\le392\max(n,p)\). Otherwise the selected rectangle
has mass \(m\ge M/49\), so both rounded widths \(2m/n\) and \(2m/p\)
are at least sixteen. Its lengths and degrees are bounded by the
original ones, and its incidence graph embeds in the original graph.
It suffices to test original rows longer than sixteen and, in half
mode, original vertices of degree greater than sixteen. The full
mode uses the unrestricted degree projection and the row-only test
after the rectangle is chosen.
[Dense rectangle rule](OnlineReachabilityPreservers/LocalAverageCleaning.lean#L324)
· [Indexed witness](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1117)
· [Literal witness](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1177).

Grouping by connected components of the incidence graph after a label
is deleted gives a different sufficient condition for splitting. A
bridge connects all its row and vertex labels in the incidence graph.
When incidences from the same deleted component stay together, the
projection is injective on each of these connected components. With the
original degree copies, this yields a frozen witness whenever each
copied row's groups fit the original width and the degree copies are
admissible in the chosen bridge mode. The indexed witness keeps at
least one quarter of the original mass. The literal witness keeps at
least one eighth at cutoff at least two, with distinct nonempty simple
paths and exclusion on the original rows as well as the degree copies.
Both have the original budgets and four starting caps. An argument for
constant retention when a group exceeds the width remains open in general.
[Projection](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L113)
· [Packed rows](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L253)
· [Indexed witness](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L310)
· [Literal witness](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L363).

For example, at \(n=p=9\) and \(M=10\), take the rows
\([0,1,2,3,4,5]\), \([5,0]\), and \([4,1]\), plus six empty indexed
rows. Both original widths are four. The original family excludes
all full bridges. Its width-four consecutive split creates a full
four-bridge with river \(4\to1\). The copied incidence graph has two
edge-disjoint four-cycles at the overlong row. The pieces
\([0,1,4,5]\) and \([2,3]\) retain whole neighbor groups there.
They preserve both bridge exclusions at every cutoff. The group-size
bound also meets the frozen cleaner's hypothesis at the actual
original width and gives an indexed full witness at every cutoff.
[Split failure](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L159)
· [Cycle-pair test failure](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L189)
· [Grouped exclusion](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L114)
· [Frozen witness](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L223).

The deleted-label construction also makes the degree split itself
admissible when each group of incident rows at a deleted vertex fits
the original degree width. Its incidence transpose exchanges the labels
while the resulting degree copies retain each original row's vertex
sequence under projection. Both width tests can use the original
graph, since copying vertices cannot enlarge the deleted-row groups.
For admissible simple input of mass at least both positive budgets,
the resulting indexed frozen witness retains at least \(M/4\) at the same
cutoff in either mode. The literal version retains at least \(M/8\)
and takes and gives distinct nonempty simple rows at cutoff at least
two. These guarantees include both original budgets and all four
starting-average caps.
[Grouped degree copies](OnlineReachabilityPreservers/IncidenceDegreeComponentCleaning.lean#L43)
· [Indexed cleaning](OnlineReachabilityPreservers/IncidenceDegreeComponentCleaning.lean#L225)
· [Literal cleaning](OnlineReachabilityPreservers/IncidenceDegreeComponentCleaning.lean#L243).

The mixed-cycle half-six example meets both group-size bounds at its
original widths four and eight. In the graph with the bridge terminal
deleted, a coloring constant across each edge bounds each group of its
incident rows by two. The remaining vertices already have degree at
most two, and the rows have length two. Whole-component copies of
degree at most four preserve the input row projections and exclusion
at any chosen half cutoff. They give the indexed frozen witness with
both budgets, four starting caps and at least one quarter of the mass.
[Group-size bound](OnlineReachabilityPreservers/IncidenceDegreeComponentAudit.lean#L59)
· [Degree copies](OnlineReachabilityPreservers/IncidenceDegreeComponentAudit.lean#L82)
· [Frozen witness](OnlineReachabilityPreservers/IncidenceDegreeComponentAudit.lean#L95).

The two-sided component test also permits prior incidence deletion.
For a restriction retaining at least two thirds of the original
mass, check its groups against the original widths. Its bridges
already occur in the original family, and the grouped copies and
pieces preserve the selected exclusion. The original lower caps still
leave at least one eighteenth of the original mass after the two
quadratic trims. The indexed and literal outputs use both original
budgets and all four starting-average caps. The literal theorem uses
distinct nonempty simple input and output at cutoff at least two.
[Indexed restriction](OnlineReachabilityPreservers/IncidenceComponentRestriction.lean#L13)
· [Literal restriction](OnlineReachabilityPreservers/IncidenceComponentRestriction.lean#L39).

At a finite cutoff \(k\), the projection only needs incidences to stay
together when their original neighbors connect within \(k-2\) edges
after deleting the common label. Any two labels on the bridge's closed
incidence walk are joined within \(k\) edges. At a repeated projected
label, take the first return on a simple such path and remove its outer
two edges. The interior meets the shorter connection test, so the
supposed two copies coincide. A projection preserving incidences and
comparisons with monotone parent order preserves the bridge cutoff.
[Closed walk](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L380)
· [Bounded first-return proof](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L29)
· [Projection theorem](OnlineReachabilityPreservers/ShortIncidenceProjection.lean#L56).

Connected groups of these short links can be used for path packing.
Each group is contained in a deletion component of the graph being
tested. For simple input of mass at least both positive budgets and
with admissible degree copies, the original path-width test on all
such groups yields the indexed \(M/4\) frozen witness and the literal
\(M/8\) witness in either mode. The literal version uses original
admissibility, distinct nonempty simple input and output, and cutoff
at least two. Both budgets
and all four starting-average caps hold. Full exclusion also permits
checking the short-link group sizes before degree copying.
[Bounded group packing](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L109)
· [Indexed cleaning](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L166)
· [Original group check](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L198)
· [Literal cleaning](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L220).

Bounded links also apply to the degree split. Swap the sides of the
incidence graph to group the incident rows at each original vertex.
Their short connections keep their lengths under the swap. If the
vertex groups fit the original degree width and the original row
groups fit the original path width, both splits preserve the chosen
exclusion. For admissible simple input with mass at least both positive
budgets, the indexed and literal frozen witnesses keep both budgets
and all four caps, with retention at least \(M/4\) and \(M/8\),
respectively. The literal theorem uses distinct nonempty simple input
and output at cutoff at least two.
[Degree grouping](OnlineReachabilityPreservers/ShortIncidenceDegreePacking.lean#L21)
· [Indexed cleaning](OnlineReachabilityPreservers/ShortIncidenceDegreePacking.lean#L139)
· [Literal cleaning](OnlineReachabilityPreservers/ShortIncidenceDegreePacking.lean#L157).

The grouping premises admit finite checks. Searching backward in the
incidence graph with a label deleted decides existence of the bounded
walks used in the projection lemmas. Computing the connected groups
from these searches gives the original short-link groups exactly. A
search up to the total number of labels also gives the tested row's
neighbors in each whole deletion component. The degree test works in
the transposed incidence graph.
[Bounded walks](OnlineReachabilityPreservers/IncidenceConnectionSearch.lean#L60)
· [Short-link computation](OnlineReachabilityPreservers/IncidenceConnectionSearch.lean#L117)
· [Whole-component computation](OnlineReachabilityPreservers/IncidenceConnectionSearch.lean#L129).

The short-link test applies at the original widths to an indexed
full-four-free family with \(n=9\), \(p=M=18\). Its first row has length
six and all six of its vertices form one deletion group. Every
radius-two group has at most three vertices. The original degree and
path widths are eight and four, respectively, and both bounded size
tests fit. The resulting indexed witness retains at least one quarter
of the mass at cutoff four, with both original budgets and all four
starting-average caps.
[Whole deletion group](OnlineReachabilityPreservers/ShortIncidenceRowAudit.lean#L50)
· [Short-link groups](OnlineReachabilityPreservers/ShortIncidenceRowAudit.lean#L61)
· [Frozen witness](OnlineReachabilityPreservers/ShortIncidenceRowAudit.lean#L88).

At every fixed finite full cutoff, a regular finite path family can
have any common degree and row length \(w\ge2\). Use the involutions in
the reduced-word construction as the incidences of a high-girth graph.
The incidence symmetry gives degree \(w\) and row length \(w\). The
supports have unique intersections and give distinct simple nonempty
rows. A bridge at the prescribed cutoff would have to lie in a single
support, which has one row. Disjoint copies preserve all of these
properties. With room for one copy within both original budgets and
the original mass, use the compatible width inequalities
\(M\le4w\min(n,p)\) and \(w\max(n,p)\le4M\), choose the number of
copies within both budgets and the original mass. Rounding down the
number of copies still gives mass at least \(M/8\).

The width \(w=32\) applies in the dense case when both original
averages are at most 128 and both budgets are sufficiently large
depending on the finite cutoff. The low-mass construction covers
\(M\le8\max(n,p)\). For any such distinct nonempty simple input that
excludes half-bridges through two and has \(M\ge n\), the output
excludes full bridges through the prescribed cutoff, fits both original
budgets and all four original-average caps, and keeps at least \(M/8\).
[Regular finite family](OnlineReachabilityPreservers/RegularBridgeFreePaths.lean#L147)
· [Disjoint copies](OnlineReachabilityPreservers/RepeatedRegularPaths.lean#L140)
· [Compatible widths and budgets](OnlineReachabilityPreservers/RepeatedRegularPaths.lean#L223)
· [Bounded original-average witness](OnlineReachabilityPreservers/RepeatedRegularPaths.lean#L242).

The same reduced-word argument applies to different row and vertex
degrees. For a requested vertex degree \(d\) and row length \(w\), label
the row side by \(d\) copies of the finite group and the vertex side by
\(w\) copies. Use a different involution for each pair of copy labels.
An incidence fixes the group coordinate on either side from the other
one. Two consecutive edges with the same edge color must go back to
the same vertex of the incidence graph. A short cycle would therefore
give a nonempty reduced word that fixes a group coordinate under left
multiplication. The girth bound excludes that cycle. Each vertex has
one incident row from each row copy, and each row uses one vertex from
each vertex copy. For \(w\ge2\) the rows are distinct, simple and
nonempty. The construction gives full exclusion through the selected
cutoff, with the exact two counts \(dt\) rows and \(wt\) vertices for a
positive integer \(t\).
[Girth from the edge action](OnlineReachabilityPreservers/ReducedWordIncidenceGirth.lean#L127)
· [Rectangular incidence girth](OnlineReachabilityPreservers/BiregularBridgeFreePaths.lean#L107)
· [Exact row lengths and vertex degrees](OnlineReachabilityPreservers/BiregularBridgeFreePaths.lean#L141).

The block need not have the same number of row and vertex labels.
Write its mass as either the vertex count times the common degree
or the row count times the common length. The largest integer number
of copies that fits is the minimum of the two budget quotients and the
mass quotient. When one block fits, multiplication back from each
integer quotient keeps at least half of its original limit. Each
support limit then gives an \(M/8\) mass guarantee, and the mass
limit gives an \(M/2\) guarantee.

With path length \(w\ge2\) and vertex degree \(d\ge1\), increasing
coordinate fibers give a full-bridge-free family at every cutoff on
exactly \(w^d\) vertices and \(d w^{d-1}\) rows. Repeat one grid when
it fits both original budgets and the mass and its regular values
meet the four caps. The result has mass between \(M/8\) and \(M\).
For supported budgets one can take \(d=\lceil M/(4n)\rceil\) and
\(w=\max(2,\lceil M/(4p)\rceil)\). If both means are bounded by
\(C\), the condition \(g^{g+1}\le\min(n,p)\), for
\(g=\max(2,\lceil C/4\rceil)\), suffices at every cutoff.
In the coordinate grid, a comparison along an axis increases
that coordinate and fixes every other coordinate. A bridge chain
is therefore nondecreasing in every coordinate. Its endpoints share
the river's fixed coordinates, so all arcs must use the river's axis.
There is just one fiber on that axis through the first vertex, which
would make the first arc the river. One row per axis contains each
vertex, and summing incidences gives the exact row count.
[Coordinate fibers](OnlineReachabilityPreservers/CoordinateFiberPaths.lean#L165)
· [Compatible grid](OnlineReachabilityPreservers/CoordinateFiberPaths.lean#L235)
· [Rounded dimensions](OnlineReachabilityPreservers/CoordinateFiberPaths.lean#L261)
· [Cutoff-independent threshold](OnlineReachabilityPreservers/CoordinateFiberPaths.lean#L303).

Fix a bound \(C\) on both original averages. In the dense case the
ceilings of \(M/(4n)\) and \(M/(4p)\) choose the two regular values
and satisfy all four caps. Each value is at most \(C\). There are
finitely many resulting pairs, so a single threshold on both budgets
fits one block of every required shape, including its mass. The input
has distinct nonempty simple rows, excludes half-bridges through two
and has \(M\ge n\), as in the bound-128 case. The existing all-size
construction covers low mass. This gives the original-average witness for
every fixed \(C\) and finite cutoff, with both budgets and mass from
\(M/8\) to \(M\).
[Rectangular copies](OnlineReachabilityPreservers/RepeatedRegularPaths.lean#L122)
· [Compatible block](OnlineReachabilityPreservers/RepeatedRegularPaths.lean#L154)
· [Bounded original averages](OnlineReachabilityPreservers/BoundedMeansFullCleaning.lean#L40).

A maximal incidence graph gives an explicit budget condition for
growing averages. Add an edge across the two sides when both endpoints
have room and no existing walk between them has length at most
\(2k-1\). A new cycle of size at most twice the cutoff would use the added
edge and leave a forbidden short walk. At a maximum, whenever one side
has a deficient label, the deficient labels on the opposite side
lie in the walk ball around that label. With degree limits
\(d=\lfloor M/n\rfloor\) and \(w=\lfloor M/p\rfloor\), each such ball
has at most \((\max(d,w)+1)^{2k-1}\) labels. If eight times this
bound fits the larger original budget, either the other side is
full or all but at most one eighth of this side's labels are full.

When \(M\ge8\max(n,p)\), rounding and the missing labels still leave
at least \(3M/4\) incidences. The incidence girth excludes full bridges
through \(k\). Peeling at the two original one-quarter averages keeps
at least \(M/4\) incidences, fits both budgets, and meets all four caps.
The output rows are distinct, nonempty and simple. The size condition
is explicit and can allow both input averages to grow.
[Single-edge extension](OnlineReachabilityPreservers/HighGirthEdgeExtension.lean#L53)
· [Walk ball bound](OnlineReachabilityPreservers/HighGirthEdgeExtension.lean#L129)
· [Maximal capped graph](OnlineReachabilityPreservers/HighGirthDegreePacking.lean#L230)
· [Frozen witness](OnlineReachabilityPreservers/HighGirthOriginalCaps.lean#L74).

The opposite endpoints require odd walks. Start with at most \(w\)
neighbors from a row, or at most \(d\) from a vertex. A pair of additional
steps uses at most \(dw\) choices and the shorter walk remains available.
With \(B=(dw+1)^{k-1}\), the resulting two ball bounds are \(wB\) for
vertices and \(dB\) for rows. Either \(8wB\le n\) or \(8dB\le p\) pays
the missing-label charge in the same dense regime. The mass guarantee,
both budgets and all four original-average caps persist.
[Odd walk count](OnlineReachabilityPreservers/HighGirthAlternatingWalks.lean#L67)
· [Original-average witness](OnlineReachabilityPreservers/HighGirthOriginalCaps.lean#L93).

There is a second construction when the budgets fit a prime moment
block. Restrict the first coordinate to \(w\) layers and the slopes
to \(d\) values, preserving the \(r-1\) coordinates with arbitrary
intercepts. A vertex lies on one row of each slope. The first two
layers determine a row's slope and intercepts. Comparisons keep their
order under the embedding into the whole moment family. Because a
bridge uses distinct increasing layers, only \(r=\min(k,w)\) slope
moments including the constant are needed for cutoff \(k\).
At the two rounded-up one-quarter widths, a fitting block and its
disjoint copies meet the original caps and retain at least \(M/8\).
[Rectangular moment construction](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L557)
· [Starting-average witness](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L118).

The Vandermonde equations use one unknown per participating slope.
There are at most \(d\) such slopes even for a bridge with more than
\(d\) rows. The first arc and the river use distinct rows sharing
the first vertex, so their slopes differ. The first arc's slope coefficient
contains a positive sum of natural layer increments, smaller than
the prime. This contradicts vanishing of the coefficient in the
field. Hence \(r=\min(k,w,d)\) moments suffice without changing the
copy construction or the original-average guarantees.
[Grouped moment equations](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L541)
· [Starting-average witness](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L155)
· [Witness excluding all full bridges](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L171).

The Vandermonde determinant is a unit in a residue ring when each
pair of selected slopes has unit difference. The remaining
contradiction uses the natural layer increment sum strictly between
zero and the modulus. With consecutive slopes \(0,\ldots,d-1\),
it suffices that \(q\ge\max(d,w)\) and every integer in
\([1,d-1]\) is coprime to \(q\). The coprimality condition holds for
a prime from Bertrand's interval and for any \(q\) congruent to one
modulo \((d-1)!\).
Choosing the option with the smaller upper bound widens the
budget conditions while preserving both budgets, the four caps and
the \(M/8\) guarantee. The fixed-modulus theorems also allow a
separately chosen \(q\) with the same coprimality.
[Coprime differences](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L507)
· [Specified modulus](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L193)
· [Choose a modulus](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L243)
· [All-size witness](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L288).

Over a field of order \(q=b^e\), with \(b\) prime and \(e\ge1\),
encode the layers in a basis over the prime subfield. Each coordinate
increases from zero to \(b-1\) before the next starts. For a selected
set of forward increments containing the first step, the coordinate
where that step begins grows by a positive amount at most \(b-1\).
The selected sum therefore survives even in small characteristic.
For rounded original lower widths \(d=\lceil M/(4n)\rceil\) and
\(w=\lceil M/(4p)\rceil\), the same moment block fits when
\(d\le b^e\), \(w\le e(b-1)+1\), \(wq^{r-1}\le n\) and
\(dq^{r-1}\le p\). Its rank is \(r=\min(k,w,d)\) for exclusion through
\(k\ge2\), or \(r=\min(w,d)\) for exclusion at every size. With positive
budgets and \(M\ge8\max(n,p)\), it gives at least \(M/8\) and all four
original caps. At \((n,p,M)=(48,64,768)\), the four-element field fits
both budgets exactly, with mass \(192\). The coprime residue method
needs a modulus of at least five for these four slopes, which needs
at least 75 vertices and 100 paths at rank three.
[Prime-power field rows](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L625)
· [Finite cutoff](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L336)
· [All-size exclusion](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L355).

The width bound \(e(b-1)+1\) is exact for the separating layer
encoding used here. Chevalley–Warning gives a nonempty zero-sum
subset of adjacent increments whenever their number exceeds
\(e(b-1)\). Starting the layer sequence at the first chosen increment
then violates the required separation test. The upper bound concerns
this encoding condition and leaves other constructions open.
[Exact layer capacity](OnlineReachabilityPreservers/MomentLayerCapacity.lean#L123).

For complete indexed moment blocks with two unit-separated slopes,
a nonseparating encoding gives an actual full bridge. The family
has one row for every slope and intercept tuple. Different labels
can represent identical lists when the encoding is constant.
Take a minimal
nonempty zero-sum set of increments. Use one slope on its selected
steps and the river slope in the intervening gaps. The gap row
differs from the river because the selected prefix is nonzero,
and its first moment multiplies that prefix by the unit slope
difference. The resulting ordered detour avoids the river.
Shortening repeated row labels gives a bridge. Consequently every
width above \(e(b-1)+1\) gives a bridge over the field of order \(b^e\)
whenever there are at least two distinct slopes and rank at least
two. With rank at least \(\min(w,d)\), where \(w\) is the width and
\(d\ge2\) is the slope count, the field bound is the exact all-size
threshold for complete moment blocks.
[Actual bridge](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L834)
· [Field obstruction](OnlineReachabilityPreservers/MomentLayerCapacity.lean#L132)
· [Exact threshold for moment blocks](OnlineReachabilityPreservers/MomentLayerCapacity.lean#L151).

Through cutoff five, the first arc's slope can repeat on the third
or fourth arc, with at most one repetition. Rows of the same slope
sharing a vertex coincide, so consecutive arcs have different slopes.
The layer condition then needs to separate one increment or the
sum of the increments on two disjoint intervals. The cubic graph
\(x\mapsto(x,x^3)\) in characteristic two separates both. For four
distinct parameters, a zero first-coordinate sum forces the
fourth to be the sum of the first three. The cubic sum then
factors as the product of their three pairwise differences.
A linear equivalence takes the pair of coordinates over the field
of order \(2^e\) into the field of order \(q=2^{2e}\).
This gives \(w\le2^e\) layers and \(d\le q\) slopes. For the
rounded starting lower caps and \(2\le k\le5\), set
\(r=\min(k,w,d)\). The tests \(wq^{r-1}\le n\) and \(dq^{r-1}\le p\)
keep at least \(M/8\) when the budgets are positive and
\(M\ge8\max(n,p)\), with all four original-average caps and
full exclusion through \(k\).
At \(q=64\), eight layers and 64 slopes give a rank-four block
of mass \(134{,}217{,}728\) that fits both budgets exactly at
\(n=2{,}097{,}152\), \(p=16{,}777{,}216\), and \(M=536{,}870{,}912\).
The complete indexed moment blocks over this field allow at most
seven layers for all-size exclusion. An eligible residue modulus for
the same widths and rank needs a larger block.
[Bounded layer test](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L444)
· [Binary cubic moment block](OnlineReachabilityPreservers/BinaryCubicMomentRows.lean#L12)
· [Original-average witness](OnlineReachabilityPreservers/BinaryCubicMomentRows.lean#L28).

For any \(s\ge1\), use the first \(s\) odd powers of each
layer parameter over the field of order \(2^e\). In a bridge
through \(2\le k\le2s+1\), the selected nonconsecutive arcs of the
first slope have at most \(2s\) distinct endpoints, an even
positive number. If the selected advances vanish, the odd
power sums of the endpoints vanish. Repeated squaring gives
the even power sums, and power zero vanishes by even
cardinality. The Vandermonde matrix on the distinct endpoints
would then force the vector of ones to vanish. Transporting
these coordinates to the field of order \(q=2^{se}\) allows
\(w\le 2^e\) layers and \(d\le q\) slopes. The block and the
original-average witness use the same rank and fit conditions
as the cubic case. The two-coordinate result remains the
\(s=2\) specialization.

For \(s=3\), \(e=4\) and \(k=7\), take \(w=16\), \(d=4096\),
\(n=2^{76}\), \(p=2^{84}\) and \(M=2^{90}\). The rank-seven
block fits both budgets at equality and has mass \(M/4\).
Complete indexed blocks over this field with at least two
distinct slopes allow at most 13 layers for all-size exclusion.
A unit-gap residue modulus
with the same widths and rank needs a larger block.
[Odd-power separation](OnlineReachabilityPreservers/BinaryOddMomentRows.lean#L54)
· [Regular construction](OnlineReachabilityPreservers/BinaryOddMomentRows.lean#L79)
· [All original caps](OnlineReachabilityPreservers/BinaryOddMomentRows.lean#L124).

In a complete moment block with at least two distinct slopes and
unit slope differences, failure of the finite layer test produces a
bridge within the same cutoff. The moment rank need only be at least
two for this direction. At rank at least \(\min(k,w,d)\), the test
characterizes full exclusion through cutoff \(k\).
[Bounded bridge](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L850)
· [Equivalence](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L883).

In characteristic two the finite test excludes zero sums on every
nonempty even set of at most \(k\) layer indices. Pairing consecutive
members of such a set in sorted order gives the selected arcs for
one direction. For the other direction, the nonconsecutive selected
arcs have disjoint endpoints. Through \(k\ge2s\), any two distinct
\(s\)-subsets with the same sum would give a forbidden zero sum on
their symmetric difference. Thus \(\binom{w}{s}\le q\) for every
complete binary moment block over a field of order \(q\) with at
least two distinct slopes, rank at least two and full exclusion
through \(k\ge2s\). For example, at
cutoff seven over the field of order 4096, there can be at most
30 layers. This bound applies to complete moment blocks.
[Even-set test](OnlineReachabilityPreservers/BinaryMomentLayerCapacity.lean#L14)
· [Subset-sum injection](OnlineReachabilityPreservers/BinaryMomentLayerCapacity.lean#L94)
· [Packing bound](OnlineReachabilityPreservers/BinaryMomentLayerCapacity.lean#L132).

For positive even \(e\), the field of order \(2^e\) has exact
layer capacity \(e+2\) through cutoff \(e+1\). The encoding uses
zero, the \(e\) basis vectors over the two-element field, and their
sum. A zero sum that includes the last vector must include every
basis vector. An even nonempty zero sum therefore uses all
\(e+2\) layers. For the upper bound, take \(e+3\) layers and add a
parity coordinate to the linear map on their binary subset vectors.
The kernel has dimension at least two. Each nonzero kernel vector
would have even support larger than \(e+1\), so it omits exactly one
coordinate. Adding two distinct such vectors gives a forbidden
nonzero vector of support at most two. With at least two distinct
slopes and sufficient rank, this also gives the exact width of
complete indexed moment blocks at cutoff \(e+1\).
[Exact layer capacity](OnlineReachabilityPreservers/BinaryParityMomentRows.lean#L211)
· [Exact block width](OnlineReachabilityPreservers/BinaryParityMomentRows.lean#L233).

For \(2\le k\le e+1\), use at most \(e+2\) layers and \(2^e\)
slopes. The regular construction needs rank at least two and at
least \(\min(k,w,d)\). The frozen witness takes \(w,d\) from the
original lower caps, so \(w,d\ge2\) under the density hypothesis
and \(\min(k,w,d)\) is a valid rank. When the two dimensions fit
the positive budgets and \(M\ge8\max(n,p)\), the witness keeps
all four original caps and incidence mass between \(M/8\) and \(M\).
For \(e=6\), eight layers and 64 slopes at rank seven fit
\(n=2^{39}\), \(p=2^{42}\), and \(M=2^{47}\). Both dimensions
fit at equality, and the witness has mass \(2^{45}=M/4\).
Complete indexed blocks over this field with at least two
distinct slopes admit at most seven layers for all-size
exclusion, with equality at sufficient rank.
[Regular block](OnlineReachabilityPreservers/BinaryParityMomentRows.lean#L248)
· [Original-average witness](OnlineReachabilityPreservers/BinaryParityMomentRows.lean#L275).

Another all-size construction uses just the first two slope
coordinates. For layer count \(w\ge2\) and slope count \(d\ge1\),
take a prime \(q>wd^2\) and slopes from zero through \(d-1\).
Any bridge advances monotonically in the layer index. Its
first and second slope-moment sums agree with the river sums
modulo \(q\). All four sums are below \(q\), so the equalities
hold over the integers. The weighted sum of squared differences
from the river slope is zero. Each arc has a positive layer
increment, so every arc uses the river slope. The first arc
shares a vertex with the river, and its slope and intersection
determine the same row. This contradicts the bridge definition.

The block has constant length \(w\), constant degree \(d\),
\(wq^2\) vertices and \(dq^2\) rows. For positive original budgets
and \(M\ge8\max(n,p)\), take \(w,d\) to be the rounded original
lower widths. The two fit tests give all four original-average
caps, full exclusion at every size, and mass in \([M/8,M]\).
Bertrand's postulate gives an explicit polynomial fit test
using \((2wd^2)^2\) in place of \(q^2\).

For the specified-prime test, take \(w=d=16\), \(q=4099\),
\(n=p=16q^2\) and \(M=1024q^2\). Both budget fit inequalities
hold at equality, and the block has mass \(M/4\).
An earlier field construction at the same width and degree
using rank 16 requires scale at least \(17^{15}\) over a prime
field. The new fit condition gives a separate sufficient regime
for all-size cleaning.
[All-size regular block](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L1026)
· [Frozen caps with a given prime](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L381)
· [Polynomial fit test](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L410).

The two integer sums can use a single residue coordinate. Set
\(B=wd+1\) and encode slope \(s\) as \(s+Bs^2\). For layer count
\(w\ge2\), if \(q>w(d+Bd^2)\), neither the arc sum nor the river sum
wraps modulo \(q\). Each first-moment sum is below \(B\).
Reducing the integer equality modulo \(B\) recovers the first
moments, and subtracting them recovers the second moments.
The same variance calculation then excludes every full bridge.
Adjacent layers differ by one, so distinct slopes distinguish rows
also over composite moduli. The block uses \(wq\) vertices and \(dq\)
distinct nonempty simple rows of length \(w\), with degree \(d\).

For positive budgets and \(M\ge8\max(n,p)\), use the rounded
original lower widths and the explicit modulus \(q=1+w(d+Bd^2)\).
If \(wq\le n\) and \(dq\le p\), the resulting all-size witness
meets all four original-average caps and keeps mass in \([M/8,M]\).
At \(w=d=16\), the composite modulus is \(q=1{,}052{,}929=17\cdot61{,}937\).
The budgets \(n=p=16q\) fit at equality for \(M=1024q\), and the
regular block itself has mass \(M/4\). The two-coordinate
specified-prime test at these widths needs scale greater than \(4096^2\).
[One-coordinate regular block](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L1211)
· [Exact original caps at the packed modulus](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L435).

For positive budgets and \(M\ge8\max(n,p)\), the single inequality
\(M^6\le128n^4p^3\) implies both one-coordinate fit tests. Indeed
\(8pw\le3M\) and \(8nd\le3M\) for the two rounded lower widths,
and the explicit modulus is at most \(2w^2d^3\) since \(w,d\ge2\).
Thus the stated density condition supplies both budgets, all four
original caps and an all-size full witness of mass at least \(M/8\).
This gives a sufficient starting-mass scale \(n^{2/3}p^{1/2}\).
[Explicit density condition](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L489).

The same one-coordinate row construction accepts any injective integer
slope encoding that separates weighted means of total weight at most
\(w-1\), where \(w\ge2\) is the number of layers. The modulus satisfies
\(q>(w-1)L\), with \(L\) an upper bound on the encoded slopes. Choose
\(d\) slopes on one sphere in the digit box \(\{0,\ldots,a-1\}^h\). Pigeonholing by squared
norm suffices when \(d(h(a-1)^2+1)\le a^h\). At radix
\(B=(w-1)(a-1)+1\), each weighted digit sum is below \(B\), so equality
of weighted integer encodings gives equality in every coordinate.
Equal norms then make the sum of weighted squared distances to the
river slope zero. Its first arc has positive weight, so its slope agrees
with the river's, and their common vertex forces both rows to coincide.

With positive budgets and \(M\ge8\max(n,p)\), use the two rounded
original lower widths \(w,d\), and take \(q=B^h\). If \(wq\le n\)
and \(dq\le p\), the resulting all-size full witness meets all four
original caps with mass between \(M/8\) and \(M\). For \(w=8\) and
\(d=2048\), the digit-sphere choice \(a=22\) and \(h=5\) uses
\(q=71{,}008{,}211{,}968\). The packed quadratic fit uses \(q=549{,}789{,}384{,}705\).
At \(n=wq\), \(p=dq\), and \(M=4wdq\) the digit-sphere block itself
has mass \(M/4\). This adds a sufficient budget regime for the regular
witness. General finite full cleaning remains open.
[Weighted means and rows](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L1170)
· [Digit-sphere block](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L100)
· [Original-average witness](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L151).

For a positive integer \(r\), take \(h=r+2\). Choose the smallest
power-of-two alphabet size \(a\) with \(hd\le a^r\), so
\(a^r\le2^rhd\). Since \(h(a-1)^2+1\le ha^2\), the sphere has enough
points. The radix satisfies \(B\le(w-1)a\), giving a sufficient modulus
with \(q^r\le F=((w-1)^r\,2^rhd)^h\). The two tests
\(w^rF\le n^r\) and \(d^rF\le p^r\) therefore give the same four
original caps and retention on positive budgets with
\(M\ge8\max(n,p)\).

If \(M\le4Wp\), then \(w\le W\) and \(dn\le4Wp\). Set
\(C=(W-1)^r\,2^rh(4W)\). Multiplying the two fit inequalities
by the corresponding positive powers of \(n\) reduces both to the
sufficient condition \((4W)^r C^h p^h\le n^{2r+2}\). At fixed
\(W,r\) this allows \(p\) to grow as \(n^{2-2/(r+2)}\) up to the
explicit constant. At \(W=3,\ r=2,\ d=2^{20}\), take \(Q=2^{58}\)
and \(n=3Q,\ p=dQ,\ M=12dQ\). These counts meet the bounded-mean
inequality at equality and the packed quadratic fit condition fails.
The general higher-cutoff cleaning and the constant-factor
comparison to the unrestricted half maximum remain open.
[Alphabet and modulus](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L183)
· [Explicit power tests](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L238)
· [Bounded-mean budget condition](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L266).

A second comparison uses the packed block at a sixth-root width.
For a fixed positive ratio bound \(A\) between the positive budgets,
let \(M=H(n,p,k)\) in the literal last-arc half convention with
feasible exact counts and \(k\ge4\). There is a distinct nonempty
full witness excluding every bridge size, fitting both original
budgets and meeting the four caps at its own averages. Its mass
\(T\) satisfies \(T\le M\le C_A\max(n,p)^{2/15}T\). The constant
depends on the budget ratio alone. In the large case choose a width
\(w=\lfloor(\min(n,p)/4)^{1/6}\rfloor\), so a packed block of mass
at least \(w^7\) fits within half of either budget. The spare vertices
allow the same exact-count padding comparison. A singleton handles
the bounded cases. Combining the \(7/6\) lower power with the
\(13/10\) half-four upper power gives \(2/15\), improving the earlier
loss exponent at each \(k\ge7\). The unrestricted
constant-factor half-to-full comparison remains open.
[Sixth-root regular block](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L281)
· [All-size full witness at comparable budgets](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L331).

At cutoff three, the comparison with the literal half maximum also
holds throughout a two-sided power range. Let \(b=\min(n,p)\) and
\(a=\max(n,p)\) be positive, with feasible exact half counts.
For any fixed positive integer \(A\), assume \(b^5\le A a^4\) and
\(a^4\le A b^5\). At large dyadic field scales, a regular quadratic
family or its transpose fits within half of both budgets. Distinct short
rows on the unused labels certify the lower bound on the exact
half maximum. The half-three mass estimate then bounds that maximum
by a constant times the regular witness mass. A singleton covers
the bounded field scales. The witness fits both budgets, has mass
at most the half maximum, and satisfies all four caps at its own
averages. One explicit comparison factor is \(16(128A)^2(4\cdot128A)^2\).
[Cutoff three in the two-sided power range](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L657).

At large Hermitian field scales, the same argument uses both orientations
of the family with budgets \((q^7,q^8)\) and mass \(q^{10}\).
If \(b^8\le A a^7\) and \(a^7\le A b^8\), the cutoff-three
literal half maximum is at most \(16(1024A)^2(4\cdot1024A)^2\)
times the witness mass. The witness fits both budgets and meets
all four caps at its own averages.
[Cutoff three in the Hermitian power range](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L694).

A narrower Hermitian range also gives the starting-average caps.
For a field of order \(q\ge4\), take either budget pair
\((q^7,q^8)\) or its transpose and allow each budget to grow by
a factor up to \(9/8\). Independently restrict the layers and
slopes to \(q^2-1\) and \(q^3-1\) choices. The resulting
regular full-three family has mass \(W=(q^2-1)(q^3-1)q^5\).
At least \(q^5\) labels remain for exact-count padding in either
orientation. The literal half maximum lies in \([W,4W]\),
and the restricted full witness fits both budgets and satisfies
the four caps at the half maximum's starting averages.
[Independent Hermitian restrictions](OnlineReachabilityPreservers/HermitianThreeRows.lean#L566) · [Half mass bound](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L801) · [Starting-average witness](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L1095).

The starting-average comparison also holds when both budgets are at
least their field dimensions and \(8np\le11q^{15}\). This permits
either budget to grow by a factor up to \(11/8\) when the other is
at its field dimension. The same restricted family has mass \(W\),
and the exact literal half maximum remains in \([W,4W]\).
[Product bound on half mass](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L777) · [Starting-average witness in the product range](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L1009).

At cutoff three and field order \(q\ge8\), the Hermitian result allows
\(np\le2q^{15}\) when both budgets are at least their field dimensions. The
restricted witness still has mass at least one quarter of the
half maximum and meets all four starting-average caps.
[Hermitian mass bound for twice the base product](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L820) · [Hermitian starting-average witness](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L1033).

At cutoff three and field order \(q\ge34\), the same
Hermitian witness works up to \(np\le3q^{15}\) when both budgets
are at least their field dimensions. It satisfies all four
starting-average caps and retains at least one quarter of the half maximum.
[Hermitian mass bound for three times the base product](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L853) · [Hermitian starting-average witness](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L1063).

Keeping both orientations of each restricted Hermitian row doubles the
number of rows, the incidence mass and each vertex degree. The
comparisons still exclude full bridges through three. The cutoff-three
starting-average comparison now covers budgets at least
\((q^7,2q^8)\) or \((q^8,2q^7)\) with \(np\le4q^{15}\)
and field order \(q\ge8\). The doubled restricted witness fits
both budgets and retains at least one quarter of the literal half
maximum.
[Preservation under both orientations](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L64) · [Doubled Hermitian rows](OnlineReachabilityPreservers/HermitianThreeRows.lean#L586) · [Starting-average witness with doubled rows](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L1125).

For the Hermitian family, the grid step is \(q^5\). Adding the
reversals of selected groups gives the regular budgets
\((wq^5,dq^5)\) and mass \(wdq^5\). Both widths must be at least
40 and satisfy \(q^5\le4wd\). The field bounds are either
\(w\le q^2,d\le2q^3\) or \(w\le q^3,d\le2q^2\). Each original
budget can exceed its grid value by less than \(q^5\). The witness
satisfies the four starting-average caps and has at least one
quarter of the literal half maximum at cutoff three. For example,
\(q=128\) allows \(w=16{,}384\) and the odd degree \(d=524{,}289\),
with either budget one above its grid value.
[Hermitian group construction](OnlineReachabilityPreservers/HermitianThreeRows.lean#L418)
· [Choose the total Hermitian degree](OnlineReachabilityPreservers/FlexibleHermitianBudgetCells.lean#L41)
· [Literal cutoff-three witness for Hermitian budget cells](OnlineReachabilityPreservers/FlexibleHermitianBudgetCells.lean#L78).

Disjoint copies replace the step \(q^5\) by \(tq^5\) for any positive
copy count \(t\). The same width and field bounds apply. If
\(tq^5\le4wd\), the same cutoff-three comparison and four
starting-average caps hold throughout the copied budget cell,
with regular mass \(wdtq^5\).
For example, two copies over the field of order nine give length
81 and degree 365. The original budgets satisfy
\(9{,}565{,}938\le n<9{,}684{,}036\) and
\(43{,}105{,}770\le p<43{,}223{,}868\). Lean proves that none of
these budget pairs meets the single-field Hermitian guards
in either orientation.
[Disjoint copies of regular families](OnlineReachabilityPreservers/CopiedRegularBudgetCells.lean#L15)
· [Copied Hermitian witness](OnlineReachabilityPreservers/CopiedHermitianBudgetCells.lean#L16)
· [Entire two-copy cell over the field of order nine](OnlineReachabilityPreservers/CopiedHermitianBudgetCells.lean#L45)
· [That cell excludes every single-field Hermitian cell](OnlineReachabilityPreservers/CopiedHermitianBudgetCells.lean#L77).

The two disjoint families can also have different grid steps,
provided their row lengths and vertex degrees agree. Their disjoint
union has the sum of the steps and the same length and degree.
A Hermitian family over the field of order nine and a Wenger family
over the field of order 241 share length 81 and degree 362. Their
total step is \(9^5+241^2=117{,}130\), with regular mass
\(3{,}434{,}485{,}860\). The full witness meets all four starting
caps at cutoff three and has at least one quarter of the literal
half maximum throughout
\(9{,}487{,}530\le n<9{,}604{,}660\) and
\(42{,}401{,}060\le p<42{,}518{,}190\). This whole cell lies
outside the preceding Hermitian guards even when any positive
number of copies of a single Hermitian family is allowed.
[Disjoint union of regular families](OnlineReachabilityPreservers/DisjointUnionRegularity.lean#L90)
· [Comparison at a sum of two grid steps](OnlineReachabilityPreservers/CombinedRegularBudgetCells.lean#L15)
· [Hermitian and Wenger comparison](OnlineReachabilityPreservers/HermitianWengerBudgetCells.lean#L18)
· [Exclusion from every copied Hermitian cell](OnlineReachabilityPreservers/HermitianWengerBudgetCells.lean#L59).

For simple rows, taking both orientations gives full-three exclusion
exactly when the original incidence relation has unique pair
incidences and no incidence triangle. At every cutoff \(k\), original incidence
girth strictly greater than \(2k\) suffices. Applying this to the
regular high-girth family gives, at any finite cutoff, a full-free
family for each prescribed row length of at least two. It has twice as
many rows as vertices and vertex degree twice its row length.
[Exact cutoff-three condition](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L142) · [High-girth preservation](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L194) · [Regular family at any cutoff](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L692).

The girth condition is also necessary for simple original rows. A
shortest incidence cycle alternates distinct row labels and distinct
vertex labels. Use one oriented row for the river and the other
oriented rows for its detour. Consequently both orientations exclude
full bridges through \(k\) exactly when the original incidence graph
has girth strictly greater than \(2k\).
[Exact girth characterization](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L585).






The [weak uniformization argument](https://eccc.weizmann.ac.il/report/2005/095/)
of Alon, Newman, Shen, Tardos and Vereshchagin gives a
subsequence-based indexed output-average guarantee at arbitrary
cutoffs. Start with simple paths already excluding the chosen
half or full bridges through the cutoff, with positive incidence
mass \(M\). Refine a set of
incidences along its two projections. Each step thresholds fiber
sizes and retains at least half of the surviving incidences.
A pair of steps bounds the next exponent by
\(\lfloor a/2\rfloor+3\) when the current bound is \(a\). The extracted set keeps at least
\(M/[4(1+\lfloor\log_2 M\rfloor)^2]\), with each maximum fiber
size at most 64 times the mean over occupied fibers.

Peeling at one 256th of the two resulting width bounds costs at
most half of the extracted mass. The witness fits both original
budgets, preserves the given bridge exclusion at its cutoff, and
satisfies all four output-average bounds with factor 256. It keeps
at least \(M/[8(1+\lfloor\log_2 M\rfloor)^2]\) in the indexed
convention. For distinct nonempty input, cutoff at least two,
positive budgets and \(M\ge n\), the distinct witness keeps at
least \(M/[9216(1+\lfloor\log_2 M\rfloor)^2]\). A short surviving
row bounds the total mass in terms of the path budget and permits
a uniform full-free replacement. The general constant-retention
factor-four conclusion stays open in the remaining cases.
[Projection refinement](OnlineReachabilityPreservers/UniformSubfamilyCleaning.lean#L164)
· [Indexed witness](OnlineReachabilityPreservers/UniformSubfamilyCleaning.lean#L260)
· [Distinct nonempty witness](OnlineReachabilityPreservers/UniformSubfamilyCleaning.lean#L420).

For one incidence rectangle, maximize \(M^2/(ab)\), where \(M\) is
mass and \(a,b\) are the two support sizes. The maximum has at least
the initial normalized density. A subrectangle occupying a fraction
\(x\) of one side and all of the other has mass \(U\) with
\(U^2\le M^2x\). This bounds the excess above twice the mean by
\(M/8\) on each side. Clip at the ceiling of each threshold, then
intersect the two results to keep at least \(3M/4\).

On the clipped incidences maximize \(K^{15}/(cd)^4\), where \(K\)
is retained mass and \(c,d\) are the final support sizes. Deleting
a fiber smaller than four fifteenths of the current corresponding
mean would strictly improve that score. If \(z=cd/(ab)\) and
\(u=K/M\), the two maximum comparisons give \(u^2\le z\) and
\((3/4)^{15}z^4\le u^{15}\). Hence \(u\ge67/125\). When the
two means before clipping are at least 100, this retention also
pays for rounding up the clipping thresholds. The four resulting
bounds use the output means with factor \(15/4\). The retention
fraction is relative to the selected first rectangle.
[Maximum and clipping](OnlineReachabilityPreservers/DensityRectangleCleaning.lean#L226)
· [Relative caps in one rectangle](OnlineReachabilityPreservers/DensityRectangleCleaning.lean#L436).

The incidence extraction can also combine disjoint rectangles. Start
with mass \(T>0\), both means at least 25,600, and both upper caps at
64 times the corresponding mean. While the residual has at least half
the starting mass, its density maximum has a product of means at least
one quarter of the starting product. The upper caps on its fibers
give each selected mean at least \(1/256\) of the corresponding
starting mean. The factor-\(15/4\) witness therefore applies and has
both final means at least \(1/512\) of the starting values.
Removing the selected coordinates on both sides costs at most
65,536 times the kept mass and strictly reduces the residual.

The resulting disjoint pieces retain at least \(T/131072\) in total.
Their relative means each lie in an interval of ratio at most
32,768. Place them into 256 bins of ratio \(16/15\) on each side.
The largest pair of bins keeps at least a \(2^{-16}\) fraction
of the piece mass. Because supports on both sides are disjoint,
the pooled mean is a weighted average of the piece means and each
fiber retains its size. The factor \(15/4\) grows to at most four.
Applied after the two-projection refinement, this yields a
factor-four incidence subset of mass at least
\(M/[2^{35}(1+\lfloor\log_2 M\rfloor)^2]\), or
\(M\le102400(1+\lfloor\log_2 M\rfloor)^2\) times the size of
one occupied input support.
[Residual rectangle](OnlineReachabilityPreservers/DensityRectanglePacking.lean#L37)
· [Removal cost](OnlineReachabilityPreservers/DensityRectanglePacking.lean#L122)
· [Disjoint extraction](OnlineReachabilityPreservers/DensityRectanglePacking.lean#L192)
· [Pooling](OnlineReachabilityPreservers/DensityRectanglePacking.lean#L360)
· [Incidence alternatives](OnlineReachabilityPreservers/DensityRectanglePacking.lean#L518).

An incidence set with factor-four bounds transfers to its exact occupied
path and vertex supports, with its mass and original cutoff preserved.
For any target mass \(M\), suppose the incidence region has mass in
\([M/C,M]\), both means are at least 25,600, and every row and vertex
fiber is at most 64 times its corresponding mean. One extracted block
has both means at least \(1/(512C)\) of the target averages \(M/p\)
and \(M/n\) on the original budgets. Its factor-\(15/4\) bounds imply
the factor-four bounds. Disjoint copies give a replacement of mass at
least \(M/(1024C)\) within the original budgets and cutoff. When \(M\)
is the input mass, two-projection refinement gives this dense case with
\(C=4(1+\lfloor\log_2 M\rfloor)^2\). In the two low-mean cases,
repeated singletons or one spanning path give an indexed witness with
retention \(M/[102400(1+\lfloor\log_2 M\rfloor)^2]\). This is the
guarantee for all positive input masses, at the witness's averages.
For distinct nonempty input and cutoff at least two, the transfer
costs a further factor of 18. A single path retains all mass when
\(M<n\). The bounds apply to the indexed and feasible distinct
maxima in their own exclusion modes. General constant-fraction retention
at either set of averages and Lemma 39's printed comparison with the
half-bridge maximum remain open.
[Exact occupied supports](OnlineReachabilityPreservers/DensityRectanglePathCleaning.lean#L13)
· [Copies from one weakly capped region](OnlineReachabilityPreservers/DensityRectanglePathCleaning.lean#L220)
· [Indexed witness](OnlineReachabilityPreservers/DensityRectanglePathCleaning.lean#L239)
· [Distinct witness](OnlineReachabilityPreservers/DensityRectanglePathCleaning.lean#L329).

Disjoint copies give a sufficient condition for constant-fraction
retention at the output averages in either exclusion mode. If one
factor-four block fits both budgets and has mass \(0<K\le M\), with
degrees and lengths averaging at least \(1/C\) of the target averages
\(M/n\) and \(M/p\), the copy count is
\(\min(\lfloor n/n_0\rfloor,\lfloor p/p_0\rfloor,\lfloor M/K\rfloor)\).
This gives mass in \([M/(2C),M]\) with both budgets and all four
output-average bounds. In a finite collection of factor-four blocks
admissible at the same cutoff and in the same mode, with summed support
sizes within both budgets and total mass in \([M/C,M]\), some block
has both means at least \(1/(4C)\) of the target means.
The resulting retention is \(M/(8C)\). The construction preserves the
specified cutoff and keeps originally distinct nonempty paths distinct
and nonempty. Existence of such a collection in general remains open.
[Copy preservation](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L84)
· [Single-block witness](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L135)
· [Selection by support sums](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L164)
· [Criterion for a collection of blocks](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L207).

For a simple admissible block of mass \(0<K\le M\) within both
budgets, suppose that all four bounds already hold at the original
averages. Summing the lower bounds gives block means at least one
quarter of the original means. Repeating this one block using the
same copy count retains mass in \([M/8,M]\). Degrees and path lengths
on each copy satisfy the same original-average bounds. The construction
also preserves distinct nonempty paths and output-average bounds when
the block has those properties. At an indexed maximum, padding one
copy to the original budgets proves \(K\le M\) by maximality. The
existence of a positive block satisfying the original bounds remains
open at the general cutoffs in Lemmas 23 and 39.
[Preserve both sets of caps](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L11)
· [Copy count](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L98)
· [Original-average repetition](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L243)
· [Reduction at an indexed maximum](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L286).

For positive reference budgets \(n,p\le M\), let a simple admissible
family of mass at most \(M\) satisfy the two original upper caps. Its
ambient label sets may have arbitrary finite size. The selected
rectangle with vertices \(A\), rows \(B\) and mass \(K\) fits both budgets.
Charge \(\lfloor(M-1)/(4n)\rfloor\) per vertex and
\(\lfloor(M-1)/(4p)\rfloor\) per row. If \(K\) exceeds the total,
integer peeling leaves a positive block satisfying all four original
caps. Repeating the block gives mass in \([M/8,M]\) with both budgets
and the original mode and cutoff. The real-valued margin
\(K>M|A|/(4n)+M|B|/(4p)\) implies the rounded test. If \(M>4p\),
the lower length bound forces each output path to have at least two
vertices. At cutoff two or higher, half-bridge exclusion makes those
paths distinct. Existence of a suitable rectangle in general remains open.

An indexed simple input of mass \(M\ge\max(n,p)\) can also be clipped
to the two original upper caps by deleting incidences. First truncate
each row to length \(\lfloor4M/p\rfloor\). Then cut each remaining degree
to \(\lfloor4M/n\rfloor\). If the sum of these two losses and the rounded
peeling charge on all \(n\) vertices and \(p\) rows is strictly below
\(M\), the resulting witness again retains at least \(M/8\) at the
original averages. The degree loss is counted after length truncation.
At cutoff at least three in either mode, let \(L=\lfloor4M/p\rfloor\),
\(D=\lfloor4M/n\rfloor\), \(G=4D-2\), and
\(U=\min(M,\lfloor 2(n^2-n)/(4L-2)\rfloor)\). Write \(c\) for
the rounded charge. The budget-only sufficient test is
\((G-2)U+(p^2-p)+2M+Gc<GM\). The half-two pair count bounds the
length loss \(T\) by \(U\). The half-three count bounds the scaled
degree loss by \(p^2-p+2(M-T)\), since it applies to the shortened
rows. Thus the coefficient of \(T\) in the combined bound is \(G-2\).
[Real-valued margin](OnlineReachabilityPreservers/FrozenCappedRectanglePositiveMargin.lean#L67)
· [Rounded margin](OnlineReachabilityPreservers/FrozenCappedRectanglePositiveMargin.lean#L16)
· [Distinct output above mean length four](OnlineReachabilityPreservers/FrozenCappedRectanglePositiveMargin.lean#L85)
· [Exact clipping loss](OnlineReachabilityPreservers/FrozenCappedRectanglePositiveMargin.lean#L138)
· [Budget-only clipping test](OnlineReachabilityPreservers/FrozenCappedRectanglePositiveMargin.lean#L186).

The logarithmic-square loss of the factor-256 indexed witness has the
correct order for fixed-factor subsequence deletion on full-bridge-free
systems. For a positive number
\(t\) of levels, take a disjoint union of regular profiles indexed by
\(0\le i,j<t\). Profile \((i,j)\) has row length \(2^{i+1}\) and
vertex degree \(2^j\). Copies of the two-moment construction make every
profile have equal mass \(P=2^{2t}q^2\), with a common prime
\(2^{3t}<q\le2^{3t+1}\). A nonzero surviving profile forces the two
common scales to be at most \(c\) times its respective original widths.
The original row and vertex counts separately bound its surviving mass
using the two upper caps. The smallest surviving index in each coordinate
then gives two geometric upper bounds whose minimum sums to at most
\(16Pc^2\). The input has mass \(M=t^2P\) and
\(1+\lfloor\log_2 M\rfloor\le13t\). The theorem gives distinct nonempty
simple rows, full exclusion at every size, and both input budgets at
most \(M\). Every subsequence selection with factor-\(c\) caps has mass
at most \(2704c^2 M/(1+\lfloor\log_2 M\rfloor)^2\). The scales may
be the output means, the input means, or any other common scales.
The deletion keeps the original row and vertex identities, up to relabeling.
For this same family, choose the smallest width \(2^{i+1}\) and degree
\(2^j\) that reach the respective input averages. Each is at most twice
its input average. Repeat the corresponding regular block
\(t^2 2^{2t-(i+1+j)}\) times on disjoint labels. The replacement has
exactly mass \(M\), fits both original budgets, excludes every full bridge,
and meets all four factor-four caps at the input and output averages.
The general constant-retention existence claims remain open.
[Geometric profile bound](OnlineReachabilityPreservers/FullBridgeSublistObstruction.lean#L74)
· [Full-free lower instance](OnlineReachabilityPreservers/FullBridgeSublistObstruction.lean#L680)
· [Equal-mass replacement](OnlineReachabilityPreservers/FullBridgeSublistObstruction.lean#L421).



At full cutoff six, opposite-intersection pruning followed by restricting
to a quarter of each support permits the contiguous construction on an
unrestricted maximizing family of indexed simple paths. If the quarter
support is too sparse, a single row or a family of singletons supplies
the required mass at this constant. The resulting witness keeps both
budgets and at least one 392nd of the maximum. Its four caps are measured
against its own averages.
[Output-average theorem](OnlineReachabilityPreservers/LocalAverageCleaning.lean).

At half cutoff five, opposite-intersection pruning also gives unique
pairwise intersections. The half-five projection lemmas preserve the
condition under both splits of that family. Restricting to a quarter of
each support leaves room for the copies. The output has both original
budgets, at least \(M/392\) of the unrestricted indexed maximum, and all
four factor-four caps relative to its own averages. This uses the
averages in the statement of the cited cleaning lemma. The weighted packing proof below gives all four original caps at half cutoff five.
[Half-five output-average cleaning](OnlineReachabilityPreservers/HalfFiveAverageCleaning.lean)
· [Cited Bridge Girth cleaning statement](https://arxiv.org/pdf/2212.11944v4#page=15).

The last-incidence credit gives the original-average caps at half
cutoff five when the simple nonempty input has mean length at most
sixteen. Opposite pruning retains \(K\ge(M+p)/2\). For \(M\le12p\),
the earlier mass bound pays for peeling. For \(12p<M\le16p\), peeling
a row below its original lower length cap costs at most three incidences.
Together with the pruning credit and the two trimming bounds, that
integer charge pays for retention \(M/288\). Both budgets and all four
original-average caps hold when the two starting budgets are positive
and \(M\ge n\). The distinct nonempty result uses the same retention.
The budget calculation works at any half cutoff of at least three
whose opposite-pruned factor-four splits are admissible.
[Charge bound](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L100)
· [General admissible-split witness](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L128)
· [Indexed half-five witness](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L151)
· [Distinct nonempty half-five witness](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L164).

The charge separates the actual number of nonempty starting rows
\(s\) from the full original row budget \(p\). Let
\(t=\lfloor(M-1)/(4p)\rfloor\). If \(M\le12s\), the pruning credit is
sufficient. If \(12s\le M\), the charge is sufficient when
\(12\max(0,2pt-s)\le5M\). The credit uses \(s\), and the original
lower length cap uses \(p\). For simple indexed half-five input, positive
budgets and \(M\) at least both, this gives both original budgets, all
four original caps, and retention \(M/288\). When all rows are nonempty,
the criterion holds for mean length at most sixteen and from seventeen
through twenty. Distinct nonempty input and output use the same factor.
[Integer charge](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L12)
· [Credit proof](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L18)
· [Indexed original-average witness](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L181)
· [Distinct witness at mean seventeen through twenty](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L195).

For opposite-pruned mass \(K\), the crop score \(K-4K^2/(31M)\)
suffices for one eighth retention when it strictly exceeds the integer
lower-cap charges and the width splits preserve the cutoff. Use the
existing crop theorem to obtain a positive block, then repeat it on
disjoint labels within the budgets. At half cutoff five for nonempty
simple input, pruning retains at least \((M+p)/2\). For \(a=\lfloor(M-1)/(4p)\rfloor\), the quadratic test
is \(124aMp+4p^2<27M^2+54Mp\). It bounds the vertex peeling charge
by \(M/4\) and uses the exact row charge \(ap\). With \(M>5p\),
\(620ap\le135M+266p\) implies the quadratic test. That inequality
holds throughout the mean-length intervals \([82/5,20]\) and
\([21,24]\). The weighted packing theorem below handles general half-five cleaning.
[Positive crop margin](OnlineReachabilityPreservers/HalfFivePositiveCrop.lean#L13)
· [Half-five quadratic test](OnlineReachabilityPreservers/HalfFivePositiveCrop.lean#L73)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFivePositiveCrop.lean#L125).

Let \(d(v)\) be the original degree, \(s(v)\) the number of pruned
paths starting at \(v\), and \(k(v)\) the retained degree. The half-three
pruning bound \(d(v)+s(v)\le 2k(v)\) can be rounded at every vertex.
Thus \(2K\ge T=M+b+o\), with \(b\) the number of nonempty input rows
and \(o\) the number of vertices for which \(d(v)+s(v)\) is odd.
The sum \(b+o\) also bounds the number of odd original degrees. At
half cutoff five, \(3M\le40(b+o)\) gives \(K\ge43M/80\). The crop
score at that ratio pays both lower charges. With exact total
lower-cap charge \(C\), the inequality \(4T^2+124MC<62MT\)
also suffices. Both tests retain at least \(M/8\) within both original
budgets and at all four original caps. The odd-degree test also gives
distinct nonempty output from distinct nonempty input.
[Pruning with vertex parity](OnlineReachabilityPreservers/HalfFivePruningParity.lean#L38)
· [Original odd degrees](OnlineReachabilityPreservers/HalfFivePruningParity.lean#L63)
· [Exact half-five charge test](OnlineReachabilityPreservers/HalfFivePruningParity.lean#L173)
· [Distinct nonempty odd-degree witness](OnlineReachabilityPreservers/HalfFivePruningParity.lean#L189).

At half cutoffs of at least three, the pruning injection works inside
any group of rows closed under later reverse-partner edges at the
chosen vertex. Follow the unique later partner until reaching a
terminal row and group by that label.
If the original degree plus pruned start count in a group is odd,
rounding the local inequality adds one to the doubled retained-mass
bound. The sum over groups at a vertex is at least the parity of the
whole count. Sum over all vertices to define \(o_*\) and use
\(T=M+b+o_*\) in the same charge test \(4T^2+124MC<62MT\).
Here \(b\) counts nonempty original rows and equals \(p\) for distinct
nonempty input. With positive budgets and \(M\ge n,p\), the test
gives the same \(M/8\) guarantee at half cutoff five.
[Pruning within partner groups](OnlineReachabilityPreservers/OppositePruningComponents.lean#L156)
· [Comparison with vertex rounding](OnlineReachabilityPreservers/OppositePruningComponents.lean#L192)
· [Indexed charge test](OnlineReachabilityPreservers/OppositePruningComponents.lean#L227)
· [Distinct nonempty charge test](OnlineReachabilityPreservers/OppositePruningComponents.lean#L244).

For simple input at half cutoffs of at least three, each omitted
incidence at a vertex pairs with a different retained incidence. These pairs form a matching
of reverse-partner comparisons, with pruned path starts excluded.
A minimum vertex cover and a maximum matching have equal sizes because
comparisons go from earlier rows to their unique later partners.
For supplied covers of total size \(B\), the pruned mass satisfies
\(K+B\ge M\). At half cutoff five, use \(T=2\max(0,M-B)\) in the strict
integer charge test \(4T^2+124MC<62MT\). Simple input with positive
budgets at most \(M\) then gives a witness retaining at least \(M/8\),
with both original budgets and all four original caps. Distinct
nonempty input gives distinct nonempty output.
[Matching for omitted incidences](OnlineReachabilityPreservers/OppositePruningMatching.lean#L25)
· [Cover and matching equality](OnlineReachabilityPreservers/OppositePruningMatching.lean#L79)
· [Mass bound from covers](OnlineReachabilityPreservers/OppositePruningMatching.lean#L89)
· [Indexed cover test](OnlineReachabilityPreservers/OppositePruningMatching.lean#L117)
· [Distinct nonempty cover test](OnlineReachabilityPreservers/OppositePruningMatching.lean#L137).

Output-average cleaning at half cutoff five also works for the feasible
literal maximum over distinct nonempty paths. If every row of the indexed
witness has length at least two, half-two exclusion already makes the rows
distinct. Otherwise the lower output-length cap gives output mass at most
four times the output row count, so \(M\le1568p\). One spanning path or a
one-way complete bipartite block of length-two paths supplies a distinct
witness with uniform degrees and lengths within both budgets. This retains
at least \(M/7056\) with all four caps relative to its own averages. The
same transfer applies at cutoff four in either mode and full cutoff six.
[Output-average caps for literal path sets](OnlineReachabilityPreservers/OutputAverageDistinctCleaning.lean).

The output-average witnesses cover every half cutoff through five and
every full cutoff through six. At cutoffs up to three, both splits
preserve exclusion on the selected rectangle with arbitrary intersections.
At full cutoff five, opposite pruning gives unique intersections, the
degree split preserves full exclusion, and the row split lifts all
possible bridge sizes through five. At the unrestricted indexed maxima
the mass bound is \(M/392\). At feasible literal maxima for cutoff at
least two, the transfer to distinct nonempty paths gives \(M/7056\).
[Output-average cleaning across the small cutoffs](OnlineReachabilityPreservers/OutputAverageShortCleaning.lean).

Take simple input excluding full bridges through a cutoff of at least
three, with mass at least both positive budgets. If every precedence
component excludes full bridges at every size, dense-case elimination loses at
most two incidences per original vertex and gives one common order. After
relabeling by that order, the degree copies stay increasing and the
contiguous path pieces are convex. Full bridge exclusion survives both
splits, so the quarter-support proof gives the four output-average caps.
Sparse input uses a single spanning path or singleton paths. The result
keeps at least \(M/523\) within both original budgets. A full cutoff that
covers the smaller original budget rules out every bridge and gives this
conclusion at the unrestricted indexed maximum.
[Full exclusion with output-average caps](OnlineReachabilityPreservers/IncreasingFullAverageCleaning.lean).

The transfer to literal rows works for any indexed retention factor
\(C\). A short row in the indexed witness gives \(M\le4Cp\). The same
uniform alternatives then give a literal witness of mass at least
\(M/(18C)\). Applying this with \(C=523\) gives \(M/9414\) for the simple
distinct nonempty input in the full precedence-component case. At a
cutoff covering the smaller budget, the feasible literal maximum has
a distinct nonempty witness excluding full bridges at every size. The
four caps use the witness's own averages, and both budgets hold.
[The literal transfer and all-size full witness](OnlineReachabilityPreservers/OutputAverageDistinctCleaning.lean).

There is also an unconditional range below the all-size cutoff. Restrict
the smaller support to at most \(k\) labels, retaining the heaviest vertices
by incidence degree or the heaviest rows by length. If \(a\min(n,p)\le bk\)
and \(0\le a\le b\), the surviving mass \(K\) satisfies \(aM\le bK\).
Any bridge in the restricted rows would use at most \(k\) distinct labels
of the chosen kind, and so would already be excluded by the input. For
positive budgets, \(M\ge\max(n,p)\), \(k\ge2\) and \(28k\ge27\min(n,p)\),
delete at most \(M/28\) this way and apply the original-average cleaning
proof. It gives \(M/128\) with both original
budgets and all four original caps at the same cutoff. For the witness's
own averages, any positive integer \(C\) with \(Ck\ge\min(n,p)\) suffices.
In the high-mass case the restriction keeps enough to apply all-size
cleaning, while a uniform witness handles the low-mass case. The indexed
witness excludes every full bridge and retains \(M/(523C)\). For a feasible
literal input at \(k\ge2\), the distinct nonempty witness keeps the input
mass within factor \(9414C\) and also excludes every full bridge. The
transfer uses the input's endpoint-pair bound \(p\le n^2\) and applies
the indexed witness at a cutoff covering its whole row budget. Both
guarantees start at the maximum under their respective full-bridge
convention.
[Restriction and mass](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L86)
· [Indexed original-average bound](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L145)
· [Literal original-average bound](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L159)
· [Output-average indexed bound](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L239)
· [Literal all-size output-average bound](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L306).

At arbitrary full cutoffs, there is also an output-average witness with
logarithmic loss and the same cutoff. Partition nonempty rows by dyadic
length and by whether they are in the lower or upper part of their
length interval. Some group keeps at least one part in
\(2(1+\lfloor\log_2 n\rfloor)\) of the original mass. Its common upper
length \(L\) is at most three halves of each length in that group. If
its mass \(K\) is at least \(4n\), split only vertices at width
\(D=\lceil K/n\rceil\). Full exclusion survives this operation at every
cutoff. Keeping the filled copies before the remainders loses at most
\(K/4\) when trimming to \(n\) vertices. Peeling at \(D/4\) and \(L/4\)
costs at most \(5K/16\) and \(3K/8\), leaving \(K/16\). The degree and
length intervals imply all four caps at the resulting averages.
When \(K<4n\), a spanning row suffices. This gives the factor
\(32(1+\lfloor\log_2 n\rfloor)\) at the indexed full maximum, and
\(576(1+\lfloor\log_2 n\rfloor)\) at the feasible literal maximum at
\(k\ge2\). The literal transfer preserves nonempty distinct rows.
[Dense length group](OnlineReachabilityPreservers/FullLengthBucketCleaning.lean#L15)
· [Indexed maximum](OnlineReachabilityPreservers/FullLengthBucketCleaning.lean#L237)
· [Literal maximum](OnlineReachabilityPreservers/FullLengthBucketCleaning.lean#L270).

A length-capped restriction also gives original-average cleaning for
simple paths excluding full bridges through \(k\). With positive budgets
and \(M\ge\max(n,p)\), retain subrows
on a set of \(b\) original row labels, each with length at most
\(\lfloor4M/p\rfloor\), and write \(K\) for their mass. Split vertices at
the original width. The filled-copy trim loses at most \(K^2/(12M)\),
and the lower caps charge at most \(M/4+(M/(4p))b\). A remaining margin
of at least \(M/r\) for a positive integer \(r\) certifies all four
original caps, both budgets and
exclusion at the same cutoff. In particular, truncate every row at its
upper cap. If \(K\ge3M/5\) then \(r=16\) suffices, and if
\(K\ge8M/15\) then \(r=128\) suffices. The literal transfer has the same
bounds for feasible distinct nonempty input at \(k\ge2\).
[Length-capped restriction](OnlineReachabilityPreservers/FrozenFullLengthCapped.lean#L14)
· [Indexed truncation](OnlineReachabilityPreservers/FrozenFullLengthCapped.lean#L84)
· [Literal truncation](OnlineReachabilityPreservers/FrozenFullLengthCapped.lean#L135).

Without average caps, the same restriction compares two indexed full
maxima at the same positive budgets. Write \(q=\min(n,p)\), with
\(\beta_k\) the maximum through cutoff \(k\) and \(\beta_\infty\) the
maximum excluding every full bridge. Then
\(\min(k,q)\beta_k\le q\beta_\infty\le q\beta_k\).
[Indexed extremal comparison](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L327).

The original-average range can be extended to \(6k\ge5\min(n,p)\).
For positive budgets, \(k\ge2\) and \(M\ge\max(n,p)\), use the existing
low-mass or small-budget witnesses when applicable. In the other case,
keep the heaviest \(\lceil5\min(n,p)/6\rceil\) labels of the smaller
support. This keeps at least \(5M/6\) and brings that support to at most
seventeen twentieths of its original size. Every surviving bridge would
be inside the original cutoff. The common-order deletion costs at most
two incidences per vertex, leaving mass \(K\ge7M/12\). The original
widths still use \(M,n,p\). The reduced support allows a larger fraction
of the width pieces to survive the trim. The resulting witness keeps
\(M/256\) with the same cutoff, both original budgets and all four
original-average caps. It applies at the indexed and feasible literal
full maxima.
[Original-average cleaning](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L241)
· [Indexed maximum](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L289)
· [Feasible literal maximum](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L303).

The original-average guarantee reaches \(4k\ge3\min(n,p)\) with the
same \(M/256\) retention. In the larger high-mass case, selecting the
heaviest \(\lceil3\min(n,p)/4\rceil\) labels saves one support and leaves
at least \(M/2\) after the common-order deletion. When its mass
\(K\) is at least \(7M/12\), the smaller-support ratio argument applies.
For \(M/2\le K\le7M/12\), the smaller side fits after splitting at the
original widths. Trim the other side. Its width blocks give deletion
cost at most \(7K/186\), and the actual support sizes give peeling cost
at most \(11M/25+2K/31\). The same budgets, original caps and input
cutoff hold for both indexed and feasible literal input.
[One-side trim](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L383)
· [Original-average witness](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L483)
· [Indexed maximum](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L561)
· [Feasible literal maximum](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L575).

For simple input excluding full bridges through \(k\) with positive
budgets, charge the deletion before splitting to the actual vertex support.
Write \(q=\min(n,p)\), select the heaviest \(s\le k\) labels on that
smaller side, and put \(t=s/q\) and \(v=s\) if \(n\le p\), \(v=n\)
otherwise. The common-order deletion leaves at least \(tM-2v\).
With \(M\ge8\max(n,p)\), \(t\le19/25\) and \(r\ge256\), the inequality
\(M/r+(1+t)M/4\le(167/186)(tM-2v)\) pays for the trim and peeling. It gives
an all-size full witness of mass at least \(M/r\) under both budgets and
all four original-average caps. The minimum path cap forces distinct
nonempty output even from simple indexed input. Including the small-budget
and low-mass cases, for \(k\ge2\) and \(M\ge\max(n,p)\), the original
cutoff and caps hold at retention \(M/512\) when \(n\le p\) and \(5k\ge3n\),
or when \(M\ge256n\) and \(5k\ge2\min(n,p)\). This applies to indexed
and feasible literal input. In the literal case, nonempty rows give
\(M\ge p\).
[Explicit margin](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L597)
· [All-size literal witness](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L680)
· [Indexed cutoff and density conditions](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L702)
· [Literal cutoff and density conditions](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L773).

The original-average conclusion at full cutoff six has a separate
proof. A reverse comparison within one width piece gives a conflict
when its opposite interval crosses two pieces. The conflict is at
the later endpoint of the split interval. Full exclusion
through three allows at most one incoming and one outgoing conflict
per incidence. After selecting an independent set, the retained pieces
satisfy the hypothesis of the contiguous full-six lift. In the mixed
case, a heavy incidence with an outgoing conflict to a light piece
either has no predecessor or has a heavy predecessor. Include the
former and delete their light targets. For the latter, include the
predecessors and remove their neighbors from the remaining heavy candidates. Selecting the heaviest light
pieces within the remaining path budget then retains at least \(13M/25\)
before vertex trimming and peeling. The other mass cases use the
same inequalities as for half cutoff four. The cleaned full-six witness
keeps at least \(M/5000\), both original budgets, and all four original caps.
[Opposite-cut conflicts](OnlineReachabilityPreservers/FrozenFullSixConflicts.lean)
· [Incidence selection](OnlineReachabilityPreservers/FrozenFullSixRepair.lean)
· [Full-six cleaning](OnlineReachabilityPreservers/FrozenFullSixCleaning.lean).

For half cutoff five, a forbidden five-bridge in the vertex-split family
projects its third and fifth corners to the same original vertex. The river
arrives before the second arc. With unique intersections,
the last two arcs cannot use that same pair of original vertices in opposite
directions. Uniqueness also rules out a repeated parent among the roles of
a bridge of size at most five after a path split. This gives a witness of mass at least \(M/16\) with both
budgets and all four original-average caps.
[Projection and cleaning with unique intersections](OnlineReachabilityPreservers/HalfFiveProjection.lean).

With repeated intersections, consecutive degree blocks order the two
copies of the shared corner. In a proposed half-five bridge the river's
copy precedes the second arc's copy. The third arc is a later reverse
partner of the fourth at this corner. The two incidences have different
colors, and the original degree at the corner exceeds the width. Keeping
one color on the overfull vertices prevents the new bridge. Bounding
degree excess and trimming the light copies gives an \(M/5000\) witness
after clipping at most \(7M/50\) incidences to the length cap.
[Degree repair](OnlineReachabilityPreservers/HalfFiveDegreeRepair.lean)
· [Length excess and vertex budget](OnlineReachabilityPreservers/HalfFiveCleaning.lean).

The unique-intersection lift through half cutoff five also applies to the
subfamilies obtained by pruning opposite intersections. The overlong
subfamily contains few rows, which reduces the path peeling charge.
It gives \(M/216\) when its original mass is at least \(2M/3\), and
\(M/2000\) when its mass is at least \(7M/12\) and its total excess at
the original length cap is at least \(7M/15\).
[Overlong path criteria](OnlineReachabilityPreservers/FrozenOverlongPaths.lean#L274).
If pruning all paths keeps at least \(13M/24\), the two-support trimming
bound gives \(M/288\). A nonempty row contributes a surviving last vertex,
and each removed incidence charges a distinct opposite link. These facts
give the same bound with at least \(M/12\) nonempty rows or at most
\(11M/24\) opposite links.
[Pruned family criteria](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L650).

An opposite comparison can cross a length cut in either the earlier or
the later parent, with the reverse comparison wholly inside a piece of
the other parent. At the shared corner the two participating piece
incidences have different reverse-partner colors. Deleting one color
covers these comparisons, and the disjoint-piece lift preserves half
exclusion through size five. Let \(E\) count distinct participating
piece incidences and \(U\) be the total degree excess above
\(\lfloor4M/n\rfloor\). Trimming the path pieces to the original budget
loses at most \(2M/31\) in the dense case, and deleting the smaller color
loses at most \(E/2\). During these path operations, no vertex gains
degree because pieces from one parent are disjoint.
When \(20E\le3M\), the degree repair finishes the cleaning. When
\(100U+50E\le43M\), clipping degrees suffices. Each branch retains
\(M/5000\) with both budgets and all four original caps. A mass guarantee
for the path repair outside these and the other checked conditions remains open.
[Crossed opposite comparisons](OnlineReachabilityPreservers/HalfFivePathRepair.lean)
· [Path budget and joint clipping criterion](OnlineReachabilityPreservers/HalfFivePathCleaning.lean).

The two repairs can use the same original reverse-partner colors. Mark
the union of the crossed path-cut incidences and all incidences at vertices
above the original degree width. Delete one color from that union. The
remaining pieces preserve half-five exclusion. If a vertex still has
degree above the width, its pieces all use the retained color at that
vertex. The degree split then preserves exclusion through five. With
union size at most \(4M/5\), one color keeps at least \(3M/5\)
before the exact row and vertex trims. Peeling gives \(M/5000\) within
both original budgets and all four original caps.
[Shared deletion and both trims](OnlineReachabilityPreservers/HalfFiveSharedWidthCleaning.lean).

The shared deletion works up to a union size of \(22M/25\) when the row
support is selected by its combined retained weight. Each incidence
outside the union contributes two and each inside contributes one. The
total weight is \(W=2M-A\), where \(A\) is the union size. A full row
piece has weight at least the original length width \(L\). Keep the
full pieces and the highest-weight remainders, so the omitted weight
\(Y\) satisfies \(4LpY\le W^2\). One color on the retained pieces
then has at least \(83M/160\) incidences. Choosing the row support before
the degree split preserves the same color repair and makes the vertex
trim depend on the retained mass. The result keeps \(M/5000\) and all
four original-average caps within both original budgets.
[Weighted row selection](OnlineReachabilityPreservers/HalfFiveWeightedWidthCleaning.lean).

When vertices above the original degree width carry at least 71 percent
of the mass, the actual copy count gives another half-five witness. Choose
the deletion color with fewer incidences at those vertices in the retained
row pieces and delete it throughout the shared marked union. The degree
split preserves each retained incidence and its row.
If those vertices had original mass \(S\), retained mass \(K\) in those
pieces, and the omitted row pieces had original mass \(Y\), then
\(S\le2K+Y\). With degree width \(D=\lfloor4M/n\rfloor\), the number \(Q\)
of allocated copies over those vertices satisfies \(DQ\le S+K+Y\).
The actual copy count and the row budget leave at least \(M/5000\) after
peeling, with both budgets and all four original-average caps.
[Cleaning by the overfull vertex mass](OnlineReachabilityPreservers/HalfFiveHeavyWidthCleaning.lean).

An alternative restricts to a vertex and row rectangle of mass \(S\).
Opposite pruning keeps at least \(S/2\) while imposing unique intersections.
If the retained mass is \(K\), the two original-width splits use at most
\(|A|+K/D\) vertex copies and \(|B|+K/L\) row pieces. In the dense case
the width-budget products are at least \(31M/8\). The resulting peeling
charges use the actual support prices \(D|A|\) and \(L|B|\). For the sets
that exceed their upper caps, the sum of these prices is at most \(M+S\),
by counting the union of their incidences and then adding their intersection.
An intersection of mass at least \(57M/320\) leaves at least \(M/640\)
within both budgets and all four starting-average caps.
[Rectangle cleaning](OnlineReachabilityPreservers/HalfFiveDenseRectangle.lean#L42)
· [Intersection criterion](OnlineReachabilityPreservers/HalfFiveDenseRectangle.lean#L213).

The lower coefficients can trade off over all simple half-five inputs
of mass at least both positive budgets. Above \(8\max(n,p)\), opposite pruning and the width
splits leave mass \(K\ge M/2\) before fitting both budgets. The two quadratic
loss bounds give a total crop loss at most \(4K^2/(31M)\). The resulting
rectangle retains at least \(29M/62\). Peeling at \(aM/n\) and \(bM/p\)
costs at most \((a+b)M\). If \(a,b\in[0,1/4]\) and \(a+b\le7/15\), the
remaining mass is at least \(M/930\). The original factor-four upper caps
and both budgets hold. In the dense literal case, raising the length
coefficient to at least \(1/8\) leaves room in the sum bound and forces
length at least two. Half-two exclusion then ensures distinct rows. The
low-mass case uses the full witnesses with the four original caps.
[Indexed minimum coefficients](OnlineReachabilityPreservers/HalfFiveStartingLowerCaps.lean#L30)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFiveStartingLowerCaps.lean#L49).

For an integer count \(x\), the original lower cap at budget \(q\) is
\(M/(4q)\le x\) exactly when \(x>\lfloor(M-1)/(4q)\rfloor\).
The two normalized integer thresholds are strictly below \(1/4\).
When the sum of the two integer peeling charges is strictly below
\(7M/15\), choose coefficients just above both normalized thresholds.
The lower-coefficient proof then forces both exact lower caps while
keeping the original upper caps, both budgets and at least \(M/930\).
The strict charge is a sufficient condition for this proof.
[Integer charge](OnlineReachabilityPreservers/HalfFiveRoundedLowerCaps.lean#L12)
· [Indexed exact starting caps](OnlineReachabilityPreservers/HalfFiveRoundedLowerCaps.lean#L85)
· [Literal exact starting caps](OnlineReachabilityPreservers/HalfFiveRoundedLowerCaps.lean#L104).

If the pruned mass is \(K\), the crop leaves at least
\(K-4K^2/(31M)\) incidences before peeling in the dense case.
For \(r\ge8\), let \(z=\lfloor(M-1)/r\rfloor\) and use the
integer removal charge \(C\) above. When \(C+z\) is strictly
below that crop bound, a positive increment \(\varepsilon\) fits
both budgets' threshold charges and the mass target. The proof
increases each lower coefficient by \(\varepsilon/M\) and asks for
mass \(z+\varepsilon\), adding a total charge \(3\varepsilon\).
Integer degrees and lengths then satisfy the exact one-quarter
lower caps. Integer mass above \(z\) gives \(rW\ge M\). In particular,
\(15C\le7M\) suffices at \(r=930\), as the crop score is at least
\(29M/62\) and \(z<M/930\). This applies at half cutoff five and at
half cutoff six with full-three exclusion.
[Integer crop test](OnlineReachabilityPreservers/RoundedCropCaps.lean#L13)
· [Coarse criterion](OnlineReachabilityPreservers/RoundedCropCaps.lean#L18)
· [Starting-cap proof](OnlineReachabilityPreservers/RoundedCropCaps.lean#L32).

After clipping at the original length width, degree blocks can be fixed
before deleting anything at a vertex. In a proposed half-five bridge,
the terminal collision crosses two different arrival blocks. The third
and fourth arcs use the two ends of an actual reversed comparison across
that cut. The earlier row enters the shared vertex, and the later row
leaves it along the reverse comparison. Deleting one reverse-partner
color on those comparisons preserves half-five exclusion. Let \(K\) be the clipped mass and \(A\) the
number of distinct participating copied incidences. The total weight
retained across both colors is \(2K-A\). Selecting vertex copies by
that weight and choosing a color leaves enough mass to peel when
\(A+2(M-K)\le23M/25\). The witness retains at least \(M/5000\) with
both original budgets and all four original-average caps.
[Exact degree cuts and clipping](OnlineReachabilityPreservers/HalfFiveDegreeCutCleaning.lean).

The two exact cuts can be repaired together in degree-first order.
First fix the degree copies in arrival blocks and the path pieces of
those copied rows. Mark the two ends of each crossed degree comparison
and each crossed path comparison involving the same copied vertex.
Each copied incidence in a row lies in just one path piece, so the
single deletion color on the union also covers the degree conflicts
when projected to the copied rows. The preserved copied rows then
support the path-cut projection. If \(A\) distinct incidences are marked,
the two colors together retain weight \(2M-A\). Both support trims use
that weight. If \(A\le81M/100\), the final half-five witness retains
at least \(M/5000\) within both original budgets and all four original caps.
[Joint repair of the actual cuts](OnlineReachabilityPreservers/HalfFiveDegreeFirstCleaning.lean).

Every actual crossed comparison in degree-first order points to a later
original row and is a reverse-partner edge at its original vertex. Each
source has at most one later target, since that partner row and the
original vertex determine its degree copy and its path piece. An
arbitrary set of raw incidences covering all comparison edges repairs
the same cuts. In the dense case \(M>8\max(n,p)\), a cover of at most
\(37M/100\) permits trimming the degree and path supports at loss at
most \(2M/31\) each, followed by peeling. The sparse witness covers
the other case. This gives
at least \(M/5000\), both original budgets, and all four original caps.
[Actual conflict relation and arbitrary cover](OnlineReachabilityPreservers/HalfFiveDegreeFirstCleaning.lean).

The smallest cover of the actual conflicts has the same size as the
largest matching. Among the remaining incidences with an outgoing edge,
choose one at the earliest arrival. It has no incoming edge within the
remaining set and has exactly one target. Use that edge in the matching,
take its target in the cover, and remove the two endpoints. The disjoint
edges force every cover to use at least one incidence per matching edge.
Thus the half-five cleaning applies when every matching of actual cut
conflicts has size at most \(37M/100\).
[Matching and cover formulation](OnlineReachabilityPreservers/CutConflictMatching.lean).

[The retained rectangle criterion](OnlineReachabilityPreservers/DegreeFirstRectangleCleaning.lean)
chooses at most \(n\) degree copies and \(p\) path pieces before the
matching is counted. Removing all incidences outside the rectangle
already covers every conflict with an endpoint outside it. A minimum
cover of the remaining conflicts costs exactly the matching number.
The peeling charges are \(M/(4n)\) times the chosen degree-copy count
and \(M/(4p)\) times the chosen piece count. If the raw rectangle mass
exceeds the sum of these charges and the matching number by at least
\(M/5000\), the result has both original budgets and all four
original-average caps. This criterion leaves open whether every input
admits such a rectangle.

[The supported comparison refinement](OnlineReachabilityPreservers/DegreeFirstSupportedCleaning.lean)
uses the shared witness of the two opposite steps. For a degree cut,
its two occurrences must use the same degree copy. For a path cut,
one occurrence is in the other piece of the cut parent and the other
occurrence is in the comparison piece of the opposite parent. Both
occurrences must lie in the selected rectangle. Otherwise that
comparison cannot witness a projection failure in the retained rows.
The resulting edge relation is a subrelation of the actual cut
conflicts. Its maximum matching can replace the wider matching in
the rectangle inequality, with the same budgets, caps, and retention.

Deleting any of a conflict witness’s four incidences destroys that
witness. The surviving rectangle must have no remaining witness for
any conflict. Charge the exact
number of deletions together with the two support sizes. The conditional
\(M/5000\) guarantee keeps both original budgets and all four frozen caps.
In the checked example, two conflicts have disjoint endpoints and share
the first incidence of the long row as a witness. Deleting that incidence
clears both. The one-deletion charge fits the chosen rectangle, and
its two-edge endpoint matching exceeds the same budget.
[Arbitrary incidence deletion](OnlineReachabilityPreservers/DegreeFirstSupportedCleaning.lean#L171)
· [Exact shared-witness example](OnlineReachabilityPreservers/VertexSplitAudit.lean#L476).

The half-five conflict graph can have two incoming conflicts at one
incidence. Take the paths
`[(4,1),(5,1),(0,3),(0,6,1,2,4,5),(3,2)]` in this order. They exclude
half-bridges at every size. Cutting into width-three pieces gives the
river \(0\to1\) on the early piece of the fourth path. Both chains
\(0\to3\to2\to4\to1\) and \(0\to3\to2\to5\to1\) become
forbidden half-five bridges. Their reverse comparisons target the same
incidence at vertex 1. This rules out an incoming-degree-one bound for
the arrival-oriented half-five conflict relation.
[Checked half-five incoming conflicts](OnlineReachabilityPreservers/VertexSplitAudit.lean).

Consecutive common vertices on two oppositely ordered paths define an
undirected link. If the family excludes full bridges through size three,
a simple cycle of \(r\) such links yields a full bridge of size at most
\(r\). A shortest reversible detour between two vertices of a row avoids
that row on every link. In such a detour each link owner occurs in one
consecutive run, which can be compressed to one step of the bridge.
Full exclusion at every size gives a forest. The pruning step charges
each removed incidence to a distinct link using half exclusion through
size two. It therefore loses at most \(n-1\) in the full-bridge-free case
for \(n>0\). At finite full cutoff \(k\ge3\), every cycle of links has
length greater than \(k\).
[Cycle-to-bridge proof](OnlineReachabilityPreservers/OppositeLinkForest.lean#L331)
· [Finite cutoff](OnlineReachabilityPreservers/OppositeLinkForest.lean#L410)
· [Charge in half mode](OnlineReachabilityPreservers/OppositeLinkForest.lean#L468)
· [Pruning loss](OnlineReachabilityPreservers/OppositeLinkForest.lean#L528).

Under half-bridge exclusion through five, every cycle of consecutive
opposite links has length at least six. If no row contains all five
vertices of a putative five-cycle, no row can contain four, by the
two-link property. A gap in the latest row used by the links yields
a detour of at most four steps using earlier rows only. Consecutive
repeated labels can be compressed to a single step. If one row contains
all five vertices, choose a sink whose two neighbors are higher in that
row. A comparison in the spanning row and the complementary detour
give two bridges requiring opposite arrival orders at the sink. The
complementary detour uses at most one spanning-row comparison and
compressing repeated labels keeps its final arc.
[Spanning-row reduction](OnlineReachabilityPreservers/HalfFiveOppositeCycles.lean#L161) · [Five-cycle exclusion](OnlineReachabilityPreservers/HalfFiveOppositeCycles.lean#L566) · [All cycle lengths](OnlineReachabilityPreservers/HalfFiveOppositeCycles.lean#L575).

The bound is sharp even for a family excluding half-bridges of every size.
Take the rows `(2,1)`, `(0,1)`, `(2,3)`, `(4,3)`, `(5,4)`, `(5,0)`,
then `(1,3,2,0,4,5)`. For the spanning river, every available arc decreases
in its vertex order. For a short river whose endpoint has an earlier
incoming arc, the detour would need the spanning row both to leave its
source and to enter vertex two. A single spanning step cannot do both.
The opposite links form the cycle through vertices zero to five in order.
The detour `2 → 0 → 1` also gives a full three-bridge with river `(2,1)`.
[All-size half exclusion](OnlineReachabilityPreservers/HalfSixOppositeCycle.lean#L57)
· [Six-cycle witness](OnlineReachabilityPreservers/HalfSixOppositeCycle.lean#L113)
· [Full three-bridge](OnlineReachabilityPreservers/HalfSixOppositeCycle.lean#L121).

The full three-bridge is necessary for any opposite six-cycle in a
half-six-free family. If full three-bridges are excluded, two cycle
edges three positions apart cannot have the same owner. In either direction, centers of
three consecutive edges with the same owner must be at least three
positions apart. Among three consecutive vertices, one admits both
complementary detours without separated repeated owners. Compressing
repeated consecutive owners preserves the final row in each detour.
Half-six exclusion then demands opposite arrival orders of the two rows
entering that vertex.
[Six-cycle exclusion with the two hypotheses](OnlineReachabilityPreservers/HalfSixFullThreeOppositeLinks.lean#L305)
· [Necessary full three-bridge](OnlineReachabilityPreservers/HalfSixFullThreeOppositeLinks.lean#L368).

The absence of cycles through six makes the endpoints of three-step
paths from a fixed vertex distinct among paths with no immediate reversal.
With minimum degree \(d\), there are at least \(d(d-1)^2\) such endpoints.
If \(n<(w+1)w^2\), successively remove a vertex of degree at most \(w\)
from each induced graph. This bounds the original opposite-link count
by \(wn\). For simple half-six input with full-three exclusion and mass
\(M\), \(24wn\le11M\) then yields at least \(13M/24\) after opposite
pruning. With positive budgets and \(M\ge\max(n,p)\), the cleaning
witness retains at least \(M/288\) and satisfies both original budgets
and all four starting-average caps. Distinct nonempty rows ensure
\(M\ge p\) and give a distinct nonempty witness under the other
hypotheses.
[Minimum degree on opposite links](OnlineReachabilityPreservers/OppositeLinkDepthThree.lean#L93)
· [Edge count by deletion](OnlineReachabilityPreservers/OppositeLinkDensitySix.lean#L15)
· [Indexed witness](OnlineReachabilityPreservers/OppositeLinkDensitySix.lean#L78)
· [Distinct nonempty witness](OnlineReachabilityPreservers/OppositeLinkDensitySix.lean#L90).

For half-six exclusion, the two width splits have a separate
certificate. Suppose the union of all strict row comparisons has no
directed triangle. The three supporting rows in that test may coincide.
Two different opposite neighbors of a vertex cannot lie on one row.
Their order on the row would close a triangle using two of the opposite
comparisons. Each opposite link thus has four incidences disjoint from
those of every other link. For simple half-six-free rows, pruning retains at least
\(3M/4\) and gives unique intersections.

When projecting a putative half-six bridge from vertex copies, a
repeated terminal at distance two is ruled out by unique intersections.
A terminal repeat at distance three traces a directed triangle. For
the path split, any repeated parent must occupy opposite slots.
Contiguous pieces in forward order shorten the chain to an original
half-three bridge, with the same river row and final row. In backward order
the gap forces a crossed two-step return, which is a directed triangle.
With positive budgets and \(M\ge\max(n,p)\), the two splits, cropping,
and peeling give a witness retaining \(M/8\) with all four
starting-average caps and both original budgets. For distinct nonempty
input rows, \(M\ge p\) follows and the cleaned witness is distinct
and nonempty. The condition permits an original full three-bridge,
whose two-step detour and river form a transitive triangle.
[Four incidences per link](OnlineReachabilityPreservers/HalfSixComparisonTriangles.lean#L37)
· [Vertex projection](OnlineReachabilityPreservers/HalfSixComparisonTriangles.lean#L96)
· [Path splitting with the crossed-return test](OnlineReachabilityPreservers/CyclicSplits.lean#L1241)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixComparisonTriangles.lean#L213)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixComparisonTriangles.lean#L244).

Two examples locate a half-six obstruction in each standard factor-four
split. Their original rows are distinct, nonempty and simple, and any
two share at most one vertex. They exclude half-bridges at every cutoff.
With a vertex budget of 16 and eight paths of length two, the original
widths are four and eight. The comparison triangle \(0\to1\to2\) has river \(0\to2\)
and a later final arc. The directed cycle \(2\to3\to4\to2\) shares its
terminal. Copying vertex 2 joins the later copy to the earlier one along
that cycle and gives an earlier-final detour to the river's terminal.
The path width cuts no row.

The second example uses 12 vertices and 12 paths with mass 25, so both
widths equal eight. The sole overlong path is
\([3,4,6,7,8,9,10,11,0,1]\). Cutting off its final two vertices lets
the different pieces supply \(0\to1\) and \(3\to4\) on the detour
\(0\to1\to2\to3\to4\to5\) for the river \(0\to5\).
The last arc arrives before the river, and the vertex width copies
no vertex. Both split families still exclude half-bridges through five.
These low-mass examples identify failures of the width operations.
The unrestricted cleaning existence statement remains open.
[Original exclusion before vertex copying](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L126)
· [Vertex-copy obstruction](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L148)
· [Original exclusion before path cutting](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L182)
· [Path-cut obstruction](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L205)
· [First split through five](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L239)
· [Second split through five](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L245).

For disjoint path pieces kept in parent arrival order, assume every
retained reverse comparison keeps its two endpoints in one piece of
the opposite parent. If the original paths exclude half bridges through
six and full bridges through three, any new half-six bridge uses two
pieces of one parent as its third arc and its river. In that parent's
original order the river lies strictly inside the third arc. The
right-hand two-step return ends on a piece arriving before the river,
so excluding just those right-hand returns is sufficient for half-six
exclusion even for interleaving pieces. The five-row example starts
fully bridge-free at every size. Splitting its long row
`[2,0,5,3]` into `[2,3]` and `[0,5]` creates a nested half-six bridge
while keeping all original incidences.
[Nested-river projection](OnlineReachabilityPreservers/CyclicSplits.lean#L1651)
· [Earlier right-return test](OnlineReachabilityPreservers/CyclicSplits.lean#L1670)
· [Either-direction nested test](OnlineReachabilityPreservers/CyclicSplits.lean#L1704)
· [Original exclusion](OnlineReachabilityPreservers/HalfSixNestedRiverAudit.lean#L39)
· [Split satisfies the other hypotheses](OnlineReachabilityPreservers/HalfSixNestedRiverAudit.lean#L57)
· [Created bridge](OnlineReachabilityPreservers/HalfSixNestedRiverAudit.lean#L78).

For a fitted opposite-safe partition with full-three and half-six
exclusion in the original rows, a nested right return can be broken
at the terminal of its river piece or at the same vertex in its
earlier final arc. A cover chooses at least one of those incidences
for every candidate. Its exact erasure loss counts each occupied
incidence once. The two left endpoints can be fixed to the first
vertex of the outer piece and the immediate predecessor of the river
terminal in the inner piece. In an all-size full-free input with
two nested rivers, the returns use the same final-arc incidence.
One erasure keeps 21 of the 22 incidences and restores half-six exclusion.
When a supplied packing fits both original budgets and upper widths,
a charge for this cover and the quarter-width peeling costs gives
a witness regular at its own averages with the specified retention.
[Boundary rank test](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L47)
· [Cheaper endpoint cover](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L141)
· [Exact cover erasure](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L284)
· [Output-average caps](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L304)
· [One shared return incidence](OnlineReachabilityPreservers/HalfSixNestedTerminalCoverAudit.lean#L114)
· [Retain 21 incidences](OnlineReachabilityPreservers/HalfSixNestedTerminalCoverAudit.lean#L164).

Under the same split assumptions and original half-six exclusion, the
original paths can contain full three-bridges. If a new half-six
bridge has two pieces projecting to the same parent, it either gives one
of three explicit original full three-bridges on its projected rows, or
has the strictly nested river described above. Each of the three
projected alternatives repeats a parent that participates in that
original three-bridge. Keeping at most one nonempty piece on every
row participating in an original full three-bridge therefore leaves
only the earlier nested right-return test. Other rows may have
interleaving pieces.
[Three projected alternatives](OnlineReachabilityPreservers/CyclicSplits.lean#L1622)
· [Keep three-bridge rows in one piece](OnlineReachabilityPreservers/CyclicSplits.lean#L1813).

A retained simple partner-unique half-six-free family that uses at most one
quarter of its original path budget can be packed with path width
\(L=\lfloor3M/p\rfloor\). Assume the supplied rows participating in an
original full three-bridge have length at most \(L\). Such rows keep
one piece, even while other paths are cut. A nested right-return final
incidence charges a distinct original incidence, namely the end of
the last arc of a directed two-step return whose final row arrives
before the row carrying the comparison that closes the triangle.
If \(E\) counts those original incidences, \(64E\le M\) and
\(8Dn\le9M\) for an input degree cap \(D\) pay for the output-average
bounds. Here \(M\) is the mass of the retained input and \(p\le M\).
The indexed witness retains at least \(M/64\) within both original
budgets. When \(0<n\le M\) and \(p\le n^2\), a distinct nonempty
witness retains at least \(M/1152\).
[Keep short rows intact](OnlineReachabilityPreservers/HalfFiveLocalPartnerCleaning.lean#L484)
· [Erase with intact three-bridge rows](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L258)
· [Construct the candidate packing](OnlineReachabilityPreservers/HalfSixShortThreeRowsTerminalPacking.lean#L165)
· [Charge to original incidences](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L271)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L951)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1262).

The original return count can be restricted further to triangles
whose closing row exceeds \(L\). The closing row of any new nested
return has two distinct nonempty pieces. The packing allows at most
one nonempty piece per original row of length at most \(L\). The same
injection into original final-arc incidences therefore charges only
returns with a longer closing row. With the other hypotheses above,
the restricted count suffices for both the indexed \(M/64\) and
distinct nonempty \(M/1152\) guarantees.
[Record each intact short row](OnlineReachabilityPreservers/HalfSixShortThreeRowsTerminalPacking.lean#L138)
· [Restrict the original charge](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L257)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L931)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1239).

Keep at most one nonempty piece for each original full three-bridge
river and first arc, and for a final arc that arrives before its
first arc. In the repeated second and fifth arc positions, the half-six
piece bridge has its final arc before its river. This places the
original final arc before its first arc. With the protected rows
fitting \(L=\lfloor3M/p\rfloor\), the same return charge, budgets, and
output-average caps give indexed \(M/64\) and distinct nonempty
\(M/1152\) witnesses under the respective existing hypotheses.

[Role-sensitive projection](OnlineReachabilityPreservers/CyclicSplits.lean#L1782)
· [Terminal cover erasure](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L231)
· [Role-sensitive packing](OnlineReachabilityPreservers/HalfSixShortThreeRowsTerminalPacking.lean#L93)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L653)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L972).

Only the two relevant corners of each protected bridge comparison
have to stay in the same piece. Mark these corners on their original
rows. If the union of the whole aligned chunks meeting the marks on
each row fits the width, the packing keeps those corners together
and can split the rest of an overlong row. The original return charge
still applies because rows within the width stay intact. The other
premises, both budgets, all four output-average caps, and the retention
guarantees \(M/64\) and \(M/1152\) are the same for the respective forms.

[Keep the necessary bridge corners together](OnlineReachabilityPreservers/CyclicSplits.lean#L1722)
· [Marked vertices and their aligned chunks](OnlineReachabilityPreservers/HalfFiveLocalPartnerCleaning.lean#L341)
· [Terminal cover with corner protection](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L200)
· [Packing of protected corners](OnlineReachabilityPreservers/HalfSixShortThreeRowsTerminalPacking.lean#L27)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L907)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L999).

The original closing comparison of a nested return needs two
predecessors in its closing row. Count an earlier return terminal
only if one of its overlong closing rows has those predecessors.
Several qualifying triangles can share one charged terminal.
The same \(M/64\) charge allowance now applies to this smaller original set.

[Original interior terminal set](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L208)
· [Project the terminal charge](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L228)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L678)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1025).

A cover can choose either the closing-row incidence or the
final-arc incidence for each original interior return on an overlong
closing row. Each occupied original incidence lifts to at most one
piece, so the erasure costs at most the size of the chosen cover.
One closing incidence can cover several returns with different final
arcs. The same \(M/64\) allowance applies to the cover, and the
retention guarantees and output-average caps stay in force.

[Original interior return pair](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L48)
· [Lift the original terminal cover](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L187)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L703)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1052).

The positive packing width \(L\) may instead be chosen directly. Write
\(C=\lfloor L/2\rfloor+1\). There are at most \(r\) short pieces
and at most \(\lfloor M/C\rfloor\) longer pieces. Thus the path
budget fits when \(r+\lfloor M/C\rfloor\le p\). Apply the same
combined charge and linked-component conditions at the chosen width.

[Chosen-width indexed result](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L806)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1158).

Each nonempty short piece already uses one incidence. For
\(B=\min(r,M)\) and \(C=\lfloor L/2\rfloor+1\), the nonempty
piece count is at most \(Q=B+\lfloor(M-B)/C\rfloor\).
With \(Q\le p\), charge the peel on a vertex set \(A\)
containing all original occupied labels. The combined budget is
\(64E+16(D|A|+LQ)\le63M\), where \(E\) counts the supplied
cover of earlier interior return pairs on overlong rows, or the
cover formed from the per-terminal minima. The output retains
at least \(M/64\), or \(M/1152\) in the distinct nonempty form,
with both budgets and all four output-average caps.

[Peeling on a covering support](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L143)
· [Nonempty piece bound](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L283)
· [Indexed result with a supplied cover](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L830)
· [Indexed result with terminal minima](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L881)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1183).

The original incidence mask can hit corner links as well as
nested terminal pairs. Omit a required corner link if one endpoint
is in the mask on its supporting row. Pack the remaining linked
components with the aligned opposite chunks. The same mask must
meet every earlier interior return pair on an overlong row. Its
pullback covers the nested terminals and removes every occupied
incidence marked by the mask. Each marked original incidence
is charged at most once. For mask size \(E\), the occupied
row bound and the combined budget \(64E+16(D|A|+LQ)\le63M\)
give both retention guarantees and all four output-average caps.

[Cohabitation after erasure](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L158)
· [Packing the surviving corner links](OnlineReachabilityPreservers/HalfSixShortThreeRowsTerminalPacking.lean#L208)
· [Lift an original mask](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L159)
· [Indexed single-mask result](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L855)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1210).

When different rows share at most one vertex, consecutive blocks
eliminate the nested-return obstruction. The original mask only
needs to meet required corner pairs whose endpoints lie in
different blocks of their supporting row. Let \(Q\) count the
nonempty blocks of the consecutive split. For \(Q\le p\), charge
the occupied vertex support and the nonempty blocks using
\(64E+16(D|A|+LQ)\le63M\). Here \(D\) bounds degrees and \(E\)
counts the incidences in the original corner cover. Both output
forms retain the same respective fractions and satisfy all four
output-average caps.

[Lift a mask on occupied incidences](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L140)
· [Consecutive blocks with a corner cover](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1461)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1539)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1587).

If the required corner pairs span at most \(S\le L\) positions,
mark the last \(S\) positions before each boundary with an occupied
successor. Each crossing pair loses its left endpoint. The number
of marked incidences is at most \(S\sum_i\lfloor(\ell_i-1)/L\rfloor\),
where \(\ell_i\) is the original row length and subtraction is
truncated on empty rows. In the same charge inequality, this bound
can supply the incidence cost directly from row lengths and corner
spans. Both output forms keep the same retention and caps.

[Mark crossing corners](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1647)
· [Charge marked positions](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1712)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1720)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1746).

For rows with repeated intersections, the same mask may also
cover opposite comparisons. When a forward pair crosses a
boundary and the reverse pair in another row occupies one block,
mark any of their four original incidences. Combined with the
crossing corner cover, this gives the same charge and both retention
bounds. For example, the width-two split of the bridge-free rows
\([0,1,2,3],[3,0],[2,1]\) creates a half-four bridge. Marking label
3 on the second row and label 2 on the third covers both opposite
comparisons and preserves six of the eight incidences.

[Four-incidence condition](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1286)
· [Consecutive split with a combined cover](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1429)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1483)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1561).

Choose a separate band width \(S_i\le L\) on each source row.
Each relevant crossing corner or opposite comparison must start
within that band on the row where it crosses. This criterion uses
the starting rank relative to its block boundary and applies even
when the comparison spans several blocks. The same charge uses
\(\sum_i S_i\lfloor(\ell_i-1)/L\rfloor\) for the erasure count,
so rows with no relevant crossing can use width zero. Both
retention bounds and all four caps are preserved.

[Row-specific boundary mask](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1611)
· [Charge each row separately](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1667)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1772)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1806).

One can also choose each row’s offset before taking its consecutive
blocks. Measure crossings and the nonempty block count at those
offsets. The same original-incidence cover handles crossing corners
and crossing comparisons whose reverse pair occupies one block.
Sibling blocks remain separated, so they still cannot create a nested
return. The same charge gives both retention bounds, both budgets and
all four output-average caps.

[Erasure on separated blocks](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1399)
· [Shifted crossing covers](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L181)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L288)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L315).

The protected spans also give a sufficient charge with phases and
a cover chosen by averaging. A pair at rank difference \(b-a\)
crosses for exactly \(\min(L,b-a)\) of the \(L\) phases. Sum this
quantity over the protected pairs in rows longer than \(L\), counting
both orientations of opposite comparisons when eligible. Keep phase
zero on shorter rows. Choose the other phases independently and mark
the earlier endpoint of every crossing pair. If the span sum is
\(S\), the mask size \(E\) satisfies \(LE\le S\). A bound \(Q\le p\)
on the occupied block count for all allowed phases, together with
\(64S+16L(D|A|+LQ)\le63LM\), gives both retention bounds and all
four caps.

[Count crossing offsets](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L25)
· [Choose phases and a cover](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L358)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L403)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L436).

For a nonempty row of length \(m\) with phase \(t<L\), exactly
\(1+\lfloor(m-1+t)/L\rfloor\) blocks are occupied. Empty rows use no
blocks. This gives the exact maximum occupied count when every
overlong row may use any phase and the other rows keep phase zero.

A tighter row budget can assign allowances \(Q_i\) separately.
Restrict each row to phases that fit its allowance. Phase zero
is available if the allowance covers the unshifted row count.
Average the number of distinct first endpoints of protected
crossings over each allowed set, rounding down row by row. If
the sum is \(E\) and \(Q=\sum_i Q_i\le p\), then
\(64E+16(D|A|+LQ)\le63M\) gives the same two retention guarantees
and all four output-average caps.

[Exact shifted block count](OnlineReachabilityPreservers/HalfSixShiftPhaseBudget.lean#L12)
· [Attained uniform ceiling](OnlineReachabilityPreservers/HalfSixShiftPhaseBudget.lean#L111)
· [Cover from distinct marked endpoints](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L318)
· [Average over allowed phases](OnlineReachabilityPreservers/HalfSixShiftPhaseBudget.lean#L191)
· [Indexed budgeted phases](OnlineReachabilityPreservers/HalfSixShiftPhaseBudget.lean#L226)
· [Distinct nonempty budgeted phases](OnlineReachabilityPreservers/HalfSixShiftPhaseBudget.lean#L256).

For a jointly chosen set of phases, an opposite comparison needs
a mark only if it crosses in its forward row while its reversal
stays in one block of the other row. Mark the distinct earlier
endpoints of these comparisons and of the crossing protected
corners. Choose phases independently and uniformly from the
allowed sets. A corner contributes its crossing probability.
An opposite comparison contributes its forward crossing probability
times the reverse-row probability of staying in one block.
The sum of these probabilities bounds the mean number of marks.
Using that bound in the same charge inequality gives both retention
guarantees with the row allowances and all four output-average caps.

[Cover from surviving opposite comparisons](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L157)
· [Product of phase probabilities](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L117)
· [Bound the joint mean](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L256)
· [Indexed output with the pair bound](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L369)
· [Distinct nonempty output with the pair bound](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L395).

The joint mean can also be computed exactly by conditioning on
the phase of each occupied incidence’s row. A crossing corner
forces a mark. Otherwise, for each other row compute the chance
that none of its surviving reversals can mark the incidence.
Multiply those chances, subtract from one, and average over the
incidence row’s allowed phases. Sum these probabilities over the
occupied incidences. This gives the exact mean without enumerating
all phase assignments, and supplies the same charge for both
output guarantees.

[Condition on the phase of one row](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L482)
· [Exact endpoint probability sum](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L568)
· [Indexed output with exact charge](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L626)
· [Distinct nonempty output with exact charge](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L648).

The mass guarantee can also be kept in additive form. If \(M\)
is the input mass and \(C\) is the output mass, then
\(4M\le4C+4E+D|A|+LQ\), charging a cover of size \(E\), occupied
vertex support \(A\), and \(Q\) occupied blocks. When the cover is
selected by joint averaging, use its exact endpoint mean \(\bar E\)
in the charge. For any positive integer \(R\), the inequality
\(4M+R(4\bar E+D|A|+LQ)\le4RM\) yields retention \(M/R\) in
indexed form and \(M/(18R)\) in distinct nonempty form, with the same
budgets and all four caps.

[Additive mass guarantee](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L255)
· [Indexed retention with slack](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L671)
· [Distinct nonempty retention with slack](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L728).

The removal charges can use the integer number of incidences that
a deleted vertex or row could still have. The respective costs per
removed support element are \(\lfloor(D-1)/4\rfloor\) and
\(\lfloor(L-1)/4\rfloor\), with zero cost for width zero. The retained
degrees and row lengths still satisfy the same four output-average
caps. For an exact expected cover size \(\bar E\), support size
\(|A|\), and row allowance \(Q\), the resulting sufficient charge is
\(M+R(\bar E+\lfloor(D-1)/4\rfloor|A|+
\lfloor(L-1)/4\rfloor Q)\le RM\). It gives the same two retention
guarantees and both original budgets.

[Integer removal charges](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L58)
· [Rounded shifted cover bound](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L204)
· [Indexed retention with integer charges](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L755)
· [Distinct nonempty retention with integer charges](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L815).

The source mask determines the surviving shifted blocks directly.
Charge their actual nonempty rows and their actual vertices after
erasure. Check the path budget on those rows as well. A phase
assignment can therefore be feasible even when its unmasked split
has too many blocks. Over the finite set of feasible assignments,
average the mask size and the rounded fees on the surviving
supports as one charge. If its mean is \(F\) and \(M+RF\le RM\),
the two witnesses retain \(M/R\) and \(M/(18R)\), respectively,
inside both budgets and all four output-average caps.

[Concrete shifted and masked blocks](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L368)
· [Rounded charge on surviving supports](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L408)
· [Feasible masked phase assignments](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L842)
· [Indexed retention on surviving supports](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L858)
· [Distinct nonempty retention on surviving supports](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L898).

For simple half-six-free rows with pairwise unique intersections,
choose a vertex shift that fits the vertex budget and keeps the
river and final prefix-arc incidences of each backward terminal
pattern in one copy. Index just the occupied copies. The copy
degree is at most the vertex block width, and every source row
keeps its length. The subsequent shifted row split and mask use
the copy-degree bound in the rounded charge and test the path
budget after erasure. The indexed and distinct guarantees keep
the same retention factors and all four output-average caps
under the combined charge condition.

[Occupied vertex indexing](OnlineReachabilityPreservers/HalfSixShiftedVertexBlocks.lean#L240)
· [Shifted row lengths and capped copy degree](OnlineReachabilityPreservers/HalfSixTwoAxisPhases.lean#L19)
· [Indexed retention after both shifts](OnlineReachabilityPreservers/HalfSixTwoAxisPhases.lean#L60)
· [Distinct nonempty retention after both shifts](OnlineReachabilityPreservers/HalfSixTwoAxisPhases.lean#L85).

A local vertex phase can separate either of the two joins at a
backward terminal or keep its river and final prefix-arc incidences
together. On simple half-six-free input with unique intersections,
this test preserves half-six exclusion after the vertex split. For
a vertex of positive degree \(a\) and offset \(s<D\), the number of
occupied copies is exactly \(1+\lfloor(a-1+s)/D\rfloor\). A vertex
of degree zero contributes nothing. If every vertex has an allowable
offset, choosing the smallest one at each vertex minimizes the label
count for this local test. The minimum equals
the unshifted count plus one per vertex whose allowable offsets
all require an extra block. A shift satisfying this count and the
subsequent masked row conditions gives the same retention bounds
and all four caps. In the eight-row example, width three admits
a local safe phase even though every phase separates the original
terminal pair.

[Exact occupied vertex count](OnlineReachabilityPreservers/HalfSixVertexPhaseBudget.lean#L50)
· [Local terminal test](OnlineReachabilityPreservers/HalfSixVertexPhaseBudget.lean#L118)
· [Exact budget for the local test](OnlineReachabilityPreservers/HalfSixVertexPhaseBudget.lean#L154)
· [Count unavoidable extra copies](OnlineReachabilityPreservers/HalfSixVertexPhaseBudget.lean#L188)
· [Indexed output with the local test](OnlineReachabilityPreservers/HalfSixVertexPhaseBudget.lean#L214)
· [Distinct nonempty output with the local test](OnlineReachabilityPreservers/HalfSixVertexPhaseBudget.lean#L241)
· [Strict width-three example](OnlineReachabilityPreservers/HalfSixVertexPhaseBudget.lean#L273).

For simple half-six-free rows with unique pairwise intersections,
replacing vertices by row-dependent copies creates a half-six
bridge exactly when an original terminal pattern retains all six
joins and separates the
two copies of its terminal. This gives an exact test for safe
shifted vertex phases within the label budget. In the ten-row
width-three example, the zero phase fits nine labels and breaks
a join away from the terminal. Every phase passing the local
terminal test uses at least ten labels.

For the output construction, keep only the safe vertex phases
within budget that admit a masked row phase within the path
budget. If at least one usable vertex phase exists, first average
the rounded charge over its feasible row phases for each usable
vertex phase. Then average these conditional means. If this mean is \(F\) and
\(M+RF\le RM\), the indexed witness retains \(M/R\) and the
distinct nonempty witness retains \(M/(18R)\). Both meet the two
original budgets and all four output-average caps.

[Exact six-join obstruction under vertex relabeling](OnlineReachabilityPreservers/HalfSixRankedVertexBlocks.lean#L383)
· [Exact safe vertex phases within budget](OnlineReachabilityPreservers/HalfSixGlobalVertexPhases.lean#L35)
· [Vertex phases that admit a masked row phase](OnlineReachabilityPreservers/HalfSixGlobalVertexPhases.lean#L55)
· [Indexed output from the conditional phase means](OnlineReachabilityPreservers/HalfSixGlobalVertexPhases.lean#L100)
· [Distinct nonempty output from the conditional phase means](OnlineReachabilityPreservers/HalfSixGlobalVertexPhases.lean#L120)
· [Strict nine-label example](OnlineReachabilityPreservers/HalfSixGlobalVertexPhases.lean#L224)
· [Half-six exclusion in the example](OnlineReachabilityPreservers/HalfSixGlobalVertexPhases.lean#L281).

The exact terminal obstruction extends to repeated intersections
when the vertex phase aligns each opposite comparison. If the
two rows of an opposite comparison share one endpoint copy, they
must share the other. Under this condition a new half-six bridge
occurs exactly when an original terminal pattern keeps all six
joins and its six copied vertices are distinct. The phase test
checks this criterion and the occupied label budget. The same
nested mean over vertex phases with feasible masked rows gives
both retention guarantees and all four caps under the charge
bound. In the eleven-row width-three example, two original rows
share both endpoints in opposite order. Their two directions
survive at the same pair of copies, and nine labels suffice.

[Alignment at opposite comparison endpoints](OnlineReachabilityPreservers/HalfSixRankedVertexBlocks.lean#L55)
· [Exact obstruction under aligned opposite comparisons](OnlineReachabilityPreservers/HalfSixRankedVertexBlocks.lean#L359)
· [Exact budget and safety test for aligned phases](OnlineReachabilityPreservers/HalfSixAlignedVertexPhases.lean#L24)
· [Indexed output for aligned phases](OnlineReachabilityPreservers/HalfSixAlignedVertexPhases.lean#L43)
· [Distinct nonempty output for aligned phases](OnlineReachabilityPreservers/HalfSixAlignedVertexPhases.lean#L63)
· [Repeated-intersection example](OnlineReachabilityPreservers/HalfSixAlignedVertexPhases.lean#L143)
· [Half-six exclusion in the aligned example](OnlineReachabilityPreservers/HalfSixAlignedVertexPhases.lean#L159).

On half-three-free input the terminal pattern already uses five
distinct original labels. A collision with its first cycle corner
would give a half-three bridge, and a collision with its second
cycle corner would give a parallel comparison. The exact aligned
phase test can therefore check the six joins and the separation
of the terminal copies directly.

For two rows, sum the arrival rank gaps over the labels they share.
This equals the number of shared labels plus the number of
intervening rows meeting those labels. Half-two exclusion allows
each such row to account for at most one gap. A total charge below
the block width suffices for one offset aligning all opposite
comparisons. A separate per-vertex bound charges the distinct
rank intervals for repeated comparisons and backward terminal
pairs. When each charge is below the width, one can choose each
vertex offset independently and preserve half-six exclusion.
The occupied-label and masked-row budgets are additional tests
for the output construction. In a width-two example, independent
offsets align the repeated comparisons within five labels, while
both common offsets fail.

[Five distinct original terminal labels](OnlineReachabilityPreservers/HalfSixProjectedCorners.lean#L16)
· [Exact aligned obstruction using just the joins and the terminal split](OnlineReachabilityPreservers/HalfSixProjectedCorners.lean#L90)
· [Aligned phase test with simplified terminal condition](OnlineReachabilityPreservers/HalfSixProjectedCorners.lean#L108)
· [Exact sum of shared vertex rank gaps](OnlineReachabilityPreservers/HalfSixOppositeGapCharge.lean#L62)
· [Common offset from a total rank-gap bound](OnlineReachabilityPreservers/HalfSixOppositeGapCharge.lean#L135)
· [Safe offset choices from per-vertex rank charges](OnlineReachabilityPreservers/HalfSixOppositeGapCharge.lean#L281)
· [Strict independent-offset example](OnlineReachabilityPreservers/HalfSixOppositeGapCharge.lean#L303).

Restricting to a set of vertices keeps the arrival rank of every
retained vertex and can only remove alignment and terminal
intervals. For simple half-six-free input with \(3\le n\le M\),
select \(\lfloor n/3\rfloor\) vertices of largest total incidence
weight. This retains at least \(M/5\). If the per-vertex interval
charge is below the original width \(D=\lfloor4M/n\rfloor\), the
aligned shifts can keep every vertex already within the degree
cap at offset zero. The degree split fits the original vertex
budget and preserves half-six exclusion and all incidences of
the slice. The path budget and final four average bounds still
require a row construction.

[Rank preservation for retained vertices](OnlineReachabilityPreservers/HalfSixAlignedVertexSlice.lean#L23)
· [Interval charge under vertex restriction](OnlineReachabilityPreservers/HalfSixAlignedVertexSlice.lean#L33)
· [Leave low-degree vertices at offset zero](OnlineReachabilityPreservers/HalfSixOppositeGapCharge.lean#L254)
· [Aligned slice inside the original vertex budget](OnlineReachabilityPreservers/HalfSixAlignedVertexSlice.lean#L258).

After deleting incidences, compress each original arrival rank by
counting the surviving occurrence ranks below it. At each vertex,
every remaining alignment interval comes from an original
interval under one compression map. These maps do not increase
interval lengths, so the total charge over distinct intervals
cannot increase.

For simple half-six-free rows with \(n,p\ge3\) and \(M\ge n,p\),
choose \(\lfloor p/3\rfloor\) arrivals and then \(\lfloor n/3\rfloor\)
labels by incidence weight. Under the same per-vertex interval
condition, the aligned vertex copies preserve at least \(M/25\)
incidences within the original vertex budget and degree width.
At the original length width, the zero row phase already fits
the original path budget. Erasing incidences only reduces the
occupied row count. The vertex-copied rows are half-six-free.
Half-six exclusion after the row split and the final average
bounds require separate checks.

[Arrival ranks after deleting incidences](OnlineReachabilityPreservers/HalfSixRowRankCompression.lean#L34)
· [Interval charge after sublist restriction](OnlineReachabilityPreservers/HalfSixRowRankCompression.lean#L137)
· [Fit the unmasked row count](OnlineReachabilityPreservers/HalfSixAlignedRectangle.lean#L36)
· [Fit the row count after any mask](OnlineReachabilityPreservers/HalfSixAlignedRectangle.lean#L65)
· [Retain one twenty-fifth within both budgets](OnlineReachabilityPreservers/HalfSixAlignedRectangle.lean#L76).

For \(n,p\ge12\) and \(M\ge529\max(n,p)\), keep one twelfth
of the arrivals and then one twelfth of the labels, rounding
both counts down. The weighted choices retain at least \(M/529\).
If the original per-vertex interval charge is below
\(\lfloor4\lfloor M/529\rfloor/n\rfloor\), the retained family
admits safe aligned copies at the degree width computed from
its own mass. Both original count budgets hold. At phase zero,
the rounded support charges together are at most eleven twelfths
of the retained mass. If the prescribed zero-phase joint mask marks at most
one twenty-fourth of that mass, the cleaner keeps at least
\(M/12696\) inside both budgets, with half-six exclusion and all
four output-average bounds. For \(p\le n^2\), the distinct
nonempty form retains \(M/(18\cdot12696)\).

[General weighted support bound](OnlineReachabilityPreservers/HalfSixAlignedVertexSlice.lean#L107)
· [Occupied rows decrease under erasure](OnlineReachabilityPreservers/HalfSixAlignedRectangle.lean#L53)
· [Retain one twenty-fourth after the mask and peeling](OnlineReachabilityPreservers/HalfSixSparseRectangle.lean#L66)
· [Sparse rectangle and conditional output bounds](OnlineReachabilityPreservers/HalfSixSparseRectangle.lean#L208)
· [Distinct nonempty output bounds](OnlineReachabilityPreservers/HalfSixSparseRectangle.lean#L269).

For the same selected rectangle, write \(K\) for its mass and
\(L=\lfloor4K/p\rfloor\). With a common row offset \(s\) in
\(0,\ldots,L-1\), let \(E_s\) count the marks of the prescribed
joint mask. If \(24\sum_s E_s\le LK\), the same two retention
guarantees follow. Each raw split fits the row budget. A nonempty
row of length \(\ell\) contributes exactly \(L+\ell-1\) pieces
when summed over the common phases. Average the support and mask
cost together and choose one phase meeting the joint budget.
The theorem still requires the input interval condition and the
bound on the mean number of marks.

[Exact sum of raw row pieces](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L19)
· [Every phase fits the row budget](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L50)
· [Choose a phase meeting the joint debit](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L113)
· [Indexed output bounds from the mean mask](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L309)
· [Distinct nonempty output bounds from the mean mask](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L339).

The mean mask condition also follows from a bound on comparison ranks.
Charge a protected corner by its rank span clipped at \(L\).
For each orientation of an opposite pair, count offsets that cut the
forward comparison while leaving its reverse intact. At equal starting rank
residues modulo \(L\), that count is the difference of the clipped
spans, truncated at zero. At other residues it is at most the smaller
of the forward crossing count and the reverse survival count.
Summing these charges bounds the total number of marked incidences
over all common offsets. If 24 times this sum is at most \(LK\),
the same output guarantees hold under the inherited sparse rectangle
and interval hypotheses.

[Exact count at equal residues](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L204)
· [Bound at arbitrary residues](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L242)
· [Rank bound on the total mask](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1026)
· [Indexed sparse rectangle under the rank bound](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L366)
· [Distinct nonempty sparse rectangle under the rank bound](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L392).

Use the exact opposite-case count for unequal starting residues as
well. In the residue coordinates of the forward comparison, the
reverse survival is the union of two possibly empty intervals, split
at the modular wrap. Intersect both with the forward crossing interval and
sum their lengths. The exact case-count sum is at most the earlier
marginal rank bound. It may still overcount incidences marked by
several cases. The same sparse rectangle guarantees follow when 24
times this exact case-count sum is at most \(LK\).

[Exact count at arbitrary residues](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L161)
· [Exact case-count bound on the total mask](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L954)
· [Comparison with the marginal rank bound](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1012)
· [Indexed sparse rectangle under the exact case bound](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L418)
· [Distinct nonempty sparse rectangle under the exact case bound](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L444).

A single original incidence can be marked by several active cases.
Its starting rank is fixed, so all its protected corner and reversal
windows use the same residue coordinate. Form their union before
counting phases. Summing these union sizes over the selected rectangle’s
incidences gives the total size of its common-phase masks. It is at most
the sum over exact case counts. If 24 times the sum over incidences is
at most \(LK\), the sparse rectangle gives the same output bounds under
the inherited interval and density hypotheses.

[Opposite-case residue windows](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L95)
· [Exact total from residue unions](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1199)
· [Comparison with exact case counts](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1210)
· [Indexed output using residue unions](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L470)
· [Distinct nonempty output using residue unions](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L497).

Each row may also start its phase cycle at a fixed origin \(o_i\).
At common phase \(s\) use offset \((s+o_i)\bmod L\) for row \(i\).
Every row sees the same offsets once each, so the raw piece sum is
unchanged. The support bound still fits every split into the original
row budget. If the chosen origins make 24 times the total joint mask
size over these phases at most \(LK\), the same sparse rectangle yields
both output bounds. The original density and per-vertex terminal
interval conditions still apply. Zero origins recover the unrotated
theorems.

[Exact sum after shifting the row origins](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L178)
· [Choose a common phase with these origins](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L198)
· [Indexed rotated-phase output](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L239)
· [Distinct nonempty rotated-phase output](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L280).

Use the exact integer peeling fees to trade off mask size against
support within that same phase cycle. Each occupied label is charged
\(\lfloor(D-1)/4\rfloor\) per phase, where \(D\) bounds the degree.
Each raw occupied piece is charged \(\lfloor(L-1)/4\rfloor\).
The raw piece sum is exact over the rotated phases. Add these rounded
fees to the sum of the prescribed mask sizes and write \(B\) for the
result. For a positive factor \(r\), if \(LK+rB\le rLK\), some phase
leaves at least \(K/r\)
of the selected mass inside both original budgets at all four
output-average caps. Under the inherited dense rectangle conditions
this gives indexed retention \(M/(529r)\) and distinct nonempty
retention \(M/(18\cdot529r)\). Both rounded fees vanish when \(D,L\le4\).

[Exact rounded phase debit](OnlineReachabilityPreservers/HalfSixRotatedRoundedCharge.lean#L11)
· [Choose and clean a phase under the rounded bound](OnlineReachabilityPreservers/HalfSixRotatedRoundedCharge.lean#L36)
· [Indexed sparse output under the rounded bound](OnlineReachabilityPreservers/HalfSixRotatedRoundedCharge.lean#L91)
· [Distinct nonempty sparse output under the rounded bound](OnlineReachabilityPreservers/HalfSixRotatedRoundedCharge.lean#L123).

The mask term in the rounded charge can be evaluated directly from
the row ranks.
Add the chosen origin to both endpoint ranks of each comparison.
Reducing the actual offset modulo \(L\) changes the two block indices
by the same integer, so crossing is unchanged. Translate the corner
and reversal intervals this way and take their union at each occupied
incidence. The sum of the union sizes equals the true mask total.
Replacing that total in the rounded charge gives an equivalent
criterion for both output bounds.

[Marked incidence at a rotated phase](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1096)
· [Exact rotated mask sum from rank intervals](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1156)
· [Rounded charge from the rank intervals](OnlineReachabilityPreservers/HalfSixRotatedRoundedCharge.lean#L27).

Rows may be grouped so that their relative origins within a group
are fixed. Assign independent translations in \(0,\ldots,L-1\) to the
groups. Adding the same phase to all these translations permutes the
group profiles. The average charge over the profiles therefore equals
the average of their cycle means. At least one profile has mean charge
over its cycle at most the group-profile average. The exact integer
peeling fees are unchanged. Under the same sparse rectangle hypotheses,
the rounded bound scaled by the number of group profiles is sufficient
for the indexed and distinct nonempty guarantees.

[Equality of the two charge sums](OnlineReachabilityPreservers/HalfSixGroupedPhaseCharge.lean#L37)
· [Rounded charge summed over group profiles](OnlineReachabilityPreservers/HalfSixGroupedPhaseCharge.lean#L75)
· [Choose origins meeting the rounded bound](OnlineReachabilityPreservers/HalfSixGroupedPhaseCharge.lean#L85)
· [Indexed sparse output using groups](OnlineReachabilityPreservers/HalfSixGroupedPhaseCharge.lean#L138)
· [Distinct nonempty sparse output using groups](OnlineReachabilityPreservers/HalfSixGroupedPhaseCharge.lean#L170).

A bound on the group average can be computed from the comparison
ranks. Two rows in the same group share a translation of their
respective fixed origins. Across different groups, their translations
are independent. At scale \(L^2\), a corner contributes \(L\) times its
clipped rank span. An opposite case contributes \(L\) times its exact
joint count within one group, or the product of the marginal counts
across groups. Summing these charges bounds the scaled mask mean. Add the
rounded support term at the same scale to obtain a debit \(B\).
The grouped sparse rectangle conditions give both output guarantees
when \(L^2K+rB\le rL^2K\).

[Exact rank formula for the grouped case bound](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1412)
· [Grouped mask mean bound](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1443)
· [Rounded rank criterion](OnlineReachabilityPreservers/HalfSixGroupedRankCharge.lean#L43)
· [Indexed grouped-rank output](OnlineReachabilityPreservers/HalfSixGroupedRankCharge.lean#L84)
· [Distinct nonempty grouped-rank output](OnlineReachabilityPreservers/HalfSixGroupedRankCharge.lean#L113).

The required differences between row origins can be treated as
oriented edge weights modulo \(L\). The prescribed edge-weight system
admits origins exactly when every closed walk has total weight zero.
On a forest, opposite orientations with opposite weights suffice.
Every within-group reversal must have a matching edge, and that edge
must give a single difference for all the comparisons it covers. If
the paired clipped spans also match, all opposite cases
within a group have zero charge under the resulting origins. The
corner charges and the independent marginal charges between groups
then suffice for the rounded cleaning bound.

[Origins from closed walk weights](OnlineReachabilityPreservers/HalfSixGroupedOriginAlignment.lean#L51)
· [Origins on a forest](OnlineReachabilityPreservers/HalfSixGroupedOriginAlignment.lean#L84)
· [Aligned comparison starts from balanced weights](OnlineReachabilityPreservers/HalfSixGroupedOriginAlignment.lean#L166)
· [No charge for aligned pairs in one group](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1474)
· [Cleaning under aligned group origins](OnlineReachabilityPreservers/HalfSixGroupedOriginAlignment.lean#L184).

The reversal constraints can fail to balance even on simple rows
that exclude half-bridges of every size. At width three, the rows
\((0,1,2,3)\), \((1,0,4,5)\) and \((3,2,5,4)\) give a reversal on every
row pair. Both spans are one and each pair prescribes a consistent
difference. The directed triangle has weights zero, zero and one
modulo three, so there are no aligned origins when all three rows
form one group. The same family already has uniform degree two and
row length four and meets all four output-average caps.

[All-size half-bridge exclusion](OnlineReachabilityPreservers/HalfSixGroupedOriginObstruction.lean#L31)
· [Consistent differences and spans on each edge](OnlineReachabilityPreservers/HalfSixGroupedOriginObstruction.lean#L48)
· [Nonzero triangle sum](OnlineReachabilityPreservers/HalfSixGroupedOriginObstruction.lean#L66)
· [No aligned origins for the single group](OnlineReachabilityPreservers/HalfSixGroupedOriginObstruction.lean#L79)
· [The original family meets the caps](OnlineReachabilityPreservers/HalfSixGroupedOriginObstruction.lean#L96).

The pair-debit criterion permits unequal spans. For an ordered
reversal, the one-way crossing count is bounded below by the
positive part of the difference of the two clipped spans. Equal starting
residues attain that bound. When either span reaches the width,
at least one crossing set is the whole phase space and the
same bound holds with equality for every relative origin. This
leaves only comparisons with two short spans in the graph of
required differences. The phase-profile mask still uses a union
of marked incidences, so the rank-pair debit bounds its mean
after multiplication by the square of the width.
[One-way crossing lower bound](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1497)
· [Phase count under saturation](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1531)
· [Attainment by aligning short spans](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1601)
· [Origins on a forest of short comparisons](OnlineReachabilityPreservers/HalfSixGroupedSpanDifference.lean#L40)
· [Rounded output-average criterion](OnlineReachabilityPreservers/HalfSixGroupedSpanDifference.lean#L50).

For short positive spans \(f,r<L\), let \(\delta\) be the reverse
start minus the forward start modulo \(L\) after translation.
When \(f\le r\), the pair attains its lower bound exactly when
\(\delta=0\) or \(\delta\ge L+f-r\). For \(r<f\), the criterion is
\(\delta\le f-r\). This allows a shorter crossing interval to fit
inside a longer one at differing starts. All same-group short pairs
must satisfy the criterion to attain the sum of the pairwise minima.
The padded triangle is half-free at every cutoff. At width three
with all three rows in one group, there is no assignment aligning
every short pair. Zero origins attain the grouped comparison-rank
bound on that example.

[Exact allowed displacements](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1643)
· [Criterion for attaining the grouped bound](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1670)
· [Half-bridge exclusion at every cutoff](OnlineReachabilityPreservers/HalfSixGroupedSlackWitness.lean#L30)
· [No matching starts at width three](OnlineReachabilityPreservers/HalfSixGroupedSlackWitness.lean#L51)
· [Minimum attained with zero origins](OnlineReachabilityPreservers/HalfSixGroupedSlackWitness.lean#L61).

The exact mask mean for a fixed grouping uses one conditional
product per source group phase and incidence. All comparisons on
rows of the same other group use the same phase in that group's
factor, which checks for a crossing with a surviving reverse.
The source-group test also checks its own opposite pairs.
The normalized rounded cost is the exact endpoint sum multiplied
by the width, plus the original integer support charges. This
avoids summing over all group phase profiles and retains the
hypotheses and output of the grouped rounded cleaning theorem.

[Probability for a single incidence](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1757)
· [Exact grouped mean by incidences](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1771)
· [Exact normalization of the rounded charge](OnlineReachabilityPreservers/HalfSixGroupedEndpointCharge.lean#L17)
· [Cleaning from the exact grouped cost](OnlineReachabilityPreservers/HalfSixGroupedEndpointCharge.lean#L34).

For a protected corner at a fixed source incidence, all crossing
events are nested. Their union has size equal to the largest clipped
rank span. After fixing a source group phase, some eligible reverse
comparison on another row survives exactly when the nearest eligible
predecessor stays in its endpoint’s block. Translate both ranks by
the target row origin. The survival phases lie in the intervals
before and after residue wrap. Test the fixed source phase in its
group’s union. For every other group divide the number of phases
outside the union over its rows by the width.

[Corner phases from the maximum span](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1873)
· [Nearest eligible reverse predecessor](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1907)
· [Reverse survival intervals](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1983)
· [Exact grouped mean from ranks](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L2126)
· [Rounded cost from ranks](OnlineReachabilityPreservers/HalfSixGroupedEndpointCharge.lean#L69).

A reverse comparison stays in one block when its clipped rank
span fits within the residue at its ending rank. With equal
ending residues, the target rows therefore use nested survival
sets. The group union has cardinality equal to the maximum of
the row survival counts. For one source incidence and phase,
adjust only the target origins of rows with an eligible reverse
to make their terminal residues zero. Eligibility stays fixed
because it only uses the source origin. This gives a minimum
for that individual union over all assignments fixing the source
origin.

[Survival test at the terminal residue](OnlineReachabilityPreservers/HalfSixAlignedGroupReversePhases.lean#L10)
· [Lower bound from the largest individual count](OnlineReachabilityPreservers/HalfSixAlignedGroupReversePhases.lean#L73)
· [Exact count when terminal residues align](OnlineReachabilityPreservers/HalfSixAlignedGroupReversePhases.lean#L150)
· [Choose origins attaining the minimum for one incidence and phase](OnlineReachabilityPreservers/HalfSixAlignedGroupReversePhases.lean#L183).

The same target origins need not attain the pointwise minima
for several source incidences. The rows
[(0,2,6), (1,3,4), (2,0,3,1), (4,1,5,6,0)] exclude half-bridges
at every cutoff. Put the last two rows in the target group.
At width two with the source origins zero and source phase one,
the first incidence requires unequal target origins to attain
its minimum of one. The second requires equal target origins.
For every target assignment the two union counts sum to three.

[Half-bridge exclusion at every cutoff](OnlineReachabilityPreservers/HalfSixSimultaneousReverseMinimumAudit.lean#L32)
· [Exact pair of union counts](OnlineReachabilityPreservers/HalfSixSimultaneousReverseMinimumAudit.lean#L94)
· [The two minima are incompatible](OnlineReachabilityPreservers/HalfSixSimultaneousReverseMinimumAudit.lean#L103).

The existing shifted repair hypotheses give a finite cover
problem at each profile. Active corner comparisons contribute
a two-incidence constraint. An active crossing with a surviving
reverse requires one of the four corresponding incidences.
The original mark set is a valid cover. Minimize over subsets
of the occupied incidences, then average these minima. Each
group profile has its actual row count, and the scaled sum of
these counts equals the previous rounded row term.

[Minimum constraint cover exists](OnlineReachabilityPreservers/HalfSixMinimumPhaseCover.lean#L41)
· [Minimum charge bounded by the prescribed mask charge](OnlineReachabilityPreservers/HalfSixMinimumPhaseCover.lean#L65)
· [Cleaning from the minimum cover charge](OnlineReachabilityPreservers/HalfSixMinimumPhaseCover.lean#L77).

At a phase, minimize over covers satisfying the same sufficient
shifted constraints whose surviving blocks fit the prescribed
row count. The score adds the cover size to both rounded fees
evaluated on the surviving supports. The full occupied incidence
set is a feasible cover with empty surviving support. A useful
retention factor still requires the total cost to meet the stated
budget inequality. On any phase where the prescribed mask fits,
the optimized cost is at most its surviving-support charge.

[Minimum charge over covers that fit](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L56)
· [Compare with the prescribed mask when it fits](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L74)
· [Cleaning from optimized surviving charges](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L84).

Projection of each surviving incidence to its original row and
label gives a bijection onto the occupied incidences outside
the mask. The exact mass identity applies to every occupied mask
on simple rows. The signed difference of retained mass and
support fees plus the full rounded charge equals the original
mass. This equates the finite minimum charge with a maximum
and permits averaging lower bounds from constructed covers.

[Exact partition of the retained and masked incidences](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L448)
· [Maximum retained mass after deducting fees](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L150)
· [Cleaning from retained mass after deducting fees](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L176).

The surviving support calculation uses the maximum degree over
labels and maximum length over blocks after erasure. These
maxima supply the caps for the existing rounded peeling lemma.
With a positive split width and an original degree bound, the
minimum adaptive charge is bounded by the previous fixed-cap
minimum. The adaptive cleaning criterion itself takes no
external degree ceiling.

[Smallest charge using the actual surviving caps](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L268)
· [Adaptive charge bounded by the fixed-cap charge](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L286)
· [Cleaning from the average adaptive charge](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L338).

The finite family of active shifted constraints records the two
occupied incidences of a protected corner cut and the four of
a crossing with a surviving reverse. Hitting the family is
equivalent to the sufficient shifted repair conditions. Filter
out all constraints hit by an initial mask. A packing of the
residual constraints gives a lower bound on the number of
additional erasures. The union of a maximum packing covers the
remaining constraints using at most four incidences per packed
constraint. Extending the mask preserves the
row fit and can only decrease both adaptive support fees.

[Shifted covers exactly hit the active constraints](OnlineReachabilityPreservers/HalfSixShiftedConstraintPacking.lean#L61)
· [Disjoint patterns force extra erasures](OnlineReachabilityPreservers/HalfSixShiftedConstraintPacking.lean#L114)
· [Extend a seed using a residual packing bound](OnlineReachabilityPreservers/HalfSixShiftedConstraintPacking.lean#L133)
· [Bound the adaptive charge after extending the seed](OnlineReachabilityPreservers/HalfSixShiftedConstraintPacking.lean#L242)
· [Cleaning from average residual packing bounds](OnlineReachabilityPreservers/HalfSixShiftedConstraintPacking.lean#L259).

Fix a band width and mark the first positions of every shifted
block after the initial block. Every active constraint left
unhit has a forward crossing longer than the band. Over one
common phase cycle, each occupied incidence is marked in at
most the smaller of the band width and the block width many
phases. If these seed masks fit the row budget, the average
band cost, surviving support fees, and long packing bounds
give a sufficient budget for cleaning. The unrestricted
packing and support bounds remain open.

[Short crossing meets the boundary band](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L18)
· [Residual constraints have long crossings](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L50)
· [Band cost over all phases](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L73)
· [Adaptive charge from a fitted band and long packing](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L114)
· [Cleaning from the average band and packing costs](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L193).

The exact number of common phases marking an occupied
incidence at rank \(k\) is \(\min(L,\mathrm{span},k)\), since
the residue has to precede both the band width and the
incidence's original rank. Summing gives the exact erasure
total over all \(L\) phases. In a simple row of length \(\ell\),
set \(c=\min(L,\mathrm{span},\ell)\). This row contributes
\(c(c-1)/2+(\ell-c)c\). Dividing the sum by \(L\) gives
the boundary debit in the refined conditional criterion.

[Exact per-incidence phase count](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L237)
· [Summing the marked phases](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L272)
· [Exact formula from row lengths](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L327)
· [Cleaning from the exact boundary debit](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L351).

An increasing row and its reversal on the same \(8m\) labels
are full-bridge-free at every cutoff. At block width \(4m\),
offsets \((0,3m)\) and band width \(m>0\), the residual family
contains \(m\) disjoint opposite quartets, one per sixteenth
of the incidence mass. This rules out a uniform constant
bound of the form band width times packing size at most a
constant times mass across all phase profiles. Both zero
offsets align the cuts and give an empty active family for
these rows.

[All-cutoff full-bridge exclusion](OnlineReachabilityPreservers/HalfSixShiftedLongReversePackingAudit.lean#L44)
· [Disjoint residual opposite quartets](OnlineReachabilityPreservers/HalfSixShiftedLongReversePackingAudit.lean#L201)
· [Aligned zero offsets](OnlineReachabilityPreservers/HalfSixShiftedLongReversePackingAudit.lean#L225)
· [Failure of the uniform bound](OnlineReachabilityPreservers/HalfSixShiftedLongReversePackingAudit.lean#L274).

Suppose there is one choice of signs and origins for all
rows such that every pair of opposite comparisons has
equal reflected rank sums on its two labels, opposite signs
on its two rows, and shifted rank sum congruent to \(L-1\)
modulo \(L\). Moving the rows by a signed common phase
preserves this congruence. A comparison crosses a block
cut in one row exactly when it crosses a cut in its reverse.
If every protected corner comparison is short, the boundary
band covers the remaining constraints. The signs preserve
the total number of incidences marked over a full cycle.
The conditional cleaning conclusion uses fitted seed masks
and the average adaptive charge for the signed phases.

[Reflected ranks cross together](OnlineReachabilityPreservers/HalfSixShiftedOppositeReflection.lean#L38)
· [Alignment throughout the signed phase cycle](OnlineReachabilityPreservers/HalfSixShiftedOppositeReflection.lean#L78)
· [Boundary cover for the reflected case](OnlineReachabilityPreservers/HalfSixShiftedOppositeReflection.lean#L105)
· [Exact boundary cost is preserved](OnlineReachabilityPreservers/HalfSixShiftedOppositeReflection.lean#L180)
· [Conditional cleaning from the average adaptive charge](OnlineReachabilityPreservers/HalfSixShiftedOppositeReflection.lean#L208).

If the graph linking rows with opposite comparisons is
acyclic, the signs and origins can be constructed whenever
each linked pair has a constant reflected rank sum for its
opposite comparisons. Order the rows by recursively removing a
row with at most one neighbor and putting it last. The order
is used to assign the signs and origins while the path system
keeps its original arrival order. At any positive block width,
the signed phases then align the opposite comparisons. With
short protected corners, the sparse row bounds
\(3|\{i: \pi_i\ne\varnothing\}|\le p\) and \(3M\le Lp\) fit
all the shifted splits into the row budget. The exact mean
boundary debit and the rounded fees from the original degree,
block width, and both budgets give the retention criterion.

[Assign signs and pair residues along the auxiliary order](OnlineReachabilityPreservers/HalfSixShiftedReflectionForestOffsets.lean#L13)
· [Order a finite acyclic graph](OnlineReachabilityPreservers/HalfSixShiftedReflectionForestOffsets.lean#L188)
· [Align phases for acyclic opposite comparisons](OnlineReachabilityPreservers/HalfSixShiftedReflectionForestOffsets.lean#L232)
· [Cleaning with the sparse row and retention budgets](OnlineReachabilityPreservers/HalfSixShiftedReflectionForestOffsets.lean#L300).

Any signed phase comparison has a positive-phase
representative. For a row with negative sign, reflect the
end residue to get the new start, then preserve the original
rank span. Exact common-phase counts then give the number
of forward crossings with a surviving reverse, for arbitrary
fixed signs and origins. The count is bounded by the excess
of the clipped forward span plus the cyclic distance between
the two transformed start residues. Short protected corners
are covered by the boundary band. Mark the first incidence of
each long crossed corner or active opposite pair. The band
count and these case counts bound the total erasures over
the signed cycle. Together with the sparse row bounds and
rounded support fees, this gives an output-average cleaning
criterion for the supplied phase choices.

[Exact signed opposite-pair count](OnlineReachabilityPreservers/HalfSixShiftedReflectionPairCounts.lean#L75)
· [Bound by spans and cyclic distance](OnlineReachabilityPreservers/HalfSixShiftedReflectionPairCounts.lean#L121)
· [Cover all active constraints](OnlineReachabilityPreservers/HalfSixShiftedReflectionPairCounts.lean#L231)
· [Total signed-phase erasure bound](OnlineReachabilityPreservers/HalfSixShiftedReflectionPairCounts.lean#L324)
· [Cleaning with imperfect alignment](OnlineReachabilityPreservers/HalfSixShiftedReflectionPairCounts.lean#L341).

For opposite row signs, compare each pair of reflected rank
sums to an aligned boundary rank. If the start sum is at
least that rank minus \(T\) and the end sum is at most that
rank plus \(T\), any forward cut with a surviving reverse has
an endpoint within the two-sided band of width \(T\).
The signed phase changes both rank sums by the same amount
before wrapping. Across the full cycle, the band marks each
occupied incidence in exactly \(\min(L,2T)\) phases. The
ordinary boundary band covers crossed short protected corners. For
an acyclic opposite row graph, it suffices that the rank sums
on the shared labels of each edge lie within \(T\) of a
common center on that edge. This lets the proof choose
compatible origins and signs while preserving arrival order.
The cleaning criterion uses the sparse row and retention
budgets.

[Opposite crossings meet the two-sided band](OnlineReachabilityPreservers/HalfSixShiftedReflectionBoundaryError.lean#L91)
· [Cover from bounded reflection error](OnlineReachabilityPreservers/HalfSixShiftedReflectionBoundaryError.lean#L143)
· [Exact two-sided band cost](OnlineReachabilityPreservers/HalfSixShiftedReflectionBoundaryError.lean#L265)
· [Cleaning from bounded error](OnlineReachabilityPreservers/HalfSixShiftedReflectionBoundaryError.lean#L290)
· [Construct the phases on an acyclic graph](OnlineReachabilityPreservers/HalfSixShiftedReflectionBoundaryError.lean#L327)
· [Cleaning from the rank spread on each edge](OnlineReachabilityPreservers/HalfSixShiftedReflectionBoundaryError.lean#L394).

The two-sided band can be confined to rows where it is
certified to handle an opposite comparison. For each such
comparison, the last aligned rank at or before the upper
bound determines whether the lower bound can also be met.
Use the band on its crossing row when this rank test and the
opposite-sign test pass. Charge the other opposite cases
individually. Retain the ordinary boundary band and the
individual charges for long protected corners. The numerical
bound uses the mass of the rows selected for the band. At
width zero for the two-sided band it is bounded by the
original debit that charges every opposite
comparison. The mixed criterion gives the four output caps
under the same sparse row and retention bounds.

[Exact aligned-rank test](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L11)
· [The mixed mask covers all active constraints](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L375)
· [Total erasures from selected bands and exceptional cases](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L387)
· [Comparison at zero error width](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L396)
· [Cleaning from the mixed repair debit](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L410).

On an opposite comparison graph with opposite signs at
the ends of every edge, the required origin sums become
differences of vertex potentials. Prescribed differences can
be realized precisely when their sum along each directed
closed walk vanishes. For modular origins and edge centers
with bounded reflected-rank error, this compatibility
condition gives a phase assignment and the earlier
conditional two-sided cleaning criterion.

Two families with the same opposite four-cycle are
half-bridge-free at every cutoff. At width four, one has
a compatible reflection alignment. Adding one label to
a single row changes one reflected rank sum and makes
exact reflection alignment impossible at that width.

[Closed-walk criterion for vertex potentials](OnlineReachabilityPreservers/HalfSixShiftedReflectionCyclePotentials.lean#L47)
· [Closed-walk criterion for signed edge sums](OnlineReachabilityPreservers/HalfSixShiftedReflectionCyclePotentials.lean#L89)
· [Bounded-error cleaning under cycle compatibility](OnlineReachabilityPreservers/HalfSixShiftedReflectionCyclePotentials.lean#L179)
· [All-cutoff half-bridge exclusion for the examples](OnlineReachabilityPreservers/HalfSixShiftedReflectionCyclePotentials.lean#L230)
· [The common opposite four-cycle](OnlineReachabilityPreservers/HalfSixShiftedReflectionCyclePotentials.lean#L243)
· [Compatible reflected phases](OnlineReachabilityPreservers/HalfSixShiftedReflectionCyclePotentials.lean#L250)
· [Incompatible reflected phases after adding a label](OnlineReachabilityPreservers/HalfSixShiftedReflectionCyclePotentials.lean#L265).

Choose a graph on the original rows and certify the opposite
comparisons on its edges by compatible reflected centers.
Every exceptional comparison lies outside the chosen edges.
Before choosing the origins, bound its phase cost by the
smaller of the forward crossing count and reverse survival
count. Add these upper bounds to the two-sided band budget
on the whole input mass and the long and short corner charges.
The resulting debit
gives a conditional cleaner under the earlier sparse row
and retention assumptions. Taking a forest allows symmetric
edge centers to supply both the signs and origins.

[Marginal count for exceptional comparisons](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedGraphDebit.lean#L29)
· [Bound the debit from a graph of selected comparisons](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedGraphDebit.lean#L55)
· [Choose origins before applying the conditional cleaner](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedGraphDebit.lean#L120)
· [Choose phase labels on a forest](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedGraphDebit.lean#L156)
· [Cleaning from the selected-forest debit](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedGraphDebit.lean#L189).

An opposite comparison contributes no exceptional phase cost when
both ordered spans are at least the block width. It is therefore
enough to choose reflected centers and assign phases on the graph
of opposite row pairs that have a shorter span on at least one row.
When that graph is a forest, the same sparse input and retention
conditions give a conditional cleaner with no off-graph debit.
At width four a half-bridge-free four-row example has a cycle in
the full opposite graph and a path in the short graph. The cleaner
keeps all 23 incidences and satisfies the four output-average caps.

[Short opposite-comparison graph](OnlineReachabilityPreservers/HalfSixShiftedShortOppositeGraph.lean#L12)
· [Zero debit outside the short graph](OnlineReachabilityPreservers/HalfSixShiftedShortOppositeGraph.lean#L20)
· [Cleaning when the short comparison graph is a forest](OnlineReachabilityPreservers/HalfSixShiftedShortOppositeGraph.lean#L52)
· [The example’s short forest](OnlineReachabilityPreservers/HalfSixShiftedShortOppositeGraph.lean#L154)
· [The example’s full four-cycle](OnlineReachabilityPreservers/HalfSixShiftedShortOppositeGraph.lean#L170)
· [Full-mass cleaning for the example](OnlineReachabilityPreservers/HalfSixShiftedShortOppositeGraph.lean#L205).

The selected comparison cycle can use its own indexing while
the half-bridge condition retains the original row order. Allow each
edge’s reflected center to vary within a nonnegative integer
interval. With opposite signs at neighboring rows, the attainable
signed sums fill an integer interval. Compatible cut origins
exist exactly when it contains a multiple of the width. The
lower endpoint rounded up to a multiple gives a direct test.
If each admissible center has error at most the stated tolerance,
the same sparse input, band, corner and off-cycle budgets give
conditional cleaning. Allowing an error of one at width four for
the padded four-cycle gives a capped output retaining at least
nine of the original seventeen incidences.

[Integer interval sums](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleIntervals.lean#L9)
· [Exact modular interval test for the cycle](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleIntervals.lean#L90)
· [Cut phases from intervals of reflected centers](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleIntervals.lean#L154)
· [Test for a multiple of the width](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleIntervals.lean#L203)
· [Conditional cleaning on a selected cycle](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleIntervals.lean#L223)
· [Capped cleanup of the padded four-cycle](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleIntervals.lean#L317).

An ordered sequence of selected graphs can solve its local
phase constraints separately if each new graph meets the
earlier union in at most one vertex incident to edges in
both. Translating the new potentials makes the common value
agree and preserves every local difference. After switching
signs, this combines the modular origin choices, including
cycles embedded on subsets of the original rows. A common
sign assignment and error tolerance across the pieces, together
with the sparse repair budget for their union, give a
conditional cleaner.

[Translation across one shared vertex](OnlineReachabilityPreservers/HalfSixShiftedReflectionGraphPieces.lean#L10)
· [Independent potential choices on graph pieces](OnlineReachabilityPreservers/HalfSixShiftedReflectionGraphPieces.lean#L45)
· [Combine modular origin choices](OnlineReachabilityPreservers/HalfSixShiftedReflectionGraphPieces.lean#L66)
· [Separate interval test for an embedded cycle](OnlineReachabilityPreservers/HalfSixShiftedReflectionGraphPieces.lean#L102)
· [Conditional cleaning from local origin choices](OnlineReachabilityPreservers/HalfSixShiftedReflectionGraphPieces.lean#L131).

Choose which opposite comparisons will use the boundary
band. The band is then charged only on their source rows.
Other comparisons keep their individual marginal charges.
For a selected comparison graph with compatible reflected
centers, the numerical budget can be checked before choosing
origins. The four-row example with ten incidences has band
source mass four at width four and tolerance one. Charging
the selected sources lowers the total debit from 22 to 10.
The resulting budget gives a capped half-six-free witness
with at least half the original incidences.

[Choose which comparisons the band covers](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L331)
· [Cost on selected source rows](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedSourceDebit.lean#L11)
· [Comparison with the whole-input charge](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedSourceDebit.lean#L29)
· [Conditional cleaner with reflected centers](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedSourceDebit.lean#L71)
· [Strict reduction in the example](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedSourceDebit.lean#L205)
· [Capped witness for the example](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedSourceDebit.lean#L215).

Fix the cut origins, signs and band width. On each source row,
compare the cost of its band with the sum of the individual
charges of eligible comparisons. If the band is cheaper,
it can handle every eligible comparison from that source.
Ineligible comparisons always contribute their individual
charges. The sum of the rowwise minima and the unchanged
corner charges is exactly the smallest debit among these
choices. This counts erasures through the same upper-bound
formula, and the sparse budget again gives a conditional
half-six cleaner.

[Choose the cheaper charge at each source](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalBandDebit.lean#L46)
· [Exact minimum debit for fixed origins and signs](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalBandDebit.lean#L175)
· [Bound from using every eligible case](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalBandDebit.lean#L196)
· [Conditional cleaning with the minimum debit](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalBandDebit.lean#L207).

Each source row can use its own two-sided boundary tolerance.
Summed over the signed phases, that row contributes its length
times the smaller of the block width and twice its tolerance.
If twice the tolerance reaches the width, every incidence on
the row is marked. Such a row can pay for its chosen comparisons
without the reflected-rank test. Otherwise each chosen
comparison must pass that test at its source tolerance. The
same corner charges and retention inequality give a conditional
half-six cleaner.

[Exact signed phase count with row-specific tolerances](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L99)
· [Every incidence in a saturated band](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L85)
· [Joint cover for row-specific tolerances](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L161)
· [Conditional cleaning with row-specific tolerances](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L267).

For fixed origins and signs, first minimize each source
row’s opposition debit at a prescribed tolerance. Then minimize
over integer tolerances from zero through the first saturated
one, \(\lceil L/2\rceil\). Clamping larger tolerances to that
endpoint preserves every chosen comparison’s eligibility and
preserves the debit. Adding the unchanged corner charges gives
the minimum among all rowwise tolerances and eligible choices.
This bound is at most the optimum with a shared tolerance, and
the same sparse retention inequality gives conditional cleaning.

[Best choice of comparisons at prescribed tolerances](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalRowwiseBandDebit.lean#L51)
· [Exact minimum over all row tolerances](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalRowwiseBandDebit.lean#L146)
· [Comparison with a shared tolerance](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalRowwiseBandDebit.lean#L183)
· [Conditional cleaning at the optimal debit](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalRowwiseBandDebit.lean#L196).

Two disjoint pairs of reversed six-vertex rows give a strict
example. At width seven, use origins (2, 0, 3, 0) and signs
(+, −, +, −) in row order. The minimum repair debit is 72
with separate tolerances and 74 with one shared tolerance,
even when the shared tolerance may use saturation. At the
same factor-fourteen retention target, the rowwise budget
meets the allowance and every shared tolerance exceeds it.
The resulting capped half-six-free witness retains at least
two of the original twenty-four incidences within the
twelve-vertex and twelve-row budgets.

[Original rows exclude all full bridges](OnlineReachabilityPreservers/HalfSixShiftedReflectionRowwiseToleranceExample.lean#L33)
· [Exact rowwise debit of 72](OnlineReachabilityPreservers/HalfSixShiftedReflectionRowwiseToleranceExample.lean#L223)
· [Exact shared-tolerance minimum of 74](OnlineReachabilityPreservers/HalfSixShiftedReflectionRowwiseToleranceExample.lean#L239)
· [Strict budget comparison](OnlineReachabilityPreservers/HalfSixShiftedReflectionRowwiseToleranceExample.lean#L258)
· [Capped output at retention factor fourteen](OnlineReachabilityPreservers/HalfSixShiftedReflectionRowwiseToleranceExample.lean#L276).

For equal clipped spans, the exact one-way crossing charge is the
minimum of the common span, its complement, and the cyclic distance
between the transformed starting residues. The charge is symmetric
between the two directions. With opposite signs and equal rank gaps,
it depends only on the gap and the common reflected rank sum. Once
the upper rank bound reaches the first boundary, band eligibility is
also a residue test on that sum. In a reversed block of length
\(m\), there are exactly \(m-g\) ordered pairs at each positive
gap \(g<m\), so a gap-dependent debit can be summed over gaps.

[Exact equal-span phase count](OnlineReachabilityPreservers/HalfSixShiftedReflectionEqualSpan.lean#L8)
· [Number of pairs at each gap](OnlineReachabilityPreservers/HalfSixShiftedReflectionEqualSpan.lean#L63)
· [Band eligibility for equal sums](OnlineReachabilityPreservers/HalfSixShiftedReflectionEqualSpan.lean#L135)
· [Exact opposite-sign count](OnlineReachabilityPreservers/HalfSixShiftedReflectionEqualSpan.lean#L179)
· [Symmetry of both directed charges](OnlineReachabilityPreservers/HalfSixShiftedReflectionEqualSpan.lean#L202).

For a consecutively reversed block, starting ranks can be absorbed
into the origins for any two signs. With opposite signs, summing
by the rank gap gives the total charge in one direction.
A padded four-cycle of shared blocks gives a concrete application.
The four rows have 133 incidences, degree at most two, and no
half-bridge of any size. The intersection cycle also excludes
three-bridge corners. At width ten the exact per-source debit
is obtained from its two incident blocks. Every comparison in
each block has the same band eligibility.

[Group the charge of a reversed block by rank gap](OnlineReachabilityPreservers/HalfSixShiftedReflectionReversedBlocks.lean#L10)
· [Absorb the starting ranks into the origins](OnlineReachabilityPreservers/HalfSixShiftedReflectionReversedBlocks.lean#L60)
· [Padded four-cycle excludes every half-bridge](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleCases.lean#L61)
· [No three-bridge corner](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleCases.lean#L210)
· [Exact reduction of the source debit](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleCases.lean#L503).

On this four-cycle, the minimum debit over all origins and signs
is 394 with rowwise tolerances and 483 with a shared tolerance.
The rowwise witness uses origins \(0,2,7,9\), alternating signs,
and tolerances \(2,2,1,1\). The shared minimum is attained at
tolerance two. With 69 vertex slots and 40 row slots, the retention
factor ten criterion is satisfied with the rowwise debit.
It gives a half-six-free output retaining at least fourteen incidences
and meeting all four caps relative to its own averages.
This example compares the two repair-debit criteria.

[Exact minimum over rowwise tolerances](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleMinima.lean#L426)
· [Exact minimum over shared tolerances](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleMinima.lean#L455)
· [Capped half-six-free output](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleMinima.lean#L339).

For equal rank gaps, a crossed comparison whose reverse survives
has its first endpoint in a tail band and its last endpoint in a
complementary head band. Either band suffices for that comparison.
The widths are determined by the cyclic displacement, with the
negative phase sign exchanging the sides. Taking independent head
and tail widths on each selected source costs its row length times
their sum, clipped at the block width, across all phases. Exceptional
comparisons and protected corners keep their previous charges.
The sparse cleaning theorem uses this combined debit.

At width ten and corner span zero on the same four-cycle, a head
width of one on every row and tail widths (2, 2, 1, 1) cover every
opposite case at the previously specified origins and signs. The
debit is at most 330. This satisfies the factor-seven criterion and
gives a half-six-free output with at least nineteen incidences,
within the 69 vertex slots and 40 row slots and with all four
output-average caps.

[One-sided coverage for equal gaps](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricBand.lean#L224)
· [Exact head and tail band charge](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricBand.lean#L84)
· [Conditional asymmetric band cleaning](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricBand.lean#L434)
· [Four-cycle debit at most 330](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleAsymmetric.lean#L65)
· [Factor-seven output with at least nineteen incidences](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleAsymmetric.lean#L86).

When the signs are opposite, the two rank errors can also be bounded
independently for comparisons with unequal gaps. The last aligned
boundary at or before the tail-expanded start is the greatest
candidate. It fits exactly when it also meets the head allowance at
the end. Equal head and tail widths admit every original two-sided
band case and give the same debit on the same chosen cases.

[Exact aligned boundary test with independent errors](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricErrors.lean#L67)
· [Asymmetric coverage for reflected ranks](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricErrors.lean#L94)
· [Preserve original two-sided eligibility](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricBand.lean#L290)
· [Same debit at equal widths](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricBand.lean#L391).

For fixed origins and signs, the asymmetric debit can be minimized
row by row. At fixed widths, the source pays the smaller of the band
charge and the sum of its fitted comparison charges, plus the charges
of its exceptional comparisons. Width pairs with sum at most the
block width suffice. Every saturated pair can be replaced by a
whole-block head band at the same charge. The exact minimum is at
most the best symmetric rowwise debit, and satisfies the same
conditional cleaning theorem.

[Best selected cases at fixed widths](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalAsymmetricBandDebit.lean#L62)
· [Exact minimum over row-dependent widths](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalAsymmetricBandDebit.lean#L163)
· [Comparison with symmetric rowwise tolerance](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalAsymmetricBandDebit.lean#L198)
· [Conditional cleaning at the minimum debit](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalAsymmetricBandDebit.lean#L212).

For equal gaps and opposite signs, one residue determined by the
reflected rank sum decides asymmetric band eligibility. The
alternating sum of the four edge residues forces a width cost.
Each of the two pairs of rows across the cycle must pay at least
the cyclic distance of the alternating sum from zero. For the
width-ten padded cycle this distance is five. A full band cover
under alternating signs has debit at least
320, and a choice of origins and widths attains that value. This
bound requires band coverage of every opposite comparison.

[Exact reflected residue test](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricCycleObstruction.lean#L176)
· [Four-cycle width bound](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricCycleObstruction.lean#L118)
· [Sharp alternating full-cover debit bound](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleAsymmetricLower.lean#L224)
· [Full cover at debit 320](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleAsymmetricLower.lean#L252).

On the alternating width-ten cycle, the individually charged
comparisons in a block pay enough to buy its shorter fitting band.
Each source can therefore replace its band and individual repairs
by bands covering both incident blocks, with no greater debit.
The width lower bound and attaining choice give an exact optimizer
minimum of 320 over all origins and alternating signs, with
individual exceptions allowed.

[Exchange individual charges for fitting bands](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricBandExchange.lean#L121)
· [Replace mixed repairs by full coverage](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleAsymmetricOptimal.lean#L68)
· [Lower bound with exceptions](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleAsymmetricOptimal.lean#L105)
· [Exact alternating minimum](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleAsymmetricOptimal.lean#L122).

The width-ten padded cycle has the same minimum of 320 over all origins
and all sign patterns. With nonalternating signs, at least two shared
blocks have equal signs. Each direction of an equal-sign block accounts
for at least 80 units of debit. At narrow widths, that amount comes from
individually charged exceptions. At wide widths, both the band price and
the total individual charge cover 80 per incident equal-sign block. The
attaining choice still uses alternating signs.

[Exceptional debit at narrow widths](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricSameSign.lean#L66)
· [Directional block count](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleAsymmetricAllSigns.lean#L167)
· [Lower bound for all signs](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleAsymmetricAllSigns.lean#L246)
· [Exact padded-cycle minimum](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleAsymmetricAllSigns.lean#L277).

When every comparison has a single exact fitting threshold, group the
comparisons on each source by that threshold. If each group's combined
individual charge can buy its shorter fitting band, there are widths
covering every comparison at the exact minimum mixed repair debit.
Opposite signs and equal rank gaps supply the exact reflected threshold.
For a reversed block of length \(m\ge L\) at width \(L\), with shorter
distance \(d\), the doubled charge from the positive-sign row to the
negative-sign row is \((2m-L)d(L-d)\). This gives a sufficient purchase
test in terms of the whole source row length.

[Finite group exchange](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricBandExchange.lean#L88)
· [Full bands attain the mixed minimum](OnlineReachabilityPreservers/HalfSixShiftedReflectionGroupedAsymmetricBands.lean#L114)
· [Equal-gap reflected comparisons](OnlineReachabilityPreservers/HalfSixShiftedReflectionGroupedAsymmetricBands.lean#L167)
· [Exact charge of a long reversed block](OnlineReachabilityPreservers/HalfSixShiftedReflectionReversedBlocks.lean#L149)
· [Sufficient payment of the shorter band](OnlineReachabilityPreservers/HalfSixShiftedReflectionReversedBlocks.lean#L191).

The same exact block charge holds in either sign direction. A consecutive
reversed block in two actual rows has an injective map from its increasing
rank pairs to the opposite comparisons on the source. All of those pairs
have the block's reflected threshold. If \(2\ell\le(2m-L)(L-d)\), where
\(\ell\) is the source row length, this block alone pays for its threshold
group. Under the equal-gap and opposite-sign hypotheses, one such block
at every realized source threshold suffices to attain the mixed minimum
with full bands.

[Exact block charge in either sign direction](OnlineReachabilityPreservers/HalfSixShiftedReflectionReversedGroupDebit.lean#L35)
· [Payment by an actual reversed block](OnlineReachabilityPreservers/HalfSixShiftedReflectionReversedGroupDebit.lean#L79)
· [Full-band optimum from long reversed blocks](OnlineReachabilityPreservers/HalfSixShiftedReflectionReversedGroupDebit.lean#L165).

For \(r\) retained rows, let \(L=\lfloor3M/p\rfloor\), let \(D\) bound
their maximum degree, and let \(E\) count the chosen per-terminal
incidences for interior returns on overlong closing rows. When
\(3r\le p\), the linked-component packing gives \(q\le p\) pieces
with \(Lq\le Lr+2M\). The combined budget
\(64E+16(Dn+Lr)\le31M\) gives the same retention and four
output-average caps with the linked-component packing.

[Indexed joint charge](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L779)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1131).

At each terminal vertex, consider interior returns with an overlong
closing row. Choose all their closing incidences at that vertex or
all their final incidences there, whichever are fewer. The union
covers every qualifying return and counts the smaller set at each vertex.
The same \(M/64\) allowance applies to this sum, with the previous
packing, budget, and output-average hypotheses.

[Original closing rows](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L67)
· [Original final rows](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L74)
· [Cover using the smaller set per vertex](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L82)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L729)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1080).

Several required corner pairs on a long row can fit in separate pieces.
Form the components generated by those pairs and the whole aligned
chunks within each row. If each component fits the width, the packing
keeps its vertices together and still aligns opposite comparisons.
Combining this packing with the per-terminal cover bound gives
the same output-average caps and retention guarantees \(M/64\)
for indexed rows and \(M/1152\) for distinct nonempty rows.

[Components of aligned chunks and corner pairs](OnlineReachabilityPreservers/HalfFiveLocalPartnerCleaning.lean#L514)
· [Pack the linked components](OnlineReachabilityPreservers/HalfFiveLocalPartnerCleaning.lean#L531)
· [Required bridge corner pairs](OnlineReachabilityPreservers/HalfSixShortThreeRowsTerminalPacking.lean#L193)
· [Half-six terminal packing](OnlineReachabilityPreservers/HalfSixShortThreeRowsTerminalPacking.lean#L279)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L754)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1106).

Under unique intersections, a new half-six bridge after vertex copying
projects to a three-bridge and a directed three-cycle at the same
terminal. All six supporting rows are distinct. The last row of the
projected three-bridge arrives after its river, and the last row of the
cycle arrives before that river. Two weak inequalities on copy ranks at
the terminal make both visits use the same copy. In standard arrival
blocks, it suffices that the first row of the cycle arrives no later than
its last row for every such terminal pattern.

Keep disjoint contiguous path pieces in parent arrival order. Whenever
a reverse comparison survives in a piece of another parent, keep its two
endpoints together within one piece of the first parent. Unique
intersections suffice for this condition. It is then enough to rule out
crossed two-step returns whose common parent also supports an original
full three-bridge. This
comes from a second comparison triangle in each backward opposite-slot
case. The three comparisons around the return give a directed triangle
on three distinct rows.

If the terminal and supporting rows of every full three-bridge avoid
every directed triangle on three distinct rows, both observations
apply. The condition permits shared nonterminal corners. It survives
opposite pruning and restrictions, so a simple half-six-free family of
mass \(M\) with positive budgets and \(M\ge\max(n,p)\) has a cleaned
witness at its own averages. The witness retains \(M/392\) within both
budgets and all four output-average caps. The distinct nonempty variant
assumes \(M\ge n\) and retains \(M/7056\) with the same caps.
[Terminal collision](OnlineReachabilityPreservers/HalfSixTerminalRanks.lean#L14)
· [Copy-rank test](OnlineReachabilityPreservers/HalfSixTerminalRanks.lean#L103)
· [Standard copy blocks](OnlineReachabilityPreservers/HalfSixTerminalRanks.lean#L141)
· [Exact test at a chosen width](OnlineReachabilityPreservers/HalfSixTerminalBlockTest.lean#L176)
· [Crossed returns whose parent supports a three-bridge](OnlineReachabilityPreservers/CyclicSplits.lean#L1222)
· [Condition on original triangles](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L49)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L328)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L374).

The overlap test can be enforced by deleting only selected incidences.
Find each strict comparison step \(v\to w\) on a directed triangle
on three distinct rows. Omit \(v\) from the step's row if \(v\) is the
terminal of a full three-bridge in the family being repaired or if
that row supports such a bridge. A surviving overlap would still use
one of those sources.
For simple rows, the loss equals the number of distinct omitted
incidences. Thus the same occurrence is charged once even if
many triangles use it.

Apply this filter after opposite pruning. Let \(M\) be the original
mass, \(K\) the pruned mass and \(C\) the number of charged sources in
the pruned family. With \(9M+16C\le16K\), the two width splits and
quadratic trimming retain \(M/104\) with both original budgets and all
four starting-average caps. The indexed input has simple half-six-free
rows, positive budgets and \(M\ge\max(n,p)\). For distinct nonempty simple
half-six-free input with positive budgets, \(M\ge n\) suffices for a distinct
nonempty witness. The same \(M/104\) guarantee holds for any supplied
unique-intersection sublist repair with the triangle condition and mass
at least \(9M/16\).
[Selected source incidences](OnlineReachabilityPreservers/HalfSixTriangleRepair.lean#L30)
· [Overlap elimination](OnlineReachabilityPreservers/HalfSixTriangleRepair.lean#L64)
· [Exact charge](OnlineReachabilityPreservers/HalfSixTriangleRepair.lean#L94)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixTriangleRepair.lean#L137)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixTriangleRepair.lean#L165).

It suffices for a supplied repair to retain \(13M/24\) of the original mass. If
its nonempty rows use at most \(p/2\) labels, \(5M/12\) suffices.
For \(M>8\max(n,p)\), each rounded width times its budget is at least
\(31M/8\). When the repaired row count is at most \(p/2\), all width
pieces fit the original row budget without cropping. Peeling charges
the actual piece count. The cleaner retains at least \(M/288\) with
both budgets and all four starting-average caps. The low-mass
construction covers \(M\le8\max(n,p)\).

For the canonical filter, the two tests are \(13M+24C\le24K\), or
\(5M+12C\le12K\) with at most half the original row budget occupied.
Both deletion steps preserve each nonempty row label. The second
canonical charge test therefore applies when the indexed input already
uses at most half its row budget. A supplied sublist repair can meet its
second mass test after dropping entire rows. For canonical repair on
nonempty input with a positive row budget, the first test is equivalent
to the combined predicate.

If \(q\) original rows are nonempty, opposite pruning keeps at least
\((M+q)/2\). It therefore suffices that \(M+24C\le12q\), or that
\(12C\le M+6q\) with the same smaller row support. If the pruned
rows already satisfy the triangle condition, \(C=0\). Mean length
at most twelve on the nonempty original rows then suffices. As in
the preceding theorem, the indexed input has simple half-six-free
rows, positive budgets and \(M\ge\max(n,p)\). The literal input is
distinct and nonempty, so \(M\ge n\) suffices under the same bridge
and repair hypotheses.
[Two trimming bounds](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L926)
· [Indexed supplied repair](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L74)
· [Canonical charge tests](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L92)
· [Nonempty labels survive](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L256)
· [Test on nonempty input](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L276)
· [Credit for surviving rows](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L154)
· [Indexed mean-length result](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L197)
· [Literal mean-length result](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L214)
· [Literal supplied repair](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L289).

Both support tests apply to an interval-safe repair. Restricting the arrival
order to the nonempty rows preserves the two interval tests. In particular,
trimming a row cover of the interval obstructions works if its total tail
cost satisfies either budget above, counting at most \(q\) nonempty rows after
repair. The resulting witnesses keep at least \(M/288\).
[Interval-safe support tests](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L30)
· [Indexed interval row cover](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L326)
· [Distinct nonempty interval row cover](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L375).

The same one-sided arithmetic applies to a repair on at most \(n/2\)
actually occupied vertices. Remove unused labels and empty rows without
losing incidences. For \(M>8\max(n,p)\) and repaired mass \(R\), the
split uses at most \(v+\lfloor R/D\rfloor\le n\) vertex copies, where
\(v\) is the occupied vertex count and \(D=\lfloor4M/n\rfloor\).
At the trimming stage, keep all vertex labels, including empty
block labels, and crop only the row pieces. If \(R\ge5M/12\), the
quadratic trim and the original peeling costs leave \(M/288\) with the
original budgets and all four caps. Peeling can remove vertices and
rows.
For the canonical repair, the additional test is \(5M+12C\le12K\)
with the occupied vertex bound, where \(K\) is the pruned mass before
the triangle deletion of charge \(C\). The vertex test can be
used with distinct nonempty input. The ordinary mass and sparse-row
tests remain available.
[One-sided score](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L953)
· [Keep all split vertices](OnlineReachabilityPreservers/FrozenVertexSupportTrimming.lean#L14)
· [Canonical predicate](OnlineReachabilityPreservers/HalfSixTriangleVertexBudgets.lean#L60)
· [Indexed charge result](OnlineReachabilityPreservers/HalfSixTriangleVertexBudgets.lean#L71)
· [Distinct nonempty charge result](OnlineReachabilityPreservers/HalfSixTriangleVertexBudgets.lean#L103).

Terminal disjointness can be replaced by an arrival test. The test
checks a full three-bridge and an attached directed three-cycle with
six distinct rows. Read the cycle starting at the shared terminal.
The last cycle row lies before the river of the full bridge. For every
such pattern, the first cycle row must arrive no later than the last
cycle row. That order suffices for the standard
vertex blocks. Supporting rows of full three-bridges still avoid all
directed triangles on three distinct rows, so the path blocks avoid
the crossed returns. The combined condition is inherited under an
arrival-order embedding and strict comparison projection. It suffices
to test the opposite-pruned family. The retained mass is at least
\(M/392\) for indexed rows and \(M/7056\) for distinct nonempty rows,
with both original budgets and all four output-average caps. The
input is simple and half-six-free with positive budgets, and
\(M\ge\max(n,p)\) for indexed or \(M\ge n\) for distinct nonempty input.
[Combined condition](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L157)
· [Hereditary condition](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L190)
· [Both width splits](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L269)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L315)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L360).

The path-cut proof further limits the row condition. When a
half-six bridge would repeat an original row at opposite slots, the
backward comparison on that row determines an interval. At the first
two opposite-slot pairs, an arc of a full three-bridge lies strictly
inside the interval. At the final pair, the river of a full
three-bridge starts before its left endpoint and ends strictly inside.
Both witnesses use the same row. The condition excludes only these
configurations on directed three-row cycles. Restriction and vertex
copying preserve the condition. The terminal arrival test continues
to apply to six distinct rows. At the same input scope the new test on
opposite-pruned rows gives output-average retention of \(M/392\) for
indexed rows and \(M/7056\) for distinct nonempty rows, within both
original budgets. The five-row example shares a supporting row with
the bridge and the cycle occurring at separate intervals. It excludes
half-bridges at every size and both splits preserve cutoff six at every
width. The unrestricted cutoff-six result remains open.
[Interval definition](OnlineReachabilityPreservers/CyclicSplits.lean#L1093)
· [Opposite-slot proof](OnlineReachabilityPreservers/CyclicSplits.lean#L1119)
· [Hereditary condition](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L128)
· [Both width splits](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L232)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L291)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L342)
· [Original half exclusion](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L416)
· [Shared-row example](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L496).

A full three-bridge and a directed triangle form a mixed pair if they
share the full bridge's terminal vertex or a supporting row. A set of
deleted incidences can meet either endpoint of any comparison in
either member of the pair. In simple rows a comparison survives exactly
when both its endpoints remain on that row. Thus a deletion meets every
mixed pair exactly when the retained rows satisfy triangle separation.
The source deletion already gives a cover. Minimizing over all covers
of actual incidences can only reduce its charge.

Apply the cover on the rows after opposite pruning. If \(K\) is the
pruned mass and \(C\) counts deleted incidences actually on those rows,
the retained mass is \(K-C\). If \(13M+24C\le24K\), or if
\(5M+12C\le12K\) and either remaining support uses at most half its
original budget, there is an \(M/288\) witness at the four original
caps within the original budgets. Each support bound uses the rows
retained by the chosen cover. A cover exists for every finite family.
The unrestricted original-average cleaning statement remains open.
[Cover equivalence](OnlineReachabilityPreservers/HalfSixTriangleCover.lean#L34)
· [Canonical cover cardinality](OnlineReachabilityPreservers/HalfSixTriangleCover.lean#L88)
· [Minimum cover](OnlineReachabilityPreservers/HalfSixTriangleCover.lean#L107)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixTriangleCover.lean#L127)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixTriangleCover.lean#L172).

Three disjoint thirteen-vertex blocks are visited in succession in
four rows. Each block appears once forward and once reversed. Each of
the two middle rows joins a reversed block to the following forward
block. For every choice of river, an integer height decreases strictly
along the river comparisons and is nondecreasing on every other row.
This rules out full bridges at every size. The original mass is 78.
Opposite pruning keeps the forward blocks and the least vertex of each
reversed block, giving mass 42. Any further erasure on at most two rows
retains at most 28 incidences. Any further erasure on at most nineteen
vertices retains at most 22, since only three vertices can have degree
two after pruning. These bounds rule out all three cover budget tests.
The empty set covers every mixed pair and the separate low-mass cleaner
supplies an original-average witness of mass at least \(78/8\).
[All-size exclusion](OnlineReachabilityPreservers/HalfSixTriangleCoverLimits.lean#L40)
· [Exact pruning](OnlineReachabilityPreservers/HalfSixTriangleCoverLimits.lean#L85)
· [Pruned counts](OnlineReachabilityPreservers/HalfSixTriangleCoverLimits.lean#L118)
· [Three failed budget tests](OnlineReachabilityPreservers/HalfSixTriangleCoverLimits.lean#L127)
· [Empty cover and alternate witness](OnlineReachabilityPreservers/HalfSixTriangleCoverLimits.lean#L196).

The incidence graph also controls repeated copies of a row template.
Give each support a relabeled template by an injective vertex map,
keeping the template's row order consecutively. With girth above
\(2k\), every bridge of size at most \(k\) stays within the support of
its river, so a simple full-\(k\)-free template gives full exclusion
through \(k\). With girth above four, two supports have at most one
common vertex. An opposite comparison therefore comes from the same
support. Induction on the global arrival index shows that the actual
opposite pruning equals pruning the template first and then relabeling.
[Support intersections](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1380)
· [Full exclusion](OnlineReachabilityPreservers/HighGirthSupportTemplate.lean#L105)
· [Pruning equivalence](OnlineReachabilityPreservers/HighGirthSupportTemplate.lean#L135).

The four-row chain also limits the cover budget tests in the dense
regime. Use the finite reduced-word supports of size 39 with girth
above twice the prescribed cutoff, taking a cutoff of at least six.
The construction has \(n\) supports and \(n\) vertices, with each vertex
in 39 supports. Put one chain in each support. There are \(4n\) original
rows and mass \(78n\), which is greater than eight times either budget.
The original rows are distinct, nonempty, simple and full-bridge-free
through the chosen cutoff. Opposite pruning is local to the supports
and leaves mass \(42n\). The pruned system still has an empty cover.

After an arbitrary erasure, at most \(2n\) occupied rows carry at most
\(28n\) incidences. At most \(n/2\) vertices carry at most
\(39n/2+3n\). Each support contributes one incidence per vertex in its
forward blocks and one more at each of the three block minima. Both
support bounds are below \(5M/12\), and the total-mass test already
fails at zero charge. Keeping every forward block gives \(3n\) distinct simple
nonempty rows of length 13 and vertex degree 39. This witness has
mass \(39n\), stays within the original budgets and meets the four
original-average caps with full bridge exclusion at the same cutoff.
[Dense obstruction and separate witness](OnlineReachabilityPreservers/HalfSixDenseCoverLimits.lean#L43).

The output-average cleaner accepts any supplied half-six repair of
mass at least \(M/r\) with unique intersections and the terminal
arrival and row conditions. When its mass reaches both starting
budgets, use that mass in the rectangle and width construction.
Otherwise, use the low-mass construction at the larger starting
budget. The indexed result retains \(M/(392r)\) and the distinct
nonempty result retains \(M/(7056r)\), with both original budgets
and all four output-average caps. The starting rows are simple and
half-six-free, with positive budgets and \(M\ge\max(n,p)\) for indexed
input or \(M\ge n\) for distinct nonempty input.

For any mixed-triangle cover chosen after opposite pruning, use the
pruned mass \(K\) and count the actual erased incidences \(C\).
Then \(M+rC\le rK\) gives the needed retained mass. The output caps
apply at this scale with no restriction on the size of either
occupied support. A uniform repair fraction for every half-six input
remains a separate step toward unrestricted output-average cleaning.
[Rectangle rule](OnlineReachabilityPreservers/HalfSixRepairOutputAverage.lean#L12)
· [Arrival and row conditions](OnlineReachabilityPreservers/HalfSixRepairOutputAverage.lean#L124)
· [Indexed cover test](OnlineReachabilityPreservers/HalfSixRepairOutputAverage.lean#L175)
· [Distinct nonempty cover test](OnlineReachabilityPreservers/HalfSixRepairOutputAverage.lean#L198).

For a supplied repair by successor classes, choose one candidate successor
per label and keep one class per row after opposite pruning. Keep only
labels with a strict comparison to their assigned successor. When
compared labels have the same strict successor and use different
witness rows to reach it, a comparison in the wrong direction would
give a forbidden half-three bridge. When the witness rows coincide,
unique intersections place the comparison in that witness row. Its
position increases there. The rank thus excludes directed comparison
cycles in the retained rows, including the triangles used by the
half-six interval repair. The indexed and distinct nonempty results
keep factor \(392r\) and \(7056r\) respectively when the repair keeps at least
\(M/r\) of the original mass.
[Common-successor order](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L18)
· [Increasing rank on retained rows](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L67)
· [Indexed class repair](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L107)
· [Distinct nonempty class repair](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L324).

The single-successor mass sums to
\(\sum_u d(u)|\operatorname{Succ}(u)|\), where \(d\) and
\(\operatorname{Succ}\) are computed on the pruned rows. Multiplying
this sum by \(r\) must cover \(Mn\) for the weighted test. The
unweighted outdegree sum is also exactly
\(\sum_i\binom{|P_i|}{2}\) on those rows. This gives a test in
terms of pruned widths and a degree floor for labels with a strict
successor. These are sufficient premises for the repair. The
unrestricted constant-fraction existence claim remains open.
[Strict comparison count](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L178)
· [Weighted mass identity](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L208)
· [Weighted successor test](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L255)
· [Comparison density and degree floor](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L284).

A strict rank protects any half-bridge size against both prescribed splits.
Each detour would project to a strictly increasing sequence of ranks,
so no two projected labels coincide. Contiguous pieces on the same parent
are strictly separated by rank, so the existing shortening lemma keeps
the parent of the last arc. This gives the output-average repair for
successor classes at any half cutoff of at least three. A strict rank
also rules out every directed precedence cycle. If the repair retained
at least \(17M/18\), the checked width and degree fitting rule gives an
\(M/32\) witness with the starting averages in either mode.
[Preservation under both splits](OnlineReachabilityPreservers/SuccessorRankCleaning.lean#L14)
· [Indexed successor-class witness](OnlineReachabilityPreservers/SuccessorRankCleaning.lean#L77)
· [Distinct nonempty successor-class witness](OnlineReachabilityPreservers/SuccessorRankCleaning.lean#L107)
· [No precedence cycles](OnlineReachabilityPreservers/SuccessorRankCleaning.lean#L129)
· [Starting-average cleaning after an increasing repair](OnlineReachabilityPreservers/SuccessorRankCleaning.lean#L154).

The successor-class method cannot alone give the unrestricted mass
guarantee. If two labels in a row both precede an assigned successor
outside that row, their two witness rows and the comparison in the
original row form a full three-bridge. In rows that contain the
successor, every other retained label is counted at most once by
unique intersections. At most one successor incidence per row is
left to count on those rows. The bound \(n+p\) then applies even if one allows the
successor itself into its class. The prime moment examples satisfy
the cleaning caps already, so they establish a limit on this repair.
[Incidence cap](OnlineReachabilityPreservers/SuccessorClassCapacity.lean#L15) · [Dense regular examples](OnlineReachabilityPreservers/SuccessorClassCapacity.lean#L110).

The full-three repair instead targets each full three-bridge. Once
parallel comparisons have been removed, an erasure gives full
three-bridge exclusion exactly when it hits one of the six endpoint
incidences of every full three-bridge present before that erasure. A sufficient mask hits the
two terminal incidences on the river and last arc. Their pair has
size two because the rows are distinct. Taking the union of a
maximum disjoint packing provides such a mask on occupied pruned
cells. Counting the erased cells gives \(K-2B\) as a lower bound
for retained mass when at most \(B\) pairs pack. The conditional
repair also works with any supplied full-three-free sublist family
that meets its mass requirement.
[Exact cover test](OnlineReachabilityPreservers/HalfSixFullThreeRepair.lean#L70) · [Terminal pair packing](OnlineReachabilityPreservers/HalfSixFullThreeRepair.lean#L151) · [Repair after full three-bridge removal](OnlineReachabilityPreservers/HalfSixFullThreeRepair.lean#L13) · [Indexed witness](OnlineReachabilityPreservers/HalfSixFullThreeRepair.lean#L169) · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixFullThreeRepair.lean#L211).

The terminal pairs can be restricted to three-bridges that participate
in a backward terminal pattern or a return interval on a shared row.
These pairs still suffice to cover all half-six interval obstructions.
The same charge and output-average factors apply with the packing
bound for this smaller family.
[Relevant pair packing](OnlineReachabilityPreservers/HalfSixRelevantTerminalPairs.lean#L54) · [Indexed witness](OnlineReachabilityPreservers/HalfSixRelevantTerminalPairs.lean#L80) · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixRelevantTerminalPairs.lean#L102).

The cycle side of each of these patterns also supplies a three-cell
set, one starting incidence for each triangle comparison. A maximal
disjoint packing of these sets gives a cover by taking its union.
If the indexed retention bound with factor \(392r\) fails, each side
has a pairwise disjoint packing. With pruned mass \(K\), their
unions have an intersection of size \(J\) satisfying \(rK<2M+rJ\).
The common incidences serve as both bridge terminals and cycle starts.
[Cycle-start cover](OnlineReachabilityPreservers/HalfSixRelevantCycleStarts.lean#L91) · [Common-incidence bound](OnlineReachabilityPreservers/HalfSixRelevantCycleStarts.lean#L111).

For any fixed interval witness pair in a unique-intersection family,
the terminal pair and the three cycle-start incidences are disjoint.
The backward terminal pattern uses separate rows. For the shared
return-interval pattern, a common terminal-start incidence would
exclude a shared return interval between that bridge and that cycle.
The resulting five-incidence sets give a cover of size at most
\(5B\) when every disjoint packing of them has at most \(B\) sets.
The post-pruning condition \(M+5rB\le rK\) then gives the same
indexed and distinct nonempty output-average guarantees.
[Disjoint projections](OnlineReachabilityPreservers/HalfSixCommonRoleSeparation.lean#L110) · [Five-incidence sets](OnlineReachabilityPreservers/HalfSixCommonRoleSeparation.lean#L141) · [Projected packing cover](OnlineReachabilityPreservers/HalfSixCommonRoleSeparation.lean#L181) · [Indexed witness](OnlineReachabilityPreservers/HalfSixCommonRoleSeparation.lean#L211) · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixCommonRoleSeparation.lean#L233).

A second projection assigns two occupied incidences to each interval
test. A backward terminal pattern gives two occurrences of its
terminal label. A shared return interval gives the cycle start
and the end of the bridge comparison on the shared row. Hitting
these pairs suffices for the interval cover. If their matching
number after opposite pruning is at most \(B\), an occupied mask
costs at most \(2B\) incidences. With original mass \(M\) and pruned
mass \(K\), the condition \(M+2rB\le rK\) gives indexed factor \(392r\)
and distinct nonempty factor \(7056r\) at the output averages.
[Row and column pairs](OnlineReachabilityPreservers/HalfSixRowColumnPairs.lean#L41) · [Matching cover](OnlineReachabilityPreservers/HalfSixRowColumnPairs.lean#L119) · [Indexed witness](OnlineReachabilityPreservers/HalfSixRowColumnPairs.lean#L138) · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixRowColumnPairs.lean#L160).

A product coloring supplies another cover. Choose proper cell colorings
with \(a\) colors on the row-edge graph and \(b\) on the column-edge graph.
Adjacent cells differ in at least one coordinate of the product color. Keeping
a largest class retains at least a \(1/(ab)\) fraction of the pruned
mass. The output-average factors relative to the original mass are
\(784ab\) for indexed rows and \(14112ab\) for distinct nonempty rows.
[Largest product color class](OnlineReachabilityPreservers/HalfSixRowColumnColoring.lean#L12) · [Indexed witness](OnlineReachabilityPreservers/HalfSixRowColumnColoring.lean#L67) · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixRowColumnColoring.lean#L112).

The color counts can also vary by row and by label. For local counts
\(a_i,b_x\), choose weights \(q_i,w_x\) with \(a_i q_i\le Q\) and
\(b_x w_x\le W\), where \(Q,W\) are positive. Choose a largest
weighted class in each row, then a largest remaining class in each
column. For \(S=\sum_{(i,x)}q_iw_x\) over the pruned incidences, the
surviving mass is at least \(S/(QW)\). If \(QWM\le r S\), the
indexed and distinct nonempty factors are \(392r\) and \(7056r\).
[Weighted color selection](OnlineReachabilityPreservers/HalfSixWeightedRowColumnColoring.lean#L28) · [Indexed witness](OnlineReachabilityPreservers/HalfSixWeightedRowColumnColoring.lean#L153) · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixWeightedRowColumnColoring.lean#L200).

After an initial occupied erasure on the pruned rows, form the actual
pair graph again. Even a pair with both endpoints still present can
disappear if every witnessing pattern loses a comparison. If the residual
has \(K_0\) cells and at most \(D K_0\) distinct projected pairs, an
independent set keeps at least \(K_0/(2D+1)\) cells. The two erasures
compose into a cover on the pruned rows. If \(M\le c K_0\), the
indexed and distinct nonempty output-average factors are
\(392c(2D+1)\) and \(7056c(2D+1)\), within both original budgets.
With an empty initial erasure, opposite pruning permits \(c=2\).
[Projected pair count](OnlineReachabilityPreservers/HalfSixResidualPairDensity.lean#L15) · [Residual pair cover](OnlineReachabilityPreservers/HalfSixResidualPairDensity.lean#L31) · [Indexed witness](OnlineReachabilityPreservers/HalfSixResidualPairDensity.lean#L64) · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixResidualPairDensity.lean#L104)

On simple rows, erasure cannot introduce projected pairs. Its
recomputed graph is a subgraph of the original graph induced on
surviving cells. The recomputed graph is empty exactly when the
erasure is an interval cover. The inclusion can be strict on a
half-bridge-free family. In the five-row prefix example, erasing
row 1's incidence at label 4 breaks the sole full three-bridge.
The original pair on row 2 at labels 1 and 2 survives as two occupied
cells, and the recomputed graph is empty.
[Subrows](OnlineReachabilityPreservers/HalfSixProjectedPairMonotonicity.lean#L15) · [Induced graph bound](OnlineReachabilityPreservers/HalfSixProjectedPairMonotonicity.lean#L42) · [Empty graph](OnlineReachabilityPreservers/HalfSixProjectedPairMonotonicity.lean#L56) · [Exact cover test](OnlineReachabilityPreservers/HalfSixProjectedPairMonotonicity.lean#L83) · [Strict five-row example](OnlineReachabilityPreservers/HalfSixProjectedPairMonotonicity.lean#L98)

The weaker cover tests a shared terminal only on a compatible
six-row pattern whose first cycle row arrives after the last. It
still tests every supporting row overlap. A cover may delete any
comparison endpoint in either part of a tested pattern. On simple
rows this cover is equivalent to the terminal arrival and row
conditions after erasure. Its minimum charge is at most the
canonical source charge. In the six-row example, the two triangles
share terminal two and the cycle leaves on the first row and returns
on the third. The original family excludes all half-bridges. The
empty set passes the arrival-sensitive test, while the mixed-pair
cover requires an erasure.

For an arrival-sensitive cover on the opposite-pruned family, the
same exact \(M+rC\le rK\) inequality gives retention \(M/(392r)\) for
indexed rows or \(M/(7056r)\) for distinct nonempty rows at output
averages, with both original budgets. The indexed original row
hypotheses remain simplicity, half-six exclusion, positive budgets
and \(M\ge\max(n,p)\). For distinct nonempty original rows, \(M\ge n\)
suffices.
[Arrival-sensitive cover](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L18)
· [Minimum charge](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L145)
· [All-size example](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L362)
· [Comparison of the empty covers](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L396)
· [Exact erasure accounting](OnlineReachabilityPreservers/HalfSixRepairOutputAverage.lean#L155)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L164)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L187).

The interval-sensitive cover keeps the backward-terminal test and
only tests shared rows with the specific arc or river interval used in
the path-cut proof. It may erase any comparison endpoint on either
triangle. If all of those endpoints remain, the comparisons certifying
the hazard also remain because their endpoints are among the same
incidences on the common row. Thus the test is equivalent to the
terminal and interval conditions after erasure. A minimum supported
interval-sensitive cover costs at most every supported arrival-sensitive
cover. The five-row example with separated comparison intervals admits
an empty cover, while the test that hits every shared row requires
positive charge. After opposite pruning, the same exact inequality
\(M+rC\le rK\) yields indexed retention \(M/(392r)\) or distinct nonempty
retention \(M/(7056r)\), with both original budgets and all four output
caps. A uniform retained fraction remains open.
[Interval-sensitive cover](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L26)
· [Erasure equivalence](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L137)
· [Minimum supported charge](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L212)
· [Exact retained-mass rule](OnlineReachabilityPreservers/HalfSixRepairOutputAverage.lean#L87)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L235)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L258)
· [Five-row cover gap](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L421).

The exact rounded-width test gives original-average caps as well.
Let \(D=\lfloor4M/n\rfloor\), \(L=\lfloor4M/p\rfloor\), and let
\(W=K-C\) be the mass after pruning and the interval cover erasure.
The losses from trimming degree and path blocks are separately at
most \(\lfloor W^2/(4Dn)\rfloor\) and
\(\lfloor W^2/(4Lp)\rfloor\). If \(W\) pays those two charges,
\(M/2\) for original lower-cap peeling and \(M/r\) for retention,
the cleaned witness keeps both original budgets and all four frozen
caps. The literal transfer uses \(r\ge8\). The dense family above has
\(D=312,L=78\) and \(W=42n\) at empty deletion. Its new test pays
\(r=512\) while every erasure fails the three prior fixed tests.
The separate half-mass witness for that family remains available.
This charge condition is a sufficient test for the original caps.
[Exact trim charge](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L468)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L52)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L80)
· [Dense test instance](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L181).

The lower-cap peeling charge can use integer removals. A vertex
below its original lower cap has degree at most
\(\lfloor(M-1)/(4n)\rfloor\), and a row below its cap has length at most
\(\lfloor(M-1)/(4p)\rfloor\). The integer peeling bound multiplies
these thresholds by the vertex and row counts of the chosen rectangle.
The two original budgets then give an upper bound on that charge.
This applies to any admissible factor-four width split and enforces
all four original caps at the requested retention. After an
interval erasure, the half-six result uses the exact retained mass.
For the same dense family with no erasure, the two integer thresholds
are 19 and 4. The peeling allowance is \(35n\), so the rounded-width
construction now pays for retention \(M/19\) with both original
budgets and all four original-average caps.
[Integer peeling](OnlineReachabilityPreservers/FrozenRoundedWidthTrimming.lean#L12)
· [Caps on the rectangle](OnlineReachabilityPreservers/FrozenRoundedWidthTrimming.lean#L61)
· [Generic width trim and peel](OnlineReachabilityPreservers/FrozenRoundedWidthTrimming.lean#L135)
· [Indexed half-six witness](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L110)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L138)
· [Dense test instance](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L234).

At half cutoff six, take simple input with positive budgets at most
\(M\). Supply reverse-partner covers on the original rows of total
size \(b\), and an interval-triangle incidence cover on the opposite-pruned
rows whose actual erasure costs \(c\). Then \(L=\max(0,M-b-c)\)
lower-bounds the remaining mass. Let \(A\)
and \(B\) be the integer trim denominators \(4n\lfloor4M/n\rfloor\)
and \(4p\lfloor4M/p\rfloor\), and let \(C\) be the lower-cap charge.
The strict test \(CAB+L^2(A+B)<LAB\) pays both rounded crop losses
and the exact lower-cap charge. Enough mass for a positive block
suffices because disjoint copies retain at least \(M/8\), with both
original budgets and all four original caps. The test also gives a
distinct nonempty witness from distinct nonempty input. The general
half-six cleaning statement remains open.
[Charge from a lower mass bound](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L15)
· [Integer charge test](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L56)
· [Indexed combined-cover witness](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L132)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L162).

The exact rounded charges can also be checked at only the lower
mass \(L\) and its successor \(L+1\), using the successor only if
\(L<M\). Passing these checks is equivalent to paying the strict
charge at every integer mass between \(L\) and \(M\). A gap of
\(d\ge2\) allows each rounded width charge to grow by at most
\(\lceil d/6\rceil\), and twice that bound is at most \(d\).
Both floor terms can jump at the first step, which is why the
successor check matters. The continuous charge test implies both
integer checks. With the same two covers at half cutoff six, the
integer checks give at least \(M/8\) within both original budgets
and all four original caps.
[Exact two-mass criterion](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L205)
· [Continuous test implies both checks](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L234)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L259)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L287).

For simple half-six-free input, a single deletion set on the original
paths can hit a corner of every four-incidence rectangle formed by
rows sharing two vertices, and cover the interval-triangle conflicts.
After erasure, any two rows share at most one vertex and the interval
split tests hold. Each erased incidence is counted once. At half cutoff six,
with positive original budgets at most \(M\), the exact positive
trim and peeling margin gives retention at least \(M/8\) with the
four original-average caps. If the joint erasure leaves at least
\(M/r\), measuring caps at the witness's own averages instead gives
retention at least \(M/(392r)\) for indexed rows and
\(M/(7056r)\) for distinct nonempty rows. Both use the original budgets.
[Joint incidence cover](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L14)
· [Unique intersections and safe intervals](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L21)
· [Original averages](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L46)
· [Distinct nonempty original averages](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L101)
· [Output averages](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L79)
· [Distinct nonempty output averages](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L122).

For every finite half-bridge cutoff at least six, a dense family of
distinct nonempty simple rows separates the two rounded sufficient
tests. One increasing row and four reversed blocks on each high-girth
support give \(101n\) incidences within budgets \(n,5n\). Canonical
opposite pruning leaves \(53n\) and its trim and peeling charge is
at least \(53n\). A joint mask leaves \(56n\), strictly above that
mass's charge. The supports confine any directed comparison triangle
on distinct rows to one template, which has none. The joint cover
therefore gives a distinct nonempty witness at cutoff six with mass
between \(M/8\) and \(M\) and all four original-average caps inside
both original budgets. The failed pruning test establishes a
limitation of that sufficient criterion.
[Dense separation and witness](OnlineReachabilityPreservers/HalfSixDenseJointCover.lean#L304)
· [Exact template masses](OnlineReachabilityPreservers/HalfSixDenseJointCover.lean#L250)
· [Girth confines directed triangles](OnlineReachabilityPreservers/HighGirthJointIncidenceCover.lean#L12)
· [Lift the joint mask](OnlineReachabilityPreservers/HighGirthJointIncidenceCover.lean#L163).

For a simple template of paths with a local joint cover, lift the
same mask along supports of girth greater than six. Repeated
intersections stay within a support. A three-bridge and a directed
triangle sharing a row also lie within a single support, so the local
return-interval check suffices for every shared row. The lifted mask
is a cover exactly when the following condition holds in the erased
template. If a rooted directed triangle on an earlier support shares
its root with a three-bridge terminal on a later support, the first
cycle row must be no later than the last. The two local orderings and
the embeddings determine this test. Two copies of the benign
six-row example glued at one vertex have an acyclic support graph.
They remain half-bridge-free at all cutoffs, but their empty local
masks fail to cover a backward cross-support terminal pattern.
[Shared-row transfer](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L304)
· [Exact terminal-role criterion](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L495)
· [Two-copy counterexample](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L913).

Supports may carry different numbers and shapes of rows. Each row
lies in its assigned support. Above support incidence girth four,
unique row intersections are equivalent to unique intersections within
each support. Above six, interval-triangle safety is equivalent to
local safety together with the cross-support terminal arrival condition.
For simple original rows, these are the exact tests on the rows left
by any single joint incidence mask. Local row order is inherited from
the overall arrival order, which may interleave supports. When ownership
is monotone in that order, the cross-support test can be written using
bridges and cycles from the two local families. Above twice a prescribed
cutoff, both half and full bridge exclusions are equivalent to the
corresponding exclusions on each support.
[Exact joint-mask criterion](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L215) · [Unique intersections by support](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L194) · [Interval safety by support](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L71) · [Ordered support roles](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L141) · [Half-bridge exclusion by support](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L109) · [Full-bridge exclusion by support](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L125).

If no vertex of the erased template is both a full three-bridge
terminal and a backward cycle root, one extra label per conflicting
ambient vertex suffices. Move terminal occurrences at those vertices
to the extra labels. The projection is injective on support-incidence
edges, so the original support girth is preserved as a lower bound.
The resulting embedding lifts the same local joint mask. Any
projected refinement that satisfies the terminal-role test and retains
a label over each original vertex needs at least this many total
labels, since a conflicting pair needs two labels in its fiber.
The two-copy example is repaired by increasing the vertex budget
from nine to ten and keeps all paths and every finite half-bridge cutoff.
[Refinement with one duplicate per conflict](OnlineReachabilityPreservers/HighGirthTerminalRefinement.lean#L179) · [Minimum vertex budget](OnlineReachabilityPreservers/HighGirthTerminalRefinement.lean#L147) · [One-label repair](OnlineReachabilityPreservers/HighGirthTerminalRefinement.lean#L208).

The exact budget also allows a vertex of the erased template to play
both roles. At an original vertex, draw a conflict from an earlier
owner with a backward cycle rooted there to a later owner with a full
three-bridge ending there. A vertex with no conflict keeps one label. Otherwise,
the first root owner, the last terminal owner, and the owners with
both an incoming and an outgoing conflict all need different labels.
Ranking the internal owners in arrival order and reserving the first
and last labels supplies exactly that many copies. Summing the label
counts gives the least budget among refinements that project onto
all original labels and lift the same local joint mask at support
girth greater than six. With disjoint local roles the formula reduces
to one extra label per conflicting vertex. For a simple local template
that is half-bridge-free through cutoff \(k\), support girth greater
than \(2k\) transfers that half-bridge exclusion to the refinement.
[Label count](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L172)
· [Lift the joint mask](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L275)
· [Sharp budget](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L296)
· [Disjoint roles](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L353)
· [Preserve half-bridge exclusion](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L363).

Return the ranked repair to the original vertex labels by retaining
one copy per vertex. Select the copy of greatest degree in the erased
family. This choice gives sublists of the original rows, unique
intersections and safe return intervals and terminal arrivals. If
\(d_v\) copies belonged to original vertex \(v\), its refined incidence
mass after mask erasure is at most \(d_v\) times its surviving degree.
Summing this bound controls the loss using the exact fiber counts.
With at most \(d\) copies at each vertex and local retention at least
\(1/r\), the indexed witness retains at least \(M/(392rd)\) and the
distinct nonempty witness retains at least \(M/(7056rd)\), with all
four caps measured at the output averages. The copy bound is at most
the number of owners when positive, and at most two with disjoint
terminal roles in the erased template. Both witnesses require a
simple template with a supplied local joint cover, support girth
greater than six, and half-six exclusion for the original glued input.
For original-average caps, let \(K\) be the total refined mass after
mask erasure. The inequality \(dL\le K\) guarantees at least \(L\)
incidences after projecting. A positive continuous width-and-peeling
margin at \(L\) pays the integer charges.
The same original budgets then suffice for retention at least \(M/8\).
[Exact fiber counts](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L378)
· [Two-copy bound](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L414)
· [Most frequent copy](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L146)
· [Repair inside the original budgets](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L676)
· [Indexed output averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L697)
· [Distinct nonempty output averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L789)
· [Indexed original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L756)
· [Distinct nonempty original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L820).

The projection loses exactly the incidences on the refined labels
that were not selected. The number of unselected labels is the exact
increase \(E\) in the ranked vertex budget, since the projection keeps
one refined label per original vertex. Every refined degree is at
most the degree of its image in the original input. With maximum
original degree at most \(D\), the same representative selection
therefore loses at most \(DE\) incidences from the post-mask refined
mass \(K\). In particular, \(L+DE\le K\) gives a projected mass floor
\(L\) usable in the original-average width-and-peeling test. Its
strict positive margin yields retention at least \(M/8\), both
original budgets and all four original caps, for indexed and for
distinct nonempty witnesses. The half-six exclusion hypothesis
again applies to the original glued family.
[Exact discarded mass](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L172)
· [Weighted and additive bounds](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L650)
· [Indexed original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L883)
· [Distinct nonempty original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L915).

A simple original row uses any original vertex at most once, so the
refined degrees over \(v\) together contribute at most its original
degree \(d(v)\). Keeping the largest of \(c(v)\) refined degrees loses
at most \(\lfloor(c(v)-1)d(v)/c(v)\rfloor\) at \(v\). The sum \(C\) of
these charges is at most \(\lfloor D/2\rfloor E\) when \(d(v)\le D\) for
every \(v\). When terminal roles are disjoint after erasure, exactly the
conflicting vertices get a second copy. The charge there is the sum of
their original degrees halved and rounded down. The same projection
meets the weighted and the sharper additive bounds. The condition
\(L+C\le K\) supplies a mass floor for the continuous width test in
both the indexed and distinct nonempty conclusions.
[Fiber degrees](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L264)
· [Per-vertex bound](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L621)
· [Exact disjoint-role charge](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L336)
· [Indexed original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L852)
· [Distinct nonempty original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L949).

A dense instance separates the two sufficient estimates. For every
prescribed finite input half cutoff, the construction augments the
six-row template with a disjoint degree-17, width-17 family on \(N\)
vertices and rows. The filler has enough incidence girth to exclude
directed row triangles and full bridges up to the prescribed cutoff
or six, whichever is larger. The augmented template needs no local
incidence deletions. Two copies share one conflicting ambient label,
and their support incidence graph is acyclic. The original budgets are
\(2N+9\) vertices and \(2N+12\) rows, with mass \(M=34N+24\) and
maximum degree at most 17. The exact refined vertex budget adds one
label, with largest fiber size two. With exact integer widths and
peeling charge, the continuous width-margin test passes at the
degree-bound floor \(M-17\) and fails at the uniform floor \(M/2\).
The single conflicting vertex has degree six, so its contribution to
the per-vertex charge is three. The sharper floor \(M-3\) passes the
width-margin test and yields an indexed half-six witness retaining at
least \(M/8\) under the original averages and within the original budgets.
[Regular high-girth filler](OnlineReachabilityPreservers/RegularBridgeFreePaths.lean#L134)
· [Acyclicity of two supports](OnlineReachabilityPreservers/HighGirthAdditiveDenseExample.lean#L31)
· [Width margin comparison](OnlineReachabilityPreservers/HighGirthAdditiveDenseExample.lean#L155)
· [Dense instance and exact charge](OnlineReachabilityPreservers/HighGirthAdditiveDenseExample.lean#L676).

The same maximum-degree selection also admits a charge using the
degree \(d_{\rm kept}(v)\) in the masked rows on the original labels.
These degrees equal the total refined degrees over their respective
fibers. The charge is \(\sum_v\lfloor(c(v)-1)d_{\rm kept}(v)/c(v)\rfloor\).
The copy counts \(c(v)\) still come from the masked template in both
charge formulas. The new charge is at most the original-degree charge.
With disjoint terminal roles after erasure it sums half the surviving
degree rounded down over the conflicting vertices. The original-average
criterion uses \(L+C\le K\) as its mass-floor condition. The output-average
criterion \(M+rC\le rK\) gives retention at least \(M/(392r)\) for indexed
rows and \(M/(7056r)\) for distinct nonempty rows. The latter conclusion
assumes the original glued rows are distinct and nonempty. Here \(M\) is
the starting mass, \(K\) the post-mask mass, and \(C\) the surviving-degree
charge.

An indexed two-copy example appends two singleton rows to each local
template. A two-incidence local mask erases their sole incidences in
each copy, leaving the corresponding indexed rows empty. The starting
mass is 28 and the surviving mass is 24. The only
conflicting vertex has one extra label and its degree drops from eight
to six. The charge decreases from four to three and the certified
floor increases from 20 to 21. The width test at 21 gives a half-six
witness within both original budgets with all four original-average
caps and at least one eighth of the starting mass.
[Surviving fiber degree](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L368)
· [Disjoint-role charge after erasure](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L416)
· [Same projection with the sharper charge](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L590)
· [Indexed original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L983)
· [Distinct nonempty original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1014)
· [Indexed output averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1047)
· [Distinct nonempty output averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1082)
· [Exact two-copy example](OnlineReachabilityPreservers/HighGirthRetainedChargeExample.lean#L192).

Adding incidences to a joint deletion mask preserves coverage and
weakly lowers the number of copies needed over each ambient vertex.
The surviving-degree projection charge also weakly decreases. The
surviving mass \(K\) can drop at the same time, so the certified floor
\(K-C\), with natural subtraction, can increase or decrease.
The finite optimization over supported joint covers attains the
largest certificate among all joint-cover masks. Unsupported entries
can be dropped without changing the erased rows or the cover property.
For simple templates with embedded labels contained in supports of
incidence girth greater than six, the theorem gives sublists with unique
intersections that pass the interval-triangle tests. Their mass is at
least the optimal certificate, within the original budgets.

In the six-row local template without singleton padding, the empty
mask is feasible and is the unique minimum-cardinality cover. After
gluing two copies, it has \(K=24\) and \(C=3\), for a certificate of 21.
Erasing one river-terminal incidence per copy leaves \(K=22\) and
removes the sole conflict, giving \(C=0\) and a certificate of 22.
Any mask that erases an actual incidence costs at least two incidences
across the copies, so 22 is the exact maximum certificate for this
instance. These estimates compare the guarantees from the charge
formula for the two masks.
[Copy-count monotonicity](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L449)
· [Charge monotonicity](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L69)
· [Optimal supported cover](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L176)
· [Safe projection](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L189)
· [One-incidence comparison](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L711)
· [Exact maximum certificate](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L736).

For a fixed mask, choosing one representative in each projection fiber
retains exactly its surviving degree, since masked ranked rows are
simple. The sum of the largest such degrees is therefore an upper bound
for any section. The same maximum-degree selection used for the loss
bounds attains that sum and has the required safety properties after
projection. Restriction to supported incidences preserves the score,
so a supported joint cover and its section attain the exact maximum over
all joint covers. This optimizes the mass before enforcing width and
peeling caps in the repeated high-girth template construction.
[Projection mass](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L455) · [Exact section upper bound](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L462) · [Safe section attaining the bound](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L481) · [Exact optimum over joint covers](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L210).

If exactly one projection fiber has two labels and every other fiber
has one, the exact mass lost is the smaller of the two surviving
degrees. If there are no terminal conflicts, every incidence remaining
after erasure survives the projection. In the six-row template the empty mask and
the one-deletion mask both attain the exact optimum 22. In the padded
template, the two-copy input excludes half-bridges at every size and
has mass 28. Its one split fiber has degrees 3 and 5, so the empty
mask attains 25. Deleting one local incidence in each copy costs two
incidences and removes the conflict, attaining the global maximum
26. This is an indexed example with repeated singleton rows across
copies. The comparison is over ranked sections before regularization.
[Exact loss at one split vertex](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1172) · [No loss without collisions](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1208) · [One-deletion upper bound](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L244) · [Both masks attain 22](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L866) · [Deletion raises the optimum to 26](OnlineReachabilityPreservers/HighGirthRetainedChargeExample.lean#L265).

For simple rows contained in high-girth supports, the rank refinement
also applies when each support has its own local rows. It takes
rowwise sublists that pass the local unique-intersection and
interval-triangle tests. The rank uses the backward cycles and full
three-bridge terminals of each retained local family. When the owner
is monotone in arrival order, the resulting relabeling separates those
conflicts, preserves support incidence girth and lifts both local tests.
Its label count is minimal among safe total owner-wise relabelings
with an onto projection that recovers every original label. Unused
original labels still have one copy. The maximum-degree section
preserves the original row and vertex budgets and attains the exact
mass \(T\) among sections of the constructed relabeling for these
retained rows.

The cleaning results assume that the original rows exclude half bridges
through six, the budgets are positive and the original mass \(M\)
covers both budgets. For distinct nonempty input the row bound follows
from nonemptiness. If \(M\le rT\), the indexed and distinct nonempty
output-average witnesses retain at least \(M/(392r)\) and \(M/(7056r)\),
respectively. If \(L\le T\) and the strict original width and lower
peeling margin at \(L\) is positive, the original-average witnesses
retain at least \(M/8\).
[Support girth is preserved](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L502) · [Ranked repair on unequal supports](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L612) · [Exact label count](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L558) · [Minimum among safe onto relabelings](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L631) · [Section attaining the exact mass](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1303) · [Output-average half-six witness](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1328).
[Indexed original-average witness](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1352) · [Distinct original-average witness](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1405) · [Distinct output-average witness](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1379).

For the same high-girth supports with owner-ordered arrival and simple
original rows, choose one supported incidence mask whose retained rows
pass the local tests and maximize the mass of its ranked section. Each
row can have its own set of deleted incidences. The resulting section
is itself the erasure of a supported, globally valid joint mask on the
original labels. A globally valid mask already has no cross-support
terminal conflicts, so its ranked projection retains its entire mass.
The two optima are equal on the fixed indexed row family before width,
peeling and average caps. The final supported mask minimizes the number
of original incidences erased, even when competing masks list unsupported
entries.
[Optimal section over local masks](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L326) · [Supported mask for a rowwise sublist](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L375) · [Full retention for globally safe rows](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L392) · [Global joint-mask optimum](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L473) · [Minimum original incidences erased](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L509).

For interleaved owner order, a conflict at an original vertex requires
a backward directed triangle on three distinct rows of one support.
Its last arc must arrive before the river of a full three-bridge on a
different support ending at that vertex. This uses the actual global row indices. For simple rows
contained in supports of incidence girth above six and satisfying
the local interval tests, separating these conflicts is necessary
and sufficient for a projected relabeling to be interval-safe.
Properly coloring the conflict graph at each original vertex gives
the minimum label count among safe owner-wise relabelings with an
onto projection back to the original labels. The lower bound also
holds when a competitor assigns labels only on its own supports. The
minimum positive palette keeps a copy of unused original vertices.
When ownership is monotone, the minimum color count at each vertex
equals the earlier rank count.

For supplied local sublists with unique intersections and safe
intervals, a section attains the largest retained mass among sections
of that fixed coloring, within the original row and vertex budgets.
Distinct minimum colorings can have different section masses.
Nevertheless, optimizing over the local masks realizes the global
joint-deletion optimum on the fixed indexed family before width or
peeling. Already safe global masks have no color conflicts and lose
no mass in the projection.
[Exact conflict criterion](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L613) · [Minimum label count on supports](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L787) · [Agreement with ordered ranks](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L746) · [Mass-maximizing section](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1437) · [Global optimum with interleaving](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L618).


On the two sides of an opposite link, the two-step walks that continue
away from that link have distinct endpoints. All of these endpoints
lie outside the two disjoint neighborhoods of the link endpoints.
If the opposite-link graph has an edge and minimum degree at least
\(d\), this gives \(2d+2(d-1)^2\le n\). For a regular opposite-link graph
with simple input, positive budgets and mass \(M\) at least both budgets,
the inequalities \(12n\le11M\) and \(144n^3\le2(11M-12n)^2\) bound the
number of links by \(11M/24\). The resulting half-five witness retains
at least \(M/288\) with both original budgets and all four frozen caps.
[Two-step endpoint count](OnlineReachabilityPreservers/HalfFiveOppositeLinkCount.lean#L34) · [Minimum degree bound](OnlineReachabilityPreservers/HalfFiveOppositeLinkCount.lean#L140) · [Frozen cleaning with regular opposite links](OnlineReachabilityPreservers/HalfFiveOppositeLinkCount.lean#L171)

The two-step count also controls arbitrary degrees. Write \(m=2E\) for
the number of oriented links. For each oriented link \(xy\), sum the
product of its endpoint degrees. Twice that sum is at most
\(nm+2n(n-1)\). Summing the rooted bounds gives the degree-product term
along with the sum of vertex degree squares. The count of two-step
walks with distinct endpoints bounds that square term after removing
the walks that immediately return to their start.
[Degree products over oriented links](OnlineReachabilityPreservers/HalfFiveOppositeLinkCount.lean#L301).

For arbitrary degrees, Cauchy–Schwarz bounds the degree-product sum below
by \(m^3/n^2\) when \(n>0\). Each nonisolated vertex contributes exactly one
to the sum of reciprocal degrees over oriented links starting at that
vertex. Applying the arithmetic–geometric mean inequality to each link
and using Cauchy–Schwarz twice gives the lower bound. The resulting
integer inequality is \(2m^3\le n^3m+2n^3(n-1)\). For simple input with positive
budgets, mass \(M\) at least both budgets and half exclusion through five,
the conditions \(48n\le11M\) and \(108n^3\le(11M)^2\) ensure at most \(11M/24\)
opposite links. The half-five frozen witness keeps at least \(M/288\)
of the original mass with both budgets and all four original-average caps.
[Cubic bound on opposite links](OnlineReachabilityPreservers/HalfFiveOppositeLinkCount.lean#L474) · [Half-five cleaning with the mass bound](OnlineReachabilityPreservers/HalfFiveOppositeLinkCount.lean#L499).


The [finite-cutoff argument after row deletions](OnlineReachabilityPreservers/FullBridgeCleaning.lean#L218)
builds a common vertex order for subsequences of the surviving rows
using their precedence components. If at most
\(M/28\) incidences were deleted and each surviving component excludes
every full bridge, the common order costs at most two further incidences
per vertex. In the dense branch \(M>8\max(n,p)\), the combination keeps at
least \(5M/7\) before the support restriction and low-incidence deletions.
Counting each expanded support with the actual retained mass gives a
cleaned family of mass at least \(M/128\) with both original budgets,
all four original-average caps, and the original finite cutoff. The
[row-count version](OnlineReachabilityPreservers/FullBridgeCleaning.lean#L250) checks that each surviving component
uses at most the cutoff's worth of nontrivial rows.

A [visit-deletion rule](OnlineReachabilityPreservers/FullBridgeComponentSupports.lean#L269)
marks components whose nontrivial row count and meeting-vertex count
both exceed the cutoff. Keep the first incidence of each nonempty row
visit to a marked component and all original incidences in unmarked
components. A surviving
component lies within one original component. In a marked component
every surviving row visit has length at most one. In an unmarked
component either original support bound rules out longer local bridges.
The [exact mass identity](OnlineReachabilityPreservers/FullBridgeComponentSupports.lean#L177)
charges the excess over one for each marked visit. When the sum is at
most \(M/28\), the same \(M/128\) retention holds at the original finite
cutoff with both budgets and all four original-average caps.

For simple inputs at full cutoff six or half cutoff four, mass \(M\ge8E\)
at least both positive budgets gives a cleaned witness of mass at least
\(M/32\) at that cutoff, with both original budgets and all four frozen
caps. When \(M\le8\max(n,p)\), the proof uses the explicit low-mass
witnesses. At higher mass, pruning keeps at least \(7M/8\), and the
original widths expand each support by at most \(39/31\). Restriction
keeps at least \((31/39)^2\) of the pruned mass before removing low
incidences, which costs at most \(M/2\).
[Full cutoff six](OnlineReachabilityPreservers/ContiguousSixCleaning.lean#L136)
· [Half cutoff four](OnlineReachabilityPreservers/ContiguousHalfCleaning.lean#L340).

An input excluding full bridges at every size already has \(E\le n-1\).
At higher mass this gives the required pruning bound automatically. The
size-six conclusion therefore holds at every mass at least both
positive budgets for such a simple input family.
[All-size input](OnlineReachabilityPreservers/ContiguousSixCleaning.lean#L151).

Using the actual rounded widths permits more loss at these cutoffs.
When \(M>8\max(n,p)\), each width times its original budget is at least
\(31M/8\). Separate quadratic bounds for the vertex and path blocks
let a family of sublists with unique intersections keep at least
\(M/288\) after peeling when its mass is at least \(13M/24\). The same
conclusion follows when opposite links number at most \(11M/24\).
The low-mass construction covers the remaining budgets. A second
sufficient condition allows deleting up to \(M/24\) while making all
remaining reversals cross a partition of the paths into two classes.
Both conclusions use the original four caps and budgets. They cover
cutoff four in both modes and cutoff six in full mode.
[Repaired classes](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L529)
· [Unique sublists](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L566)
· [Opposite-link bound](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L582).

At half cutoff five, the two-class repair can leave as little as \(6M/7\)
total mass. A class with \(r\) rows and mass \(K\) gives at most
\(r+\lfloor K/L\rfloor\) width pieces, with \(L=\lfloor4M/p\rfloor\).
When neither class has mass at least \(13M/24\), the proof compares the
quadratic vertex loss and the path peeling charge for each class. If one
class has too many pieces, the other has few original rows and at least
\(53M/168\) mass. At that mass the two charges still leave \(M/288\)
after peeling, within both budgets and all four starting-average caps.
The supplied repair may erase at most \(M/7\) incidences.
[Half-five class selection](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L770)
· [Reverse-end filter](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L903).

In the literal convention the low-mass branch gives distinct nonempty
rows from the all-size full construction. In the dense branch the frozen
lower length cap forces each row to have at least two vertices. Half-two
exclusion then ensures that the rows are distinct. A two-coloring of the
graph on rows joined by opposite comparisons gives two compatible classes
while retaining every incidence. An acyclic graph on these row labels
has such a coloring.
[Literal half-five case](OnlineReachabilityPreservers/LiteralFrozenHalfFive.lean#L14)
· [No-deletion case](OnlineReachabilityPreservers/LiteralFrozenHalfFive.lean#L53).

Complete row graphs strengthen this obstruction at any prescribed finite
half cutoff and any prescribed density in both budgets. A gadget with
\(2m\) rows has \(m(2m-1)\) pair blocks of \(w\) vertices. A two-coloring
has at most \(m^2\) cross-class pairs, so at least \(m(m-1)\) blocks
are monochromatic. Each such block can keep at most one of its \(w\)
vertices on both rows. The blocks have disjoint incidence positions,
so each monochromatic block forces at least \(w-1\) deletions.
Girth confines short bridges to one relabeled gadget and keeps the
local arrival order. The necessary deletion counts add across the
gadgets. Taking \(w\ge2m\) permits at most \((3m+1)M/(4m)\) retained
incidences for every choice of sublists and classes that separates
all surviving reversals, even at arbitrarily high starting density. This constrains the two-class
deletion method. The unrestricted frozen cleaning existence claim
remains open.
[Sum over same-class blocks](OnlineReachabilityPreservers/HalfBridgeReversalGraphs.lean#L578)
· [Half-bridge exclusion under gluing](OnlineReachabilityPreservers/HighGirthSupportTemplate.lean#L120)
· [Dense complete-block obstruction](OnlineReachabilityPreservers/HalfBridgeCompleteGluing.lean#L131)
· [Retention near three quarters](OnlineReachabilityPreservers/HalfBridgeCompleteGluing.lean#L243).


Clipping uses a separate count of ordered comparisons and preserves
the original row labels. In the indexed simple-path convention, half exclusion
through size two gives at most \(n(n-1)\) ordered comparisons across all
rows. At the original upper length cap \(L\), the coefficient \(4L-2\)
times the incidence loss is at most twice that count. For positive budgets
with \(p\le227\) or \(n(n-1)\le235p\), this bound and the low-mass construction give
\(M/104\) of the unrestricted maximum within both original budgets and
all four caps, at any full cutoff of at least two and half cutoffs two
through four. The general cyclic cases outside the checked hypotheses
remain open.
[Clipping at the original width](OnlineReachabilityPreservers/FrozenClippingBudgets.lean).

Degree clipping also keeps the original row and vertex labels. A common
vertex after the first one in the earlier row determines a later
reverse partner, which is unique under half exclusion through size
three. Counting these occurrences bounds the cost of clipping degrees
and lengths together. For positive budgets with either \(n\le157\) or
\(p\le156\), a cleaned witness retains \(M/104\) of the unrestricted maximum with the original
budgets and all four original-average caps at every full and half cutoff
of at least two. The dense branch at cutoff three or higher uses the two
rowwise clipping operations. The other branches use the low-mass
witness or the size-two construction.
[Clipping both dimensions](OnlineReachabilityPreservers/FrozenDegreeClipping.lean).

The length and degree counts also bound mass when the two budgets are
far apart. Cauchy--Schwarz gives \(M^2\le p(2n(n-1)+M)\) from the row
count at cutoff two and \(M^2\le n(p(p-1)+3M)\) from the vertex count at
cutoff three. The budget inequalities \(n(n-1)\le28p\) and
\(p(p-1)\le40n\), respectively, give \(M\le8p\) or \(M\le8n\).
The low-mass construction then retains at least \(M/8\), both original
budgets, and all four original-average caps. Its witness excludes full
bridges of every size. The result applies to the unrestricted maximum
in either mode with positive budgets.
[Squared-mass bounds and cleaning](OnlineReachabilityPreservers/FrozenUnbalancedBudgets.lean).

A rectangle with vertex set \(A\) and path set \(B\) in an unrestricted
maximizer of mass \(M\) has mass at most \(M/t\) whenever \(t>0\),
\(t|A|\le n\), and \(t|B|\le p\). Each bridge in a disjoint union stays
in one copy, where the arrival order is the original order. Padding
with unused vertices and empty paths fits the exact budgets. In
particular, at most \(M/4\) of the mass lies simultaneously on paths
above the original upper length cap and vertices above the original
upper degree cap. The bound holds in both modes at every cutoff.
[Extremal copy bounds](OnlineReachabilityPreservers/ExtremalCopyBounds.lean).

The vertex-budget condition extends in half mode when \(p\le n\).
The squared-degree estimate gives \(M\le12n\) if \(p(p-1)\le108n\)
and the input excludes half-bridges through size three. For
\(8n<M\le12n\), use disjoint square grids. Each point lies on one
horizontal path and on both directions of its column. Horizontal rows
arrive first. A chain with a vertical river stays in one column, where
the other direction goes the wrong way. A chain with a horizontal
river must end on a later vertical path. Thus the same witness
excludes half-bridges at every size. The side length is
\(\lceil M/(4p)\rceil\), and the number of disjoint grids is the smaller
of the counts allowed by the two budgets. The resulting witness
retains at least \(M/8\) and meets all four original-average caps.
[Degree-three grids](OnlineReachabilityPreservers/HalfGridCleaning.lean).

In a grid of any positive dimension, all but the last coordinate
have only forward rows. The two directions of the last coordinate
arrive after those rows. A chain whose river uses the last coordinate
has all other coordinates fixed and can only move in the opposite
direction. For any other river, the last arc must use the last
coordinate, because another arc in the river's direction on the same
line would repeat the river. Thus the grid excludes every half-bridge.
For \(D\) directions and width \(w\), one block has \(w^{D-1}\) vertices,
\(D w^{D-2}\) paths, and degree \(D\) at every vertex. Set
\(D=\max(2,\lceil M/(4n)\rceil)\) and \(w=\lceil M/(4p)\rceil\).
For positive budgets, \(2n\le M\), \(p\le M\), and room for one block
on each side, disjoint copies meet the four original-average caps
and retain at least \(M/8\).
[Arbitrary-dimensional grid witness](OnlineReachabilityPreservers/AxisGridCleaning.lean).

Every bridge of size \(r\) uses \(r\) distinct vertices and \(r\)
distinct path indices. Thus a full cutoff of at least \(\min(n,p)\)
already excludes every full bridge. The all-size cleaning theorem
then applies to the unrestricted maximum for positive budgets and
gives \(M/40\) with both original budgets and all four frozen caps.
The same finite-label witness format gives the \(M/16\) result through
cutoff three in both modes. With an empty budget or a cutoff below
two, the indexed maximum equals \(np\), and it already meets the
caps. An empty set of labels makes its corresponding cap vacuous.
[Finite-budget cases](OnlineReachabilityPreservers/FrozenBoundaryCases.lean).

The same splitting step can fail at larger bridge sizes with unique
intersections. On seven vertices, take the six paths `[(0,1,2,3), (3,4),
(4,0), (5,2), (1,6), (5,6)]`. There are 14 incidences, every vertex
has degree two, and the average path length is \(7/3\). The printed
deletion and vertex splitting stages leave this family unchanged. The
only path longer than the original average splits at its midpoint. The
new chain is \(5\to2\to3\to4\to0\to1\to6\) with river \((5,6)\),
and its last arc precedes the river. Lean checks that the original family
has unique intersections and excludes every bridge. The arbitrary-size
cleaning existence lemma for cyclic families needs a different argument.
[Checked half-7 example](OnlineReachabilityPreservers/UniqueSplitAudit.lean).

The existing seven-vertex example satisfies the one-step condition
used for contiguous splitting through size six. Its steps \(3\to4\)
and \(4\to0\) still cross between the pieces of \((0,1,2,3)\) against
the original comparison \(0\to3\). Contiguous splitting preserves full
exclusion through size seven when both the one-step condition holds
and such two-step returns through distinct other parents are absent.
The proof examines repeated parents at cyclic distance three. Each
such repeat either triggers the two-step test or gives an original
full bridge of size three or four.
[One-step condition in the example](OnlineReachabilityPreservers/UniqueSplitAudit.lean#L101) · [Crossed two-step return](OnlineReachabilityPreservers/UniqueSplitAudit.lean#L92) · [Full cutoff seven preservation](OnlineReachabilityPreservers/CyclicSplits.lean#L506).

The cyclic distance-three argument also applies to disjoint pieces
that interleave in their parent row. Compare the two boundary corners
of the short gap in that parent's order. Two forward steps with the
same endpoint order give an original full three-bridge. The other
endpoint order is a crossed two-step return. If a gap step is the
river, the steps have a common source or sink, so either endpoint
order gives an original full three-bridge. At size six or seven all
pairs of slots are within cyclic distance three in at least one
direction. Consequently, a radius-two return test in the graph of
actual standard pieces suffices at full cutoff seven. With simple
input, positive budgets and original mass \(M\) at least both, the
resulting frozen witness retains at least \(M/16\).
[Interleaved lifting](OnlineReachabilityPreservers/CyclicSplits.lean#L698) · [Preservation through seven](OnlineReachabilityPreservers/CyclicSplits.lean#L724) · [Graph radius-two certificate](OnlineReachabilityPreservers/FullSevenWidthCleaning.lean#L11) · [Frozen witness](OnlineReachabilityPreservers/FullSevenWidthCleaning.lean#L66).

At full cutoff eight, the first two return tests rule out repeated
parent labels at cyclic distances one through three. If opposite
slots share a parent, one of their two gaps avoids the river slot.
That gap consists of three forward steps on three distinct other
parents. The common parent's order on the gap corners gives either
an original full four-bridge or a crossed three-step return. Thus
checking these extra returns preserves full exclusion through eight
for disjoint order-preserving pieces, including interleaved pieces.
[Three-step return condition](OnlineReachabilityPreservers/CyclicSplits.lean#L750) · [Lift at size eight](OnlineReachabilityPreservers/CyclicSplits.lean#L781) · [Full exclusion through eight](OnlineReachabilityPreservers/CyclicSplits.lean#L848).

A simple eight-vertex family excludes full bridges at every
size and has unique intersections. Its seven rows have mass
sixteen and each vertex has degree two. In the printed
procedure, all rows and vertices survive the initial deletion
test and the degree split leaves the family intact. Split the
length-four row `[4,5,0,1]` into `[4,5]` and `[0,1]`. The graph
of the pieces passes the radius-two test. The return
\(1\to2\to3\to4\) crosses the cut and the new pieces give a full
eight-bridge against the row `[0,7]`.
[Original full exclusion](OnlineReachabilityPreservers/FullEightSplitAudit.lean#L34) · [Original means](OnlineReachabilityPreservers/FullEightSplitAudit.lean#L40) · [Pass at radius two](OnlineReachabilityPreservers/FullEightSplitAudit.lean#L65) · [Crossed return](OnlineReachabilityPreservers/FullEightSplitAudit.lean#L73) · [Full eight-bridge](OnlineReachabilityPreservers/FullEightSplitAudit.lean#L84).

For any full cutoff \(k\ge7\), test the actual pieces at radius
\(k-5\). The one- and two-step conditions already exclude repeated
parents at cyclic distances one through three. In a putative bridge
of size \(s\ge8\), choose the repeated pair with the smallest gap
in the linear order that places the river last. The slot index difference
is at most \(s-4\). Its interior consists of forward steps on distinct other
parents. The common parent's comparison either gives a shorter full
bridge in the original rows or crosses the split against a return of
at most \(s-5\) steps. For simple full-\(k\)-free input of mass \(M\)
at least both positive budgets, a passing test on the standard
degree and path pieces gives a frozen \(M/16\) witness with both
budgets and all four caps. Feasible literal input gives the same
retention with distinct nonempty paths.
[Minimum-gap lift](OnlineReachabilityPreservers/CyclicSplits.lean#L919) · [Preservation at general cutoff](OnlineReachabilityPreservers/CyclicSplits.lean#L1033) · [Graph test](OnlineReachabilityPreservers/FullReturnRadius.lean#L28) · [Frozen indexed witness](OnlineReachabilityPreservers/FullReturnRadius.lean#L67) · [Literal witness](OnlineReachabilityPreservers/FullReturnRadius.lean#L89).

Use radius \(k-5\) to form groups on the whole standard degree
copies. Keeping each group in one piece certifies the required
return bound. When the groups fit the original path width,
the packing preserves the original mass and every copied
vertex degree. The two support trims give a frozen indexed
\(M/4\) witness. The copied groups project into original groups,
so fitting the path width on the original rows also suffices.
For feasible literal input this test keeps at least \(M/8\)
with distinct nonempty paths. Both final witnesses preserve the
original full cutoff and meet both original budgets and all four caps.
[Packing](OnlineReachabilityPreservers/FullReturnGroupedCleaning.lean#L14) · [Projection to original rows](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L37) · [Indexed witness](OnlineReachabilityPreservers/FullReturnGroupedCleaning.lean#L61) · [Literal witness](OnlineReachabilityPreservers/FullReturnGroupedCleaning.lean#L76).

At every \(k\ge7\), use the vertices \(0,\ldots,k-1\). Merge
the rows `[0,1]` and `[k-4,k-3]` into `[k-4,k-3,0,1]`, leaving
one empty label in an indexed family. Keep the other consecutive
steps and the terminal row `[0,k-1]`. The original family excludes
full bridges at every size. A detour for the terminal comparison
would have to use the merged row twice. Undoing the merge gives
disjoint covering pieces, and now the consecutive steps give a
full \(k\)-bridge. Any backward return across its cut has at least
\(k-5\) steps, and the path from 1 to \(k-4\) attains that length.
The original rows and all comparisons are given explicitly in Lean.
[The indexed family](OnlineReachabilityPreservers/FullReturnRadiusSharpness.lean#L22) · [Original exclusion](OnlineReachabilityPreservers/FullReturnRadiusSharpness.lean#L139) · [Created bridge](OnlineReachabilityPreservers/FullReturnRadiusSharpness.lean#L321) · [Sharpness at every cutoff](OnlineReachabilityPreservers/FullReturnRadiusSharpness.lean#L453).

One can also pack disjoint pieces by keeping each connected group
of endpoints of returns of at most two steps together. Suppose
each group on a standard copied row fits the original path width.
For simple input excluding full bridges through seven and mass
\(M\) at least both positive budgets, the degree copies and path
packing preserve full exclusion through seven and yield a frozen
\(M/4\) witness with both original budgets and all four caps. The
same test on the original rows suffices by projection. It gives a frozen \(M/8\)
distinct nonempty witness for feasible literal input.
[Packing at a certified radius](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L353) · [Frozen cleaning with certified groups](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L528) · [Original component test](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L215) · [Literal witness](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L230).

For simple full-seven-free input of mass \(M\) at least both
positive budgets, first restrict each row to a sublist. Add the
initial loss to the radius-two path excess evaluated on those
sublists at the original width. If the sum is at most
\(\lfloor M/3\rfloor\), clipping leaves at least \(2M/3\) with
the smaller components fitting the width. Standard degree copying,
group packing and peeling give a full-seven witness of mass at
least \(M/18\) with both original budgets and all four original
caps. Feasible literal input also gives a distinct nonempty witness.
[Two-thirds restriction](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L252) · [Combined loss test](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L275) · [Original excess test](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L302) · [Literal witness](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L316).

For the indexed rows \((0,1,2,3,4),(4,5),(5,0)\) and six empty
rows, the original budgets are six and nine and the mass is nine.
The family excludes every full bridge. At degree width six and path
width four, the copied consecutive pieces still contain the return
\(4\to5\to0\) across the cut. The original radius-four component
at zero has five vertices. The radius-two components all fit, so
their packing gives the frozen full-seven witness of mass at least
\(M/4\) with both original budgets and all four caps.
[Original exclusion](OnlineReachabilityPreservers/FullSevenGroupedAudit.lean#L32) · [Return across the actual cut](OnlineReachabilityPreservers/FullSevenGroupedAudit.lean#L66) · [Larger component](OnlineReachabilityPreservers/FullSevenGroupedAudit.lean#L101) · [Frozen witness](OnlineReachabilityPreservers/FullSevenGroupedAudit.lean#L106).

The full-exclusion argument behind Lemma 24 also controls two-step
returns with a fixed parent, first alternative row and common vertex.
Put the fixed right row first in an auxiliary arrival order and use
the original full exclusion after injectively relabelling rows.
Distinct third rows now give distinct corners with the same relative
order along both fixed rows. Their count is bounded by the number of
predecessors on the parent and by the number of successors on the
first alternative row. With unique intersections, choosing the third
row determines both remaining corners.
[Full intersection matching](OnlineReachabilityPreservers/TwoStepReturnMatching.lean#L30) · [Ordered return corners](OnlineReachabilityPreservers/TwoStepReturnMatching.lean#L90) · [Third-row count](OnlineReachabilityPreservers/TwoStepReturnMatching.lean#L130) · [Unique intersections and witness count](OnlineReachabilityPreservers/TwoStepReturnMatching.lean#L164).

In a full-three-free parent system, consider a crossed return
\(x\to z\to y\) against the comparison \(y\to x\).
Suppose the pieces are order convex and satisfy the one-step condition.
A reverse comparison \(x\to y\) on a parent outside the two
detour rows would give a full three-bridge. On either detour parent,
parallel-step exclusion puts the missing corner between the retained
corners. Convexity retains it and the one-step condition rules out
the crossing. This argument uses the rows immediately before
the path split. If the pieces cover those rows, each corner of
the triangle is absent from its opposite row. For disjoint
order-preserving convex pieces of full-seven-free parents, the
one-step condition preserves full exclusion through seven if every
original two-step return through two distinct other parents has a
direct reverse.
[No original reverse comparison](OnlineReachabilityPreservers/FullSevenReverseComparison.lean#L78) · [Absent opposite corners](OnlineReachabilityPreservers/FullSevenReverseComparison.lean#L168) · [Full-seven preservation under the reverse-comparison condition](OnlineReachabilityPreservers/FullSevenReverseComparison.lean#L213).

Complete coverage gives the same absent-corner condition for
interleaved pieces. If a corner between two detour vertices
lies in a different piece, the reverse step on the other detour
piece triggers the one-step condition. Thus for disjoint
order-preserving pieces passing the one-step condition, the
remaining actual crossed returns to test have all three corners
absent from their opposite rows. These memberships refer to the
rows immediately before the path split. Any omitted link from a
noninduced return is implied by one or two direct reversal links,
so the two static width partition tests are equivalent.
[No original reverse with coverage](OnlineReachabilityPreservers/FullSevenReverseComparison.lean#L99) · [Absent corners with coverage](OnlineReachabilityPreservers/FullSevenReverseComparison.lean#L191) · [Actual piece test](OnlineReachabilityPreservers/FullSevenInducedReturns.lean#L32) · [Static partition equivalence](OnlineReachabilityPreservers/FullSevenInducedReturns.lean#L101).

On a nonempty distinguished row, the induced return links can be any
set of forward pairs, even with at most one vertex shared by each
pair of rows and full exclusion at every size. For each
specified pair \(u<v\), add two rows giving \(v\to z\to u\) through a
vertex private to that return. Each such vertex has just one
entering step and one leaving step. Against the distinguished row
as river, every detour strictly decreases rank by placing its
private vertex between its two ends. On four distinguished vertices,
the pairs \((0,2)\) and \((1,3)\) show that the return intervals can cross.
With \(n\) distinguished vertices and \(m\) specified pairs, the mass
is \(n+4m\) on \(n+m\) vertices and \(2m+1\) rows. These systems are
in the low-mass regime. The result rules out nested intervals as a
consequence of full exclusion and unique intersections alone.
[Arbitrary return links](OnlineReachabilityPreservers/FullSevenArbitraryReturns.lean#L253) · [Full exclusion](OnlineReachabilityPreservers/FullSevenArbitraryReturns.lean#L133).

For disjoint order-preserving pieces, protect each comparison
with a direct reverse in the parent graph or a return through
two distinct rows other than the comparison's parent. Keeping
the endpoints of every such comparison together gives the
one-step and two-step conditions for full exclusion through
seven. Symmetrize these comparisons on each row to obtain a
finite component test. Its components lie inside those from
the test using all returns of at most two steps. Each component
fitting the width is equivalent to the existence of a bounded
partition keeping all the protected endpoints together.
[Protected comparison relation](OnlineReachabilityPreservers/FullSevenPathLinks.lean#L20) · [Full preservation](OnlineReachabilityPreservers/FullSevenPathLinks.lean#L42) · [Width test](OnlineReachabilityPreservers/FullSevenPathLinks.lean#L88) · [Component inclusion](OnlineReachabilityPreservers/FullSevenPathLinks.lean#L105).

The group packing now accepts a prescribed protected comparison
relation. The packed pieces preserve mass and all vertex degrees.
They satisfy the prescribed width and have at most as many pieces
of length at most half that width as there were original rows.
On standard degree copies, the original lower-cap peeling after
both support trims gives a frozen \(M/4\) witness at full cutoff
seven if the groups keeping direct reversals and distinct-parent
two-step returns fit. The simple original rows must exclude full
bridges through seven and have mass \(M\) at least both positive budgets.
[General packing](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L331) · [Support trimming](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L499) · [Full-seven frozen witness](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L33).

Under exact projection to simple original rows, each protected
comparison on a copied row projects to a protected comparison
on its original row. The two-step option keeps both detour row
labels. Since the vertex projection is injective within a copied
row, its protected component has size at most the original component
at the projected vertex. Thus the width premise may be checked before
degree copying.
The indexed frozen \(M/4\) witness and the feasible literal \(M/8\)
witness both retain full exclusion through seven, the two original
budgets and all four caps.
[General component projection](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L48) · [Protected comparisons under projection](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L57) · [Original component test](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L101) · [Literal witness](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L125).

Exclude directed triangles in the union of row comparisons, allowing
repeated row labels in the triangle test. A protected comparison can
then only come from a direct reverse. If a vertex on one
row had two different protected neighbors there, their comparison
on that row and the two reverse links through the common vertex
would give a directed triangle. The protected graph on each row is
therefore a matching. The width bound follows from the mass being
at least the original row budget. This gives the original-budget
full-seven witnesses with mass at least \(M/4\) indexed and \(M/8\)
for distinct nonempty input.

One can also erase incidences before packing, keeping the widths
computed from the original mass \(M\). For remaining mass \(K\), the
two support trims cost at most \(K^2/(12M)+K^2/(8M)\). The original
lower caps charge at most another \(M/2\). If the erasure removes all
directed comparison triangles and costs at most \(M/3\), the resulting
full-seven witness keeps at least \(M/14\) under either convention.
The charge counts only erased incidences actually present. Both
budgets and all four caps refer to the original instance.
[Matching components](OnlineReachabilityPreservers/FullSevenTriangleFreeLinks.lean#L26)
· [Indexed witness](OnlineReachabilityPreservers/FullSevenTriangleFreeLinks.lean#L59)
· [Distinct nonempty witness](OnlineReachabilityPreservers/FullSevenTriangleFreeLinks.lean#L75)
· [Quadratic charge at original widths](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L411)
· [Triangle-free retained mass](OnlineReachabilityPreservers/FullSevenTriangleErasure.lean#L22)
· [Indexed erasure](OnlineReachabilityPreservers/FullSevenTriangleErasure.lean#L52)
· [Distinct nonempty erasure](OnlineReachabilityPreservers/FullSevenTriangleErasure.lean#L76).

The full-seven split criterion excludes crossed two-step returns on two
different rows, both different from the split parent. This gives a
directed triangle on three distinct rows. When these triangles are
absent, synchronized cuts handle the remaining direct reverse returns.
Triangles with a repeated row label are allowed.

When \(M>8\max(n,p)\), apply the path cuts first and keep the
heaviest pieces within the original path budget. Full exclusion
survives the subsequent degree split on this subfamily, so the exact
full degree blocks are available for the vertex trim. Write \(K\) for
the mass after any initial deletion and \(T\) for the
mass after the row trim. The synchronized piece count and the original
path width give \(31MK\le(31M+16K)T\). The vertex trim costs at most
\(2T^2/(31M)\), and the original lower caps charge at most \(M/2\).
The all-size construction covers \(M\le8\max(n,p)\). For \(K=M\),
the witness retains at least \(M/8\). If erasing at most
\(2M/7\) of the original incidences eliminates all directed triangles
on three distinct rows, the witness retains at least \(M/232\). The
indexed witness assumes both positive budgets and original mass at
least both. Distinct nonempty input gives the original path mass
assumption. Both versions check all four caps at the original averages.
[Mirrored comparisons](OnlineReachabilityPreservers/SynchronizedPathSplits.lean#L339)
· [Distinct-row triangle](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L18)
· [Split preservation](OnlineReachabilityPreservers/FullSevenSynchronizedTriangles.lean#L13)
· [Row-first trimming](OnlineReachabilityPreservers/FullSevenSynchronizedCleaning.lean#L11)
· [Indexed witness](OnlineReachabilityPreservers/FullSevenSynchronizedCleaning.lean#L26)
· [Literal witness](OnlineReachabilityPreservers/FullSevenSynchronizedCleaning.lean#L39)
· [Indexed erasure](OnlineReachabilityPreservers/FullSevenSynchronizedCleaning.lean#L54)
· [Literal erasure](OnlineReachabilityPreservers/FullSevenSynchronizedCleaning.lean#L69).

At a finite full cutoff \(k\ge7\), the repeated-parent projection
uses returns of length at most \(k-5\). The return of length zero
contradicts the strict parent comparison. A reversed comparison of
length one stays together by synchronization. A longer return,
together with the parent comparison, closes a chain of length three
through \(k-4\) whose comparisons have distinct row labels. The
condition permits repeated corner vertices in the chains it tests.
Excluding these chains proves preservation under the synchronized cuts. At
\(k=7\) the condition is exactly the directed triple on distinct rows.
The dense trimming and sparse constructions then give the same \(M/8\)
retention at every such cutoff. If an erasure costing at most
\(2M/7\) removes the relevant chains, the mass bound is \(M/232\).
The witness fits both original budgets and all four original caps
under both the indexed and distinct nonempty conventions.
[Closed comparison condition](OnlineReachabilityPreservers/SynchronizedDistinctRowCycles.lean#L11)
· [Triangle equivalence](OnlineReachabilityPreservers/SynchronizedDistinctRowCycles.lean#L18)
· [Full preservation](OnlineReachabilityPreservers/SynchronizedDistinctRowCycles.lean#L42)
· [Original-width trim](OnlineReachabilityPreservers/SynchronizedFullCleaning.lean#L192)
· [Indexed witness](OnlineReachabilityPreservers/SynchronizedFullCleaning.lean#L209)
· [Literal witness](OnlineReachabilityPreservers/SynchronizedFullCleaning.lean#L229)
· [Indexed erasure](OnlineReachabilityPreservers/SynchronizedFullCleaning.lean#L246)
· [Literal erasure](OnlineReachabilityPreservers/SynchronizedFullCleaning.lean#L278).

One can also use a cover of the crossed returns on the actual
synchronized pieces, with the parent comparisons fixed. A return
with distinct other parents is covered by deleting an endpoint on
one of the two pieces of the parent, or an incidence of one of its
steps. The covered radius is \(k-5\), which preserves full exclusion
through \(k\) after erasure. Other closed comparison chains can remain.

In the dense case the number of synchronized pieces is at most
\(47p/31\). An erasure costing at most \(M/5\) leaves at least \(4M/5\).
Keeping the heaviest pieces within the original path budget leaves
at least \(124M/235\). The original-width degree split on those rows
and the original lower caps then retain at least \(M/104\). The
all-size construction handles the low-mass case. The cover charges
only incidences actually present. Both conventions use both original
budgets and all four original-average caps.
[Actual cover](OnlineReachabilityPreservers/SynchronizedFullReturnErasure.lean#L12)
· [Degree split after row selection](OnlineReachabilityPreservers/SynchronizedFullCleaning.lean#L66)
· [Indexed witness](OnlineReachabilityPreservers/SynchronizedFullReturnErasure.lean#L183)
· [Distinct nonempty witness](OnlineReachabilityPreservers/SynchronizedFullReturnErasure.lean#L216).

A cut at packed rank \(c\) can mark the last \(m_c\) ranks up to
and including \(c\), restricted to ranks on that row. For each
crossed return through radius \(k-5\), it suffices that either
endpoint lies in one such window on the repeated row. Overlapping
windows charge each incidence once. The bound
\(\sum_c m_c\le\lfloor M/5\rfloor\) then supplies the cover.
With a common margin \(m\), endpoints in distinct pieces have an
intervening cut. If their rank distance is at most \(m\), that cut's
window reaches the endpoint with smaller rank. Base cuts and their
mirrors total at most \(2M/L\), where \(L=\lfloor4M/p\rfloor\), so
\(10m\le L\) pays the charge. The zero margin marks nothing and
the rank-distance hypothesis then excludes all actual crossed
returns. The original within-piece comparisons still use the
input row order. These are sufficient conditions for the
\(M/104\) result above. The general cover bound remains open.
[Window cost](OnlineReachabilityPreservers/SynchronizedRankBoundaryCover.lean#L49)
· [Variable margins](OnlineReachabilityPreservers/SynchronizedRankBoundaryCover.lean#L196)
· [Uniform rank-span condition](OnlineReachabilityPreservers/SynchronizedRankBoundaryCover.lean#L216).

The cut positions can be chosen separately for each row in packed
rank order. For a cut set \(C\), the label count is \(p+|C|\).
Assume \(31|C|\le16p\), each piece has length at most
\(\lfloor4M/p\rfloor\), and deleting at most \(M/5\) incidences
hits the actual crossed returns through radius \(k-5\). In the
dense branch the path-budget trim keeps at least \(124M/235\)
before the degree split. The resulting \(M/104\) witnesses fit
both budgets and all four original-average caps. The low-mass
construction supplies the sparse branch. Windows give one way to
supply the cover. Existence of cuts and a cover meeting these
bounds for arbitrary full-free input remains open.
[Chosen packed split](OnlineReachabilityPreservers/SynchronizedFullReturnErasure.lean#L155)
· [Indexed window witness](OnlineReachabilityPreservers/SynchronizedRankBoundaryCover.lean#L247)
· [Distinct nonempty window witness](OnlineReachabilityPreservers/SynchronizedRankBoundaryCover.lean#L274).

At full cutoff seven the two-step return test can include the
comparisons around the return. Suppose two detour arcs project to
the same parent. A forward comparison on that parent between the
start of the first arc and the end of the second would give a
forbidden smaller bridge. Their order is therefore reversed, with
both vertices strictly inside the original return interval. The
endpoint pieces must retain the arc comparisons to those vertices.
If the river and an arc project to the same parent, the smaller
bridge tests force both river endpoints strictly inside that arc
in the original order. A two-step return then crosses the pieces
at one end. Opposite comparisons still have to stay together.
[Two extending arcs](OnlineReachabilityPreservers/CyclicSplits.lean#L1260) · [Nested river](OnlineReachabilityPreservers/CyclicSplits.lean#L1269) · [Projection through seven](OnlineReachabilityPreservers/CyclicSplits.lean#L1505).


Pieces separated in the original row order rule out nesting.
The extending-arc case needs two vertices strictly between the
return endpoints. Thus an original position difference of at
most two for every crossed two-step return suffices for the
two-step tests on separated pieces. The erasure test also
allows interleaved pieces and checks their retained comparisons.
With the same bounds on cut count and width and deletion of at
most \(M/5\) actual incidences, both witnesses retain at least
\(M/104\), with both budgets and all four original-average caps.
Existence of suitable cuts and erasures remains open.
[Original-span criterion](OnlineReachabilityPreservers/CyclicSplits.lean#L1306) · [Erasure test](OnlineReachabilityPreservers/FullSevenReturnErasure.lean#L13) · [Indexed witness](OnlineReachabilityPreservers/FullSevenReturnErasure.lean#L51) · [Distinct nonempty witness](OnlineReachabilityPreservers/FullSevenReturnErasure.lean#L79).

The indexed rows `[0,1,2,3,4]`, `[4,0]` and five empty rows exclude
full bridges at every size. At original path width four, the labelled
group based at vertex 0 in the first row has size two and every
labelled group fits. In the unlabelled radius-two graph, returns that
revisit the first row join all five vertices. The original labelled
test yields the frozen quarter-mass witness at full cutoff seven.
[Full exclusion](OnlineReachabilityPreservers/FullSevenPathLinkAudit.lean#L25) · [Exact widths](OnlineReachabilityPreservers/FullSevenPathLinkAudit.lean#L69) · [Component sizes](OnlineReachabilityPreservers/FullSevenPathLinkAudit.lean#L77) · [Frozen witness](OnlineReachabilityPreservers/FullSevenPathLinkAudit.lean#L99).

The factor-four block split from the frozen cleaning argument can also
create a full size-seven bridge before trimming and peeling in the dense
branch. Add 161 private vertices before the four-vertex path in the
example, and take the disjoint union with the side-40 layered lattice.
The ambient budgets are \(n=16{,}793{,}600{,}168\) and
\(p=4{,}096{,}000{,}006\). The incidence mass is
\(M=167{,}936{,}000{,}175>8\max(n,p)\), with one common vertex at most
for any pair of rows. Lean checks full exclusion at every size and
that opposite-intersection pruning keeps the entire input. The actual
block widths \(\lfloor 4M/n\rfloor=39\) and
\(\lfloor 4M/p\rfloor=163\) leave the cyclic part's vertex copies
together and create the same seven-bridge. This identifies a failure
of the block-splitting step on a dense input.
[Checked dense block split](OnlineReachabilityPreservers/FrozenWidthSplitAudit.lean#L539).

The same dense input passes the short-span repair. Only the padded
four-vertex row splits. Its 161 private vertices occur on no other row.
A tested return therefore has both endpoints among the four consecutive
core positions, so its parent span is at most three. At every requested
full cutoff \(k\ge7\), the cover and trimming give a witness of at least
\(M/27\) with both original budgets and all four original caps. The
unrestricted existential claim remains open.
[Span bound](OnlineReachabilityPreservers/FrozenWidthSplitAudit.lean#L599)
· [Checked dense repair](OnlineReachabilityPreservers/FrozenWidthSplitAudit.lean#L651).

Cuts between precedence components give another sufficient hypothesis
for cleaning cyclic paths. The precedence graph has an arc for each
strict comparison on an original path. Along a projected chain, the
component ranks are nondecreasing. When a parent occurs twice in
different pieces, the rank separation puts the first entrance before
the last exit in that parent. Shortcutting this section keeps the river
and the last arc's parent, so ordering the pieces by parent also
preserves the half-bridge arrival condition.

If each simple path contains at most \(\lfloor M/p\rfloor\) vertices
in any one component, whole visits pack into pieces of width
\(\lfloor4M/p\rfloor\) within four thirds of the path budget.
With positive budgets and \(M\) at least both budgets, the cleaned
family keeps at least \(M/16\) and satisfies both budgets and all four
original-average caps. Full exclusion is preserved at the input cutoff,
including exclusion at all sizes. Half exclusion additionally uses an
upper cap on all input degrees, a cutoff of at most four, or full
exclusion through two less than the half cutoff.

The same cuts work if each component visit fits the full upper length
cap \(L=\lfloor4M/p\rfloor\). Each pair of adjacent packed pieces has
combined length at least \(L+1\). Counting disjoint adjacent pairs
gives at most three halves of the path budget. When \(M\ge 2n\), the
degree split expands the vertex budget by at most \(9/7\).
Restriction and peeling then keep \(M/54\) with both original budgets
and all four caps. If \(M<2n\), the sparse construction suffices.
The bridge guarantees and the half degree-splitting conditions stay
the same.
[Component split and cleaning proofs](OnlineReachabilityPreservers/ComponentSplitCleaning.lean).

For half exclusion at cutoff \(k\), it suffices to test degree-copy and
width-piece returns after selecting a rectangle and erasing incidences.
The degree test uses each copied parent restricted to the vertices that
survive in its own pieces. The width test uses the actual retained
comparison graph and the before relation of the original copied parent.
Both return radii are \(\max(0,k-3)\). If the rectangle pays the deletion
cost, two original-average peeling charges, and retention \(M/r\), the
witness preserves exclusion through \(k\) with both budgets and the four
original-average caps. The feasible literal transfer uses \(k\ge2\) and
\(r\ge8\). The existence of a paying certificate for every high-mass
half-free input remains open.
[Projection on retained pieces](OnlineReachabilityPreservers/HalfWidthRectangleRepair.lean#L39)
· [Supported erasure](OnlineReachabilityPreservers/HalfWidthRectangleRepair.lean#L94)
· [Literal witness](OnlineReachabilityPreservers/HalfWidthRectangleRepair.lean#L167).

At \(M>8\max(n,p)\), choose a rectangle carrying at least \(27M/31\)
within the original budgets. Suppose each tested backward width walk on
its pieces has span at most \(\lfloor L/3\rfloor\) in its copied parent.
Mark the first \(\lfloor L/3\rfloor\) entries of every noninitial block
before restricting to the rectangle. Erase the marked incidences in the
rectangle. The whole mark set costs at most \(M/3\), and the erasure
removes all such width returns. The
degree test only uses the surviving incidences in their reconstructed
parents. If that test passes, the same arithmetic as for the full
width-cover bound pays both original peeling charges and gives \(M/27\)
retention. Simple half-free inputs with positive budgets and
\(M\ge\max(n,p)\) keep their original cutoff \(k\ge2\), both budgets,
and the four original caps. The low-mass case needs no rectangle certificate.
[Shared erasure budget](OnlineReachabilityPreservers/FrozenCappedRectangle.lean#L62)
· [Supported short-span repair](OnlineReachabilityPreservers/HalfWidthRectangleBoundary.lean#L31).

If visits longer than \(L\) contain at most \(M/56\) incidences, remove
each such visit as a whole. The test uses the original precedence
components. The new precedence graph only loses comparisons, so its
components subdivide the original ones. The retained mass is at least
\(55M/56\), and every remaining visit fits \(L\). In the dense case the
two support ratios give a rectangle with at least \(55M/108\) incidences
before peeling. Peeling at the original averages loses at most \(M/2\).
The resulting \(M/108\) guarantee includes both budgets and all four
original-average caps. Full exclusion survives at any finite cutoff or at
all sizes. Half exclusion uses the same three degree-splitting conditions.
The unrestricted cyclic existence question remains open.
[Removing long original visits](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1072)
· [Full exclusion at all sizes](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1149)
· [Half exclusion](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1166).

At cutoff \(k\), ordered disjoint pieces of one path can be cut wherever
there is no return from a later piece to an earlier one in at most
\(\max(0,k-3)\) precedence edges. A repeated river parent must occur at
an interior arc, since a first or last arc shares a corner with the
river. A short return then starts or ends at the nearer corner of the
interior arc. When two arc parents recur in reverse piece order, the
return uses only the steps strictly between those arcs. Forward
repetitions can be shortened while keeping the river and last arc's
parents. This preserves half exclusion in parent arrival order.
[Full bridge criterion](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1333)
· [Half bridge criterion](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1347).

If the precedence graph has no directed cycle of length at most
\(k-2\), all contiguous cuts meet this test. In the degree split, the
original river endpoints are distinct. A collision of projected detour
corners with one exterior arc would give a size-two bridge with the
river. Every remaining collision closes a walk of length at most
\(k-3\). Excluding those cycles alone preserves half exclusion in
the degree split with the original arc and river indices. The width-block construction gives
both budgets, the original four caps, and \(M/16\) in either bridge mode
on a simple family of mass at least both positive budgets. If rowwise
deletions of at most \(M/18\) incidences suffice to eliminate the short
cycles, it gives \(M/32\) under the same original caps. The support
restriction keeps at least \((9/16)(17/18)M=17M/32\), and peeling loses
at most \(M/2\). The existence of a suitable cleaning for every cyclic
input is still open.
[Half exclusion after a degree split](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1399)
· [Factor-four cleaning](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1596)
· [Cleaning after deletions](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1644).

[Last-arc-preserving vertex projection](OnlineReachabilityPreservers/BridgeVertexProjection.lean)
erases closed sections of the projected chain. If the projected
terminal corner has no earlier occurrence, both the last arc and
the river survive. An earlier occurrence of that corner must follow
at least two arcs, since one exterior arc would give a size-two
bridge. It therefore yields a walk of length at most \(\max(0,k-3)\)
between two copies of the same vertex. Excluding just these walks
between distinct copies preserves half exclusion in the degree split.
Together with the width-cut condition, this gives \(M/16\) under the
same original budgets and caps.
[Cleaning with the copy-return test](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1885).

[The actual-piece width test](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2142)
searches for short returns among strict comparisons within the copied
path pieces. A hypothetical bridge in those pieces uses only those
edges. The original width-cut condition implies this test by projecting
each edge of the bounded return. The converse fails at the original
widths on twelve vertices, ten rows, and mass twelve. The long row
\((0,1,2,3,4,5)\) is cut at width four. Four intervening singleton
rows \((0)\) put the last nonempty row \((5,0)\) in a different
copy of vertex 0. Its step from 5 reaches the later copy, and the
copied pieces contain no short return to the earlier copy across the
cut at cutoff seven. The new criterion gives \(M/16\) with the
original budgets and caps, using one of the degree-split conditions
in half mode.
[Checked width-test separation](OnlineReachabilityPreservers/ActualPieceReturnAudit.lean).

[The earlier-block test](OnlineReachabilityPreservers/BackwardCopyReturns.lean)
uses the first occurrence of the projected terminal vertex in the
copied chain. If that occurrence is before the last corner, the
prefix projects to a bridge with its last arc preserved. The original
half-bridge exclusion puts that arc after the river, so the endpoint
of the prefix lies in a later degree block than the river endpoint.
Only a copied walk of length at most \(\max(0,k-3)\) returning to an
earlier block needs to be ruled out. In the twelve-vertex example,
the copied rows have a two-step return to a later copy of vertex 0,
and no short return to an earlier copy. With the actual-piece width
test the earlier-block criterion gives \(M/16\) with both original
budgets and all four original-average caps at the chosen half cutoff.
[Checked direction of the example](OnlineReachabilityPreservers/ActualPieceReturnAudit.lean).

[Choosing cuts on the copied rows](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2236)
tests the boundaries before splitting the paths. A run ends only at
a boundary with no short return across it in the copied-row graph.
If the degree split preserves the requested bridge exclusion, packing
whole runs preserves that exclusion too. With all runs at most the
factor-four path width, the witness keeps at least \(M/54\). With
each run at most the original mean path length rounded down, it keeps
\(M/16\). Both guarantees use the two original budgets and all four
original-average caps. The twelve-vertex example has an original
run of length six and only singleton runs after degree copying.
[Checked run sizes](OnlineReachabilityPreservers/ActualPieceReturnAudit.lean).

[Deleting long runs from fixed copies](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2352)
uses the sparse full-bridge-free witness when \(M<2n\). In the
dense case it fixes the original degree labels and safe boundaries
on the copied rows. Remove runs longer than the original factor-four
path width. Every retained comparison still belongs to the copied
family, so the same safe boundaries are valid. If the degree split
preserved the chosen bridge exclusion and the deleted runs contain
at most \(M/56\) incidences, the witness keeps at least \(M/108\)
within both original budgets and all four original-average caps.

[Clipping copied runs at the width](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2530)
keeps the first \(\min(L,R)\) incidences from a run of length \(R\),
using the same degree copies and boundaries. The total loss is
exactly \(\sum_R\max(0,R-L)\), counted separately over the occupied
runs on each row. If the loss is at most \(M/56\), the same \(M/108\)
guarantee holds in either mode under the original degree-split
premise. Both original budgets and all four original-average caps
hold.
[Exact excess accounting](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2492).

[Deletions on fixed degree copies](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2620)
retain the original degree labels and recompute the width pieces on each
surviving row using the original width \(\lfloor4M/p\rfloor\).
The [return criterion](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2049)
uses only precedence steps on those surviving pieces. If the copied
input already satisfies the required exclusion, losing at most
\(M/18\) incidences and passing this test gives both original budgets,
all four original-average caps, and mass at least \(M/32\) in either mode.
In a [five-vertex example](OnlineReachabilityPreservers/ActualPieceReturnAudit.lean#L146)
with mass 18, the pieces of the full copied rows fail the test at cutoff
seven. Deleting one incidence on the return row makes the test succeed.

The [row deletion theorem](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2553)
also accepts the required exclusion proved directly on the surviving
copied rows. For half bridges, the [earlier-copy test](OnlineReachabilityPreservers/BackwardCopyReturns.lean#L132) suffices
there. When the projected terminal occurs at an internal corner, take
the prefix ending at its first occurrence. The shorter projected bridge
has a last arc after the river. The original
degree labels of the surviving incidences still obey the original
arrival order. Thus the [combined half-bridge theorem](OnlineReachabilityPreservers/BackwardCopyReturns.lean#L249)
tests both kinds of return after up to \(M/18\) deletions, with mass at
least \(M/32\), both original budgets, and all four original-average caps.

A checked five-vertex, 35-row example has mass 40, degree width 32,
and path width four. The original rows exclude every half bridge. The
[actual degree split creates a half-5-bridge](OnlineReachabilityPreservers/VertexSplitAudit.lean#L309). Deleting
one incidence on the reverse step leaves mass 39 and passes
[both tests at the original widths](OnlineReachabilityPreservers/VertexSplitAudit.lean#L334).

A second example uses twelve vertices, forty-three indexed rows and mass
forty-eight. It uses all twelve vertices and includes repeated singleton
rows. Its first-row map is injective, so every row already meets each
first-occurrence group in at most one vertex. The opposite comparisons
\(3\to2\) and \(2\to3\) cross groups. The original family excludes half
bridges at every size. The standard degree split at \(\lfloor4M/n\rfloor=16\)
creates a half-five bridge using the two different copies of vertex two.
The path width is four and each row has length at most two.
[Original exclusion](OnlineReachabilityPreservers/FirstOccurrenceDegreeSplitAudit.lean#L62)
· [Parameters](OnlineReachabilityPreservers/FirstOccurrenceDegreeSplitAudit.lean#L89)
· [Original group condition](OnlineReachabilityPreservers/FirstOccurrenceDegreeSplitAudit.lean#L100)
· [Opposite comparisons across groups](OnlineReachabilityPreservers/FirstOccurrenceDegreeSplitAudit.lean#L107)
· [Degree-split bridge](OnlineReachabilityPreservers/FirstOccurrenceDegreeSplitAudit.lean#L115).

The half-bridge projection also works for an arbitrary ranked copy
alphabet. The copy label is determined by the original vertex and the
rank, and ranks of terminal incidences are monotone in the original
row order. For simple input excluding half bridges through the cutoff,
assume mass \(M\) at least both positive budgets. Require the copied rows
to project row by row to the original vertex lists in order. When both
return tests pass, each copied degree fits the original cap, and the
number of copy labels is at most \(4n/3\), the frozen witness retains at
least \(M/16\) within both original budgets and all four caps.
[Ranked projection](OnlineReachabilityPreservers/BackwardCopyReturns.lean#L26) · [Cleaning at the original widths](OnlineReachabilityPreservers/BackwardCopyReturns.lean#L269).

In the same 40-incidence example, split vertex 3 as well as vertex 2 and
use the six occupied copies as labels. This choice keeps all incidences
before path splitting and passes both return tests at cutoff five.
The witnesses use the same degree and path widths. The checked
\(M/16\) result keeps both original budgets and all four original caps.
[Alternate degree copies](OnlineReachabilityPreservers/VertexSplitAudit.lean#L549).

One way to assign the ranks is to choose safe gaps in arrival order
separately for each original vertex. With radius \(r=\max(0,k-3)\), a
return across a gap would need a first step on a later row and a last
step on an earlier row, joined by at most \(r-2\) steps in the original
precedence graph. Every gap is safe when the radius is below two.
Label each incidence by its vertex and the last chosen gap at its
arrival, using rank zero if no gap has been reached. Only occupied
labels count toward the copy budget. If their degrees and label count
meet the bounds of the ranked-copy theorem and the width pieces pass
their return test, the frozen witness retains at least \(M/16\) with
half exclusion through \(k\), both budgets, and all four frozen caps.
[Safe gap test](OnlineReachabilityPreservers/BackwardCopyReturns.lean#L301) · [Cleaning from chosen gaps](OnlineReachabilityPreservers/BackwardCopyReturns.lean#L447).

The degree-side count can follow from a run bound. Assume each run
between chosen safe gaps contains at most \(\lfloor M/n\rfloor\)
incidences of its vertex. Choose stride \(W=\lfloor3M/n\rfloor+1\).
Group runs by the quotient of their starting occurrence count by
\(W\). Each resulting copy holds at most
\(W+\lfloor M/n\rfloor-1\le\lfloor4M/n\rfloor\) incidences. The total
number of possible labels is at most \(n+\lfloor M/W\rfloor\), so it
fits the four-thirds support bound. A putative backward return between
distinct copies must cross a chosen safe gap. Passing the return test on the
resulting width pieces gives the same frozen \(M/16\) half-exclusion
with both original budgets and all four caps.
[Packing degree runs](OnlineReachabilityPreservers/PackedDegreeGaps.lean#L236).

The path-side result starts with admissible simple copied rows of mass
\(M\) at least both positive budgets. The rows have at most \(4n/3\)
labels and meet the original degree cap. Choose path gaps with no
backward return of at most
\(\max(0,k-3)\) edges in the precedence graph of those rows. If every
run fits the original mean length rounded down, greedy packing keeps
both original budgets, all four frozen caps and at least \(M/16\) of
original mass in either bridge mode.
[Chosen path gaps](OnlineReachabilityPreservers/PackedDegreeGaps.lean#L274).

The two packings compose. The original simple rows exclude the chosen
bridges through \(k\) and their mass \(M\) is at least both positive budgets.
Choose degree runs of size at most \(\lfloor M/n\rfloor\) and then path runs of
size at most \(\lfloor M/p\rfloor\) on the resulting rows. Half mode requires
each chosen degree gap to pass the earlier-copy return test on the
original graph. In both modes the path test uses the full precedence
graph of the resulting copied rows.
Packing preserves the full original mass. Restricting the supports and
peeling give at least \(M/16\) with both budgets and all four frozen caps.
[Compose the two packings](OnlineReachabilityPreservers/PackedDegreeGaps.lean#L295).

The mean-run and factor-four run bounds can both fail. On \(2m-1\)
vertices, take one row of increasing even labels and the \(2m-2\) rows
\([i,i-1]\) for \(i>0\). The simple paths have unique intersections, mass
\(5m-4\), degree at most three, and full bridge exclusion at every cutoff.
At cutoff \(k\ge 5\), a two-edge return through an odd vertex crosses
each interior gap of the even row. Every safe choice leaves a run of
length \(m\). The prescribed degree stride keeps each vertex in copy block
zero, so the obstruction persists for every choice of degree gaps. For
\(m\ge 10\) the original upper width is at most nine. A separate low-mass
construction achieves the frozen caps, both budgets, and at least
\(M/8\) for \(m>0\) and \(k\ge 2\).
[Forced run after degree packing](OnlineReachabilityPreservers/ForcedPathReturnRuns.lean#L303) · [Separate frozen witness](OnlineReachabilityPreservers/ForcedPathReturnRuns.lean#L353).

A rank test on the actual pieces can handle those returns. The parent
rows exclude the selected bridges through \(k\). Every strict comparison
in a piece occurs in its parent. Require rank to increase weakly along
every surviving comparison and distinct pieces of one parent to have
disjoint sets of ranks. For a river
comparison that strictly increases rank, rule out a detour of at most
\(k-1\) edges in the precedence graph which omits that piece. Any bridge
through \(k\) would then stay at one rank. Its arc and river labels project
to distinct parent rows, preserving the cutoff in both modes when the
pieces retain parent arrival order. The forced-run family preserves both
exclusions in the standard contiguous blocks at each fixed width of at
least two. For
\(m\ge 10\) and \(k\ge 5\), the original-width split passes the rank test
and still contains the two-edge return across its first width cut.
[Rank test](OnlineReachabilityPreservers/BridgeRiverRanks.lean#L43) · [The original-width split](OnlineReachabilityPreservers/ForcedPathReturnRuns.lean#L560).

The rank condition has a finite component test. Start with the actual
piece comparisons. Add the reverse of each possible river comparison
whose endpoints have a detour of at most \(k-1\) edges in the graph
omitting that piece. A suitable rank exists exactly when different
pieces of one parent meet disjoint strongly connected components of
this graph. Start with simple paths of mass \(M\) at least both positive
budgets. If degree copying preserves the chosen exclusion and its
original-width pieces pass the component test, the cleaned witness meets
both budgets and all four frozen caps and keeps at least \(M/16\) in either
mode.
[Rank existence](OnlineReachabilityPreservers/RiverDetourComponents.lean#L99) · [Frozen cleaning from the component test](OnlineReachabilityPreservers/RiverDetourComponents.lean#L148).

Each bridge through \(k\) lies in one component of the constraint graph.
If different pieces of the same parent meet that component, test short
returns using only the vertices and comparisons in the component.
The return radius is \(\max(0,k-3)\) and the comparisons between pieces
use the copied parent rows. Start with simple paths, positive budgets and
mass \(M\) at least both budgets. With admissible degree copies, passing
this test at the two original widths preserves either bridge exclusion
and gives a frozen witness with mass at least \(M/16\), both budgets and
all four caps.
[Restriction proof](OnlineReachabilityPreservers/BridgeRiverRanks.lean#L103) · [Component return test](OnlineReachabilityPreservers/RiverDetourComponents.lean#L171) · [Frozen witness](OnlineReachabilityPreservers/RiverDetourComponents.lean#L192).

A separate projection works for disjoint pieces that may interleave
within their parent rows. Require each original comparison between
different pieces of the same parent to have no projected return within
\(\max(0,k-3)\) edges. The lift takes the detour after its last
visit to the river parent, then shortcuts other repeated parents
in their row order. It preserves the river parent and the last
arc parent, so the same cutoff holds in full mode and in half
mode when pieces follow their parents’ arrival order.
[Return condition](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2639) · [Bridge projection](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2649) · [Full bridge exclusion](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2762) · [Half-bridge exclusion](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2779).

For the vertex-copy step, the two copies of a repeated projected corner
must be nonconsecutive along the detour and cannot be the two river
endpoints. The first and last arcs of the closed projected part are on
distinct rows. The interior return takes at most \(\max(0,k-4)\) steps
in the original precedence graph. If the copies agree at the ends
of every such short return and all comparisons project to their original
rows, each bridge through the cutoff projects with distinct corners and
the same arc and river labels. This preserves either exclusion.
[Agreement of vertex copies](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2798) · [Lift with distinct projected corners](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2807) · [Preservation in either mode](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2871).

For simple rows admissible at the chosen cutoff, group the incident rows
at each vertex so the first and last rows of each tested short return are
together. Assume the groups
are disjoint and fit the degree width. Choose a valid partition with the
minimum number of groups and use the groups as copies. Every original
row is recovered by projection, each degree is within the width, and at
most one copy of each vertex is at or below half the width. For simple
input, the copies preserve the chosen full or half exclusion.
[Short-return pairs of incident rows](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L14) · [Bounded degree groups](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L21) · [Admissible capped degree copies](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L140).

Start with simple rows whose mass \(M\) is at least both positive
budgets. If standard degree copying at the original width preserves
the cutoff, protect the endpoints of each row comparison with a
backward return through \(\max(0,k-3)\) in the copied precedence graph.
If each protected support fits the original path width, pack it
into block zero and keep the row order within each piece. This
keeps every incidence before trimming and yields the indexed
\(M/16\) witness with the cutoff, both budgets and all four frozen caps.
[Protected vertices](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L532) · [Preservation through the cutoff](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L560) · [Frozen witness at both original widths](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L589).

For simple rows already admissible at the given cutoff, the protected
endpoints can be placed in several groups per row. Assume a disjoint
partition within the path width, with both endpoints of every tested
comparison in one group. A minimum-cardinality partition has at most
one piece of length at most half the width per parent. Filtering each
row by its group keeps the original order, every incidence and every
vertex degree. It preserves the given full or half cutoff, with the
pieces in parent arrival order in half mode.
[Partition constraints](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L107) · [Minimum-size partition](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L89) · [Degree-preserving pieces](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L395).

For simple input of mass \(M\) at least both positive budgets, apply
the grouping to admissible standard degree copies at the original
width. If each copied row admits the partition at the original path
width, the full degree blocks and the pieces above half the path
width give quadratic loss bounds for the two support trims. Their
individual losses are at most \(M/12\) and \(M/8\). After frozen peeling,
the indexed witness has mass at least \(M/4\), both budgets, all four
caps and the original full or half cutoff.
[Two support trims](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L154) · [Frozen quarter-mass witness](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L547).

The two support trims also apply when the degree groups have varying
sizes. Assume simple admissible copies of mass \(M\) at least both
positive budgets, with all degrees within the original width. At most
\(n\) copy labels may have degree at or below half that width. If the
copied rows admit the short-return
path partition at the original path width, each support trim loses at
most \(M/8\). The later peeling uses the two original lower caps and
leaves a frozen witness of mass at least \(M/4\) within both budgets.
[Separate heavy-group thresholds](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L85) · [Frozen cleaning from both grouped profiles](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L276).

The path-group bound can be checked on the original rows. Exact row
projection sends every copied return and its linked component to the
original graph. Projection is injective on each copied row, so its
component size cannot grow. For simple admissible input of mass \(M\)
at least both positive budgets, bounded degree groups at the original
degree width and original row components within the original path
width give a frozen \(M/4\) witness outright. Both budgets, all four caps
and the chosen cutoff hold in either exclusion mode.
[Component size does not increase under row copying](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L196) · [Frozen cleaning under both original-width tests](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L338).

The degree grouping premise has a finite component test too. For each
original vertex, connect any two incident rows that start and end a
tested short return there. A partition respecting those links exists
at the degree width exactly when each component fits. If both the
degree and path components fit their original widths, the on-input
tests give the frozen indexed quarter-mass witness at the chosen cutoff.
[Components and bounded partitions](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L72) · [Graph of linked incident rows](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L364) · [Exact degree component criterion](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L386) · [Frozen witness from both finite tests](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L404).

For distinct nonempty simple inputs with positive budgets and mass
\(M\) at least the vertex budget, the same tests apply at every
admissible cutoff of at least two. The literal transfer gives
a distinct nonempty witness of mass at least \(M/8\), within both original
budgets and all four original caps, preserving the chosen cutoff.
[Frozen cleaning for distinct nonempty paths](OnlineReachabilityPreservers/ShortReturnDistinctCleaning.lean#L10).

Restricting simple rows to sublists can only shrink the two component
graphs and their components. Delete each incidence for which either
original component exceeds its width. The restricted rows satisfy
both component bounds at those same widths. Retained mass plus the
number of deleted incidences equals the original mass. An incidence
with two oversized components contributes one to the loss.
[Exact mass of removed incidences](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L92) · [Retained mass plus removed mass](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L99) · [Both component bounds after deletion](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L108).

The two support trims can use the smaller retained mass in their
quadratic loss bounds while keeping the original widths. For simple
admissible input of mass \(M\) at least both positive budgets, a
sublist restriction that retains at least \(2M/3\) and satisfies both
component tests at the original widths yields an indexed witness of
mass at least \(M/18\) with both budgets, the chosen cutoff and all four
frozen caps. In particular this applies when the original oversized
components account for at most \(M/3\) deleted incidences.
[Grouped width trimming after earlier losses](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L252) · [Frozen witness from a two-thirds restriction](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L158) · [Frozen witness from the overflow bound](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L200).

Within a connected component, keep the first elements in the finite
order up to the prescribed width. Disjointness ensures that a component
of size \(s\) keeps exactly \(\min(s,w)\) elements at width \(w\). The loss
over all distinct components is the sum of their excesses above \(w\).
[Bounded selection from each component](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L244) · [Exact selection size per component](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L256) · [Mass lost to component excess](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L279).

For simple rows, first clip each degree component to the vertex width
by keeping a bounded number of its row labels. Compute the path
components and clip them to the path width. Both component bounds
hold on the final sublists. The total loss is the degree excess on
the original rows plus the path excess after the degree restriction.
[Exact degree-component loss](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L63) · [Exact path-component loss](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L90) · [Successive clipping with both bounds](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L146).

For simple admissible input with mass \(M\) at least both positive
budgets, compute the successive component excesses at the original
widths. If their sum is at most \(M/3\), the indexed frozen witness
has mass at least \(M/18\), both budgets, all four original caps and
the chosen cutoff. The same guarantee holds for literal distinct
nonempty input and output at cutoff at least two.
[Indexed excess criterion](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L174) · [Literal excess criterion](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L202).

For two fixed partitions of the same finite incidence set, a deleted
incidence can spend one unit of excess in both of its classes. A shared
deletion set may use at most the original excess in each class of either
partition. There is a deletion set meeting both fixed widths within a
given budget exactly when the total of the two excesses is at most
that budget plus the size of some shared deletion set. This comparison
uses the original class labels throughout.
[Exact criterion for two partitions](OnlineReachabilityPreservers/SharedCapacityClipping.lean#L87).

Maximizing the size of the shared set over the finite set of candidates
gives the exact minimum number of deletions for those fixed partitions.
It is the combined original excess minus the maximum shared size. A
deletion set attaining this number meets both widths.
[Maximum shared credit](OnlineReachabilityPreservers/SharedCapacityOptimum.lean#L30) · [Budget equivalence](OnlineReachabilityPreservers/SharedCapacityOptimum.lean#L72) · [Attained minimum](OnlineReachabilityPreservers/SharedCapacityOptimum.lean#L91).

Apply the fixed-partition criterion to the degree and path components
of the original simple admissible rows. An incidence has one class on
each side. The two class-excess sums are the original short-return
excesses at the two widths. If a shared set spends at most each class's
original excess and the combined excess is at most
\(\lfloor M/3\rfloor\) plus its size, delete at most
\(\lfloor M/3\rfloor\) incidences to fit both original component widths.
The recomputed components on the retained rows fit as well. With
positive budgets and original mass \(M\) at least both budgets, this
gives a frozen \(M/18\) witness with the same cutoff, both budgets and
all four caps. Feasible literal distinct nonempty input also gives a
distinct nonempty witness at cutoff at least two.
[Degree class excess](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L106) · [Path class excess](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L119) · [Shared deletion certificate](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L131) · [Indexed frozen witness](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L224) · [Literal frozen witness](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L245).

For simple input rows at a fixed cutoff, each recomputed degree or path
class after rowwise deletion lies within one original class. Total excess
on each side therefore cannot
increase at a fixed width. When deletions spend at most the original
excess in each class of both fixed partitions, the two fixed excess sums
decrease by exactly the number of deletions. Recomputing the components
reduces each excess by at least that much and can reduce it further by
splitting a class.
[Fixed-label accounting](OnlineReachabilityPreservers/SharedCapacityClipping.lean#L150) · [Excess under refinement](OnlineReachabilityPreservers/SharedCapacityClipping.lean#L167) · [Excess under sublists](OnlineReachabilityPreservers/ShortReturnExcessRefinement.lean#L63) · [Excess saved after recomputation](OnlineReachabilityPreservers/ShortReturnExcessRefinement.lean#L78).

An arbitrary rowwise restriction of simple admissible input can precede
component clipping. Compute both clips at the original widths after
the restriction. Charge the original mass lost in the first deletion,
the degree excess of the restriction and the path excess after degree
clipping. If the total charge is at most a third of the original mass,
the frozen witness keeps at least \(M/18\), the chosen exclusion and
all four caps within both original positive budgets. The original
mass must be at least both budgets. Using the two recomputed excesses
before either clip also suffices, since degree clipping cannot increase
path excess. The successive version gives a literal distinct nonempty
witness for feasible literal input at cutoff at least two.
[Exact successive excess expression](OnlineReachabilityPreservers/ShortReturnClippingAfterDeletion.lean#L10) · [Clipping after a restriction](OnlineReachabilityPreservers/ShortReturnClippingAfterDeletion.lean#L19) · [Both excesses before the clips](OnlineReachabilityPreservers/ShortReturnClippingAfterDeletion.lean#L46) · [Literal witness after a restriction](OnlineReachabilityPreservers/ShortReturnClippingAfterDeletion.lean#L75).

A seven-vertex spine with its six adjacent backward darts attaches at
vertex zero to a ten-leaf bidirected star. With padding for indexed
rows, the original budgets are 48 and 59, the mass is 59, and both
frozen widths are four. The rows exclude every full bridge. At cutoff
seven its center degree class has size 22 and the spine path class has
size seven. They share at most one incidence, so capping both original
classes requires at least 20 deletions, exceeding the one-third deletion
allowance of 19. Delete the incidence of vertex three on the reverse row from
four to three. The recomputed path excess is zero and the degree
excess is at most 18. The initial deletion and both clips now fit the
budget, giving a frozen \(M/18\) witness at any chosen full cutoff
within both original budgets and all four caps.
[Original widths](OnlineReachabilityPreservers/ShortReturnRecomputedExample.lean#L24) · [Original full exclusion](OnlineReachabilityPreservers/ShortReturnRecomputedExample.lean#L178) · [Fixed-class lower bound](OnlineReachabilityPreservers/ShortReturnRecomputedExample.lean#L436) · [Path excess after one deletion](OnlineReachabilityPreservers/ShortReturnRecomputedExample.lean#L215) · [Frozen full witness](OnlineReachabilityPreservers/ShortReturnRecomputedExample.lean#L256).

Arbitrary initial sublists can also precede the shared deletion test.
At the original widths, compute both component excesses on the
retained rows and choose a feasible shared set there. Add the initial
mass lost to the two new excesses, then subtract the shared set size.
If the resulting charge is at most \(\lfloor M/3\rfloor\), the frozen
witness retains at least \(M/18\) with the chosen exclusion, both
original positive budgets and all four caps. The simple admissible
original input must have mass at least both budgets. For feasible
literal distinct nonempty input, the retained witness can also be
distinct and nonempty at cutoff at least two.
[Each excess bounds the shared set](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L171) · [Restriction at prescribed widths](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L188) · [Shared excess after a restriction](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L269) · [Literal recomputed shared witness](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L307).

When differently labelled row families can meet only at one fixed
common vertex, any bridge stays within its river's family. The first and last
steps outside that family would require the shared vertex at two
different corners. Combining such families preserves either bridge
exclusion through any common cutoff with the original arrival order.
[Localize a bridge at a one-vertex intersection](OnlineReachabilityPreservers/BridgeAtJoint.lean#L13) · [Preserve both exclusions](OnlineReachabilityPreservers/BridgeAtJoint.lean#L56).

A checked shared-deletion instance attaches two reversed length-15
rows and a 10-leaf bidirected star at their common center. The original
budgets are 57 and 22, the mass is 70, and the two widths are four and
twelve. It excludes every full bridge. At cutoff seven the sum of the
original excesses is at least 24, above the deletion budget of 23.
There is a deletion set of size 22 that leaves all degrees at most four
and all lengths at most twelve. The fixed-partition equivalence gives
a shared certificate at every cutoff. This supplies a frozen
\(M/18\) witness with the chosen full cutoff, both original budgets
and all four caps.
[Original full exclusion](OnlineReachabilityPreservers/ShortReturnSharedExample.lean#L194) · [Original widths](OnlineReachabilityPreservers/ShortReturnSharedExample.lean#L202) · [Shared certificate at budget 22](OnlineReachabilityPreservers/ShortReturnSharedExample.lean#L264) · [Frozen full witness](OnlineReachabilityPreservers/ShortReturnSharedExample.lean#L281) · [Failure of separate excess charging](OnlineReachabilityPreservers/ShortReturnSharedExample.lean#L429).

For simple rows, standard degree copying preserves full exclusion
through any chosen cutoff. For such input that excludes full bridges
through the cutoff and has mass at least both positive budgets,
the original path-component bound alone gives the frozen quarter-mass
witness. A restriction retaining at least two thirds of the original mass and
passing the same path test also suffices for a frozen \(M/18\) witness.
In particular it suffices that original path excess is at most \(M/3\).
The latter conclusion has a literal distinct nonempty version at
cutoff at least two, with the same budgets, cutoff and four frozen caps.
[Full cleaning with the original path bound](OnlineReachabilityPreservers/ShortReturnFullCleaning.lean#L11) · [Full cleaning after a path-only restriction](OnlineReachabilityPreservers/ShortReturnFullCleaning.lean#L28) · [Full cleaning from path excess](OnlineReachabilityPreservers/ShortReturnFullCleaning.lean#L47) · [Literal full-bridge witness](OnlineReachabilityPreservers/ShortReturnFullCleaning.lean#L62).

The path-component criterion also applies in half mode whenever standard
degree copying preserves half exclusion by the existing sufficient test.
The degree test holds when the precedence graph has no cycle of length
at most \(k-3\), when \(k\le4\), when full bridges are excluded
through \(k-2\), or when every degree is already within the original width.
For a simple admissible input with positive budgets and mass at least
both budgets, the original path components fitting the original width
give a frozen witness of mass at least \(M/4\). Restricting to sublists
that retain at least \(2M/3\) and pass both the degree-safety and path
tests gives mass at least \(M/18\). Clipping at most \(M/3\) by path
excess alone guarantees this bound when the original degree test holds,
since that test survives taking sublists at the original width. At
\(k\ge2\), the path-excess result also gives a distinct nonempty
witness for a feasible literal input.
[Degree test](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1550) · [Degree test after sublists](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L11) · [Original path room](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L52) · [Path room after restriction](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L126) · [Path-excess witness](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L148) · [Literal path-excess witness](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L172).

Another path test keeps the labels of the original degree copies after
deletion. For positive budgets and original mass \(M\) at least both
budgets, require a simple copied restriction of mass \(K\ge2M/3\) that
excludes the selected bridges through the cutoff. Require its path
components, computed on the surviving copies, to fit the original width.
The original degree profile supplies a fixed vertex support and loses
at most \(M/12\).
The path support loses at most \(K^2/(8M)\). Together they retain at
least \(19M/36\) before enforcing the lower caps, giving a frozen
witness of mass at least \(M/36\) within both original budgets and all
four caps. Initial deletion and subsequent path clipping can share the
one-third loss budget. Full exclusion on the original rows certifies
the initial copies. In half mode, start with half exclusion on the
original rows. The earlier-copy return test on the surviving copies
then certifies their half exclusion before clipping.
[Fixed-copy restriction](OnlineReachabilityPreservers/ShortReturnFixedCopyCleaning.lean#L33) · [Shared loss budget](OnlineReachabilityPreservers/ShortReturnFixedCopyCleaning.lean#L174) · [Full test on the copied graph](OnlineReachabilityPreservers/ShortReturnFixedCopyCleaning.lean#L209) · [Half exclusion on retained copies](OnlineReachabilityPreservers/ShortReturnFixedCopyCleaning.lean#L233).

The component clipping loss is optimal among subsets with at most the
given width in each original component. A nondecreasing vertex rank on
every strict comparison is one way to bound that loss. A comparison
with a backward return has equal ranks at its endpoints, so each
short-return component lies within one rank class. If a rowwise selection
keeps at most the original path width per rank class, component clipping
keeps at least as much mass. For a simple full-bridge-free input through
the chosen cutoff with mass at least both positive budgets, a selection
of at least two thirds of the original mass on the standard degree
copies gives a frozen \(M/36\) witness with both budgets, all four caps
and full exclusion through that cutoff.
[Optimal clipping for fixed components](OnlineReachabilityPreservers/ShortReturnRankedExcess.lean#L12) · [Rank bound on total excess](OnlineReachabilityPreservers/ShortReturnRankedExcess.lean#L51) · [Frozen full-bridge witness from copied ranks](OnlineReachabilityPreservers/ShortReturnRankedExcess.lean#L92).

A second full-mode example uses indexed rows with budgets 51 and 23, two opposing
length-21 rows, and three singleton incidences for each of seven
vertices between those rows. Its mass is 63 and its frozen widths are
four and ten. The two long original path components each have size 21
at cutoff seven, so their combined excess is at least 22. This exceeds
one third of the mass. Standard degree copying assigns different
labels on the two long rows at those seven vertices. A nondecreasing
rank on the copied rows lets a bounded selection keep 55 incidences,
so the copied path excess is at most eight at every cutoff. The
original rows exclude every full bridge and the copied path criterion
gives a frozen witness at any chosen cutoff within both original
budgets and all four caps.
[Original widths](OnlineReachabilityPreservers/ShortReturnCopiedRankExample.lean#L23) · [Full exclusion](OnlineReachabilityPreservers/ShortReturnCopiedRankExample.lean#L54) · [Original path test fails](OnlineReachabilityPreservers/ShortReturnCopiedRankExample.lean#L144) · [Copied path excess bound](OnlineReachabilityPreservers/ShortReturnCopiedRankExample.lean#L248) · [Frozen full witness](OnlineReachabilityPreservers/ShortReturnCopiedRankExample.lean#L260).

The bidirected 23-leaf star has one row per dart, 24 vertices and 46
rows of mass 92. Every full bridge is excluded. Its original widths
are 15 for degree and eight for path length. At cutoff seven, the
center has a single degree component of size 46. Its excess of 31
already exceeds one third of the total mass. The path components
fit, so the full-mode path test gives the original-budget quarter-mass
witness at cutoff seven.
[Full exclusion at every cutoff](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L68) · [The center component](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L140) · [Original widths](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L144) · [Failure of the two-sided excess test](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L151) · [Full frozen witness at cutoff seven](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L171).

The path-partition premise has an exact finite test. Within one row,
link the endpoints of every comparison with a short backward return.
Each connected component must lie in one group of any valid partition.
When every component fits the width, the components themselves give a
valid partition. For admissible standard degree copies at the original
width, this test at the original path width gives the same indexed
\(M/4\) witness in either mode.
[Graph of linked endpoints](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L125) · [Exact component criterion](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L144) · [Frozen quarter-mass witness](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L209).

A six-vertex family with twelve indexed rows and mass twelve has one
increasing row, three disjoint backward pairs and eight empty labels.
The original degree and path widths are eight and four. At cutoff
four, all six vertices of the long row are protected, so a single
protected block would overflow. Each connected group has at most two
vertices at every cutoff. With the same widths, the partition method
gives the frozen quarter-mass witness at every full cutoff.
[Full exclusion before splitting](OnlineReachabilityPreservers/ShortReturnPieceComponentExample.lean#L43) · [Component width bound](OnlineReachabilityPreservers/ShortReturnPieceComponentExample.lean#L96) · [Single-block limit](OnlineReachabilityPreservers/ShortReturnPieceComponentExample.lean#L146) · [Frozen witness at every full cutoff](OnlineReachabilityPreservers/ShortReturnPieceComponentExample.lean#L159).

An eight-vertex example shows a limit of the disjoint-component rank test.
Its seven original rows exclude full bridges through three. Standard
width-two blocks form a directed cycle. Each vertex starts a strict
comparison in only one piece, so the pieces exclude full bridges at
every cutoff. The two pieces of the first parent share an SCC in the
detour constraint graph at every cutoff. The example uses a supplied
width of two. Its original factor-four cap is nine.
[Original exclusion](OnlineReachabilityPreservers/RiverDetourRankLimits.lean#L27) · [All-size exclusion after the split](OnlineReachabilityPreservers/RiverDetourRankLimits.lean#L64) · [Component test failure](OnlineReachabilityPreservers/RiverDetourRankLimits.lean#L72).

The same limitation occurs at the prescribed path width. Use
\(2m+16\) vertices and \(2m+3\) rows. Put two portions of eight consecutive
vertices of a directed cycle in one row. Each step on the two connecting
chains has its own row. Each chain has \(m+1\) edges, and the original
system excludes full bridges through \(m+1\). The mass is \(4m+20\) and for
\(m\ge 27\) the original factor-four path width is eight. Splitting the
original rows at that width preserves full exclusion at every size.
The two pieces of the central row share a component of the constraint
graph at every cutoff.
[Original exclusion](OnlineReachabilityPreservers/LongRankCriterionCycle.lean#L215) · [Original path width and component test](OnlineReachabilityPreservers/LongRankCriterionCycle.lean#L495).

The original factor-four degree width is seven. Every vertex has degree
at most three, so it keeps its block-zero label. The degree copies exclude
full bridges through \(m+1\). After splitting at width eight, the pieces
exclude full bridges at every size and the same two pieces still share a
component of the constraint graph. Restricting the supports of the pieces
and peeling gives a frozen witness of mass at least \(M/16\), with
both original budgets and all four caps.
[Admissibility and component test at both widths](OnlineReachabilityPreservers/LongRankCriterionCycle.lean#L706) · [Frozen witness from the original widths](OnlineReachabilityPreservers/LongRankCriterionCycle.lean#L731).

A finer finite graph joins each possible river’s start to every vertex on
a detour walk of at most \(k-1\) steps that omits the river piece. Treat these
links as undirected. Every bridge through \(k\) lies in one component.
The components refine those of the earlier graph. Check short returns
within these smaller components, or require distinct pieces of one
parent to meet disjoint components. With admissible degree copies and
the same simple input, mass and budget conditions, the short-return
test gives the frozen \(M/16\) witness at the original widths in either
mode. At both prescribed widths in the long-cycle family, each vertex
starts comparisons in only one piece. The finer graph therefore has
no edges at any cutoff and the distinct pieces pass its separation test.
[Bounded detour graph](OnlineReachabilityPreservers/RiverDetourVertices.lean#L43) · [Bridge localization](OnlineReachabilityPreservers/RiverDetourVertices.lean#L92) · [Component refinement](OnlineReachabilityPreservers/RiverDetourVertices.lean#L132) · [Frozen witness](OnlineReachabilityPreservers/RiverDetourVertices.lean#L209) · [Exact long-cycle separation](OnlineReachabilityPreservers/LongRankCriterionCycle.lean#L758).

The full bridges through \(k\) give exact constraints on the arrival
order. Require the river to precede the final arc of each such bridge.
There is a half-\(k\)-free ordering of all the rows exactly when the
directed graph of these constraints is acyclic. At the two original
widths, an acyclic graph on the pieces permits a new arrival order
without losing incidences. For simple input with mass \(M\) at least both
positive budgets, the reordered pieces give a half-\(k\)-free witness of
mass at least \(M/16\) within both original budgets and all four frozen caps.
[Exact order constraint](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L56) · [Frozen cleaning after reordering](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L228).

Taking sublists of simple pieces can only remove arrival constraints.
Keep the original degree copies and path blocks when deleting incidences.
If the surviving pieces have acyclic constraints through \(k\) and
the deletion costs at most \(M/18\), reordering, restriction and peeling
retain \(M/32\) with both original budgets and all four frozen caps.
[Constraint monotonicity](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L87) · [Frozen cleaning after arrival deletions](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L248).

For simple input of mass \(M\) at least both positive budgets, discard
unused copy and row labels when both occupied supports fit. Restricting
the labels preserves acyclicity and every retained incidence. For mass
\(K\) with \(a\) occupied vertices and \(b\) nonempty rows, peeling retains at least
\(K-aM/(4n)-bM/(4p)\). At the original widths with acyclic constraints and
both occupied supports fitting, losing at most \(M/4\) still gives an
indexed witness with at least \(M/4\), both budgets and all four frozen caps.
[Acyclicity under restriction](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L268) · [Peeling with occupied supports](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L289) · [Quarter-loss guarantee at the original widths](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L335).

An arrival constraint survives an incidence deletion exactly when some
pre-deletion bridge on the pieces retains every required corner occurrence.
Fix any injective ranking of the pieces. It respects the surviving constraints
exactly when the deletions hit every original bridge whose final arc ranks
earlier than its river. If the deletions hit every such bridge through \(k\)
and cost at most \(M/18\) actual incidences at the original widths, the
indexed half-\(k\)-free witness retains at least \(M/32\), both original
budgets and all four frozen caps.
[Survival of an arrival constraint](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L35) · [Exact cover for a ranking](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L62) · [Frozen cleaning from an incidence cover](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L83).

Choose a set of arrival edges whose removal makes the graph acyclic.
For each chosen edge, delete on its final arc piece every vertex shared
with its river piece. Each bridge giving the edge uses one of those
occurrences. The surviving graph is a subgraph of the graph with the
chosen edges removed. If the sum of the selected intersection sizes
is at most \(M/18\), this gives the indexed \(M/32\) guarantee for simple
input of mass at least both positive budgets, with all four frozen caps.
[Count of erased incidences](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L137) · [Surviving constraints](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L146) · [Frozen cleaning from selected edges](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L169).

Start with simple rows excluding half-bridges through five. Each copied
comparison projects to a comparison on the same original row. The
sufficient rank test at each vertex compares the river and final arc
of a full three-bridge ending there and the start and return rows of
a two-step return. Weak increase on these edges preserves half-five
exclusion when a vertex and rank determine its copy. Every assignment
in this test is constant on each strongly connected component. The
component ranks distinguish all different components.
[Terminal constraint graph](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L13) · [Half-five copy preservation](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L158) · [Forced equalities within components](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L174) · [Exact component ranks](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L215).

The explicit rank assignment copies each occurrence to its vertex and
assigned rank. An example on six rows already excludes half-bridges at
every size. A three-bridge and a two-step return force equal ranks for
two rows at vertex 2. The assigned ranks at that vertex decrease on the
two last rows, both of which end a comparison there. The local test
still gives half-five exclusion on the copied family.
[Vertex copying by rank](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L238) · [Original exclusion](OnlineReachabilityPreservers/HalfFiveTerminalRankExample.lean#L35) · [Rows in the same terminal component](OnlineReachabilityPreservers/HalfFiveTerminalRankExample.lean#L65) · [Half-five exclusion after copying](OnlineReachabilityPreservers/HalfFiveTerminalRankExample.lean#L77) · [Ranks decreasing in arrival order](OnlineReachabilityPreservers/HalfFiveTerminalRankExample.lean#L84).

A four-row family on six vertices excludes all full bridges. Its first
two rows share vertices 0 and 1 in reverse order. At each of these
vertices, return edges put both rows in one strongly connected component.
Every assignment passing the terminal rank test therefore gives these
two rows two common copied vertices. The test by itself can preserve
half-five exclusion while leaving repeated intersections.
[Original full exclusion](OnlineReachabilityPreservers/HalfFiveTerminalRankCoincidence.lean#L28) · [Two terminal cycles](OnlineReachabilityPreservers/HalfFiveTerminalRankCoincidence.lean#L41) · [Forced common copies](OnlineReachabilityPreservers/HalfFiveTerminalRankCoincidence.lean#L55).

The degree-copy test can use a smaller graph. Keep both rank comparisons
only for a three-bridge ending at the vertex followed by a two-step
return to it, with five distinct rows and the returning row earlier
than the river. Every projected half-five obstruction produces this
pattern. The same weak-rank inequalities still preserve half-five
exclusion. The smaller graph is empty at any vertex with no full
three-bridge ending there, including every vertex of the four-row example.
[Collision patterns](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L31) · [Subgraph of the broad test](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L63) · [Half-five preservation with the smaller graph](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L253) · [Empty smaller graph in the example](OnlineReachabilityPreservers/HalfFiveTerminalRankCoincidence.lean#L78).

For simple half-five-free input, an explicit degree-copy assignment
preserves half-five exclusion exactly when it realizes none of the
projected terminal patterns. A pattern is realized when ranks match
at all five joins, including the two joins with the river, and the
two projected terminal copies have distinct ranks. Lean lifts each
realized pattern to a half-five bridge and recovers a realized pattern
from each forbidden bridge among the copies.
[Realized joins](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L325) · [Lift to a forbidden half-five](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L370) · [Exact copy criterion](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L449).

At half cutoff five, choose an offset independently at each vertex
before splitting its incidences into consecutive arrival blocks. A
projected terminal pattern threatens exclusion only if the river and
last prefix arc land in different blocks and the two joins at the
terminal both survive. Its forbidden offsets are the boundary offsets
between the river and last prefix arc minus those that break either
terminal join. Missing every such local collision suffices to preserve
half-five exclusion. Other joins can also prevent the complete pattern
from being realized.

For simple half-five-free paths of mass \(M\) at least both positive budgets,
assume the original length cap and a permitted offset at each overfull
vertex at the original degree width \(D\). The shifted copies preserve all incidences before restriction. The
occupied copy support exceeds the occupied original support by at
most \(2M/(D+1)\). Selecting
vertices and peeling give both original budgets, all four starting
caps and at least \(M/6\) in the indexed model, or at least \(M/8\) for distinct
nonempty inputs and outputs. If the minimum occupied copy support over
the locally permitted offsets already fits the vertex budget, the
indexed witness retains at least \(M/2\).
[Boundary-offset formula](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L52)
· [Preservation](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L104)
· [Minimum occupied support](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L132)
· [Copy count bound](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L244)
· [Indexed original caps](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L268)
· [Distinct nonempty original caps](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L349)
· [Indexed half-mass witness](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L203)
· [Distinct witness when support fits](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L322).

The degree shift can also break a join away from the terminal. Assign
each projected pattern to one of four sites. These are its terminal,
the common start, the first detour join, and the middle of the return. At the
terminal, rule out a local collision. At an auxiliary site, separate
the two ranks supporting that join. A safe shift within a given
occupied-copy budget exists exactly when some assignment leaves a
permitted offset at each occupied vertex and the resulting independent
minimum support fits that budget. The criterion works on simple
half-five-free input. When the original length cap holds, the
minimum support can also be restricted and peeled under the stated
ratio and retention inequality to obtain all four original-average
caps inside both original budgets.
[Four possible sites](OnlineReachabilityPreservers/HalfFiveShiftedBlockingSites.lean#L39)
· [Permitted offsets at each vertex](OnlineReachabilityPreservers/HalfFiveShiftedBlockingSites.lean#L69)
· [Equivalence with a bounded safe shift](OnlineReachabilityPreservers/HalfFiveShiftedBlockingSites.lean#L124)
· [Original-average cleaning](OnlineReachabilityPreservers/HalfFiveShiftedBlockingSites.lean#L169).

At each vertex, put the rows involved in any projected collision constraint
first in its degree packing order. If those rows fit into one block of
the original width, all collision rank inequalities hold. Each copy degree
is within the cap, and projection recovers every original row. For simple
half-five-free input of mass at least both positive budgets with path
lengths already within the original cap, the construction gives an indexed
witness of mass at least \(M/4\) with both budgets and all four frozen caps.
[Constrained rows](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L20) · [Degree cap](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L182) · [Half-five exclusion](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L189) · [Frozen witness with capped path lengths](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L215).

To handle long rows after degree packing, protect both endpoints of each
comparison reversed on another copied row. Put the protected vertices
first in the packing order, then keep the original order within each piece.
If the protected vertices of every row fit the path width, the pieces
preserve half-five exclusion in parent arrival order. When both protected
supports fit their widths, these two packings keep every incidence before
restriction and peeling. For simple half-five-free input of mass at least
both positive budgets, the indexed witness has both original budgets,
all four frozen caps and mass at least \(M/16\).
[Protected path vertices](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L373) · [Half-five path splitting](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L416) · [Exact mass](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L403) · [Frozen cleaning with both packings](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L493).

The usual nested split example can be padded to six vertices and ten
indexed rows with mass ten. Two extra vertices belong only to the
long row and seven labels have empty rows. The original family excludes
full bridges at every size. Its prescribed widths are six for degree
and four for length. The original order of the resulting pieces contains
a half-four bridge. At every cutoff at least four, the arrival graph
has exactly one constraint, from the river on row \([2,1]\) to the first
piece of the long row. Reordering, restricting the supports and peeling
give the frozen witness at every cutoff. The earlier midpoint example
has cyclic constraints at cutoff four and admits no new order.
[Fixed-order half-four bridge](OnlineReachabilityPreservers/HalfBridgeArrivalOrderAudit.lean#L172) · [Exact single constraint](OnlineReachabilityPreservers/HalfBridgeArrivalOrderAudit.lean#L178) · [Frozen witness at the original widths](OnlineReachabilityPreservers/HalfBridgeArrivalOrderAudit.lean#L212) · [Cyclic midpoint example](OnlineReachabilityPreservers/HalfBridgeArrivalOrderAudit.lean#L230).

The midpoint obstruction also occurs at both prescribed widths in a
literal family. Add one extra vertex to the split row and 41 distinct
singleton rows. The input has 49 vertices and 45 distinct nonempty
rows of mass 56. It excludes half-bridges through four and both
factor-four widths are four. On the resulting pieces, the size-three
and size-four bridges impose a directed two-cycle. Every arrival order
fails at cutoff four and above. Four disjoint two-vertex rows give a
separate literal witness of mass eight, full exclusion at every size,
both original budgets and all four frozen caps.
[Literal input parameters](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L23) · [Original half-four exclusion](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L88) · [Cyclic constraints at both widths](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L177) · [Separate literal witness](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L193).

Deleting vertex 5 from the row \([2,5]\) leaves mass 55 and removes the
size-three constraint. The size-four bridge still violates the original
arrival order. From cutoff four onward its river-to-final-arc comparison
is the only constraint. The new order after this deletion gives an
indexed witness at every cutoff, with mass at least \(56/32\), both
original budgets and all four frozen caps.
[Retained mass](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L355) · [Half-four bridge in the retained order](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L321) · [Exact retained constraint](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L328) · [Frozen witness after reordering](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L367).

In the indexed convention, pad the four midpoint rows with eight empty
labels. The input has seven vertices, twelve row labels and mass 14.
It excludes half-bridges through four. At its original degree and path
widths eight and four, two bridges impose opposite arrival orders.
The loss bound \(M/18\) allows zero deletions in this example, so
every sublist family within that loss bound still has cyclic constraints
at cutoff four and above. The unrestricted half-four cleaning result
supplies a separate witness at cutoff four.
[Input parameters](OnlineReachabilityPreservers/HalfBridgeArrivalBudgetAudit.lean#L14) · [Original half-four exclusion](OnlineReachabilityPreservers/HalfBridgeArrivalBudgetAudit.lean#L19) · [Failure of the small-deletion premise](OnlineReachabilityPreservers/HalfBridgeArrivalBudgetAudit.lean#L86) · [Unrestricted half-four cleaning](OnlineReachabilityPreservers/FrozenHalfFourCleaning.lean#L469).

The width-cut criterion compares the quotients of original row positions
by the width \(\lfloor4M/p\rfloor\). The degree-copy projection preserves
those positions, so only pairs in different blocks need the bounded
return test. Full exclusion follows with this local premise. The earlier
sufficient conditions for the half-bridge degree split are the absence
of cycles through \(k-3\), a cutoff at most four, full exclusion
through \(k-2\), or degrees already within the upper cap. Short cycles
can remain if they create no bounded return across a cut. The same
retention and caps hold after rowwise deletions costing at most \(M/18\)
when the surviving rows satisfy the local condition at the original width.
[Degree-splitting conditions](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1550)
· [Cleaning with the local return condition](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1581)
· [Local condition after deletions](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1623).

The cuts need not be equally spaced. A boundary in a row is safe if no
pair of vertices straddles it with a return of at most \(\max(0,k-3)\)
precedence edges. Consecutive vertices with the same last safe boundary
form a run. Pack these runs into pieces of the original upper width.
The rank uses the original positions even if longer runs are removed
first. The ordered-cut proof preserves the river and last arc's parent.
[Safe boundary](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1673)
· [Exact rank comparison](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1710)
· [Pruning bound](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1846).

Splitting a vertex can also break the half exclusion, even with unique
intersections. In arrival order take the paths `(4,2), (0,2), (0,1), (1,2),
(2,3), (3,4)`. The only vertex above average degree is `2`. Its four
incidences split into two blocks of size two. Assign the earlier block to
copy `5` and the later block to copy `2`. The new chain is
\(0\to1\to2\to3\to4\to5\) with river \((0,5)\), and its last arc is earlier
than the river. In the original family the only alternate simple chain
for a river is \(0\to1\to2\), whose last arc is later than \((0,2)\).
Erasing repeated vertices after projecting the new chain therefore loses
the required last arc. Lean checks the original half exclusion at every
size and the half-6-bridge in the actual consecutive incidence blocks.
[Projection theorem](OnlineReachabilityPreservers/BridgeVertexProjection.lean)
· [Checked vertex split](OnlineReachabilityPreservers/VertexSplitAudit.lean).

Without unique intersections, two consecutive size-two blocks can already
create a half-5-bridge. In arrival order use `[(3,2),(0,2),(1,2),(2,3),(0,1)]`
on four vertices. The four incidences at vertex `2` split into the earlier
copy `2a` and the later copy `2b`. The half-bridge is the chain
\(0\to1\to2b\to3\to2a\) and river \((0,2a)\). The original family
excludes every half-bridge. This sets the limit for arbitrary simple paths
of the checked vertex-split preservation through cutoff four.
[Size-five vertex split](OnlineReachabilityPreservers/VertexSplitAudit.lean).

## A common vertex partition preserves the bridge exclusions

Restrict every path to each part of a fixed partition of the vertices.
Every arc step stays in one part. In a bridge, adjacent arcs share a corner
and the river starts at the first corner, so all its pieces use that part.
Within one part, the pieces have distinct parents and retain their parents'
arrival order. The projection gives a bridge with the same size and, for a
half-bridge, the same earlier-last-arc relation. The partition preserves
both the total mass and each vertex degree.

The resulting path count must fit the budget. With positive budgets \(n,p\)
and original mass \(M\ge\max(n,p)\), let \(L=\lfloor4M/p\rfloor>0\).
A subfamily of \(r\) paths
can use a partition into parts of size at most \(L\) when
\(r\lceil n/L\rceil\le p\). Truncating every original path to length \(L\)
is another way to cap lengths without creating bridges. Either method gives
a cleaned witness with both original budgets, all four original-average caps,
and at least \(M/16\) incidences when the capped subsystem retains at least
\(3M/4\). If degrees still exceed the upper cap, the proof needs a vertex
split. This step preserves full exclusion at every cutoff and half exclusion
through cutoff four. With degrees already capped, peeling alone works at any
cutoff. A general guarantee of a suitable length-capped subsystem remains open.
[Partition and budget proofs](OnlineReachabilityPreservers/VertexPartitionCleaning.lean)
· [Truncation and frozen caps](OnlineReachabilityPreservers/LocalFrozenCleaning.lean).

## The cited consecutive-edge overlay can admit an alternate path

The paths `[(0,1,2,3), (3,0), (2,1)]` have no bridge of any size. Their endpoint
demands are \((0,3),(3,0),(2,1)\), and their consecutive edges consist of
the four-cycle \(0\to1\to2\to3\to0\) and the chord \(2\to1\). The cycle
alone preserves all three demands. In particular, the original chord and
the route \(2\to3\to0\to1\) give two distinct simple paths for the last
demand. This falsifies the inference of uniqueness from bridge-freeness
alone. Corollary 42 of [8] invokes Theorem 37, so the cited proof of its
comparison with the acyclic extremum inherits the gap from Lemma 40.
The same uniqueness inference appears in Lemma 18 of arXiv v1 and in
Lemma 40 of v2 through v4. The corresponding v1 comparison is Corollary 20,
which invokes Theorem 15.
[Checked counterexample](OnlineReachabilityPreservers/SplitAudit.lean)
· [Bridge Girth v1, Lemma 18](https://arxiv.org/pdf/2212.11944v1#page=18)
· [Bridge Girth v4, Lemma 40](https://arxiv.org/pdf/2212.11944v4#page=35).

The upper direction of Lemma 14 holds on arbitrary digraphs. For positive
vertex and demand counts, let \(M\) be the fully bridge-free maximum mass
under the indexed simple-path multiset convention of [8]. The actual
offline preserver satisfies \(|E(H)|+p\le M+2n\), hence \(|E(H)|\le3M\).
The compression of the pruned condensation has exactly \(p\) rows. Their
incidence count is the number of retained quotient arcs plus \(p\). Each bridge
uses distinct rows, so excluding bridges through size \(p\) already
excludes every size. An empty demand list gives the empty preserver.
[Checked general upper bound](OnlineReachabilityPreservers/OfflineBridgeExtremalUpper.lean#L56).

The extremal converse holds by a vertex elimination argument. Restrict
the paths to the vertices that remain. A longest simple consecutive
chain with distinct row labels ends at a vertex that can leave on at
most two rows. Two unused rows would give a bridge using their heads
and the chain between them. Two used rows other than the last would
give a bridge using the corresponding earlier steps on the chain. An
unused row and a used row before the last also give a bridge, by
comparing the unused row's head with the used step.
Assign the chosen vertex the largest remaining number and discard its
incidence in each row that still has a successor. Each vertex loses at
most two incidences, and the retained subsequences increase in one
order. Each nonempty row keeps its last vertex. For maximum mass
\(M\ge6n\), at least \(M/2\) survives. For smaller mass, the spanning path
gives a linear lower bound. Together these give a DAG on exactly
\(n\ge2\) vertices with exactly \(p\le n^2\) distinct demands whose every
preserver has at least \(M/24\) edges.
[Consecutive-chain bound](OnlineReachabilityPreservers/OfflineConsecutiveEndpoint.lean#L197)
· [Common-order subsequences](OnlineReachabilityPreservers/OfflineBridgeConverse.lean#L209)
· [Checked extremal converse](OnlineReachabilityPreservers/OfflineBridgeConverse.lean#L315).

With a common vertex order, a detour that uses the same path twice can be
shortened to one step along that path. A detour with distinct path indices
gives a bridge. The acyclic overlay therefore forces every consecutive arc.
[Checked acyclic construction](OnlineReachabilityPreservers/AcyclicOverlay.lean).

The seven-vertex family also gives an alternate overlay route under unique
intersections. Its last demand survives deletion of \((5,6)\) by using
both ends of the long path.
[Checked unique-intersection example](OnlineReachabilityPreservers/UniqueSplitAudit.lean).

The cited overlay construction can also lose an arbitrarily large factor.
For any integer \(C\ge1\), Lean constructs a fully bridge-free simple path
family whose consecutive overlay has a preserver with
\(C|E(H)|+p<\lVert S\rVert\) for the \(p\) distinct endpoint demands.
The base paths advance by a slope and its square in two coordinates. A
bridge would have zero weighted variance in its slopes. Its first arc
and river would then share a slope and their source vertex, specifying
the same path. Private vertices and two return paths close each base path
into a directed cycle. A return path as river has no alternate first
edge. A chain for a base river that uses a return would use the same base
path twice. The two SCC connector forests
therefore serve all the overlay demands using only a linear number of
edges.
[Checked unbounded gap in the cited overlay](OnlineReachabilityPreservers/OverlayLowerAudit.lean)
· [Checked bridge exclusion for the added return paths](OnlineReachabilityPreservers/CyclicReturnOverlay.lean).

For the common-order extremum, Lean checks a lower bound at the original
sizes with exactly \(p\) distinct demands for \(n\ge2\)
and \(p\le n^2\). A bipartite graph supplies a separate bound linear in
\(p\) when the consecutive overlay's path-count subtraction is substantial.
[Exact distinct-demand lower bounds](OnlineReachabilityPreservers/OfflineDemandLower.lean).

The same lower construction applies if each original path can be cut into
at most \(b\) increasing blocks in one common vertex order. Keep one
longest block per path. Each kept block is a subsequence of its own
original path, so every bridge in the kept family lifts to a bridge in
the original family. At least \(M/b\) incidences survive, and the acyclic
lower construction gives a graph on the original vertices with exactly
\(p\) distinct requests forcing at least \(M/(12b)\) edges. One common
numbering with at most one descent per path gives factor 24. For two
full-length reversed paths, each of their \(n-1\) adjacent pairs gives
a descent in exactly one path, under every numbering. These two paths
exclude all full bridges and already attain the maximum mass \(2n\),
so a bounded number of blocks in the original family cannot be assumed.
Pruning opposite intersections first leaves at least half the mass and
gives factor 48 when the pruned paths have such a one-descent numbering.
[Ordered-block lower bound](OnlineReachabilityPreservers/OfflineOrderedBlocks.lean)
· [Fully bridge-free reversed paths](OnlineReachabilityPreservers/OppositePruningGain.lean).

The number of blocks can grow without bound even after opposite-intersection
pruning. For every positive dimension \(d\), index the paths by the
\(3^d\) ternary words. At each coordinate, the three words that agree off
that coordinate use the steps of a directed triangle. Every path visits
the coordinates in order and uses two adjacent vertices in each one.
A bridge within one coordinate would need the river's first step.
A bridge reaching a higher coordinate would need to leave its first
coordinate in the river's row to recover that coordinate's original label.
These facts exclude all full bridges. Distinct rows meet at most once, so
pruning keeps every path in any arrival order.

In any common numbering, every coordinate triangle has a descending step.
Some path has at least \(\lceil d/3\rceil\) descending steps and hence
needs at least \(1+\lceil d/3\rceil\) increasing blocks. At \(d=4\),
no common numbering gives all 81 paths at most two blocks on the 324
vertices. The mass is \(2n\), so the spanning-path lower construction
already gives a constant-factor comparison for this family.
[Unbounded block requirement](OnlineReachabilityPreservers/TriangularCoordinatePaths.lean#L485).

A common order also suffices when each row keeps any nonempty increasing
subsequence, with a bound on total retained mass across all rows. For a
concrete choice, form the precedence graph with an arc for each strict
comparison on any input path. Keep one vertex on each path for each
strongly connected component it visits. A topological order of the
condensation orders all kept rows. If each path meets each component
in at most \(b\) vertices, this again forces at least \(M/(12b)\) edges at
the original counts. The more general proof uses the total number of
path-component incidences. Selecting one vertex per visit can retain an
arbitrarily small fraction of the mass. For every \(L\), a family of three
fully bridge-free paths has mass \(3L+7\) and just three visits. Pruning
opposite intersections retains all three paths as given.
[Increasing subsequences](OnlineReachabilityPreservers/OfflineOrderedBlocks.lean#L69)
· [Component visits](OnlineReachabilityPreservers/OfflineOrderedBlocks.lean#L184)
· [Bounded component intersections](OnlineReachabilityPreservers/OfflineOrderedBlocks.lean#L261)
· [Unbounded loss of selecting one vertex per visit](OnlineReachabilityPreservers/OfflineComponentOrders.lean#L451).

Write \(J\) for the total number of path-component visits. The visit
construction yields a DAG forcing \(J\le 12|E(H)|\). When
\(J\ge 12(n-1)\), that graph also forces \(n-1\le |E(H)|\). Otherwise
the spanning-path construction forces both bounds. For \(n\ge 2\) and
\(1\le p\le n^2\), every preserver of the selected graph's \(p\) distinct
demands therefore satisfies \(n+J\le 14|E(H)|\). This gives the conditional
converse \(M\le 14C|E(H)|\) when \(M\le C(n+J)\). It also applies when each
component's mass is at most \(C\) times its vertex count plus its count of
visiting paths. When the component condition is verified on the
opposite-pruned system, the original mass is bounded by \(28C|E(H)|\).
[Aggregate bound](OnlineReachabilityPreservers/OfflineComponentOrders.lean#L246)
· [Component-wise bound](OnlineReachabilityPreservers/OfflineComponentOrders.lean#L276)
· [Bound after pruning](OnlineReachabilityPreservers/OfflineComponentOrders.lean#L314).

The component condition can fail by an arbitrarily large factor even after
pruning. Take a lattice family with \(q=L^6\) original paths and add the
private return paths. The expanded system has \(n\le 11q\), \(p=3q\),
\(J=3q\), and \(M=(L+7)q\). Each path lies within one component and distinct
paths meet at most once, so pruning retains all incidences. The example
limits the component condition for a supplied family.
[Checked aggregate obstruction](OnlineReachabilityPreservers/OverlayLowerAudit.lean#L509).

Order and select the subsequences independently inside each component.
All comparisons across components follow the condensation order. If the
chosen local subsequences retain at least \(M/L\) of the original mass across
components, the resulting DAG forces at least \(M/(12L)\) edges at the
original budgets. Rows with no chosen vertex contribute a singleton.
Restriction to one component preserves its internal reachability and the
full bridge exclusion. A uniform retention bound for those component
subproblems would give the same bound for the whole family.
[Combining the local selections](OnlineReachabilityPreservers/OfflineComponentOrders.lean#L56)
· [Internal reachability](OnlineReachabilityPreservers/OfflineComponentOrders.lean#L152)
· [Component reduction](OnlineReachabilityPreservers/OfflineComponentOrders.lean#L214).

The base lattice paths alone also give a superlinear offline lower bound
when the vertex and demand counts are comparable. Ordering vertices by
layer and then lexicographically makes the path system acyclic. Its
consecutive overlay on \(4(L+1)L^5\) vertices forces \(L^7\) edges for
\(L^6\) distinct feasible demands, for every integer \(L\ge1\). Lean can fill
any unused demand slots with other reachable pairs while retaining all
original reachability requirements.
[Checked finite lattice lower bound](OnlineReachabilityPreservers/OverlayLowerAudit.lean).

For simple path systems with no full bridges through size four, Theorem 43
bounds their mass by \(B K n\) when \(p^2\le K n\) and by \(B K p\) when
\(n^2\le Kp\), with one absolute constant \(B\). A spanning directed path
forces \(n-1\) edges in the first regime, and a bipartite DAG forces at
least \(p/6\) edges in the second. Extra distinct demands fill the demand
set to exactly \(p\). Together these prove the extremal converse in both
linear regimes, allowing cyclic path systems.
[Checked converse in two demand regimes](OnlineReachabilityPreservers/OfflineConverseRegimes.lean).

The same three paths in their listed order also give an alternate route in
the final reveal round of the ordered construction of [8] Lemma 45.
Theorem 3's checked lattice proof forces each route directly from the
available slopes. [Checked insertion lower bound](OnlineReachabilityPreservers/StrongAdversary.lean).

## Persistent virtual terminals can connect different trees

The conference version of [24] states a deterministic early algorithm.
Its Section 2.1.3 adds a super source and sink for each group demand
before invoking ordinary online Steiner forest. Keeping these free
attachments across rounds can make a later pair connected by a route
that leaves its tree through earlier virtual terminals.

Lean checks a two-tree example with roots `12` and `13` and all group
representatives at leaves. The paid edges serve the first groups `{0,2}`
and `{1,3}` through the tree rooted at `13`. The second request has
endpoints `4` and `5` and needs the unpaid arc from `14` to `10` in the
tree rooted at `12`. Both root-side attachments are present there.
Earlier virtual terminals give a detour from `0` through the other
tree to `1`. The claim that ordinary connectivity recovers a
group solution under persistent attachments is false. A separate argument
is needed for the deterministic competitive guarantee. The full arXiv
version states a randomized result and uses group Steiner forest with
flows that stay in a single root copy.
[Checked example](OnlineReachabilityPreservers/SteinerGroupAudit.lean)
· [Conference paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX/RANDOM.2021.5)
· [Full arXiv version](https://arxiv.org/pdf/2103.04543v3).

## The early cutoff and the random seed

Section 5.1 defines a nontrivial request using reachability in the
current preserver. Section 5.2 also describes a cutoff after the first
\(T\) demand pairs. If early arrivals are filtered by the randomized
preserver, the resulting early input can depend on the same coins
used to estimate its expected cost. A bound on fixed demand sequences
does not by itself cover this filtering.

Section 5.2 writes \(T=n^{6/5}\). Lean uses the first integer strictly
above that value, \(T_{\mathrm{int}}=\lfloor n^{6/5}\rfloor+1\).
At integral thresholds the count increases by one. For positive \(n\)
the Lean cutoff lies between \(n^{6/5}\) and \(2n^{6/5}\).
[Integer definition and bounds](OnlineReachabilityPreservers/SteinerRate.lean#L43).

The checked algorithm counts distinct non-self requests in arrival
order and gives the first \(T_{\mathrm{int}}\) to the early routine.
The trace is fixed before the random samples. If the late phase starts,
Lemma 20 gives \(T_{\mathrm{int}}\le |Z|^2\) for every feasible offline
solution \(Z\).
Earlier feasible requests, repetitions, and self-requests all
remain served. The expected rate and per-realization prefix
guarantees are checked for this construction.
[Complete construction](OnlineReachabilityPreservers/SteinerComplete.lean).

## Thin requests and the vertices on simple routes

Section 5.1 measures the vertices along source-to-target paths. The
two reachability searches used by the classifier give the vertices on
source-to-target walks. The two sets agree on DAGs. In a four-vertex
example, the main route is `0 → 1 → 3` and the detour `1 → 2 → 1`
adds a walk vertex while leaving exactly three simple-route vertices.
[Support equality on DAGs](OnlineReachabilityPreservers/SteinerThinSimplePathSupport.lean#L35) · [Four-vertex example](OnlineReachabilityPreservers/SteinerThinSimplePathSupport.lean#L384).

The rounding analysis can count cuts over just the simple-route
vertices. Deleting one of those cuts disconnects the original demand,
since any feasible subgraph contains a simple route inside the support.
The original cut-cover capacities therefore cover the smaller cut.
Using the same fixed sample, failure at a repeat forces failure at
the pair's first reveal. This gives the same cost bound for any fixed
feasible trace promised to be thin in the simple-route sense, including
self-pairs and repeats. The separate mixed-arrival classifier uses the
reachability interval test.
[Coverage of simple-route cuts](OnlineReachabilityPreservers/SteinerThinSimplePathSupport.lean#L82) · [Failure probability](OnlineReachabilityPreservers/SteinerThinSimplePathSupport.lean#L118) · [Theorem 19 for simple routes](OnlineReachabilityPreservers/SteinerThinSimpleTraceWork.lean#L75).

The cited thin-pair rounding argument appears in Section 5 of the
offline weighted Steiner forest paper. The checked executable result
uses online cut-cover updates and keeps the same independent threshold
vector across all revealed prefixes.
[Berman et al., Section 5](https://cs-people.bu.edu/sofya/pubs/BBMRY13.pdf).

An exponential moment bound for the rounded edge count, combined
with the first-reveal failure bound, gives a size guarantee with high
probability for the same executable evaluator on each fixed feasible
trace under the simple-route promise. Feasibility holds for every sample.
[Independent rounded-edge bound](OnlineReachabilityPreservers/SteinerThinCostTail.lean#L20) · [Theorem 19 size bound with high probability](OnlineReachabilityPreservers/SteinerThinSimpleTraceWork.lean#L130).

## The source in Lemma 35 can follow a directed cycle

Take the base path `(0,1)` and the paths `(1,2)` and `(2,0)`. With
the fixed vertex `2` and window length one, `1` is a near predecessor
and `0` is a successor. Both vertices remain in the induced base path,
whose source is `0`. The system has unique intersections and no bridges
of any size. A directed 3-cycle invalidates the step asserting that every
induced base path starts in the near-predecessor set.

After pruning to unique intersections, every close-pair charge with its
right endpoint on the base has its left start earlier on that base. This
permits counting only tuples whose right endpoint lies after a near
predecessor. Lean checks that the suffix from the earliest near predecessor
contains all of these endpoints and induces a family with a source in the
predecessor set on each path. The source-restricted estimate bounds those
incidences. The other on-base endpoints precede a near predecessor on their
base. Charge collisions of these endpoints to the earlier base and the
last near predecessor on the later base. Two distinct collisions with the
same charge would form a half-3-bridge or a half-4-bridge through the fixed
vertex. Both groups have the same incidence bound, giving the paper's
expectation for all on-base tuples. In Appendix B, all close-pair charges
have both endpoints off the base. The filtered offline count gives the
local-order upper bound and recurrence of Theorem 43.
[Checked cycle](OnlineReachabilityPreservers/SplitAudit.lean)
· [Checked close-pair charges](OnlineReachabilityPreservers/LocalBranching.lean)
· [Checked source restriction and upper count](OnlineReachabilityPreservers/LocalOnBaseCounting.lean)
· [Backward collision count](OnlineReachabilityPreservers/LocalFullOnBaseCounting.lean)
· [Full expectation](OnlineReachabilityPreservers/LocalOnlineAverage.lean)
· [Unrestricted offline bound](OnlineReachabilityPreservers/LocalOfflineBound.lean).

## Matters requiring proof or clarification

- Lemma 13's pigeonhole step can pick two paths whose only intersection with
  the earlier path is their common terminal. The reverse-arrival degree in
  Lemma 12 also counts the path just inserted. An incidence proof restricted
  to new-edge tails avoids the terminal configuration. It gives the restricted
  edge bound and, for distinct requests with average degree at least two,
  gives Lemma 13 with constant 24.
  [Checked reverse-arrival selection and incidence estimate](OnlineReachabilityPreservers/RestrictedIncidence.lean).
- Lemmas 23 and 39 use splitting steps, which increase vertex or path count
  before any additional restriction. The displayed proof does not establish
  its exact output budgets or show that the lower caps survive a restriction
  to those budgets.
  In a common vertex order and with incidence mass at least both original
  counts, restricting the expanded system in each coordinate preserves at
  least nine sixteenths of the mass. Pruning then preserves at least one
  sixteenth of the original mass and gives both upper and lower caps.
  Lean verifies both original budgets and the two bridge conditions at every
  size in this common-order setting. A spanning path and singleton padding
  make both density assumptions automatic at a common-order maximum with
  positive budgets. The same caps hold through size four
  under unique intersections in local orders, and at every cutoff up to size
  three for arbitrary simple paths. In the latter case the general ordered-list
  maximum is finite, with both density assumptions following from the
  common-order witness.
  For simple paths excluding half-bridges through size four and with mass
  at least twice both counts, opposite-intersection pruning and cleaning
  keep one thirty-second of the mass within both original budgets. The
  lower caps are one eighth of the original averages and the upper caps
  are four times those averages. Half exclusion survives, and full
  exclusion survives when present in the original family.
  [Common-order extremum](OnlineReachabilityPreservers/CommonOrderExtremal.lean)
  · [Unrestricted extremum through size three](OnlineReachabilityPreservers/LocalOrderExtremal.lean)
  · [Checked local cleaning](OnlineReachabilityPreservers/LocalBalancedRegularization.lean).
- At cutoff four, the existential bounds relative to the witness's own
  averages hold for the unrestricted maximum in either bridge mode. In the
  dense case, removing opposite intersections and restricting each support
  to at most a quarter of its original budget leaves room for both splits.
  Pruning then puts every degree
  and path length between one quarter of its splitting width and that width,
  so each lies within a factor of four of its output average. For small
  budgets or low mass after restriction, a spanning path or singleton
  paths supply the witness. Both budgets hold and the output mass is
  between \(M/392\) and \(M\).
  [Checked output-average bounds](OnlineReachabilityPreservers/LocalAverageCleaning.lean).
- For full bridge cutoffs from three through five, opposite shared intervals
  decompose into chains of adjacent shared vertices. Reversing a shared
  interval pairs each chain link with its counterpart on the other path.
  After splitting vertices, place width cuts between chain positions and mirror
  every cut at its counterpart. Path pieces retain their original relative
  orders. This at most doubles the number of cuts. In a bridge of size at most five,
  every two slots around the river and arcs are adjacent or have one slot
  between them. The mirrored cuts preserve full exclusion up to that size.
  In the dense case, restricting both budgets retains at least \(121M/238\)
  incidences before peeling. Peeling at the original
  one-quarter averages loses at most \(M/2\). Disjoint paths or singleton
  paths cover the sparse case. The final witness retains at least \(M/119\)
  and meets all four original-average caps.
  [Checked full-bridge cleaning](OnlineReachabilityPreservers/LocalFrozenCleaning.lean).
- For simple paths that exclude half-bridges through a cutoff of at least
  two, the consecutive edges inject into the off-diagonal vertex pairs.
  This bounds the incidence mass by the number of such pairs plus the
  number of paths. If the mass is between the larger budget and eight times
  it, a sparse family, paired paths, or directed bipartite blocks meet both
  original budgets and all four original-average caps. The paired paths
  have opposite orders in each disjoint vertex block. The bipartite blocks
  have paths of length two and all edges point from one side to the other.
  Each witness excludes every full bridge and retains at least one eighth
  of the original mass. This includes every unrestricted maximum in either
  mode when either positive budget is at most eight. The unrestricted
  cyclic statements at higher half cutoffs and the remaining finite
  full cutoffs stay open.
  [Checked low-mass construction](OnlineReachabilityPreservers/LocalFrozenLowMass.lean).
- The opposite-intersection condition alone can fail at size six. One example
  has unique intersections and excludes every full bridge before splitting.
  Two disjoint pieces of one path create a size-six bridge. In half mode,
  the chains used to pair cuts can branch even when every half-bridge is
  excluded. These examples identify the limits of the splitting proof.
  [Checked splitting examples](OnlineReachabilityPreservers/CyclicSplitLimits.lean).
- The proof of Lemma 23 writes \(\beta\) for its starting half-bridge-free
  family, whose extremum is \(H\). The statement of Lemma 39 displays
  \(H\), which retains its last-arc half-bridge definition. Appendix B
  applies the cleaning statement to the full-bridge extremum \(\beta\).
  That application suggests \(\beta\) as the intended benchmark.
  For every \(k\ge3\), Lean checks \(\beta(4,5,k)=11<12=H(4,5,k)\) under both
  the indexed and feasible distinct nonempty exact-count conventions.
  Both upper bounds cover families with at most four vertices and five
  rows. For the full bound, after removing rows of length at most one,
  the verified search among the sixty simple longer rows rules out total
  excess \(\sum_i(|\pi_i|-1)\)
  of at least seven. Empty and singleton rows contribute at most one each
  to the remaining mass calculation. For the half bound, mass thirteen
  would require at least eleven directed comparisons. In the absence of a
  spanning row, the latest nontrivial row has length two or three and forces
  at least two of the twelve comparisons to be missing. A length-four row
  instead requires all twelve comparisons at that mass. This forces a
  second spanning row and at most one incidence
  on each of the three other rows. The eleven- and twelve-incidence witnesses
  satisfy their respective exclusions at every cutoff.
  [Full upper bound](OnlineReachabilityPreservers/FourVertexBridgeExtrema.lean#L289)
  · [Full witness](OnlineReachabilityPreservers/FourVertexBridgeExtrema.lean#L316)
  · [Half upper bound](OnlineReachabilityPreservers/HalfSaturatedComparisons.lean#L183)
  · [Half witness](OnlineReachabilityPreservers/FourVertexBridgeExtrema.lean#L372).

  Definitions 9–10 in the cited Bridge Girth paper require every arc to
  arrive before the river. Its Theorem 29 orders the rectangular lattice
  lines by slope to exclude that pattern. The three-layer example has a
  slope-one river, a slope-two first arc, and a slope-zero last arc.
  The last arc arrives before the river, so the example fails
  half-bridge exclusion through size three. Adding the layer to the
  vertical coordinate shifts all three slopes by one and puts the
  example’s lines in the Theorem 29 rectangle with \(\ell=3,n=54\).
  Theorem 29 gives a lower bound for the ordered-girth extremum
  \(\beta^*\). The distinction persists as the budgets grow. With
  \(2(t+1)t^2\) vertices and \(t^3\) distinct nonempty lines, the lattice
  has \((t+1)t^3\) incidences and satisfies the all-arcs-earlier exclusion
  at every size. Lean indexes the slopes from zero to \(t-1\). Adding the
  layer to the height gives slopes one through \(t\) within the same
  \(2t^2\) height bound. Theorem 38 bounds half-four mass by \(K m^{13/10}\)
  when both budgets are at most \(m\). Taking \(m=4t^3\) gives a ratio
  of at least a constant times \(t^{1/10}\) between the lattice mass
  and the half-four maximum at the same budgets. The comparison of the
  literal last-arc \(H\) to the full extremum in Lemma 39 remains unresolved in general.
  [Bridge Girth, Definitions 9–10 and Theorem 29](https://arxiv.org/pdf/2212.11944v4)
  · [Generic lattice proof](OnlineReachabilityPreservers/OrderedLatticeBridgeAudit.lean#L45)
  · [Three-layer example](OnlineReachabilityPreservers/OrderedLatticeBridgeAudit.lean#L139)
  · [Theorem 38 at diagonal budgets](OnlineReachabilityPreservers/OrderedLatticeAsymptoticGap.lean#L14)
  · [Polynomial separation](OnlineReachabilityPreservers/OrderedLatticeAsymptoticGap.lean#L70)
  · [Unbounded-factor corollary](OnlineReachabilityPreservers/OrderedLatticeAsymptoticGap.lean#L129).
  The same lattice has an arrival-order obstruction whenever it has at
  least three layers, four slopes, and three starts. Use the slope-one
  line starting at height two and the slope-two line starting at zero.
  They meet at height four on layer two. Each is the river of a three-bridge
  with the other as its final arc, using respectively the slope-zero line
  starting at two and the slope-three line starting at zero as first arcs.
  Every order of the complete family violates one of the two constraints.
  [Arrival obstruction](OnlineReachabilityPreservers/OrderedLatticeBridgeAudit.lean#L160).
  At the exact Theorem 29 dimensions \(n=2\ell^3\), the rectangle has
  \(\ell\) layers and \(2\ell^2\) heights. Take the first \(\ell^2\)
  starting heights and slopes \(1,\ldots,\ell\). A common height shear
  sends the zero-based slope labels to these positive slopes. On every
  line, the added height is within the rectangle. Its inverse pulls back
  each bridge and keeps all row labels. The resulting \(\ell^3\) rows of
  length \(\ell\) have mass at least a constant times \(\ell^{1/10}\) times
  the half-four maximum with the same budgets. This also covers the
  one-layer rectangle.
  [Height formula](OnlineReachabilityPreservers/PositiveSlopeLattice.lean#L31)
  · [Preserved exclusion](OnlineReachabilityPreservers/PositiveSlopeLattice.lean#L50)
  · [Gap at Theorem 29's dimensions](OnlineReachabilityPreservers/PositiveSlopeLattice.lean#L68).
- The last-arc half and full extrema are within a fixed factor in two
  budget regimes. For positive \(n,p\), cutoff \(k\ge2\), and an integer
  \(a\ge3\), assume \(2n(n-1)\le a(a-1)p\) or both \(k\ge3\) and
  \(p(p-1)\le a(a-3)n\). The length and degree moment bounds give
  \(H(n,p,k)\le a\max(n,p)\). The full maximum is at least both budgets,
  so \(H(n,p,k)\le a\beta(n,p,k)\). Full exclusion also gives
  \(\beta(n,p,k)\le H(n,p,k)\). This works for the indexed extrema and,
  when the full exact counts are feasible, the literal distinct nonempty
  extrema. A fixed nonnegative integer bound \(C\) on \(n(n-1)/p\)
  or on \(p(p-1)/n\) in the corresponding regime permits \(a=C+3\).
  [Budget ratios](OnlineReachabilityPreservers/UnbalancedBridgeExtrema.lean#L19)
  · [Half mass bound](OnlineReachabilityPreservers/UnbalancedBridgeExtrema.lean#L38)
  · [Indexed comparison](OnlineReachabilityPreservers/UnbalancedBridgeExtrema.lean#L59)
  · [Literal exact-count comparison](OnlineReachabilityPreservers/UnbalancedBridgeExtrema.lean#L75).

  At cutoffs through two the half and full exclusions coincide for every
  family of simple rows. At any input cutoff of at least two, literal half
  feasibility supplies distinct nonempty full-free rows within both budgets at
  every cutoff. A spanning row suffices when \(p\le n\). Otherwise the first
  two vertices of each nonsingleton row and the original singletons form a
  distinct half-free family with mean length at most two. Its mass is at
  least \(p\), and the short-row construction yields a full witness of mass
  at least \(\max(n,p)/8\). With either unbalanced-budget inequality above,
  the full witness has mass at least \(H(n,p,k)/(8a)\) at a literal half
  maximum. This comparison uses a full witness with at most the given
  budgets and needs only half feasibility.
  [Equivalence through two](OnlineReachabilityPreservers/LiteralFullBridgeBudget.lean#L12)
  · [Full witness from half feasibility](OnlineReachabilityPreservers/LiteralFullBridgeBudget.lean#L24)
  · [Unbalanced-budget comparison](OnlineReachabilityPreservers/LiteralFullBridgeBudget.lean#L98).

  In the literal low-mass range \(n\le M\le8\max(n,p)\), one chosen
  output has mass in \([M/8,M]\), fits both budgets and meets the four
  original-average caps. If \(M\le4p\), distinctness uses the short-row
  construction. Otherwise the original lower length cap forces each row
  to have at least two vertices, and full two-bridge exclusion gives
  distinctness. The proof starts with full cutoff \(\max(2,n)\). Any
  bridge in the resulting system has at most \(n\) distinct vertices, so
  the same witness works at all cutoffs. At a feasible literal half maximum,
  the low-mass range holds under the small-side test or either unbalanced
  inequality with \(a=8\).
  [Low-mass construction](OnlineReachabilityPreservers/LiteralFrozenFullLowMass.lean#L13)
  · [Literal extremal consequence](OnlineReachabilityPreservers/LiteralFrozenFullLowMass.lean#L51).

  For positive budgets and any half cutoff \(k\ge4\), the full all-size maximum controls
  every indexed half mass within \(Cn^{7/50+\varepsilon(n)}\), for one
  constant and a single nonnegative slack tending to zero with \(n\).
  The three lattice lower powers are transferred to the all-size full
  extremum by the independence upper direction. The first Theorem 38
  term is within \(n^{2/15+\varepsilon(n)}\) of the first two lattice
  rates, using \(p=n\) to choose a rate. For its second term, choose
  between the last two lattice rates at \(p=n^{6/5}\). Their loss exponent
  is at most \(7/10-4\alpha/5\le7/50\), before the vanishing slack.
  The literal witness uses only half feasibility for its input counts.
  It has distinct nonempty rows, all-size full exclusion, both original
  budgets as upper bounds, and all four caps at its own averages. The
  comparison has the same power loss with a larger numerical constant.
  The general constant-factor mass comparison and original-average
  cleaning claim remain open.
  [Indexed comparison](OnlineReachabilityPreservers/HalfFullLatticeComparison.lean#L129)
  · [Literal output-average witness](OnlineReachabilityPreservers/HalfFullLatticeComparison.lean#L213).

  For any full cutoff \(k\ge3\), the literal row count is at most
  \(n+2\lfloor n/2\rfloor\lceil n/2\rceil\). Each longer row supplies
  a distinct directed first step. A transitive triangle of those steps
  would have three distinct rows and supply a full three-bridge. At both
  ends of an arc, the outward neighbor sets are disjoint, and the inward
  neighbor sets are disjoint. Counting the sum of squares of total
  degrees bounds the number of arcs by \(\lfloor n^2/2\rfloor\).
  At cutoff three the row count is exact. Include both directions across
  balanced parts and all singleton rows. Two successive steps return to
  the first part, so they cannot replace a single step of a river.
  Restricting the rows obtains each smaller count.
  [Directed arc count](OnlineReachabilityPreservers/FullThreeLiteralFeasibility.lean#L13)
  · [Literal upper bound](OnlineReachabilityPreservers/FullThreeLiteralFeasibility.lean#L178)
  · [Exact cutoff-three domain](OnlineReachabilityPreservers/FullThreeLiteralFeasibility.lean#L313).

  Keeping one orientation of the bipartite arcs rules out chains of two
  strict steps. Any number of these rows up to the side product can be
  combined with any number of the singletons up to the vertex count.
  For a feasible literal full input with cutoff at least three, let
  \(a=\lfloor n/2\rfloor, b=\lceil n/2\rceil\). Take
  \(r=\min(ab,\lfloor p/2\rfloor)\) arcs and \(p-2r\) singletons.
  This gives exactly \(p\) incidences in at most \(p\) rows while excluding
  full bridges at every size.
  [Short literal rows](OnlineReachabilityPreservers/FullThreeLiteralFeasibility.lean#L333)
  · [Mass equal to the row budget](OnlineReachabilityPreservers/FullThreeLiteralFeasibility.lean#L398).

  The smaller-support restriction retains at least
  \(\min(k,\min(n,p))/\min(n,p)\) of the input mass for positive budgets.
  Its longer rows stay distinct by full-two exclusion. Deleting the rows
  of length at most one loses at most \(p\) incidences. Choose the greater
  mass of the surviving family and the \(p\)-incidence construction. The
  resulting literal witness preserves at least half the retained fraction
  under both budgets and excludes every full bridge. Keeping whole rows
  when \(p\le n\) preserves the full fraction. This comparison concerns two
  full exclusion cutoffs and imposes no average-degree or length caps.
  [All-size literal mass bound](OnlineReachabilityPreservers/LiteralFullCutoffComparison.lean#L78)
  · [Whole-row mass bound](OnlineReachabilityPreservers/LiteralFullCutoffComparison.lean#L13).

  At all sizes, each selected first arc is necessary for reachability
  between its endpoints in the graph of selected first arcs. If there were another route after deleting
  that arc, a simple route of length at least two would use distinct
  first arcs, each in its own parent row. These rows and the deleted
  arc's owner would form a full bridge. For \(c\) strongly connected
  components, the two connector forests use at most \(2(n-c)\) arcs.
  Keep only one original crossing arc per condensation arc. The union
  already preserves every original arc's reachability, so necessity
  makes it the entire graph. A transitive triangle in the condensation
  gives a substitute route for one original arc, using internal routes
  and the two other crossings. The condensation is acyclic, so its
  underlying undirected graph is triangle-free. Mantel's bound gives at
  most \(\lfloor c^2/4\rfloor\) crossing arcs. Maximizing the sum yields
  \(\max(2(n-1),\lfloor n^2/4\rfloor)\) for \(n\ge1\). The singletons add
  at most \(n\) rows. A bidirectional star and one-way balanced bipartite
  arcs give the two capacities, with all singleton rows available.
  [First-arc detour exclusion](OnlineReachabilityPreservers/AllSizeLiteralFeasibility.lean#L16)
  · [SCC arc bound](OnlineReachabilityPreservers/EssentialArcCount.lean#L156)
  · [Universal arc bound](OnlineReachabilityPreservers/EssentialArcCount.lean#L173)
  · [Bidirectional star](OnlineReachabilityPreservers/FullThreeLiteralFeasibility.lean#L450)
  · [Exact all-size domain](OnlineReachabilityPreservers/AllSizeLiteralFeasibility.lean#L112).

  For simple indexed input at full cutoff at least three, the first
  three vertices of each longer row are a triangle on three copies of
  the vertex set. Each layered edge encodes an ordered comparison,
  which can belong to only one row by full-two exclusion.
  A tripartite triangle from three different rows would be a full
  three-bridge. If two edges come from the same row, that row already
  supplies the whole triangle. Thus the triangle count equals the number
  of long rows. Every triangle-free subgraph removes at least one edge
  per long row. The triangle removal lemma yields \(o(n^2)\) long rows,
  with the size threshold independent of \(p\) and \(k\). The
  squared-length bound after masking shorter rows is at most \(3n^2\).
  Cauchy–Schwarz gives \(o(n^2)\) long-row mass. Counting at most two
  incidences per other row gives total mass at most \(2p+o(n^2)\).
  [Tripartite triangles](OnlineReachabilityPreservers/FullThreeLongRows.lean#L19)
  · [Long-row count](OnlineReachabilityPreservers/FullThreeLongRows.lean#L89)
  · [Long-row mass](OnlineReachabilityPreservers/FullThreeLongRows.lean#L173)
  · [Total mass](OnlineReachabilityPreservers/FullThreeLongRows.lean#L198).

  The finite bound on long mass is \(v^2\) for an output on \(v\)
  vertices. It extends the asymptotic estimate uniformly to every
  \(v\le n\), including outputs below the triangle-removal threshold.
  At starting mass \(M>8p\), every row meeting the original lower length
  cap has length at least three. If \(M\ge\eta n^2\) for fixed \(\eta>0\),
  use the long-mass estimate with \(\varepsilon=\eta/(2r)\). For any fixed
  positive integer \(r\), all such full outputs have mass below \(M/r\)
  once \(n\) is sufficiently large, with any output row count. The
  half-side regularity bound below excludes these starting parameters
  at unbounded vertex budgets. At
  \(p\le\lfloor n^2/4\rfloor\) there is an all-size full-free literal family
  of \(p\) pairs and mass \(2p\), matching the full upper bound up to
  \(o(n^2)\).
  [Finite bound](OnlineReachabilityPreservers/FullThreeLongRows.lean#L221)
  · [Uniform vertex-budget bound](OnlineReachabilityPreservers/FullThreeFrozenMassAudit.lean#L13)
  · [Lower-cap obstruction](OnlineReachabilityPreservers/FullThreeFrozenMassAudit.lean#L35)
  · [Pair-capacity sharpness](OnlineReachabilityPreservers/FullThreeFrozenMassAudit.lean#L70).

  A second-moment argument gives a bound in terms of both budgets. Split
  each simple row into three consecutive blocks of width
  \(s_i=\lfloor L_i/3\rfloor\), discarding its remainder for the graph
  construction. Add every cross comparison among those blocks on three
  tagged copies of the vertices. Full-two exclusion gives a unique row
  for each edge. Full-three exclusion implies every triangle belongs to
  a single row, so there are \(\sum_i s_i^3\) triangles. The choice
  \((a,b,a+b\bmod s_i)\) in row \(i\) packs \(\sum_i s_i^2\)
  edge-disjoint triangles. The first two coordinates give
  \(\sum_i s_i^2\le n^2\). Triangle removal forces
  \(\sum_i s_i^2\le\varepsilon n^2\) if all rows' lengths are at most
  a sufficiently small fixed fraction of \(n\). Separately charge
  the rows above that fraction by a constant times \(n\) using the
  square bound. Cauchy–Schwarz on the remaining long rows gives
  \(\varepsilon n\sqrt p+C_\varepsilon n\) for every \(\varepsilon>0\).
  This argument complements the \((np)^{2/3}+n+p\) estimate and the
  induced-matching estimate in Theorems 80 and 81 of Bridge Girth v4.
  For outputs within both budgets, the linear term is absorbed once the
  original path budget is large. The conditional starting-average
  obstruction then applies already at \(M\ge\eta n\sqrt p\) with
  \(M>8p\). The half-side regularity bound and the upstream count below
  exclude these starting parameters at unbounded path budgets.
  [Bridge Girth v4](https://arxiv.org/pdf/2212.11944v4)
  · [Squared widths](OnlineReachabilityPreservers/FullThreeBlockMass.lean#L218)
  · [Long-row mass](OnlineReachabilityPreservers/FullThreeBlockMass.lean#L278)
  · [Both smaller budgets](OnlineReachabilityPreservers/FullThreeBlockMass.lean#L361)
  · [Conditional lower-cap obstruction](OnlineReachabilityPreservers/FullThreeBlockMass.lean#L389).

  For the half side, first triples have distinct owners for every
  coordinate pair. Fix a final vertex \(c\). The first-to-middle pairs
  of rows ending at \(c\) form a matching. For a mixed first-to-middle
  edge in the graph, the river through its first vertex must arrive
  strictly before the final arc through its middle vertex. Otherwise
  the three rows form a forbidden half-bridge. Give a matched left
  endpoint the rank of its row plus one and give a matched right
  endpoint one half minus that quantity. Endpoints outside the matching
  get weights small enough to make the corresponding sum nonpositive.
  This certifies positivity precisely for matching edges. Conversely,
  positive matchings with disjoint edge sets specify the triples. Sorting
  rows by the left weight ensures every mixed triangle's river arrives
  before its final arc. The three layers allow no larger bridge, and
  coordinate-pair uniqueness excludes size two. The result is a reduction
  for long-row counts. Length-three witnesses alone do not meet the
  obstruction's threshold \(M>8p\).
  Positive matching families are defined in Yoshida's later work,
  Definition 4.3, with balanced vertex parts and a uniform minimum
  matching size. The reductions use only positivity in the union graph
  and disjoint edge sets, and concern the last-arc notion from Bodwin and Le.
  [Yoshida v3](https://arxiv.org/pdf/2602.15341v3)
  · [Extraction](OnlineReachabilityPreservers/PositiveMatchingHalfRows.lean#L308)
  · [Weight proof for tagged rows](OnlineReachabilityPreservers/PositiveMatchingHalfRows.lean#L195)
  · [Construction](OnlineReachabilityPreservers/PositiveMatchingHalfRows.lean#L138).

  The quadratic shift construction adapts Yoshida's Theorem 4.8
  by fixing one inner box for all shift vectors and including the
  zero shift. For \(d\) coordinates, each source coordinate and
  each shift coordinate lies in \([0,N)\). Source heights lie in
  \([0,dN^2)\). A shift \(a\) sends \((x,z)\) to
  \((x+a,z+\sum_i a_i^2)\), using target coordinates in
  \([0,2N)\) and heights in \([0,2dN^2)\).
  The doubled endpoint weights plus a unit offset sum to
  \(1-2\sum_i(a_i-c_i)^2\) for label \(c\). Recovering a source
  from its target and shift, or a shift from both endpoints, gives
  disjoint matching fibers and pair uniqueness for all three
  tagged roles. The vertex budget is
  \(N^d(dN^2)+(2N)^d(2dN^2)+N^d\), and all
  \(dN^{2d+2}\) rows have length three. For fixed positive \(d\),
  the exact power comparison gives the exponent \(2-2/(d+2)\).
  [Yoshida's construction](https://arxiv.org/abs/2602.15341v3)
  · [Matching certificates](OnlineReachabilityPreservers/QuadraticShiftHalfRows.lean#L182)
  · [Half-free rows](OnlineReachabilityPreservers/QuadraticShiftHalfRows.lean#L200)
  · [Mass and vertex powers](OnlineReachabilityPreservers/QuadraticShiftHalfRows.lean#L237).

  For both bridge modes, use all complete contiguous triples in each
  row. Distinct pieces from one parent have disjoint vertices, while
  any two participating rows of a size-two or size-three bridge must
  share a vertex. Thus the bridge would project to distinct parents.
  Ordering pieces by their parent preserves the half comparison on
  those distinct parents. There are exactly \(\sum_i\lfloor L_i/3\rfloor\)
  complete triples, and a row of length \(L_i\ge3\) has
  \(L_i\le5\lfloor L_i/3\rfloor\). This is a tagged version of the
  triple reduction in Bridge Girth v4 Theorem 81 for full exclusion,
  and gives positive matchings controlling the long mass for half
  exclusion. Under the half-side hypotheses \(M>8p\) and
  \(M\ge\eta n^2\), each row leaves at most two vertices outside the
  complete triples. Hence the triple count is at least
  \((M-2p)/3\ge\eta n^2/4\). A final-vertex fiber has size at most \(n\),
  so at least \(\eta n/8\) fibers have size at least \(\eta n/8\).
  Keeping these fibers yields positive matchings meeting
  both linear thresholds at the original part size. This is a necessary
  condition on a proposed dense high-mean half example.
  [Half triples](OnlineReachabilityPreservers/ThreeBlockMatchingReduction.lean#L66)
  · [Full triples](OnlineReachabilityPreservers/ThreeBlockMatchingReduction.lean#L81)
  · [Fiber averaging](OnlineReachabilityPreservers/ThreeBlockMatchingReduction.lean#L111)
  · [High-mean implication](OnlineReachabilityPreservers/ThreeBlockMatchingReduction.lean#L143).

  The upstream part of the Bridge Girth v4 Theorem 80 argument also
  yields a half-bridge bound when branches arrive after the base row.
  If two such branches have a common upstream vertex and hit the base
  at the same vertex, they repeat an ordered pair. If they hit at
  different vertices, order those vertices along the base. The base is
  the last arc of a three-bridge, and the river arrives later. Prune
  opposite intersections, keeping at least half the mass, to ensure
  each branch hits the base at most once. For pruned mass \(W\), choose
  \(D=\lfloor W/(4n)\rfloor\) and \(L=\lfloor W/(4p)\rfloor\).
  At most \(nD\) incidences have fewer than \(D\) earlier rows through
  their vertex, and at most \(pL\) have fewer than \(L\) predecessors in
  their row. Each remaining incidence gives \(DL\) distinct choices
  of base row and upstream vertex. Different incidences have disjoint
  choices by the upstream argument and the unique intersections.
  The total fits in \(np\) choices. The resulting bound on the original
  mass is \(M\le8(n+p)\) or \(M^3\le1024(np)^2\), without a cleaning
  hypothesis. The cubic and linear cases both force quadratic path
  density if \(M\ge\eta n\sqrt p\) at sufficiently large \(p\).
  [Half cutoff three](OnlineReachabilityPreservers/HalfThreeUpstreamMass.lean#L347)
  · [Density consequence](OnlineReachabilityPreservers/HalfThreeUpstreamMass.lean#L378).

  Positive matching fibers of a bipartite graph can be ordered by their
  left weights. If a later left endpoint were adjacent to an earlier
  right endpoint, its weight sum would be positive for the same color,
  contrary to uniqueness of the right endpoint's match. Reduce the
  graph by the Szemerédi partition with uniformity \(\delta\) and
  density threshold \(2\delta\). A retained edge with enough matches
  strictly after it on its left part and strictly before it on its right
  part would give an empty rectangle with both sides of relative size
  at least \(\delta\). The regularity inequality forbids that rectangle.
  Count the final and initial \(\lceil\delta|U|\rceil\) positions for each
  part \(U\). The cost per color is at most \(2(\delta\cdot 2n+|P|)\)
  for partition \(P\). Choose \(\delta\) small and the minimum part count
  large so that the regularity reduction removes an arbitrarily small
  fraction of \(n^2\) edges. The partition size is bounded independently
  of \(n\). Summing over at most \(n\) colors and including the removed
  edges gives \(o(n^2)\) total edges. For simple indexed half input,
  contiguous triples transfer this to the long-row mass and give
  total mass at most \(2p+o(n^2)\).
  For \(M>8p\), this implies \(M=o(n^2)\). Combining the upstream path
  density condition with \(p\le n^2\) gives \(M=o(n\sqrt p)\) as \(p\)
  grows under the same mean condition. The two candidate density regimes
  for the starting-average Lemma 39 obstruction cannot occur. The
  general \(H\)-versus-\(\beta\) comparison remains open.
  [Matching density](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L174)
  · [Half long-row mass](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L249)
  · [Total half mass](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L275)
  · [High mean and large vertex budgets](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L288)
  · [High mean and large path budgets](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L301).

  In the positive quadratic path-density regime \(\delta n^2\le p\),
  choose the half long-mass error to be \(\varepsilon\delta\). This gives
  mass at most \((2+\varepsilon)p\) for simple indexed half input when
  \(n\) is sufficiently large, uniformly at cutoffs of at least three.
  When \(p\le\lfloor n^2/4\rfloor\), the all-size full-free pair
  construction on the exact budgets has mass \(2p\), so it approaches
  the half maximum multiplicatively. For sufficiently large \(n\) with
  \(\delta n^2\le p\) and \(k\ge3\), choose the exact-count maximum from
  any feasible literal half family, take \(\varepsilon=1\), and use the
  low-mass witness. This gives the original-average conclusion
  of the literal Lemma 39 in this regime, within the paper's two budgets,
  with mass at least \(M/8\) and full exclusion at every size.
  [Relative mass bound](OnlineReachabilityPreservers/DensePathBudgetFrozenFull.lean#L14)
  · [Exact-budget pair comparison](OnlineReachabilityPreservers/DensePathBudgetFrozenFull.lean#L29)
  · [Starting-average witness](OnlineReachabilityPreservers/DensePathBudgetFrozenFull.lean#L51).

  To bound all half long-row mass at the \(n\sqrt p\) scale, restrict to
  the rows of length at least three with their parent arrival order.
  If they have mass more than \(\eta n\sqrt p\), their count \(p'\)
  is at least \(\eta\sqrt p\) by the maximum possible length \(n\), and
  their mass is at least \(\eta n\sqrt{p'}\). The upstream theorem forces
  \(p'\ge\delta n^2\) when \(p'\) is large. The pair bound also gives
  \(p'\le n^2\), ensuring the regularity bound applies. The mass is
  at most \(2p'+\delta n^2/2\) by regularity and at least \(3p'\)
  by the restriction, a contradiction. For bounded path budgets the
  simple length limit gives the additional term linear in \(n\).
  [Preserved restriction and mass estimate](OnlineReachabilityPreservers/HalfThreeLongMassScale.lean#L13)
  · [Bound at every budget](OnlineReachabilityPreservers/HalfThreeLongMassScale.lean#L87)
  · [Uniform bound on smaller outputs](OnlineReachabilityPreservers/HalfThreeLongMassScale.lean#L107)
  · [Total half mass](OnlineReachabilityPreservers/HalfThreeLongMassScale.lean#L132).

  A hexagonal grid supplies a full-three witness of degree three with
  a linear indexed row count in its width parameter and quadratic vertex budget.
  The rows are the lines of constant \(x\), \(y\), and \(x+y\) in the
  grid. Their respective directions \((0,-1),(1,0),(-1,1)\) give the
  comparison equations used to exclude a river and a two-step detour.
  A parallel row with a common endpoint is the same line. On a row,
  an interval of \(w\) consecutive coordinates gives the length lower
  bound, and projection into the ambient \((2w-1)\)-coordinate interval
  gives the upper bound. The sum of the degrees gives the exact mass.
  [Bridge argument](OnlineReachabilityPreservers/FullThreeHexGrid.lean#L117)
  · [Point degrees](OnlineReachabilityPreservers/FullThreeHexGrid.lean#L137)
  · [Line lengths](OnlineReachabilityPreservers/FullThreeHexGrid.lean#L177)
  · [Vertex count](OnlineReachabilityPreservers/FullThreeHexGrid.lean#L252)
  · [Path count](OnlineReachabilityPreservers/FullThreeHexGrid.lean#L258).

  For \(0<p\), \(8p\le n\), and \(p(p-1)\le108n\), split the literal
  half-three maximum into two mass cases when the exact counts are feasible. Above
  \(8n\), the moment \(M^2\le n(p(p-1)+3M)\) implies \(p^2>40n\).
  The budget hypothesis puts \(M\) at most \(12n\), and the ceiling
  width \(w=\lceil M/(4p)\rceil\) satisfies \(8pw\le25n\). Squaring
  verifies the hexagonal grid vertex allowance, while \(6w\le p\)
  verifies the path allowance. Use the smaller of the two integer
  copy counts. Rounding down keeps at least half of the limiting
  budget in that coordinate. Uniform degree and the length lower
  bound give retention of at least \(M/8\). Degree three meets the
  starting degree caps, and the length interval meets the starting
  length caps. The output has literal rows and full exclusion through
  size three. The same disjoint-copy proof accepts other finite
  full-three families with the appropriate degree and length bounds.
  [Width and grid witness](OnlineReachabilityPreservers/FullThreeHexGridCleaning.lean#L173)
  · [Finite copy argument](OnlineReachabilityPreservers/FullThreeHexGridCleaning.lean#L69)
  · [Exact-count maximum and frozen witness](OnlineReachabilityPreservers/FullThreeHexGridCleaning.lean#L186).

  A square grid with both orientations of each axis line improves this
  cutoff-three comparison. Any proposed two-step detour must use the
  river axis twice. Otherwise its perpendicular displacement is nonzero
  or its displacement along the river axis is zero. Both steps then lie
  on the river's line, which has just two row labels. One-step detours
  would reuse the river's label. This supplies degree four with width
  \(w\), vertex count \(w^2\), and indexed path count \(4w\). At width
  at least two, embed the first two values of each coordinate. The
  smaller rows have the same relative order inside their wider rows,
  including the reversed orientations. The latest of these eight
  labels is the river of a half-four bridge in any arrival order.

  If \(0<p\le n\) and \(p(p-1)\le208n\), the degree moment bounds the
  feasible literal half-three maximum by \(16n\). Above \(8n\), use
  \(p^2>40n\) and \(pw\le5n\) at width \(w=\lceil M/(4p)\rceil\)
  to fit a seed square. The regular-copy result supplies all four
  original caps, both budgets, and at least \(M/8\) mass. The low-mass
  construction handles \(M\le8n\). Both branches exclude full bridges
  through size three.
  [Grid proof](OnlineReachabilityPreservers/FullThreeSquareGrid.lean#L86)
  · [Arrival obstruction at every width](OnlineReachabilityPreservers/FullThreeSquareGrid.lean#L316)
  · [Square witness](OnlineReachabilityPreservers/FullThreeSquareGrid.lean#L188)
  · [Literal comparison](OnlineReachabilityPreservers/FullThreeSquareGrid.lean#L222).

  Count all choice sizes together for a sharper constant. For pruned
  mass \(W\), let \(S=(W-n-p)_+\). Encode a three-element subset of
  \(\{0,\ldots,S+1\}\) by its three nonnegative gaps \(a,b,c\) with
  \(a+b+c<S\). Put \(D=1+\lfloor a/n\rfloor\) and
  \(L=1+\lfloor b/p\rfloor\). There are more than \(c\) incidences meeting
  both thresholds, so pick one at index \(c\). Its earlier-row index
  \(D-1\) and upstream-vertex index \(L-1\) give one pair. Inverting the
  upstream injection recovers the incidence and both indices. The
  remainders of \(a\) modulo \(n\) and \(b\) modulo \(p\) recover the gaps
  using those indices and the incidence rank. Hence
  \(S^3/6\le\binom{S+2}{3}\le(np)^2\). Pruning loses at most half the
  original mass, giving \((M-2(n+p))_+^3\le48(np)^2\). The earlier
  linear-or-cubic estimate follows from this one.
  [Shifted cube bound](OnlineReachabilityPreservers/HalfThreeUpstreamMass.lean#L324).

  The balanced case of Bridge Girth v4 Theorem 83 uses a bipartite
  construction of girth at least eight. The Lean witness uses the affine lines
  \(x\mapsto(x,a+sx,b+s^2x)\) over a finite field of order \(q\).
  Each point lies on exactly one line per slope. A line is determined
  by its slope and one point, or by two distinct points. Any incidence
  triangle would use three distinct slopes. Its three differences in
  first coordinate must vanish by the first three moment constraints
  and the Vandermonde theorem. This would identify the river's two
  endpoints. Each of the \(q^3\) rows is a simple list in an arbitrary
  fixed enumeration of the field and has length \(q\). Each vertex
  has degree \(q\), so all four witness-average caps hold. For comparable
  budgets take \(q=2^m\), with \(m\) the smaller of
  \(\lfloor\log_8\min(n,p)\rfloor\) and \(\lfloor\log_{16} M\rfloor\)
  when the smaller budget is at least eight and \(M\ge16\). Its cube
  fits both budgets and its fourth power is at most \(M\). If the budget
  sets the exponent, the half-three linear-or-cubic estimate gives the
  comparison factor \(16(8C)^2\) when each budget is at most \(C\) times
  the other. If the mass sets it, \(M<16q^4\). In the small cases use one
  row on \(\min(n,M)\) vertices for positive \(M\). The input can exclude half
  bridges through any cutoff at least three. The full output excludes
  bridges through size three, the cutoff of this Lemma 39 case.
  [Bridge Girth v4](https://arxiv.org/pdf/2212.11944v4)
  · [Field construction](OnlineReachabilityPreservers/WengerThreeRows.lean#L128)
  · [Uniform comparison](OnlineReachabilityPreservers/WengerThreeRows.lean#L194)
  · [Comparable budgets](OnlineReachabilityPreservers/WengerThreeRows.lean#L242).

  At \(n=p=q^3\) for a field of order \(q\ge11\), the shifted bound gives
  \(M\le4q^4\) for every simple half input through size three. If
  \(M>4q^4\), then \(M-4q^3>4q^3(q-1)\), whose cube is at least
  \(48q^{12}\) by \(10q\le11(q-1)\). The full-three line family is itself
  a feasible literal half family of mass \(q^4\). Thus the literal
  maximum exists and satisfies \(q^4\le M\le4q^4\). Both starting means
  are \(M/q^3\). Every line and vertex has count \(q\), within the
  quarter-to-four range for that starting mean. The full output uses
  both original budgets and retains at least \(M/4\). The proof uses
  the actual half maximum from the printed Lemma 39 at cutoff three.
  [Cube-budget mass](OnlineReachabilityPreservers/FrozenWengerThree.lean#L14)
  · [Starting caps](OnlineReachabilityPreservers/FrozenWengerThree.lean#L45)
  · [Existence at the literal maximum](OnlineReachabilityPreservers/FrozenWengerThree.lean#L90).

  For an earlier base and a later row, count only their latest common
  vertex on the later row. A skipped choice at an incidence \((j,x)\)
  means the earlier base meets row \(j\) again after \(x\). The base
  and \(x\) determine that later row by the same upstream disjointness
  argument. Thus the total number of skipped choices is at most \(M\).
  For a threshold \(T\), at most \(\lfloor M/(T+1)\rfloor\) incidences
  skip more than \(T\) choices. Among the others, having fewer than
  \(D\) retained choices implies fewer than \(D+T\) original choices,
  which occurs at most \(n(D+T)\) times. The same triple-selection
  count with these rank bounds gives
  \((M-\lfloor M/(T+1)\rfloor-((T+1)n+p))_+^3\le6(np)^2\).
  This uses the original rows and holds for every half cutoff at
  least three and positive budgets.

  At equal budgets \(n=p\ge256^3\), take \(T=15\) and
  \(q=2^{\lfloor\log_8 n\rfloor}\). Then \(q\ge256\) and
  \(q^3\le n<8q^3\). The shifted estimate implies \(M\le4nq\).
  For a lower bound on the literal maximum, use one field copy when
  \(n\le4q^3\) and two disjoint copies otherwise. Fill the remaining
  row labels with distinct singleton rows. These rows supply no
  strict comparisons, while all longer rows are distinct by
  full-two exclusion. The resulting exact-count literal family
  has enough mass to give \(q^4\le M\) and \(nq\le4M\). The output
  uses one field copy. These inequalities and \(M\le4nq\) give all
  four starting-average caps and mass between \(M/32\) and \(M\).
  [Latest-hit mass bound](OnlineReachabilityPreservers/HalfThreeUpstreamMass.lean#L541)
  · [Equal-budget upper bound](OnlineReachabilityPreservers/EqualBudgetFrozenFullThree.lean#L13)
  · [Starting caps at the literal maximum](OnlineReachabilityPreservers/EqualBudgetFrozenFullThree.lean#L44).

  At the exact equal budgets \(n=p=q^3\), all field orders
  are covered. If \(q\ge5\), the linear charge \(4n+p\)
  is at most the witness mass \(q^4\), and
  \((np)^2=(q^4)^3\). For \(q=2,3,4\), the directed
  comparison count and Cauchy–Schwarz give
  \(M^2\le n(2(n^2-n)+M)\). Since \(2n\le4q(4q-1)\)
  in these three cases, the quadratic bound again gives
  \(M\le4q^4\). The exact regular field family is eligible
  for the literal half maximum, so \(q^4\le M\).
  Its length and degree are both \(q\), yielding the four
  starting-average caps and mass in \([M/4,M]\).
  [Half upper bound at all field cubes](OnlineReachabilityPreservers/AllFieldCubeFrozenFullThree.lean#L14)
  · [Starting caps at all field cubes](OnlineReachabilityPreservers/AllFieldCubeFrozenFullThree.lean#L48).

  For nearby budgets, write \(b=\min(n,p)\) and \(a=max(n,p)\).
  Assume \(b\ge512^3\) and \(64a\le65b\). With
  \(q=2^{\lfloor\log_8 b\rfloor}\), the latest-hit estimate at
  \(T=15\) gives \(M\le4bq\). Choose one, two, or three copies
  according as \(a\le4q^3\), \(4q^3<a\le8q^3\), or \(8q^3<a\).
  The ratio and \(b<8q^3\) bound the excess of the row budget over
  the vertex budget by at most \(q^3\). Each selected family can
  therefore be padded to the exact row budget with distinct
  singletons. The resulting half maximum satisfies
  \(q^4\le M\) and \(aq\le4M\). One full-three field copy of mass
  \(q^4\) meets both budgets and the four starting-average caps,
  retaining at least \(M/32\).
  [Nearby-budget upper bound](OnlineReachabilityPreservers/NearBudgetFrozenFullThree.lean#L13)
  · [Exact singleton padding](OnlineReachabilityPreservers/ExtremalCopyBounds.lean#L272)
  · [Starting caps at nearby budgets](OnlineReachabilityPreservers/NearBudgetFrozenFullThree.lean#L71).

  To extend the ratio to three halves, use the same number \(w\)
  of first-coordinate layers and slopes in a field of order \(Q\).
  The finite incidence construction preserves both uniqueness of
  a row through two points and the exclusion of incidence
  triangles. Its vertex and row budgets are \(v=wQ^2\), and both
  degrees and lengths equal \(w\). For \(b\ge1024^3\), take
  \(q=2^{\lfloor\log_8 b\rfloor}\). If \(b\le4q^3\), choose
  \(Q=w=q\). Otherwise take \(Q=2q\) and
  \(w=\lfloor b/Q^2\rfloor\). In both cases
  \(v\le b\le4v\), \(w\ge1024\), and \(16b\le65w^3\).
  At \(2\max(n,p)\le3b\), the latest-hit estimate at \(T=31\)
  implies \(M\le4bw\). In fact \(32n+p\le50b\) and
  \(2np\le3b^2\). If \(M>4bw\), the shifted mass \(S\)
  satisfies \(16S>61bw\), contradicting the cubic bound.
  Take \(\lfloor b/v\rfloor\) disjoint copies to show literal half
  feasibility at the exact budgets. They use at least \(b/2\) row labels, so the
  remaining row count fits distinct singleton padding even when
  \(p>n\). This gives both upper caps and mass at least \(vw\)
  at the maximum. One restricted full-three family then has
  \(W=vw\) in \([M/16,M]\) and all four starting caps.
  [Restricting layers and slopes](OnlineReachabilityPreservers/WengerThreeRows.lean#L478)
  · [Half mass estimate](OnlineReachabilityPreservers/ComparableFrozenFullThree.lean#L21)
  · [Starting caps at comparable large budgets](OnlineReachabilityPreservers/ComparableFrozenFullThree.lean#L124).

  For \(a\le2b\) and \(b\ge8192^3\), choose
  \(q=2^{\lfloor\log_8 a\rfloor}\). If \(4a\le15q^3\), take
  \(Q=d=q\). Otherwise take \(Q=2q\) and
  \(d=\lfloor a/Q^2\rfloor\). Keep
  \(\ell=\min(Q,\lfloor b/Q^2\rfloor)-1\) first-coordinate layers.
  Then \(d\ge4096\), \(16a\le73d^3\), and the counts
  \(V=\ell Q^2\), \(R=dQ^2\) satisfy
  \(V+Q^2\le b\le4V\) and \(R\le a\le4R\).
  The latest-hit estimate at \(T=63\) uses
  \(16(np)^2\le146(bd)^3\) and gives \(16M\le63bd\).
  Rounding the layer width gives \(bd\le a\ell+2a\), and
  \(128a\le bd\) transfers the bound to \(M\le4a\ell\).
  For \(p\ge n\), the reserved \(Q^2\) labels support the
  remaining row count in a disjoint balanced two-layer family.
  In the other orientation, the padded rows are singletons.
  Both candidates certify exact literal half feasibility and
  give \(W=\ell dQ^2\le M\). With \(b\le4V\) and \(a\le4R\),
  this proves both upper caps. The one restricted full-three
  family fits the original budgets and retains at least \(M/16\).
  [Independent widths and transposition](OnlineReachabilityPreservers/WengerThreeRows.lean#L461)
  · [Half mass estimate](OnlineReachabilityPreservers/FactorTwoFrozenFullThree.lean#L44)
  · [Starting caps at ratio at most two](OnlineReachabilityPreservers/FactorTwoFrozenFullThree.lean#L489).

At the same minimum budget \(8192^3\), the cutoff-three result
extends to \(5\max(n,p)\le11\min(n,p)\). The field scale is chosen
with a tighter switch between consecutive powers of two. The full
witness still meets the four caps at the literal half maximum's
starting averages, fits both original budgets, and retains at least
one sixteenth of that maximum.
[Half mass estimate at ratio eleven fifths](OnlineReachabilityPreservers/FactorTwoFrozenFullThree.lean#L71)
· [Starting caps at ratio eleven fifths](OnlineReachabilityPreservers/FactorTwoFrozenFullThree.lean#L442).

When the smaller budget is at least \(131{,}072^3\), the same
conclusion holds throughout \(2\max(n,p)\le5\min(n,p)\). The
larger minimum budget permits a sharper shifted-cube estimate,
together with the tighter switch between consecutive powers of two.
The full witness still fits both original budgets, meets all four
starting-average caps, and retains at least one sixteenth of the
literal half maximum.
[Half mass estimate at ratio five halves](OnlineReachabilityPreservers/FactorTwoFrozenFullThree.lean#L102)
· [Starting caps at ratio five halves](OnlineReachabilityPreservers/FactorTwoFrozenFullThree.lean#L466).

When the path budget is at least the vertex budget, the cutoff-three
comparison holds throughout \(n\le p\le8n\) for
\(n\ge65{,}536^3\). Use the Wenger slope groups in both directions
as needed. The field scale can switch when the vertex budget needs
another layer. The regular full witness fits both original budgets,
satisfies all four starting-average caps, and retains at least
one sixteenth of the literal half maximum.
[Select the field scale](OnlineReachabilityPreservers/PathHeavyWengerFullThree.lean#L97)
· [Control the half-three mass in the two load scales](OnlineReachabilityPreservers/PathHeavyWengerFullThree.lean#L55)
· [Literal comparison for path budgets through eight times the vertex budget](OnlineReachabilityPreservers/PathHeavyWengerFullThree.lean#L227).

  A second finite-field construction treats the exact budget pairs
  \((q^4,q^5)\) and \((q^5,q^4)\). The map \(z\mapsto z^2+z\)
  takes zero and minus one to the same value. Over every finite field,
  this leaves a value \(\nu\) outside the image. The quadratic form
  \(Q(s,t)=s^2+st-\nu t^2\) is nonzero on nonzero slope differences.
  Use lines \((x,a+sx,b+tx,c+Q(s,t)x)\). A purported incidence
  triangle supplies increments \(\alpha,\beta,\gamma\) with
  \(\alpha+\beta+\gamma=0\). Centering slopes at the third line and
  eliminating the first two slope coordinates gives
  \(\alpha(\alpha+\beta)Q(\Delta s,\Delta t)=0\), contradicting the
  distinct vertices and slopes. A pair of points determines at most
  one line. Both facts survive transposing points and lines. The
  resulting full-three families have mass \(q^6\) and exact degrees
  and lengths. When \(q\ge5\), the latest-hit estimate at \(T=3\)
  bounds all half-three masses by \(4q^6\) at either budget. The
  full family is eligible for the literal half maximum and its
  mass is therefore at most that maximum. These bounds give all
  four starting-average caps and quarter-mass retention at cutoff
  three, including in characteristic two.
  [Quadratic construction](OnlineReachabilityPreservers/QuadraticThreeRows.lean#L152)
  · [Half mass bound](OnlineReachabilityPreservers/QuadraticThreeRows.lean#L179)
  · [Starting caps at quadratic budgets](OnlineReachabilityPreservers/QuadraticThreeRows.lean#L205).

The layers and slopes of this quadratic family can be restricted
independently. Over a field of order \(q\ge36\), keep \(u\) layers
with \(q/2\le u\le q\), and \(s\) slopes with \(q^2/2\le s\le q^2\).
At the exact budget pair \((u q^3,s q^3)\) or its transpose, the
full-three witness has mass \(usq^3\), at least a quarter of the
literal half maximum. It satisfies the four caps at the half
maximum’s starting averages.
[Restrict both coordinates](OnlineReachabilityPreservers/QuadraticThreeRows.lean#L368)
· [Bound the half-three mass](OnlineReachabilityPreservers/RectangularQuadraticHalfMass.lean#L15)
· [Literal Lemma 39 witness in the rectangular range](OnlineReachabilityPreservers/RectangularQuadraticHalfMass.lean#L60).

For \(q\ge80\), the cutoff-three conclusion also holds throughout
the integer budget cells around the restricted quadratic family.
The layer-side budget ranges from \(\lceil q/2\rceil q^3\) to strictly
below \((q+1)q^3\). The slope-side budget ranges from
\(\lceil q^2/2\rceil q^3\) to strictly below \((q^2+1)q^3\). Either
ordering of the two budgets is allowed. Singletons certify the lower
mass comparison at the exact budgets. The regular full witness uses
the smaller grid counts and meets all four starting-average caps.
[Locate the exact budget cell](OnlineReachabilityPreservers/QuadraticBudgetCells.lean#L32)
· [Bound half-three mass through the cell](OnlineReachabilityPreservers/QuadraticBudgetCells.lean#L67)
· [Literal Lemma 39 witness](OnlineReachabilityPreservers/QuadraticBudgetCells.lean#L149).

The same proof handles more unequal restrictions when both retained
counts are at least 40 and \(q^3\le4us\). For example, when \(q=256\),
one can keep 64 layers and all 65,536 slopes. The original budgets
can still exceed the grid budgets by less than \(q^3\) on each side,
and either orientation is allowed.
[Half mass bound under the product condition](OnlineReachabilityPreservers/QuadraticBudgetCells.lean#L54)
· [Literal cutoff-three witness](OnlineReachabilityPreservers/QuadraticBudgetCells.lean#L88).

The quadratic rows can also be used in both directions. This keeps
their lengths and the vertex budget, and doubles the row budget,
vertex degrees and mass. The doubled quadratic cells use the weaker
product condition \(q^3\le8us\), with both counts at least 40.
Each original budget may still exceed its corresponding grid
budget by less than \(q^3\). The regular full witness attains the four
starting-average caps and at least one quarter of the literal half
maximum at cutoff three.
[Use both row directions](OnlineReachabilityPreservers/DoubledQuadraticBudgetCells.lean#L16)
· [Literal witness for doubled row budgets](OnlineReachabilityPreservers/DoubledQuadraticBudgetCells.lean#L40).

Add the reversals of all rows in selected groups to attain intermediate
row budgets. A group contains \(q^3\) rows and contributes exactly one
incidence at each vertex. Let \(w\) be the retained row length and
\(d\) the total degree after adding the reversals. The regular
witness has budgets \((wq^3,dq^3)\) and mass \(wdq^3\). It works
when \(w,d\ge40\), \(q^3\le4wd\), and either \(w\le q,d\le2q^2\)
or \(w\le q^2,d\le2q\). Each original budget can exceed the witness
budget by less than \(q^3\). The witness has at least one quarter
of the literal half maximum and meets all four starting-average caps
at cutoff three.
[Exact effect of reversing groups](OnlineReachabilityPreservers/PartialRowOrientations.lean#L81)
· [Choose the total degree](OnlineReachabilityPreservers/FlexibleQuadraticBudgetCells.lean#L41)
· [Literal cutoff-three witness](OnlineReachabilityPreservers/FlexibleQuadraticBudgetCells.lean#L78).

The grid estimate uses the step size and the two retained widths.
For the Wenger family the grid step is \(q^2\). At cutoff three, take
\(w,d\ge40\), \(w\le q\), \(d\le2q\), and \(q^2\le4wd\).
The regular full witness has budgets \((wq^2,dq^2)\) and mass
\(wdq^2\). Each original budget may exceed its grid value by less
than \(q^2\). The witness meets all four starting-average caps and
has at least one quarter of the literal half maximum. For example,
\(q=512\), \(w=65\), and \(d=1023\) allow the off-grid budgets
\((17{,}039{,}361,268{,}173{,}313)\) with an odd vertex degree.
[Regular budget comparison](OnlineReachabilityPreservers/RegularBudgetCells.lean#L144)
· [Wenger group construction](OnlineReachabilityPreservers/WengerThreeRows.lean#L366)
· [Literal cutoff-three witness for Wenger budgets](OnlineReachabilityPreservers/FlexibleWengerBudgetCells.lean#L66).

  Retaining \(m\) first-coordinate layers, with \(2\le m\le q\),
  gives regular full-three counts \((mq^3,q^5)\) and their transpose.
  Choose \(m=q-1\) when \(q\ge16\). For either base budget
  \((N,P)\) in \(\{(q^4,q^5),(q^5,q^4)\}\), enlarge the two budgets
  to \(N\le n\le9N/8\) and \(P\le p\le9P/8\).
  In the first orientation, the deleted layer reserves at least
  \(q^3\) vertex labels. The balanced two-layer family on those unused
  labels can supply the \(p-q^5\) additional distinct rows. The
  full bridge exclusion survives disjoint union since every bridge
  stays in its river's component. In the transpose, the remaining
  row count after the restriction is at most \(n\), so distinct
  singleton padding suffices. With \(W=q^5(q-1)\), the exact
  feasible family has mass at least \(W\). The threshold \(T=3\)
  gives \(M\le4W\). In detail, \(8(4n+p)\le45q^5\) and
  \(64np\le81q^9\). If \(M>4W\), the shifted mass \(S\)
  satisfies \(4S>9q^6\), violating the cubic bound. The regular
  restricted witness has mass \(W\), meets both budgets, and fits
  all four starting-average caps at the literal maximum.
  [Restricted field layers](OnlineReachabilityPreservers/QuadraticThreeRows.lean#L387)
  · [Full disjoint union](OnlineReachabilityPreservers/FullDisjointUnion.lean#L225)
  · [Half mass near quadratic budgets](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L100)
  · [Starting caps near quadratic budgets](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L515).

  For \(q\ge16\) at cutoff three, the quadratic starting-average comparison
  extends to original budgets at least the two field dimensions with
  \(8np\le11q^9\). A regular full-three witness with one fewer layer
  has mass \(W=q^5(q-1)\). The exact literal half maximum is in
  \([W,4W]\). The bound uses the latest-intersection cube
  estimate and the product of the budgets.
  [Product bound on half mass](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L77) · [Starting-average witness in the product range](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L431).

  At cutoff three and field order \(q\ge43\), the quadratic result allows
  \(np\le2q^9\) when both budgets are at least their field dimensions. It keeps the
  one-layer-short witness and all four starting-average caps.
  [Quadratic mass bound for twice the base product](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L198) · [Quadratic starting-average witness](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L454).

  At cutoff three and field order \(q\ge1066\), the same
  quadratic witness works up to \(np\le3q^9\) when both budgets
  are at least their field dimensions. The stronger intersection
  estimate keeps the starting-average caps and quarter-mass guarantee.
  [Quadratic mass bound for three times the base product](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L234) · [Quadratic starting-average witness](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L483).

  The affine Hermitian construction uses the quadratic extension
  defined by \(\theta^2+\theta=\nu\), for the same missing value
  \(\nu\) of \(z^2+z\). In coordinates \(u+v\theta\) the
  trace is \(2u-v\), so every trace fiber has exactly \(q\)
  elements, including in characteristic two. A point
  \((x,y,z,w)\) satisfies
  \(\operatorname{Tr}(w)+\operatorname{Tr}(\bar{x}z)+
  \operatorname{N}(y)=0\). Choose \(x,y,z\) freely and use one
  free coordinate of \(w\). On a line parameterized by \(x\),
  set \(y=b+sx\), \(z=c+tx\), and
  \(w=d-(\bar c+\bar b s)x\), where
  \(\operatorname{Tr}(d)=-\operatorname{N}(b)\) and
  \(\operatorname{Tr}(t)=-\operatorname{N}(s)\).
  There are \(q^8\) independent line labels and \(q^7\) point
  labels. Fixing a point leaves the \(q^3\) choices of \(s,t\),
  and a line has \(q^2\) choices of \(x\).
  Orthogonality between two directions out of a shared point
  implies a zero norm for the difference of their first slope
  coordinates. The second coordinates then agree as well.
  This excludes incidence triangles and full bridges through three
  in either orientation. At \(q\ge3\), the two exact budget pairs
  satisfy \(4n+p\le q^{10}\) and \((np)^2=(q^{10})^3\).
  The latest-hit estimate at \(T=3\) then gives \(M\le4q^{10}\).
  The regular full witness is eligible for the literal half
  maximum, and its degree and length times their respective
  budgets are both \(q^{10}\). These equalities give the four
  starting-average caps.
  [Finite incidence transfer](OnlineReachabilityPreservers/IncidenceFullThree.lean#L154)
  · [Regular-witness starting caps](OnlineReachabilityPreservers/IncidenceFullThree.lean#L253)
  · [Hermitian construction](OnlineReachabilityPreservers/HermitianThreeRows.lean#L306)
  · [Half mass bound](OnlineReachabilityPreservers/HermitianThreeRows.lean#L353)
  · [Starting caps at Hermitian budgets](OnlineReachabilityPreservers/HermitianThreeRows.lean#L377).

  For arbitrary \(k\ge2\) and prime \(q\), use coordinates
  \((x,a_1+xs,\ldots,a_{k-1}+xs^{k-1})\) over the prime field,
  with \(x\) in the natural order of its \(q\) integer representatives.
  Each slope and translation vector defines a distinct row. Given
  a point and slope, the translation vector is unique, so the
  degree and length are both \(q\). The \(q^k\) exact rows and
  \(q^k\) vertices give mass \(q^{k+1}\) and the four caps at
  their own averages. For a bridge through cutoff \(k\), take the
  first-coordinate increments along its arcs and the negative
  endpoint increment along its river. Their moments of orders
  zero through \(k-1\) vanish by telescoping all coordinates.
  Group equal slopes and apply Vandermonde to the distinct slopes.
  At the slope of the first arc, the river makes no contribution
  because distinct rows through the initial point have different
  slopes. The coefficient is an integer sum of positive increments
  at most the total endpoint increment, which is less than \(q\).
  This contradicts its vanishing in the prime field. In addition,
  an arc chain uses distinct first-coordinate layers, so a bridge
  has size at most \(q\) and the full exclusion holds at all sizes
  when \(q\le k\).
  [Prime-field moment rows](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L575).

  Below cutoff two, both exclusions are vacuous. On \(n\) vertices the
  count of simple lists, including the empty list, is less than \(3n!\).
  Encode a nonempty list by its head and a shorter list on the remaining
  vertices. Choose \(q=\min(p,n!)\) distinct permutations of all \(n\)
  vertices. Feasibility permits including these rows in an exact
  \(p\)-row family, so the original maximum \(M\) is at least \(qn\).
  Every allowed row has length at most \(n\), and \(p\le3q\), giving
  \(M\le pn\le 3qn\). The spanning witness uses the original vertex
  ground set, with each degree exactly \(q\) and each length exactly
  \(n\). It meets the four caps at both sets of averages.
  [Simple-list count](OnlineReachabilityPreservers/LiteralShortCutoff.lean#L63)
  · [Literal boundary construction](OnlineReachabilityPreservers/LiteralShortCutoff.lean#L121).

  The literal feasibility regions at half and full cutoff three
  coincide. Count consecutive comparisons from each simple row. In a
  transitive triangle of these comparisons the two detour steps cannot
  belong to the same row, since they would give a parallel comparison
  to the shortcut. A shortcut cannot share the first or last detour
  row, since the positions are consecutive. Its arrival is therefore
  earlier than the final step. A reciprocal pair with a common
  out-neighbor would give opposite arrival requirements. Deleting
  the pair loses its two directed edges and at most two links per
  other vertex. With no reciprocal pair, the edges and their reversals
  are disjoint. This proves the balanced bidirectional bound on
  consecutive comparisons and hence on the number of nonsingletons.
  It bounds the incidence mass above the nonempty row count as well.
  [Triangle order](OnlineReachabilityPreservers/HalfThreeLiteralCapacity.lean#L225)
  · [Consecutive comparisons](OnlineReachabilityPreservers/HalfThreeLiteralCapacity.lean#L302)
  · [Exact half-three feasibility](OnlineReachabilityPreservers/HalfThreeLiteralCapacity.lean#L374).

  For half cutoff at least four, two disjoint reciprocal pairs
  have at most three consecutive comparisons between them. Each
  vertex can receive at most one from the opposite pair. If all
  four receive one, a reciprocal cross pair forces a bidirected
  square. With only one-way cross arcs, the four arcs make a directed
  cycle. In both configurations, two detours to the same target
  force opposite arrival orders. A three-step detour may share
  a row consecutively, in which case contract those steps and keep
  its final row. The reverse middle or specified cross comparison
  excludes a shared first and last row even in arbitrary path
  orders.
  [Detour arrival constraint](OnlineReachabilityPreservers/HalfFourAdjacentObstructions.lean#L26)
  · [Cross-arc bound](OnlineReachabilityPreservers/HalfFourAdjacentObstructions.lean#L207).

  The cross bound sharpens the global count. Delete the endpoints of a
  reciprocal pair. With no reciprocal pair left, the remaining directed
  edges inject into the unordered pairs. The two vertices of a second
  reciprocal pair contribute at most three cross links, saving one from
  their allowance of four. Induction gives at most \(\binom n2+1\) consecutive
  steps at every half cutoff of at least four. The literal row count is
  at most \(n+\binom n2+1\), and the mass above the nonempty row count
  is at most \(\binom n2+1\).
  [Directed count](OnlineReachabilityPreservers/HalfFourLiteralCapacity.lean#L32)
  · [Consecutive-step count](OnlineReachabilityPreservers/HalfFourLiteralCapacity.lean#L101)
  · [Mass bound](OnlineReachabilityPreservers/HalfFourLiteralCapacity.lean#L118)
  · [Literal count at cutoffs at least four](OnlineReachabilityPreservers/HalfFourLiteralCapacity.lean#L129).

  For \(n\ge2\), one family attains the cutoff-four bound and excludes
  half bridges of every size. Take every increasing pair and every
  singleton, and add the reverse of the pair of highest
  vertices. Order the rows lexicographically by their endpoint labels.
  Identify the two highest vertices with the same rank. Every step
  weakly increases rank, and the first step from any lower vertex
  strictly increases it. A detour with at least two steps from a lower
  vertex therefore has a later final row. A detour of at least two
  steps from either highest vertex would have to repeat a vertex.
  Keeping an initial segment
  gives every smaller row count. Thus for \(n\ge2\) the exact literal
  capacity is \(n+\binom n2+1\) at every half cutoff at least four, and
  for \(n\le1\) it is \(n\). At the saturated count with \(n\ge2\),
  every feasible family has mass \(n+2(\binom n2+1)\).
  [Rank proof](OnlineReachabilityPreservers/HalfAllLiteralCapacity.lean#L105)
  · [Row count of the construction](OnlineReachabilityPreservers/HalfAllLiteralCapacity.lean#L167)
  · [Exact feasibility from cutoff four](OnlineReachabilityPreservers/HalfAllLiteralCapacity.lean#L252)
  · [All-size feasibility](OnlineReachabilityPreservers/HalfAllLiteralCapacity.lean#L272)
  · [Saturated mass](OnlineReachabilityPreservers/HalfAllLiteralCapacity.lean#L283).

  At the saturated half budget \(p=n+\binom n2+1\), the literal half mass
  is exactly \(n^2+2\) for \(n\ge2\) at half cutoffs of at least four.
  A literal witness with \(v\) vertices and \(q\) rows excludes full bridges
  of every size if its full cutoff is at least \(\min(v,q)\). Its row
  capacity is at most \(n+\lfloor n^2/4\rfloor\)
  for large \(n\). Adding the uniform subquadratic mass of long rows
  bounds the full mass by \((1/2+\varepsilon)n^2\) for large enough
  \(n\). The one-way square bipartite witness on \(2\lfloor n/2\rfloor\)
  vertices has degree \(\lfloor n/2\rfloor\), row length two, and
  mass at least \((1/2-\varepsilon)n^2\). It fits both original budgets
  and meets all four original-average caps. In particular, at full
  cutoffs covering \(n\), the best literal full mass is asymptotically
  one half of the saturated half mass.
  [Full mass upper bound](OnlineReachabilityPreservers/SaturatedLiteralHalfFull.lean#L16)
  · [Original-average pair witness](OnlineReachabilityPreservers/SaturatedLiteralHalfFull.lean#L66)
  · [Joint comparison](OnlineReachabilityPreservers/SaturatedLiteralHalfFull.lean#L150).




  The exact literal budgets \(n=4,p=11\) are feasible for half exclusion
  at every cutoff and infeasible for full exclusion at \(k\ge4\). The
  half witness uses four singleton rows, three early arrows from vertex
  zero, and four arrows of a bidirectional star on the other vertices.
  In a putative full witness, each of seven nonsingleton rows would own
  a distinct directed first step. With only six unordered vertex pairs
  this gives a reciprocal pair. If the contraction of that pair merges
  two other steps, the two steps and one direction of the reciprocal
  pair already give a three-bridge. Otherwise the five remaining steps
  map to distinct arrows on three vertices. They contain a full
  transitive triple in one of two opposite orders. Lifting through the
  reciprocal pair gives a three- or four-bridge in the original rows.
  This separates the exact feasible domains. The at-most-count comparison
  in the statement of Lemma 39 can still use a smaller full family.
  [Half witness](OnlineReachabilityPreservers/FourVertexLiteralFeasibility.lean#L34)
  · [Full count bound](OnlineReachabilityPreservers/FourVertexLiteralFeasibility.lean#L322)
  · [Exact feasibility separation](OnlineReachabilityPreservers/FourVertexLiteralFeasibility.lean#L408).

- In Lemma 24, the paths `(0,1,2)` and `(2,1,0)` share three vertices without
  a bridge. Lean proves the ordering and fiber bound for arbitrary simple paths
  by choosing one witness for each middle path and using the 2-bridge exclusion
  to rule out repeated corners in the proposed 4-bridge. Full bridge-freeness
  gives strict order at the right. The paths `[(0), (2,1), (0,1,2)]` have
  one middle path and two witnesses for the same outer paths. For Lemma 26,
  Lean prunes opposite intersections before counting distinct triples. The
  pruned system retains at least half the original mass, its witnesses are
  unique, and every counted triple occurs in the original system. This yields
  the unrestricted initial bound of Lemma 27. The common vertex order of
  growth paths gives uniqueness directly.
  [General fiber and example](OnlineReachabilityPreservers/CyclicIntersections.lean)
  · [General chain count and initial bound](OnlineReachabilityPreservers/GeneralInitial.lean).
- Lemma 28 writes a difference of a right-hand intersection position with
  itself in the definition of close pairs. Its collision argument instead
  bounds the difference between the two right-hand intersection positions.
  The [finite branching count](OnlineReachabilityPreservers/ClosePairs.lean)
  uses this corrected condition, including a zero right displacement, and
  preserves the identity of each branching segment through its start vertex.
  The definition follows the detailed Appendix A.3 sampling. All paths
  meeting the base can branch. The overview in Section 3.3 describes only
  paths earlier than the base, which is a different restriction.
- Appendix B's branching-degree assertion applies off the base path for the
  \(Q\) count. Using the convention that a branching segment contains its
  start, several segments can share that start on the base. The proof shows
  both vertices of each \(Q\) tuple are off the base under full bridge-freeness
  and a common vertex order.
- Lemma 34's first two moment displays omit the \(+d\) in the linear
  contribution \(n_x(\ell+d)\) from Lemma 31. The inequality before the
  case analysis restores it. The sampled moment estimate retains both terms.
- Lemma 35 describes the number of tuples charged to each important
  incidence as \(\Theta(xd)\). The count uses an upper bound because the
  qualifying middle path and order conditions can remove choices.
  In a common vertex order the induced family has its own source-restricted
  incidence proof. The cyclic case needs the restrictions above.
- Lemmas 40–42 print a free exponent \(a\) on the first power of \(p\). The
  integrand and the starting/target bounds use \(p^{1/2}\). The recurrence
  uses \(2/3\le b<1/\sqrt2\). This is within the range where the integral
  estimates use sublinear powers of \(p\).
- Theorem 18 displays \(T^{1/2-\varepsilon}\), while Theorem 7 and the
  subsequent use in Sections 5.1–5.2 use \(T^{1/2+\varepsilon}\).
  The [cited online buy-at-bulk paper](https://arxiv.org/abs/1509.03212)
  gives the latter exponent with polylogarithmic factors in the graph size.
  The replacement unit-cost rule attains
  \(K(1+\log n)^{h+4}T^{1/2+\varepsilon}\,\mathrm{OPT}\) in expectation on
  each fixed feasible prefix of distinct non-self demands. The template height
  \(h\) and constant \(K\) depend only on \(\varepsilon>0\). The bound includes
  the empty prefix. The Steiner application can absorb the graph polylogarithm
  into its final exponent slack.
  [Checked demand-dependent bound](OnlineReachabilityPreservers/SteinerCompetitive.lean).
- Lemma 2.12 in the full version of [24] prints both height-reduction
  cost inequalities in the direction opposite to the bounds used by its
  Theorem 2.5. The comparison used there bounds the auxiliary optimum by
  the original optimum times the height-reduction factor, and bounds the
  cost of expanding a purchased auxiliary tree by its auxiliary cost.
  Lemma 5.2 of the cited source already prints the first inequality in
  reverse, and its Appendix A proves the direction needed by the reduction.
  It prints the expansion inequality in the needed direction.
  [Grigorescu–Lin–Quanrud, full version](https://arxiv.org/pdf/2103.04543v3#page=15)
  · [Height-reduction source](https://par.nsf.gov/servlets/purl/10210282#page=13).
- Theorem 1's table has a different pairwise rounded presentation
  (\(0.73,0.54\)) than its theorem and abstract (\(0.72,0.56\)).
  The sharper expression has its first two exponents related by
  \(a\mapsto (a,2-2a)\). For \(p\ge\sqrt n\) that term decreases as
  \(a\) increases. Near and below \(\sqrt n\), use a small-demand bound
  to justify uniform rounding. Rounding alone does not absorb arbitrary
  \(n^{o(1)}\) loss when \(p\) is of order \(\sqrt n\).
  At the dense end, \(p\) of order \(n^2/\log n\) also leaves no fixed
  power of \(n\) to absorb the loss. The graph cap \(n^2\) alone does not
  bridge the gap between this sharp asymptotic statement and the rounded bound.
  The no-log acyclic estimate gives the rounded graph bound after two
  iterations with \((a,b)=(62/85,1006/1437)\).
  The limiting bound keeps a fixed small-demand coefficient and chooses a
  vertex-count-dependent slack from the finite iteration bounds.
  [Checked online bounds](OnlineReachabilityPreservers/OnlineSharp.lean).
- The pairwise instantiation of Algorithm 3 checks the number of pairs and
  the edge count after the expensive phase and searches for the smallest
  certified integer quota up to the number of condensation arcs. Every proven
  upper bound on the adaptive prefix certifies a quota. The dyadic proof uses
  the smaller of the initial and sharp rate envelopes to keep the first
  quota linear even with vertex-count-dependent slack.
  [Checked pairwise assignments](OnlineReachabilityPreservers/PairwiseNonAdaptive.lean).
- The hit phase draws with replacement and then deduplicates the sampled
  vertices. For a demand \((s,t)\), it uses the vertices reachable from
  \(s\) that can reach \(t\). This region contains every vertex on a simple
  \(s\)-to-\(t\) path. In a cyclic graph two hub legs can concatenate to a
  walk. Their original edges still certify the required reachability.
  [Checked sampling and routing](OnlineReachabilityPreservers/SteinerHubs.lean).
- The phase composition skips a hit when the hub phase already serves it.
  The hub charge therefore uses the hub trace itself. In the generic phase
  assembly, the early routine can affect which misses arrive after a positive
  cutoff. The thin thresholds are independent of this trace. For Theorems 8
  and 21, the complete evaluator splits the fixed distinct non-self trace
  before sampling and runs the late assembly with cutoff zero. The thin trace
  then depends only on those arrivals and the hubs, independently of the early
  seeds and thin thresholds. A missed thick pair triggers a full-graph
  purchase charged to the bad hub event.
  [Checked phase composition](OnlineReachabilityPreservers/SteinerAssembly.lean)
  · [Complete evaluator](OnlineReachabilityPreservers/SteinerComplete.lean).
- The [second-moment estimate](OnlineReachabilityPreservers/SecondMoment.lean)
  of Appendix A is checked for a common vertex order under the inductive
  subfamily bound. The [finite online iteration](OnlineReachabilityPreservers/OnlineBound.lean)
  uses the acyclic expectation estimates and handles the window exceptions.
  The intermediate discrepancies concern the printed arguments and formulas.

### Grouping bounded forests of opposite incidences

An ordered forest with at most one later successor at each occurrence
can be split into groups of at most \(B\) occurrences by deleting at most
one occurrence per \(B+1\) original occurrences. Each surviving edge lies
in one group. Apply this at each vertex after removing incidences with
multiple later opposite partners. For simple half-five-free rows with
positive budgets at most \(M\) and lengths within the original cap, at most \(M/4\) branching
incidences suffice for a cleaning with at least \(M/100\) mass, both
original budgets, and all four original-average caps.
[Bounded groups in an ordered forest](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L23)
· [Grouping after branching deletions](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L273)
· [Half-five cleaning for length-capped rows](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L599).

The same bound allows longer original rows if the short-return
components at cutoff five each fit the original upper length cap.
The proof transports each component bound through the ordered row
restriction and the relabelling into degree copies.
[Projected component bound](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L160)
· [Half-five cleaning for bounded row components](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L580).

The forest cleaning can also start after prior deletions. Use the
original mass \(M\) for both widths. If the retained input has mass
\(S\le M\), its branching count is \(T\), and \(3M+4T\le4S\),
the same component-width premise gives a witness with at least \(M/100\)
incidences and the original budgets and caps.
[Cleaning after prior deletions](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L562).

At half cutoff five the path splitting step can protect just the
direct opposite comparisons. Pack their two ends together in both
parent rows. The forest guarantee then applies when each of these
row components fits the original length width.
[Packing the directly opposite endpoints](OnlineReachabilityPreservers/HalfFiveBoundedLocalPartners.lean#L389)
· [Forest cleaning at return radius one](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L540).

Only branching at vertices above the original degree width has to
be charged. The proof leaves each lighter vertex in a single group.
Use the high-degree branching count as \(T\) in the same retained-mass
test, with the same row-component cap and both original budgets.
A checked nine-row input has mass 25 and seven branching incidences,
all at vertices within the degree width. Its high-degree branching
charge is zero.
[Forest cleaning with degree-based branching](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L510)
· [Whole-system branching count](OnlineReachabilityPreservers/HalfFiveHighBranchingAudit.lean#L45)
· [Zero high-degree branching count](OnlineReachabilityPreservers/HalfFiveHighBranchingAudit.lean#L53).

At half cutoff five, the direct-opposite row components can be clipped
before or after removing branching incidences. In the path-first order,
add the initial deletion count, the original-width clipping loss and
the branching count after clipping. In the branching-first order, add
the original branching count and the clipping loss recomputed after
that deletion. For simple half-five-free input with positive budgets
at most the original mass \(M\), a total at most \(M/4\) in either
order gives \(M/100\) retention, both budgets and all four original-average
caps. For distinct nonempty input the distinct version also keeps those
conditions on the output.
[Indexed path-first guarantee](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L112)
· [Distinct nonempty path-first guarantee](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L158)
· [Indexed branching-first guarantee](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L131)
· [Distinct nonempty branching-first guarantee](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L177).

The same shared budget can count branching only above the original
degree width. In the path-first order, evaluate that count after path
clipping. In the branching-first order, delete only overfull branching
incidences before recomputing the path excess. The retention and both
original budgets and caps follow under the same quarter-mass guard.
[Indexed path-first with high-degree branching](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L51)
· [Distinct nonempty path-first with high-degree branching](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L194)
· [Indexed high-degree branching-first](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L84)
· [Distinct nonempty high-degree branching-first](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L212).

**Half-five with selected partner pairs.** The row splitting can align marked
pairs in synchronized width blocks while keeping each direct opposite component
of an unmarked row intact. The component-width hypothesis then applies only to
unmarked rows. A marked row can be prescribed its exact reverse in the original
system, and its partner restriction survives ordered sublists and vertex
copying. With the same high-degree branching and retained-mass guard, the
conditional frozen conclusion retains at least one hundredth of the original
benchmark mass within both original budgets. See [Exact reverse isolation](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L35) · [Mixed width splitting](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L260) · [Frozen regularization](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L309).

**Clipping with selected partner pairs.** Keep the marked rows intact and
clip direct-opposite components only in the other rows. The unmarked
component excess is the exact clipping loss, and the affected components
fit the original upper length cap even while the marked rows are kept.
If earlier deletions, this excess, and the high-degree branching count
on the result together cost at most one quarter of the original mass,
the conclusion retains at least one hundredth of that mass within both
budgets and all four original-average caps. See [Exact clipping loss and remaining width](OnlineReachabilityPreservers/HalfFiveHybridResidualClipping.lean#L45) · [Indexed guarantee](OnlineReachabilityPreservers/HalfFiveHybridResidualClipping.lean#L81) · [Distinct nonempty guarantee](OnlineReachabilityPreservers/HalfFiveHybridResidualClipping.lean#L117).

**Half-five with a single opposite partner per overlong component.**
The synchronization can be chosen per incidence, so a row can contain
several separate protected cohorts as well as short components with
branching. If each component wider than the original length cap has just
one opposite partner, its vertices belong to the matching component on
the other row. Marking only the overlong components gives compatible
synchronized cuts across the two rows. The same high-degree branching
and retained-mass guard then gives the frozen budgets, four caps, and
one-hundredth mass guarantee. See [Cohort width splitting](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L104) · [Marking the overlong components](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L415) · [Frozen regularization](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L446).

**Clipping unmarked components inside a mixed row.** Protected cohorts can
share an input row with unmarked components that need clipping. Compatibility
makes the mark constant on each direct-opposite component. The clipping
keeps marked incidences, charges precisely the excess in the unmarked
components, and leaves those components within the original upper length cap.
Adding the prior deletion loss and the recomputed high-degree branching
count to this excess gives the same quarter-mass cost test and the same
one-hundredth guarantee. See [Exact loss and residual width](OnlineReachabilityPreservers/HalfFiveHybridCohortClipping.lean#L38) · [Frozen regularization](OnlineReachabilityPreservers/HalfFiveHybridCohortClipping.lean#L135).

**Automatic marking of reciprocal components.** Any opposite comparison
that a compatible marking can protect belongs to a pair of components that
use only each other as opposite partners. Marking all such pairs is itself
compatible. Compute this marking on the retained rows, then apply the
quarter-mass test to the unmarked component excess and the high-degree
branching that remains. This leaves an explicit cost to be bounded for
components that fail reciprocity, including those whose only partner
has several partners. See [Compatibility of the automatic marking](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L561) · [Necessity of reciprocity](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L584) · [Frozen regularization without prescribed marks](OnlineReachabilityPreservers/HalfFiveHybridCohortClipping.lean#L154).

**Junction deletion in overlong opposite components.** An occurrence is
a junction when its row has two opposite partners at that vertex. Delete
only junctions whose original direct-opposite component exceeds the
original length cap. Every still-overlong component then has one
opposite partner, so synchronized splitting can keep the surviving
cohorts. Short components can retain branching. The exact deletion count
plus the high-degree branching count on the retained rows may be
charged to the same quarter-mass budget. See [Exact deletion count](OnlineReachabilityPreservers/HalfFiveWideJunctionCleaning.lean#L36) · [One partner in each remaining overlong component](OnlineReachabilityPreservers/HalfFiveWideJunctionCleaning.lean#L57) · [Indexed guarantee](OnlineReachabilityPreservers/HalfFiveWideJunctionCleaning.lean#L83) · [Distinct nonempty guarantee](OnlineReachabilityPreservers/HalfFiveWideJunctionCleaning.lean#L111).

**Shared deletions for overlong opposite components.** A fork consists of
two opposite comparisons through one vertex of the same row, using distinct
partner rows. A deletion cover may hit any of the at most seven incidences
of each fork in an original overlong component. This is exactly the
condition that those original components have no surviving junctions.
One deleted partner incidence may hit forks from several junctions. The
half-five cleaning guarantee uses the actual number of incidence deletions
plus the high-degree branching count on the retained rows. See [Cover characterization](OnlineReachabilityPreservers/HalfFiveWideForkCover.lean#L31) · [Single-partner components after deletion](OnlineReachabilityPreservers/HalfFiveWideForkCover.lean#L93) · [Indexed guarantee](OnlineReachabilityPreservers/HalfFiveWideForkCover.lean#L111) · [Distinct nonempty guarantee](OnlineReachabilityPreservers/HalfFiveWideForkCover.lean#L139).

**Local opposite graph obstruction.** Four ordered rows exclude half
bridges at every cutoff, and their opposite graph on the rows incident
with vertex zero is a four-clique. An induced selection of these rows
with at most one opposite neighbor per row therefore retains at most two
of the four incidences at that vertex. This refutes a uniform pointwise
two-thirds bound for that selection rule. See [Rows and all-cutoff exclusion](OnlineReachabilityPreservers/HalfFiveLocalOppositeCliqueAudit.lean#L72) · [Four-clique](OnlineReachabilityPreservers/HalfFiveLocalOppositeCliqueAudit.lean#L76) · [Pointwise retention limit](OnlineReachabilityPreservers/HalfFiveLocalOppositeCliqueAudit.lean#L82).

**Per-row forest repair.** For each row, join two of its labels when another
row orders them oppositely. If these graphs are acyclic after excluding
coherently marked incidences, select at least two thirds of the unmarked labels
and retain every marked incidence. The retained rows have at most one
opposite partner at each occurrence. For unmarked occurrences, two
distinct partners would require distinct witness labels by half-two
exclusion, contradicting the degree-one selection within that row. The
repair yields an original-average witness for simple half-five-free
rows meeting the original budget and mass assumptions. The witness
retains at least one two-hundred-fiftieth of the starting mass. See [Two-thirds forest selection](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L16) · [Marked-cohort repair](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L208) · [Indexed guarantee with marks](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L279) · [Unmarked specialization](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L301) · [Distinct nonempty guarantee with marks](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L317).

**Per-row forests after deletion.** Before the forest selection, one may
delete up to one tenth of the original incidences to make the residual
row graphs acyclic. The coherent marking can be computed on the retained
rows. The forest selection then keeps at least three fifths of the
original mass, sufficient for the same frozen half-five guarantee with
the original two budgets and all four caps. See [Supplied marking after deletion](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L338) · [Automatic reciprocal marking after deletion](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L383).

**Automatic marks and the forest test.** On fixed retained rows, the
reciprocal marking leaves a subgraph of the residual graph of every
compatible marking. Thus if any compatible marking leaves forests, the
automatic marking does too. The four-clique fixture at vertex zero also
has acyclic opposite graphs on its rows, where the forest selection
keeps at least eleven of its sixteen incidences. See [Residual graph inclusion](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L401) · [Equivalent forest tests](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L423) · [Forest repair of the four-clique fixture](OnlineReachabilityPreservers/HalfFiveLocalOppositeCliqueAudit.lean#L109).

**Rows with cyclic opposite graphs.** When the unmarked row graphs have
maximum degree two under compatible marks, order each component along a
spanning path. Choose two consecutive vertices out of each three and skip
the final vertex on a cycle, so the closing edge cannot join two selected
vertices. In a cycle of length at least three the
floor count meets the three-fifths target except at lengths four and
seven. For residual row graphs, a square would have four consecutive
opposite links and is forbidden already by half-four exclusion. If there
are no seven-cycles, the selection gives the indexed and distinct-nonempty
half-five caps at the original averages, retaining one two-hundred-fiftieth
of the starting mass. See [Degree-two selection](OnlineReachabilityPreservers/DegreeTwoDissociation.lean#L195) · [Four-cycle exclusion](OnlineReachabilityPreservers/HalfFiveDegreeTwoRowOppositeCleaning.lean#L118) · [Indexed frozen caps](OnlineReachabilityPreservers/HalfFiveDegreeTwoRowOppositeCleaning.lean#L132) · [Literal frozen caps](OnlineReachabilityPreservers/HalfFiveDegreeTwoRowOppositeCleaning.lean#L157).

**Seven-cycle obstruction to per-row selection.** The ascending row on
seven vertices, the six descending adjacent pairs, and the descending
last-to-first pair in the specified arrival order exclude half bridges
through size five. All their per-row opposite graphs have maximum degree
two. Reciprocal marking leaves a seven-cycle on the ascending row, and
any induced degree-one choice within that row retains at most four labels,
below the three-fifths target. See [Half-five exclusion](OnlineReachabilityPreservers/HalfFiveSevenCycleRowAudit.lean#L39) · [Row degree bound](OnlineReachabilityPreservers/HalfFiveSevenCycleRowAudit.lean#L87) · [Residual seven-cycle](OnlineReachabilityPreservers/HalfFiveSevenCycleRowAudit.lean#L92) · [Four-label limit](OnlineReachabilityPreservers/HalfFiveSevenCycleRowAudit.lean#L101).

**Phase masks for residual row graphs.** On a path, a vertex is selected
in two of the three residue phases and a consecutive pair in one.
Rotations of a degree-one cycle template preserve the degree-one
property and select each edge in at most one third of the phases.
The five-label template on seven positions can have just one pivot with
two selected neighbors, and selects each edge in exactly three of the
seven phases. Under half-two exclusion and compatible marks, a residual
edge has a unique opposite witness row where both endpoints are also
unmarked. In the full phase product, fixing the pivot phase still allows
the partner coordinate to range uniformly, which bounds the share of
assignments in which the partner edge survives. These
lemmas provide the phase counts and edge correspondence for correcting
seven-cycle pivots. See [Path phase edge count](OnlineReachabilityPreservers/CyclicPhaseSelection.lean#L154) · [Cycle edge bound](OnlineReachabilityPreservers/CyclicPhaseSelection.lean#L60) · [Seven-cycle pivot](OnlineReachabilityPreservers/CyclicPhaseSelection.lean#L207) · [Seven-cycle edge count](OnlineReachabilityPreservers/CyclicPhaseSelection.lean#L196) · [Unique opposite edge](OnlineReachabilityPreservers/HalfFiveResidualOppositeEdges.lean#L31) · [Independent phase bound](OnlineReachabilityPreservers/FiniteCoordinateAveraging.lean#L73).

**Averaging across components.** A component with two labels can pay the
one-unit scaled deficit of a charged seven-cycle because it has four
units of scaled surplus. An injection of charged components into
two-label components suffices to absorb the deficits. Summing the
finite phase counts then certifies an assignment retaining at least
three fifths of the total mass. This accounting assumes the stated
local budgets. [Component mass accounting](OnlineReachabilityPreservers/FiniteCoordinateAveraging.lean#L157).

Finite degree-two components now have exact path or cycle coordinates. The bijection
identifies the full component support and preserves adjacency. A cycle model
also provides a cycle witness of its exact size. The ordinary cyclic mask
keeps floor(2s/3) vertices on a cycle of size s, has induced degree at most
one, and keeps any given edge in at most a third of its rotations. The
three path residue masks also have induced degree at most one. [Component coordinates](OnlineReachabilityPreservers/DegreeTwoComponentModel.lean#L173) · [Cycle mask size](OnlineReachabilityPreservers/DegreeTwoComponentModel.lean#L184) · [Cycle mask degree](OnlineReachabilityPreservers/DegreeTwoComponentModel.lean#L199) · [Cycle rotation edge bound](OnlineReachabilityPreservers/DegreeTwoComponentModel.lean#L232) · [Path mask degree](OnlineReachabilityPreservers/DegreeTwoComponentModel.lean#L219).

A component’s local phase scores lift to the product of all choices. If a
seven-cycle uses the five-label mask and erases its pivot when its
designated reciprocal edge for that phase is selected in a different
component, it suffices that each such edge survives at most three sevenths
of its component’s phases. The
resulting mean retention is at least three fifths. For the other case,
charged components choosing a reciprocal edge into a two-vertex component
have distinct targets, since that component has only one edge. [Lifting local scores](OnlineReachabilityPreservers/CoupledComponentPhaseBudgets.lean#L16) · [Seven-cycle repair budget](OnlineReachabilityPreservers/CoupledComponentPhaseBudgets.lean#L45) · [Distinct charge targets](OnlineReachabilityPreservers/CoupledComponentPhaseBudgets.lean#L113).

The coupled selection theorem combines the phase and charge bounds. It
chooses one assignment, erases a pivot when its designated reciprocal edge
is present in the initial masks, and keeps at least three fifths of the
vertices. A retained vertex can have at most one retained incident edge
whose reciprocal edge also survives. The theorem assumes the supplied local masks, pivot data,
and reciprocal involution. [Phase data](OnlineReachabilityPreservers/CoupledComponentSelection.lean#L22) · [Coupled selection](OnlineReachabilityPreservers/CoupledComponentSelection.lean#L255).

In coordinates, keep paths of one or two vertices in full and use the
three residue phases for longer paths. Ordinary cycles of length other
than four use rotations of the degree-one mask, with the single deficit
at length seven. An uncharged
seven-cycle uses the five-label rotations and the designated port from the
pivot to its next vertex. If both neighbors of the pivot survive, one
has to be that next vertex. [Path phase plan](OnlineReachabilityPreservers/DegreeTwoLocalPhaseTemplates.lean#L49) · [Ordinary cycle phase plan](OnlineReachabilityPreservers/DegreeTwoLocalPhaseTemplates.lean#L104) · [Five-label cycle phase plan](OnlineReachabilityPreservers/DegreeTwoLocalPhaseTemplates.lean#L166).

The coordinate plans now yield a simultaneous selection for any finite
square-free graph of maximum degree two whose oriented edges have an
involutive reciprocal pairing in different components that commutes
with orientation reversal. At least three fifths of all vertices survive,
and at most one incident edge at each retained vertex has both its
endpoints and both reciprocal endpoints retained. [Transport of masks and ports](OnlineReachabilityPreservers/DegreeTwoComponentPhaseTransport.lean#L142) · [Constructed phase data](OnlineReachabilityPreservers/DegreeTwoComponentPhaseTransport.lean#L212) · [Degree-two reciprocal selection](OnlineReachabilityPreservers/DegreeTwoComponentPhaseTransport.lean#L252).

The residual incidence graph has one vertex for each occupied unmarked
row-label pair. Components stay within their rows and inherit their degree
bound. With maximum degree two, a half-four-free system with compatible
marks has no four-cycles in this graph.
Half-two exclusion pairs each oriented edge with the same oriented endpoints
on its unique opposite row. The pairing is involutive and commutes with
reversal. Thus the joint selection applies to these actual row incidences,
including when residual seven-cycles occur. [Four-cycle exclusion](OnlineReachabilityPreservers/HalfFiveReciprocalIncidenceGraph.lean#L117) · [Reciprocal involution](OnlineReachabilityPreservers/HalfFiveReciprocalIncidenceGraph.lean#L182) · [Selection on row incidences](OnlineReachabilityPreservers/HalfFiveReciprocalIncidenceGraph.lean#L239).

**Degree-two residual rows including seven-cycles.** The joint
selection on simple half-four-free rows with compatible marks keeps every
marked incidence and at least three fifths of the original incidence mass. If an opposite comparison
survives on both rows, its four eligible occurrences were selected, or
it is already handled by a compatible mark. The resulting sublists
have at most one opposite partner per occurrence. Under the half-five
hypothesis and the original mass assumptions, this gives all four
frozen caps at the original vertex and path budgets and retains at
least one two-hundred-fiftieth of the original mass. The maximum
degree two condition on the residual row graphs is required. [Three-fifths sublists](OnlineReachabilityPreservers/HalfFiveReciprocalDegreeTwoCleaning.lean#L229) · [Indexed frozen caps](OnlineReachabilityPreservers/HalfFiveReciprocalDegreeTwoCleaning.lean#L277) · [Distinct nonempty frozen caps](OnlineReachabilityPreservers/HalfFiveReciprocalDegreeTwoCleaning.lean#L297).

The reciprocal selection now also accepts variable credits per component.
The probability bound is needed at the reciprocal edge of each designated
pivot port. Distinct charged components use disjoint edges of a fixed
degree-one mask, so its retained vertex count is at least twice the number
of charges it receives. A fixed mask that keeps two thirds of its component
has sufficient surplus to cover one unit per such charge. [Variable component credits](OnlineReachabilityPreservers/FiniteCoordinateAveraging.lean#L124) · [Reciprocal selection with credits](OnlineReachabilityPreservers/CoupledComponentSelection.lean#L237) · [Distinct edge slots](OnlineReachabilityPreservers/CoupledComponentPhaseBudgets.lean#L214) · [Fixed mask surplus](OnlineReachabilityPreservers/CoupledComponentPhaseBudgets.lean#L230).

**Mixed residual components.** Components are treated separately within
each row. A forest component can have arbitrary degree and supply a fixed
degree-one mask retaining at least two thirds of its labels. Other components may
have degree at most two, including seven-cycles. A seven-cycle whose
reciprocal edge lies in a fixed mask can use the surplus of that mask,
with different charges taking disjoint selected edges. The joint selection
keeps at least three fifths of the original incidence mass and all marked
incidences in the intermediate sublists. On simple half-five-free input
with compatible marks and the original mass assumptions, the indexed and distinct nonempty witnesses
satisfy the original budgets and all four caps, with at least one
two-hundred-fiftieth of the original mass. [Component-local coordinates](OnlineReachabilityPreservers/DegreeTwoComponentModel.lean#L90) · [Cycle-local square exclusion](OnlineReachabilityPreservers/HalfFiveReciprocalIncidenceGraph.lean#L73) · [Mixed graph selection](OnlineReachabilityPreservers/MixedComponentPhaseSelection.lean#L531) · [Indexed mixed component caps](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L174) · [Distinct nonempty mixed component caps](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L193).

A component of arbitrary degree can use a fixed mask whenever it admits
an induced degree-one selection retaining at least two thirds of its
vertices. This includes cyclic components with such a certificate.
Only the remaining components require maximum degree two. The same
original-average caps and mass retention follow under the stated
half-five, marking, and input hypotheses. [Fixed mask selection](OnlineReachabilityPreservers/MixedComponentPhaseSelection.lean#L513) · [Indexed fixed mask caps](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L228) · [Distinct nonempty fixed mask caps](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L247).

In a residual row graph, an edge that fails the consecutive common-label
test belongs to a triangle. An intermediate shared label is also unmarked
by the compatibility condition, and it gives both other sides of the
triangle on the same row. Thus on triangle-free residual rows every edge
is a consecutive opposite link. Half-five exclusion then rules out cycles
of length at most five in these rows without a degree bound. [Link or residual triangle](OnlineReachabilityPreservers/HalfFiveResidualTriangles.lean#L15) · [Short-cycle exclusion](OnlineReachabilityPreservers/HalfFiveResidualTriangles.lean#L51).

A fixed degree-one selection can pay for an opposite-edge charge only
at a selected edge, so selected vertices with no selected neighbor do
not need to reserve credit. If the component has \(s\) vertices, the
selection keeps \(m\) of them, and \(a\) of those have a selected
neighbor, the fixed selection suffices when \(6s+a\le10m\). The
half-five bounds also apply when each residual component has such a mask
or maximum degree two. [Occupied endpoint bound](OnlineReachabilityPreservers/CoupledComponentPhaseBudgets.lean#L159) · [Indexed half-five bounds](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L282) · [Distinct nonempty half-five bounds](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L301).

A cycle with one or more leaves at a single attachment vertex has a
fixed degree-one mask that funds all its retained edges. Use blocks of
three on the cycle, followed by an alternating block of size zero, two
or four. The attachment vertex is omitted, so every leaf is retained
as an isolated vertex in the selection. The theorem transports this mask and its
budget to any residual component with the stated coordinates. [Budget on cycle coordinates](OnlineReachabilityPreservers/CycleWithLeavesBudget.lean#L46) · [Transport to component](OnlineReachabilityPreservers/CycleWithLeavesBudget.lean#L220).

A component can also use a finite family of degree-one masks retaining
three fifths on average and keeping each edge in at most three sevenths
of the phases. Such components participate in the reciprocal repair
alongside fixed masks and degree-two components. One concrete case is a
seven-cycle with a three-vertex pendant path. Its seven phases each
retain six of the ten vertices. [Safe phases on the pendant path](OnlineReachabilityPreservers/SevenCycleThreePathPhases.lean#L67) · [Indexed bounds with local masks](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L336) · [Distinct nonempty bounds with local masks](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L355).

**Seven-cycle with a leaf.** The nine-row example is half-five-free. Its long residual row is a seven-cycle
with a leaf, has maximum degree three, and an induced degree-one subset
can keep at most five of its eight vertices. It therefore fails the
two-thirds-or-degree-two criterion. The budgeted criterion applies to
the actual unmarked system. [Half-five exclusion](OnlineReachabilityPreservers/HalfFiveSevenCycleLeafAudit.lean#L36) · [Earlier criterion fails](OnlineReachabilityPreservers/HalfFiveSevenCycleLeafAudit.lean#L245) · [Budgeted criterion holds](OnlineReachabilityPreservers/HalfFiveSevenCycleLeafAudit.lean#L226).

An edge can be subdivided by three vertices when at least one of its
endpoints is retained in every phase and each of the three nonempty
endpoint patterns occurs in at most three sevenths of the phases. Add
exactly two of the new vertices in each phase. The resulting masks still
have induced maximum degree one, retain the three-fifths bound on average,
and keep each edge in at most three sevenths of the phases. The four new
edges inherit the same pattern bounds, so the subdivision can repeat. [Degree-one masks](OnlineReachabilityPreservers/ThreeVertexSubdivisionPhases.lean#L77) · [Repeatable endpoint counts](OnlineReachabilityPreservers/ThreeVertexSubdivisionPhases.lean#L261) · [Edge-frequency bound](OnlineReachabilityPreservers/ThreeVertexSubdivisionPhases.lean#L280) · [Average mass](OnlineReachabilityPreservers/ThreeVertexSubdivisionPhases.lean#L338).

### Reversing selected rows outside short cycles

A simple row family with full exclusion through cutoff `k` retains that
exclusion after adding reverse copies of selected rows whose incidence
vertices lie on no cycle of length at most `2k`. Short cycles elsewhere in
the incidence graph are allowed. A bridge using a reverse copy
would have every row projecting to the same original row. Its two possible
orientations have opposite comparisons, and a larger bridge needs more than
two distinct rows. A bridge using only forward copies would already occur in
the original family.

[Cycle condition](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1201) · [Bridge owners](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1343) · [Selected reverse copies](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L259).

### Selective reversal at exact half-bridge maxima

Selective reversal also preserves half exclusion through the same cutoff
when the forward copies retain their relative arrival order. A reverse
copy of a row outside the short incidence cycles may therefore take the
arrival slot of any other row. The exact vertex and row budgets stay
fixed. When the reverse row is longer than the removed row, this exchange
increases total incidence mass. The distinct nonempty version uses
half-two exclusion to certify that the longer reverse row is distinct.

It follows that every row outside incidence cycles of length at most `2k`
has minimum row length at an indexed half-free maximum through cutoff `k`.
The same holds at a distinct nonempty maximum when `k ≥ 2`. In that case,
every longer-than-average row lies on an incidence cycle of length at
most `2k`.

[Half-bridge preservation with arrival order](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L271) · [Indexed maximum](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L352) · [Distinct nonempty maximum](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L374) · [Cycles through longer-than-average rows](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L438).

### Missing incidences at bridge-free maxima

A bridge of size \(s\) has a simple cycle of length \(2s\) in the incidence
graph, with both edges of each bridge comparison. If appending a missing
vertex to a row creates a bridge, its incidence cycle uses the new edge.
The rest of the cycle gives a walk from the row to the vertex in the
original incidence graph.

At an indexed maximum with either form of bridge exclusion through
cutoff \(k\), every missing row–vertex incidence therefore has an
original connecting walk of length at most \(2k-1\). Otherwise the
append would increase mass by one within the same two budgets. The
distinct nonempty maximum has the same property at \(k\ge 2\).
A duplicate of the enlarged row would give a parallel comparison,
excluded already at size two.

[Bridge cycle](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L124) · [Preservation under an append](OnlineReachabilityPreservers/ShortIncidenceSaturation.lean#L105) · [Indexed maximum](OnlineReachabilityPreservers/ShortIncidenceSaturation.lean#L157) · [Distinct nonempty maximum](OnlineReachabilityPreservers/ShortIncidenceSaturation.lean#L199).

### Feasible positions for a missing vertex

For an admissible family, when a single row gains comparisons while
retaining its prior order, check each added comparison individually. A bridge uses any row at most
once, so a violation uses at most one added comparison. This applies
both to full exclusion and to half exclusion in the original arrival order.

For simple rows, insert a missing vertex \(x\) at position \(t\). If
\(x\to u\) would enable a forbidden bridge, then \(t\) must exceed the
original rank of \(u\). If \(v\to x\) would enable a forbidden bridge, then \(t\) must be
at most the original rank of \(v\). These bounds characterize all legal
positions. A legal position exists exactly when every required predecessor
precedes every required successor.

At an exact maximum, a legal insertion would increase mass by one within
the same budgets. Every missing incidence therefore has two forbidden
comparisons \(x\to u\) and \(v\to x\) with the rank of \(v\) at most the rank
of \(u\). The distinct nonempty form takes cutoff at least two.

[One-row comparison test](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L103) · [Position bounds](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L202) · [Existence criterion](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L231) · [Indexed maximum](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L277) · [Distinct nonempty maximum](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L320).

### Replacing an entire row

In an admissible family, replace any one row while keeping the other rows
in their original positions. The resulting family is admissible exactly
when each comparison in the replacement row is individually permitted.
A violating bridge can use the replaced row only once. If its comparison
were an old comparison, the entire bridge would already occur in the
original family.

At an exact maximum, every row is therefore a longest simple sequence
whose forward comparisons are individually permitted at that row. The
distinct nonempty version uses cutoff at least two. In that case, a longer
admissible replacement is nonempty and cannot duplicate an unchanged row.

[Replacement criterion](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L34) · [Indexed maximum](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L352) · [Distinct nonempty maximum](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L364).

### Counting forbidden comparisons on an ordered subset

Take any ordered list of \(m\) distinct labels. Join two ranks when the
forward comparison between their labels is permitted in the selected row.
Every clique yields a simple replacement that preserves bridge exclusion.
At an exact maximum, the clique number is at most the current row length \(\ell\).
This applies in both bridge modes, including distinct nonempty maxima
at cutoff at least two.

If \(B\) is the number of forbidden forward comparisons on the chosen
subset, Turán's theorem gives \(\binom m2\le B+t(m,\ell)\), where
\(t(m,\ell)\) is the Turán number. For positive \(\ell\) it also gives
\(m^2\le \ell m+2\ell B\). The chosen order may reverse the order of
labels on a different row.

[Indexed maximum clique bound](OnlineReachabilityPreservers/IncidenceForbiddenComparisonDensity.lean#L71) · [Distinct nonempty maximum clique bound](OnlineReachabilityPreservers/IncidenceForbiddenComparisonDensity.lean#L82) · [Forbidden pair membership](OnlineReachabilityPreservers/IncidenceForbiddenComparisonDensity.lean#L102) · [Exact Turán bound](OnlineReachabilityPreservers/IncidenceForbiddenComparisonDensity.lean#L116) · [Quadratic bound](OnlineReachabilityPreservers/IncidenceForbiddenComparisonDensity.lean#L138).

### Short connections through other rows

In an admissible family, suppose adding a comparison between two distinct
labels at row \(i\) would create a forbidden bridge through cutoff \(k\).
Replace row \(i\) by the two labels in the proposed order. The violating
bridge uses that row and its two incident edges in the incidence cycle.
Removing the row and those edges leaves a walk of length at most \(2k-2\)
between the labels, using only the original other rows.

Consequently, on an ordered subset of \(m\) labels, the set of forbidden
forward pairs lies among the pairs connected by these short walks. The
Turán lower bound for forbidden pairs therefore bounds these connected
pairs from below at indexed maxima and, for cutoff at least two, at
distinct nonempty maxima. Both bridge modes are covered.

[Walk through other rows](OnlineReachabilityPreservers/IncidenceForbiddenComparisonWalks.lean#L56) · [Inclusion of forbidden pairs](OnlineReachabilityPreservers/IncidenceForbiddenComparisonWalks.lean#L146) · [Count of short connections](OnlineReachabilityPreservers/IncidenceForbiddenComparisonWalks.lean#L173).

### Insertion obstructions after trimming a longer row

Among exact maxima, choose a family minimizing the sum of squared row
lengths. Suppose one row is at least two labels longer than another.
Delete one label from the longer row. Every missing label of the shorter
row still has two conflicting insertion bounds in the trimmed family.
Otherwise a legal insertion there would restore the original total mass
and reduce the sum of squares.

The argument applies in both bridge modes. The distinct nonempty version
uses cutoff at least two. The two changed rows are long enough that a
duplicate would give a parallel comparison of size two, and the proof
checks both budgets through the fixed vertex and row sets.

[Indexed minimum-square maximum](OnlineReachabilityPreservers/IncidenceBalancedMaximumObstructions.lean#L53) · [Distinct nonempty minimum-square maximum](OnlineReachabilityPreservers/IncidenceBalancedMaximumObstructions.lean#L65) · [Indexed obstruction after trimming](OnlineReachabilityPreservers/IncidenceBalancedMaximumObstructions.lean#L181) · [Distinct nonempty obstruction after trimming](OnlineReachabilityPreservers/IncidenceBalancedMaximumObstructions.lean#L197).

### Short cycles through incidences of longer rows

At a maximum minimizing squared row lengths, take a row at least two
labels longer than another and remove one incidence of the longer row.
The shorter row still reaches any missing label by an incidence walk of
length at most \(2k-1\). For a label already in the shorter row, its
original incidence gives a walk of length one. Thus these routes can
avoid any specified incidence of the longer row.

For each incidence of the longer row, route between its endpoints by
using another label of that row and the two short walks through the
shorter row. This supplies an original incidence cycle containing the
specified edge, of length at most \(4k\). If a short incidence trail
already uses that edge to reach a missing label from the shorter row,
the bound improves to \(4k-2\) in the indexed case. The indexed
all-incidences result uses positive cutoff and the distinct nonempty
result uses cutoff at least two.

[Indexed walk after trimming](OnlineReachabilityPreservers/IncidenceBalancedMaximumRouteCycles.lean#L25) · [Distinct nonempty walk after trimming](OnlineReachabilityPreservers/IncidenceBalancedMaximumRouteCycles.lean#L52) · [Cycle using an incidence on a short trail](OnlineReachabilityPreservers/IncidenceBalancedMaximumRouteCycles.lean#L191) · [All long-row incidences, indexed](OnlineReachabilityPreservers/IncidenceBalancedMaximumRouteCycles.lean#L267) · [All long-row incidences, distinct nonempty](OnlineReachabilityPreservers/IncidenceBalancedMaximumRouteCycles.lean#L281).

### Degree balancing at a fixed row-length profile

Every admissible row-length profile has a representative minimizing the
sum of squared label degrees. Starting at a maximum and keeping every row
length preserves the maximum mass, including the choice of a
minimum-square row-length profile. In a degree minimizer, replacing a
label on one row by a missing label of degree at least two lower would
reduce the degree square sum. Every insertion position after the deletion
must therefore violate admissibility, subject to the stated row-length
and cutoff conditions for distinct nonempty families.

Each blocked replacement gives a short walk from the row to the missing
label that avoids the erased incidence. For two labels whose degrees
differ by at least two, take two rows containing the higher-degree label
and missing the lower-degree one. The walks show that at least one of
their incidences at the higher-degree label lies on a cycle of length at
most \(4k\). For distinct nonempty rows this step uses two rows of length
at least two and cutoff at least two.

After removing all incidences on cycles of length at most \(4k\) in the
original incidence graph, the degree of any label is at most one more
than the original degree of any comparison label. For a degree gap of
at least two, rows already containing the comparison label count toward
its degree. In the distinct nonempty case a singleton at the
higher-degree label can also be charged to the singleton at the
comparison label, which optimality forces to exist. At most one
uncharged incidence remains in this case. A retained-mass bound for
this removal is still open.

[Indexed minimizing representative](OnlineReachabilityPreservers/IncidenceDegreeBalanceObstructions.lean#L156) · [Distinct nonempty minimizing representative](OnlineReachabilityPreservers/IncidenceDegreeBalanceObstructions.lean#L166) · [Indexed two-incidence cycle guarantee](OnlineReachabilityPreservers/IncidenceDegreeBalanceObstructions.lean#L304) · [Distinct nonempty two-incidence cycle guarantee](OnlineReachabilityPreservers/IncidenceDegreeBalanceObstructions.lean#L324) · [Indexed residual degree bound](OnlineReachabilityPreservers/IncidenceDegreeBalanceObstructions.lean#L438) · [Distinct nonempty residual degree bound](OnlineReachabilityPreservers/IncidenceDegreeBalanceObstructions.lean#L464).

### Cleaning away short cycles at overloaded endpoints

Select an exact maximum that minimizes the sum of squared row lengths.
Keep its row lengths and choose the representative minimizing the sum of
squared label degrees. Remove an incidence if it lies on an original
cycle of length at most \(4k\) and either endpoint originally exceeds its
cap of four times its original average.

Every row above that cap has all its incidences in such short cycles,
by comparison with a row at or below the original average. At a
label above its cap, the degree bound on incidences outside short cycles
controls the remaining degree, by comparison with a label at or below
the original floor average. The kept rows are sublists of the original
rows, so admissibility is preserved. The indexed result requires positive
cutoff and the distinct nonempty maximum uses cutoff at least two.

If the deletion loses at most one quarter of the original incidences,
peeling at the starting averages fits both budgets and all four caps
and retains at least one quarter of the original mass. The output can
be taken distinct and nonempty at cutoff at least two when the original
average row length exceeds four.

The lost mass is at most the mass in overlong rows plus the cyclic
incidences at labels of above-cap degree. At the selected indexed
maximum, either one of these two masses exceeds an eighth of the original
mass or a frozen-cap cleaning witness exists. The two overload cases
still require an unrestricted argument.

[Indexed maximum](OnlineReachabilityPreservers/IncidenceExtremalCycleCleaning.lean#L103) · [Distinct nonempty maximum](OnlineReachabilityPreservers/IncidenceExtremalCycleCleaning.lean#L134) · [Indexed frozen caps](OnlineReachabilityPreservers/IncidenceExtremalCycleCleaning.lean#L175) · [Distinct nonempty frozen caps](OnlineReachabilityPreservers/IncidenceExtremalCycleCleaning.lean#L209) · [Overload mass bound](OnlineReachabilityPreservers/IncidenceExtremalCycleCleaning.lean#L248) · [Overload or cleaning at a maximum](OnlineReachabilityPreservers/IncidenceExtremalCycleCleaning.lean#L301).

### Directed detours for conflicting insertion bounds

A blocked comparison in an admissible family has a certificate that
records whether it supplies the river or one of the arcs of the bridge.
If conflicting bounds on inserting \(x\) prescribe opposite placements
with endpoints \(v\) before \(u\) in the old row, their river certificates
give directed detours \(v\) to \(x\) and \(x\) to \(u\) on other rows.

When the detours' total number of arcs plus one fits the cutoff, they
must share a supporting row in full mode. With disjoint supporting
rows, taking the first intersection along the first detour and keeping
the rest of the second gives an original bridge. If the first detour
already visits \(u\), its prefix to \(u\) can be used instead.
In half mode this prefix leaves an exception when its final arc is
later than the original row. The visit cannot be the first or final
step of the first detour, so the exception can arise only from cutoff
five onward under the combined length bound.

The checked cutoff-five example has two river certificates on disjoint
supporting rows. The first passes through \(u\) on a later row before
continuing to \(x\). Both certificates block the corresponding
placements, and the original family is half-free at every cutoff.
The general blocked-insertion result also records the arc-certificate,
equal-endpoint and excessive combined length cases.

[Certificate roles](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L43) · [Detour splicing](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L248) · [Blocked insertion](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L321) · [Cutoff-five exception](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L419).

### The order on a shared detour row

At a first shared supporting row, if the first detour has not met any
label of the second through the departure label of its common arc,
the row must put the second detour's arrival label before the first
detour's departure label whenever the shortcut would fit the cutoff.
The shortcut uses the first detour's prefix before the common arc,
one arc on the common row, the second detour's suffix after its common
arc, and the original river. In half mode the second detour's final
arc must precede the original river. The shortcut preserves that
chronological condition.

A visit to the upper endpoint along the first detour also gives a
forbidden comparison from that endpoint to the missing label. The
suffix of the first detour witnesses it while keeping the same final
arc. Together with the other forbidden comparison this gives a
conflict with equal endpoints. When choosing a conflicting pair, this
allows the late-terminal alternative to be replaced by equality.

For a fixed strict pair with two river certificates, suppose the
combined number of detour arcs plus one fits the cutoff and the upper
endpoint has no forbidden reverse comparison. The backward ordering
holds without a label-disjointness assumption. The first vertex contact
cannot occur before or at the departure label of the first shared arc.
Otherwise splicing at that contact would give a prohibited bridge.
These statements constrain short river certificates. The arc and
overlong detour cases still need separate analysis.

[Shortcut on the first common row](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L483) · [Conflicting bounds with disjoint detour labels](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L566) · [Choosing a conflict pair](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L614) · [Backward row without label disjointness](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L696).

### Short directed cycles from conflicting river detours

Take two river detours for strict conflicting bounds in a row. The old
row orders the lower endpoint before the upper endpoint. When the sum
of the two detour lengths plus one fits the cutoff, there is a directed
closed walk of length at most \(k-2\) on their original labels and
supporting rows. If the first detour visits the upper endpoint, its
suffix and the second detour close the walk. Otherwise the earliest
shared row gives the backward comparison that closes it. In half mode
the second detour's final arc must precede the original river.

A shortest nonempty closed comparison walk within prescribed label and
row supports has distinct labels apart from its closing endpoint and
distinct supporting rows. An interior repeated label gives a shorter
closed subwalk. If two steps use the same row, its local order gives a
shortcut around one of the two complementary portions of the walk.
This yields a directed cycle using only labels and rows of the two
detours, with no supporting row equal to the row being edited.

Through cutoff five the cycle is either a pair of opposite comparisons
on different rows or a directed row triangle. The latter has the same
type as the triangles used in existing repair results. This conclusion
covers strict conflicts with two river certificates whose lengths fit
the combined bound.

[Closed walk within the detours](OnlineReachabilityPreservers/IncidenceDirectedReturnCycles.lean#L167) · [Shortest cycle with supported labels and rows](OnlineReachabilityPreservers/IncidenceDirectedReturnCycles.lean#L329) · [Short cycle from conflicting rivers](OnlineReachabilityPreservers/IncidenceDirectedReturnCycles.lean#L399) · [Opposite pair or directed triangle](OnlineReachabilityPreservers/IncidenceDirectedReturnCycles.lean#L445).

### Consecutive splitting without short directed cycles

A bridge of size at most the cutoff on convex disjoint row pieces
either projects to an old bridge or gives a directed comparison
cycle of no greater size. The cycle uses only labels and parent rows
belonging to the proposed bridge. A comparison on those parent rows
that runs backward between two labels of the proposed arc chain closes
a directed walk there. If all comparisons on those rows between those
labels run forward, the chain positions give a common order
for this witness. Convexity keeps all arc parents distinct from the
river parent, and shortening preserves the final arc's parent.

If the original comparisons have no directed cycle through the
cutoff, convex disjoint pieces in parent arrival order preserve
admissibility. This applies to the consecutive blocks at a fixed
row width. Projecting the strict comparisons in vertex copies also
preserves the absence of short directed cycles and forbids a short
return between copies of a label. The vertex split therefore
preserves both bridge modes under this same hypothesis.

Splitting vertices and then rows at the original upper caps, followed
by frozen peeling, fits the original budgets and all four caps and
retains at least one sixteenth of the original incidence mass. The
indexed statement assumes positive budgets and mass at least each
budget. The distinct nonempty version uses cutoff at least two and
the established transfer from indexed cleaning, which constructs a
separate witness when the starting mean row length is at most four.

[Bridge or original cycle](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L18) · [Safe consecutive row split](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L326) · [Projection of directed cycles](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L337) · [Indexed frozen cleaning](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L419) · [Distinct nonempty frozen cleaning](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L451).

### Splitting with a cycle bound two below the cutoff

The old exclusion of parallel comparisons improves the obstruction
bound by two. Two projected arcs on the same parent row either admit
a forward shortcut between their first and last endpoints or supply
a shorter cycle using the interval between the arcs. The first and
last projected arcs cannot have the same parent under the short
cycle hypothesis. The forward shortcut on that parent would give
an old parallel comparison between the river endpoints. If an
interior arc and the river have the same parent, the
disjoint convex pieces also give a shorter cycle or contradict their
disjointness.

It follows that the two splitting operations preserve admissibility
when all directed cycles through size \(k-2\) are excluded in the
original comparisons. At cutoff five it suffices to exclude opposite
comparison pairs and directed row triangles. Cycles of greater
length are permitted by this criterion.

The indexed and distinct nonempty frozen cleaning results keep
the original budgets and all four caps and retain at least one
sixteenth of the mass in this regime. The version after an earlier
incidence deletion applies in either mode when the surviving rows
satisfy the same directed-cycle condition. If the surviving mass is \(K\) and the original mass is \(M\), the bound
\(8(r+2)M \le 9rK\) suffices for retention \(M/r\), while every cap is
still measured against \(M\).

[Cycle bound two below the proposed bridge](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L91) · [Safe convex split through the shorter cycle cutoff](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L250) · [Original caps after an earlier loss](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L370) · [Indexed frozen witness](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L404) · [Distinct nonempty frozen witness](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L432) · [Opposite pairs and directed triangles](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L466).

### Splitting through cutoff five with opposite comparisons across pieces excluded

The row-split condition excludes an opposite pair when one comparison
joins labels in two pieces of its row and the reverse comparison lies
within an actual piece of another row. For rows indexed by arrival, excluding
this configuration is equivalent to the existing conflict graph having
no edges. Opposite pairs with both comparisons internal to pieces are
permitted, as are directed triangles. The proof covers arbitrary
disjoint ordered sublists as well as consecutive width blocks.

The projection uses the existing size-five split proof. Any bridge on
the pieces would project to a bridge with the same length and labels and
with each arc and river assigned to its parent row. The original exclusion
of parallel comparisons and the crossed-comparison condition ensure that
these parent rows are distinct. Keeping pieces in parent arrival order
preserves the required final-arc chronology in half mode. An incidence
deletion covering the edges of the crossed-comparison graph suffices for
this projection in both bridge modes through cutoff five.

For frozen cleaning, the criterion concerns the actual width blocks after
vertex splitting. In half mode the vertex split separately needs the
absence of a return of length at most \(k-3\) between distinct copies of the
same label. Full exclusion is preserved by vertex splitting. With surviving mass \(K\) and original mass
\(M\), the original budgets and all four caps are attained with mass
at least \(M/r\) under \(8(r+2)M \le 9rK\). The earlier indexed and distinct nonempty
results follow from excluding all opposite comparisons, with retention
\(M/16\) at the original mass. The unrestricted original-average result
still requires control of the mass lost in meeting the split conditions.

[Exact conflict graph](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L21) · [Projection preserving every row and label](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L45) · [Cut-conflict deletion](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L98) · [Consecutive width blocks](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L134) · [Cleaning with the copied-piece condition](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L296) · [Opposite-free cleaning after an earlier loss](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L224) · [Indexed opposite-free cleaning](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L261) · [Distinct nonempty opposite-free cleaning](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L275)

### Repairing short crossed comparisons at the original width

After the vertex split, take consecutive row blocks of width
\(L=\lfloor4M/p\rfloor\). For every opposite pair in which one
comparison crosses a cut and its reverse stays inside one block,
assume the ranks of the crossed endpoints differ by at most \(s\).
Its later endpoint lies among the first \(s\) positions of its block.
The existing boundary mask deletes those positions from every
noninitial block. This removes every crossed conflict and preserves
the input bridge exclusion through cutoff five, including the
required arrival order in half mode.

Charge each deletion to its row, its preceding cut, and its offset
from the cut. Thus a row of length \(a\) contributes at most
\(s\lfloor a/L\rfloor\) deletions. When \(16s\le L\), at most \(M/16\)
incidences are deleted. With the short-return condition on the
vertex split in half mode, the surviving rows can be fitted to both
original budgets. The resulting witness has all four original-average
caps and mass at least \(M/37\). The span condition is a sufficient
hypothesis for this repair. The unrestricted cleaning proof still
requires a bound or a different repair for long crossed comparisons.

[Boundary deletion](OnlineReachabilityPreservers/FullReturnBoundaryCover.lean#L14) · [Preservation through cutoff five](OnlineReachabilityPreservers/HalfFiveRightRankBands.lean#L22) · [Per-row deletion bound](OnlineReachabilityPreservers/FullReturnBoundaryCover.lean#L30) · [Scaled deletion budget](OnlineReachabilityPreservers/FullReturnBoundaryCover.lean#L132) · [Cleaning at the original averages](OnlineReachabilityPreservers/HalfFiveRightRankBands.lean#L72) · [Fitting retained sublists to the original budgets](OnlineReachabilityPreservers/LocalFrozenCleaning.lean#L1032)

### Half-six repair at degree and path boundaries

At degree width \(D\), rank each occurrence of a vertex among its
incident rows in arrival order. A short return between different copies
of that vertex can change the chronology of a projected bridge. If the
return's two end occurrences differ by at most \(s_D\) ranks, the later
one lies among the first \(s_D\) positions of a noninitial degree block.
Delete those initial positions. For half-six exclusion the relevant
returns have at most three steps. The number of deletions is at most
\(s_D\sum_v\lfloor\deg(v)/D\rfloor\).

Keep the original path block indices after these deletions. At path width
\(L\), use the row boundary mask for a span of \(s_L\). It is enough to
bound the rank spans of the crossed opposites and the crossed two-step
returns whose interval is used by a full three-bridge in the copied
parent rows. Lift the surviving comparisons to the repaired parents
to preserve half-six exclusion.

If \(32s_D\le D\) and \(32s_L\le L\), each mask costs at most \(M/32\),
so their union leaves at least \(15M/16\) incidences before fitting.
With the original-average widths \(D=\lfloor4M/n\rfloor\) and
\(L=\lfloor4M/p\rfloor\), the fitted system has mass at least \(M/37\)
and all four original-average caps within both original budgets.
The two rank-span bounds are hypotheses of this cleaning result.

[Degree-band preservation](OnlineReachabilityPreservers/DegreeReturnRankBands.lean#L106) · [Degree-band count](OnlineReachabilityPreservers/DegreeReturnRankBands.lean#L123) · [Crossed interval span](OnlineReachabilityPreservers/HalfSixRankBandRepair.lean#L21) · [Preservation with both deletions](OnlineReachabilityPreservers/HalfSixRankBandRepair.lean#L129) · [Mass after both deletions](OnlineReachabilityPreservers/HalfSixRankBandRepair.lean#L141) · [Half-six cleaning at the original averages](OnlineReachabilityPreservers/HalfSixRankBandRepair.lean#L180)

For half cutoff six with unique row intersections, the degree-rank test
can focus on terminal patterns whose joins survive the vertex split.
The original terminal is the first and last label of the directed
cycle. Its two copies are also the river endpoint and last prefix
endpoint of the triangle. It suffices that one of the four pairs
of incidences across the two copies is within the degree band span
in the original occurrence order. The mask then removes the
chosen incidence of the later copy. The row-side span conditions and
the mass bound for the two masks still apply. This criterion concerns
half-six split safety for the specified widths.
[Extraction after deleting incidences](OnlineReachabilityPreservers/HalfSixTerminalBlockTest.lean#L95)
· [Terminal rank test](OnlineReachabilityPreservers/DegreeReturnRankBands.lean#L194)
· [Degree-band safety](OnlineReachabilityPreservers/DegreeReturnRankBands.lean#L201)
· [Two-axis safety](OnlineReachabilityPreservers/HalfSixRankBandRepair.lean#L212).

### Rank-band cleaning at the witness's own averages

Let \(M\) be the input mass. In the dense case, choose a rectangle of
the opposite-pruned input using at most a quarter of each original
budget. The dense case is \(M>392\max(n,p)\). One rectangle of mass
\(m\) with \(M\le73m\) suffices. Use its
widths \(D=\lfloor2m/n\rfloor\) and \(L=\lfloor2m/p\rfloor\).
For half-six, the terminal and interval spans must each be at most
one thirty-second of their respective widths. Opposite pruning gives unique intersections
and rules out crossed one-step returns in the copied parents. In full
mode at cutoff \(k\ge7\), vertex copying already preserves exclusion.
The tested crossed returns have at most \(k-5\) steps and must span at
most one sixteenth of the path width.

The masks retain at least \(15m/16\) incidences. The support bound at
these widths makes the two lower-cap peeling charges total at most
\(3m/4\). This leaves at least \(3m/16\) while fitting both original
budgets and attaining all four caps at the witness's own averages.
The indexed guarantee is \(M/392\), including the linear-mass case.
The distinct nonempty guarantee is \(M/7056\). The dense-case span
tests remain sufficient hypotheses on the chosen rectangle.

[Peeling after repair](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L18) · [Fitting a selected quarter](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L70) · [Indexed half-six witness](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L212) · [Indexed full witness](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L260) · [Distinct nonempty half-six witness](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L331) · [Distinct nonempty full witness](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L346)

For half-six cleaning, the selected quarter may instead pass the
focused terminal rank test at its degree width. Opposite pruning
already gives the unique intersections needed by that test. The row
interval test, one thirty-second span budgets, and condition \(M\le73m\)
on the selected quarter are the same. The indexed and distinct
nonempty witnesses retain at least \(M/392\) and \(M/7056\)
respectively within the original budgets and at their own averages.
Existence of a qualifying quarter for arbitrary dense inputs remains open.
[Focused quarter condition](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L136)
· [Indexed half-six witness](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L159)
· [Distinct nonempty half-six witness](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L312).



### Starting-average cleaning using occupied widths

After splitting at the original-average widths, count only vertex
copies and path pieces that contain an incidence. An original support
of size \(d\) contributes at most \(\lceil d/D\rceil\) occupied
blocks at width \(D\). Summing this bound shows that the occupied
supports fit within \(5n/4\) vertices and \(5p/4\) rows. Both
bounds hold after further incidence deletions. If those deletions
preserve the cutoff and the remaining mass is \(K\), the fitter
keeps at least \(M/r\) at both original budgets and all four
starting-average caps whenever \(25(r+2)M\le32rK\).

Both original-width splits preserve half and full exclusion through
cutoff three on simple rows. With their mass intact, the new fit
retains at least \(M/8\). At cutoffs two and three this also gives
distinct nonempty outputs. In particular, half and full exclusion
coincide at cutoff two, so Lemma 39 with its printed half benchmark
holds at that cutoff for every feasible pair of positive exact
counts. The starting-average comparison between different half and
full exclusions beginning at cutoff three remains open in general.
[Occupied supports](OnlineReachabilityPreservers/OccupiedWidthFrozenCleaning.lean#L178)
· [Fit after deletions](OnlineReachabilityPreservers/OccupiedWidthFrozenCleaning.lean#L213)
· [Short cutoff fit](OnlineReachabilityPreservers/OccupiedWidthFrozenCleaning.lean#L274)
· [Distinct nonempty witnesses](OnlineReachabilityPreservers/OccupiedWidthFrozenCleaning.lean#L301)
· [Literal Lemma 39 at cutoff two](OnlineReachabilityPreservers/OccupiedWidthFrozenCleaning.lean#L321).


The occupied counts are exact sums of ceilings at any positive widths.
The bound \(5/4\) is asymptotically sharp on both supports simultaneously,
even for distinct nonempty systems excluding full bridges through any
prescribed finite cutoff. For each \(D\ge5\), use a regular core of
degree and length \(D+1\) and pad with disjoint singleton rows. The
chosen width on both original budgets is exactly \(D\), and each
occupied support is \(5/4-1/D\) times its budget.
[Exact split counts](OnlineReachabilityPreservers/OccupiedWidthFrozenCleaning.lean#L107)
· [Singleton padding](OnlineReachabilityPreservers/FrozenClippingMarginAudit.lean#L422)
· [Simultaneous support bounds](OnlineReachabilityPreservers/OccupiedWidthSupportSharpness.lean#L16).


### Reordering the supports cannot always give full exclusion

The ordered rows `[[0,1],[1,3],[2,3,0],[1,2]]` have unique
pairwise intersections and exclude every half bridge. Any ordering
of the same supports contains a full bridge of size three. The
three two-vertex rows join the hub \(1\) to the three labels on
the longer row. Two of the spokes point in the same direction
relative to the hub. The comparison between their tips on the
longer row completes a three-bridge.

For this example, the largest mass attainable by fully bridge-free
orders on sub-supports of the original rows is eight, down from
nine. Deleting label \(2\) from the long row attains eight and
excludes full bridges at every size. This rules out a conversion
that only reorders the original supports. Lemma 39 allows a full
witness using different supports.
[Opposite directions at the hub](OnlineReachabilityPreservers/FullThreeSupportReorderingAudit.lean#L22)
· [Original half exclusion](OnlineReachabilityPreservers/FullThreeSupportReorderingAudit.lean#L94)
· [Obstruction on unchanged supports](OnlineReachabilityPreservers/FullThreeSupportReorderingAudit.lean#L100)
· [Exact mass with deletions](OnlineReachabilityPreservers/FullThreeSupportReorderingAudit.lean#L125).

For a fan with \(s\ge2\) incoming spokes and a final row listing their
tips in arrival order, the original system has \(3s\) incidences and
excludes every half bridge. Any full-three-free reordering of subsets of
those same supports has mass at most \(2s+2\). At most two intact
spokes may keep their tips on the final row, because each pair of such
spokes must point in opposite directions at the hub. Reversing the first
spoke and keeping just the first two tips on the final row attains the
bound with distinct pairs that exclude every full bridge. The retained
fraction approaches \(2/3\). This bound applies only to witnesses
constrained to those supports.
[Original mass and distinctness](OnlineReachabilityPreservers/HalfOnlySpokeFan.lean#L28)
· [Half exclusion at every cutoff](OnlineReachabilityPreservers/HalfOnlySpokeFan.lean#L95)
· [Upper bound with deletions](OnlineReachabilityPreservers/HalfOnlySpokeFan.lean#L142)
· [All-size witness attaining the bound](OnlineReachabilityPreservers/HalfOnlySpokeFan.lean#L225).

A separate obstruction to deleting and reordering incidences comes
from the starting-average caps. For any finite bridge cutoff and
\(t\ge5\), build a regular full-bridge-free core of width \(t^2\)
on \(b\) paths and vertices, and add \(tb\) disjoint singleton paths
and vertices. Both original averages are exactly \(t\).
Retaining subsets of original path supports and applying only the
upper length cap leaves at most a fraction \(5/(t+1)\) of the
original mass. Applying the lower length cap to retained paths
excludes every padded singleton and improves the bound to \(4/(t+1)\).
The same bounds follow from the degree caps when retained vertex
degrees are bounded by their original degrees. Taking regular
prefixes in the core attains the stronger retention bound with
distinct nonempty full-bridge-free paths and all four original caps.
This is a restriction on cleaning arbitrary inputs while retaining
original supports or original vertex labels and incidence counts.
The example has no extremality hypothesis.
[Exact bounds and attaining prefixes](OnlineReachabilityPreservers/FrozenSupportRetentionAudit.lean#L42).

For these padded examples, cutting each regular core row into \(t\)
consecutive rank intervals of length \(t\) and copying the vertex labels
by the same interval keeps every core incidence. The layers have disjoint
labels, and each layer restricts the original rows, so any bridge would
project to an original bridge. Regular prefix degrees make every
layer degree exactly \(t\). The output uses \(tb\) paths and vertices, meets
all four original-average caps, and retains \(t/(t+1)\) of the original
mass. The construction relies on regular prefix degrees.
[Disjoint layers](OnlineReachabilityPreservers/RepeatedRegularPaths.lean#L20)
· [Regular rank intervals](OnlineReachabilityPreservers/SynchronizedRankLayers.lean#L17)
· [Padded-core witness within the original budgets](OnlineReachabilityPreservers/SynchronizedRankLayers.lean#L108).

Balanced incidence layers also exist without a regular-prefix assumption
when the input is biregular. For every positive number \(c\) of layers
dividing both original degrees, partition the incidences at each endpoint
into slots of size \(c\). The slot incidence system is \(c\)-regular on
both sides. Hall's theorem supplies a perfect matching, and removing it
reduces every slot degree by one. The resulting matchings color each
original incidence once. Every color at each original endpoint contains
exactly that endpoint's original degree divided by \(c\).
[Perfect matching](OnlineReachabilityPreservers/RegularIncidenceMatchings.lean#L13)
· [Matching factorization](OnlineReachabilityPreservers/RegularIncidenceMatchings.lean#L64)
· [Balanced coloring](OnlineReachabilityPreservers/RegularIncidenceMatchings.lean#L178).

Taking each color in the original order partitions each path into
sublists and assigns every original incidence to exactly one layer.
Copying vertices by color puts these layers on disjoint labels and keeps
the original path arrival order within each layer, so both kinds of
bridge exclusion survive at the original cutoff. For a regular
rectangular subsystem on \(n\) labels and \(p\) rows with degrees \(cd\)
and lengths \(c\ell\), the new budgets are \(cn\) and \(cp\). Each local
count becomes \(d\) or \(\ell\), and every original incidence is retained.
With cutoff and divided lengths at least two, all output rows are distinct
and nonempty. If these budgets and degrees fit the original limits, the
same construction gives the four starting-average caps. It assumes a
biregular subsystem with divisible degrees.
[Partition into sublists](OnlineReachabilityPreservers/BalancedIncidenceLayerPaths.lean#L145)
· [Mass-preserving path layers](OnlineReachabilityPreservers/BalancedIncidenceLayerPaths.lean#L315)
· [Starting-average caps](OnlineReachabilityPreservers/BalancedIncidenceLayerPaths.lean#L366).

Arbitrary finite simple incidence systems also admit an equitable
partition into any positive number \(c\) of colors. Group the ordered
incidences at each endpoint into slots of size \(c\), with at most one
shorter final slot. The slot graph has maximum degree \(c\).
Complete it to a regular graph using reflected cyclic copies and
additional edges between opposite-side copies of each endpoint.
Restrict the matching colors to the original slot edges. Projecting back, every full
slot contributes one incidence of each color, and the shorter slot
contributes at most one. Thus an endpoint of degree \(m\) sees either
\(\lfloor m/c\rfloor\) or \(\lceil m/c\rceil\) incidences in every color.
[Proper coloring at bounded degree](OnlineReachabilityPreservers/BoundedIncidenceColoring.lean#L92)
· [Equitable coloring at arbitrary degrees](OnlineReachabilityPreservers/BoundedIncidenceColoring.lean#L276).

Filtering rows in their original order turns those colors into layers
that retain every incidence and preserve the supplied half or full
exclusion at its given cutoff. Copy labels and rows by color. For an original endpoint of degree or length
\(m\), exactly \(\min(c,m)\) copies are occupied. When \(m\ge c\), every
color has a positive count. When \(m<c\), each occupied color has one
incidence, and the colors account for all \(m\). The exact numbers of
occupied vertices and paths are therefore the sums of these local
minima. The formulas expose both budgets for equitable splitting.
[Equitable path sublists and per-endpoint counts](OnlineReachabilityPreservers/BalancedIncidenceLayerPaths.lean#L195)
· [Exact occupied support counts and bridge exclusion](OnlineReachabilityPreservers/BalancedIncidenceLayerPaths.lean#L263).

If the two sums of occupied counts fit the original budgets, remove
the unused labels and empty rows. This preserves incidence mass,
degrees of retained vertices, lengths of retained rows, and the
supplied bridge exclusion. For each original positive count \(m\),
the positive copies have local counts in
\([\max(1,\lfloor m/c\rfloor),\lceil m/c\rceil]\). If these intervals
fit the starting-average caps, the compacted output meets those four
caps and retains the entire selected mass. For cutoff at least two
and starting average length strictly above four, every retained row has
length at least two and the rows are distinct. The occupied count
and interval conditions are hypotheses for this cleaning.
[Exact degree after discarding unused support](OnlineReachabilityPreservers/EquitableFrozenLayers.lean#L13)
· [Cleaning under the occupied count and cap conditions](OnlineReachabilityPreservers/EquitableFrozenLayers.lean#L64).

For positive original budgets at most \(M\), the rounded upper caps
alone suffice if the occupied support counts are within four thirds
of the original budgets and the selected mass
\(K\) has enough room for peeling. For reference mass \(M\) and
retention parameter \(r\), the sufficient inequality is
\(8(r+2)M\le9rK\), with \(K\le M\). Rectangle restriction and
peeling then meet both original budgets and all four original caps
while retaining at least \(M/r\). At \(K=M\) one may take \(r=16\).
[Cleaning with support expansion and peeling](OnlineReachabilityPreservers/EquitableFrozenLayers.lean#L141).

Vertices of different layers may use the same labels. Map each layer
injectively into the common label set and make the incidence graph
between layers and their mapped supports. A bridge can change layers
only at a label occurring in a nontrivial row of both. For each such
pair, it suffices that one of its layer vertices lie on no support cycle
of length at most twice the cutoff. This also permits short support
cycles through layers that contribute only singleton rows. Global
girth above twice the cutoff implies the condition. Projection within
a layer preserves row arrival order and either supplied exclusion, and
the embeddings preserve simple rows and incidence mass.
[Preservation under vertex embeddings](OnlineReachabilityPreservers/LayerSupportGluing.lean#L13)
· [Gluing at shared labels of nontrivial rows](OnlineReachabilityPreservers/LayerSupportGluing.lean#L76)
· [Girth criterion](OnlineReachabilityPreservers/LayerSupportGluing.lean#L152).

For a fixed original label, assign a new tag to each layer's copy.
Copies with the same new tag share one vertex. Its degree is the sum
of the incoming copies' degrees, and the number of occupied vertices
is the sum over original labels of the number of distinct tags they
use. Row pieces remain separate, so their occupied count stays the
sum of nonempty rows across layers. Under the incidence-girth guard,
these counts can be used directly in the rectangle and peeling
criterion with the original budgets and averages. The choice of
tags and the resulting numerical bounds are inputs to this result.
[Exact merged vertex degree](OnlineReachabilityPreservers/CoalescedLayerCounts.lean#L34)
· [Exact occupied vertex count](OnlineReachabilityPreservers/CoalescedLayerCounts.lean#L74)
· [Unchanged occupied row count](OnlineReachabilityPreservers/CoalescedLayerCounts.lean#L115)
· [Girth for the actual merged supports](OnlineReachabilityPreservers/CoalescedLayerCounts.lean#L149)
· [Budget and cap criterion for merged layers](OnlineReachabilityPreservers/CoalescedLayerCounts.lean#L209).

A forest of selected layer-label incidences supplies a concrete rule
for choosing tags. For each original label, merge just its selected
copies and leave the others separate. Any cycle in the resulting
support graph would omit the unselected copies, since they have at
most one neighbor. It would then project injectively to a cycle in the
selected forest. If a label has \(m\) occupied copies and \(s\) of them
were selected, the output occupies \(m-(s-1)_+\) copies. Each merged
degree is bounded by the sum of the selected degrees, and each
unmerged vertex keeps its own degree. These formulas give an
explicit cleaning criterion for a supplied forest.
[Why selecting a forest preserves exclusion](OnlineReachabilityPreservers/ForestLayerMerging.lean#L152)
· [Exact savings from selected copies](OnlineReachabilityPreservers/ForestLayerMerging.lean#L206)
· [Frozen caps and budgets under the forest criterion](OnlineReachabilityPreservers/ForestLayerMerging.lean#L249).

Choose eligible labels and form the graph of their occupied copies.
A spanning forest of this graph gives a choice of copies with the
same connected components, including at least one selected copy of
every eligible occupied label. Forest mergers across \(c\ge 1\) layer
tags save at most \(c-1\) occupied vertex copies. The bound counts
selected occupied incidences after dropping labels with no selected
copies. If the vertex budget requires a larger reduction, this
forest criterion alone cannot attain it.
[Select eligible copies by a spanning forest](OnlineReachabilityPreservers/SpanningLayerForest.lean#L26)
· [Bound the total savings](OnlineReachabilityPreservers/SpanningLayerForest.lean#L77)
· [Resulting lower bound on occupied labels](OnlineReachabilityPreservers/SpanningLayerForest.lean#L166).

The support graph used to guard a merger needs only labels from
rows with at least two vertices. Empty and singleton rows have
no ordered pairs, so the proof can omit them when checking bridges
and keep them in the output. In the forest construction the guard
must include every selected copy used in a row of length at least
two. Extra choices for copies used only in singleton rows can
reduce occupied support without adding edges to the guard forest.
[Gluing with the reduced support](OnlineReachabilityPreservers/LongRowLayerSupport.lean#L47)
· [Girth version](OnlineReachabilityPreservers/LongRowLayerSupport.lean#L80)
· [Forest version](OnlineReachabilityPreservers/LongRowLayerSupport.lean#L96)
· [Projection into a forest containing occupied choices](OnlineReachabilityPreservers/ForestLayerMerging.lean#L47).

Choose every occupied layer copy used only in singleton rows,
together with the long-row copies selected by the forest. For each
label with \(a\) occupied copies, \(g\) chosen long-row copies and
\(s\) singleton-only copies, the resulting occupied count is
\(a-(g+s-1)_+\). For fixed choices, the numerical conditions still
check each ordinary and merged degree. If the resulting occupied
supports lie within four thirds of the original budgets and the
local upper caps and mass inequality hold, rectangle fitting and
peeling give both original budgets and all four caps.
[Choose singleton-only copies](OnlineReachabilityPreservers/SingletonLayerMerging.lean#L38)
· [Preserve either bridge mode](OnlineReachabilityPreservers/SingletonLayerMerging.lean#L46)
· [Count the occupied copies](OnlineReachabilityPreservers/SingletonLayerMerging.lean#L69)
· [Fit the original budgets and caps](OnlineReachabilityPreservers/SingletonLayerMerging.lean#L91).

Within a layer, assign each whole row to its incidence component.
Rows sharing a label lie in the same component, so the occupied
row and label counts are preserved exactly. The component layers
keep the supplied bridge exclusion and the full incidence mass.
This refinement can be performed in every outer layer, with an
index recording both the original layer and the component.
[Partition by incidence components](OnlineReachabilityPreservers/IncidenceComponentLayers.lean#L16)
· [Refine all layers](OnlineReachabilityPreservers/IncidenceComponentLayers.lean#L85).

If each component layer selects at most one label for a merger,
the graph of selected incidences is a forest of stars. In an
example with two outer layers and \(m\) center labels, each center
has one length-two row in each layer and a private second label
on each row. The original two-layer forest can save at most one
occupied copy. With the component tags, all center pairs can be
merged simultaneously. The resulting family uses \(3m\) occupied
labels from the original \(4m\) copies, retains all \(4m\)
incidences, and excludes both bridge modes at every cutoff.
[One selected label per component](OnlineReachabilityPreservers/StarLayerForest.lean#L14)
· [Identify the original components](OnlineReachabilityPreservers/StarLayerForest.lean#L190)
· [Original two-layer limit](OnlineReachabilityPreservers/StarLayerForest.lean#L240)
· [Exact refined copy count](OnlineReachabilityPreservers/StarLayerForest.lean#L140)
· [Bridge exclusion](OnlineReachabilityPreservers/StarLayerForest.lean#L254)
· [Exact retained mass](OnlineReachabilityPreservers/StarLayerForest.lean#L280).

The selected forest also gives an exact global savings count.
Keep just the incidences that are both selected and occupied.
The number of saved copies is the number of layer tags minus
the number of components containing a layer tag. Equivalently,
count all the components and add back the isolated label vertices.
The same savings are bounded by one fewer than the number of
tags carrying an occupied selection, with zero savings if that
set is empty.
[Count forest edges by components](OnlineReachabilityPreservers/ForestEdgeComponentCount.lean#L13)
· [Count edges by selected copies](OnlineReachabilityPreservers/ForestEdgeComponentCount.lean#L48)
· [Exact savings identity](OnlineReachabilityPreservers/ForestEdgeComponentCount.lean#L89)
· [Bound savings by occupied selected tags](OnlineReachabilityPreservers/ForestEdgeComponentCount.lean#L138).

For a given eligible set of copies at each label, any selected
forest can be extended to a spanning forest of the eligible graph.
All such spanning forests give the same savings, which is maximal
among forests contained in those eligible sets.
If each eligible set consists of occupied copies and its total
load fits the original upper degree cap, every selected subset
fits that cap as well. The predicted savings, the row count, the
ordinary upper caps and the retained mass give the inputs to
rectangle fitting and peeling for either bridge mode.
[Extend a forest within the eligible graph](OnlineReachabilityPreservers/OptimalForestLayerChoices.lean#L45)
· [Exact savings before choosing a forest](OnlineReachabilityPreservers/OptimalForestLayerChoices.lean#L93)
· [Optimality among eligible forests](OnlineReachabilityPreservers/OptimalForestLayerChoices.lean#L123)
· [Fit the original budgets and caps](OnlineReachabilityPreservers/OptimalForestLayerChoices.lean#L156).

A fixed selected forest can be trimmed independently at each
label. For copies of load \(b\) or \(b+1\), with \(a\) copies
of load \(b\), the least total load of \(t\) selected copies is
\(tb+(t-a)_+\). The largest feasible count can therefore be
attained simultaneously at all labels within that forest. The
smaller selections are still a forest, and their exact support
saving gives a fitting criterion with the original degree cap.
[Trim by a count cap](OnlineReachabilityPreservers/CappedForestTrimming.lean#L27)
· [Least load for a fixed count](OnlineReachabilityPreservers/CappedForestTrimming.lean#L65)
· [Largest count within the chosen forest](OnlineReachabilityPreservers/CappedForestTrimming.lean#L120)
· [Fit the original caps and budgets](OnlineReachabilityPreservers/CappedForestTrimming.lean#L151).

An equitable incidence coloring can be refined into its separate
incidence components before the copy mergers. An occupied copy
keeps its full color-class degree at that label because all rows
of that color containing the label are in the same component.
Thus the positive degrees retain the floor and ceiling of the
divided original degree. The refinement also preserves each row
sublist, bridge exclusion, incidence mass, and the two exact
occupied copy counts given by sums of local minima.
[Equitable refinement with exact profiles](OnlineReachabilityPreservers/EquitableComponentLayers.lean#L37).

### Arrival order of shared later terminal rows

At a fixed terminal, one pattern's last prefix row can be another
pattern's first cycle row. The original family can exclude half
bridges through five only if the incoming triangle's river arrives
no later than the outgoing cycle's final row. In the opposite arrival
order, join the two comparisons within the shared row. The other
three arcs and the triangle's river form a half bridge of size five.
Unique pairwise intersections ensure all required labels and rows
are distinct.

Along any chain of these dependencies the rivers increase in arrival
order, which excludes closed chains. For a chain of surviving patterns
whose older incidences all lie in one degree block of width \(D\), there are at most \(D-1\)
edges in the chain. Its rivers and the first cycle's final row are
distinct incidences in that block. This gives a restriction on
the possible terminal obstructions at half cutoff six.
[Shared row](OnlineReachabilityPreservers/HalfSixLateRowOrder.lean#L19)
· [Strict order](OnlineReachabilityPreservers/HalfSixLateRowOrder.lean#L129)
· [No closed chain](OnlineReachabilityPreservers/HalfSixLateRowOrder.lean#L142)
· [Bound within one block](OnlineReachabilityPreservers/HalfSixLateRowOrder.lean#L160).


### Covering the remaining later terminal incidences

For each terminal pattern that survives the raw degree split, consider
the two original incidences where its later copy appears. When both
occurrence remainders are at least the span, put those two incidences
in the same pair. An earlier or nonterminal incidence of the pattern
may already be deleted by the band. For simple rows with unique intersections, deleting one
incidence from each such pair protects half-six exclusion at the
chosen degree width. The copied-row mask uses the original ranks and
block boundaries. Its size is at most the sum of the band size and
the size of the cover.

The endpoints of a maximum disjoint packing of these pairs form
a cover. A packing bound \(B\) therefore gives an additional
deletion cost at most \(2B\). A uniform packing bound sufficient
for unrestricted cleaning remains open.
[Remaining pairs](OnlineReachabilityPreservers/HalfSixResidualTerminalPairs.lean#L23)
· [Cost after copying](OnlineReachabilityPreservers/HalfSixResidualTerminalPairs.lean#L61)
· [Half-six exclusion after deletion](OnlineReachabilityPreservers/HalfSixResidualTerminalPairs.lean#L91)
· [Packing bound](OnlineReachabilityPreservers/HalfSixResidualTerminalPairs.lean#L131).


### Chain lengths and clique covers after degree bands

In a chain of surviving patterns, all the later incidences are in
one copy of the terminal. The rows in the chain are distinct. If
both later incidences of each pattern avoid a band of span \(s\)
inside width \(D\), the chain uses at most \(D-s\) rows.

The undirected graph of the remaining incidence pairs can still be a
clique. The construction joins copies of one path family at a single
vertex and interleaves the early arrivals. The original rows have
unique pairwise intersections and exclude half bridges at every
cutoff. At the chosen degree width \(2t\), the residual graph is
exactly the clique on the \(t-s\) later rows outside span \(s\)
when \(s\le t\). On a clique of \(q\) such rows any cover has at
least \(q-1\) incidences, and a disjoint packing has at most
\(\lfloor q/2\rfloor\) pairs. For odd \(q\ge3\) the factor two in
the packing-to-cover bound is attained.
[Later block capacity](OnlineReachabilityPreservers/HalfSixLateRowOrder.lean#L201)
· [Exact residual clique](OnlineReachabilityPreservers/HalfSixResidualTerminalClique.lean#L421)
· [Cover and packing bounds](OnlineReachabilityPreservers/HalfSixResidualTerminalClique.lean#L479).

### The crossed-return radius for full exclusion

For each full cutoff \(k\ge7\), put \(d=k-7\). The example uses \(k-1\)
nonempty parent rows, including a row
\((d+3,d+4,0,1)\), the river \((0,d+6)\), and two-label rows that supply
all the other steps of the increasing chain from 0 to \(d+6\).
Before splitting, that chain would have to use the four-label row
twice. The original rows exclude full bridges of every size.

Split the four-label row into its first and last pairs. The chain now
uses distinct pieces and creates a full bridge of size \(k\). A return
across the split must get from the last pair to the first. Starting at 0
would jump to the river's far endpoint, whereas starting at 1 requires
at least \(d+2=k-5\) steps to reach the first pair. The split therefore
passes every crossed-return test through \(k-6\). This exhibits a
failure of the shorter test for consecutive splitting. The general
existence of a cleaned witness is a separate claim.

[Counterexample for every full cutoff from seven](OnlineReachabilityPreservers/FullReturnRadiusSharpness.lean#L510) · [Sufficient radius in the full projection proof](OnlineReachabilityPreservers/CyclicSplits.lean#L1033)

### Half-five cleaning with concentrated vertex mass

For simple half-five-free input of mass \(M\) with positive budgets
at most \(M\), suppose five sixths of the incidences use a set of
at most half the original vertices. Restrict to that set and repair
opposite partners. The aligned path split and trim leave at least
\(41M/100\) in the dense case. On the selected vertices, each
original vertex contributes at most one incomplete degree copy.
The complete copies each carry at least \(\lfloor4M/n\rfloor-1\)
incidences. All relevant copies fit the original vertex budget, and
charging the copy slots over the selected vertices permits the lower-cap peel without a
degree trim.

The witness preserves half-five exclusion, both original budgets
and all four original-average caps, with mass at least \(M/200\).
There is a distinct nonempty version. The criterion allows
opposite overlaps of arbitrary size.
[Count complete and incomplete degree copies](OnlineReachabilityPreservers/HalfFiveConcentratedVertices.lean#L16)
· [Indexed vertex concentration criterion](OnlineReachabilityPreservers/HalfFiveConcentratedVertices.lean#L220)
· [Distinct nonempty vertex concentration witness](OnlineReachabilityPreservers/HalfFiveConcentratedVertices.lean#L295).

### Half-five cleaning with concentrated mass on both supports

For simple half-five-free input with positive original budgets at
most \(M\), suppose a rectangle on at most half the original
vertices and half the original paths contains at least \(3M/5\)
incidences. Apply the partner repair inside that rectangle. The
selected row count leaves enough room for every aligned path piece,
and the selected vertex count leaves enough room for all degree
copies. Charging both counts in the lower-cap peel gives a witness
of mass at least \(M/400\). The witness stays within both original
budgets and meets all four original-average caps. Both the indexed
and distinct nonempty results allow any size of opposite overlap.
[Indexed rectangle concentration criterion](OnlineReachabilityPreservers/HalfFiveConcentratedVertices.lean#L449)
· [Distinct nonempty rectangle concentration witness](OnlineReachabilityPreservers/HalfFiveConcentratedVertices.lean#L466).

The rectangle may also be uneven. Each selected support may use up
to three quarters of its own budget, provided the two fractions sum
to at most one. The same \(3M/5\) mass threshold gives the same
\(M/400\) guarantee and all four original-average caps. Retain
exactly \(\lceil5M/16\rceil\) incidences of the partner repair before
splitting so every subsequent path piece and degree copy fits.
[Indexed uneven rectangle criterion](OnlineReachabilityPreservers/HalfFiveConcentratedVertices.lean#L317)
· [Distinct nonempty uneven rectangle witness](OnlineReachabilityPreservers/HalfFiveConcentratedVertices.lean#L427).

**Charge the path pieces actually used.** For simple half-five-free
input with positive original budgets at most \(M\), at most two thirds
of the original paths may contain at least \(19M/20\) incidences.
Partner repair on those paths supplies \(\lceil57M/115\rceil\)
incidences for the aligned split. Its actual \(q\) pieces fit the
original row budget. After fitting the degree copies, their combined
lower-cap charge is at most \(5M/12+K/8\) for repaired mass \(K\).
The indexed and distinct nonempty witnesses keep both original budgets,
all four original-average caps, and at least \(M/2000\). No bound on
the size of an opposite overlap is needed.

[Charge fitted paths and degree copies](OnlineReachabilityPreservers/HalfFiveFittedRowRepair.lean#L152)
· [Fit with the actual row charge](OnlineReachabilityPreservers/HalfFiveConcentratedRows.lean#L178)
· [Indexed concentration](OnlineReachabilityPreservers/HalfFiveConcentratedRows.lean#L215)
· [Distinct nonempty concentration](OnlineReachabilityPreservers/HalfFiveConcentratedRows.lean#L261).

### Half-five repair from thresholded overlap counts

Write \(X_s\) for the sum, over opposite row pairs, of the positive
excess of their common-label count above \(s\). For simple half-three-free
rows of total incidence mass \(M\), the two-stage repair keeps sublists
of mass \(K\) with at most one opposite partner at each incidence. For any
integer \(r\ge0\), its charge satisfies
\(2(r+2)M+(r+2)T\le2(2r+3)K+X_{r+1}\), where \(T\) counts nonempty
original rows. The exact initial-potential form also holds for simple
rows without the half-three assumption.

For nonempty simple half-five-free input with positive original budgets
at most \(M\), suppose every opposite pair shares at most seven labels and \(32X_6\le M+224p\), where \(p\) is the
original row count. Here \(X_6\) is exactly the number of opposite pairs
sharing seven labels. In the long-mean case, this charge gives
\(832K\ge447M\), which pays for the near-full row and degree trims.
There is no bound on the original mean row length. Both witnesses keep
the original vertex and row budgets, all four original-average caps,
and at least \(M/2000\) incidences. The distinct nonempty witness also
assumes distinct input rows. The weighted packing proof below gives all four original caps at half cutoff five.

[Exact initial-potential repair](OnlineReachabilityPreservers/HalfFiveDynamicOppositeRepair.lean#L560)
· [Repair with nonempty-row credit](OnlineReachabilityPreservers/HalfFiveDynamicOppositeRepair.lean#L607)
· [Count the seven-label pairs](OnlineReachabilityPreservers/HalfFiveSevenLabelCohorts.lean#L271)
· [Indexed original-average witness](OnlineReachabilityPreservers/HalfFiveSevenLabelCohorts.lean#L285)
· [Distinct nonempty original-average witness](OnlineReachabilityPreservers/HalfFiveSevenLabelCohorts.lean#L309).

### Original-average half-five caps after clipping opposite overlaps

An opposite pair sharing more than seven labels can have its excess
charged to deletions in the earlier row. These deletions spare the first
label of each nonempty row. They use at most \(X_7\) incidences in total,
and the remaining excess above six is at most \(X_6-X_7\).

For simple nonempty half-five-free input with positive original budgets
at most \(M\), write \(p\) for the number of original rows. The indexed and
distinct nonempty witnesses fit both original budgets, meet all four
original-average caps, and retain at least \(M/2000\) provided
\(256X_7\le p\) when \(M\le72p\), or
\(32X_6+416X_7\le M+224p\) when \(M>72p\). The distinct nonempty form
also assumes distinct input rows. Individual opposite overlaps can have
any size under these total-excess conditions. The weighted packing proof below gives all four original caps at half cutoff five.

[Clip oversized opposite overlaps](OnlineReachabilityPreservers/HalfFiveThresholdOverlapClipping.lean#L16)
· [Deduct the upper tail from the lower charge](OnlineReachabilityPreservers/HalfFiveThresholdOverlapClipping.lean#L107)
· [Indexed original-average witness](OnlineReachabilityPreservers/HalfFiveSevenLabelCohorts.lean#L329)
· [Distinct nonempty original-average witness](OnlineReachabilityPreservers/HalfFiveSevenLabelCohorts.lean#L403).

### Interior reversals and unrestricted partner repair

For simple rows, join two rows at a fixed label when they have reversed
comparisons on both sides of that label. Under half-bridge exclusion through four, each edge
has a leaf endpoint. Otherwise the two outer rows of a three-edge walk
would each have to arrive before the other. This uses the interior condition
on all three edges. The graph of all opposite partners can contain squares.

In the intermediate system of maximum partner degree two, charge each
interior edge two units at a leaf and one at its other end. Each occupied
cell pays at most two units. Thus for B intermediate cells, at most 2B/3
common labels counted over row pairs are interior. The total common count
on active pairs is at most B by double counting, so their potential (sum
of common counts minus one per active pair) is at most 5B/6.

For original mass M and T nonempty rows, the resulting ordered sublists
have at most one opposite partner at every retained cell. Their mass K and remaining
potential F satisfy **26K ≥ 14M + 7T + 13F**, with no bound on overlaps.
This proves the repair step for half-five. The weighted packing argument below
then fits both original budgets and all four caps.

[Interior obstruction](OnlineReachabilityPreservers/HalfFiveInteriorReverse.lean#L102)
· [Repair with residual credit](OnlineReachabilityPreservers/HalfFiveDynamicOppositeRepair.lean#L759)

### Lemma 23 at half cutoff five with original averages

For positive budgets n and p, consider indexed simple rows excluding
half bridges through five with mass M at least both budgets. There is
a witness on at most n vertices and p rows, still excluding half bridges
through five, of mass between M/2000 and M. Every degree lies between
M/(4n) and 4M/n and every length between M/(4p) and 4M/p. The indexed
maximum satisfies the density hypotheses. For the literal path set in
§2.2, take distinct nonempty simple rows. The exact-count maximum
exists precisely for p ≤ n + binom(n,2) + 1 when n ≥ 2, and p ≤ 1
when n = 1. This is the [proved feasibility range](OnlineReachabilityPreservers/HalfAllLiteralCapacity.lean#L252).
Throughout that range the [literal maximum](OnlineReachabilityPreservers/FrozenHalfFiveCleaning.lean#L175)
has a distinct nonempty witness satisfying the same bounds.

[Indexed theorem](OnlineReachabilityPreservers/FrozenHalfFiveCleaning.lean#L79) · [Distinct nonempty rows](OnlineReachabilityPreservers/FrozenHalfFiveCleaning.lean#L144) · [Indexed maximum](OnlineReachabilityPreservers/FrozenHalfFiveCleaning.lean#L162)

After the interior-reversal repair, let K be the retained mass and F the
remaining overlap potential. For 61K ≥ 34M, the earlier sequential fitting
bound applies. Otherwise, count each partnered label twice for packing
only. The total load W is at most K + 4F, so 13W + 56M ≤ 117K. Pack
constrained labels first and fill gaps with singletons. At most one piece
per original row has load below the width. The actual pieces retain
their original order and synchronized opposite cuts. Trimming by load
loses at most W²/(15M) actual incidences, leaving at least 14M/27 for
the degree fit and the two lower caps. The low-density case uses the
existing all-cutoff construction. No bound on individual or total overlaps
is required. Earlier obstructions to specific splitting rules still apply.

[Packing lemma](OnlineReachabilityPreservers/HalfFiveWeightedPartition.lean#L87) · [Synchronized cuts](OnlineReachabilityPreservers/HalfFiveLocalPartnerCleaning.lean#L582) · [Load charge](OnlineReachabilityPreservers/FrozenHalfFiveCleaning.lean#L15)

### Half-six degree splitting for arbitrary overlaps

For any positive integer width D, simple indexed rows excluding half
bridges through six admit a degree split with no additional rows. For
input mass M, n labels and T nonempty rows, it keeps at least (M+T)/10
incidences, gives every copy degree at most D and uses at most
n + 2 floor(M/D) labels. Projection of each output row is an ordered
sublist of the original. The output still excludes half bridges through
six and distinct rows share at most one label. When the input already
has that intersection property, the mass bound improves to M/5.

At one label, divide arrivals into blocks of width D. Score each row
by the latest river block among terminal patterns where that row is the
second arc of the transitive triangle, using block zero by default.
The shared-row order lemma puts the river block between the score of
the outgoing cycle row and the score of the second triangle arc. Keep
either the occurrences whose arrival block equals their score or a
directed cut from arrival blocks to scores. One choice keeps at least
a fifth. In the first case group by arrival block. In the second case
pack each score separately in groups of at most D. If the two later
roles share a copy, their scores coincide. The river then lies in that
block in the first case and cannot have survived the cut in the second.
This rules out a new terminal collision. Opposite pruning handles the
general input before this construction.

This solves the degree split in isolation. The label allowance may
exceed n, and controlling the path lengths and all four caps together
at half cutoff six remains open.

[Directed cut](OnlineReachabilityPreservers/HalfSixTerminalScore.lean#L57)
· [Local partition](OnlineReachabilityPreservers/HalfSixTerminalScore.lean#L140)
· [Unique intersections](OnlineReachabilityPreservers/HalfSixTerminalScore.lean#L199)
· [Arbitrary overlaps](OnlineReachabilityPreservers/HalfSixTerminalScore.lean#L304)

### Half cutoff six within the original label budget

Keep the n heaviest copies, or all copies if fewer exist. If W is the
remaining mass, then n(M + T) ≤ 10(n + 2⌊M/D⌋)W, where T counts nonempty
input rows. Every row still projects to an ordered sublist and distinct
rows still share at most one label. The half-six exclusion survives.

For 0 < n ≤ M take D = ⌊4M/n⌋. Since nD ≥ 3M, there were at most 5n/3
copies before restriction. Thus 50W ≥ 3(M + T) within both original
budgets. This proves the original upper degree bound and preserves
any existing upper row-length bound. It does not establish the other
three caps on arbitrary input.

[Variable cap](OnlineReachabilityPreservers/HalfSixBudgetedDegree.lean#L42)
· [Original upper degree](OnlineReachabilityPreservers/HalfSixBudgetedDegree.lean#L88)

### Both degree bounds at half cutoff six

For simple indexed half-six-free rows of mass M ≥ n > 0, there is a
half-six-free witness on at most n labels and the same p row indices.
Every label has degree between M/(4n) and 4M/n. Each row projects to an
ordered sublist of its input row. Distinct rows share at most one label.
The retained mass K satisfies 324K ≥ M + 2T for T nonempty input rows.

After opposite pruning, separate labels above D = ⌊4M/n⌋ from the rest.
Among the latter, deleting labels below M/(4n) costs at most M/4.
For the high labels of total mass H, the score construction retains at
least H/5 using at most 3H/D copies. This fits because 3H ≤ nD.
Each copy below the lower threshold costs at most D/16 by integrality.
Deleting all such copies costs at most 3H/16, leaving at least H/80.
Take the larger surviving family. This gives both degree bounds together.
The row-length bounds remain open in general and output rows may be empty.

[Witness definition](OnlineReachabilityPreservers/HalfSixDegreeBounds.lean#L55)
· [Two-sided degree theorem](OnlineReachabilityPreservers/HalfSixDegreeBounds.lean#L154)

### Endpoint order for half-six row splitting

Suppose distinct rows meet at most once and there is no half-bridge
through five. Write x, y, z in order on P. All steps below other than
the comparisons on P use external rows.

* If z → u → x and both y and z lead to t, with y → t arriving before
  z → t, then z → u and z → t must use the same row.
* If z → u → x and t leads to both y and z, the row t → y cannot
  arrive after P.
* If x → t → z and z → u → y, the closing step u → y cannot arrive
  before P.

In the first case at most one shared departure row is possible for
fixed P and z, even when the other vertices vary. At each vertex,
a directed cut or the set of rows with no exception retains at least
a fifth of its occurrences and removes every shared departure. For
simple half-six-free input with unique intersections this preserves
half-six exclusion and gives ordered sublists. On arbitrary simple indexed half-six-free
input, first pruning opposite intersections gives at least (M + T)/10
retained incidences for T nonempty input rows. Controlling the number
and lengths of pieces in a simultaneous row split remains open.

[First arc](OnlineReachabilityPreservers/HalfSixRowEndpointOrder.lean#L70)
· [Second arc](OnlineReachabilityPreservers/HalfSixRowEndpointOrder.lean#L98)
· [River](OnlineReachabilityPreservers/HalfSixRowEndpointOrder.lean#L137)
· [Uniqueness](OnlineReachabilityPreservers/HalfSixRowEndpointOrder.lean#L184)
· [Removal](OnlineReachabilityPreservers/HalfSixRowEndpointOrder.lean#L200)
· [Arbitrary overlaps](OnlineReachabilityPreservers/HalfSixRowEndpointOrder.lean#L252)

### Two row scores for half cutoff six

After the shared-departure repair, record two ranks at z on row P.
Take the maximum position of a qualifying start y before z, using zero
for an empty set. The first score uses transitive triangles with the
comparison y → z as an arc and the indicated arrival order. The second
uses returns z → u → y closing before P.

When two pieces of P occur in a new half-six bridge, one piece has a
step whose two positions lie between the scores at the endpoints of a
step of the other piece, for one of the two scores. This also covers
nested pieces. In the river case the bound on the return score uses
an external detour even if its endpoint precedes its start on P.

Thus it suffices, separately for each score, to assign monotone blocks
of positions on P so each piece has all its scores in one block and
any other piece has at most one position there. The block systems may
differ. The result assumes ordered steps, disjoint pieces of each row
and monotone parent indices. It gives no general piece-count bound.

[Arc starts](OnlineReachabilityPreservers/HalfSixRowScores.lean#L14)
· [Early returns](OnlineReachabilityPreservers/HalfSixRowScores.lean#L20)
· [Arc bound](OnlineReachabilityPreservers/HalfSixRowScores.lean#L45)
· [Return bound](OnlineReachabilityPreservers/HalfSixRowScores.lean#L62)
· [Separation](OnlineReachabilityPreservers/HalfSixRowScores.lean#L84)
· [Block test](OnlineReachabilityPreservers/HalfSixRowScores.lean#L167)
· [Block theorem](OnlineReachabilityPreservers/HalfSixRowScores.lean#L203)

### A single logarithm at half cutoff six

Let M > 0 be the mass of a simple indexed half-six-free family on n
labels and p row indices. Put N = 1 + ⌊log₂(⌊2pn/M⌋)⌋. Within both
budgets there is a half-six-free family of mass K satisfying
M ≤ 1,536,000 N K and K ≤ M, with all four factor-four bounds at the
output averages. This applies at the indexed maximum. At the distinct
nonempty maximum the loss factor gains a multiplier of 18, for positive
budgets with p ≤ n + binom(n,2) + [n ≥ 2].

Rows below half the input mean cost at most half the mass. The other
rows fall into at most N dyadic classes by scaled length. The heaviest
class retains at least M/(2N). For class mass H ≥ n, split vertices at
⌊2H/n⌋ and retain the heaviest n copies. At least H/30 survives, no row
grows, and both maximum loads are at most 60 times the corresponding
occupied means. The existing incidence extraction and packing theorem
then supplies the four caps. Small means use the linear construction.

In particular a constant mass fraction on rows bounded by twice their
nonempty mean suffices for constant retention when M ≥ max(n,p). The
general estimate still depends on inverse density. It does not establish
constant retention or all four bounds at the original averages.

[Two load bounds](OnlineReachabilityPreservers/HalfSixSingleLog.lean#L17)
· [One controlled row family](OnlineReachabilityPreservers/HalfSixSingleLog.lean#L89)
· [Length selection](OnlineReachabilityPreservers/HalfSixSingleLog.lean#L214)
· [Single logarithm](OnlineReachabilityPreservers/HalfSixSingleLog.lean#L228)
· [Indexed maximum](OnlineReachabilityPreservers/HalfSixSingleLog.lean#L261)
· [Distinct maximum](OnlineReachabilityPreservers/HalfSixSingleLog.lean#L276)

### Reduction to separate row partitions at half cutoff six

At output averages, one can afford a constant excess in the number
of short pieces. For positive c and r, assume M ≥ max(n,p) with both
budgets positive. Given at most cp simple half-six-free pieces on n
labels, of total mass between M/r and M and maximum length cM/p,
trim at most p pieces to a common length. This keeps at least
M/(4r²c²) before the controlled-row theorem. The result needs no
lower length or degree hypothesis.

In particular, after the shared-departure repair, take L = ⌊M/p⌋.
For each repaired row of length d, it would suffice to find disjoint
ordered sublists of length at most L retaining at least d/r, using
at most c(1 + ⌊d/L⌋) pieces and satisfying both rank separations.
The independent choices concatenate in parent order into at most 3cp
pieces and retain at least M/(10r). The proof of this reduction is
unconditional. Existence of the indicated partitions in general
remains open.

[Short pieces](OnlineReachabilityPreservers/HalfSixPieceReduction.lean#L70)
· [Local packing problem](OnlineReachabilityPreservers/HalfSixPieceReduction.lean#L118)
· [Reduction](OnlineReachabilityPreservers/HalfSixPieceReduction.lean#L224)

### Packing compatible endpoints

At width L = ⌊M/p⌋, call an endpoint compatible if either of its two
scores is zero or they lie in the same width-L block. Suppose there is
a repair by ordered sublists with unique intersections, no shared
departures and mass H ≥ (M + T)/10. Here T counts nonempty input rows.
If at least H/r endpoints are compatible in total, constant r gives
constant retention at output averages for M ≥ max(n,p) > 0 with both
budgets positive. No individual row quota is needed.

On each row take a class containing at least a third of the compatible
endpoints. The two
scores now have one common block assignment, ignoring a constant score.
Keep positions where the assignment matches their position block, or
keep a directed cut from position blocks to assigned blocks. One option
keeps a fifth of the class. In the cut case split each assigned group
at width L. At most 1 + 2⌊d/L⌋ pieces result on a row of length d.
Across all repaired rows at least H/(15r) incidences survive before
the common-length sample. The general lower bound on compatible mass
is unresolved.

[Group splitting](OnlineReachabilityPreservers/HalfSixTerminalScore.lean#L93)
· [Position tags](OnlineReachabilityPreservers/HalfSixAlignedScores.lean#L14)
· [Common block assignment](OnlineReachabilityPreservers/HalfSixAlignedScores.lean#L141)
· [Compatible endpoints](OnlineReachabilityPreservers/HalfSixAlignedScores.lean#L154)
· [Local construction](OnlineReachabilityPreservers/HalfSixAlignedScores.lean#L163)
· [Variable row targets](OnlineReachabilityPreservers/HalfSixPieceReduction.lean#L129)
· [Global bound](OnlineReachabilityPreservers/HalfSixAlignedScores.lean#L204)

### Packing separated scores at a chosen scale

The target argument of the local packing predicate defaults to the
original row length. Variable targets allow different rows to contribute
different fractions. Under the preceding repair assumptions, assign the
compatible endpoints level zero. Otherwise the arc score A is at most
the return score B, since every return destination bounds A from above.
For width L = ⌊M/p⌋ write a = ⌊A/L⌋ and b = ⌊B/L⌋. Each remaining
endpoint belongs to level k+1 where 2^k ≤ b − a < 2^(k+1).

At any scale w ≤ b − a < 2w the quotient ⌊b/w⌋ exceeds ⌊a/w⌋ by
one or two. Keep the larger offset class. Cut between position blocks
and arc blocks at coarse width wL, then pack by return blocks at width L.
The fixed offset determines the coarse arc block from the return block.
No retained position is in that arc block, so the second grouping is safe.
The two cuts and the choice of offset cost a factor of at most 50.

One may choose a different level per repaired row. If their total size
is at least H/r, constant r gives constant retention at output averages.
In particular this works for at most r occupied levels on each row.
A uniform bound on the concentration of mass in these levels remains open.

[Position avoidance](OnlineReachabilityPreservers/HalfSixAlignedScores.lean#L69)
· [Rank order](OnlineReachabilityPreservers/HalfSixScoreGap.lean#L14)
· [Coarse blocks](OnlineReachabilityPreservers/HalfSixScoreGap.lean#L37)
· [Single gap band](OnlineReachabilityPreservers/HalfSixScoreGap.lean#L142)
· [Levels](OnlineReachabilityPreservers/HalfSixScoreGap.lean#L154)
· [Local packing](OnlineReachabilityPreservers/HalfSixScoreGap.lean#L190)
· [Output averages](OnlineReachabilityPreservers/HalfSixScoreGap.lean#L214)
· [Bounded level count](OnlineReachabilityPreservers/HalfSixScoreGap.lean#L241)

### Half-six score intervals at different scales

This is an additional sufficient condition for half-six cleaning
at output averages. The tree uses half-open intervals of block indices
from incompatible endpoints on the same repaired row. For one layer
the maximum disjoint chain length up to t defines monotone coordinates.
Three new chain members across an interval force two disjoint children
inside it, since only the first can straddle its left boundary.
Layer selection costs at most H+1 including compatible endpoints.
A uniform lower bound on the counted fraction remains open.

[Two offsets](OnlineReachabilityPreservers/HalfSixScoreGap.lean#L93)
· [Interval trees](OnlineReachabilityPreservers/HalfSixScoreFork.lean#L13)
· [Width bound](OnlineReachabilityPreservers/HalfSixScoreFork.lean#L19)
· [Adaptive coordinates](OnlineReachabilityPreservers/HalfSixScoreFork.lean#L75)
· [Counted endpoints](OnlineReachabilityPreservers/HalfSixScoreFork.lean#L120)
· [Local packing](OnlineReachabilityPreservers/HalfSixScoreFork.lean#L128)
· [Output averages](OnlineReachabilityPreservers/HalfSixScoreFork.lean#L179)

### Half-six cleaning with few starts on one axis

This sufficient condition for half-six cleaning at output averages
uses the original input before intersection repair. In each row,
the chosen forbidden sets point strictly backward. Greedy selection
therefore needs to remove only the chosen earlier starts. The zero-score
alternative persists under further restrictions, even on the external
rows in the witnesses. A bound on the mean of the smaller counts
places at least half the incidences at or below twice that bound.
The unrestricted half-six problem remains open.

[Choose the smaller set](OnlineReachabilityPreservers/HalfSixSparseScores.lean#L48)
· [Count the candidates](OnlineReachabilityPreservers/HalfSixSparseScores.lean#L53)
· [Persistent zero score](OnlineReachabilityPreservers/HalfSixSparseScores.lean#L83)
· [Output averages](OnlineReachabilityPreservers/HalfSixSparseScores.lean#L113)
· [Mean bound](OnlineReachabilityPreservers/HalfSixSparseScores.lean#L156)

### A cubic tail bound for half-six cleaning

The three alternatives of Lemma 27 apply to every ordered subset
of the input rows by mapping bridges along the increasing enumeration.
For a subset of q rows with lengths at least d > 16 and mass W > 32n,
we have W³ ≤ 32768(nq)² and qd ≤ W, hence Wd² ≤ 32768n².
The scale argument on the remaining rows uses the actual surviving
mean. Only half cutoff four is needed for the tail bound. The final
cleaning also uses the terminal split at half cutoff six.
The four caps use output averages. Uniform constant retention for
all parameters remains open.

[Restricted Lemma 27](OnlineReachabilityPreservers/HalfSixCubicLog.lean#L13)
· [Long rows](OnlineReachabilityPreservers/HalfSixCubicLog.lean#L32)
· [Keep half](OnlineReachabilityPreservers/HalfSixCubicLog.lean#L64)
· [Capped scales](OnlineReachabilityPreservers/HalfSixSingleLog.lean#L133)
· [Loss factor](OnlineReachabilityPreservers/HalfSixCubicLog.lean#L145)
· [Arbitrary input](OnlineReachabilityPreservers/HalfSixCubicLog.lean#L149)
· [Indexed maximum](OnlineReachabilityPreservers/HalfSixCubicLog.lean#L198)
· [Distinct maximum](OnlineReachabilityPreservers/HalfSixCubicLog.lean#L213)
· [Fixed cubic ratio](OnlineReachabilityPreservers/HalfSixCubicLog.lean#L238)

### Using the Theorem 38 rate at half cutoff six

This deduction uses the already proved Theorem 38 on increasing
subsequences of the original half-six-free system, which still exclude
half-bridges through four. The vertex budget is held fixed so the same
exponent slack applies on every subset. For qx² ≤ p and x ≥ 1,
x(R(n,q) − n) ≤ R(n,p) since both nonlinear row exponents exceed 1/2.
The upper estimate is used only to control concentration. This argument
does not assert that the estimate is attained at half cutoff six.
The four caps use output averages. A uniform constant loss
independent of the ratio remains open.

[Concentration criterion](OnlineReachabilityPreservers/HalfSixRateCleaning.lean#L14)
· [Rate](OnlineReachabilityPreservers/HalfSixRateCleaning.lean#L84)
· [Scaling](OnlineReachabilityPreservers/HalfSixRateCleaning.lean#L102)
· [Fixed ratio](OnlineReachabilityPreservers/HalfSixRateCleaning.lean#L120)
· [Loss](OnlineReachabilityPreservers/HalfSixRateCleaning.lean#L176)
· [Any positive mass](OnlineReachabilityPreservers/HalfSixRateCleaning.lean#L183)
· [Indexed maximum](OnlineReachabilityPreservers/HalfSixRateCleaning.lean#L229)
· [Distinct maximum](OnlineReachabilityPreservers/HalfSixRateCleaning.lean#L250)

### Symmetric density test at the original averages

This is a replacement construction for the original-average cleaning
claims, independent of the proposed splitting proof. It uses the
bounded-mean slope theorem with every point of a digit box available.
The extra coordinate ∑ⱼ xⱼ(a−xⱼ) is at most ⌊ha²/4⌋. Its weighted
mean and the coordinate means imply the required norm identity.
The existing sphere argument is the constant-norm specialization.

At the rounded lower widths w = ⌈M/(4p)⌉ and d = ⌈M/(4n)⌉
choose a = d−1 in dimension one or a = ⌊√(d−1)⌋ in dimension two.
The bounds on the two moduli and 8pw, 8nd ≤ 3M above the linear
threshold imply both budget inequalities. The strict examples
distinguish two sufficient numerical tests only.
The unrestricted cleaning and half-to-full comparison remain open.

[Weighted variance](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L26)
· [Modulus](OnlineReachabilityPreservers/LiftedBoxRows.lean#L86)
· [Regular rows](OnlineReachabilityPreservers/LiftedBoxRows.lean#L139)
· [Original caps](OnlineReachabilityPreservers/LiftedBoxRows.lean#L151)
· [Two choices](OnlineReachabilityPreservers/LiftedBoxRows.lean#L183)
· [Symmetric bound](OnlineReachabilityPreservers/LiftedBoxRows.lean#L259)
· [Literal paths](OnlineReachabilityPreservers/LiftedBoxRows.lean#L286)
· [Indexed paths](OnlineReachabilityPreservers/LiftedBoxRows.lean#L302)
· [Strict examples](OnlineReachabilityPreservers/LiftedBoxRows.lean#L323)

### Original-average witnesses in every digit dimension

The lifted block realizes the powers
\(n^{2/(h+2)}p^{h/(h+1)}\) directly at the starting averages.
For rounded widths w,d ≥ 2 the least alphabet gives a modulus Q
with Qʰ ≤ hʰ w^(h(h+1)) d^(h+2). Use 8pw, 8nd ≤ 3M and raise
the two budget tests to power h. For e = (h+1)(h+2) this needs
hʰ(3M)^e ≤ 8^e n^(2h+2) p^(h(h+2)). Since h·3^(h+1) ≤ 4^(h+1),
a factor two works in every dimension. The explicit h=3 family
uses a larger permissible modulus w¹⁴ to attain exact counts.
The proof leaves open whether all half maxima admit such a witness.

[Larger modulus](OnlineReachabilityPreservers/LiftedBoxRows.lean#L126)
· [Alphabet](OnlineReachabilityPreservers/LiftedBoxPower.lean#L12)
· [Power bound](OnlineReachabilityPreservers/LiftedBoxPower.lean#L84)
· [Third dimension](OnlineReachabilityPreservers/LiftedBoxPower.lean#L128)
· [Range](OnlineReachabilityPreservers/LiftedBoxPower.lean#L178)
· [Uniform factor](OnlineReachabilityPreservers/LiftedBoxPower.lean#L181)
· [Literal input](OnlineReachabilityPreservers/LiftedBoxPower.lean#L197)
· [Indexed input](OnlineReachabilityPreservers/LiftedBoxPower.lean#L213)
· [Exact half maximum](OnlineReachabilityPreservers/LiftedBoxPower.lean#L233)

### Half cutoff six on whole intervals of path budgets

Fix an integer t ≥ 1 and 4^t ≤ n ≤ 4^(t+1). Consider the 3t−2
intervals [2^j, 2^(j+1)) for t+1 ≤ j ≤ 4t−2. Count an interval only
when **every integer p in it** admits constant retention at the output
averages for an exact half-six maximum. For either path convention
separately, the number g of counted intervals satisfies 17t ≤ 88 + 9g.
Thus the lower limit of the fraction of counted intervals is at least
17/27. This counts intervals equally and gives no such fraction by
number of individual budgets. The two conventions can count different
intervals.

The witness has at most n vertices and p paths. It retains between
1/(18·768000·272) and 1 times the maximum mass and satisfies all four
factor-four bounds at its own averages. In the literal version both the
maximizer and the witness consist of distinct nonempty simple paths.
The indexed version allows empty rows and repetitions.

Here is the counting argument. If every q-row subset of a maximizer
of mass M has at most 16M/17 mass, for p/4 ≤ q ≤ p, discard rows longer
than 4M/p. At most q rows are discarded. The remaining M/17 or more
lies beneath a cap giving at most eight relevant dyadic classes after
the short-row cutoff. A single class retains at least M/272 and the
existing row-mean theorem applies. Hence at a failing budget some
q-row subset has more than 16M/17 mass. Restriction preserves arrival
order and distinctness. Since (17/16)^10 < 2, the tenth power of the
maximum grows by at most two at this step.

Start at b = 2^t rows, where Lemma 27 bounds mass by 32n. In each
counted interval take the left endpoint. Otherwise take any failing
budget in that interval. Consecutive choices increase by a factor of at
most four. At a counted interval the factor is at most two, so two
subsets of the preceding size cover the rows. This bounds the increase
in the tenth power by 2^10. For m intervals the last mass is at least
b·2^m and its tenth power is at most 2^(m+9g)·(32n)^10. Substitution
gives the claimed count. All budgets used satisfy the exact literal
capacity bound. This partial result for Lemma 23 leaves arbitrary
budgets and the original-average bounds open.

[Input conventions](OnlineReachabilityPreservers/HalfSixBands.lean#L81)
· [Witness](OnlineReachabilityPreservers/HalfSixBands.lean#L87)
· [Quarter-budget test](OnlineReachabilityPreservers/HalfSixBands.lean#L13)
· [Doubling](OnlineReachabilityPreservers/HalfSixBands.lean#L162)
· [Slow growth](OnlineReachabilityPreservers/HalfSixBands.lean#L183)
· [Whole interval](OnlineReachabilityPreservers/HalfSixBands.lean#L206)
· [Counted indices](OnlineReachabilityPreservers/HalfSixBands.lean#L210)
· [Successive choices](OnlineReachabilityPreservers/HalfSixBands.lean#L216)
· [General count](OnlineReachabilityPreservers/HalfSixBands.lean#L255)
· [Explicit fraction bound](OnlineReachabilityPreservers/HalfSixBands.lean#L284)

### Constant retention at selected budgets for every cutoff

Fix a cutoff k ≥ 2. Choose either half or full bridge exclusion. In a
rectangle of positive budgets choose the pair (n,p) that maximizes
M^e/(np), where M is the maximum mass of simple indexed rows at that
pair. Call this a record. For each fixed integer e ≥ 2, a record admits
output-average cleaning with a constant depending only on e. If M > ep,
every maximizing row has length at least two and the maximizer is
literal as well. The cleaned family can then be made literal.

For every integer r ≥ 1 and w ≥ 10816 r^11 there is such a pair with
n,p ≤ w^6 and M ≥ 13 r^6 w^6. The lifted construction supplies an
all-size full-free competitor of mass at least w^7/8. At e = 12 the
record beats its normalized score. Since M ≤ np, cancellation gives
(w^7/8)^12 ≤ M^11 w^12. The output retains at least
1/(18·25600·4·(2·4^11)^2) of M. The pair and the witness may depend
on the exclusion rule and on k. Both input averages can grow without
bound.

To see why a record cleans well, restrict its incidence set to any
subset T, preserving the row order. For either coordinate with budget N
and occupied support of size a in T, we have |T|^e N ≤ M^e a.
Consequently the fibers above 4^(e−1) times the mean carry at most
M/4. Remove both upper tails. On the remainder maximize the cube of
the mass divided by the product of the two occupied support sizes.
The previous upper caps bound the extra loss. Trimming both tails
again gives the two upper caps needed for the incidence extraction.
A separate one-row deletion estimate gives M ≤ ep times each row length.

This handles selected pairs for Lemma 23 at the output averages.
With full exclusion the reference mass is the full maximum. Lemma 39
as printed asks for full exclusion relative to the half maximum.
That comparison and the general prescribed-budget claims remain open.

[`ProjectionPowerBound`](OnlineReachabilityPreservers/PowerProjection.lean#L12)
· [`projection_power_tail`](OnlineReachabilityPreservers/PowerProjection.lean#L17)
· [`two_power_tail_trim`](OnlineReachabilityPreservers/PowerProjection.lean#L76)
· [`exists_cubic_projection_optimum`](OnlineReachabilityPreservers/PowerProjection.lean#L119)
· [`weak_uniform_cubic_refinement`](OnlineReachabilityPreservers/PowerProjection.lean#L145)
· [`power_bound_uniform_extraction`](OnlineReachabilityPreservers/PowerProjection.lean#L164)
· [`power_restrict_incidences`](OnlineReachabilityPreservers/PowerProjection.lean#L184)
· [`PowerBudgetRecord`](OnlineReachabilityPreservers/PowerProjection.lean#L226)
· [`power_record_projections`](OnlineReachabilityPreservers/PowerProjection.lean#L231)
· [`power_record_cleaning`](OnlineReachabilityPreservers/PowerProjection.lean#L271)
· [`exists_power_budget_record`](OnlineReachabilityPreservers/PowerProjection.lean#L315)
· [`power_minimum_fiber`](OnlineReachabilityPreservers/PowerProjection.lean#L372)
· [`power_record_row_floor`](OnlineReachabilityPreservers/PowerProjection.lean#L404)
· [`power_record_literal_cleaning`](OnlineReachabilityPreservers/PowerProjection.lean#L431)
· [`exists_large_power_record`](OnlineReachabilityPreservers/PowerProjection.lean#L459)
· [`all_cutoffs_large_record_cleaning`](OnlineReachabilityPreservers/PowerRecordExamples.lean#L31)

### One logarithm at every cutoff

Let M be the positive mass of any indexed family of simple paths
satisfying the chosen bridge exclusion. Set L = 1 + ⌊log₂ M⌋.
There is a family within both budgets preserving that exclusion and
retaining at least M/(25600·1024·L), with all four factor-four bounds
at the output averages. At an exact feasible literal maximum and
cutoff k ≥ 2 the same conclusion holds with distinct nonempty rows
and an additional factor 18 in the denominator. This improves the
general squared-logarithm dependence for half cutoffs from seven on.
The smaller constants in earlier special cases still apply.

The key quantity for copying a block is its mean on each side. For a
set S of incidences, call an endpoint low if its load is at most eight
times its side's mean. If fewer than a quarter of the incidences have
a low endpoint on each respective side, restrict to the incidences
with both endpoints high. At least half survive and each occupied
support shrinks by a factor of at least eight. This improves both
means. Repeat until one low side accounts for at least a quarter.

Call that side rows, and let p and n be the current support sizes.
On the retained incidences take one dyadic class of column degrees
at least half their mean. Its mass m is at least |S|/(8L). If it
occupies B columns then |S|B ≤ 8mn. Maximize K³/(ab) within this
class, with K incidences on a rows and b columns. The three bounds

- m³ab ≤ K³pB from optimality,
- Kp ≤ 8|S|a from the row cap, and
- KB ≤ 2mb from the column class

give ma ≤ 64Kp and mb ≤ 64Kn. Trim the two upper tails of the cubic
optimum. This retains at least half its mass and both means are now
at least the original means divided by 1024L. If either mean is
small the linear construction suffices. Otherwise the factor-four
extraction followed by disjoint copies proves the stated bound.

This is an output-average result. It still loses a logarithm. Full
inputs here use their own mass, so the half-to-full comparison in the
printed Lemma 39 is separate.

[`exists_output_caps_from_weak_incidence_means`](OnlineReachabilityPreservers/DensityRectanglePathCleaning.lean#L126)
· [`LogBlockDensity`](OnlineReachabilityPreservers/SingleLogProjection.lean#L156)
· [`exists_log_density_block`](OnlineReachabilityPreservers/SingleLogProjection.lean#L279)
· [`regularization_list_output_average_single_log`](OnlineReachabilityPreservers/SingleLogCleaning.lean#L59)
· [`localOrderExtremal_output_average_single_log`](OnlineReachabilityPreservers/SingleLogCleaning.lean#L84)
· [`localOrderDistinctExtremal_output_average_single_log`](OnlineReachabilityPreservers/SingleLogCleaning.lean#L100)

### A single cleaned family for a rectangle of exact budgets

Fix a cutoff k ≥ 2 and choose either half or full exclusion. For
positive integers r and w with w ≥ 10816r¹¹, there are n and p between
13r⁶ and w⁶ such that one distinct nonempty output works for **every**
integer pair (N,P) in [2n,3n] × [p,2p]. Its four bounds use its own
averages. Its mass is at least the indexed maximum divided by
6·18·25600·4·(2·4¹¹)² and at most the literal maximum at each pair.
Both maxima are at least 13r⁶w⁶. Thus the same conclusion with that
factor holds under either input convention.

Start with the dense record at (n,p). Keep one complete copy and
P − p rows of a second copy on disjoint vertices in the inherited
order. This supplies a distinct input at the new budgets. For the
upper bound partition any larger input by path index modulo two and
vertex index modulo three. Each of the six incidence sets fits in
the original budgets after restriction and relabeling. Their masses
sum to the mass of the input. This leaves the unrestricted choice of
budgets open. The full case compares with the full maximum, so the
printed half benchmark in Lemma 39 remains a separate question.

[`two_copy_literal_extension`](OnlineReachabilityPreservers/PowerRecordBoxes.lean#L13)
· [`six_rectangle_mass_bound`](OnlineReachabilityPreservers/PowerRecordBoxes.lean#L81)
· [`all_cutoffs_large_cleaning_boxes`](OnlineReachabilityPreservers/PowerRecordBoxes.lean#L118)

### A positive fraction of scales at every cutoff

Fix k ≥ 2 and either half or full exclusion. Among j = 0,…,m, let g
count the scales n = 2ʲ where a single distinct output works for every
pair of integer budgets n ≤ P ≤ N ≤ 2n. Here N counts vertices and P
counts paths. Require the four bounds at the output averages and a
retention denominator of 4·18·25600·4·(2·2²⁴)². Then m ≤ 294 + 11g.
In particular the lower limiting fraction of scales is at least 1/11.
The count gives equal weight to each scale. The result applies to the
exact indexed and literal maxima under the chosen exclusion rule.

When P ≤ N, replace every row of length below two by its own singleton.
This creates no comparison. Duplicate longer rows would violate cutoff
two, so the indexed maximum is attained by a literal family. To extend
from (n,n) to the whole triangle, pad the indexed competitor, convert
to distinct paths, and bound larger inputs by four incidence rectangles.

For the growth argument, increase both budgets by a factor C. Let B
be the earlier indexed maximum. Any set of incidences occupying at most
the earlier budget on one side has mass at most CB, by dividing the other
side into C residue classes. If the larger mass M is at least 4CB, each
tail above C times the occupied mean has mass at most M/4. After removing
both tails, cubic refinement and a second trim give constant retention
depending only on C.

Take C = 2²⁴. At a failing scale j ≥ 24 the maximum is at most 2²⁶
times that at j − 24. At a successful scale it is at most four times
that at j − 1. Thus the twelfth power at j = m is at most
2^(13m + 11g + 253), using the area bound below scale 24.
At j = 6t for t ≥ 3 the lifted construction gives mass at least
2^(7t − 3). Comparing powers and rounding down to a
multiple of six gives the claim. Arbitrary prescribed budgets remain
open, as does the half-to-full comparison printed in Lemma 39.

[`scaled_rectangle_mass_bound`](OnlineReachabilityPreservers/DiagonalGrowth.lean#L20)
· [`simultaneous_growth_extraction`](OnlineReachabilityPreservers/DiagonalGrowth.lean#L139)
· [`simultaneous_growth_cleaning`](OnlineReachabilityPreservers/DiagonalGrowth.lean#L177)
· [`indexed_maximum_literal_of_le`](OnlineReachabilityPreservers/DiagonalBands.lean#L19)
· [`DiagonalCleaningBand`](OnlineReachabilityPreservers/DiagonalBands.lean#L74)
· [`diagonal_band_of_growth`](OnlineReachabilityPreservers/DiagonalBands.lean#L86)
· [`diagonalCleaningBands`](OnlineReachabilityPreservers/DiagonalBands.lean#L113)
· [`diagonal_growth_account`](OnlineReachabilityPreservers/DiagonalBands.lean#L125)
· [`many_diagonal_cleaning_bands`](OnlineReachabilityPreservers/DiagonalBands.lean#L179)

### Filling the exact path budget and covering both sides of the diagonal

At every feasible exact budget with n positive and cutoff k ≥ 2,
the indexed maximum is at most five times the literal maximum.
Fix the same half or full exclusion rule on both sides. More precisely,
if s ≤ n and p ≤ s + max(2(s−1), ⌊s²/4⌋), a distinct nonempty family
retains at least the fraction (n−s)/n of any indexed input mass.

Keep up to n−s vertices of largest degree, then discard rows of length
below two. The remaining rows are distinct by cutoff two. Fill the missing
slots with a disjoint family on unused vertices excluding full bridges
of every size. Each new row contributes at least the mass of one discarded
row. Concatenating the two arrival orders preserves half exclusion because
any bridge lies in one summand. Taking s = ⌊3n/4⌋ costs at most a factor
four when the capacity test holds. Otherwise n² ≤ 8p, and the cutoff-two
second moment gives M ≤ 5p. Every feasible literal input has mass at least p.

Each counted diagonal scale n = 2ʲ ≥ 12 now gives one distinct cleaned
output for **all** 2n ≤ N ≤ 4n and n ≤ P ≤ 4n. The square [2n,4n]² lies
inside this rectangle. The exact input at (n,n) fits with at least n
vertices left for at most 3n extra paths. Sixteen incidence rectangles
give the upper bound, multiplying the triangle's denominator by sixteen.
Discarding the first four indices leaves the lower limiting fraction
of scales at least 1/11. The four caps use output averages. The proof
does not compare the half maximum to a full-free output in Lemma 39.

[`finSumListRows_half`](OnlineReachabilityPreservers/LiteralCompletion.lean#L15)
· [`literal_completion`](OnlineReachabilityPreservers/LiteralCompletion.lean#L54)
· [`literal_mass_of_reserve`](OnlineReachabilityPreservers/LiteralCompletion.lean#L82)
· [`literal_mass_five`](OnlineReachabilityPreservers/LiteralCompletion.lean#L153)
· [`diagonal_band_to_square`](OnlineReachabilityPreservers/LiteralCompletion.lean#L198)

### A two-budget estimate for the half benchmark in Lemma 39

Fix any cutoff k ≥ 4 and positive vertex and path budgets n,p for
which a literal half-free system exists. Write H for its exact maximum
mass, with the last-arc ordering convention. There is a family of
distinct nonempty simple paths within both budgets excluding full
bridges of every size. With T its mass, one absolute C gives

\[
  T\le H\le C\min\{n^{3483/25000},p^{5/37}\}T .
\]

The four factor-four bounds use the output averages. The vertex
exponent is 0.13932, below the earlier 7/50 with vanishing slack,
and the path exponent is about 0.13514. This is still a polynomial
loss. The printed constant-factor comparison remains open.

Choose one iteration of Theorem 38 with a ≥ 27/37 and
b ≥ 14017/20000. The latter threshold lies strictly below the
limiting cubic root. Compare the two nonlinear terms to the maximum
of n, p and the lattice rates in dimensions one, two and three.
Taking logarithms gives linear inequalities in log n and log p.
For the first term use a ≥ 27/37 when n ≤ p² and the linear n
bound otherwise. For the second use b ≥ 14017/20000 when p ≤ n²
and the linear p bound otherwise. Each comparison permits either
loss exponent, so one can take their minimum.

The lattice comparison first controls H by the indexed all-size
full maximum. Restrict that full input to exactly the smaller of
its mass and H before cleaning. Any set of that many incidences
suffices, since projection and padding preserve full exclusion.
This step ensures T ≤ H even if the indexed full maximum exceeds
the literal half maximum. The existing all-size cleaning and
distinct-path transfer then cost a factor of 9414.

[`three_lattice_rates_le_full`](OnlineReachabilityPreservers/HalfFullLatticeComparison.lean#L250)
· [`halfFullLoss`](OnlineReachabilityPreservers/TwoBudgetComparison.lean#L12)
· [`indexed_half_to_full_two_budget`](OnlineReachabilityPreservers/TwoBudgetComparison.lean#L86)
· [`full_subfamily_exact_mass`](OnlineReachabilityPreservers/TwoBudgetComparison.lean#L128)
· [`half_to_full_two_budget`](OnlineReachabilityPreservers/TwoBudgetComparison.lean#L147)
· [`literal_half_maximum_two_budget`](OnlineReachabilityPreservers/TwoBudgetComparison.lean#L187)

### Cutoff three at every aspect ratio and one theorem for all cutoffs

Let a = max(n,p), b = min(n,p). At every feasible positive pair
of literal half-three budgets, a distinct nonempty full-three
witness fits both budgets and meets the four bounds at its own
averages. Write H for the exact half maximum and T for the output
mass. Then T ≤ H and

\[
 H \le 4967424\min\{a^{1/15}, b^{1/9}\} T .
\]

Lean states the two inequalities using integer powers. The constant
is 704·18·392. Earlier constant-factor estimates on special ranges
remain stronger there.

Let M be the indexed full-three maximum and z = 64M. The balanced
prime moment construction at a prime just above the cube root of
b gives b⁴ ≤ z³. The quadratic construction at a prime just above
the fifth root of a gives either a⁶ ≤ z⁵ or a²b⁵ ≤ z⁵. In both
arguments the field family can exceed the budgets. Partition its
incidences into rectangles fitting the target budgets, preserving
both orders in each restriction. Combining with a,b ≤ z gives
(ab)¹⁰ ≤ a z¹⁵ and (ab)⁶ ≤ b z⁹. The half-three cubic or linear
bound finishes the comparison with M. Cap the full family at H
before applying output-average cleaning and the distinct-path transfer.

For every k ≥ 2 one absolute C now gives
T ≤ H ≤ C min(n^(3483/25000), p^(5/37)) T with full exclusion
through k. Use equality of the exclusions at two, the ninth-power
bound at three and the all-size full construction from four on.
The printed constant-factor bound in Lemma 39 remains open.

[`full_three_balanced_scale`](OnlineReachabilityPreservers/ThirdBudgetComparison.lean#L28)
· [`full_three_quadratic_scale`](OnlineReachabilityPreservers/ThirdBudgetComparison.lean#L68)
· [`full_three_controls_half_three`](OnlineReachabilityPreservers/ThirdBudgetComparison.lean#L131)
· [`literal_half_three_maximum_two_budget`](OnlineReachabilityPreservers/ThirdBudgetComparison.lean#L194)
· [`literal_half_maximum_uniform_comparison`](OnlineReachabilityPreservers/ThirdBudgetComparison.lean#L259)

### Original averages at dense maxima for every cutoff from three on

Fix half or full exclusion and k ≥ 3. Given integers r ≥ 64 and w ≥ 129
with w² ≥ 2⁹⁰r¹¹, some exact budgets n,p ≤ w⁶ have a maximum H ≥ rw⁶.
Both original averages are at least r. A maximizing indexed family is
itself distinct and nonempty. A distinct family within the two budgets
retains between H/8 and H incidences with every degree between H/(4n)
and 4H/n and every length between H/(4p) and 4H/p.

Among pairs with M > 8(n+p), maximize M¹⁰/(np)³, where M is the
indexed maximum at that pair. The all-size construction at scale w
supplies at least w⁷/8 incidences. Comparing scores and using
H³ ≤ 1024(np)² gives w⁶⁸ ≤ 2⁹⁰H¹¹. In particular H ≥ 32(n+p).

For a set of a rows out of N = p, or a vertices out of N = n,
write T for its incidence count. If 4T > H the restriction still
beats the linear threshold. Its score gives T¹⁰N³ ≤ H¹⁰a³.
Weighted arithmetic and geometric means give 30TN ≤ 7HN + 117Ha.
Apply this to the fibers above the integer cap ⌊4H/N⌋, which is
at least 3.9H/N. The excess costs at most H/4 on each side, including
the case 4T ≤ H. Removing any one short row would improve the score,
so every row has length at least two. Cutoff two then gives distinctness.
The half-mass clipping theorem finishes the proof.

This selects the budgets. It does not prove the result at prescribed
budgets. In full mode H denotes the full maximum, leaving the half
benchmark of the printed Lemma 39 open.

[`DenseScoreRecord`](OnlineReachabilityPreservers/DenseScore.lean#L12)
· [`dense_score_stripes`](OnlineReachabilityPreservers/DenseScore.lean#L82)
· [`dense_score_clipping`](OnlineReachabilityPreservers/DenseScore.lean#L100)
· [`dense_score_frozen`](OnlineReachabilityPreservers/DenseScore.lean#L165)
· [`large_dense_score_frozen`](OnlineReachabilityPreservers/DenseScoreExamples.lean#L89)

### Prescribe the vertex count and count ranges of path budgets

Fix full exclusion through k ≥ 3, and let r ≥ 40 be an integer. For
**every** n ≥ 2⁴⁶r⁹ some exact path count q ≤ n admits a literal
maximizer of the indexed full maximum H ≥ rn. A distinct nonempty
family within both budgets retains between H/104 and H incidences.
Its four factor-four bounds use the original H/n and H/q.
One can prescribe a ceiling p ≤ n on q if p⁴ ≥ 2⁴⁶n³r⁹.

For r ≥ 64 let g count the different indices ⌊log₂ q⌋ attained by
such successful q ≤ p. Then

\[
 p^4 \le 2^{46}n^3r^9\,2^{11g}.
\]

Taking p = n gives n ≤ 2⁴⁶r⁹ 2¹¹ᵍ. For fixed r, the lower limiting
fraction of dyadic indices is at least 1/11. Each counted interval
contains at least one successful path count. These results compare
full exclusion with the full maximum. They leave both prescribed
budgets and the half benchmark of Lemma 39 open.

If trimming at the length cap costs at most 7H/15, full vertex
splitting and peeling give the desired witness. Otherwise the rows
above the cap have mass T and count a with T⁶q > H⁶a. Indeed the
opposite inequality would imply 120Tq ≤ 55Hq + 400Ha by weighted
arithmetic and geometric means. This bounds the clipping loss even
after rounding. Descending to a rows increases the score H¹²/q².
The cubic bound keeps the mass above the target. The initial score
comes from the symmetric lattice construction. In the counting proof,
r ≥ 64 forces q ≥ 64 at each success. The heaviest ⌊q/2⌋ rows carry at least
32H/65. Their score exceeds the old score divided by 2¹¹ and their
dyadic index strictly decreases.

### Whole rectangles at the original averages

For k ≥ 3 and r ≥ 64 count an index ⌊log₂ q⌋ only if some q ≤ p
at that index works for **every** exact vertex count from n to
⌊33n/32⌋ and every path count from q to ⌊33q/32⌋. For each pair
the full maximum is at least rn and a distinct witness retains
at least 1/104 of it with all four bounds at that pair’s original
averages. The maximizers and witnesses may vary across the rectangle.

For 33p ≤ 32n the same inequality p⁴ ≤ 2⁴⁶n³r⁹ 2¹¹ᵍ holds for this
stricter count g. At p = ⌊n/2⌋ and n ≥ 2 this gives n ≤ 2⁵³r⁹ 2¹¹ᵍ.
Thus even with this requirement the lower limiting fraction of
indices is at least 1/11. The rectangles use the full maximum.
The theorem does not prescribe a particular path count or give
the half-to-full comparison in Lemma 39.

Suppose clipping fails at a larger pair with t rows and mass M.
For the a overlong rows of mass T, the sharper bound
32⁷T⁶t > 33⁷M⁶a follows by weighted arithmetic and geometric means.
Otherwise 150Tt ≤ 70Mt + 575Ma, contradicting loss above 7M/15.
Keeping the heaviest n vertices preserves at least 32T/33 incidences.
Six powers of 33/32 pay for this restriction and one pays for t/q.
The resulting smaller row budget strictly improves the sixth-power
score at the original vertex count. Repeating the descent gives the
whole rectangle, and the same halving argument counts the indices.

[`sixth_gain_of_length_excess`](OnlineReachabilityPreservers/FixedVertexFrozen.lean#L41)
· [`FullFrozenAt`](OnlineReachabilityPreservers/FixedVertexFrozen.lean#L72)
· [`full_frozen_by_row_descent`](OnlineReachabilityPreservers/FixedVertexFrozen.lean#L85)
· [`fixed_vertex_seed`](OnlineReachabilityPreservers/FixedVertexFrozen.lean#L141)
· [`full_frozen_fixed_vertex`](OnlineReachabilityPreservers/FixedVertexFrozen.lean#L185)
· [`full_frozen_every_large_vertex`](OnlineReachabilityPreservers/FixedVertexFrozen.lean#L201)
· [`FullFrozenBox`](OnlineReachabilityPreservers/FixedVertexBox.lean#L11)
· [`full_frozen_box_descent`](OnlineReachabilityPreservers/FixedVertexBox.lean#L133)
· [`fullFrozenBands`](OnlineReachabilityPreservers/FixedVertexBands.lean#L12)
· [`fullFrozenBoxBands`](OnlineReachabilityPreservers/FixedVertexBands.lean#L18)
· [`full_frozen_growth_account`](OnlineReachabilityPreservers/FixedVertexBands.lean#L115)
· [`full_frozen_box_growth`](OnlineReachabilityPreservers/FixedVertexBands.lean#L125)
· [`full_frozen_band_count`](OnlineReachabilityPreservers/FixedVertexBands.lean#L135)
· [`full_frozen_many_bands`](OnlineReachabilityPreservers/FixedVertexBands.lean#L150)
· [`full_frozen_box_count`](OnlineReachabilityPreservers/FixedVertexBands.lean#L158)
· [`full_frozen_many_boxes`](OnlineReachabilityPreservers/FixedVertexBands.lean#L173)

### Original averages across rectangles for both exclusion rules

Fix k ≥ 3 and either half or full exclusion. For integers r ≥ 512
and w ≥ 129 with w² ≥ 2⁹⁰r¹¹ there are n,p between r and w⁶ such that
every integer pair

\[
 257n/256 \le N \le 129n/128,\qquad p \le P \le 129p/128
\]

admits an exact literal maximum H ≥ rw⁶. A distinct nonempty output
within those budgets has mass between H/8 and H. Its degree and
length bounds use the original H/N and H/P. The two modes can select
different rectangles and compare with their own maxima. This leaves
the half benchmark for a full output in Lemma 39 open.

Take a dense score record at (n,p) with mass M. The cubic estimate
and M ≥ 256p give n² ≥ 16384p. The new vertices can therefore
accommodate P−p additional rows in a disjoint family. In particular
the new literal maximum H is at least M.

Consider an incidence subset of mass T > H/4 supported on a values
of one coordinate with budget B, either N or P. Trim each coordinate
to the old budget. Keep the heaviest vertex labels, then the heaviest
rows among the retained incidences. The retained fraction
is at least (128/129)², enough to stay above the linear threshold.
The old score inequality implies
128²³ T¹⁰ B³ ≤ 129²³ H¹⁰ a³. The twenty powers come from trimming
and the other three from scaling B. Weighted arithmetic and geometric
means give 200TB ≤ 49HB + 780Ha. Thus clipping at ⌊4H/B⌋ costs at
most H/4 on each side. The half-mass clipping theorem then applies.

[`near_record_clipping`](OnlineReachabilityPreservers/DenseScoreBox.lean#L126)
· [`LiteralFrozenAt`](OnlineReachabilityPreservers/DenseScoreBox.lean#L159)
· [`near_literal_record`](OnlineReachabilityPreservers/DenseScoreBox.lean#L187)
· [`literal_frozen_large_rectangles`](OnlineReachabilityPreservers/DenseScoreBox.lean#L219)

### Frequency of original-average rectangles

Fix either exclusion rule, k ≥ 3 and 512 ≤ r ≤ 2ᵗ. Call a scale i
successful if there are n,p ≥ r with 2ⁱ⁻¹ < max(n,p) ≤ 2ⁱ such that
every integer pair in the preceding rectangle admits the stated
distinct cleaning with retention 1/8 and its own literal maximum
H ≥ r·2ⁱ. Both coordinate intervals contain integers since n,p ≥ 512.
If g counts successful scales from 0 through j, then

\[
 j \le 270+33t+54g.
\]

This gives lower density at least 1/54 for fixed r. It does not
prescribe which coordinate is larger, the aspect ratio, or the
individual budgets. The comparison stays within one exclusion rule.

For indexed mass M > 8(n+p) with n,p ≤ 2ʲ, maximize the score
M²⁰/(np)⁶ over dense systems in the budget square. At the selected
record with mass A and budgets v,q the cubic bound gives score
at most 2³⁰ A¹¹. If A ≤ r·2ʲ this pays for the score immediately.
Otherwise both budgets exceed r. If both fit the preceding square,
use induction there. Otherwise scale j is successful by the rectangle
theorem. Pass to indexed maxima at a = ⌈v/2⌉ and b = ⌈q/2⌉. Four
stripes cover all incidences, so the smaller maximum is at least A/4
and still exceeds 8(a+b). Since a/v,b/q ≤ 257/512, the score
costs a factor at most 4²⁰(257/512)¹² ≤ 2²⁹. The induction thus
bounds the score by 2^(30+11j+18g) r¹¹. For j > 100 use the
full-exclusion seed at n=p=2ʲ, admissible also in half mode.
Its mass is at least (2ʲ)^(7/6)/8. Cubing the score comparison
and cancelling gives 2ʲ ≤ 2^(270+54g) r³³ as claimed.

[`dense_selection`](OnlineReachabilityPreservers/DenseScoreExamples.lean#L10)
· [`DenseFrozenScale`](OnlineReachabilityPreservers/DenseScoreBands.lean#L14)
· [`denseFrozenScales`](OnlineReachabilityPreservers/DenseScoreBands.lean#L20)
· [`dense_frozen_score_bound`](OnlineReachabilityPreservers/DenseScoreBands.lean#L103)
· [`dense_frozen_many_scales`](OnlineReachabilityPreservers/DenseScoreBands.lean#L179)

### Half cutoff six with a sublogarithmic loss

Let M > 0 be the mass of any simple indexed half-six-free family on
n labels with p rows. For M ≥ max(n,p), put L = ⌊M/p⌋ and

\[
 t=1+\lfloor\sqrt{\lfloor\log_2\lfloor n/L\rfloor\rfloor}\rfloor,
 \qquad r=1500t,\qquad
 F=768000\cdot12r\cdot2(1+\lfloor\log_2(144r)\rfloor).
\]

Within the original budgets there is a half-six-free output of mass K
with M ≤ FK and K ≤ M. All four factor-four bounds hold at the
**output averages**. Below max(n,p), the linear construction already
suffices. The theorem uses natural division and logarithm, both total
in Lean. At an exact feasible distinct nonempty maximum, a distinct
nonempty witness has loss at most 18F. This improves the inverse-density
single-logarithm bound asymptotically, with large constants. Neither constant
retention nor the four bounds at the original averages follow here.

First repair opposite intersections and shared departures, retaining
at least M/10. Set W = L·2^(tu) for u from 0 to t−1. Each repaired
row of length d can choose u so d/L < 2^(tu+t) and either u=0
or W ≤ d. Consider the score level of each occupied endpoint at widths W and L. If
the coarse level exceeds one, the two scores differ by at least
2^(tu) in units of fine blocks. The fine level then lies in
[tu+1,tu+t]. Thus two coarse classes and t fine classes cover the
row. Summing, the best common width with an independent level
choice per active row captures at least 1/(3t) of the repaired mass.
At widths above L only rows of length at least W contribute.

Pack each chosen class, retaining at least a fiftieth. The total
number of slots times W is at most 6M, since a row uses at most
2(1+⌊d/W⌋) slots when active and zero otherwise. The slots number
at most 12p. Take a subset of at most p in order, retaining at least
1/12 of their mass. With A its mass and q its size, 2qW/A ≤ 144r.
A dyadic class above half the new mean therefore loses at most
2(1+⌊log₂(144r)⌋). Apply the controlled-row theorem to finish.

[`halfSix_fine_or_coarse_level`](OnlineReachabilityPreservers/HalfSixScaleChoice.lean#L24)
· [`halfSix_choose_width`](OnlineReachabilityPreservers/HalfSixScaleChoice.lean#L103)
· [`halfSix_sample_at_width`](OnlineReachabilityPreservers/HalfSixScaleSample.lean#L12)
· [`halfSixRootLoss`](OnlineReachabilityPreservers/HalfSixRootLog.lean#L38)
· [`regularization_list_output_average_half_six_root_log`](OnlineReachabilityPreservers/HalfSixRootLog.lean#L45)
· [`localOrderExtremal_output_average_half_six_root_log`](OnlineReachabilityPreservers/HalfSixRootLog.lean#L142)
· [`localOrderDistinctExtremal_output_average_half_six_root_log`](OnlineReachabilityPreservers/HalfSixRootLog.lean#L157)

### Half cutoff six with square-root logarithmic loss

The extra logarithm from the preceding sampling argument can be
removed. Keep M, n, p and t as above. At the **output averages**
the new loss for a positive indexed input is

\[
  768000\cdot16000t\cdot4\cdot32100.
\]

This applies in particular to an indexed maximum. At a feasible exact
distinct nonempty maximum, requiring distinct nonempty output paths
costs at most a further factor of 18. These are large constants. The
improvement is asymptotic in the inverse density. Constant retention
and unrestricted cleaning at the original averages remain open.

**Counting only the selected positions.** On a repaired row of length
d let m endpoints belong to one gap class with gap in [g,2g) in units
of L-blocks. Keep the larger offset class and cut between position
and arc blocks, as before. For the remaining positions U use the grid

\[
 f(x)=\lfloor x/(Lg)\rfloor+
      \lfloor |\{u\in U:u<x\}|/L\rfloor .
\]

Both terms increase weakly, so equality of grid values forces agreement
in both coordinates. Each grid cell contains at most L positions of U.
Select again using position and return-score grid values. When they
agree, group by position. When the two sets of values are disjoint,
split each return-score bin by rank into groups of size at most L.
Either way each group fixes the coarse return block and hence the
coarse arc block. This retains at least m/50 in
at most ⌊d/(Lg)⌋ + 2⌊m/L⌋ + 1 slots.

**Choosing a common width.** On each row, two options with target
masses C and F satisfy d ≤ 2C + tF. A short row with ⌊d/L⌋ < 2ᵗ
can be taken whole at a dyadic upper width, with F = 0. Otherwise
use the earlier coarse and fine cover. Take the largest of the two
coarse classes and the largest of the t fine classes. Here g ≥ t
for the fine option and d ≥ Lt. The number of slots times their
width is at most 4(d+L) + 2C for the first option and
2⌊d/t⌋ + 2F for the fine option.

The repaired mass H is at least M/10. If H ≤ 2t∑F, take the fine
option everywhere. Otherwise ∑C ≥ M/40. Group the first options
by their at most 2t width indices. Their total overhead is at most
8M. Some group has target at least M/(320t) and overhead at most
640 times its target. Otherwise, for every group with target X and
overhead Y, we would have 640·320t X ≤ 640M + 320t Y, contradicting
the two totals after summation.

**One common length.** In either case, concatenate pieces in parent
order. The mass A is at least M/(16000t), and the slot count times
width W is at most 32100A. Pieces shorter than ⌈W/64200⌉ carry at
most A/2. Trim the others to that length and take the smaller of p and
the remaining count in arrival order. Since A ≤ M ≤ 2pW this keeps
at least A/128400. The controlled-row
theorem supplies the remaining factor 768000.

[`halfSix_sparse_tags`](OnlineReachabilityPreservers/HalfSixSparseBins.lean#L59)
· [`halfSix_compressed_grid`](OnlineReachabilityPreservers/HalfSixSparseBins.lean#L98)
· [`SparseGapPack`](OnlineReachabilityPreservers/HalfSixSparseGap.lean#L11)
· [`halfSix_sparse_gap`](OnlineReachabilityPreservers/HalfSixSparseGap.lean#L118)
· [`ChargedRowPack`](OnlineReachabilityPreservers/HalfSixWidthPair.lean#L12)
· [`ChargedRowPack.empty`](OnlineReachabilityPreservers/HalfSixWidthPair.lean#L21)
· [`halfSixWidth`](OnlineReachabilityPreservers/HalfSixWidthPair.lean#L46)
· [`halfSixWidth_ge`](OnlineReachabilityPreservers/HalfSixWidthPair.lean#L50)
· [`halfSix_width_pair`](OnlineReachabilityPreservers/HalfSixWidthPair.lean#L160)
· [`halfSix_charged_selection`](OnlineReachabilityPreservers/HalfSixWidthSelection.lean#L84)
· [`halfSix_capacity_trim`](OnlineReachabilityPreservers/HalfSixCapacityTrim.lean#L47)
· [`halfSixSqrtLoss`](OnlineReachabilityPreservers/HalfSixSqrt.lean#L13)
· [`regularization_list_output_average_half_six_sqrt_log`](OnlineReachabilityPreservers/HalfSixSqrt.lean#L114)
· [`localOrderExtremal_output_average_half_six_sqrt_log`](OnlineReachabilityPreservers/HalfSixSqrt.lean#L128)
· [`localOrderDistinctExtremal_output_average_half_six_sqrt_log`](OnlineReachabilityPreservers/HalfSixSqrt.lean#L143)

### One half-six witness for every row subset and cap

For positive budgets n and p and M ≥ max(n,p), choose the largest
mass K ≤ M of any simple indexed half-six-free family within budget satisfying
all four bounds at its **output averages**. The linear construction
ensures K ≥ max(n,p). Write

\[
 F(j)=768000\cdot16000\cdot4\cdot32100
 (1+\lfloor\sqrt{j}\rfloor).
\]

Take any simple indexed half-six-free competitor on at most n vertices
and at most p rows. For any subset of b of its rows and any integer
length cap D, let A be the sum of the b lengths truncated to D,
further capped at M. The same witness satisfies

\[
 A \le K F\left(\left\lfloor\log_2
   \left\lfloor D/\lfloor A/b\rfloor\right\rfloor\right\rfloor\right).
\]

Division by zero and the logarithm of zero return zero here, as in Lean.
Restrict in arrival order and take prefixes. If necessary erase more
incidences to get exactly A. In the square-root argument only the
actual maximum row length needs bounding by D. Applying it to this
restriction proves the comparison by maximality of K.

When bD ≤ BA the bound simplifies to A ≤ K F(⌊log₂(2B)⌋).
For instance, consider a competitor of mass at most M. Select the
b longest rows and cap at the length of the u-th longest, where
1 ≤ u ≤ b ≤ Bu. This pays for the entire mass of ranks u+1 through b
plus u copies of the cap. The arrival order stays fixed.

For a competitor of mass M and positive B, if every set of fewer than p/B rows
carries at most M/2, cap at ⌊BM/p⌋. At least M/2 survives. Thus
M ≤ 2K F(⌊log₂(4B)⌋). For M > 64 max(n,p) the cubic estimate on
each subset gives this spread with
\(B=1+\lfloor\sqrt{262144(np)^2/M^3}\rfloor\).
The linear baseline handles the remaining range.

When p ≤ n² a distinct nonempty output of mass H ≤ M can replace
the indexed witness with 18H in place of K. At a feasible exact
literal maximum M this yields the simultaneous comparisons and
the cubic bound with the same output. These are approximations to
Lemma 23. The general constant and original-average claims stay open.

[`halfSix_width_pair_local`](OnlineReachabilityPreservers/HalfSixWidthPair.lean#L100)
· [`halfSix_charged_selection_local`](OnlineReachabilityPreservers/HalfSixWidthSelection.lean#L40)
· [`regularization_list_output_average_half_six_sqrt_log_capped`](OnlineReachabilityPreservers/HalfSixSqrt.lean#L19)
· [`HalfSixProfile`](OnlineReachabilityPreservers/HalfSixProfile.lean#L13)
· [`halfSix_universal_profile`](OnlineReachabilityPreservers/HalfSixProfile.lean#L55)
· [`halfSix_distinct_profile`](OnlineReachabilityPreservers/HalfSixProfile.lean#L88)
· [`halfSixLevelLoss`](OnlineReachabilityPreservers/HalfSixProfileBounds.lean#L12)
· [`halfSixLevelLoss_mono`](OnlineReachabilityPreservers/HalfSixProfileBounds.lean#L14)
· [`HalfSixProfile.subset`](OnlineReachabilityPreservers/HalfSixProfileBounds.lean#L22)
· [`HalfSixProfile.occupancy`](OnlineReachabilityPreservers/HalfSixProfileBounds.lean#L56)
· [`HalfSixProfile.rank_window`](OnlineReachabilityPreservers/HalfSixProfileBounds.lean#L76)
· [`HalfSixProfile.spread`](OnlineReachabilityPreservers/HalfSixProfileBounds.lean#L102)
· [`HalfSixProfile.cubic`](OnlineReachabilityPreservers/HalfSixProfileBounds.lean#L144)
· [`halfSix_literal_maximum_profile`](OnlineReachabilityPreservers/HalfSixProfileBounds.lean#L173)

### Reducing the path budget at half cutoff six

Suppose a single profile at mass ceiling M gives comparisons with K.
For an indexed witness K is its mass. For the distinct witness use
18 times its mass. Take any simple indexed half-six-free input of mass
A ≤ M on n labels and p rows. For integers q,B ≥ 0 with p ≤ B(q+1),
one common prefix length D leaves at most q nonempty suffixes. Their
mass is at least

\[
 A-F(\lfloor\log_2(2B)\rfloor)K,
\]

where F is the level loss above. In particular any upper bound on
the mass at at most q rows also bounds A after adding that error.

Take the least D for which at most q lengths exceed D. If D is
positive, at least q+1 lengths reach D. The deleted mass U therefore
satisfies pD ≤ BU, also true at D = 0. The profile occupancy bound
applied to these prefixes gives the error. The suffixes inherit the
exclusion rule in the original arrival order.

Let R(n,p) be the limiting Theorem 38 expression with its vanishing
exponent slack. For one uniform positive coefficient c and every
positive integer t, use B = t² and q = ⌊p/t²⌋. Applying Theorem 38
to the surviving suffixes gives

\[
 tA \le c(tn + R(n,p)) + tF(\lfloor\log_2(2t^2)\rfloor)K.
\]

For A > 0 and n ≤ K, take t = ⌈2cR(n,p)/A⌉ + 1. Then
A ≤ 2(c + F(⌊log₂(2t²)⌋))K. For large R/A this replaces logarithmic
growth in the rate ratio by square-root logarithmic growth.
The witness uses its output averages. Neither the rate ratio nor
the resulting loss is known here to be uniformly bounded.

[`HalfSixProfile.suffixes`](OnlineReachabilityPreservers/HalfSixBudgetDrop.lean#L13)
· [`HalfSixProfile.budget`](OnlineReachabilityPreservers/HalfSixBudgetDrop.lean#L58)
· [`halfSix_profile_tradeoff`](OnlineReachabilityPreservers/HalfSixBudgetDrop.lean#L83)
· [`halfSix_profile_at_rate`](OnlineReachabilityPreservers/HalfSixBudgetDrop.lean#L117)

### Constant retention at full cutoff seven

For any indexed family of simple paths of positive mass M excluding
full bridges through seven, there is a family within both budgets
with mass between M/9800 and M and all four factor-four bounds at
the **output averages**. At an exact feasible maximum over distinct
nonempty simple paths the output can also be distinct and nonempty,
with retention at least M/176400. Both statements compare full
exclusion with full exclusion. The original averages are handled below. The
comparison with the half maximum printed in Lemma 39 remains open.

First prune opposite intersections, keeping at least half the mass
with at most one intersection between distinct rows. For each remaining
incidence (P,x), find the earliest point of P reachable from x by
two comparisons on rows other than P. Allow x itself as an additional
candidate. Fix one minimizing choice and, for a nontrivial return, its
two row labels. All choices precede the next deletions.

Apply the equal-or-cut lemma to incidences twice, each time comparing
their own row label to one of the two chosen labels. This keeps at
least a twenty-fifth. For every surviving nontrivial choice neither
leg belongs to a row with any surviving incidence.

Suppose a directed triangle survives with y → x on P, x → z on Q and
z → y on T. Unique intersections force three distinct rows. The
two-step returns around this triangle witness that the chosen landing
u from y on T is no later than z, and the landing v from z on Q is
no later than x. Follow the two chosen returns in the original pruned
family, inserting u → z on T and v → x on Q whenever strict. This
competes with P from y to x while avoiding P. Its length is at most
six. No length at most five is possible by full exclusion and unique
intersections.

Thus the walk is y,a,u,z,b,v,x. A shortest competing walk of length
six repeats a row at steps i and i+3 for some i ∈ {0,1,2}, counting
from zero. For i = 0 that row shares y and z with T. For i = 2 we
would have T = Q. For i = 1 the repeated row orders v before a before
u. The walk v → u → z then competes with Q from v to z, also impossible.

The surviving family therefore has no directed comparison triangle.
The property passes to every restriction of vertices and rows. Any
shortest competing six-step walk would give a triangle from the two
intervening steps and the repeated row. Thus the ordinary splits on
each restriction preserve full exclusion through seven.

The retained mass K is at least M/50. For M ≤ 25 max(n,p) use the
linear construction. Otherwise set H = max(K,⌈M/25⌉). Then H is at least
both budgets, K ≤ H ≤ 2K, and M ≤ 25H. The rectangle cleaning theorem
returns at least H/392. The distinct-path transfer costs a further
factor of 18.

[`SevenReturn`](OnlineReachabilityPreservers/FullSevenLanding.lean#L12)
· [`exists_seven_landing`](OnlineReachabilityPreservers/FullSevenLanding.lean#L18)
· [`seven_two_cuts`](OnlineReachabilityPreservers/FullSevenLanding.lean#L46)
· [`fullSeven_forbid_two_landings`](OnlineReachabilityPreservers/FullSevenReturnTriangle.lean#L13)
· [`exists_full_seven_triangle_cut`](OnlineReachabilityPreservers/FullSevenTriangleCut.lean#L23)
· [`NoDirectedComparisonTriangle.noWalkSeven`](OnlineReachabilityPreservers/FullSevenConstant.lean#L11)
· [`full_seven_rectangle_core`](OnlineReachabilityPreservers/FullSevenConstant.lean#L34)
· [`regularization_list_output_average_full_seven`](OnlineReachabilityPreservers/FullSevenConstant.lean#L69)
· [`localOrderExtremal_output_average_full_seven`](OnlineReachabilityPreservers/FullSevenConstant.lean#L103)
· [`localOrderDistinctExtremal_output_average_full_seven`](OnlineReachabilityPreservers/FullSevenConstant.lean#L118)

### Square-root logarithmic loss at full cutoff eight

Let M be the positive mass of an indexed simple full-eight-free
family on n vertices and p rows. Put L₀ = ⌊⌊M/31250⌋/p⌋ and
t = 1 + ⌊√⌊log₂ ⌊n/L₀⌋⌋⌋. In the linear case Lean uses its total
natural division and logarithm, with division by zero and log₂ 0 both
returning zero. A full-eight-free family within both budgets satisfies
the four factor-four bounds at its own averages. Its mass H satisfies

    H ≤ M ≤ 31250 · 16 · 3200t · (4 · 6420) · H.

At a feasible exact maximum of distinct nonempty simple paths the
output can also be distinct and nonempty at a further cost of 18.
This improves the order of the previous logarithmic loss as the ratio
grows. The river bypass below removes the loss at output averages.
Original averages and the printed half maximum in Lemma 39 remain open in general.

For M ≤ 31250 max(n,p) use the linear construction. Otherwise prune
opposite intersections and remove directed comparison triangles as at
cutoff seven. The full-eight property passes to sublists. On each row
P and starting point x, choose the earliest point of P reached by
three comparisons off P, allowing x itself as an alternative. Apply
the two-label selection twice to separate surviving rows from all
three chosen legs. The resulting mass K is at least M/(50 · 625).
Score x by the greatest surviving position index in its row at or
before its chosen landing, defaulting to zero.

Enclose pieces of each row in disjoint contiguous intervals. A new
bridge would give a competing walk of exactly seven steps avoiding
the river parent. Some parent P repeats, and the only possible gap
is four. Write u → x and y → v for the two steps on P. The intervening
three steps force score(x) ≤ index(y). The repeated steps descend in the row,
so v precedes u and the self choice at u gives the other inequality
immediately. If a nontrivial landing from u were strictly before v,
its return followed by a step to v would shorten five steps to at
most four, still avoiding the river. Thus
index(v) ≤ score(u). It suffices to prevent these two inequalities
from holding together across different pieces of P.

Set L = ⌊K/p⌋. Short rows fit whole at one of t dyadic widths. For
a longer row choose W = L · 2^(tu) with 1 ≤ u < t and length below
W · 2^t. An index and its score either lie in the same W-block,
lie in adjacent blocks, or differ by one of t dyadic ranges when
measured in L-blocks. The first two cases use width W. For a range
[g,2g), grouping by g consecutive L-blocks gives a shift of one or
two. Keep the larger class and separate source blocks from target
blocks by a directed cut. This prevents the forbidden inequalities.
Split within source blocks at width L, charging rounding only once
per coarse block. Common width selection and capacity trimming give
the displayed bound.


[`EightReturn`](OnlineReachabilityPreservers/FullEightLanding.lean#L12)
· [`exists_eight_landing`](OnlineReachabilityPreservers/FullEightLanding.lean#L18)
· [`OtherRowWalk.replace_five`](OnlineReachabilityPreservers/FullEightLanding.lean#L49)
· [`landingRank`](OnlineReachabilityPreservers/FullEightLanding.lean#L88)
· [`landingRank_le`](OnlineReachabilityPreservers/FullEightLanding.lean#L91)
· [`le_landingRank`](OnlineReachabilityPreservers/FullEightLanding.lean#L104)
· [`triangle_free_repeat_gap`](OnlineReachabilityPreservers/FullEightLandingOrder.lean#L11)
· [`EightRanked`](OnlineReachabilityPreservers/FullEightLandingOrder.lean#L32)
· [`exists_eight_ranked`](OnlineReachabilityPreservers/FullEightLandingOrder.lean#L41)
· [`LandingSeparated`](OnlineReachabilityPreservers/FullEightLandingOrder.lean#L108)
· [`EightRanked.split`](OnlineReachabilityPreservers/FullEightSplit.lean#L11)
· [`LandingPack`](OnlineReachabilityPreservers/FullEightLandingPack.lean#L12)
· [`LandingPack.empty`](OnlineReachabilityPreservers/FullEightLandingPack.lean#L19)
· [`landing_same_block`](OnlineReachabilityPreservers/FullEightLandingPack.lean#L68)
· [`landing_gap_block`](OnlineReachabilityPreservers/FullEightLandingPack.lean#L95)
· [`landing_width_pair`](OnlineReachabilityPreservers/FullEightLandingWidth.lean#L32)
· [`landing_select`](OnlineReachabilityPreservers/FullEightCapacity.lean#L12)
· [`fullEight_capacity_trim`](OnlineReachabilityPreservers/FullEightCapacity.lean#L54)
· [`EightRanked.assemble`](OnlineReachabilityPreservers/FullEightAssemble.lean#L10)
· [`fullEightSqrtLoss`](OnlineReachabilityPreservers/FullEightSqrt.lean#L12)
· [`regularization_list_output_average_full_eight_sqrt_log`](OnlineReachabilityPreservers/FullEightSqrt.lean#L18)
· [`localOrderExtremal_output_average_full_eight_sqrt_log`](OnlineReachabilityPreservers/FullEightSqrt.lean#L69)
· [`localOrderDistinctExtremal_output_average_full_eight_sqrt_log`](OnlineReachabilityPreservers/FullEightSqrt.lean#L84)

### Full cutoff seven at the original averages with controlled intersections

Suppose the simple indexed input has positive budgets n,p and mass
M ≥ max(n,p). For full exclusion through seven, if distinct rows
meet at most once, there is a full-seven-free output of mass in
[M/14,M] within the budgets. The four factor-four caps use **M/n
and M/p**, even if the output is smaller. With distinct nonempty
input the output may also be taken distinct and nonempty.

More generally, if sublists with the intersection property retain
at least 6M/7, the indexed conclusion holds with M/294. In particular
the M/294 conclusion holds for indexed or distinct nonempty input
if some natural number w satisfies n < (w+1)w² and M ≥ 7wn.
The opposite-link graph has at most wn edges by the depth-three
bound, so pruning gives the required sublists. None of these
statements assumes that a maximum necessarily satisfies the
intersection or density test. The unrestricted original-average result
appears below. The half-maximum comparison remains open.

**Counting triangles.** Fix a row and a vertex on it. Among returns
using two comparisons off the row, choose the earliest landing on
the row, also permitting the starting point. Record both row labels.
Consider a directed triangle y → x on P, x → z on Q, z → y on T.
The choice from y on T lands at u no later than z by steps on A,B.
The one from z on Q lands at v no later than x by steps on C,D.

Either (A,B) = (P,Q) or (C,D) = (T,P). Indeed, B and C cannot be P
by unique intersections. If D = P, its intermediate point b lies
on P. If b precedes y or follows y, one of the steps z → y and
z → b competes with a two-step walk, unless C = T. If b = y then
C = T by unique intersections. If A = P but B differs from Q, the
first intermediate point a must precede x, since otherwise x → z
has a competing walk of at most three steps. Now if D differs from
P, the walk a → u → z → b → v → x, skipping equalities, competes
with a → x on P in at most five steps. The case where all four
labels avoid P follows from the earlier two-landing argument.

By rotation at least two of the three terminal incidences identify
the triangle. Each such incidence determines its three row labels
and hence all six incidences by unique intersections. With N
different six-element sets this gives 2N ≤ M. Pair intersecting sets
until the remaining sets are disjoint. Delete one common incidence
per pair and one per remaining set. At most M/6 sets remain, so the
cost is at most (N + M/6)/2 ≤ M/3. The original-average packing
theorem now applies at two-thirds retention. Starting with a 6/7
subfamily instead gives 4/7, where the same packing inequality
holds with factor 294.

**Local version.** It suffices that sublists meeting pairwise at most
once contain all six incidences of every triangle on three distinct
rows. There is no size requirement on these sublists. Write K for
their mass. If 7K ≥ 6M, apply the large-subfamily result. Otherwise
the erasure inside the sublists costs at most K/3 ≤ 2M/7. Apply this
same deletion to the original family. Any remaining distinct-row
triangle would lift to the original input and hence to the sublists,
contradicting the erasure. Synchronized splitting handles the
remaining opposite intersections. The M/294 guarantee holds for
indexed and distinct nonempty input. This test allows arbitrary
overlap away from the specified triangle incidences.

[`Route`](OnlineReachabilityPreservers/FullSevenForcedTurns.lean#L12)
· [`one`](OnlineReachabilityPreservers/FullSevenForcedTurns.lean#L15)
· [`pref`](OnlineReachabilityPreservers/FullSevenForcedTurns.lean#L22)
· [`finishStep`](OnlineReachabilityPreservers/FullSevenForcedTurns.lean#L36)
· [`clash`](OnlineReachabilityPreservers/FullSevenForcedTurns.lean#L43)
· [`fullSeven_forced_turn`](OnlineReachabilityPreservers/FullSevenForcedTurns.lean#L51)
· [`paired_cover`](OnlineReachabilityPreservers/FullSevenForcedCover.lean#L11)
· [`charged_cover`](OnlineReachabilityPreservers/FullSevenForcedCover.lean#L54)
· [`corners`](OnlineReachabilityPreservers/FullSevenForcedCharge.lean#L11)
· [`rotate`](OnlineReachabilityPreservers/FullSevenForcedCharge.lean#L14)
· [`distinct`](OnlineReachabilityPreservers/FullSevenForcedCharge.lean#L20)
· [`charge_function`](OnlineReachabilityPreservers/FullSevenForcedCharge.lean#L31)
· [`fullSeven_third_erasure`](OnlineReachabilityPreservers/FullSevenForcedErasure.lean#L10)
· [`regularization_list_frozen_full_seven_of_four_sevenths_triangle_free_mass`](OnlineReachabilityPreservers/FullSevenForcedFrozen.lean#L22)
· [`regularization_list_frozen_full_seven_of_unique_intersections`](OnlineReachabilityPreservers/FullSevenForcedFrozen.lean#L49)
· [`regularization_literal_frozen_full_seven_of_unique_intersections`](OnlineReachabilityPreservers/FullSevenForcedFrozen.lean#L63)
· [`regularization_list_frozen_full_seven_of_linear_core`](OnlineReachabilityPreservers/FullSevenForcedFrozen.lean#L81)
· [`regularization_list_frozen_full_seven_of_opposite_link_density`](OnlineReachabilityPreservers/FullSevenForcedDensity.lean#L11)
· [`regularization_literal_frozen_full_seven_of_opposite_link_density`](OnlineReachabilityPreservers/FullSevenForcedDensity.lean#L36)
· [`regularization_list_frozen_full_seven_of_linear_triangle_support`](OnlineReachabilityPreservers/FullSevenForcedSupport.lean#L14)
· [`regularization_literal_frozen_full_seven_of_linear_triangle_support`](OnlineReachabilityPreservers/FullSevenForcedSupport.lean#L61)

### Full cutoff seven when only triangles without a common corner need repair

Let the input consist of simple paths with full exclusion through
seven, positive budgets n,p and mass M ≥ max(n,p). The following
guarantees use **the original averages M/n and M/p**. In every
case the output has mass at most M, stays within both budgets and
has full exclusion through seven. Distinct nonempty input paths
can give distinct nonempty output paths at the same factors.

* A directed triangle on three different rows has a common corner
  if one of its three vertices belongs to all three rows. If every
  such triangle has a common corner, the output keeps at least M/8.
* If at most 2M/7 incidence deletions suffice to hit every triangle
  on three different rows without a common corner, keep at least
  M/232. The common-corner test uses the **input**, even when a
  deletion removes a corner from the third row.
* Call the triangles needing repair open. Suppose sublists containing
  the six incidences of every open triangle meet pairwise at most
  once. There is no size condition on the sublists. The output keeps
  at least M/294. If their mass K satisfies 7K ≥ 6M, use the preceding
  large-subfamily theorem. Otherwise the one-third erasure on the
  sublists hits all open triangles for cost ≤ K/3 ≤ 2M/7.

To see why the first case works, write the triangle as P from x to y,
Q from y to z, T from z to x. If z also lies on P, full exclusion
through two forces x before z before y on P. Each of the two
subintervals has an opposite comparison. Their endpoints stay in
order in the packed ranks, and mirrored cuts separate them exactly
when they separate the corresponding opposite pair. Thus the edge
on P stays together precisely when both other edges do. Any two
intact edges suffice to keep the third intact.

This reasoning can fail if we first delete and then inspect the
rows. The three rows [0,2,1], [1,2], [2,0] exclude bridges of every
size. Removing 2 on the first row turns their triangle into an open
one. This is a counterexample to inheritance of the test. It does
not disprove the cleaning conclusion.

Instead use the packed ranks of the original rows, count positions
only among surviving incidences and place a cut after each full
group of L = ⌊4M/p⌋ survivors that has a successor. Mirror those
cuts using the original opposite pairs. For surviving mass H there
are at most 2⌊H/L⌋ cuts in total. Every piece has length at most L,
and all surviving positions occur exactly once. Splitting therefore
keeps the original comparison argument and the smaller cut budget.
The unrestricted full-seven original-average guarantee is proved below.
The comparison to the printed half maximum in Lemma 39 remains open.

[`regularization_list_frozen_full_of_packed_blocks`](OnlineReachabilityPreservers/SynchronizedFullCleaning.lean#L108)
· [`regularization_list_frozen_full_of_safe_synchronized_splits`](OnlineReachabilityPreservers/SynchronizedFullCleaning.lean#L159)
· [`packedPathBlock_le_of_opposite`](OnlineReachabilityPreservers/FullSevenSynchronizedCenter.lean#L10)
· [`synchronized_center_iff`](OnlineReachabilityPreservers/FullSevenSynchronizedCenter.lean#L28)
· [`DirectedTrianglesHaveCommonCorner`](OnlineReachabilityPreservers/FullSevenSynchronizedCenter.lean#L54)
· [`OriginalCenter`](OnlineReachabilityPreservers/FullSevenOriginalCenter.lean#L10)
· [`packedPathPiece_fullFree_seven_of_original_center`](OnlineReachabilityPreservers/FullSevenOriginalCenter.lean#L15)
· [`packedPathPiece_fullFree_seven_of_common_corner`](OnlineReachabilityPreservers/FullSevenOriginalCenter.lean#L70)
· [`selected_rank_cuts`](OnlineReachabilityPreservers/FullSevenSurvivorCuts.lean#L10)
· [`survivorPiece`](OnlineReachabilityPreservers/FullSevenSurvivorPacking.lean#L11)
· [`survivorPiece_sum`](OnlineReachabilityPreservers/FullSevenSurvivorPacking.lean#L15)
· [`survivor_packing`](OnlineReachabilityPreservers/FullSevenSurvivorPacking.lean#L99)
· [`regularization_list_frozen_full_seven_of_common_corner`](OnlineReachabilityPreservers/FullSevenCommonCornerCleaning.lean#L12)
· [`regularization_literal_frozen_full_seven_of_common_corner`](OnlineReachabilityPreservers/FullSevenCommonCornerCleaning.lean#L34)
· [`regularization_list_frozen_full_seven_of_original_center_after_erasure`](OnlineReachabilityPreservers/FullSevenCommonCornerCleaning.lean#L51)
· [`regularization_literal_frozen_full_seven_of_original_center_after_erasure`](OnlineReachabilityPreservers/FullSevenCommonCornerCleaning.lean#L87)
· [`centerRows`](OnlineReachabilityPreservers/FullSevenCenterAudit.lean#L14)
· [`centerRows_fullFree`](OnlineReachabilityPreservers/FullSevenCenterAudit.lean#L21)
· [`centerRows_has_center`](OnlineReachabilityPreservers/FullSevenCenterAudit.lean#L24)
· [`centerRows_erasure_opens`](OnlineReachabilityPreservers/FullSevenCenterAudit.lean#L28)
· [`OpenTriangleSupport`](OnlineReachabilityPreservers/FullSevenOpenTriangleSupport.lean#L13)
· [`regularization_list_frozen_full_seven_of_linear_open_triangle_support`](OnlineReachabilityPreservers/FullSevenOpenTriangleSupport.lean#L21)
· [`regularization_literal_frozen_full_seven_of_linear_open_triangle_support`](OnlineReachabilityPreservers/FullSevenOpenTriangleSupport.lean#L67)

### Full cutoff seven with a budget for overlapping linear subfamilies

Assume simple paths, full bridge exclusion through seven, positive
budgets n,p and mass M ≥ max(n,p). If sublists of total length at
least 3M/5 retain only directed triangles on three distinct rows that
had a common corner in the original rows, one can keep at least
**M/48** with the four original-average caps. Total mass stays at
most M, both budgets hold and full exclusion through seven survives.

In the large-mass case let L = ⌊4M/p⌋. If surviving rows of length
at least L carry mass H, the number of cuts including mirrors is at
most 2B for B = ⌊H/L⌋. Keep every piece of these rows, at most 3B
pieces. The other rows absorb the trimming loss, leaving at least
27M/50 before splitting vertices. The degree crop and peeling fit
because 27/50 − (2/31)(27/50)² exceeds 1/2 + 1/48.

In particular, direct deletions hitting all originally open triangles
can cost up to 2M/5. More generally, use an initial deletion mask of size D and cover
each surviving originally open triangle by one of finitely many
families of sublists of the original rows, possibly including deleted
incidences. In each family two different rows share at most
one label. All three comparisons of the triangle must occur in the
same family. Charge total family mass S with multiplicity. The bound
**15D + 5S ≤ 6M** suffices, since each family costs at most a third
of its mass to break its triangles. One linear support with no prior
deletions always fits this budget if it covers every open triangle.
Both erasure and cover results transfer to distinct nonempty paths.
The direct deletion result below meets this budget for all inputs.
The comparison to the printed half maximum in Lemma 39 remains open.


For example, [4,0,1,2,5], [3,1,0], [2,3] have two open triangles.
For u = 0 and u = 1 separately take [u,2], [3,u], [2,3].
These two families count their four shared incidences twice. With
D = 0, S = 12 and M = 10 the budget holds with equality. A single
linear family cannot cover both triangles, since its first two rows
would share both 0 and 1. This illustrates the cover condition only.

[`survivor_packing_long`](OnlineReachabilityPreservers/FullSevenSurvivorPacking.lean#L48)
· [`trim_with_long_rows`](OnlineReachabilityPreservers/FullSevenHeavyTrim.lean#L46)
· [`packed_parent_count`](OnlineReachabilityPreservers/FullSevenHeavyPieces.lean#L12)
· [`survivor_parent_mass`](OnlineReachabilityPreservers/FullSevenHeavyPieces.lean#L26)
· [`regularization_list_frozen_full_seven_of_three_fifths`](OnlineReachabilityPreservers/FullSevenHeavyCleaning.lean#L11)
· [`regularization_list_frozen_full_seven_of_two_fifths_erasure`](OnlineReachabilityPreservers/FullSevenHeavyCleaning.lean#L81)
· [`regularization_literal_frozen_full_seven_of_two_fifths_erasure`](OnlineReachabilityPreservers/FullSevenHeavyCleaning.lean#L99)
· [`OpenTriangleCover`](OnlineReachabilityPreservers/FullSevenOpenCover.lean#L13)
· [`fullSeven_open_cover_erasure`](OnlineReachabilityPreservers/FullSevenOpenCover.lean#L23)
· [`regularization_list_frozen_full_seven_of_open_cover`](OnlineReachabilityPreservers/FullSevenOpenCover.lean#L68)
· [`regularization_literal_frozen_full_seven_of_open_cover`](OnlineReachabilityPreservers/FullSevenOpenCover.lean#L90)

### Full cutoff seven at the original averages without intersection restrictions

For positive n,p and simple indexed rows excluding full bridges
through seven, let M ≥ max(n,p) be their total length. There is a
full-seven-free family of mass in **[M/48,M]** on at most n labels
and at most p rows, with all four factor-four bounds at M/n and M/p.
Distinct nonempty rows can remain distinct and nonempty. The extremal
versions take M to be the corresponding **full** maximum, with
feasibility for the distinct version. The half maximum printed in
Lemma 39 is a separate comparison. That comparison, half cleaning
from six on and full cleaning from eight on remain open in general.

**Two forced sides.** An open directed triangle uses P from y to x,
Q from x to z and T from z to y, with three distinct rows and each
opposite corner absent. Any other label on T and P outside Q can
replace y. A transitive orientation would give a competing two-step
walk. The same argument works after rotation.

At (T,y), choose an open return y → a → u through two other rows
landing earliest on T. Record those two row indices. Do the same at
(Q,z). At least one record must be the indicated pair (P,Q) or
(T,P), respectively. Otherwise the two returns, joined by the
segments from u to z and from the second landing to x, would compete
with the step from y to x. The proof handles repeated rows explicitly.
For example, if the first return starts on P, it suffices to compete
with the shorter comparison from a to x. Repeated vertices can be
removed by deleting closed portions of the walk. Since y and z can
be replaced independently, at least one of these two records is
forced for **every** possible label on its side. Rotating gives at
least two whole forced sides.

**Coordinate the choices.** For each eligible incidence t = (T,y)
with record (P,Q), point it to f(t) = (P,y). Use the set of oriented
row pairs {(T,P),(P,Q),(Q,T)} as its key. Two eligible incidences
with equal key and label must coincide, since the label is missing
from the third row. Ineligible incidences have the empty key. Give
each key an independent fair bit. With two forced sides, distinguish
them by whether the next side is forced. With three, use ascent
versus descent in the row order. Either bit marks at least one forced
side, so deleting one endpoint of each marked eligible arrow hits
every originally open triangle.

**Two deletion rules.** The direct rule deletes marked eligible
sources. The second rule initially deletes all marked incidences.
Spare a marked eligible t only when f(t) is marked and a third bit
test succeeds. If f(t) is eligible and f(f(t)) differs from t, require
f(f(t)) to be unmarked. Otherwise use a separate fair bit and the
order of the endpoints, so at most one end of a two-cycle is spared.
In all cases the target stays deleted. Three distinct keys or two
keys and the extra bit make the saving probability exactly 1/8 per
eligible source. If C incidences are eligible, one copy of the first
rule and four of the second have total expected cost
C/2 + 4(M/2 − C/8) = 2M. A choice costing at most 2M/5 exists.
The original-center packing bound above now applies without any
assumption on pairwise intersections or a supplied cover.


[`Route`](OnlineReachabilityPreservers/FullSevenRainbowRoute.lean#L10)
· [`one`](OnlineReachabilityPreservers/FullSevenRainbowRoute.lean#L18)
· [`pref`](OnlineReachabilityPreservers/FullSevenRainbowRoute.lean#L29)
· [`clash`](OnlineReachabilityPreservers/FullSevenRainbowRoute.lean#L71)
· [`last`](OnlineReachabilityPreservers/FullSevenOpenTurnEnds.lean#L14)
· [`chain`](OnlineReachabilityPreservers/FullSevenOpenTurnEnds.lean#L19)
· [`compareOn`](OnlineReachabilityPreservers/FullSevenOpenTurnEnds.lean#L22)
· [`final_row`](OnlineReachabilityPreservers/FullSevenOpenTurnEnds.lean#L29)
· [`middle_row`](OnlineReachabilityPreservers/FullSevenOpenTurnEnds.lean#L39)
· [`start_before`](OnlineReachabilityPreservers/FullSevenOpenTurnEnds.lean#L49)
· [`open_forced_turn`](OnlineReachabilityPreservers/FullSevenOpenTurn.lean#L11)
· [`Corner`](OnlineReachabilityPreservers/FullSevenOpenSides.lean#L11)
· [`Open`](OnlineReachabilityPreservers/FullSevenOpenSides.lean#L14)
· [`Open.rot`](OnlineReachabilityPreservers/FullSevenOpenSides.lean#L25)
· [`Open.corner`](OnlineReachabilityPreservers/FullSevenOpenSides.lean#L28)
· [`Open.replace`](OnlineReachabilityPreservers/FullSevenOpenSides.lean#L31)
· [`Forced`](OnlineReachabilityPreservers/FullSevenOpenSides.lean#L48)
· [`exists_forced`](OnlineReachabilityPreservers/FullSevenOpenSides.lean#L51)
· [`one_bit`](OnlineReachabilityPreservers/FullSevenCoverBits.lean#L31)
· [`three_bits`](OnlineReachabilityPreservers/FullSevenCoverBits.lean#L35)
· [`Choices`](OnlineReachabilityPreservers/FullSevenCoverSavings.lean#L10)
· [`mark`](OnlineReachabilityPreservers/FullSevenCoverSavings.lean#L22)
· [`tie`](OnlineReachabilityPreservers/FullSevenCoverSavings.lean#L24)
· [`guardKey`](OnlineReachabilityPreservers/FullSevenCoverSavings.lean#L27)
· [`guardBit`](OnlineReachabilityPreservers/FullSevenCoverSavings.lean#L30)
· [`save`](OnlineReachabilityPreservers/FullSevenCoverSavings.lean#L33)
· [`guard_count`](OnlineReachabilityPreservers/FullSevenCoverSavings.lean#L44)
· [`keep_target`](OnlineReachabilityPreservers/FullSevenCoverSavings.lean#L62)
· [`direct`](OnlineReachabilityPreservers/FullSevenChoiceBound.lean#L11)
· [`economy`](OnlineReachabilityPreservers/FullSevenChoiceBound.lean#L13)
· [`paid`](OnlineReachabilityPreservers/FullSevenChoiceBound.lean#L17)
· [`exists_erasure`](OnlineReachabilityPreservers/FullSevenChoiceBound.lean#L38)
· [`cycleKey`](OnlineReachabilityPreservers/FullSevenOpenKeys.lean#L13)
· [`rotate_key`](OnlineReachabilityPreservers/FullSevenOpenKeys.lean#L15)
· [`color`](OnlineReachabilityPreservers/FullSevenOpenKeys.lean#L20)
· [`colors`](OnlineReachabilityPreservers/FullSevenOpenKeys.lean#L24)
· [`Eligible`](OnlineReachabilityPreservers/FullSevenOpenKeys.lean#L43)
· [`key`](OnlineReachabilityPreservers/FullSevenOpenKeys.lean#L46)
· [`at_label`](OnlineReachabilityPreservers/FullSevenOpenKeys.lean#L49)
· [`scheme`](OnlineReachabilityPreservers/FullSevenOpenKeys.lean#L64)
· [`fullSeven_open_erasure`](OnlineReachabilityPreservers/FullSevenOpenErasure.lean#L11)
· [`regularization_list_frozen_full_seven`](OnlineReachabilityPreservers/FrozenFullSevenCleaning.lean#L11)
· [`regularization_list_frozen_full_seven_distinct`](OnlineReachabilityPreservers/FrozenFullSevenCleaning.lean#L23)
· [`localOrderExtremal_frozen_full_seven`](OnlineReachabilityPreservers/FrozenFullSevenCleaning.lean#L36)
· [`localOrderDistinctExtremal_frozen_full_seven`](OnlineReachabilityPreservers/FrozenFullSevenCleaning.lean#L47)

### An eighth-root bound for half cutoff six at output averages

Take simple half-six-free paths with mass M at least both positive
budgets n,p. First prune opposite intersections as above. The pruned
rows meet pairwise at most once and have mass K ≥ M/2. Count unions
of incidence sets formed by a transitive triangle and a directed cycle
of three comparisons when they share a row or the terminal vertex of
the transitive triangle is a corner of the cycle. Count each union once,
even if it has several descriptions. Write E for this count.

For **any positive integer r with 2E ≤ r⁸ K**, there is a half-six-free
output within both budgets of mass between M/(1568r) and M with
the four bounds at its own averages. Distinct nonempty input can
give distinct nonempty output with denominator 28224r. This gives
constant retention if E/K is bounded. The following
scope check explains why the estimate alone leaves the general case open.

For d ≥ 1 take d triples [xᵢ,yᵢ], [xᵢ,0], [yᵢ,0] in this order,
then d triples [0,aⱼ], [aⱼ,bⱼ], [bⱼ,0]. All nonzero labels are
private to their triples. A simple competing path must stay within
one triple, since an excursion through another triple would repeat 0.
The only competing path uses xᵢ → yᵢ → 0, with final row later than
the direct row. Thus all half cutoffs hold. No pruning is needed and
K = 12d. The d² choices of a transitive triple and a directed cycle
give distinct unions at the common terminal 0, so E/K is unbounded.
This family illustrates a limitation of the counting estimate.
It is a mathematical scope check outside the Lean declarations below.

Each union has at least nine cells. Two consecutive cycle comparisons
cannot both lie in the six cells of the transitive triangle. Otherwise
they follow its two increasing steps and the remaining row of the cycle
would have to reverse the direct comparison, violating either the
intersection condition or the row order. At least one cycle row is new,
since intersections of two old rows are fixed. This contributes two
cells, and the other two steps contribute at least one more. The rows
[0,1], [0,2], [1,2,3], [3,0] attain nine and satisfy half exclusion
at all cutoffs.

Give the incidences independent uniform colors from r possibilities.
The first color contains K/r incidences in expectation, and at most
E/r⁹ whole unions in expectation. Delete one incidence per surviving
union. Some choice keeps at least K/(2r), hence at least M/(4r).
Apply the arrival-triangle repair and output-average cleaning theorem.

**Why the earlier full-seven argument cannot just lower its cutoff.**
The nine rows [3,0,1], [4,1,2], [5,2,0], [0,6], [6,5], [2,7],
[7,4], [1,8], [8,3] are full-six-free. The first three form an open
triangle, yet at all three corners every earliest open return uses a
different ordered pair of rows. There is a full bridge of size seven
from 0 to 1 via 6,5,2,7,4. This example has no mixed unions after
pruning. It limits the earliest-return argument alone and gives no
counterexample to either cleaning statement.


[`sixTurnRows`](OnlineReachabilityPreservers/FullSixOpenTurnAudit.lean#L16)
· [`sixTurnRows_fullFree`](OnlineReachabilityPreservers/FullSixOpenTurnAudit.lean#L27)
· [`EarliestOpenRecords`](OnlineReachabilityPreservers/FullSixOpenTurnAudit.lean#L39)
· [`earliestOpenRecords_exist`](OnlineReachabilityPreservers/FullSixOpenTurnAudit.lean#L44)
· [`sixTurnRows_miss_all`](OnlineReachabilityPreservers/FullSixOpenTurnAudit.lean#L60)
· [`sixTurnRows_not_fullSeven`](OnlineReachabilityPreservers/FullSixOpenTurnAudit.lean#L81)
· [`fiber`](OnlineReachabilityPreservers/HalfSixAvoidanceSample.lean#L9)
· [`average`](OnlineReachabilityPreservers/HalfSixAvoidanceSample.lean#L32)
· [`avoid`](OnlineReachabilityPreservers/HalfSixAvoidanceSample.lean#L70)
· [`TransitiveTriple`](OnlineReachabilityPreservers/HalfSixMixedCorners.lean#L13)
· [`LinearRows`](OnlineReachabilityPreservers/HalfSixMixedCorners.lean#L21)
· [`transitive_card`](OnlineReachabilityPreservers/HalfSixMixedCorners.lean#L27)
· [`transitive_step`](OnlineReachabilityPreservers/HalfSixMixedCorners.lean#L31)
· [`no_two_sides`](OnlineReachabilityPreservers/HalfSixMixedCorners.lean#L45)
· [`shared`](OnlineReachabilityPreservers/HalfSixMixedCorners.lean#L61)
· [`extra`](OnlineReachabilityPreservers/HalfSixMixedCorners.lean#L80)
· [`mixed_nine`](OnlineReachabilityPreservers/HalfSixMixedCorners.lean#L116)
· [`cells`](OnlineReachabilityPreservers/HalfSixMixedSample.lean#L10)
· [`mixedSets`](OnlineReachabilityPreservers/HalfSixMixedSample.lean#L16)
· [`mixedSets_large`](OnlineReachabilityPreservers/HalfSixMixedSample.lean#L22)
· [`mixedSets_cover`](OnlineReachabilityPreservers/HalfSixMixedSample.lean#L33)
· [`pruned_mixed_sample`](OnlineReachabilityPreservers/HalfSixMixedSample.lean#L45)
· [`regularization_list_output_average_half_six_of_mixed_count`](OnlineReachabilityPreservers/HalfSixMixedBound.lean#L9)
· [`regularization_literal_output_average_half_six_of_mixed_count`](OnlineReachabilityPreservers/HalfSixMixedBound.lean#L24)
· [`nineCellRows`](OnlineReachabilityPreservers/HalfSixMixedAudit.lean#L11)
· [`nineCellRows_sharp`](OnlineReachabilityPreservers/HalfSixMixedAudit.lean#L30)
· [`sixTurnRows_no_mixed_sets`](OnlineReachabilityPreservers/HalfSixMixedAudit.lean#L49)

### Half-six cleaning by sampling return intervals alone

For simple indexed paths of mass M ≥ max(n,p) with positive budgets and no half-bridge through size six, delete opposite intersections as above. Let K ≥ M/2 be the remaining mass. Count distinct incidence unions of a transitive triangle and a directed triangle with the following alignment on one common row. For a cycle step from w to u, a transitive arc lies strictly inside (w,u), or the direct row of the transitive triangle starts before w and ends strictly between w and u (using the endpoints of its direct comparison). Write F for the count. For every integer r ≥ 1 with 2F ≤ r¹¹K we obtain at least M/(12288000r) at output averages, within both budgets. The distinct nonempty version keeps M/(221184000r).

Split paths before controlling vertex degrees. Only this interval alignment needs to be excluded, so the terminal-only pairs in the preceding example contribute nothing. The two endpoint pairs on the common row are disjoint. Each other row of either triangle meets the common row at one of its own pair. Since two different rows meet at most once, the triangles share no incidence. Thus every forbidden union has exactly twelve cells. Sampling at rate 1/r and hitting surviving unions leaves mass H ≥ M/(4r). If H ≥ 2p, take p full blocks of length ⌊H/(2p)⌋, keeping at least H/4 before the degree bound. Otherwise the linear-mass construction suffices.

This is conditional. For example, put d disjoint pairs xᵢ,yᵢ in that order in the middle of one row R, preceded by all d labels wⱼ and followed by all d labels uⱼ. Add [xᵢ,zᵢ] before [yᵢ,zᵢ] and add [uⱼ,aⱼ], [aⱼ,wⱼ], with fresh labels for each gadget. Distinct rows meet at most once. A detour between the endpoints of a comparison on R avoids R and hence stays in one gadget. For any other direct row, both endpoints are in its gadget and leaving that gadget and returning would use R twice. In the transitive gadget the last arc follows the direct row in arrival order. In the cyclic gadget there is no forward detour. Hence K = 12d and F ≥ d² even for half-free input. This scope example is informal. The general constant-retention statement remains open.

[`interval_only_split`](OnlineReachabilityPreservers/HalfSixIntervalOnly.lean#L13)
· [`interval_uniform`](OnlineReachabilityPreservers/HalfSixIntervalOnly.lean#L39)
· [`interval_output`](OnlineReachabilityPreservers/HalfSixIntervalBound.lean#L9)
· [`Anchored`](OnlineReachabilityPreservers/HalfSixIntervalAnchor.lean#L11)
· [`Anchored.swap`](OnlineReachabilityPreservers/HalfSixIntervalAnchor.lean#L15)
· [`Anchored.disjoint`](OnlineReachabilityPreservers/HalfSixIntervalAnchor.lean#L21)
· [`anchor_first`](OnlineReachabilityPreservers/HalfSixIntervalAnchor.lean#L33)
· [`anchors`](OnlineReachabilityPreservers/HalfSixIntervalAnchor.lean#L46)
· [`intervalSets`](OnlineReachabilityPreservers/HalfSixIntervalSize.lean#L10)
· [`intervalSets_subset`](OnlineReachabilityPreservers/HalfSixIntervalSize.lean#L16)
· [`intervalSets_card`](OnlineReachabilityPreservers/HalfSixIntervalSize.lean#L28)
· [`intervalSets_hit`](OnlineReachabilityPreservers/HalfSixIntervalHit.lean#L10)
· [`regularization_list_output_average_half_six_of_interval_count`](OnlineReachabilityPreservers/HalfSixIntervalSample.lean#L9)
· [`regularization_literal_output_average_half_six_of_interval_count`](OnlineReachabilityPreservers/HalfSixIntervalSample.lean#L45)

### Sampling split bridges at arbitrary cutoffs

Fix half or full mode, k ≥ 2, positive n,p and simple indexed paths of mass M ≥ max(n,p). Form a finite collection E of **sets of original incidences**. Allow any rowwise sublists, any rectangle of labels and rows, and any two widths for the standard vertex and path splits. For every resulting forbidden bridge of size m ≤ k, record the original path and original vertex at both ends of each comparison. In half mode require the last arc to precede the direct path in the split order. Count equal sets just once, even across different split choices. The collection is defined extensionally and no efficient enumeration is claimed.

Every recorded set has exactly 2m elements. The split comparisons use distinct rows, and their two endpoints differ. The copies on a fixed original path project injectively because it is simple. Different blocks of that path are disjoint. These facts make the projection injective on incidences.

For any integer r ≥ 1 with

    2 ∑_{e ∈ E} r^(2k − |e|) ≤ M r^(2k − 1),

there is an output at its own averages within both budgets with mass between M/(392r) and M. For distinct nonempty input admissible in the given mode, distinct nonempty output retains M/(7056r). The indexed result even permits an input that was initially inadmissible. Sample each cell with probability 1/r. The expected number of surviving sets is at most M/(2r). Deleting one cell per surviving set leaves some choice with mass K ≥ M/(2r). Any later forbidden split bridge would have supplied a recorded set avoiding the deletions. Apply rectangle cleaning with benchmark min(M,2K), or the linear construction when this is at most max(n,p).

With pairwise intersections of size at most one, half-six-free inputs have only twelve-cell sets. Full-eight-free inputs with the same intersection bound and no directed comparison triangle have only sixteen-cell sets. In these cases the tests reduce to 2|E| ≤ M r¹¹ and 2|E| ≤ M r¹⁵ respectively. The half-six collection permits both splits including vertex copies, so the previous interval count for the paths-first argument need not agree with this count.

**Scope check outside Lean.** Both counts can grow at least quadratically in the mass. On one row R put all wⱼ, then consecutive pairs xᵢ,yᵢ, then all uⱼ, with i,j ranging from 1 to d. Use fresh labels throughout except for indicated identifications. For half-six use the preceding transitive and cycle example. For full-eight add [xᵢ,zᵢ], [zᵢ,hᵢ], [yᵢ,hᵢ] and [uⱼ,aⱼ], [aⱼ,bⱼ], [bⱼ,wⱼ]. The latter comprises directed diamonds and directed four-cycles, with no directed triangle. As above, a competitor for any one comparison must stay in its gadget, where no full bridge exists. Keep only wⱼ,xᵢ,yᵢ,uⱼ on R and the auxiliary paths for i,j. Use a vertex width at least p and path width two. The two blocks of R permit yᵢ → uⱼ → aⱼ → bⱼ → wⱼ → xᵢ → zᵢ → hᵢ against [yᵢ,hᵢ]. For half-six the walk is yᵢ → uⱼ → aⱼ → wⱼ → xᵢ → zᵢ against [yᵢ,zᵢ], with [xᵢ,zᵢ] earlier. This gives at least d² sets from mass 16d or 12d. These are limitations of the count test. The river bypass below gives uniform retention at full-eight for output averages. Uniform retention at half-six and the comparison in Lemma 39 remain open.

[`corner`](OnlineReachabilityPreservers/SplitBridgeCells.lean#L13)
· [`corner_mem`](OnlineReachabilityPreservers/SplitBridgeCells.lean#L19)
· [`corner_injective`](OnlineReachabilityPreservers/SplitBridgeCells.lean#L24)
· [`footprint`](OnlineReachabilityPreservers/SplitBridgeCells.lean#L32)
· [`footprint_card`](OnlineReachabilityPreservers/SplitBridgeCells.lean#L35)
· [`weighted_average`](OnlineReachabilityPreservers/WeightedCellSample.lean#L9)
· [`weighted_avoid`](OnlineReachabilityPreservers/WeightedCellSample.lean#L48)
· [`sourceCell`](OnlineReachabilityPreservers/SplitCellProjection.lean#L11)
· [`sourceCell_mem`](OnlineReachabilityPreservers/SplitCellProjection.lean#L15)
· [`sourceCell_one`](OnlineReachabilityPreservers/SplitCellProjection.lean#L27)
· [`splitSets`](OnlineReachabilityPreservers/SplitBridgeFamily.lean#L12)
· [`splitSets_size`](OnlineReachabilityPreservers/SplitBridgeFamily.lean#L22)
· [`splitSets_hit`](OnlineReachabilityPreservers/SplitBridgeFamily.lean#L29)
· [`splitProfileSmall`](OnlineReachabilityPreservers/SplitBridgeSample.lean#L11)
· [`splitProfile_core`](OnlineReachabilityPreservers/SplitBridgeSample.lean#L14)
· [`regularization_list_output_average_of_split_profile`](OnlineReachabilityPreservers/SplitBridgeSample.lean#L32)
· [`regularization_literal_output_average_of_split_profile`](OnlineReachabilityPreservers/SplitBridgeSample.lean#L62)
· [`splitSets_exact`](OnlineReachabilityPreservers/SplitProfileSizes.lean#L13)
· [`splitProfile_iff`](OnlineReachabilityPreservers/SplitProfileSizes.lean#L29)
· [`splitSets_half_six`](OnlineReachabilityPreservers/SplitProfileSizes.lean#L39)
· [`splitSets_full_eight`](OnlineReachabilityPreservers/SplitProfileSizes.lean#L56)

### Half-six cleaning with double logarithmic loss outside a mixed case

Take positive budgets n,p and simple half-six-free indexed paths of mass M ≥ max(n,p). Put L = ⌊M/p⌋, h(d) = ⌊log₂ ⌊log₂ ⌊d/L⌋⌋⌋ with log₂ 0 taken as zero, and t = h(n)+1. The output-average retention denominator is

    768000 · (16000t) · (4 · 32100).

For distinct nonempty input the distinct nonempty output costs a further factor of 18. The following sufficient condition is on the original paths. At each incidence (P,z) count it once if there are y before w before z on P such that y qualifies as an arc start for z and there is a two-step return from z to w off P ending on an earlier row. The two possible arrival tests for the transitive triangle are those of RowArcStart. If the count is at most M/20 the bound applies, however many witnesses each endpoint has.

**Sharper exception.** Repair by taking ordered sublists with pairwise intersections of size at most one, no shared departure and mass H ≥ M/10. Such a repair always exists. On each repaired row of length d, at endpoint z let a be the latest qualifying arc start index and b the latest early return landing index, both using zero as default. Put W = L · 2^(2^h(d)). An incidence is mixed when

    0 < a,    ⌊a/W⌋ < ⌊b/W⌋ = ⌊index(z)/W⌋.

It suffices that one such repair has at most H/2 mixed incidences. Every mixed endpoint supplies an original witness as above, since the positive maxima are attained and sublists preserve comparisons. The case in which every such repair has more than half mixed is unresolved by this test. The unconditional square-root-logarithmic estimate still applies. These bounds concern the output averages, leaving unrestricted constant retention and the original averages open.

**Two ways to pack.** Either a score is zero or both scores share a W-block, or both scores are in blocks strictly earlier than the position block, or the incidence is mixed. These alternatives may overlap. The ordering follows from the earlier return bound when b is positive. The first group uses the compatible-endpoint packing at width W. In the second group apply two cuts, each retaining at least a fifth, so selected positions avoid all selected arc blocks and all selected return blocks. If q = ⌊d/W⌋, the two earlier block numbers fit in q² ≤ ⌊d/L⌋ tags. A fine width-L packing by these paired tags costs at most another factor of five. Avoidance holds for each score separately, so either score spanning a comparison on a different piece is impossible.

If the second count totals at least M/40, use the fine width globally. Otherwise the compatible count totals at least M/40. There are at most t coarse widths and W ≤ d+2L. The charged selection lemma chooses one with target mass at least M/(320t) and total overhead at most 640 times its target. In either case, actual mass is at least the target divided by 50 and total slot capacity is at most 32100 times actual mass. Capacity trimming and degree regularization finish the proof.

[`missedScorePositions`](OnlineReachabilityPreservers/HalfSixPairedScores.lean#L11)
· [`paired_score_pack`](OnlineReachabilityPreservers/HalfSixPairedScores.lean#L53)
· [`gridLevel`](OnlineReachabilityPreservers/HalfSixSquareGrid.lean#L8)
· [`gridWidth`](OnlineReachabilityPreservers/HalfSixSquareGrid.lean#L10)
· [`gridWidth_bounds`](OnlineReachabilityPreservers/HalfSixSquareGrid.lean#L12)
· [`gridCommon`](OnlineReachabilityPreservers/HalfSixGridChoice.lean#L10)
· [`gridMissed`](OnlineReachabilityPreservers/HalfSixGridChoice.lean#L13)
· [`grid_common_pack`](OnlineReachabilityPreservers/HalfSixGridChoice.lean#L16)
· [`grid_missed_pack`](OnlineReachabilityPreservers/HalfSixGridChoice.lean#L34)
· [`grid_charged_selection`](OnlineReachabilityPreservers/HalfSixGridChoice.lean#L45)
· [`gridMixed`](OnlineReachabilityPreservers/HalfSixGridMixed.lean#L10)
· [`grid_split_cover`](OnlineReachabilityPreservers/HalfSixGridMixed.lean#L17)
· [`grid_credit`](OnlineReachabilityPreservers/HalfSixGridMixed.lean#L45)
· [`halfSixGridLoss`](OnlineReachabilityPreservers/HalfSixGridOutput.lean#L12)
· [`halfSix_grid_output`](OnlineReachabilityPreservers/HalfSixGridOutput.lean#L14)
· [`PersistentMixed`](OnlineReachabilityPreservers/HalfSixGridOutput.lean#L84)
· [`regularization_list_output_average_half_six_grid`](OnlineReachabilityPreservers/HalfSixGridOutput.lean#L92)
· [`regularization_literal_output_average_half_six_grid`](OnlineReachabilityPreservers/HalfSixGridOutput.lean#L113)
· [`orderedScorePairs`](OnlineReachabilityPreservers/HalfSixGridWitness.lean#L12)
· [`gridMixed_subset_orderedScorePairs`](OnlineReachabilityPreservers/HalfSixGridWitness.lean#L29)
· [`not_persistentMixed_of_few_pairs`](OnlineReachabilityPreservers/HalfSixGridWitness.lean#L50)

### Sampling groups of blocks to remove short crossed returns

Take simple indexed rows of total length M ≥ max(n,p), with both budgets positive. Assume the input excludes half bridges through six or full bridges through k ≥ 7, according to the chosen case. Split consecutively at width ⌊M/p⌋. In the half-six case test crossed returns of length at most two. For full exclusion up to k ≥ 7 use length at most k−5. A return runs from one piece to a different piece of the same row, landing strictly earlier in the original row. Its steps use distinct other parent rows.

* Count distinct landing pieces per starting incidence and sum over starts. If twice that count is at most rM for a positive integer r, the output-average retention denominator is 196608000r for half-six or 4096r for full exclusion. Distinct nonempty input and output cost an additional factor 18.
* More generally, group the pieces and list forbidden groups at each incidence, excluding its own group. For every return, some participating incidence must list the group of another participating incidence. Both endpoints of each step participate, as do the start and landing on the repeated row. Twice the sum of list sizes must be at most rM. Singleton groups and the landing lists give the first test.
* Independently select groups with probability 1/r. Keep an incidence if its group is selected and no listed group is selected. Expected retained mass is at least M/(2r). Accounting for the number of selected pieces times their common width gives a choice retaining at least M/(8r) with capacity at most eight times retained mass. The mask excludes every tested return before trimming.

These are sufficient tests for bounds at the output averages. No uniform bound on the required r is assumed in the unrestricted problems or proved here. The original-average and benchmark questions in Lemmas 23 and 39 remain separate.

[`count_hits`](OnlineReachabilityPreservers/BlockSampleFibers.lean#L10)
· [`count_pair`](OnlineReachabilityPreservers/BlockSampleFibers.lean#L20)
· [`survives`](OnlineReachabilityPreservers/BlockSampleFibers.lean#L25)
· [`count_survival`](OnlineReachabilityPreservers/BlockSampleFibers.lean#L29)
· [`expected_keep`](OnlineReachabilityPreservers/BlockSampleChoice.lean#L10)
· [`choose_groups`](OnlineReachabilityPreservers/BlockSampleChoice.lean#L26)
· [`full_capacity_trim`](OnlineReachabilityPreservers/FullCapacityTrim.lean#L10)
· [`masked`](OnlineReachabilityPreservers/BlockSamplePieces.lean#L11)
· [`mem_masked`](OnlineReachabilityPreservers/BlockSamplePieces.lean#L16)
· [`sample_pieces`](OnlineReachabilityPreservers/BlockSamplePieces.lean#L22)
· [`loss`](OnlineReachabilityPreservers/BlockSampleOutput.lean#L11)
· [`sample_output`](OnlineReachabilityPreservers/BlockSampleOutput.lean#L14)
· [`onReturn`](OnlineReachabilityPreservers/BlockSampleReturns.lean#L11)
· [`Charges`](OnlineReachabilityPreservers/BlockSampleReturns.lean#L15)
· [`masked_safe`](OnlineReachabilityPreservers/BlockSampleReturns.lean#L25)
· [`radius`](OnlineReachabilityPreservers/BlockSampleGuard.lean#L47)
· [`sampled_guard`](OnlineReachabilityPreservers/BlockSampleGuard.lean#L49)
· [`budget`](OnlineReachabilityPreservers/BlockSampleRegularization.lean#L11)
· [`indexed`](OnlineReachabilityPreservers/BlockSampleRegularization.lean#L20)
· [`literal`](OnlineReachabilityPreservers/BlockSampleRegularization.lean#L48)
· [`landings`](OnlineReachabilityPreservers/BlockSampleLandings.lean#L10)
· [`landing_charges`](OnlineReachabilityPreservers/BlockSampleLandings.lean#L20)
· [`landingCount`](OnlineReachabilityPreservers/BlockSampleLandings.lean#L37)
· [`budget_of_landings`](OnlineReachabilityPreservers/BlockSampleLandings.lean#L41)

### Synchronized return triangles in the mixed half-six case

Keep the half-six hypotheses and the double-logarithmic output-average bound above. In detail, take positive n,p and simple half-six-free indexed rows of total mass M ≥ max(n,p). Set L = ⌊M/p⌋, h(d) = ⌊log₂ ⌊log₂ ⌊d/L⌋⌋⌋ with log₂ 0 taken as zero, W(d) = L · 2^(2^h(d)). The loss is 768000 · (16000(h(n)+1)) · (4 · 32100), with a further factor 18 for distinct nonempty paths.

**A test on the original rows.** Mark every incidence (P,x) in orderedScorePairs, so x has a qualifying arc start before an early return landing before x. Consider a triangle y → x on P, x → z on A and z → y on C, with distinct rows and all six incidences marked. Require also a two-step return from x landing at w strictly between y and x on P and closing on a row earlier than P. If a set of at most M/40 incidences meets every such triangle, the bound holds. Only the six triangle incidences count for meeting it. In particular, the arc and early return witnesses themselves need not be erased.

**What a failure would force.** In every repair by ordered sublists with mass at least M/10, pairwise intersections of size at most one and no shared departure, more than half of the repaired incidences would be mixed. Moreover there would be more than M/240 pairwise incidence-disjoint triangles as above with all six incidences mixed on the repaired rows. The three repaired row lengths must give the same width W within each triangle. Only y → x crosses a W-block boundary. Some full three-bridge of the repaired family uses the return interval in the sense of UsesReturnInterval. The disjointness assertion concerns only the six triangle incidences. The extra witnesses can overlap.

**Counting argument.** Select marked positions on the repaired rows. If at least M/40 are selected and no triangle satisfying the width, crossing and interval conditions survives among them, one common width pays for enough selected positions and the unused slots. The split preserves half-six exclusion. Trimming gives the bound. A maximum disjoint packing on the mixed positions leaves a safe remainder after erasing the six incidences of each packed triangle. For the input test, the crossing start x is mixed, so its latest early landing belongs to the block containing x, strictly after y. Both this witness and the ordered score witnesses lift to the original rows.

These necessary conditions for failure leave the unrestricted double-logarithmic, constant-retention and original-average problems open. They do not show that any of the claims is false.

[`marked`](OnlineReachabilityPreservers/MixedBlockMass.lean#L9)
· [`mem_marked`](OnlineReachabilityPreservers/MixedBlockMass.lean#L12)
· [`mass`](OnlineReachabilityPreservers/MixedBlockMass.lean#L16)
· [`active`](OnlineReachabilityPreservers/MixedBlockMass.lean#L37)
· [`by_row`](OnlineReachabilityPreservers/MixedBlockMass.lean#L40)
· [`Safe`](OnlineReachabilityPreservers/MixedBlockGuard.lean#L10)
· [`guard`](OnlineReachabilityPreservers/MixedBlockGuard.lean#L21)
· [`choose_width`](OnlineReachabilityPreservers/MixedBlockOutput.lean#L10)
· [`output`](OnlineReachabilityPreservers/MixedBlockOutput.lean#L40)
· [`cells`](OnlineReachabilityPreservers/MixedBlockPacking.lean#L11)
· [`cell_mem`](OnlineReachabilityPreservers/MixedBlockPacking.lean#L14)
· [`cell_count`](OnlineReachabilityPreservers/MixedBlockPacking.lean#L18)
· [`triangle`](OnlineReachabilityPreservers/MixedBlockPacking.lean#L29)
· [`Pattern`](OnlineReachabilityPreservers/MixedBlockPacking.lean#L32)
· [`Pattern.size`](OnlineReachabilityPreservers/MixedBlockPacking.lean#L43)
· [`pack_or_keep`](OnlineReachabilityPreservers/MixedBlockPacking.lean#L50)
· [`DensePatterns`](OnlineReachabilityPreservers/MixedBlockObstruction.lean#L10)
· [`PersistentPacking`](OnlineReachabilityPreservers/MixedBlockObstruction.lean#L18)
· [`indexed`](OnlineReachabilityPreservers/MixedBlockObstruction.lean#L26)
· [`literal`](OnlineReachabilityPreservers/MixedBlockObstruction.lean#L60)
· [`DoubleCover`](OnlineReachabilityPreservers/MixedBlockInput.lean#L14)
· [`later_landing`](OnlineReachabilityPreservers/MixedBlockInput.lean#L21)
· [`safe_after_cover`](OnlineReachabilityPreservers/MixedBlockInput.lean#L33)
· [`of_double_cover`](OnlineReachabilityPreservers/MixedBlockInput.lean#L52)

### A rate-sensitive bound at every cutoff from four onwards

Fix positive budgets n,p. Take simple indexed paths of mass M > 0 under either half or full exclusion through any k ≥ 4. The benchmark uses the same exclusion as the output. There is an output within both budgets satisfying the four factor-four caps at its **own averages**, of mass H ≤ M with

    M ≤ max(⌈16K⌉, 25600 · 2048 · (1 + ⌊log₂(32t²)⌋)) · H,
    t = 1 + ⌈8K R(n,p) / M⌉.

K ≥ 1 is a uniform constant for the selected estimate. Distinct nonempty paths can remain distinct and nonempty for M ≥ n, with an additional factor 18. For a fixed bound on R/M the loss is constant, independent of k. The same conclusions apply to the corresponding maxima with the usual feasibility condition for distinct paths.

* **Full exclusion.** Put b = 1/√2. The nonlinear sum R is n^(3/4) p^(1/2) + n^(2−2b) p^b from Theorem 43.
* **Half exclusion.** Take a root α of onlineCubic in (0.700,0.701). For a nonnegative η(n) tending to zero the sum R is n^((2+α)/(3+α)+η(n)) p^(2/(3+α)) + n^(2−2α+η(n)) p^α from Theorem 38 with a common slack for smaller rectangles. Take the largest slack over integer vertex counts u from √n to n. For u² ≤ n, Lemma 27 already bounds the mass by 32(n+p).

**Why the logarithm changes.** Each power in R is at least 1/2. If 8K(n+p) ≤ M, any incidence subset using at most p/t² rows or n/t² vertices has mass at most M/4. Restrict to those occupied coordinates and apply the appropriate estimate. Each nonlinear term shrinks by at least t. For smaller M use the linear construction.

In either mode, even at other cutoffs, write C for any integer satisfying this quarter-mass condition with p/C and n/C, interpreted by cross multiplication. Discard the two tails above C times their respective occupied means. At least half survives and each fiber is bounded by 2C times the new mean. The recursive step improving both means preserves that bound. When one low side accounts for at least a quarter, restrict to it. On the other side keep degrees at least half the restricted mean. The largest remaining degree is at most 16C times the smallest, so at most 1 + ⌊log₂(32C)⌋ dyadic levels are needed. The cubic selection and extraction then give the bound.

This comparison does not imply constant retention for arbitrary rate ratios, caps at the original averages, or the printed half-to-full comparison of Lemma 39.

[`BandLimit`](OnlineReachabilityPreservers/ProjectionBandRange.lean#L23)
· [`BandLimit.restrict`](OnlineReachabilityPreservers/ProjectionBandRange.lean#L26)
· [`BandLimit.window`](OnlineReachabilityPreservers/ProjectionBandRange.lean#L40)
· [`BandDensity`](OnlineReachabilityPreservers/SingleLogProjection.lean#L159)
· [`exists_band_density_block`](OnlineReachabilityPreservers/SingleLogProjection.lean#L232)
· [`regularization_list_output_average_of_density_block`](OnlineReachabilityPreservers/SingleLogCleaning.lean#L8)
· [`stripe_tail`](OnlineReachabilityPreservers/DiagonalGrowth.lean#L56)
· [`weak_of_stripe`](OnlineReachabilityPreservers/DiagonalGrowth.lean#L92)
· [`IncidenceSpread`](OnlineReachabilityPreservers/SpreadCleaning.lean#L10)
· [`spreadLoss`](OnlineReachabilityPreservers/SpreadCleaning.lean#L15)
· [`regularization_of_spread`](OnlineReachabilityPreservers/SpreadCleaning.lean#L23)
· [`Powers`](OnlineReachabilityPreservers/SpreadRate.lean#L9)
· [`Powers.cross`](OnlineReachabilityPreservers/SpreadRate.lean#L19)
· [`Powers.shrink`](OnlineReachabilityPreservers/SpreadRate.lean#L50)
· [`Bound`](OnlineReachabilityPreservers/SpreadRate.lean#L58)
· [`Bound.spread`](OnlineReachabilityPreservers/SpreadRate.lean#L63)
· [`fullPowers`](OnlineReachabilityPreservers/SpreadRateBounds.lean#L10)
· [`full_bound`](OnlineReachabilityPreservers/SpreadRateBounds.lean#L17)
· [`slack_window`](OnlineReachabilityPreservers/SpreadRateBounds.lean#L33)
· [`halfPowers`](OnlineReachabilityPreservers/SpreadRateBounds.lean#L48)
· [`half_bound`](OnlineReachabilityPreservers/SpreadRateBounds.lean#L70)
· [`loss`](OnlineReachabilityPreservers/SpreadRateCleaning.lean#L10)
· [`scale`](OnlineReachabilityPreservers/SpreadRateCleaning.lean#L12)
· [`Bound.clean`](OnlineReachabilityPreservers/SpreadRateCleaning.lean#L15)
· [`Bound.indexed`](OnlineReachabilityPreservers/SpreadRateCleaning.lean#L53)
· [`Bound.literal`](OnlineReachabilityPreservers/SpreadRateCleaning.lean#L67)

### Testing the original averages at just two smaller budgets

Start with simple indexed rows satisfying the chosen half or full exclusion through cutoff k. Let H(n,p) be the maximum mass of simple indexed rows at the same cutoff and in the same mode as the input. For positive n,p and input mass M ≥ max(n,p), it suffices that

    H(n,⌈p/16⌉) ≤ M/4     and     H(⌈n/16⌉,p) ≤ M/4.

Then there are simple rows within both budgets with mass between M/8 and M satisfying all four caps relative to **M/n and M/p**. For full exclusion, if M ≥ 64p, just H(n,⌈p/16⌉) ≤ 7M/15 suffices for mass at least M/104. Both statements allow distinct nonempty input and output for k ≥ 2. The comparisons always use indexed maxima, with empty rows allowed. Padding reduces each comparison to one exact size.

For one coordinate let D be its integer upper cap, q the smaller budget and B the comparison bound. Write h for the number of overfull labels and T for their total weight. If h ≤ q then T ≤ B. Otherwise the heaviest q capture at least qT/h, so qT ≤ hB. When (M−B)B ≤ DqM this implies (M−B)T ≤ DhM and hence T−Dh ≤ B. The two losses can differ if their sum is at most M/2. For full exclusion the one-test conclusion uses the length-only cleaning theorem.

These are sufficient tests for the original averages in the direction of Lemmas 23 and 39. They do not establish the comparisons for arbitrary budgets or transfer a half maximum to full exclusion. A failed test by itself gives no counterexample.

[`stripe_budget_excess`](OnlineReachabilityPreservers/StripeBudget.lean#L14)
· [`StripeBudget`](OnlineReachabilityPreservers/StripeBudget.lean#L66)
· [`stripe_length_bound`](OnlineReachabilityPreservers/StripeBudget.lean#L70)
· [`stripe_degree_bound`](OnlineReachabilityPreservers/StripeBudget.lean#L85)
· [`stripe_frozen_of_tests`](OnlineReachabilityPreservers/StripeBudget.lean#L125)
· [`stripe_frozen_sixteenth`](OnlineReachabilityPreservers/StripeBudget.lean#L151)
· [`stripe_frozen_full`](OnlineReachabilityPreservers/StripeBudget.lean#L165)
· [`stripe_budget_iff`](OnlineReachabilityPreservers/StripeLiteral.lean#L12)
· [`stripe_frozen_sixteenth_literal`](OnlineReachabilityPreservers/StripeLiteral.lean#L22)
· [`stripe_frozen_full_literal`](OnlineReachabilityPreservers/StripeLiteral.lean#L39)

### Full eight with interleaved pieces and disjoint nested returns

Take simple full-eight-free rows of positive mass M. There is a repair by ordered sublists with mass K ≥ M/31250, pairwise intersections of size at most one, no directed comparison triangle and landing scores as in EightRanked. For K ≥ p set L = ⌊K/p⌋. Retain at least K/5 positions and give them tags within each row of length d. Use at most 2⌊d/L⌋+1 tags, at most L positions per tag. Equal tags must give scores in the same L-block. Whenever a selected position lies in the L-block of a selected score, the two tags must agree. Such a selection always exists. Positions with one tag can interleave with positions with other tags.

On one repaired row P look for four selected positions u < s < t < v in row order. The outer pair u,v has one tag and the inner pair s,t another. Require a three-step return s → u and another v → t, each off P in the repair. Count a packing as disjoint only on the four marked incidences per pattern. The return witnesses may overlap. If some repair and grouping as above admit no packing of more than K/40 such patterns, then there is a full-eight-free output of mass between M/600000000 and M within both budgets, with the four factor-four caps at its **own averages**. Distinct nonempty input with M ≥ n and positive budgets admits distinct nonempty output at an additional factor of 18. The linear case M ≤ 31250 max(n,p) works independently of the test.

Indeed, deleting all four positions of each pattern in a maximum packing leaves at least K/10 selected. A bridge sharing its river parent with an arc must have size eight and repeat it only on the middle arc. Both gaps are three steps long, going backwards on the common parent, so the four marked positions would have survived. With no such repeat, the earlier competing-walk argument forces a step on another piece between two scores of one piece, contrary to the tag conditions. The slots have capacity at most 3K, and the standard capacity trim applies.

The test is sufficient. A large packing alone does not produce a bridge or refute the cleaning lemma. The river bypass below gives constant retention without this test at output averages. Original averages and comparison to the half maximum in Lemma 39 remain open in general.

[`EightNesting`](OnlineReachabilityPreservers/EightNested.lean#L34)
· [`Bridge.eight_nesting`](OnlineReachabilityPreservers/EightNested.lean#L53)
· [`EightRanked.split_unless_nested`](OnlineReachabilityPreservers/EightNested.lean#L132)
· [`Tags`](OnlineReachabilityPreservers/EightTagged.lean#L12)
· [`Grouped`](OnlineReachabilityPreservers/EightTagged.lean#L15)
· [`group_exists`](OnlineReachabilityPreservers/EightTagged.lean#L22)
· [`Nest`](OnlineReachabilityPreservers/EightTagged.lean#L42)
· [`Nest.size`](OnlineReachabilityPreservers/EightTagged.lean#L49)
· [`pack_or_erase`](OnlineReachabilityPreservers/EightTagged.lean#L57)
· [`Grouped.output`](OnlineReachabilityPreservers/EightGroupOutput.lean#L13)
· [`Repair`](OnlineReachabilityPreservers/EightGroupCore.lean#L10)
· [`repair_exists`](OnlineReachabilityPreservers/EightGroupCore.lean#L17)
· [`PersistentNesting`](OnlineReachabilityPreservers/EightGroupCriterion.lean#L14)
· [`indexed`](OnlineReachabilityPreservers/EightGroupCriterion.lean#L22)
· [`literal`](OnlineReachabilityPreservers/EightGroupCriterion.lean#L61)

### Eliminating short directed cycles by reserving reverse routes

Fix an integer h ≥ 3. A simple indexed family of positive mass M excluding full bridges through **h(h+1)+1** has an output within both budgets excluding full bridges through **h+5**, with mass H and the four factor-four caps at its **own averages**, where

    H ≤ M ≤ 392(4h)^h H.

For example, input cutoff 13 gives output cutoff 8 with denominator 677376. Distinct nonempty paths can remain distinct and nonempty at an additional factor of 18 when M ≥ n and both budgets are positive. This is a comparison between two full cutoffs. It does not assume that either maximum approximates the other or the half maximum.

A route is a sequence of forward comparisons. Its row list records a path index for each comparison. Repeated vertices are allowed. A cycle here is one comparison followed by a route back to its start, with all row indices distinct. For every h ≥ 1, full exclusion through h(h+1)+1 lets us retain ordered sublists of mass at least M/(4h)^h with no such cycle of length at most h+1.

* At an incidence (P,y), choose the earliest point on P reachable from y by at most h comparisons on distinct rows other than P, allowing the empty route. Activate rows independently with probability 1/(2h). Keep the incidence if P is active and the chosen route uses only inactive rows. The union bound gives a choice keeping at least a 1/(4h) share. If a surviving step x → y on P has a surviving return in at most h steps on distinct other rows, its chosen landing is no later than x. Continue to x along P if necessary.
* Iterate h times. On a surviving cycle, reverse all but one of its steps, reserving a different layer for each. The reverse routes have disjoint row lists. Reserved rows are inactive at subsequent layers, and the complementary part of the cycle is avoided. The resulting alternative route for the omitted comparison has at most h(h+1) steps. Erasing repeated vertices gives a forbidden bridge.
* For h ≥ 3 the input also excludes full bridges through h+5. In a shortest competing walk at this cutoff a repeated row would leave at least two exterior steps. A closest repeat encloses at most h comparisons on distinct other rows and gives a prohibited cycle. Thus every restriction to a rectangle admits both width splits. The output-average cleaning theorem now applies, with a separate linear construction for small mass.

**Same cutoff and original averages.** For h ≥ 1 assume full exclusion through h+5, positive budgets and M ≥ max(n,p). If ordered sublists retaining at least 4M/7 have no cycle of the indicated kind through h+1, we obtain mass between M/294 and M with all four caps relative to M/n and M/p. This holds for indexed paths and for distinct nonempty paths. The retained fraction from the general cycle removal argument is insufficient for this hypothesis. Unconditional original averages at full cutoff eight and above, and the printed half benchmark of Lemma 39, remain open.

[`Route`](OnlineReachabilityPreservers/DetourRoute.lean#L9)
· [`Route.single`](OnlineReachabilityPreservers/DetourRoute.lean#L13)
· [`Route.append`](OnlineReachabilityPreservers/DetourRoute.lean#L16)
· [`Route.lift`](OnlineReachabilityPreservers/DetourRoute.lean#L22)
· [`Route.active`](OnlineReachabilityPreservers/DetourRoute.lean#L30)
· [`Route.segment`](OnlineReachabilityPreservers/DetourRoute.lean#L38)
· [`Route.forbidden`](OnlineReachabilityPreservers/DetourRoute.lean#L157)
· [`Layer`](OnlineReachabilityPreservers/DetourLayer.lean#L13)
· [`layer_exists`](OnlineReachabilityPreservers/DetourLayer.lean#L98)
· [`Reverses`](OnlineReachabilityPreservers/DetourReverse.lean#L10)
· [`reverse_layers`](OnlineReachabilityPreservers/DetourReverse.lean#L88)
· [`NoCycle`](OnlineReachabilityPreservers/DetourReverse.lean#L108)
· [`Reverses.noCycle`](OnlineReachabilityPreservers/DetourReverse.lean#L112)
· [`eliminate_cycles`](OnlineReachabilityPreservers/DetourReverse.lean#L121)
· [`NoCycle.unique`](OnlineReachabilityPreservers/DetourWalk.lean#L9)
· [`NoCycle.noWalk`](OnlineReachabilityPreservers/DetourWalk.lean#L67)
· [`rectangles`](OnlineReachabilityPreservers/DetourWalk.lean#L84)
· [`cutoff_le`](OnlineReachabilityPreservers/DetourOutput.lean#L10)
· [`safe_core`](OnlineReachabilityPreservers/DetourOutput.lean#L13)
· [`indexed`](OnlineReachabilityPreservers/DetourOutput.lean#L23)
· [`literal`](OnlineReachabilityPreservers/DetourOutput.lean#L57)
· [`packed_score_294_of_four_sevenths`](OnlineReachabilityPreservers/FullSevenForcedFrozen.lean#L9)
· [`frozen_of_no_walk`](OnlineReachabilityPreservers/DetourFrozen.lean#L42)
· [`frozen`](OnlineReachabilityPreservers/DetourFrozen.lean#L54)
· [`frozen_literal`](OnlineReachabilityPreservers/DetourFrozen.lean#L70)

### Reserving arrivals for half bridges

For an integer h ≥ 2, take simple indexed paths of positive mass M satisfying half exclusion through **h(h+1)+1**. For any k ≤ h+4 there is a family within both budgets satisfying half exclusion through k and the four factor-four caps at its **output averages**. Its mass H satisfies

    H ≤ M ≤ 392 ((4h)^2)^h H.

In particular, cutoff 7 yields cutoff 6 with denominator 1,605,632. For distinct nonempty input paths, k ≥ 2, positive budgets and M ≥ n, we can require distinct nonempty output at a further factor of 18.

* Reserve the rows of each chosen route as in the full argument. Starting after the last visit to its starting vertex, also reserve all vertices reached by its auxiliary steps. Each restriction costs at most a factor of 4h per layer.
* Rotate a surviving short cycle on distinct rows to its latest row. Reverse the complementary route using successive layers. An arrival at the latest row’s terminal vertex cannot be an auxiliary step. It therefore comes from an earlier row. Erasing repeated vertices preserves this condition at every retained arrival, so the resulting bridge violates half exclusion.
* Absence of directed comparison cycles through max(2,k−3) suffices for both width splits, even after restriction to a rectangle. Two distinct rows cannot share two vertices because parallel comparisons violate half exclusion and opposite ones give a two-cycle. Thus the first and last arc cannot have the same parent, and the parent of the river cannot occur one arc from either end. These exclusions shorten the return needed to contradict a reversed comparison in the convex pieces.

At the **same cutoff** k ≤ h+4 with h ≥ 1, positive budgets and M ≥ max(n,p), assume half exclusion through k and ordered sublists of mass at least 4M/7 with no closed directed sequence of comparisons on at most h+1 pairwise distinct rows. Then H ≤ M ≤ 294 H with all four caps at the **original averages**. Distinct nonempty paths may stay distinct and nonempty for k ≥ 2. The removal estimate alone does not supply this share. The unrestricted original-average question in Lemma 23 and the comparison in Lemma 39 remain open here.

[`Guarded`](OnlineReachabilityPreservers/DetourRoute.lean#L50)
· [`Guarded.append`](OnlineReachabilityPreservers/DetourRoute.lean#L57)
· [`Guarded.route`](OnlineReachabilityPreservers/DetourRoute.lean#L63)
· [`Guarded.mono`](OnlineReachabilityPreservers/DetourRoute.lean#L68)
· [`Guarded.bridge`](OnlineReachabilityPreservers/DetourRoute.lean#L143)
· [`Route.unrestricted`](OnlineReachabilityPreservers/DetourRoute.lean#L151)
· [`cut_incidence`](OnlineReachabilityPreservers/DetourLayer.lean#L19)
· [`reserve`](OnlineReachabilityPreservers/DetourLayer.lean#L59)
· [`GuardLayer`](OnlineReachabilityPreservers/DetourReverse.lean#L23)
· [`GuardReverses`](OnlineReachabilityPreservers/DetourReverse.lean#L29)
· [`GuardLayer.extend`](OnlineReachabilityPreservers/DetourReverse.lean#L35)
· [`Route.reserve_vertices`](OnlineReachabilityPreservers/DetourTerminal.lean#L27)
· [`terminal_layer`](OnlineReachabilityPreservers/DetourTerminal.lean#L36)
· [`terminal_layers`](OnlineReachabilityPreservers/DetourTerminal.lean#L83)
· [`latest`](OnlineReachabilityPreservers/DetourHalf.lean#L26)
· [`noCycle_of_terminal`](OnlineReachabilityPreservers/DetourHalf.lean#L52)
· [`eliminate_half_cycles`](OnlineReachabilityPreservers/DetourHalf.lean#L72)
· [`Route.of_fin`](OnlineReachabilityPreservers/DetourCycles.lean#L10)
· [`NoCycle.directed`](OnlineReachabilityPreservers/DetourCycles.lean#L19)
· [`half_convex`](OnlineReachabilityPreservers/DetourConvex.lean#L9)
· [`half_width`](OnlineReachabilityPreservers/DetourConvex.lean#L173)
· [`frozen_of_safe_blocks`](OnlineReachabilityPreservers/DetourFrozen.lean#L13)
· [`half_blocks`](OnlineReachabilityPreservers/DetourBlocks.lean#L11)
· [`half_rectangles`](OnlineReachabilityPreservers/DetourBlocks.lean#L26)
· [`half_cutoff_le`](OnlineReachabilityPreservers/DetourHalfOutput.lean#L10)
· [`half_safe_core`](OnlineReachabilityPreservers/DetourHalfOutput.lean#L13)
· [`half_indexed`](OnlineReachabilityPreservers/DetourHalfOutput.lean#L23)
· [`half_literal`](OnlineReachabilityPreservers/DetourHalfOutput.lean#L57)
· [`half_frozen`](OnlineReachabilityPreservers/DetourHalfFrozen.lean#L11)
· [`half_frozen_literal`](OnlineReachabilityPreservers/DetourHalfFrozen.lean#L29)

### A two-level packing test at half cutoff six

Let the input have simple indexed rows, positive mass M and half exclusion through six. Fix any integer r ≥ 0. Consider directed triangles on distinct rows. Write the latest row as P, with comparison x → y. Look only at size-seven bridges with river P, endpoints x and y in that order, and final arc on one of the other two triangle rows. Mark the triangle if r+1 such bridges can be chosen so that no row outside the triangle occurs in two of them.

Suppose at most ⌊M/12⌋ marked triangles can be packed disjointly on their six incidences each. The attached bridges of different triangles may overlap arbitrarily. There is a half-six-free output within both budgets, meeting the four factor-four caps at its **own averages**, with mass H satisfying

    H ≤ M ≤ 3,211,264 (5r+1)^4 H.

If the input is distinct and nonempty, both budgets are positive and M ≥ n, distinct nonempty output costs an additional factor of 18. The packing condition concerns the original rows. It permits arbitrarily many bridges unrelated to a triangle.

**Why the two counts suffice.** Remove the six incidences of each triangle in a maximal disjoint packing, losing at most half the mass. Any surviving triangle with r+1 matching bridges would lift to another marked triangle disjoint from the packing. For each surviving triangle greedily pack its bridges on rows outside the triangle. Each uses at most five outside rows since the final arc stays on the triangle. At most 5r outside rows therefore meet every matching bridge at that triangle. These rows may depend on the entire triangle.

**General form.** Take positive integers h,t and k ≤ h+4, with half exclusion through k. In any closed sequence of comparisons on distinct rows (intermediate vertices may repeat), rotate to its latest row P and write a for the complementary route of length m ≤ h. Require fewer than t rows outside this cycle meeting every bridge of size strictly above k and at most m(h+1)+1 with that river, those ordered endpoints and final row in a. Under this hypothesis the output-average denominator is 392(4ht)^(2h), with the same additional factor of 18 for distinct nonempty paths when k ≥ 2 and the budget conditions above hold.

At each incidence, repeatedly choose the earliest landing reachable in at most h steps on distinct other rows, excluding previously chosen rows. Reserve the rows and arrival vertices of up to t choices, at most ht of each. After two sampling cuts, a surviving return remains available at every choice. Each forbidden outside row can spoil only one choice. Reverse the complementary route in h layers using the chosen cycle's forbidden set throughout. Shortening preserves the endpoints, avoidance on every arc and arrival on a complementary row. The resulting bridge violates either half exclusion or the chosen cover.

**Limit of the test (argument outside Lean).** No fixed r makes this condition automatic on all simple inputs. Put g = r+1 and m = 2g+1. Use g internally disjoint directed chains of five steps from x to w, with a separate two-vertex row for each step. Add m triples of rows [w,yᵢ,zᵢ], [zᵢ,x], [x,yᵢ], with all [x,yᵢ] rows last. All other labels are private to their chain or triple. A chain row has no competing path, since its internal endpoint has no alternative incoming or outgoing step in the required direction. The only way out of zᵢ uses [zᵢ,x], and the only way into zᵢ uses [w,yᵢ,zᵢ]. For river w → yᵢ the other arrival uses a later row. For river x → yᵢ the alternative via w takes at least six steps. Thus the input excludes half bridges through six. Each triple is marked via the g chains followed by w → yᵢ, and the m triples share no incidences. The mass is 10g+7m = 24g+7, giving ⌊M/12⌋ = 2g < m.

This example concerns a sufficient test on the input. It leaves open applying the test after pruning or on maximizers. Unrestricted constant retention, the original-average requirement in Lemma 23, and the comparison of maxima in Lemma 39 remain open in general.

[`Guarded.exact_bridge`](OnlineReachabilityPreservers/DetourRoute.lean#L96)
· [`Guarded.restrict_rows`](OnlineReachabilityPreservers/FanReserve.lean#L11)
· [`reserve_many`](OnlineReachabilityPreservers/FanReserve.lean#L22)
· [`fan_layer`](OnlineReachabilityPreservers/FanLayer.lean#L11)
· [`fan_layers`](OnlineReachabilityPreservers/FanLayer.lean#L63)
· [`CycleCover`](OnlineReachabilityPreservers/FanCycle.lean#L14)
· [`fan_no_cycle`](OnlineReachabilityPreservers/FanCycle.lean#L22)
· [`fan_core`](OnlineReachabilityPreservers/FanCycle.lean#L46)
· [`fan_indexed`](OnlineReachabilityPreservers/FanOutput.lean#L10)
· [`fan_literal`](OnlineReachabilityPreservers/FanOutput.lean#L45)
· [`TrianglePackingBound`](OnlineReachabilityPreservers/FanPacking.lean#L12)
· [`greedy_rows`](OnlineReachabilityPreservers/FanPacking.lean#L20)
· [`TrianglePackingBound.cover`](OnlineReachabilityPreservers/FanPacking.lean#L51)
· [`LoadedTriangle`](OnlineReachabilityPreservers/FanTriangles.lean#L11)
· [`FewLoaded`](OnlineReachabilityPreservers/FanTriangles.lean#L19)
· [`FewLoaded.erase`](OnlineReachabilityPreservers/FanTriangles.lean#L23)
· [`sixCost`](OnlineReachabilityPreservers/FanSix.lean#L10)
· [`six_indexed`](OnlineReachabilityPreservers/FanSix.lean#L12)
· [`six_literal`](OnlineReachabilityPreservers/FanSix.lean#L38)

### Extending the three triangle comparisons at both ends

Fix a nonnegative integer t. On simple indexed rows of positive mass M with half exclusion through six, consider a directed triangle on three distinct rows. For each comparison x → y on row P, perform both tests below. Each must work for **every** choice of at most t forbidden rows and at most t forbidden vertices.

* Find w strictly before x on P and a return y → u → w.
* Find w strictly after y on P and a return w → u → x.

In each test the two return rows must be distinct, different from P and outside the forbidden rows. Both u and w must avoid the forbidden vertices. The forbidden sets and the witnesses may vary between tests. Mark the triangle if all six tests pass. Only the six original incidences count when packing marked triangles disjointly.

If at most ⌊M/12⌋ marked triangles can be packed, one can stay within both budgets, preserve half exclusion through six and satisfy the four factor-four caps at the **output averages** with output mass H satisfying

    H ≤ M ≤ 100352 (t+1)^2 H.

For distinct nonempty input paths with M ≥ n and positive budgets, distinct nonempty output costs a further factor of 18.

**One extreme suffices.** Erase the six incidences of each triangle in a maximal packing, losing at most half the mass. Remove opposite intersections at cost two. For fixed (P,y), take the latest failing start x for the first test. Its forbidden sets block every strictly earlier failing start, since any surviving return to such a start would extend x → y. Exclude x itself to cover ties. Repeat in reverse order for the other test. For both directions together there are at most 2(t+1) rows and as many vertices to avoid per incidence. After two sampling cuts at cost 8(t+1) each, every surviving triangle passes all six tests in the family just before the cuts. These witnesses lift through opposite removal to the family after erasure, contradicting the choice of the packing. The remaining width and trimming argument costs 392.

**Comparison with the preceding test.** Take t = 4r+5. With x → y the latest triangle row and z the third vertex, join two three-step detours from x to z and z to y. These use the first test on z → x and y → z. Their two original rows are arcs three and six in one-based order. Choose r+1 such bridges avoiding all previously used auxiliary rows and vertices. Each bridge adds four of each, and five additional exclusions suffice for the triangle and the first half of the current detour. Thus every newly marked triangle is marked in the preceding test on exactly the same six incidences. The loss for that hypothesis now grows quadratically in r. The preceding parallel-chain example passes the new test even for t = 0, since each triangle has a two-vertex row and every participating row must have length at least 2t+4.

This is a sufficient test. Unrestricted constant retention and the original averages in Lemma 23, and the comparison of maxima in Lemma 39, remain open here.

[`Side`](OnlineReachabilityPreservers/TurnExtreme.lean#L12)
· [`Side.to_line`](OnlineReachabilityPreservers/TurnExtreme.lean#L15)
· [`ExtendTurn`](OnlineReachabilityPreservers/TurnExtreme.lean#L24)
· [`one_side`](OnlineReachabilityPreservers/TurnExtreme.lean#L43)
· [`BothTurns`](OnlineReachabilityPreservers/TurnCut.lean#L10)
· [`Side.lift`](OnlineReachabilityPreservers/TurnCut.lean#L13)
· [`turn_cut`](OnlineReachabilityPreservers/TurnCut.lean#L18)
· [`ExtendTurn.lift`](OnlineReachabilityPreservers/TurnPacking.lean#L10)
· [`BothTurns.lift`](OnlineReachabilityPreservers/TurnPacking.lean#L17)
· [`SixTurns`](OnlineReachabilityPreservers/TurnPacking.lean#L23)
· [`FewTurns`](OnlineReachabilityPreservers/TurnPacking.lean#L29)
· [`FewTurns.cover`](OnlineReachabilityPreservers/TurnPacking.lean#L35)
· [`FewTurns.erase`](OnlineReachabilityPreservers/TurnPacking.lean#L49)
· [`turn_core`](OnlineReachabilityPreservers/TurnCore.lean#L10)
· [`output_of_core`](OnlineReachabilityPreservers/TurnSix.lean#L10)
· [`turnCost`](OnlineReachabilityPreservers/TurnSix.lean#L46)
· [`turn_indexed`](OnlineReachabilityPreservers/TurnSix.lean#L48)
· [`turn_literal`](OnlineReachabilityPreservers/TurnSix.lean#L76)
· [`outerRows`](OnlineReachabilityPreservers/TurnBridge.lean#L11)
· [`outerVertices`](OnlineReachabilityPreservers/TurnBridge.lean#L14)
· [`Through`](OnlineReachabilityPreservers/TurnBridge.lean#L17)
· [`through_avoiding`](OnlineReachabilityPreservers/TurnBridge.lean#L31)
· [`through_family`](OnlineReachabilityPreservers/TurnFamily.lean#L22)
· [`Through.row`](OnlineReachabilityPreservers/TurnFamily.lean#L58)
· [`SixTurns.loaded`](OnlineReachabilityPreservers/TurnCompare.lean#L27)
· [`FewLoaded.fewTurns`](OnlineReachabilityPreservers/TurnCompare.lean#L37)
· [`BothTurns.room`](OnlineReachabilityPreservers/TurnRoom.lean#L10)
· [`BothTurns.length`](OnlineReachabilityPreservers/TurnRoom.lean#L37)
· [`fewTurns_of_short_row`](OnlineReachabilityPreservers/TurnRoom.lean#L43)

### Two ways to avoid forbidden bridges after splitting

Both tests apply to either bridge definition and any cutoff k. Write U for the incidences of simple indexed rows, M for their total number and H for the output mass. Assume positive n and p, with M at least both. Outputs respect both budgets and the chosen exclusion. For distinct nonempty input rows already satisfying the exclusion and k ≥ 2, the distinct versions give distinct nonempty outputs and need only M ≥ n.

**Output averages.** Fix a positive integer r. Use all distinct supports in U of forbidden bridges possible after taking sublists, restricting to a rectangle and splitting at arbitrary positive widths (the Lean family also allows zero widths). A star at x consists of r supports containing x and pairwise disjoint away from x. Test only subsets S of U larger than M/2 in which every x centers a star entirely inside S. For each such S, find a family C of nonempty certificates so every support inside S contains a member of C and

    ∑ over c in C of r^(1−|c|) ≤ M/2.

Here powers are rational. Clearing denominators with d+1 at least the maximum certificate size gives the Lean test. Smaller d with truncated natural subtraction gives a sufficient bound too. Certificates can be shared. The earlier whole-family weight condition suffices, and if no S qualifies there is nothing to check.

Remove a point without a star and recurse. When restoring it, blocking every color would exhibit a star. A remainder of size at most M/2 can be discarded. Otherwise use an r-coloring with at most M/2 monochromatic certificates by averaging, then delete one incidence per such certificate. After restoration the largest surviving color has at least M/(2r) incidences. Regularizing gives the four output-average caps with H ≤ M ≤ 392r H, or 7056r H in the distinct version.

**Original averages.** Use only the two fixed widths ⌊4M/n⌋ and ⌊4M/p⌋, with no rectangle restriction, on all sublists retaining at least 4M/7 incidences in total. Cover every resulting forbidden support by a nonempty certificate contained in it. Assign rational retention probabilities q(x) in [0,1] to all cells. It suffices that

    ∑ over x in U of q(x) − ∑ over certificates c of ∏ over x in c of q(x) ≥ 4M/7.

Use a common denominator b and d+1 at least the largest certificate size to clear denominators. Independent selection and deletion of one cell per surviving certificate give a safe subfamily. The four original-average caps follow with H ≤ M ≤ 294 H in both versions. For instance, at most 15M certificates of size 12 suffice at probability 5/8, or 101M of size 16 at probability 3/5. The corresponding support counts suffice if every support is at least that large, by choosing a subset of each.

These are conditional results. Shorter supports are possible in the definition. The numerical hypotheses do not follow just from the cutoff. Taking r larger than the number of supports rules out stars, since supports have at least four cells and the petals must be distinct. A uniform r independent of the budgets and the general original-average test remain open for the unresolved cases of Lemmas 23 and 39. Neither argument settles the full-to-half comparison.


[`Bad`](OnlineReachabilityPreservers/PeelAverage.lean#L32)
· [`color_average`](OnlineReachabilityPreservers/PeelAverage.lean#L44)
· [`color_exceptions`](OnlineReachabilityPreservers/PeelAverage.lean#L66)
· [`Star`](OnlineReachabilityPreservers/PeelExtension.lean#L10)
· [`Valid`](OnlineReachabilityPreservers/PeelExtension.lean#L14)
· [`restore`](OnlineReachabilityPreservers/PeelExtension.lean#L17)
· [`Test`](OnlineReachabilityPreservers/PeelExtension.lean#L46)
· [`color`](OnlineReachabilityPreservers/PeelExtension.lean#L52)
· [`Test.of_weight`](OnlineReachabilityPreservers/PeelSelect.lean#L10)
· [`Test.of_no_core`](OnlineReachabilityPreservers/PeelSelect.lean#L15)
· [`Test.avoid`](OnlineReachabilityPreservers/PeelSelect.lean#L21)
· [`SplitTest`](OnlineReachabilityPreservers/PeelOutput.lean#L9)
· [`of_profile`](OnlineReachabilityPreservers/PeelOutput.lean#L12)
· [`split_core`](OnlineReachabilityPreservers/PeelOutput.lean#L21)
· [`regularization_list_output_average_of_split_test`](OnlineReachabilityPreservers/PeelOutput.lean#L36)
· [`regularization_literal_output_average_of_split_test`](OnlineReachabilityPreservers/PeelOutput.lean#L66)
· [`selection_count`](OnlineReachabilityPreservers/PeelRates.lean#L9)
· [`charge`](OnlineReachabilityPreservers/PeelRates.lean#L37)
· [`selection_loss`](OnlineReachabilityPreservers/PeelRates.lean#L40)
· [`selection_gain`](OnlineReachabilityPreservers/PeelRates.lean#L52)
· [`Pays`](OnlineReachabilityPreservers/PeelShare.lean#L12)
· [`Pays.sample`](OnlineReachabilityPreservers/PeelShare.lean#L15)
· [`Pays.keep`](OnlineReachabilityPreservers/PeelShare.lean#L48)
· [`fixedCell`](OnlineReachabilityPreservers/PeelFixed.lean#L13)
· [`fixedCell_mem`](OnlineReachabilityPreservers/PeelFixed.lean#L17)
· [`fixedCell_one`](OnlineReachabilityPreservers/PeelFixed.lean#L24)
· [`fixedSets`](OnlineReachabilityPreservers/PeelFixed.lean#L45)
· [`fixedSets_size`](OnlineReachabilityPreservers/PeelFixed.lean#L56)
· [`fixedSets_hit`](OnlineReachabilityPreservers/PeelFixed.lean#L64)
· [`FixedTest`](OnlineReachabilityPreservers/PeelFrozen.lean#L10)
· [`regularization_list_frozen_of_fixed_test`](OnlineReachabilityPreservers/PeelFrozen.lean#L16)
· [`regularization_list_frozen_distinct_of_fixed_test`](OnlineReachabilityPreservers/PeelFrozen.lean#L45)
· [`Covered`](OnlineReachabilityPreservers/PeelUniform.lean#L9)
· [`Covered.of_count`](OnlineReachabilityPreservers/PeelUniform.lean#L15)
· [`Covered.uniform`](OnlineReachabilityPreservers/PeelUniform.lean#L34)
· [`Covered.twelve`](OnlineReachabilityPreservers/PeelUniform.lean#L48)
· [`Covered.sixteen`](OnlineReachabilityPreservers/PeelUniform.lean#L52)

### Half-six cleaning by counting two-step routes

For simple indexed rows with half exclusion through six and M ≥ max(n,p) for positive budgets, set

    B = 20000 · 2 · 40000² · (1 + ⌊n³p²/M⁴⌋)
    F = 25600 · 768000 · 16000 · (1 + ⌊√⌊log₂(51200B)⌋⌋) · 4 · 32100.

Lean gives a half-six-free output within both budgets, with all four factor-four caps at its **own averages** and H ≤ M ≤ F H. For distinct nonempty inputs M ≥ n suffices, and requiring a distinct nonempty output costs an extra factor of 18. There is no extra pattern or packing hypothesis. For bounded n³p²/M⁴ this gives constant retention. The earlier cubic criterion uses n²p²/M³, larger by M/n. At n = p the sufficient mass threshold drops from order n^(4/3) to n^(5/4). These thresholds describe when estimates give constant loss. They assert no lower bound on the extremal mass. The constants here are large. The unrestricted constant and original-average versions of Lemma 23 remain open at half six.

**Why the middle is unique.** Prune opposite intersections, so two rows meet at most once. Call a comparison x → y strong if for every choice of at most four forbidden rows and four forbidden vertices there is a return y → u → v closing strictly before x on its row, with two distinct external rows avoiding the forbidden rows and both u and v avoiding the forbidden vertices. Its reverse can be realized by y → u → v → x, with the last step on the original row and the two auxiliary rows and vertices avoiding prescribed sets of size four. Moving x inward preserves the property.

Consider two-step routes x → y → z and x → w → z, each using distinct rows and a strong first step. Suppose y ≠ w. With four distinct rows, choose the route with later second row. Reverse its first comparison and append the other route. The five steps compete with that later second row and finish earlier, a forbidden half-six bridge. The reverse avoids all original rows and vertices on its auxiliary choices. A complementary check works when a route's first row follows its own second row and the second comparison is strong.

If the first rows coincide, order y before w on that row after interchanging the routes if necessary. The comparison y → w inherits the reversal from x → w. If the second rows coincide, order y before w on the common second row. In both cases there is a transitive triangle on three distinct rows with reversible first step. Its direct row must precede its last row by half-three exclusion. Reversing the first step and appending the direct row then violates half-five exclusion. Crosswise coincidences violate unique intersections. Thus x,z determine y, and the two rows follow from unique intersections.

**Counting and splitting.** For M > 20000 max(n,p), put D = ⌊M/(20000n)⌋, L = ⌊M/(20000p)⌋ and W = B⌊M/p⌋. A row is eligible at y if it has at least L positions after y. Set aside the last L positions of each row and the eligible occurrences of each y with at most D eligible rows. Any remaining incidence (i,y) with a strong incoming comparison spanning at least W positions in index difference has W possible starts, D other eligible rows and L choices of endpoint per such row. Route uniqueness bounds the number N of these incidences by N W D L ≤ n². The chosen scale gives 20000N ≤ M. Together the three charges cost at most 3M/20000.

Opposite pruning and the two extension cuts retain at least M/3200. Every surviving directed triangle has strong comparisons in the pruned family. Exclude the charged incidences and keep a heavier parity of width-W blocks there. At least M/12800 remains. Any surviving triangle comparison has index difference less than W, and its endpoint blocks have the same parity, so its two endpoints have the same block number. This rules out every crossed return. There are at most 2p blocks including empty slots. Select at most p of them in order retaining at least half the marked mass, then apply the capped square-root logarithm estimate to the selected rows. In the small-mass case the linear construction suffices.


[`diamond_reverse`](OnlineReachabilityPreservers/DiamondReverse.lean#L17)
· [`no_forward_triangle`](OnlineReachabilityPreservers/DiamondTriangle.lean#L11)
· [`diamond_first`](OnlineReachabilityPreservers/DiamondFirst.lean#L11)
· [`diamond_last`](OnlineReachabilityPreservers/DiamondLast.lean#L11)
· [`StrongStep`](OnlineReachabilityPreservers/DiamondUnique.lean#L12)
· [`strong_middle`](OnlineReachabilityPreservers/DiamondUnique.lean#L15)
· [`diamond_count`](OnlineReachabilityPreservers/DiamondCount.lean#L11)
· [`StrongStep.inward`](OnlineReachabilityPreservers/DiamondPred.lean#L10)
· [`interval_embedding`](OnlineReachabilityPreservers/DiamondPred.lean#L19)
· [`StrongStep.starts`](OnlineReachabilityPreservers/DiamondPred.lean#L28)
· [`wideRows`](OnlineReachabilityPreservers/DiamondWide.lean#L11)
· [`wide_next`](OnlineReachabilityPreservers/DiamondWide.lean#L14)
· [`farEnds`](OnlineReachabilityPreservers/DiamondWide.lean#L39)
· [`farEnds_count`](OnlineReachabilityPreservers/DiamondWide.lean#L44)
· [`diamond_loss`](OnlineReachabilityPreservers/DiamondLoss.lean#L11)
· [`parity_close`](OnlineReachabilityPreservers/DiamondParity.lean#L10)
· [`pick_parity`](OnlineReachabilityPreservers/DiamondParity.lean#L17)
· [`diamond_guard`](OnlineReachabilityPreservers/DiamondGuard.lean#L10)
· [`diamond_select`](OnlineReachabilityPreservers/DiamondSelect.lean#L10)
· [`diamondFactor`](OnlineReachabilityPreservers/DiamondScale.lean#L7)
· [`diamondFactor_pos`](OnlineReachabilityPreservers/DiamondScale.lean#L9)
· [`diamond_scale`](OnlineReachabilityPreservers/DiamondScale.lean#L21)
· [`half_selection`](OnlineReachabilityPreservers/DiamondHalf.lean#L9)
· [`diamondRootLoss`](OnlineReachabilityPreservers/DiamondHalf.lean#L31)
· [`diamond_ratio`](OnlineReachabilityPreservers/DiamondHalf.lean#L33)
· [`diamond_trim`](OnlineReachabilityPreservers/DiamondTrim.lean#L11)
· [`regularization_list_output_average_half_six_diamond`](OnlineReachabilityPreservers/DiamondSix.lean#L11)
· [`regularization_literal_output_average_half_six_diamond`](OnlineReachabilityPreservers/DiamondSix.lean#L57)

### Full exclusion through any fixed cutoff at least seven

Take simple indexed rows of total mass M ≥ max(n,p) for positive budgets. Suppose they exclude full bridges through k = h+5, h ≥ 2. Define

    A = 128h
    B = 2A(2A)³ (1 + ⌊n³p³/M⁵⌋)
    F = 256A (1 + ⌊log₂(2BA)⌋).

There is a full-k-free output within both budgets with H ≤ M ≤ F H and all four factor-four caps at its own averages. For distinct nonempty input rows M ≥ n suffices, and one can require distinct nonempty outputs with loss 18F. For fixed k this gives constant retention when n³p³/M⁵ is bounded, in particular for M ≥ n^(6/5) when n = p. This is a sufficient density range. It gives no such lower bound on the extremum. Full cutoffs seven through fifteen have unrestricted constant estimates at output averages. Unrestricted constant retention remains open from cutoff sixteen. The original-average question and Lemma 39's comparison to the half maximum are separate.

**Reversing one comparison.** Remove opposite intersections so two different rows meet at most once. Use the earlier reserved-return construction with radius h. It retains at least M/(8h) including the initial pruning. Suppose x → y on row i has a return from y to x of at most h steps on distinct other surviving rows. The reserved route from y lands no later than x on i and uses only inactive rows. It can continue on i to x or any later position u. If y → v is on another surviving row b, no route from u to v on at most three distinct surviving rows avoiding i,b can exist. Concatenation would give a competitor with at most h+4 steps avoiding b. Erasing repeated vertices would violate full exclusion through h+5. Call a comparison with this prohibition locked. Moving x inward preserves the prohibition.

**One external row determines the endpoint.** Consider two-step routes x → y → z on i,j with i ≠ j and the first comparison locked. Record x and any row c through z distinct from i,j. Suppose x → w → v on a,b has the same record and also qualifies. Interchange the routes if necessary so z = v or z precedes v on c.

* Suppose j ≠ b. If i ≠ a, follow the first route and continue to v if needed. Crosswise coincidences i = b or j = a would violate unique intersections. This contradicts the prohibition at x → w. If i = a and w is at or after y, start the suffix at y. Equality gives a direct competitor to w → v. For w after y the prohibition at x → w applies since y follows x. For w before y, take w → y and then the suffix, again a direct competitor.
* Hence j = b, so the intersection with c forces z = v. Different middle vertices would lie together on j and force i ≠ a. Order them as y before w. The prohibition at x → y rules out x → w on a since y → w is on j. Therefore the middle vertices agree and the first row is unique too.

**Counting and cutting.** Use the linear construction if M ≤ A max(n,p). Otherwise take D = ⌊M/(An)⌋, L = ⌊M/(Ap)⌋ and W = B⌊M/p⌋. After reservation, delete whole columns of degree below D+2 at cost at most n(D+1). A remaining column has at least D+2 rows. In this clipped family a row is eligible at y if at least L positions follow y. Set aside row tails of length L and the eligible occurrences of vertices with at most D eligible rows. This costs at most pL+nD.

For each remaining terminal incidence (i,y) with a locked incoming span at least W, there are W choices of start, D choices of another eligible row through y, L choices of its endpoint and D choices of an external row through that endpoint. The record above is injective on these choices. Thus the number N of such incidences satisfies N W D L D ≤ np. In particular A N ≤ M by the choice of scale. Discard them. Keep a heavier parity of the width-W blocks. Any reversed comparison supported by a return of at most h steps on distinct other parents would have span less than W and matching block parity, so could not cross blocks. The full split test applies.

The marked blocks retain at least 2M/A incidences. At most 2p slots are used. Choose at most p of them in order retaining mass K ≥ M/A. Since pW ≤ BM, the length range needed for the capped dyadic selection satisfies 2pW/K ≤ 2BA. Trim a selected length class and apply full vertex cleaning or the linear construction. These operations account for the factor F.


[`Locked`](OnlineReachabilityPreservers/ForkReserve.lean#L10)
· [`Locked.inward`](OnlineReachabilityPreservers/ForkReserve.lean#L15)
· [`Protected`](OnlineReachabilityPreservers/ForkReserve.lean#L24)
· [`protect`](OnlineReachabilityPreservers/ForkReserve.lean#L28)
· [`Linear`](OnlineReachabilityPreservers/ForkMeet.lean#L11)
· [`meet_ordered`](OnlineReachabilityPreservers/ForkMeet.lean#L14)
· [`meet`](OnlineReachabilityPreservers/ForkMeet.lean#L42)
· [`incident`](OnlineReachabilityPreservers/ForkCount.lean#L10)
· [`Rich`](OnlineReachabilityPreservers/ForkCount.lean#L13)
· [`Rich.external`](OnlineReachabilityPreservers/ForkCount.lean#L16)
· [`count`](OnlineReachabilityPreservers/ForkCount.lean#L37)
· [`Locked.starts`](OnlineReachabilityPreservers/ForkWide.lean#L10)
· [`farEnds`](OnlineReachabilityPreservers/ForkWide.lean#L24)
· [`farEnds_count`](OnlineReachabilityPreservers/ForkWide.lean#L29)
· [`loss`](OnlineReachabilityPreservers/ForkLoss.lean#L11)
· [`Protected.sublist`](OnlineReachabilityPreservers/ForkClip.lean#L11)
· [`clip`](OnlineReachabilityPreservers/ForkClip.lean#L21)
· [`guard`](OnlineReachabilityPreservers/ForkGuard.lean#L13)
· [`uniform`](OnlineReachabilityPreservers/ForkUniform.lean#L12)
· [`factor`](OnlineReachabilityPreservers/ForkScale.lean#L9)
· [`factor_two`](OnlineReachabilityPreservers/ForkScale.lean#L11)
· [`twice`](OnlineReachabilityPreservers/ForkScale.lean#L16)
· [`scale`](OnlineReachabilityPreservers/ForkScale.lean#L24)
· [`core`](OnlineReachabilityPreservers/ForkCore.lean#L11)
· [`select`](OnlineReachabilityPreservers/ForkCore.lean#L35)
· [`trim`](OnlineReachabilityPreservers/ForkTrim.lean#L11)
· [`lossFactor`](OnlineReachabilityPreservers/ForkCaps.lean#L10)
· [`caps`](OnlineReachabilityPreservers/ForkCaps.lean#L12)
· [`fullLoss`](OnlineReachabilityPreservers/ForkFull.lean#L13)
· [`regularization_list_output_average_full_fork`](OnlineReachabilityPreservers/ForkFull.lean#L15)
· [`regularization_literal_output_average_full_fork`](OnlineReachabilityPreservers/ForkFull.lean#L58)

### Original averages for dense full exclusion

This partial result for the cleaning step in Lemma 39 uses the **input** averages. Write k = h+5 with h ≥ 2. For positive n,p take p simple indexed rows on n vertices, of mass M, with no full bridge through k. Assume

    M ≥ 100nk,   M ≥ 100p,   M⁵ ≥ 100 · 2^(h+3) · 200⁴ · n³p³.

Then within the two budgets we obtain simple full-k-free rows of mass H with M/16 ≤ H ≤ M and all four factor-four caps relative to M/n and M/p. Distinct nonempty inputs allow distinct nonempty outputs at the same loss. This is a sufficient condition. The proof does not establish this density for extremizers, settle the unrestricted higher-cutoff case or compare the full and half maxima.

**Count without discarding a color class.** Put D = ⌊M/(100n)⌋ and L = ⌊M/(100p)⌋. Clip columns of degree at most D+h+5. In the clipped rows consider a terminal incidence (i,y) with a step x → y of span at least L and a return from y to x on at most h distinct rows avoiding i. Require more than D+h+4 rows with L later points after y. Fix one such return per incidence. There are L possible starts from x onward before y, D choices of second row j at y, L later points z on j and D external rows c at z. Avoid the return rows for j and c, and take i,j,c distinct. Require i,j to meet only at y and j,c only at z. At a given point on a row at most two other rows through it meet it again, one per direction by full 2- and 3-bridge exclusion. This pays for the extra exclusions even on nonlinear inputs.

For each coloring keep the records with i,j,c active and the return rows inactive. The return locks the first step in the active view, since it reaches x and can continue to the chosen start or farther on i. The ordered endpoint argument now only needs the two local unique intersections. The start and c recover the record, giving at most np records in each view. At most h+3 prescribed colors give each record a fraction at least 2^(-(h+3)) of all views. Thus the number B of these incidences satisfies B L D L D ≤ 2^(h+3) np. The fifth-power hypothesis gives B ≤ M/100.

**Split only after counting.** Split clipped rows at width ⌊4M/p⌋. Erase the counted terminals, last L positions per row, remaining sparse terminals and first L positions in each block after the first. For a crossed return of length at most h, the later parent endpoint (the start of the return) lies in the terminal mask or the boundary mask. The existing full split criterion applies. Clipping costs at most 2% of M, the four further charges at most 1%, 1%, 2% and 1% respectively. The proof uses the weaker retained fraction 9/10. There are at most 4p/3 block slots, so keeping up to p heaviest rows retains at least 3M/5. The width-capped cleaning theorem finishes.

[`Single`](OnlineReachabilityPreservers/LedgerNeighbors.lean#L11)
· [`parallel`](OnlineReachabilityPreservers/LedgerNeighbors.lean#L14)
· [`few`](OnlineReachabilityPreservers/LedgerNeighbors.lean#L19)
· [`meet_ordered`](OnlineReachabilityPreservers/LedgerMeet.lean#L12)
· [`meet`](OnlineReachabilityPreservers/LedgerMeet.lean#L40)
· [`See`](OnlineReachabilityPreservers/LedgerMask.lean#L10)
· [`mask_count`](OnlineReachabilityPreservers/LedgerMask.lean#L13)
· [`view`](OnlineReachabilityPreservers/LedgerView.lean#L13)
· [`part`](OnlineReachabilityPreservers/LedgerView.lean#L16)
· [`showStep`](OnlineReachabilityPreservers/LedgerView.lean#L19)
· [`showLock`](OnlineReachabilityPreservers/LedgerView.lean#L22)
· [`starts`](OnlineReachabilityPreservers/LedgerView.lean#L50)
· [`choose_rows`](OnlineReachabilityPreservers/LedgerChoice.lean#L11)
· [`continuations`](OnlineReachabilityPreservers/LedgerChoice.lean#L28)
· [`external`](OnlineReachabilityPreservers/LedgerChoice.lean#L44)
· [`single_view`](OnlineReachabilityPreservers/LedgerRecord.lean#L11)
· [`Visible`](OnlineReachabilityPreservers/LedgerRecord.lean#L14)
· [`recover`](OnlineReachabilityPreservers/LedgerRecord.lean#L19)
· [`visible_of_seen`](OnlineReachabilityPreservers/LedgerRecord.lean#L30)
· [`Long`](OnlineReachabilityPreservers/LedgerCount.lean#L11)
· [`count`](OnlineReachabilityPreservers/LedgerCount.lean#L15)
· [`far`](OnlineReachabilityPreservers/LedgerLoss.lean#L13)
· [`far_count`](OnlineReachabilityPreservers/LedgerLoss.lean#L17)
· [`loss`](OnlineReachabilityPreservers/LedgerLoss.lean#L24)
· [`split`](OnlineReachabilityPreservers/LedgerSplit.lean#L13)
· [`charge`](OnlineReachabilityPreservers/LedgerScale.lean#L7)
· [`trim`](OnlineReachabilityPreservers/LedgerTrim.lean#L12)
· [`regularization_list_frozen_full_dense`](OnlineReachabilityPreservers/LedgerFull.lean#L14)
· [`regularization_list_frozen_full_dense_distinct`](OnlineReachabilityPreservers/LedgerFull.lean#L55)

### Half six at the original averages in two density regimes

For Lemma 23 take p simple indexed paths on n vertices, with n,p positive, half-bridge exclusion through six and total mass M. In either of the following cases we obtain simple half-six-free paths within the two budgets, with all four factor-four caps at the **original** averages. Distinct nonempty inputs admit distinct nonempty outputs with the same bounds.

* If M ≥ 20n, M ≥ 20p and M³ ≥ 320 · 40² · n³p, the output mass H satisfies M/294 ≤ H ≤ M. No additional structural hypothesis is used.
* If M ≥ 300n, M ≥ 100p and M⁴ ≥ 6400 · 200³ · n³p², assume that the canonical vertex split at width ⌊4M/n⌋ preserves half-six exclusion. Then M/12 ≤ H ≤ M. The indexed proof only needs exclusion on the copies. This condition holds, for instance, if degrees are already capped.

These are sufficient conditions. They do not establish the required density for extremizers or resolve arbitrary inputs. On the diagonal the exponents of the two thresholds are 4/3 and 5/4 respectively, with different constants and hypotheses.

**Choosing a later path.** At a terminal incidence (i,y) consider only later paths j offering L further positions after y. At most one such j can go from y to another point of i. Indeed two such choices either duplicate a comparison or make a transitive triangle ending on i against a later direct path. Exclude this exception. Thus whenever j goes from y to z, z lies outside i. No global assumption about intersections is needed.

**Recovering a route.** Suppose a step t → y on i admits a return y to t on at most two distinct other paths. Choose x from t up to but excluding y on i. Give i and j color one and all return paths color zero. The return, possibly extended from t to x on i, avoids any arrival at z. An intermediate arrival would duplicate y → z, and the landing and extension lie on i. The same argument permits moving x farther inward.

Consider two visible routes x → y → z and x → w → z. Crosswise path coincidences violate either the exclusion of a repeated comparison or the later-path condition above. With four different paths, reverse the first step of the route whose second path is later, then follow the other route. This gives at most five steps competing with the later direct step, with an earlier final arrival even after erasing repeated vertices. If first paths coincide, order y,w on that path. If second paths coincide, order them there. In either case different middle vertices would yield a transitive triangle with reversible first step. Its direct path must be earlier than its last path. Reversing the first step and appending the direct path now violates half exclusion. Thus x,z determine the middle vertex and both paths.

**Counting and cleaning.** Let N be the number of vertices in the family being counted. Count B terminal incidences as above with returning span at least S and at least D+3 later eligible paths. Fix one return per incidence. There are S choices of start, D later eligible paths after exclusions and L end choices. Each record is visible in at least 1/16 of all colorings, so B S D L ≤ 16 N². The last L positions per path and last D+3 eligible paths per vertex cost at most pL + N(D+3).

For the cubic test use N = n, D = ⌊M/(20n)⌋, L = ⌊M/(20p)⌋ and S = 1. Erasing all three charges retains at least 7M/10 and eliminates every one- or two-step return on distinct other paths against a surviving comparison. The existing cycle-free cleaning result applies. For the fourth-power test first split vertices, giving N ≤ 2n. Take D = ⌊M/(100n)⌋ and S = L = ⌊M/(100p)⌋. Split paths at width ⌊4M/p⌋. In addition to the three charges, erase the first L positions in each block after the first. This hits every short return across blocks at its starting vertex, the later endpoint on the parent path. At least 93M/100 survives before budget trimming.

[`Clear`](OnlineReachabilityPreservers/ArcLater.lean#L11)
· [`exception`](OnlineReachabilityPreservers/ArcLater.lean#L14)
· [`cross`](OnlineReachabilityPreservers/ArcLater.lean#L31)
· [`Reverse`](OnlineReachabilityPreservers/ArcReverse.lean#L11)
· [`Reverse.inward`](OnlineReachabilityPreservers/ArcReverse.lean#L16)
· [`back`](OnlineReachabilityPreservers/ArcReverse.lean#L47)
· [`reject`](OnlineReachabilityPreservers/ArcContest.lean#L10)
· [`triangle`](OnlineReachabilityPreservers/ArcContest.lean#L31)
· [`Seen`](OnlineReachabilityPreservers/ArcRecover.lean#L10)
· [`recover`](OnlineReachabilityPreservers/ArcRecover.lean#L40)
· [`wide`](OnlineReachabilityPreservers/ArcChoice.lean#L11)
· [`later`](OnlineReachabilityPreservers/ArcChoice.lean#L14)
· [`interval`](OnlineReachabilityPreservers/ArcChoice.lean#L17)
· [`starts`](OnlineReachabilityPreservers/ArcChoice.lean#L26)
· [`choose`](OnlineReachabilityPreservers/ArcChoice.lean#L38)
· [`charge`](OnlineReachabilityPreservers/ArcScale.lean#L8)
· [`far`](OnlineReachabilityPreservers/ArcCount.lean#L11)
· [`count`](OnlineReachabilityPreservers/ArcCount.lean#L17)
· [`loss`](OnlineReachabilityPreservers/ArcLoss.lean#L10)
· [`split`](OnlineReachabilityPreservers/ArcSplit.lean#L13)
· [`repair`](OnlineReachabilityPreservers/ArcSix.lean#L15)
· [`regularization_list_frozen_half_six_dense`](OnlineReachabilityPreservers/ArcSix.lean#L40)
· [`cubic`](OnlineReachabilityPreservers/ArcPurge.lean#L12)
· [`purge`](OnlineReachabilityPreservers/ArcPurge.lean#L31)
· [`regularization_list_frozen_half_six_cubic`](OnlineReachabilityPreservers/ArcFrozen.lean#L12)
· [`regularization_list_frozen_half_six_cubic_distinct`](OnlineReachabilityPreservers/ArcFrozen.lean#L26)
· [`regularization_list_frozen_half_six_dense_distinct`](OnlineReachabilityPreservers/ArcFrozen.lean#L42)

### Half exclusion through any cutoff at least six at the original averages

Here is a sufficient density condition for the cleaning in Lemma 23. Let k = h+4 with h ≥ 2. For positive n,p start with p simple indexed paths on n vertices with half exclusion through k and total mass M. Assume

    M ≥ 20n(h+1),   M ≥ 20ph,   M³ ≥ 40³ (4h)⁴ n³p.

There is a simple output within both budgets with **the same half cutoff**, mass M/294 ≤ H ≤ M and all four factor-four caps relative to M/n and M/p. Distinct nonempty inputs allow distinct nonempty outputs with the same guarantee. No vertex-split or intersection condition is required. At h = 2 the separate half-six cubic test has smaller constants. This proof does not show that extremizers satisfy these hypotheses. The unrestricted form and the comparison to full exclusion remain open here.

**Preserving the order of the final arrival.** A terminal incidence (i,y) has a returning step if some t → y on i admits a return from y to t on at most h distinct other paths. Fix one such return. Reserve the paths of the entire chosen return. Keep only the suffix after its last visit to y and reserve all vertices reached on that suffix. The reserved vertices exclude y. Pick a start x from t up to but excluding y on path i. Continue from y along a later path j to z. Avoid reserved paths and endpoints z in the reserved set. As in the half-six argument, exclude the one possible later path going from y to any point of i.

Make i,j,y,z active and keep all reserved labels inactive. If two visible routes from x to z have four different paths, reverse the first step of the route with the later second path. The reverse uses at most h auxiliary steps, then possibly one step on i. Append the other two steps. Every arrival at z on this walk is earlier than j, since auxiliary steps land at inactive vertices, i precedes j and the other second path precedes j. Erasing repeated vertices preserves this fact. The resulting half bridge has size at most h+4. Shared first or second paths reduce to the reversible triangle argument. In the shared-second case the direct comparison used as a river ends at the other route's middle vertex, which is also active. Thus the two endpoints recover the record.

**Counting over colorings.** Use 4h colors with just one active color, independently on the disjoint union of paths and vertices. A record prescribes at most four active labels and at most 2h inactive labels. The inactive requirements cost at most a factor of two by the elementary bound bʳ ≤ 2(b−1)ʳ for 2r ≤ b and b positive. This gives a polynomial dependence on the cutoff.

Put D = ⌊M/(20n)⌋ and L = ⌊M/(20p)⌋. A terminal with returning span at least S and at least D+h+1 later paths offering L+h further positions supplies S D L records. Consequently the number B of such terminals satisfies B S D L ≤ 2(4h)⁴ n². Set S = 1. The cubic hypothesis gives B ≤ M/20. Also discard the last L+h positions per path and the last D+h+1 eligible paths at each vertex. These three charges together cost at most M/4. The Lean proof uses the weaker retained share 7/10. No surviving comparison has a return on at most h distinct other paths, so the existing cycle-free cleaning theorem gives the stated caps and budgets.

[`Return`](OnlineReachabilityPreservers/BeaconBack.lean#L12)
· [`Return.inward`](OnlineReachabilityPreservers/BeaconBack.lean#L17)
· [`back`](OnlineReachabilityPreservers/BeaconBack.lean#L25)
· [`reject`](OnlineReachabilityPreservers/BeaconContest.lean#L10)
· [`triangle`](OnlineReachabilityPreservers/BeaconContest.lean#L31)
· [`Seen`](OnlineReachabilityPreservers/BeaconRecover.lean#L11)
· [`recover`](OnlineReachabilityPreservers/BeaconRecover.lean#L44)
· [`choose`](OnlineReachabilityPreservers/BeaconChoice.lean#L29)
· [`odds`](OnlineReachabilityPreservers/BeaconOdds.lean#L8)
· [`active`](OnlineReachabilityPreservers/BeaconMask.lean#L10)
· [`pay`](OnlineReachabilityPreservers/BeaconMask.lean#L13)
· [`mask_count`](OnlineReachabilityPreservers/BeaconAverage.lean#L9)
· [`far`](OnlineReachabilityPreservers/BeaconCount.lean#L14)
· [`count`](OnlineReachabilityPreservers/BeaconCount.lean#L20)
· [`loss`](OnlineReachabilityPreservers/BeaconLoss.lean#L11)
· [`cubic`](OnlineReachabilityPreservers/BeaconPurge.lean#L12)
· [`purge`](OnlineReachabilityPreservers/BeaconPurge.lean#L31)
· [`regularization_list_frozen_half_cubic`](OnlineReachabilityPreservers/BeaconFrozen.lean#L11)
· [`regularization_list_frozen_half_cubic_distinct`](OnlineReachabilityPreservers/BeaconFrozen.lean#L28)

### Lemma 23 at half cutoff h+4 after vertex repair

For simple indexed paths of mass M on n vertices and p paths with n,p positive and h ≥ 2, assume M ≥ 100n(h+1), M ≥ 100ph and M⁴ ≥ 800(4h)⁴ 200³ n³p². Split vertices by occurrence rank at width ⌊4M/n⌋. If these copies exclude half bridges through h+4, the original budgets and factor-four caps can be met with mass between M/12 and M. If deleting up to a tenth of the incidences suffices for this exclusion, M/64 suffices instead. The indexed outputs are simple and obey the same exclusion. For distinct nonempty input paths also satisfying the original exclusion the outputs can be made distinct and nonempty. At n=p the density threshold grows as n^(5/4) for fixed h. The extra repair hypothesis remains open in general. This does not settle unrestricted Lemma 23.

**Why only short returns across cuts matter.** Allow separated pieces with holes, ordered monotonically by parent. Measure earlier and later by position on the common parent. Forbid returns in the parent family from a later piece to an earlier one along at most h distinct other parents. A short route on distinct pieces compresses to distinct parents. When prepending a repeated parent, the portion before its next appearance avoids it and so cannot go backward between the two pieces. Replace both steps and that portion by one comparison. Keep witnesses for both endpoints separately. If the parent of two external pieces occurs in the compressed route, apply the same argument on both sides of its occurrence.

In a forbidden half bridge, adjacent arcs and the river at either end have different parents by disjointness. The first and last arcs cannot share a parent by the two-path exclusion and the river comparison. A repeated river parent on an interior arc would force a backward return on the prefix or suffix. The one extra arc that could make the return too long would already give a parallel comparison with the adjacent end arc. Between repeated arc parents there are now at most h intervening arcs. Shortening forward repetitions leaves a forbidden bridge on the parents.

**Budget.** Delete long-return terminal incidences and trim the first ⌊M/(100p)⌋ positions of every path block after the first. For a short return crossing a boundary, the trim removes its starting vertex, the later endpoint on the parent. With at most 2n vertices the combined path loss is at most 8% of M. Even after vertex repair at least 82% remains. Each expanded budget is at most 39/31 times its original value. Trimming back to the original budgets and enforcing lower caps gives the stated M/64 bound.

**Lemma 39 at full cutoff h+5.** With the same numerical hypotheses and full exclusion through h+5 on the simple input, the vertex copies preserve full exclusion unconditionally. Apply the path repair using half exclusion through h+4 and keep the certificate excluding backward returns of length at most h on distinct other parents. The full projection test at cutoff h+5 needs exactly this radius. Thus at least M/12 survives within both original budgets and all four original caps, also for distinct nonempty paths. This is a bound relative to the full input mass M. It does not compare that mass to the half extremum printed in Lemma 39.

[`On`](OnlineReachabilityPreservers/SpliceTrace.lean#L11)
· [`Trace`](OnlineReachabilityPreservers/SpliceTrace.lean#L14)
· [`Trace.route`](OnlineReachabilityPreservers/SpliceTrace.lean#L20)
· [`Trace.more`](OnlineReachabilityPreservers/SpliceTrace.lean#L25)
· [`Trace.cut`](OnlineReachabilityPreservers/SpliceTrace.lean#L34)
· [`Safe`](OnlineReachabilityPreservers/SpliceShort.lean#L10)
· [`Safe.forward`](OnlineReachabilityPreservers/SpliceShort.lean#L15)
· [`compress`](OnlineReachabilityPreservers/SpliceShort.lean#L24)
· [`blocked`](OnlineReachabilityPreservers/SpliceInterval.lean#L11)
· [`interval`](OnlineReachabilityPreservers/SpliceInterval.lean#L30)
· [`project`](OnlineReachabilityPreservers/SpliceProject.lean#L10)
· [`charge`](OnlineReachabilityPreservers/SpliceScale.lean#L8)
· [`Safe.full`](OnlineReachabilityPreservers/SpliceFull.lean#L10)
· [`split`](OnlineReachabilityPreservers/SpliceSplit.lean#L14)
· [`repair`](OnlineReachabilityPreservers/SpliceRepair.lean#L16)
· [`room`](OnlineReachabilityPreservers/SpliceBudget.lean#L12)
· [`budget`](OnlineReachabilityPreservers/SpliceBudget.lean#L20)
· [`regularization_list_frozen_half_fourth_power`](OnlineReachabilityPreservers/SpliceFrozen.lean#L16)
· [`regularization_list_frozen_half_fourth_power_distinct`](OnlineReachabilityPreservers/SpliceFrozen.lean#L47)
· [`Repairable`](OnlineReachabilityPreservers/SpliceCopies.lean#L12)
· [`regularization_list_frozen_half_fourth_power_after_repair`](OnlineReachabilityPreservers/SpliceCopies.lean#L18)
· [`regularization_list_frozen_half_fourth_power_after_repair_distinct`](OnlineReachabilityPreservers/SpliceCopies.lean#L52)
· [`regularization_list_frozen_full_fourth_power`](OnlineReachabilityPreservers/SpliceFullFrozen.lean#L14)
· [`regularization_list_frozen_full_fourth_power_distinct`](OnlineReachabilityPreservers/SpliceFullFrozen.lean#L54)

### Lemma 23 at the fourth-power threshold without vertex repair

For h ≥ 2, take p simple indexed paths on n vertices with half exclusion through h+4, n and p positive and M total incidences. Assume

    M ≥ 30n(h+1),   M ≥ 30ph,   M⁴ ≥ 30 · 2^(2h+7) · 60³ · n³p².

Within the original budgets one can retain between M/294 and M incidences, with the same half exclusion and all four factor-four bounds relative to M/n and M/p. Distinct nonempty inputs allow distinct nonempty outputs. No vertex repair or intersection hypothesis is needed. For fixed h and equal budgets this reduces the sufficient growth rate from n^(4/3) in the cubic test to n^(5/4). The earlier tests still offer different dependence on h, p and retention. No proof here forces this density at a general maximum.

**Earlier paths provide witnesses.** Put D = ⌊M/(30n)⌋, L = ⌊M/(30p)⌋ and T = D+h+1. For each z clip the incidences (j,z) with fewer than T earlier paths c through z such that j never goes from z to another point of c. At most 2T+1 incidences per vertex are clipped. Indeed, among the clipped paths other than the last two, every one is eligible for at least one of the last two by the one-exception lemma. The external comparisons on c always refer to the original family.

**Counting even adjacent returns.** For each remaining terminal (i,y) with a step x → y reversible on at most h distinct other paths and at least T later paths with L+h successors of y, fix a witness. Use the suffix of the return beginning at its last occurrence of y. Reserve the arrivals of this suffix and all path labels of the original return. Choose D later paths j and L endpoints z on each as in the half cubic argument. For each z choose D eligible external paths c avoiding i and the reverse. Activate i,j,c and y,z and deactivate the reserved labels. On a second copy of the vertex set mark y and leave z unmarked.

Within one coloring, (x,c) recovers the record. Equal endpoints follow from the two-step recovery theorem. For different endpoints orient z → v on c, writing the other route as x → w → v on a,b. Eligibility forces j ≠ b, and the earlier-path intersection argument gives i ≠ b. Follow the second reverse from w to x, then use i,j,c to v. The reverse avoids all active paths and never lands at v. The marker excludes y = v. Thus the last arrival is earlier than b, which contradicts half exclusion using b as the direct path. The size is at most h+4 since we use the exact x. This works even if i = a.

With at most 2h+7 prescribed bits, the terminal count B satisfies B D² L ≤ 2^(2h+7) np. The density test gives 30B ≤ M. Clipping costs at most 5M/30. Short suffixes, low counts of later paths and these B terminals together cost at most another 5M/30. The remaining two thirds suffice for the original-average fitting theorem because every return of length at most h against a surviving comparison has been removed.

[`Record`](OnlineReachabilityPreservers/HarborRecover.lean#L11)
· [`ordered`](OnlineReachabilityPreservers/HarborRecover.lean#L24)
· [`recover`](OnlineReachabilityPreservers/HarborRecover.lean#L66)
· [`pool`](OnlineReachabilityPreservers/HarborColumn.lean#L12)
· [`poor`](OnlineReachabilityPreservers/HarborColumn.lean#L16)
· [`column`](OnlineReachabilityPreservers/HarborColumn.lean#L19)
· [`clip`](OnlineReachabilityPreservers/HarborClip.lean#L11)
· [`external`](OnlineReachabilityPreservers/HarborClip.lean#L31)
· [`lit`](OnlineReachabilityPreservers/HarborMask.lean#L12)
· [`dark`](OnlineReachabilityPreservers/HarborMask.lean#L15)
· [`cost`](OnlineReachabilityPreservers/HarborMask.lean#L17)
· [`apart`](OnlineReachabilityPreservers/HarborMask.lean#L27)
· [`record`](OnlineReachabilityPreservers/HarborMask.lean#L36)
· [`count`](OnlineReachabilityPreservers/HarborCount.lean#L11)
· [`quartic`](OnlineReachabilityPreservers/HarborPurge.lean#L11)
· [`purge`](OnlineReachabilityPreservers/HarborPurge.lean#L31)
· [`regularization_list_frozen_half_quartic`](OnlineReachabilityPreservers/HarborFrozen.lean#L11)
· [`regularization_list_frozen_half_quartic_distinct`](OnlineReachabilityPreservers/HarborFrozen.lean#L28)

### Quadratic dependence on the cutoff in two density tests

Consider p simple indexed paths on n vertices, n,p positive, h ≥ 2 and M total incidences. Both tests preserve the original budgets, the same exclusion and all four factor-four bounds at the original means M/n and M/p. Distinct nonempty inputs allow distinct nonempty outputs.

* For half exclusion through h+4, assume M ≥ 30n(h+1), M ≥ 30ph and M⁴ ≥ 30 · 23h² · 60³ · n³p². One can retain between M/294 and M incidences. This replaces the factor 2^(2h+7) in the earlier fourth-power test.
* For full exclusion through h+5, assume M ≥ 100n(h+5), M ≥ 100p and M⁵ ≥ 100 · 23h² · 200⁴ · n³p³. One can retain between M/16 and M incidences. The previous factor 2^(h+3) still gives a useful alternative for small h.

These are sufficient conditions for the original-average cleaning in Lemmas 23 and 39. The bounds concern the mass of the supplied system. They do not show that arbitrary maximizers meet these tests or settle the comparison to the half maximum in Lemma 39.

**Why two active paths suffice.** In both counts a key consists of a starting vertex and an external path c. To compare two records with this key, set c active after the key is fixed. It was already disjoint from both reserved returns. Thus each record needs only two randomly active path labels against at most h inactive ones. Count ordered pairs of records with two separate copies of the path labels. The four-label estimate with 4h colors bounds the squared record count by 2(4h)⁴ times the squared key count. Since 512 ≤ 23², the cost per key is at most 23h².

**Eliminating random vertex labels in the half case.** Put D = ⌊M/(30n)⌋ and L = ⌊M/(30p)⌋. Keep the original start x of a reversible comparison x → y. For each of at most h reserved landings v there is at most one candidate second path j with y → v. Discard these candidates from D+h choices. Every successor of y on a remaining j now avoids this record's reserved landings. This is enough even when the two records have a common second path and different middle vertices. For each endpoint z take D+1 eligible external paths through z. Only one can contain y, since it would have to carry z → y. Discard it. Membership in the shared c now distinguishes the endpoint from the middle vertex for both records.

Clipping uses threshold D+h+2 and the terminal count requires D+2h+1 later paths with at least L+h successors. The combined loss is at most n(3D+4h+6)+p(L+h)+M/30 ≤ 11M/30. The remaining 19M/30 suffice for the original-average fitting argument.

[`pairs`](OnlineReachabilityPreservers/TwinMask.lean#L10)
· [`pin`](OnlineReachabilityPreservers/TwinPin.lean#L9)
· [`three`](OnlineReachabilityPreservers/TwinPin.lean#L33)
· [`count_full`](OnlineReachabilityPreservers/TwinFullCount.lean#L12)
· [`full_far_count`](OnlineReachabilityPreservers/TwinFullCount.lean#L63)
· [`full_charge`](OnlineReachabilityPreservers/TwinScale.lean#L7)
· [`regularization_list_frozen_full_dense_quadratic`](OnlineReachabilityPreservers/TwinFull.lean#L16)
· [`regularization_list_frozen_full_dense_quadratic_distinct`](OnlineReachabilityPreservers/TwinFull.lean#L57)
· [`equal_end`](OnlineReachabilityPreservers/TwinEqual.lean#L35)
· [`recover_half`](OnlineReachabilityPreservers/TwinDifferent.lean#L54)
· [`choices`](OnlineReachabilityPreservers/TwinSelect.lean#L20)
· [`external`](OnlineReachabilityPreservers/TwinSelect.lean#L41)
· [`flag`](OnlineReachabilityPreservers/TwinRecord.lean#L13)
· [`gate`](OnlineReachabilityPreservers/TwinRecord.lean#L14)
· [`record`](OnlineReachabilityPreservers/TwinRecord.lean#L16)
· [`count_half`](OnlineReachabilityPreservers/TwinHalfCount.lean#L12)
· [`quartic`](OnlineReachabilityPreservers/TwinPurge.lean#L11)
· [`purge`](OnlineReachabilityPreservers/TwinPurge.lean#L31)
· [`regularization_list_frozen_half_quartic_quadratic`](OnlineReachabilityPreservers/TwinHalf.lean#L11)
· [`regularization_list_frozen_half_quartic_quadratic_distinct`](OnlineReachabilityPreservers/TwinHalf.lean#L28)

### Original averages from forests of reversible comparisons

For h ≥ 1 call a comparison x → y on path i reversible if y can reach x in at most h comparisons on distinct paths other than i. Ignore the directions of these pairs separately on each path. Assume that deleting at most M/49 incidences from the system makes the reversible pairs on each path a forest, where reversibility is recomputed after the deletion. Lean uses a rooted certificate with increasing rank and at most one parent per vertex, covering every such pair in either orientation. For example, if every terminal on a path has at most one reversible predecessor there, the path order itself gives the certificate with no deletion.

Take p simple indexed paths on n vertices, n and p positive, with input mass M ≥ max(n,p). At half cutoff h+4 or full cutoff h+5 this test gives a simple system within both budgets, with the same exclusion, mass between M/294 and M, and all four factor-four bounds at the original means M/n and M/p. For distinct nonempty paths it suffices to assume M ≥ n and the outputs can be distinct and nonempty. These sufficient conditions for Lemmas 23 and 39 do not assume a fourth- or fifth-power density bound. The forest condition is an extra hypothesis. The full result uses the full input mass.

**A common order across paths.** Draw a uniform permutation of the vertices. Work within a single path. Among vertices with children in its remaining forest, take one of greatest rank. Its children are leaves. If it has two or more children, process two of them. All forest edges touching those two meet at their parent. If it has just one, process that leaf together with its parent. The only other possible incident edge is the one from the grandparent. In both cases at most two edges are involved, with a common center. The directions required by the path order can always be met by some ordering of the three vertices, which occurs with probability 1/6. One edge alone succeeds with probability 1/2. On failure, deleting the center suffices. Recurse without the two processed vertices, allowing the center to be charged more than once.

Thus the expected deletion cost is at most 5/6 per two vertices. One common permutation leaves at least 7/12 of the mass across all paths. On any short directed cycle on distinct paths, every step would be reversible by rotating the cycle. It would therefore strictly increase the same permutation rank at every step, which is impossible. Since (48/49)(7/12) = 4/7, the resulting system meets the earlier fitting threshold even after the preliminary deletion.

[`good`](OnlineReachabilityPreservers/GroveOrder.lean#L10)
· [`swap_left`](OnlineReachabilityPreservers/GroveOrder.lean#L13)
· [`swap_right`](OnlineReachabilityPreservers/GroveOrder.lean#L19)
· [`six`](OnlineReachabilityPreservers/GroveOrder.lean#L25)
· [`Cheap`](OnlineReachabilityPreservers/GrovePrices.lean#L9)
· [`three`](OnlineReachabilityPreservers/GrovePrices.lean#L13)
· [`two`](OnlineReachabilityPreservers/GrovePrices.lean#L20)
· [`price`](OnlineReachabilityPreservers/GrovePrices.lean#L37)
· [`Back`](OnlineReachabilityPreservers/GroveRotate.lean#L10)
· [`UniqueStart`](OnlineReachabilityPreservers/GroveRotate.lean#L13)
· [`no_cycle`](OnlineReachabilityPreservers/GroveRotate.lean#L33)
· [`Rise`](OnlineReachabilityPreservers/GroveSigns.lean#L9)
· [`relaxed`](OnlineReachabilityPreservers/GroveSigns.lean#L12)
· [`fork`](OnlineReachabilityPreservers/GroveSigns.lean#L21)
· [`chain`](OnlineReachabilityPreservers/GroveSigns.lean#L30)
· [`pair`](OnlineReachabilityPreservers/GroveSigns.lean#L39)
· [`Step`](OnlineReachabilityPreservers/GroveStep.lean#L10)
· [`step`](OnlineReachabilityPreservers/GroveStep.lean#L15)
· [`erase`](OnlineReachabilityPreservers/GroveErase.lean#L9)
· [`average`](OnlineReachabilityPreservers/GroveAverage.lean#L9)
· [`Forest`](OnlineReachabilityPreservers/GroveForest.lean#L14)
· [`UniqueStart.forest`](OnlineReachabilityPreservers/GroveForest.lean#L20)
· [`prune`](OnlineReachabilityPreservers/GroveForest.lean#L23)
· [`Near`](OnlineReachabilityPreservers/GroveNear.lean#L9)
· [`Forest.near`](OnlineReachabilityPreservers/GroveNear.lean#L13)
· [`core`](OnlineReachabilityPreservers/GroveNear.lean#L16)
· [`regularization_list_frozen_half_near_forest`](OnlineReachabilityPreservers/GroveFrozen.lean#L11)
· [`regularization_list_frozen_half_near_forest_distinct`](OnlineReachabilityPreservers/GroveFrozen.lean#L23)
· [`regularization_list_frozen_full_near_forest`](OnlineReachabilityPreservers/GroveFrozen.lean#L37)
· [`regularization_list_frozen_full_near_forest_distinct`](OnlineReachabilityPreservers/GroveFrozen.lean#L49)

### Original-average cleaning with a global count of reversible pairs

For positive h mark x before y on row i if y returns to x in at most h steps on distinct other rows. Count each (i,x,y) once. For simple indexed paths with positive n,p and total incidence mass M ≥ max(n,p), the condition **49 E ≤ 51 M** on this total count E suffices for original-average cleaning at half cutoff h+4 or full cutoff h+5, assuming the corresponding exclusion. The output has the same exclusion, at most n vertices and p rows, mass between M/294 and M and factor-four caps relative to M/n and M/p. For distinct nonempty input rows M ≥ p follows automatically.

More generally delete R incidences first and recompute the marked pairs. On each row with e pairs on s vertices, a distinct starts and b distinct ends, assign weight w = min(3s+7e, 24 min(a,b)). It suffices that 168R + 7∑w ≤ 72M. Choose a single random vertex order. In each row process the first remaining vertex in path order. A star with two outgoing pairs costs at most 16 units in expectation (24 units per deletion). With a single outgoing pair also process its neighbor, charging at most 20 for two incident pairs. Larger stars cost at most 24. This pays for making all surviving marked pairs increase in the common order. Rotating a short cycle on distinct rows would then give a strict increase around the cycle. Averaging retains at least 4M/7 before the existing splitting argument.

The general weighted allowance strictly extends the earlier near-forest criterion. This implication uses the preliminary deletions and need not test the count on the unmodified input. The two rows [0,1,2] and [2,1,0] exclude all full bridges and meet the count test for every positive h. The earlier allowance permits no deletion here and the marked triangle cannot be a rooted forest. This separates two sufficient conditions. It leaves unrestricted higher cutoffs open.

[`Pays`](OnlineReachabilityPreservers/GladeCost.lean#L9)
· [`Pays.join`](OnlineReachabilityPreservers/GladeCost.lean#L15)
· [`empty`](OnlineReachabilityPreservers/GladeCost.lean#L31)
· [`center`](OnlineReachabilityPreservers/GladeCost.lean#L34)
· [`event`](OnlineReachabilityPreservers/GladeCost.lean#L40)
· [`single`](OnlineReachabilityPreservers/GladeLocal.lean#L10)
· [`source`](OnlineReachabilityPreservers/GladeLocal.lean#L25)
· [`double`](OnlineReachabilityPreservers/GladeLocal.lean#L42)
· [`Pays.raise`](OnlineReachabilityPreservers/GladeStar.lean#L10)
· [`root`](OnlineReachabilityPreservers/GladeStar.lean#L14)
· [`leaf`](OnlineReachabilityPreservers/GladeStar.lean#L33)
· [`strip`](OnlineReachabilityPreservers/GladeStrip.lean#L10)
· [`bound`](OnlineReachabilityPreservers/GladeStrip.lean#L57)
· [`support`](OnlineReachabilityPreservers/GladeEndpoint.lean#L10)
· [`weight`](OnlineReachabilityPreservers/GladeEndpoint.lean#L12)
· [`cover`](OnlineReachabilityPreservers/GladeEndpoint.lean#L16)
· [`score`](OnlineReachabilityPreservers/GladeEndpoint.lean#L22)
· [`average`](OnlineReachabilityPreservers/GladeEndpoint.lean#L37)
· [`pairs`](OnlineReachabilityPreservers/GladePairs.lean#L11)
· [`mem_pairs`](OnlineReachabilityPreservers/GladePairs.lean#L14)
· [`support_bound`](OnlineReachabilityPreservers/GladePairs.lean#L19)
· [`forest_bound`](OnlineReachabilityPreservers/GladePairs.lean#L29)
· [`Budget`](OnlineReachabilityPreservers/GladeBudget.lean#L9)
· [`total`](OnlineReachabilityPreservers/GladeBudget.lean#L14)
· [`of_count`](OnlineReachabilityPreservers/GladeBudget.lean#L21)
· [`of_near`](OnlineReachabilityPreservers/GladeBudget.lean#L27)
· [`prune`](OnlineReachabilityPreservers/GladeCore.lean#L9)
· [`core`](OnlineReachabilityPreservers/GladeCore.lean#L33)
· [`regularization_list_frozen_half_return_budget`](OnlineReachabilityPreservers/GladeFrozen.lean#L11)
· [`regularization_list_frozen_half_return_budget_distinct`](OnlineReachabilityPreservers/GladeFrozen.lean#L23)
· [`regularization_list_frozen_full_return_budget`](OnlineReachabilityPreservers/GladeFrozen.lean#L37)
· [`regularization_list_frozen_full_return_budget_distinct`](OnlineReachabilityPreservers/GladeFrozen.lean#L49)
· [`rows`](OnlineReachabilityPreservers/GladeExample.lean#L9)
· [`free`](OnlineReachabilityPreservers/GladeExample.lean#L15)
· [`allowed`](OnlineReachabilityPreservers/GladeExample.lean#L23)
· [`strict`](OnlineReachabilityPreservers/GladeStrict.lean#L31)

### Constant retention at full cutoff eight

For **every** simple indexed family of positive mass M excluding full bridges through eight, there is a simple full-eight-free family within both budgets, with mass H satisfying

    H ≤ M ≤ 1081600 H.

All four factor-four caps use the **output averages**. For a feasible maximum of distinct nonempty paths at positive budgets the output can be distinct and nonempty with a further factor of 18. This removes the square-root logarithmic loss above and needs no restriction on nested returns. It does not prove the starting-average version or the comparison with the half maximum in Lemma 39.

For M ≤ 50 max(n,p) apply the linear construction. Otherwise first enforce unique intersections and remove directed comparison triangles, retaining K ≥ M/50 incidences. Divide each remaining row into consecutive blocks of width W = ⌊K/p⌋. Mark a position x on row P if three forward steps off P can take x to a strictly earlier block of P. If at least K/13 positions are unmarked keep just those. Otherwise choose one such return for each marked position. A row coloring keeps at least one twelfth of the marked positions and excludes the three chosen rows from the surviving rows. Thus either choice keeps at least K/13 positions.

**Why a new eight-bridge is impossible.** A river and an arc from the same parent would force nested pairs, impossible for disjoint consecutive blocks. The projected competing walk therefore avoids the river parent. It has exactly seven steps and repeats a parent P at steps a and a+4, counting from zero. The second step lies entirely before the first on P. Their distinct blocks force the first step to end at a marked position. This rules out the unmarked choice.

In the marked choice, write s → t for the river. Its reserved return from t lands strictly before s on the river parent, since both endpoints lie in one block. Continue along that parent to s. The two outside parts of the walk together have two steps, all off P. Following the suffix, the reserved return, the step to s and the prefix gives at most six steps off P from the end of the second P step to the start of the first. This competes with a forward comparison on P, contradicting the earlier walk exclusion through seven. The argument allows repeated vertices and rows in this bypass.

The block slots have total capacity at most 2K, hence at most 26 times the selected mass. The capacity trim costs a factor 16 · 13 · (4 · 26) = 21632 relative to K. Including the preliminary factor 50 gives the stated bound.

[`bypass`](OnlineReachabilityPreservers/RiverBypass.lean#L11)
· [`no_bypass`](OnlineReachabilityPreservers/RiverBypass.lean#L30)
· [`Crossing`](OnlineReachabilityPreservers/RiverRepeat.lean#L12)
· [`Reserve`](OnlineReachabilityPreservers/RiverRepeat.lean#L15)
· [`crossing_repeat`](OnlineReachabilityPreservers/RiverRepeat.lean#L20)
· [`split`](OnlineReachabilityPreservers/RiverSplit.lean#L11)
· [`select`](OnlineReachabilityPreservers/RiverChoice.lean#L10)
· [`trim`](OnlineReachabilityPreservers/RiverTrim.lean#L11)
· [`regularization_list_output_average_full_eight_constant`](OnlineReachabilityPreservers/RiverConstant.lean#L11)
· [`localOrderExtremal_output_average_full_eight_constant`](OnlineReachabilityPreservers/RiverConstant.lean#L60)
· [`localOrderDistinctExtremal_output_average_full_eight_constant`](OnlineReachabilityPreservers/RiverConstant.lean#L75)

### Constant retention through full cutoff ten

Fix 7 ≤ k ≤ 10. For every family of simple indexed paths of positive mass M excluding full bridges through k, Lean gives a family within both budgets with the same exclusion and mass H satisfying

    H ≤ M ≤ 406425600 H.

All four factor-four bounds use the **output averages**. This adds cutoffs nine and ten. The separate results at seven and eight give better constants. At a feasible maximum of distinct nonempty simple paths with positive budgets one may require distinct nonempty output paths at an extra factor of 18. This is a full-to-full result. It leaves the starting-average question from full cutoff eight and the half benchmark in Lemma 39 unresolved.

For M ≤ 50 max(n,p) use the linear construction. Otherwise remove opposite intersections and directed comparison triangles, keeping K ≥ M/50 positions. Split each path into consecutive blocks of width ⌊K/p⌋. For each position choose a shortest return to an earlier block on its path, using at most seven steps on distinct other paths. Assign class eight if none exists. Color paths to retain at least K/28 positions with all chosen return paths inactive. Keep the largest of the nine classes numbered zero through eight. This retains at least K/252 positions.

Suppose the selected blocks create a bridge. Follow the competing steps in order, recording their original paths. Between consecutive appearances of a path, a gap of at most six intervening steps must run backwards on that path by the walk exclusion through seven. Such a gap needs at least three steps by unique intersections and triangle exclusion. A longer gap would put that path at both ends of the chain, sharing the two river vertices. The river parent itself cannot appear. The initial and final gaps around such appearances would each need at least two steps, so each has length at most six and must descend. Descent throughout contradicts the two river endpoints being in the same block.

Some original path must repeat, since otherwise the original family already has a forbidden bridge. Take a closest repeated pair. The intervening steps use distinct paths and reach an earlier block, so the selected class supplies a return from the river terminal at most that long. Now take a widest pair on a path P. At most four steps lie outside this pair, so neither outside part can repeat a path. A repetition across the two parts would be wider still. These parts therefore use distinct paths, all different from P and the river parent.

Follow the suffix, the reserved river return, one river step to the river start, and the prefix. This competes with a forward comparison on P from the end of its second step to the start of its first. The reserved paths are inactive, so all paths on this route are distinct. Its length is at most the original chain length minus one. Erasing repeated vertices gives a forbidden original bridge. The original cutoff-ten argument used the bound both to limit gaps to six steps and to limit the exterior to four steps. The proof now uses the stronger argument below.

The block slots have capacity at most 2K in total. The capacity trim thus uses factors 252 and 504, giving 50 · 16 · 252 · 4 · 504 = 406425600.

[`block`](OnlineReachabilityPreservers/SpanTrace.lean#L12)
· [`Trace`](OnlineReachabilityPreservers/SpanTrace.lean#L39)
· [`Clean`](OnlineReachabilityPreservers/SpanTrace.lean#L58)
· [`segment`](OnlineReachabilityPreservers/SpanTrace.lean#L71)
· [`down`](OnlineReachabilityPreservers/SpanTrace.lean#L77)
· [`descending`](OnlineReachabilityPreservers/SpanOrder.lean#L12)
· [`off`](OnlineReachabilityPreservers/SpanOff.lean#L35)
· [`Cross`](OnlineReachabilityPreservers/SpanTrace.lean#L15)
· [`Supply`](OnlineReachabilityPreservers/SpanTrace.lean#L19)
· [`Pair`](OnlineReachabilityPreservers/SpanInside.lean#L12)
· [`exists_pair`](OnlineReachabilityPreservers/SpanInside.lean#L15)
· [`inside`](OnlineReachabilityPreservers/SpanInside.lean#L31)
· [`labels`](OnlineReachabilityPreservers/SpanOutside.lean#L11)
· [`mem_labels`](OnlineReachabilityPreservers/SpanOutside.lean#L13)
· [`short_labels`](OnlineReachabilityPreservers/SpanOutside.lean#L19)
· [`widest`](OnlineReachabilityPreservers/SpanOutside.lean#L31)
· [`impossible`](OnlineReachabilityPreservers/SpanBypass.lean#L23)
· [`shortest`](OnlineReachabilityPreservers/SpanChoice.lean#L9)
· [`select`](OnlineReachabilityPreservers/SpanChoice.lean#L21)
· [`split`](OnlineReachabilityPreservers/SpanSplit.lean#L23)
· [`trim`](OnlineReachabilityPreservers/SpanTrim.lean#L32)
· [`regularization_list_output_average_full_seven_to_ten_constant`](OnlineReachabilityPreservers/SpanConstant.lean#L11)
· [`localOrderExtremal_output_average_full_seven_to_ten_constant`](OnlineReachabilityPreservers/SpanConstant.lean#L22)
· [`localOrderDistinctExtremal_output_average_full_seven_to_ten_constant`](OnlineReachabilityPreservers/SpanConstant.lean#L35)

### Constant retention at full cutoff eleven

The preceding result extends through **k = 11** with the same constant. For every positive-mass simple indexed full-eleven-free input, the output fits both budgets, keeps full exclusion through eleven, has mass H with H ≤ M ≤ 406425600 H and satisfies the four factor-four caps at **its own averages**. For a feasible exact maximum of distinct nonempty simple paths with positive budgets, the output can be distinct and nonempty at a further factor of 18. The full benchmark is used throughout. Neither the starting-average version nor the comparison with the half maximum in Lemma 39 follows from this extension.

A competing chain now has up to ten steps. Seven or more steps between repeated appearances of one parent would leave at most one step outside. With no outside step, the repeated parent and river parent would share both endpoints. With one outside step, comparing the two outer endpoints on the repeated parent in either order produces a three-bridge on that parent, the river parent and the outside path. These three paths are distinct by the endpoint and adjacency checks. Thus the intervening gap is still at most six. If the river parent recurs, both the initial and final gaps need at least three steps, so each has at most six and the descent contradiction still applies.

Two repeated pairs with disjoint spans would now have to occupy steps 0–4 and 5–9. The second occurrence lies entirely before the first on each repeated path. Thus the original comparisons include v₅ → v₀ and v₁₀ → v₅. The river v₀ → v₁₀ completes a directed triangle, already excluded. Consequently neither side of a widest pair contains a repetition. The original return selection, bypass and capacity bounds apply unchanged.

[`endpoint`](OnlineReachabilityPreservers/SpanCorner.lean#L11)
· [`neighbors`](OnlineReachabilityPreservers/SpanCorner.lean#L20)
· [`narrow`](OnlineReachabilityPreservers/SpanCorner.lean#L25)
· [`reverse_step`](OnlineReachabilityPreservers/SpanOrder.lean#L54)
· [`overlap`](OnlineReachabilityPreservers/SpanTwins.lean#L11)
· [`regularization_list_output_average_full_seven_to_eleven_constant`](OnlineReachabilityPreservers/SpanEleven.lean#L11)
· [`localOrderExtremal_output_average_full_seven_to_eleven_constant`](OnlineReachabilityPreservers/SpanEleven.lean#L22)
· [`localOrderDistinctExtremal_output_average_full_seven_to_eleven_constant`](OnlineReachabilityPreservers/SpanEleven.lean#L35)

### Constant retention at full cutoff twelve

For 7 ≤ k ≤ 12 and every simple indexed full-k-free input of positive mass M, there is a simple full-k-free output within both budgets, of mass H with H ≤ M ≤ 406425600 H, satisfying all four factor-four caps at **the output averages**. At feasible exact-count maxima of distinct nonempty inputs with positive budgets, keeping distinct nonempty outputs costs a further factor of 18. This extends the previous full-to-full guarantee by one cutoff. The starting averages from full cutoff eight and the printed comparison to the half maximum in Lemma 39 remain open in general.

**A seven-step gap.** Suppose seven consecutive steps off path P compete with a forward comparison on P. Its endpoints may be in different blocks. No shorter competing walk exists by the triangle-free cutoff-seven argument. The seven steps must repeat a path Q four indices apart. Its two occurrences descend on Q with a three-step crossing in between. The common return class therefore gives a return of length at most three from the terminal of any selected step to a strictly earlier block of that step's parent. Continuing one step on that parent reverses the selected step at cost at most four. The reserved paths are inactive.

Write the seven steps as v₀ → ⋯ → v₇. There are two steps outside the repeated pair and its interior. Their paths are distinct by adjacency or unique intersections. Neither uses P or Q. In each case reverse one outside step to compete with the other, using v₀ → v₇ on P and the backward comparison on Q.

| Indices on Q | Step reversed | Comparison contradicted | Walk between its endpoints |
| --- | --- | --- | --- |
| 0, 4 | 6 | v₅ → v₆ | v₅ → v₀ → v₇ ⇝ v₆ |
| 1, 5 | 0 | v₆ → v₇ | v₆ → v₁ ⇝ v₀ → v₇ |
| 2, 6 | 0 | v₁ → v₂ | v₁ ⇝ v₀ → v₇ → v₂ |

Each ⇝ uses at most four steps. The resulting walk avoids the path of the comparison it contradicts and has at most six steps. Thus the existing walk exclusion applies even if a path label repeats.

**Disjoint spans.** In an eleven-step chain the old endpoint argument bounds gaps between successive appearances by seven intervening steps. The new argument forces descent also at seven. If the river parent recurs, the initial and final gaps each need at least three steps, hence at most seven, so descent still excludes this case. Two repeated pairs with disjoint spans leave at most one step outside their spans. With none there is a directed triangle. With one, the two backward comparisons and the river compete against that outside step. This works whether the step is before, between or after the spans. Thus the widest pair still has distinct exterior paths, and the selection and trimming constants are unchanged.

[`walk`](OnlineReachabilityPreservers/SpanRoute.lean#L10)
· [`clash`](OnlineReachabilityPreservers/SpanRoute.lean#L27)
· [`flip`](OnlineReachabilityPreservers/SpanFlip.lean#L11)
· [`spacing`](OnlineReachabilityPreservers/SpanSpacing.lean#L12)
· [`trigger`](OnlineReachabilityPreservers/SpanSpacing.lean#L43)
· [`rectangle`](OnlineReachabilityPreservers/SpanRectangle.lean#L14)
· [`no_seven`](OnlineReachabilityPreservers/SpanRectangle.lean#L48)
· [`down_seven`](OnlineReachabilityPreservers/SpanDescent.lean#L10)
· [`regularization_list_output_average_full_seven_to_twelve_constant`](OnlineReachabilityPreservers/SpanTwelve.lean#L12)
· [`localOrderExtremal_output_average_full_seven_to_twelve_constant`](OnlineReachabilityPreservers/SpanTwelve.lean#L74)
· [`localOrderDistinctExtremal_output_average_full_seven_to_twelve_constant`](OnlineReachabilityPreservers/SpanTwelve.lean#L89)

### Constant retention through full cutoff fourteen

For **7 ≤ k ≤ 14** and every simple indexed family of positive mass M excluding full bridges through k, there is a simple family within both budgets excluding full bridges through the same k, with mass H satisfying

    H ≤ M ≤ 34685190144 H.

All four factor-four bounds use the **output averages**. For a feasible exact maximum of distinct nonempty paths at positive budgets, retaining distinct nonempty paths costs a further factor of 18. The better bounds through twelve remain available. This adds thirteen and fourteen. It does not settle the starting averages from full cutoff eight, the half benchmark in Lemma 39 or the general half case from six.

**A variable cycle bound.** Put g ≥ 0 and g+7 ≤ k ≤ 2g+12. If cycles on at most g+3 distinct paths have been removed, the splitting argument now works throughout this interval. For arbitrary input the combined theorem assumes full exclusion through max(k,(g+2)(g+3)+1). The earlier cycle removal costs a factor (4(g+2))^(g+2). Divide the remaining paths into blocks of width the floor of the current average length at budget p. Select the common shortest return class as before, allowing lengths through 2g+7 and a separate class for no such return. Put C = 4(2g+7)(2g+9). The row coloring and class selection retain at least one part in C. Capacity trimming gives a total loss after cycle removal of at most 128 C². Low mass uses the linear construction. At g = 1 this gives 1728 · 128 · 396² and requires full exclusion only through k for k = 13,14.

**Gap lengths.** The competing chain has at most 2g+11 steps. An off-path gap between different blocks on a path needs at least g+3 steps. Indeed, a shorter forward gap contradicts walk exclusion. For a backward gap the closing comparison gives a forbidden cycle, using a closer repeated pair first if necessary. Up to g+6 steps, descent follows from the same walk exclusion. At g+7 steps, a competing segment is shortest and repeats a path with at least g+3 intervening steps and at least two exterior steps. Both inequalities are tight. The common class lets us reverse either exterior step in at most g+4 steps. The three placements from the cutoff-twelve argument give a competing walk of length at most g+6 against the other exterior step.

**Long gaps.** For a gap longer than g+7 between occurrences of one path, at most g+1 steps lie outside the two occurrences and their gap. The river path cannot occur so close to either endpoint, since a first or last visit needs a gap of at least g+3 steps. Thus a forward jump across the repeated pair would shorten the competing chain to at most g+2 steps off the river. This proves descent at every distance. If the river path itself recurs, the initial and final gaps are each at least g+3 and at most g+7. Descent contradicts the common block of the river endpoints.

Two disjoint repeated spans occupy at least 2(g+5) steps, leaving at most one exterior step. The previous triangle or three-step contradiction still applies. A widest pair thus has distinct exterior paths. It has at least two exterior steps by the endpoint argument, so its gap is at most 2g+7. As before, the closest pair supplies the return class, and reversing the river gives a forbidden bridge against the widest pair.

[`Clean.walk_free`](OnlineReachabilityPreservers/SpanTrace.lean#L65)
· [`edge`](OnlineReachabilityPreservers/SpanDescent.lean#L47)
· [`spanRadiusLoss`](OnlineReachabilityPreservers/SpanRadius.lean#L10)
· [`regularization_list_output_average_full_radius`](OnlineReachabilityPreservers/SpanRadius.lean#L77)
· [`regularization_list_output_average_full_seven_to_fourteen_constant`](OnlineReachabilityPreservers/SpanFourteen.lean#L12)
· [`localOrderExtremal_output_average_full_seven_to_fourteen_constant`](OnlineReachabilityPreservers/SpanFourteen.lean#L28)
· [`localOrderDistinctExtremal_output_average_full_seven_to_fourteen_constant`](OnlineReachabilityPreservers/SpanFourteen.lean#L43)

### Half cutoff six with a linear count of destination blocks

**Scope.** This is a sufficient condition for the output-average version of the regularization in Lemma 23. Let M be the total length of simple indexed paths with half exclusion through six, with n,p positive and M ≥ max(n,p). Set L = ⌊M/p⌋ and divide each original path into consecutive blocks of width L, starting at index zero. A return from x to y on P goes from x to y in two steps on paths other than P, with y before x on P. It is early if the second path precedes P. For each occurrence x on P count the distinct blocks containing a t for which all of the following hold.

* There is a return from x to y, and an early return from y to t.
* There is also an early return from x to w, with y strictly before w.
* A qualifying transitive triangle for x has its start v at or before y on P. The two orientations and arrival comparisons are those of RowArcStart.

Sum these counts over occurrences. If the sum is at most D M, the output stays within both budgets, has half exclusion through six and all four caps at its own averages, and retains at least M divided by 10¹³ · 200 · (1+2D). For distinct nonempty paths there is a further factor of 18. Multiplicities within a block cost nothing extra. We have no uniform bound on D here. The unrestricted output statement and the starting averages remain open at six.

**Why the input test works.** Repair the paths to have at most one common vertex per pair and no exceptional shared departure. On the repaired row write A(x) for the last qualifying triangle start index and B(x) for the last early return index, taking zero for an empty set. The key of x is ⌊B(x)/L⌋. If at least half the repaired mass has a zero score or equal score blocks, use compatible endpoint packing. Otherwise consider the remaining occurrences. At each such x charge once for each key of a return landing y whose position block lies strictly below the key of x. For a nonzero charge key the attaining positions v,w,t for A(x), B(x), B(y) exist. The return bound places v at or before y. The strict block inequality puts y before w. All these comparisons lift to the original input. The t's in one original block meet at most two repaired blocks since deletion only shortens distances. Block parity distinguishes these two. Allowing one more key for zero at every occurrence bounds the total charge by M plus twice the input sum.

**Preserving half exclusion.** Group remaining positions by key and pack pieces of width at most L. For a given parent no other piece can contain a position in the piece's key block. Sample keys, keeping an occurrence only when its key is selected and none of its charged keys is selected. In either repeated-arc placement the two pieces on P have steps y to v and s to x. There is an external two-step walk from x to y, and v qualifies as a triangle start for s. Thus the block of y is at least the key of x. On the other side v lies at or before B(s) since A(s) ≤ B(s). As s and x have the same key this forces y into the forbidden block. When the river s to t and the middle arc u to v have the same parent, the prefix and suffix instead give B(u) ≤ index(s) < index(t) ≤ B(v), including in the strictly nested case. This gives the same contradiction.

**Capacity.** For L ≥ 100 the initial pool keeps at least M/100 and its slot count times L is at most 3M. If 200 times the repaired charge is at most r M for positive r, joint sampling of pieces and keys costs at most 8r. Charging slots at width ⌊L/100⌋ bounds the selected capacity at width L by 1600 times the surviving mass. Capacity trimming gives the stated factor with r = 200(1+2D). The small-width case uses the linear bound.

[`early`](OnlineReachabilityPreservers/RavelRank.lean#L13)
· [`early_le`](OnlineReachabilityPreservers/RavelRank.lean#L16)
· [`Return`](OnlineReachabilityPreservers/RavelRank.lean#L20)
· [`key`](OnlineReachabilityPreservers/RavelRank.lean#L24)
· [`key_val`](OnlineReachabilityPreservers/RavelRank.lean#L28)
· [`lower`](OnlineReachabilityPreservers/RavelRank.lean#L38)
· [`apart`](OnlineReachabilityPreservers/RavelRank.lean#L42)
· [`below`](OnlineReachabilityPreservers/RavelRank.lean#L52)
· [`above`](OnlineReachabilityPreservers/RavelRank.lean#L62)
· [`Fits`](OnlineReachabilityPreservers/RavelSeparate.lean#L13)
· [`Fits.exclude`](OnlineReachabilityPreservers/RavelSeparate.lean#L23)
· [`Fits.no_arc`](OnlineReachabilityPreservers/RavelSeparate.lean#L34)
· [`Fits.split`](OnlineReachabilityPreservers/RavelSplit.lean#L10)
· [`rest`](OnlineReachabilityPreservers/RavelPack.lean#L9)
· [`pack`](OnlineReachabilityPreservers/RavelPack.lean#L14)
· [`Pool`](OnlineReachabilityPreservers/RavelPool.lean#L11)
· [`assemble`](OnlineReachabilityPreservers/RavelPool.lean#L23)
· [`support`](OnlineReachabilityPreservers/RavelCharge.lean#L11)
· [`charge`](OnlineReachabilityPreservers/RavelCharge.lean#L14)
· [`ban`](OnlineReachabilityPreservers/RavelCharge.lean#L21)
· [`project`](OnlineReachabilityPreservers/RavelCharge.lean#L23)
· [`bounds`](OnlineReachabilityPreservers/RavelCharge.lean#L40)
· [`separate`](OnlineReachabilityPreservers/RavelGuard.lean#L13)
· [`guard`](OnlineReachabilityPreservers/RavelGuard.lean#L17)
· [`sample`](OnlineReachabilityPreservers/RavelSample.lean#L10)
· [`Ravel.Certificate`](OnlineReachabilityPreservers/RavelOutput.lean#L10)
· [`regularization_list_output_average_half_six_of_landing_keys`](OnlineReachabilityPreservers/RavelOutput.lean#L18)
· [`compress`](OnlineReachabilityPreservers/RavelCompress.lean#L28)
· [`Target`](OnlineReachabilityPreservers/RavelRelay.lean#L13)
· [`relay`](OnlineReachabilityPreservers/RavelRelay.lean#L17)
· [`budget`](OnlineReachabilityPreservers/RavelRelay.lean#L20)
· [`witness`](OnlineReachabilityPreservers/RavelRelay.lean#L35)
· [`allowance`](OnlineReachabilityPreservers/RavelAllowance.lean#L10)
· [`Ravel.loss`](OnlineReachabilityPreservers/RavelInput.lean#L10)
· [`regularization_list_output_average_half_six_of_relay_budget`](OnlineReachabilityPreservers/RavelInput.lean#L12)
· [`regularization_literal_output_average_half_six_of_relay_budget`](OnlineReachabilityPreservers/RavelInput.lean#L29)

### Full cutoff fifteen at output averages

**Result.** Take a positive-mass family of simple indexed paths excluding full bridges through k, for 7 ≤ k ≤ 15. There is a simple indexed family within both original budgets excluding full bridges through the same k. Its mass H satisfies

    H ≤ M ≤ 74104694636544 H.

All four caps use the **output averages**. The same conclusion at a feasible exact maximum of distinct nonempty paths with positive budgets costs a further factor of 18 to keep the paths distinct and nonempty. The improved constants for smaller cutoffs are preserved. The argument does not compare the two maxima in Lemma 39 or prove its starting-average caps.

**Two reserves.** For g ≥ 0 the interval in the earlier argument now extends through k = 2g+13. The input cutoff is still max(k,(g+2)(g+3)+1). After eliminating cycles on at most g+3 distinct paths, work with blocks of width the floor of the current mean length at budget p. A crossing returns from a position to an earlier block of its path along distinct other paths. First choose a common shortest crossing class through 2g+9, with a separate class for no such crossing, reserving paths outside the active family U. This costs a factor 4(2g+9)(2g+11).

Consider the positions of U that admit a crossing of length at most g+3 using only active paths. If at most half qualify, take T to be the complement. Otherwise choose such a route for each qualifying position. A second cut keeps a set T whose chosen routes use only paths active in U and inactive in T. Either way the additional cost is at most 8(g+3). If a crossing of length at most g+3 survives using only paths active in the final selection T, **any two** selected steps on different paths can now be reversed at cost at most g+4 steps each, with disjoint auxiliary path sets. Each reverse ends with a comparison on its own original path. A list of path and reserve identifiers checks disjointness when concatenating the routes.

**When the river parent recurs.** Look before its first occurrence and after its last. Each outer segment has at least g+3 steps. Up to g+7 steps the old descent argument applies. A longer segment has exactly g+8 steps and the opposite segment has exactly g+3. The short segment supplies the active crossing on the river parent. If the long segment ran forward on that parent, it would have a repeated path, since distinct paths would already contradict full exclusion. Choose a widest repetition in the segment. It encloses at least g+3 steps and runs backward, leaving at most three exterior steps. The exterior paths are distinct from one another, the repeated path and the river parent. With zero exterior steps two paths would share two vertices. Otherwise target one exterior step, reverse the other exterior steps and use the direct comparisons on the repeated path and the river parent. The competing route has at most 2(g+4)+2 steps and avoids the target path. This rules out the forward case. Descent at both ends is incompatible with descent between repeated occurrences of the river parent.

**Two disjoint repetitions.** A repetition outside a widest pair leaves at most two steps exterior to the two spans together. With zero or one the earlier cycle or three-step argument applies. With two, both gaps have exactly g+3 steps, giving an active crossing. Maximality of the wider span and the minimum gap imply that the two exterior paths and the two repeated paths are all distinct. Reverse one exterior step and use both repeated paths and the river to compete with the other exterior step. Thus the exterior of a widest pair has distinct labels. The earlier final argument reversing the river now applies, since the gap is at most k−5.

**Cost.** For the new endpoint the selection factor C is 4(2g+9)(2g+11) · 8(g+3). The total loss is (4(g+2))^(g+2) · 128 C². At g = 1, C = 18304 and the original cutoff fifteen suffices.

[`ActiveCross`](OnlineReachabilityPreservers/SpanTrace.lean#L25)
· [`Double`](OnlineReachabilityPreservers/SpanTrace.lean#L32)
· [`ActiveCross.mono`](OnlineReachabilityPreservers/SpanReserve.lean#L9)
· [`Double.supply`](OnlineReachabilityPreservers/SpanReserve.lean#L14)
· [`Double.basic`](OnlineReachabilityPreservers/SpanReserve.lean#L21)
· [`reserve`](OnlineReachabilityPreservers/SpanReserve.lean#L24)
· [`ticket`](OnlineReachabilityPreservers/SpanTicket.lean#L12)
· [`Trip`](OnlineReachabilityPreservers/SpanTicket.lean#L15)
· [`Trip.single`](OnlineReachabilityPreservers/SpanTicket.lean#L19)
· [`Trip.join`](OnlineReachabilityPreservers/SpanTicket.lean#L24)
· [`Trip.clash`](OnlineReachabilityPreservers/SpanTicket.lean#L36)
· [`Double.trips`](OnlineReachabilityPreservers/SpanTicket.lean#L44)
· [`live`](OnlineReachabilityPreservers/SpanWindow.lean#L13)
· [`window`](OnlineReachabilityPreservers/SpanWindow.lean#L16)
· [`eight`](OnlineReachabilityPreservers/SpanEight.lean#L14)
· [`active`](OnlineReachabilityPreservers/SpanOff.lean#L11)
· [`twin_two`](OnlineReachabilityPreservers/SpanTwinTwo.lean#L12)
· [`selectionCost`](OnlineReachabilityPreservers/SpanTrim.lean#L11)
· [`selectionCost_pos`](OnlineReachabilityPreservers/SpanTrim.lean#L14)
· [`select_for_cutoff`](OnlineReachabilityPreservers/SpanTrim.lean#L18)
· [`spanReserveLoss`](OnlineReachabilityPreservers/SpanRadius.lean#L14)
· [`regularization_list_output_average_full_reserve`](OnlineReachabilityPreservers/SpanRadius.lean#L20)
· [`regularization_list_output_average_full_seven_to_fifteen_constant`](OnlineReachabilityPreservers/SpanFifteen.lean#L11)
· [`localOrderExtremal_output_average_full_seven_to_fifteen_constant`](OnlineReachabilityPreservers/SpanFifteen.lean#L29)
· [`localOrderDistinctExtremal_output_average_full_seven_to_fifteen_constant`](OnlineReachabilityPreservers/SpanFifteen.lean#L44)

### Why the two-return count needs a hypothesis

The input bound above can fail by any factor even when both averages are arbitrarily large. For any natural D, H and cutoff k ≥ 2, the example has distinct nonempty simple paths and half exclusion through k. Its mass M satisfies M ≥ (H+1) max(n,p), yet the two-return count at width ⌊M/p⌋ exceeds D M. The same instance admits distinct nonempty output paths within both budgets with all four caps at the original averages, the same exclusion and at least M/9 mass. This rules out deducing this particular input bound from exclusion and density alone. It leaves open the repaired key bound, the restriction to maximizers and the general cleaning conclusion of Lemma 23.

Put one long path P in the order dummy, v, all tⱼ, y, w, all xᵢ. For each of m indices use four private vertices aᵢ, bᵢ, cᵢ, uᵢ. Before P put the eight two-vertex paths given by the individual steps of xᵢ → aᵢ → y, xᵢ → bᵢ → w, y → cᵢ → tᵢ, v → uᵢ and xᵢ → uᵢ, in that order within each index. No chain off P moves forward between its vertices. A competing chain for one of the first six private paths would need the same path at its private endpoint. From xᵢ a chain cannot reach v. Thus the only possible competing chain has river v → uᵢ and ends on xᵢ → uᵢ, later than the river.

Every xᵢ qualifies for every destination tⱼ using y, w and the triangle through uᵢ. The destinations have consecutive indices starting at two, giving at least m ⌊m/L⌋ charges at width L. To make both averages large take u = 24(D+H+1) and use a disjoint full-bridge-free regular family of width 8u through cutoff k with m paths on m vertices and m ≥ (8u)!. Then n = 7m+4, p = 9m+1 and 8mu ≤ M = 18m+4+8mu ≤ 9mu. Hence L = ⌊M/p⌋ ≤ u and m ≥ 9(D+1)u² suffices. The first u positions of each regular path have both length and degree u, furnishing the stated output.

[`V`](OnlineReachabilityPreservers/FountainRows.lean#L12)
· [`I`](OnlineReachabilityPreservers/FountainRows.lean#L13)
· [`P`](OnlineReachabilityPreservers/FountainRows.lean#L16)
· [`leg`](OnlineReachabilityPreservers/FountainRows.lean#L17)
· [`v`](OnlineReachabilityPreservers/FountainRows.lean#L19)
· [`t`](OnlineReachabilityPreservers/FountainRows.lean#L20)
· [`y`](OnlineReachabilityPreservers/FountainRows.lean#L21)
· [`w`](OnlineReachabilityPreservers/FountainRows.lean#L22)
· [`x`](OnlineReachabilityPreservers/FountainRows.lean#L23)
· [`tail`](OnlineReachabilityPreservers/FountainRows.lean#L25)
· [`tip`](OnlineReachabilityPreservers/FountainRows.lean#L28)
· [`rows`](OnlineReachabilityPreservers/FountainRows.lean#L31)
· [`main_length`](OnlineReachabilityPreservers/FountainRows.lean#L35)
· [`different`](OnlineReachabilityPreservers/FountainRows.lean#L37)
· [`valid`](OnlineReachabilityPreservers/FountainRows.lean#L40)
· [`distinct`](OnlineReachabilityPreservers/FountainRows.lean#L47)
· [`mass`](OnlineReachabilityPreservers/FountainRows.lean#L58)
· [`rank`](OnlineReachabilityPreservers/FountainRows.lean#L63)
· [`main_order`](OnlineReachabilityPreservers/FountainRows.lean#L74)
· [`step`](OnlineReachabilityPreservers/FountainRows.lean#L88)
· [`arrival`](OnlineReachabilityPreservers/FountainOrder.lean#L66)
· [`count`](OnlineReachabilityPreservers/FountainUnion.lean#L11)
· [`size`](OnlineReachabilityPreservers/FountainUnion.lean#L12)
· [`numbering`](OnlineReachabilityPreservers/FountainUnion.lean#L14)
· [`labels`](OnlineReachabilityPreservers/FountainUnion.lean#L18)
· [`name`](OnlineReachabilityPreservers/FountainUnion.lean#L22)
· [`point`](OnlineReachabilityPreservers/FountainUnion.lean#L23)
· [`earlier`](OnlineReachabilityPreservers/FountainUnion.lean#L25)
· [`apex`](OnlineReachabilityPreservers/FountainUnion.lean#L29)
· [`family`](OnlineReachabilityPreservers/FountainUnion.lean#L32)
· [`original`](OnlineReachabilityPreservers/FountainUnion.lean#L37)
· [`total`](OnlineReachabilityPreservers/FountainUnion.lean#L40)
· [`simple`](OnlineReachabilityPreservers/FountainUnion.lean#L52)
· [`injective`](OnlineReachabilityPreservers/FountainUnion.lean#L57)
· [`free`](OnlineReachabilityPreservers/FountainUnion.lean#L73)
· [`point_inj`](OnlineReachabilityPreservers/FountainCount.lean#L11)
· [`lift`](OnlineReachabilityPreservers/FountainCount.lean#L14)
· [`target`](OnlineReachabilityPreservers/FountainCount.lean#L19)
· [`destinations`](OnlineReachabilityPreservers/FountainCount.lean#L41)
· [`lower`](OnlineReachabilityPreservers/FountainCount.lean#L65)
· [`room`](OnlineReachabilityPreservers/FountainGrowth.lean#L13)
· [`growth`](OnlineReachabilityPreservers/FountainGrowth.lean#L23)
· [`witness`](OnlineReachabilityPreservers/FountainGrowth.lean#L74)
· [`half_six_relay_budget_unbounded_at_large_averages`](OnlineReachabilityPreservers/FountainExample.lean#L11)

### Half cutoff six from matchings at a positive share of sources

Let M ≥ max(n,p) be the mass of simple indexed paths with half exclusion through six on positive budgets. Use the original block width L = ⌊M/p⌋. At an occurrence x on P, retain the first landing y in each qualifying pair of successive returns x to y and y to t from the two-return test. The same alternative early return and triangle start are required. Draw an edge from y to the block of t. Let d(P,x) be the maximum number of these edges with **distinct first landings and distinct destination blocks**.

* If the sum of d(P,x) is at most D M, the output mass H satisfies H ≤ M ≤ F(D) H with F(D) = 10¹³ · 200 · (1 + 2D).
* It also suffices that at least M/C occurrences have d(P,x) ≤ D for any fixed positive integer C. There is no bound on the other occurrences. Here H ≤ M ≤ C F((4C+1)D) H.

Both outputs stay within the original budgets and keep half exclusion through six. All four factor-four caps use the **output averages**. Requiring distinct nonempty paths from distinct nonempty input costs an additional factor of 18. These remain sufficient conditions for a version of Lemma 23. A uniform positive share with bounded d and the general result at the original averages remain open.

**From keys to matchings.** For every nonzero charged key after repair choose the actual first landing y and a destination t attaining its early score. All comparisons lift to the original input. Different keys require different first landings because each landing has a single score. Two destinations in the same original block lie in equal or consecutive blocks after deletion, hence agree in key if their key parities agree. Thus each parity gives a matching. Including key zero costs at most 1 + 2d(P,x) per occurrence. For an upper bound on d one may cover the edges with any combination of first landings and destination blocks, paying once per chosen vertex of this bipartite graph.

**Discarding exceptional sources.** Keep only occurrences with d(P,x) ≤ D. Write K for the remaining mass, so M ≤ C K. Below either budget the linear construction applies. Otherwise the new width W = ⌊K/p⌋ satisfies L ≤ 2C W. A matching on the retained rows lifts to edges on the input. New blocks for destinations in one original block differ in number by at most 4C. Taking residues modulo 4C+1 gives at most 4C+1 old matchings. The first result now applies to the retained rows.

**Strict improvement over the raw input bound.** On the preceding example a first landing on P must be both the end of an off-P comparison and the start of another. Only y has both properties. Thus d(P,x) ≤ 1 on P. Every other path has at most 8u positions, covered by eleven blocks at the original width. The sum of matching sizes is at most 11M while the raw destination-block count exceeds any prescribed multiple of M. The same family still has its explicit original-average witness of mass at least M/9.

[`near`](OnlineReachabilityPreservers/RavelCompress.lean#L9)
· [`Via`](OnlineReachabilityPreservers/RavelVia.lean#L11)
· [`Via.lift`](OnlineReachabilityPreservers/RavelVia.lean#L15)
· [`via_of_key`](OnlineReachabilityPreservers/RavelVia.lean#L41)
· [`target_iff_via`](OnlineReachabilityPreservers/RavelRelay.lean#L23)
· [`mem_relay_of_via`](OnlineReachabilityPreservers/RavelRelay.lean#L30)
· [`destination`](OnlineReachabilityPreservers/RavelMatching.lean#L11)
· [`Matching`](OnlineReachabilityPreservers/RavelMatching.lean#L14)
· [`width`](OnlineReachabilityPreservers/RavelMatching.lean#L20)
· [`load`](OnlineReachabilityPreservers/RavelMatching.lean#L23)
· [`le_width`](OnlineReachabilityPreservers/RavelMatching.lean#L26)
· [`width_le`](OnlineReachabilityPreservers/RavelMatching.lean#L29)
· [`width_le_relay`](OnlineReachabilityPreservers/RavelMatching.lean#L34)
· [`load_le_budget`](OnlineReachabilityPreservers/RavelMatching.lean#L43)
· [`cover`](OnlineReachabilityPreservers/RavelMatching.lean#L47)
· [`parity`](OnlineReachabilityPreservers/RavelParity.lean#L11)
· [`bound`](OnlineReachabilityPreservers/RavelParity.lean#L47)
· [`charge_le_load`](OnlineReachabilityPreservers/RavelLoad.lean#L10)
· [`regularization_list_output_average_half_six_of_relay_matching`](OnlineReachabilityPreservers/RavelByMatching.lean#L11)
· [`regularization_literal_output_average_half_six_of_relay_matching`](OnlineReachabilityPreservers/RavelByMatching.lean#L28)
· [`ratio`](OnlineReachabilityPreservers/RavelScale.lean#L10)
· [`residue`](OnlineReachabilityPreservers/RavelScale.lean#L50)
· [`restricted`](OnlineReachabilityPreservers/RavelRestrict.lean#L10)
· [`light`](OnlineReachabilityPreservers/RavelShare.lean#L10)
· [`select`](OnlineReachabilityPreservers/RavelShare.lean#L13)
· [`selects`](OnlineReachabilityPreservers/RavelShare.lean#L16)
· [`share`](OnlineReachabilityPreservers/RavelShare.lean#L22)
· [`Ravel.sharedLoss`](OnlineReachabilityPreservers/RavelByShare.lean#L11)
· [`regularization_list_output_average_half_six_of_matching_share`](OnlineReachabilityPreservers/RavelByShare.lean#L13)
· [`regularization_literal_output_average_half_six_of_matching_share`](OnlineReachabilityPreservers/RavelByShare.lean#L45)
· [`hub`](OnlineReachabilityPreservers/FountainHub.lean#L39)
· [`shared`](OnlineReachabilityPreservers/FountainHub.lean#L51)
· [`Ravel.width_of_length`](OnlineReachabilityPreservers/FountainMatching.lean#L10)
· [`eleven`](OnlineReachabilityPreservers/FountainMatching.lean#L22)
· [`pointwise`](OnlineReachabilityPreservers/FountainMatching.lean#L33)
· [`light`](OnlineReachabilityPreservers/FountainMatching.lean#L53)
· [`half_six_relay_budget_unbounded_with_small_matching`](OnlineReachabilityPreservers/FountainContrast.lean#L10)

### A sharper cutoff-three comparison for Lemma 39

For positive budgets put a = max(n,p) and b = min(n,p). Let H be the exact half-three maximum for distinct nonempty simple paths whenever that class is feasible. A single full-three-free family of distinct nonempty simple paths fits both budgets and satisfies all four caps at its **output averages**. Its mass T satisfies T ≤ H and both of the following bounds.

    H ≤ 39,739,392 min(a^(17/270), b^(17/165)) T
    H ≤  4,967,424 min(a^(1/15), b^(1/9)) T

The exponents decrease from 1/15 and 1/9 to 17/270 and 17/165, at the cost of a larger absolute constant. Lean states the four inequalities using integer powers. The new exponents also apply to any indexed half-three input compared with the indexed full-three maximum M, with constant 5632. These comparisons still lose a power of a budget. The constant-factor comparison and the starting-average requirement with the printed half benchmark remain open in general.

**Exchanging budgets.** Start with any indexed family excluding full bridges through seven. Prune opposite intersections at cost two, then directed comparison triangles at cost 25. In the surviving rows two vertices determine at most one row. Three rows cannot meet pairwise in three different vertices. Indeed the three comparisons would form either a directed cycle or a full three-bridge. Both incidence properties survive exchanging rows and vertices. List the surviving row indices at each vertex to get full exclusion through three with the two budgets exchanged and at least one fiftieth of the mass.

**Two additional constructions.** In every positive digit dimension h the lifted box now gives

    b^(2h+2) a^(h(h+2)) ≤ (256M)^((h+1)(h+2)).

Otherwise the construction at reference mass 512M on b vertices and a paths gives a full family of mass at least 64M. Even after the exchange if needed, it beats M. With z = 512M, dimension eight gives a⁴⁰ b⁹ ≤ z⁴⁵. The Hermitian construction and its transpose at a prime q just above the eighth root of a give a¹⁰ ≤ z⁸ or a³ b⁸ ≤ z⁸. Here q⁸ ≤ 256a, and cutting the other side into strips of size b costs at most ⌊q⁷/b⌋+1.

**Combining the bounds.** Also b⁴ ≤ z³ and either a⁶ ≤ z⁵ or a² b⁵ ≤ z⁵ by the balanced and quadratic constructions. In the latter case multiply five copies of the dimension-eight bound and 63 copies of the quadratic bound and take square roots to get a¹⁶³ b¹⁸⁰ ≤ z²⁷⁰. Two and fifteen copies give a¹¹⁰ b⁹³ ≤ z¹⁶⁵. In the former case combine a⁶ ≤ z⁵ with the balanced and Hermitian bounds. Applying the half-three cubic or linear estimate proves the indexed comparison. Restrict a full maximizer to exactly min(H,M) incidences before cleaning at cost 18 · 392. This gives the same literal witness for the two pairs of exponents.

[`prime_above_root`](OnlineReachabilityPreservers/ThirdBudgetComparison.lean#L15)
· [`full_three_cap_mass`](OnlineReachabilityPreservers/ThirdBudgetComparison.lean#L164)
· [`no_triangle`](OnlineReachabilityPreservers/WeaveTranspose.lean#L13)
· [`dual`](OnlineReachabilityPreservers/WeaveTranspose.lean#L34)
· [`transpose`](OnlineReachabilityPreservers/WeaveTranspose.lean#L52)
· [`Ceiling`](OnlineReachabilityPreservers/WeavePower.lean#L13)
· [`Ceiling.smaller`](OnlineReachabilityPreservers/WeavePower.lean#L17)
· [`Ceiling.both`](OnlineReachabilityPreservers/WeavePower.lean#L23)
· [`power`](OnlineReachabilityPreservers/WeavePower.lean#L35)
· [`eighth`](OnlineReachabilityPreservers/WeavePower.lean#L49)
· [`hermitian`](OnlineReachabilityPreservers/WeaveHermitian.lean#L31)
· [`trade`](OnlineReachabilityPreservers/WeaveTrade.lean#L8)
· [`powers`](OnlineReachabilityPreservers/WeaveIndex.lean#L11)
· [`indexed`](OnlineReachabilityPreservers/WeaveIndex.lean#L38)
· [`literal_half_three_maximum_four_bounds`](OnlineReachabilityPreservers/WeaveLiteral.lean#L23)

### Lemma 39 at cutoff three with the budgets exchanged

Let M be the mass of distinct nonempty simple half-three-free paths on n vertices with p paths, where n,p are positive and M ≥ n. One can also take the attained half-three maximum at any feasible positive exact budgets. The following additional sufficient condition gives a distinct nonempty simple full-three-free family within both budgets, of mass between M/8 and M, with all four bounds measured at the **starting averages** M/n and M/p.

    M^((h+1)(h+2)) ≤ 2^((h+1)(h+2)) p^(2h+2) n^(h(h+2))  for some integer h ≥ 1.

The low-mass, symmetric and forward lifted-box tests remain available. The new test exchanges the roles of n and p. This argument gives full exclusion through three. The forward construction still gives all cutoffs.

**Why the exchange preserves the mass.** Before ordering any paths, consider the lines z = c + x sᵢ modulo q with x in the w layers. Two distinct points on one line differ in layer. If two lines contain the same pair, their integer slope products with the layer gap agree, since both are below q. This determines the slope and intercept. If three lines intersect at three different points, order the points by layer. For successive gaps u and v the three slopes satisfy u sᵢ + v sⱼ = (u+v) sᵣ over the integers. The same size bound prevents wraparound. Bounded mean separation forces the first and third lines to coincide. Both forbidden incidence patterns are symmetric under exchanging points with lines, so listing the lines at each point gives full exclusion through three in any order.

With d slopes, the transposed family has wq paths of length d on dq vertices, each of degree w. In the dense case choose w = ⌈M/(4n)⌉ and d = ⌈M/(4p)⌉. The reversed power test gives room for the block and disjoint copies give the stated retention. The exchange itself deletes no incidences.

**Strict extension of these tests.** For each integer w > 512 there are full-three-free inputs on n = w²⁰ vertices with p = w¹⁵ paths and M = w²¹. The reverse test holds at h = 3. These inputs miss the low-mass and symmetric tests and every forward power test. For the latter, the exponent gap is 6h² − 7h + 2, at least (h+1)(h+2)/6, while w > 2⁶. These examples need not be extremal. It remains open here whether every half-three maximum admits the requested constant-factor full-three witness.

[`lifted_box_slope_data`](OnlineReachabilityPreservers/LiftedBoxRows.lean#L90)
· [`lifted_box_dimension_room`](OnlineReachabilityPreservers/LiftedBoxPower.lean#L44)
· [`lifted_box_third_dimension_size`](OnlineReachabilityPreservers/LiftedBoxPower.lean#L107)
· [`lifted_box_dimension_factor`](OnlineReachabilityPreservers/LiftedBoxPower.lean#L155)
· [`hit`](OnlineReachabilityPreservers/DualBoxIncidence.lean#L14)
· [`unique`](OnlineReachabilityPreservers/DualBoxIncidence.lean#L37)
· [`no_triangle`](OnlineReachabilityPreservers/DualBoxIncidence.lean#L52)
· [`rows`](OnlineReachabilityPreservers/DualBoxIncidence.lean#L103)
· [`frozen`](OnlineReachabilityPreservers/DualBoxFrozen.lean#L14)
· [`reverse_power`](OnlineReachabilityPreservers/DualBoxFrozen.lean#L47)
· [`Range`](OnlineReachabilityPreservers/DualBoxLiteral.lean#L12)
· [`literal`](OnlineReachabilityPreservers/DualBoxLiteral.lean#L15)
· [`extremal`](OnlineReachabilityPreservers/DualBoxLiteral.lean#L40)
· [`examples`](OnlineReachabilityPreservers/DualBoxExamples.lean#L35)

### Repeat the half-six matching test on the surviving rows

Start with positive budgets n,p and simple indexed paths with half exclusion through six. Let M be the total length and assume M ≥ max(n,p). Choose an integer D ≥ 0 and a positive integer r. In each round, with current mass K, use width ⌊K/p⌋. Remove all occurrences whose matching number in the current rows is at most D. Keep the p row slots and their arrival order. Recompute all comparisons, matchings, positions and the width after each round. The matching requires distinct first landings and distinct final blocks, with the same early returns and triangle condition as above.

**Retention.** If at most M/2 occurrences remain after r rounds, there is an output of mass H within both budgets with half exclusion through six, all four caps at the output averages, and

    H ≤ M ≤ sharedLoss(2r,D) H
    sharedLoss(C,D) = C · 10¹³ · 200 · (1 + 2(4C+1)D).

One round discards at least M/(2r) occurrences. Select precisely that batch. The matching calculation on the rows just before this round controls its matching budget even after rescaling to the batch mean. Thus the losses of the individual rounds do not multiply. For distinct nonempty inputs and outputs use the same test and a further factor of 18.

**Arrival and length.** One may instead prune opposite intersections first. This costs a factor of two and yields paths that meet pairwise in at most one vertex. Test whether r rounds remove at least half of that pruned mass. Every surviving occurrence needs at least D+1 distinct terminal vertices and hence D+1 different earlier closing paths active in the preceding round. By induction its zero-based row index is at least r(D+1). The final block of at least one matched pair has index at least D. Its terminal precedes the first landing, the additional early landing, and the surviving occurrence, in that order on the parent row. Each round therefore removes at least the first D⌊K/p⌋+3 positions of each row, or the entire row if shorter.

**An input-length test.** Write W = ⌊M/(4p)⌋. The same factor-two version follows whenever

    4 ∑_{i ≥ r(D+1)} max(0, length(i) − r(DW+3)) ≤ M.

Indeed, if more than half the pruned mass survives, that is more than M/4, so every round has width at least W. The sum bounds the number of survivors, a contradiction. This criterion uses just the original lengths in arrival order. Neither criterion establishes uniform constants r,D for arbitrary inputs. The original averages in Lemma 23 also remain open at cutoff six.

[`total`](OnlineReachabilityPreservers/RavelLayers.lean#L11)
· [`strip`](OnlineReachabilityPreservers/RavelLayers.lean#L13)
· [`layer`](OnlineReachabilityPreservers/RavelLayers.lean#L16)
· [`layer_sub`](OnlineReachabilityPreservers/RavelLayers.lean#L20)
· [`strip_total`](OnlineReachabilityPreservers/RavelLayers.lean#L26)
· [`many_light`](OnlineReachabilityPreservers/RavelLayers.lean#L42)
· [`witnesses`](OnlineReachabilityPreservers/RavelLayerGrowth.lean#L10)
· [`initial`](OnlineReachabilityPreservers/RavelLayerGrowth.lean#L17)
· [`earlier`](OnlineReachabilityPreservers/RavelLayerGrowth.lean#L40)
· [`arrival`](OnlineReachabilityPreservers/RavelLayerGrowth.lean#L66)
· [`strip_length`](OnlineReachabilityPreservers/RavelLayerCost.lean#L10)
· [`length`](OnlineReachabilityPreservers/RavelLayerCost.lean#L25)
· [`capacity`](OnlineReachabilityPreservers/RavelLayerCost.lean#L44)
· [`capacity_bound`](OnlineReachabilityPreservers/RavelLayerCost.lean#L47)
· [`regularization_list_output_average_half_six_of_layers`](OnlineReachabilityPreservers/RavelLayerOutput.lean#L11)
· [`regularization_literal_output_average_half_six_of_layers`](OnlineReachabilityPreservers/RavelLayerOutput.lean#L60)
· [`lateLoss`](OnlineReachabilityPreservers/RavelLate.lean#L14)
· [`late_bound`](OnlineReachabilityPreservers/RavelLate.lean#L18)
· [`regularization_list_output_average_half_six_of_late`](OnlineReachabilityPreservers/RavelLate.lean#L41)
· [`regularization_literal_output_average_half_six_of_late`](OnlineReachabilityPreservers/RavelLate.lean#L85)

### Half-six cleaning with different exceptions at every occurrence

As above, assume positive budgets n,p and simple indexed paths with half exclusion through six, with M ≥ max(n,p) total occurrences. A matching uses distinct first landings and distinct destination blocks in the two-return test. The results below give **output-average** bounds with both budgets and the same exclusion. As before, the loss for distinct nonempty outputs from distinct nonempty inputs has an additional factor of 18.

**Local test.** Start with any sublists, keeping the same p slots. Let L be their total length divided by p, rounded down. Assign each occurrence a class from a finite set, for example its row, its vertex or the occurrence itself. Suppose at least M/C occurrences each have a choice of at most h other classes whose deletion leaves matching number at most D there. Here C,h are positive integers and D is a nonnegative integer. For each occurrence keep its own class, recompute on its own remaining sublists, and use the fixed width L, even when positions have changed. Different occurrences can use different deletions.

The output mass H satisfies H ≤ M ≤ sharedLoss(4Ch,D) H. Keep the passing occurrences and sample their classes by a common cut. Each retained occurrence sees all of its chosen exceptions absent. At least M/(4Ch) occurrences survive. For each source the common family is an ordered sublist of that source’s local test family. The change to the survivor mean therefore increases its matching bound by at most the factor 16Ch+1, already included in sharedLoss. Use the linear bound if the surviving mass is below either budget.

**How disjoint witnesses enter.** Take rows as classes. A matching edge uses one triangle with two off-parent comparisons and three two-step returns, so it needs at most eight rows besides the parent. For a matching of size D+1 keep at most 8(D+1) such rows. The parent is unchanged, hence the destinations still lie in distinct blocks. If no choice of h = 8r(D+1) off-parent rows reduces the matching number to D, one can find r+1 such sets of supporting rows, pairwise disjoint. After any r choices, exclude their union to obtain the next set. The different matchings may reuse vertices and parent positions.

**Repeated test.** Fix positive integers r,t. At each of t rounds retain an occurrence exactly when there are r+1 such disjoint sets, each individually sufficient with the parent for a matching of size D+1. Use the current width ⌊K/p⌋ at current mass K. If at most half of M remains, the loss is at most sharedLoss(8 · t · h,D) with h = 8r(D+1). One round loses at least M/(2t) occurrences, all of which pass the local test on that round’s input. If input paths meet pairwise at most once, every surviving occurrence has zero-based arrival index at least t(r+1)(D+1), because each set requires D+1 different earlier closing rows in the preceding round.

It remains open whether any fixed choice of these parameters suffices for every half-six-free family. These tests also leave the starting averages of Lemma 23 open.

[`without`](OnlineReachabilityPreservers/RavelLocal.lean#L13)
· [`shielded`](OnlineReachabilityPreservers/RavelLocal.lean#L18)
· [`sheltered`](OnlineReachabilityPreservers/RavelLocal.lean#L22)
· [`local_cut`](OnlineReachabilityPreservers/RavelLocal.lean#L26)
· [`regularization_list_output_average_half_six_of_local_cuts`](OnlineReachabilityPreservers/RavelLocalOutput.lean#L13)
· [`regularization_literal_output_average_half_six_of_local_cuts`](OnlineReachabilityPreservers/RavelLocalOutput.lean#L63)
· [`mute`](OnlineReachabilityPreservers/RavelSupport.lean#L11)
· [`active`](OnlineReachabilityPreservers/RavelSupport.lean#L14)
· [`Via.support`](OnlineReachabilityPreservers/RavelSupport.lean#L28)
· [`bundle`](OnlineReachabilityPreservers/RavelBundles.lean#L13)
· [`bundle_away`](OnlineReachabilityPreservers/RavelBundles.lean#L18)
· [`packed`](OnlineReachabilityPreservers/RavelBundles.lean#L55)
· [`packed_of_unshielded`](OnlineReachabilityPreservers/RavelBundles.lean#L61)
· [`resistant`](OnlineReachabilityPreservers/RavelResistant.lean#L12)
· [`resistant_sub`](OnlineReachabilityPreservers/RavelResistant.lean#L18)
· [`guards`](OnlineReachabilityPreservers/RavelResistant.lean#L24)
· [`resistant_step`](OnlineReachabilityPreservers/RavelResistant.lean#L26)
· [`resistant_batch`](OnlineReachabilityPreservers/RavelResistant.lean#L47)
· [`Ravel.bundleLoss`](OnlineReachabilityPreservers/RavelBundleOutput.lean#L10)
· [`regularization_list_output_average_half_six_of_bundles`](OnlineReachabilityPreservers/RavelBundleOutput.lean#L12)
· [`regularization_literal_output_average_half_six_of_bundles`](OnlineReachabilityPreservers/RavelBundleOutput.lean#L28)
· [`packed_earlier`](OnlineReachabilityPreservers/RavelBundleArrival.lean#L42)
· [`resistant_arrival`](OnlineReachabilityPreservers/RavelBundleArrival.lean#L56)

### A smaller modulus for the comparison in Lemma 39

Put a = max(n,p), b = min(n,p) for positive budgets. Suppose distinct nonempty simple half-three-free paths are feasible at the exact budgets. For their maximum H, a single family of distinct nonempty simple full-three-free paths fits both budgets and satisfies all four caps at its **output averages**. Its mass T is at most H, with

    H ≤ 39,739,392 min(a^(1/16), b^(5/49)) T
    H ≤  4,967,424 min(a^(1/15), b^(1/9)) T.

The new exponents 1/16 and 5/49 improve 17/270 and 17/165 at the same constant. For arbitrary indexed half-three input and the indexed full-three maximum the first bound holds with constant 5632. These are polynomial losses. They leave the general constant-factor comparison open.

**Starting averages.** A separate result uses the original H/n and H/p from the half maximum. In dimension eight it suffices that

    H^41 ≤ 2^41 b^9 a^36    and    H^11 ≤ 2^11 b^2 a^10.

Then there is a full-three-free witness of mass between H/8 and H, satisfying all four original caps within both budgets. It can be distinct and nonempty. The general test also permits exchanging n and p. Choose a positive dimension h and use both pairs (u,v) = (h²,h+2), (h(h+1),h). For each require

    (2h)^h (3H)^(u+v+h) ≤ 8^(u+v+h) n^(v+h) p^(u+h).

All earlier conditions in DualBox.Range still suffice. For every integer t > 16^20 there are indexed full-three-free inputs at n = t^49, p = t^80, of mass between t^81/8 and t^81, passing the new test and failing the entire earlier union, including every positive digit dimension in both orders. The examples are not asserted to maximize the half benchmark.

**Why a prime helps.** For w layers and d slopes pick d different vectors in {0,…,c}ʰ with the least possible c. Use radix B = (w−1)c+1 and encode a vector by its digits plus B^h times its squared norm. Work modulo B^h q, where q is a prime strictly above max(hc²,w) and at most twice that maximum. Lines have all possible intercepts. For three lines meeting pairwise at different points the layer gaps r,s are positive with r+s ≤ w−1. If the slopes correspond to x,y,z, the low digits give rx+sy = (r+s)z with no carries. Only the squared norm equation needs to hold modulo q. Multiplying it by r+s and subtracting the squared vector identity gives

    rs ‖x−y‖² ≡ 0 (mod q).

Both multipliers are invertible and the squared distance is below q. Thus x = y = z. Equal slopes at a common point give the same line. The one-gap calculation rules out two common points as well. Both incidence properties survive exchanging the two sides. The use of two gaps here is specific to cutoff three.

**Combining estimates.** With M the indexed full-three maximum and Z = 512M, the construction gives a^36 b^9 ≤ Z^41 or a^10 b² ≤ Z^11. Otherwise the original-average theorem applied at reference mass Z constructs a family of mass at least 64M. Combine this alternative with the quadratic, balanced and Hermitian bounds to obtain a^29 b^32 ≤ Z^48 and a^98 b^83 ≤ Z^147. For instance, multiply the first modular inequality by eleven copies of a² b^5 ≤ Z^5 and take square roots to get the first target in that case. The half-three cubic or linear estimate and the truncation and cleaning argument above give the stated losses.

[`energy`](OnlineReachabilityPreservers/PrismVariance.lean#L11)
· [`variance`](OnlineReachabilityPreservers/PrismVariance.lean#L30)
· [`Separates`](OnlineReachabilityPreservers/PrismSlopes.lean#L10)
· [`radix`](OnlineReachabilityPreservers/PrismSlopes.lean#L23)
· [`space`](OnlineReachabilityPreservers/PrismSlopes.lean#L24)
· [`slopes`](OnlineReachabilityPreservers/PrismSlopes.lean#L26)
· [`unique`](OnlineReachabilityPreservers/PrismIncidence.lean#L31)
· [`no_triangle`](OnlineReachabilityPreservers/PrismIncidence.lean#L43)
· [`Regular`](OnlineReachabilityPreservers/PrismIncidence.lean#L79)
· [`both`](OnlineReachabilityPreservers/PrismIncidence.lean#L86)
· [`scale`](OnlineReachabilityPreservers/PrismScale.lean#L9)
· [`Fits`](OnlineReachabilityPreservers/PrismRoom.lean#L8)
· [`Test`](OnlineReachabilityPreservers/PrismRoom.lean#L29)
· [`room`](OnlineReachabilityPreservers/PrismRoom.lean#L32)
· [`eighth`](OnlineReachabilityPreservers/PrismFrozen.lean#L11)
· [`frozen`](OnlineReachabilityPreservers/PrismFrozen.lean#L27)
· [`Range`](OnlineReachabilityPreservers/PrismFrozen.lean#L57)
· [`literal`](OnlineReachabilityPreservers/PrismFrozen.lean#L59)
· [`extremal`](OnlineReachabilityPreservers/PrismFrozen.lean#L76)
· [`lower`](OnlineReachabilityPreservers/PrismTrade.lean#L9)
· [`trade`](OnlineReachabilityPreservers/PrismTrade.lean#L31)
· [`powers`](OnlineReachabilityPreservers/PrismIndex.lean#L11)
· [`indexed`](OnlineReachabilityPreservers/PrismIndex.lean#L36)
· [`literal_half_three_maximum_modular_bounds`](OnlineReachabilityPreservers/PrismLiteral.lean#L22)
· [`examples`](OnlineReachabilityPreservers/PrismExamples.lean#L43)

### A quarter of the half maximum at the starting averages in Lemma 39

Take cutoff three and integer budgets with

    n ≤ 6p,    p ≤ 24n,    np ≥ 65,536^6.

The exact half maximum H exists on n vertices and p distinct nonempty simple paths. There is a distinct nonempty simple full-three-free family on at most n vertices and at most p paths with mass T satisfying H/4 ≤ T ≤ H. Every degree lies between H/(4n) and 4H/n. Every path length lies between H/(4p) and 4H/p. This proves a constant-factor comparison on this range with no extra hypothesis on H. The product threshold still excludes small cases. A uniform constant for all feasible budgets remains open.

**Field selection.** For m an integer put F(m) = log((30m)! m! / ((15m)! (10m)! (6m)!)). The coefficient of the von Mangoldt weight at d in F(m) is

    k + ⌊k/30⌋ − ⌊k/2⌋ − ⌊k/3⌋ − ⌊k/5⌋,    k = ⌊30m/d⌋.

Its value is zero or one by reduction modulo 30, and is one when 5m < d ≤ 30m. Each step from m ≥ 100 increases F by at least 39 log 2, by bounding the factorial blocks at their endpoints. Thus F(63t) − F(50t) ≥ 507t log 2. Chebyshev’s bound for the sum of prime logarithms up to 250t costs at most 500t log 2. The prime-power errors at 250t and 1890t together cost at most 2140t/1024 for t ≥ 40,000,000, strictly less than the remaining margin. Hence there is a prime in (1500t,1890t]. For np ≥ 60,000,000,000^6, rounding up the lower endpoint gives a prime q with 12np/5 ≤ q⁶ ≤ 39np/4.

**Smaller field sizes.** For the remaining interval take q = r². Lean checks a list of 60 primes from 307 to 270701. Consecutive entries r,s satisfy 48s¹² ≤ 195r¹². Thus their intervals [4r¹²/39, 5r¹²/12] overlap. The first interval starts below 65,536^6, and the last ends above 60,000,000,000^6. This gives the same window for q⁶ with q ≥ 93000. In both regimes we use a finite field of order q.

**Witness and mass.** Use a Wenger family with w = min(q,⌊n/q²⌋−1) layers and total degree d = min(2q,⌊p/q²⌋−1), using reversed rows as needed. Its wq² vertices have degree d and its dq² paths have length w. The spare vertex layer lets us pad to the exact literal budgets to prove T ≤ H. The output itself is the unpadded family.

The two axes cannot saturate together since that would require np ≥ 2q⁶. On each unsaturated axis at least 256/257 of its budget is used. If w = q use 2n² ≤ 19pq³. If d = 2q use p² ≤ 76nq³. In all cases (np)² ≤ 10T³ and 64(64n+p) ≤ T. The shifted half-three cubic bound gives H ≤ 4T. Each axis uses at least half its budget, so the same witness meets all four bounds at H/n and H/p. This supplies a new construction for the stated range. It does not justify the paper’s general cleaning step.

[`logQuotient`](OnlineReachabilityPreservers/WengerPrimeWeights.lean#L47)
· [`logQuotient_bounds`](OnlineReachabilityPreservers/WengerPrimeWeights.lean#L72)
· [`logQuotient_step`](OnlineReachabilityPreservers/WengerPrimeIncrement.lean#L46)
· [`logQuotient_growth`](OnlineReachabilityPreservers/WengerPrimeIncrement.lean#L63)
· [`prime_in_interval`](OnlineReachabilityPreservers/WengerPrimeInterval.lean#L51)
· [`prime_in_sixth_window`](OnlineReachabilityPreservers/WengerPrimeInterval.lean#L69)
· [`field_in_sixth_window`](OnlineReachabilityPreservers/WengerPrimeCover.lean#L45)
· [`exists_scale`](OnlineReachabilityPreservers/WengerPrimeScale.lean#L11)
· [`layers`](OnlineReachabilityPreservers/WengerPrimeWidths.lean#L12)
· [`half_mass`](OnlineReachabilityPreservers/WengerPrimeVolume.lean#L12)
· [`volume`](OnlineReachabilityPreservers/WengerPrimeVolume.lean#L63)
· [`localOrderDistinctExtremal_frozen_full_three_at_prime_power_scale`](OnlineReachabilityPreservers/WengerPrimeFullThree.lean#L17)

### Two growing budget ratios for the original averages in Lemma 39

At cutoff three, either of these conditions suffices. The roles of n and p may be exchanged throughout a condition.

* **Quadratic.** The product np is at least 500,000^9 and n^5 and p^4 are within a factor of 512 of one another.
* **Hermitian.** The product np is at least 500,000^15 and n^8 and p^7 are within a factor of 512 of one another.

In each case the literal half maximum H exists on n vertices and p distinct nonempty simple paths. A distinct nonempty simple full-three-free family fits both budgets and has mass T between H/4 and H. Its degrees lie in [H/(4n),4H/n] and its lengths in [H/(4p),4H/p]. The comparison holds for every integer pair in the indicated ranges. For example, one can take (t⁴,t⁵) or (t⁷,t⁸) for every integer t ≥ 500,000, without requiring t to be a field order. The ratio then grows with t. There are still budget pairs outside all three ranges, and the general comparison is open.

**Choosing the field.** Use (s,i,j,c) = (3,1,2,2) or (5,2,3,7), exchanging i and j for the other orientation. Choose a field order q ≥ 500,000 with

    2np ≤ c q^(3s),    4q^(3s) ≤ 39np.

Above the finite table range the short prime interval works since 8·1261^(3s) ≤ 39c·1000^(3s). For smaller products the suffix of the same table starting at 739 gives prime squares. Consecutive primes r,u satisfy 8u^(6s) ≤ 39c r^(6s), so the corresponding product intervals overlap.

**Controlling saturation.** Put A = q^i, B = q^j and S = AB = q^s. The budget comparison yields n^(3s) ≤ 512(np)^(s+i). Using the field window on all s+i factors or just the last i gives

    n ≤ 3AS,    n² ≤ 8pA³.

The same calculation gives p ≤ 3BS and p² ≤ 8nB³. Use width w = min(A,⌊n/S⌋−1) and degree d = min(2B,⌊p/S⌋−1). The factor two permits reversed paths. The construction has wS vertices, dS paths and mass T = wdS. Each axis uses at least one third of its budget and each uncapped axis uses at least 256/257. The square bounds handle either single saturation. If both saturate then T = 2S² and np ≤ 4S³, giving (np)² ≤ 2T³. In every case (np)² ≤ 10T³. The width and degree are both at least 16,384, so 64(64n+p) ≤ T. The shifted cubic estimate implies H ≤ 4T.

The unused layer has S labels and 4p ≤ S². A disjoint family on spare labels pads to both exact budgets, proving T ≤ H. The reported witness remains the regular family before padding.

[`overlapping_prime_squares`](OnlineReachabilityPreservers/WengerPrimeCover.lean#L65)
· [`unsaturated`](OnlineReachabilityPreservers/WengerPrimeVolume.lean#L34)
· [`saturation`](OnlineReachabilityPreservers/WengerPrimeVolume.lean#L48)
· [`field`](OnlineReachabilityPreservers/CurveFieldWindow.lean#L58)
· [`axis`](OnlineReachabilityPreservers/CurveAxis.lean#L13)
· [`layers`](OnlineReachabilityPreservers/CurveAxis.lean#L53)
· [`volume`](OnlineReachabilityPreservers/CurveVolume.lean#L14)
· [`Quarter`](OnlineReachabilityPreservers/CurvePadding.lean#L15)
· [`pad`](OnlineReachabilityPreservers/CurvePadding.lean#L27)
· [`Supply`](OnlineReachabilityPreservers/CurveWitness.lean#L15)
· [`witness`](OnlineReachabilityPreservers/CurveWitness.lean#L22)
· [`Shape`](OnlineReachabilityPreservers/CurveConstruction.lean#L13)
· [`supply_field`](OnlineReachabilityPreservers/CurveConstruction.lean#L17)
· [`comparison`](OnlineReachabilityPreservers/CurveConstruction.lean#L38)
· [`localOrderDistinctExtremal_frozen_full_three_quadratic_range`](OnlineReachabilityPreservers/CurveFullThree.lean#L15)
· [`localOrderDistinctExtremal_frozen_full_three_hermitian_range`](OnlineReachabilityPreservers/CurveFullThree.lean#L36)

### Short returns on both sides of a repeated path

This restriction concerns the full-bridge input used in the cleaning argument for Lemma 39. Start with finite indexed simple paths of mass M excluding full bridges through k. Choose any positive integer h. There are ordered sublists of mass at least M/(4h)² with the following property, which survives every further sublist restriction.

Take a comparison a → b on a row R, a route A from a to u and a route B from z to b. Both u and z belong to another row P. The labels R, A, P, B must all be distinct. Suppose |A| + |B| + 2h + 2 ≤ k, where route lengths count comparisons. Look on P at the following two sets.

* Collect the landings s of routes from u to s with at most h steps on distinct rows other than P.
* Collect the starts t of routes from t to z subject to the same rule.

Every t strictly precedes every s on P. Each set contains an endpoint of the empty route, so there is a separating rank c with index(z) < c ≤ index(u). The routes to s and from t may use the same rows as each other or as the exterior, even R.

**Proof.** At each incidence reserve a route to the earliest attainable landing. A row sampling cut retains at least one part in 4h, making its reserved rows inactive. On these sublists reserve routes from the latest possible starts, with ranks measured on the original rows. A second cut has the same cost. The incoming reserves use rows active after the first cut and inactive after the second. Hence the two reserves are disjoint and avoid every final active row. If s were at or before t, the reserved landing would be at or before the reserved start. Join them by at most one comparison on P. Adding A and B now gives a competitor to R within the cutoff, contradicting full exclusion. Taking the minimum landing rank gives c.

**Limit at cutoff sixteen.** With h = 5, the loss is 400 and up to four exterior steps in total across A and B are allowed. The restriction alone does not make splitting safe. Consider the rows (0,1,2,3) and (4,5,6,7) and add a two-vertex row for each consecutive step along the chains

    0 → 8 → 6,    5 → 9 → 2,    7 → 10 → 11 → 12 → 4,    3 → 13 → 14 → 15 → 1.

These 14 distinct nonempty simple paths have mass 32, degree two everywhere, pairwise intersections of size at most one, no directed comparison cycle on at most four distinct rows, full exclusion at every size and the radius-five separation property at cutoff sixteen. Lean checks the finite searches in the kernel. The floor of the mean length is two. Splitting both four-vertex paths at their midpoints makes 0 → 1 the river of a bridge of size sixteen with competing chain

    0 → 8 → 6 → 7 → 10 → 11 → 12 → 4 → 5 → 9 → 2 → 3 → 13 → 14 → 15 → 1.

This shows a limitation of the proposed split. The input already meets the factor-four degree and length bounds. The example does not refute cleaning or establish a gap between the half and full maxima.

[`Route.join_on_row`](OnlineReachabilityPreservers/ReturnCorridor.lean#L13)
· [`reserve_order`](OnlineReachabilityPreservers/ReturnCorridor.lean#L25)
· [`Directed`](OnlineReachabilityPreservers/ReturnCorridorCut.lean#L12)
· [`sample`](OnlineReachabilityPreservers/ReturnCorridorCut.lean#L16)
· [`labels`](OnlineReachabilityPreservers/ReturnCorridorLabels.lean#L21)
· [`Separated`](OnlineReachabilityPreservers/ReturnCorridorSeparation.lean#L14)
· [`separate`](OnlineReachabilityPreservers/ReturnCorridorSeparation.lean#L23)
· [`Separated.sublist`](OnlineReachabilityPreservers/ReturnCorridorGap.lean#L12)
· [`Separated.boundary`](OnlineReachabilityPreservers/ReturnCorridorGap.lean#L26)
· [`sixteen`](OnlineReachabilityPreservers/ReturnCorridorGap.lean#L53)
· [`V`](OnlineReachabilityPreservers/ReturnCorridorExample.lean#L8)
· [`I`](OnlineReachabilityPreservers/ReturnCorridorExample.lean#L9)
· [`rows`](OnlineReachabilityPreservers/ReturnCorridorExample.lean#L13)
· [`pieces`](OnlineReachabilityPreservers/ReturnCorridorExample.lean#L17)
· [`split`](OnlineReachabilityPreservers/ReturnCorridorExample.lean#L25)
· [`bridge`](OnlineReachabilityPreservers/ReturnCorridorExample.lean#L31)
· [`allowed`](OnlineReachabilityPreservers/ReturnCorridorExample.lean#L40)
· [`free`](OnlineReachabilityPreservers/ReturnCorridorExample.lean#L45)
· [`Route.search`](OnlineReachabilityPreservers/ReturnCorridorSearch.lean#L12)
· [`separated`](OnlineReachabilityPreservers/ReturnCorridorLimit.lean#L38)
· [`no_cycle`](OnlineReachabilityPreservers/ReturnCorridorParameters.lean#L21)
· [`parameters`](OnlineReachabilityPreservers/ReturnCorridorParameters.lean#L28)
· [`unique`](OnlineReachabilityPreservers/ReturnCorridorParameters.lean#L37)

### At most three records per key for dense full exclusion

**Scope.** Let h ≥ 2 and n,p be positive. Start with p simple indexed paths on n vertices of mass M excluding full bridges through h+5. Suppose

    M ≥ 100n(2h+5),    M ≥ 100p(2h+1),    M⁵ ≥ 300 · 200⁴ n³p³.

Within both budgets there are simple paths excluding full bridges through the same cutoff, of mass between M/16 and M. Every degree lies between M/(4n) and 4M/n, and every length between M/(4p) and 4M/p. Distinct nonempty inputs allow distinct nonempty outputs. The factor in the fifth-power test falls from 23h² to 3 after strengthening the two lower bounds on the averages. This result for the cleaning step of Lemma 39 uses the full input mass. The general comparison to the half maximum and unrestricted cleaning at the original averages remain open.

**Counting.** Set D = ⌊M/(100n)⌋ and L = ⌊M/(100p)⌋. Clip columns as in the earlier dense full argument. At each counted incidence (i,y), fix a return from y to an earlier point on i spanning at least L positions. The return uses at most h distinct other paths. Call their labels the reserve. A record consists of x → y on i, y → z on j and an external path c through z, with i,j,c distinct and outside the reserve. Require that i,j meet only at y, and j,c only at z. Use x and c as the key.

* Among the L chosen starts beginning at the return landing and excluding y, discard the sole intersection with i of each reserve path that meets i only once. At least L−h choices remain. At each remaining x at most two reserve paths pass through x. Indeed each must now share a second point with i. Full exclusion through three allows at most one in each direction.
* Among the D choices of j keep those for which all L chosen successors of y avoid the reserve paths. For any fixed reserve path, at most one choice can fail on it. Equal successors on two choices give a parallel comparison. Different ones are ordered on the reserve path, giving a competitor to the later successor. Thus at least D−h choices remain. For each z, among D external paths through z retain at least D−h on which every point earlier than z avoids all reserve paths. The same argument works with directions reversed.

**The highest endpoint.** For any fixed key, choose a record whose z is latest on c. A strictly earlier endpoint on c lies in the prefix cleared of reserve paths. An equal endpoint is the chosen successor z, already cleared by the second-path selection. Since the other record’s second path contains that endpoint, it cannot itself be a reserve path. If a competing record also has its first label outside that reserve, the earlier ordered-endpoint argument forces equality of the second labels. Only the record with the latest endpoint needs a reserved return for this argument. A common second path forces the same middle vertex, since differing middle vertices would supply a three-bridge from x. The first label is then unique by parallel exclusion, and c meets the second path in only one point. Thus different records must have their first labels among at most two reserve paths through x. Moreover two records with the same first label coincide by applying the same argument to the later of those two. This gives at most three records per key, including ties.

For B counted incidences we obtain B (L−h) (D−h) L (D−h) ≤ 3np. The hypotheses imply 200p(L−h) ≥ M and 200n(D−h) ≥ M, so 100B ≤ M. The earlier boundary erasure, width split and trimming proofs finish at the original averages.

[`count`](OnlineReachabilityPreservers/SummitFiber.lean#L10)
· [`select`](OnlineReachabilityPreservers/SummitStarts.lean#L12)
· [`openings`](OnlineReachabilityPreservers/SummitStarts.lean#L48)
· [`Entry`](OnlineReachabilityPreservers/SummitRecord.lean#L12)
· [`Entry.same`](OnlineReachabilityPreservers/SummitRecord.lean#L23)
· [`Entry.ordered`](OnlineReachabilityPreservers/SummitRecord.lean#L39)
· [`avoid`](OnlineReachabilityPreservers/SummitExternal.lean#L13)
· [`later`](OnlineReachabilityPreservers/SummitExternal.lean#L30)
· [`earlier`](OnlineReachabilityPreservers/SummitExternal.lean#L54)
· [`long_count`](OnlineReachabilityPreservers/SummitCount.lean#L17)
· [`far_bound`](OnlineReachabilityPreservers/SummitScale.lean#L11)
· [`room`](OnlineReachabilityPreservers/SummitScale.lean#L19)
· [`charge`](OnlineReachabilityPreservers/SummitScale.lean#L29)
· [`regularization_list_frozen_full_dense_uniform`](OnlineReachabilityPreservers/SummitFull.lean#L16)
· [`regularization_list_frozen_full_dense_uniform_distinct`](OnlineReachabilityPreservers/SummitFull.lean#L59)

### Counting only cycles that close on their latest path

**Lemma 23 at higher cutoffs.** Take h ≥ 2, n,p positive and simple indexed paths of mass M with half exclusion through h+4. Under

    M ≥ 30n(h+1),    M ≥ 30ph,    M⁴ ≥ 30(h+1) · 60³ n³p²,

there are simple paths within both budgets with the same half exclusion, retaining between M/294 and M. Every degree lies in [M/(4n), 4M/n] and every length in [M/(4p), 4M/p]. Distinct nonempty inputs allow distinct nonempty outputs. The coefficient 23h² in the previous fourth-power test falls to h+1 with the other hypotheses unchanged. For half cutoff six it falls from 92 to 3. The general existence claim outside the proved ranges remains open.

**Which returns to count.** Put D = ⌊M/(30n)⌋ and L = ⌊M/(30p)⌋. Rotate any short directed comparison cycle on distinct paths to its latest path i. The return from y to x against x → y on i then uses only earlier paths. It suffices to erase the terminal incidence (i,y) of each such comparison. Use the previous column clipping, short suffix and low continuation charges. For the remaining counted terminals (i,y), fix one such return of at most h steps and reserve its path labels.

**Records.** From y follow a later row j to z and choose c through z earlier than j, with the earlier-path conditions from the fourth-power test. Keep the key (x,c). Require every successor of y on j to avoid every reserved path, in addition to the earlier tests on reserved arrival vertices. For any reserved row r the exception lemma leaves at most one later j with a successor on r. Indeed two such comparisons to distinct successors compete via r with the one ending later on r. Equal successors violate parallel exclusion. Thus at most h rows are lost. All reserved paths already precede i, so their own labels need no separate deletion from the pool of later paths. We still have D choices of j, L of z and D of c.

**Why at most h+1 per key.** Choose a record with latest first row i. At the same key every different record must have its first or second label on this record’s reserve. Otherwise activate both pairs of labels and the external row, keeping the reserves inactive. The reverse conflict is impossible since the other reserve is earlier than its own first row, and neither reserve contains c. The earlier recovery theorem now identifies the records.

A first label cannot repeat at that key by the same argument for a tied pair. A second label j cannot repeat either. If two middle points y,w on j differ, order them y before w. Follow the reserved return from y to x, then the other first step x → w. Its label is outside the reserve because w is a successor of y on j. All steps are earlier than j and have distinct labels, giving a forbidden half bridge against y → w after shortening. Equal middle points give equal first labels by parallel exclusion. A first label cannot be a second label at this key by the earlier intersection argument. Each of the at most h reserved labels therefore accounts for at most one other record.

For B counted terminals this gives B D L D ≤ (h+1)np. The density test implies 30B ≤ M. The clipped and pruned ordered sublists keep at least 19M/30 and contain no comparison cycle on at most h+1 distinct rows. The earlier cleaning proof applies at the original averages.

[`conflict`](OnlineReachabilityPreservers/CrownKeys.lean#L11)
· [`keys`](OnlineReachabilityPreservers/CrownKeys.lean#L40)
· [`ordered`](OnlineReachabilityPreservers/CrownSecond.lean#L12)
· [`choices`](OnlineReachabilityPreservers/CrownSecond.lean#L33)
· [`far`](OnlineReachabilityPreservers/CrownTerminals.lean#L14)
· [`loss`](OnlineReachabilityPreservers/CrownTerminals.lean#L20)
· [`count_half`](OnlineReachabilityPreservers/CrownCount.lean#L27)
· [`quartic`](OnlineReachabilityPreservers/CrownPurge.lean#L10)
· [`purge`](OnlineReachabilityPreservers/CrownPurge.lean#L30)
· [`regularization_list_frozen_half_quartic_linear`](OnlineReachabilityPreservers/CrownHalf.lean#L11)
· [`regularization_list_frozen_half_quartic_linear_distinct`](OnlineReachabilityPreservers/CrownHalf.lean#L28)

### The interior of a return suffices in the half-bridge count

**Lemma 23, sufficient conditions.** Let h ≥ 2, with n,p positive. Take p simple indexed paths on n vertices, of mass M ≥ p, excluding half bridges through h+4. Assume

    M ≥ 11n(h+6),    M⁴ ≥ 160000(h−1)n³p².

One can keep half exclusion through h+4 within both budgets and retain mass between M/294 and M. All degrees are in [M/(4n),4M/n] and all lengths in [M/(4p),4M/p]. For distinct nonempty inputs the output can be distinct and nonempty, and M ≥ p is automatic. This removes the previous M ≥ 30ph condition. At cutoff six the degree threshold falls from 90 to 88 and the fourth-power coefficient falls from 19440000 to 160000. These sufficient conditions leave unrestricted cyclic inputs open.

**Where the savings come from.** Use the low-mass construction if M ≤ 8p. Otherwise put D = ⌊M/(20n)⌋ and L = ⌊M/(8p)⌋. Clip each column to retain incidences (j,z) with at least D+2 clear predecessors in the original lists. As before, count terminals (i,y) of a comparison x → y on the latest row of a short cycle. Choose a return from y to x on at most h distinct earlier rows. Ignore the last L positions on each clipped row and the last D+h+1 rows with a long suffix at each vertex.

Among the remaining continuations from y, exclude at most one later row for each row of the return and one for i. Test **all** successors on the original lists. Each of the D selected rows j has L available landings z in its clipped suffix. No row of the return contains z, so the entire pool at z is available before excluding i and the at most one predecessor containing y. This leaves D clear predecessors c. We no longer need h extra positions in a suffix or h extra predecessors at z.

**Why only interior labels count.** Compare records (i,j,x,y,z) and (a,b,x,w,v) at the same key (x,c). Equal second rows determine the middle by the earlier return argument, hence the first row by parallel exclusion and the landing by clearance on c. Otherwise order z before v on c, breaking a tie by j before b. Against the comparison w → v on b, follow the return w to x, then i to y, j to z and, for unequal landings, c to v. Every arrival at v is on a row earlier than b, even if repeated vertices are erased.

If the return begins with i, then w precedes x on i by parallel exclusion against a, so start directly with w → y on i. If it begins with j, then w precedes y on j. Equality gives parallel comparisons, and y before w would give a forbidden bridge against a since j is earlier than a. Start directly with w → z on j. At the other end, j cannot be last since x is absent from j. A final step on i merges with x → y on i. Thus either i or j must occur strictly inside the return. The opposite orientation is impossible if i ≤ a since all rows on the first return precede i.

Choose the record with largest first row at each key. First labels are unique by the same obstruction, second labels are unique as above, and a first label cannot be a second label. Each of the at most h−2 interior labels pays for one other record. This leaves at most h−1 records per key, hence at most one at cutoff six.

**Mass.** For B counted terminals, B D L D ≤ (h−1)np. Since D ≥ 4 we have M ≤ 25nD, and M ≤ 16pL. The fourth-power test implies 16B ≤ M. Total loss is at most 3nD + pL + n(h+6) + B, bounded by (3/20 + 1/8 + 1/11 + 1/16)M ≤ 3M/7. The surviving sublists have no comparison cycle on at most h+1 distinct paths, so the existing splitting and trimming argument applies.

[`trans`](OnlineReachabilityPreservers/InteriorRoute.lean#L11)
· [`guard`](OnlineReachabilityPreservers/InteriorRoute.lean#L14)
· [`last_off`](OnlineReachabilityPreservers/InteriorRoute.lean#L21)
· [`join`](OnlineReachabilityPreservers/InteriorRoute.lean#L34)
· [`end_cases`](OnlineReachabilityPreservers/InteriorRoute.lean#L56)
· [`Entry`](OnlineReachabilityPreservers/InteriorEntry.lean#L11)
· [`Entry.third`](OnlineReachabilityPreservers/InteriorEntry.lean#L26)
· [`Entry.off`](OnlineReachabilityPreservers/InteriorEntry.lean#L30)
· [`Entry.out`](OnlineReachabilityPreservers/InteriorEntry.lean#L33)
· [`Entry.cross`](OnlineReachabilityPreservers/InteriorEntry.lean#L40)
· [`Entry.begin_first`](OnlineReachabilityPreservers/InteriorEntry.lean#L44)
· [`Entry.begin_second`](OnlineReachabilityPreservers/InteriorEntry.lean#L53)
· [`Entry.obstruction`](OnlineReachabilityPreservers/InteriorBridge.lean#L48)
· [`inner`](OnlineReachabilityPreservers/InteriorKeys.lean#L12)
· [`bound`](OnlineReachabilityPreservers/InteriorKeys.lean#L14)
· [`Entry.below`](OnlineReachabilityPreservers/InteriorKeys.lean#L19)
· [`Entry.same_second`](OnlineReachabilityPreservers/InteriorKeys.lean#L22)
· [`Entry.hit`](OnlineReachabilityPreservers/InteriorKeys.lean#L39)
· [`far`](OnlineReachabilityPreservers/InteriorTerminals.lean#L14)
· [`loss`](OnlineReachabilityPreservers/InteriorTerminals.lean#L20)
· [`choices`](OnlineReachabilityPreservers/InteriorChoices.lean#L13)
· [`count_half`](OnlineReachabilityPreservers/InteriorCount.lean#L11)
· [`quartic`](OnlineReachabilityPreservers/InteriorPurge.lean#L11)
· [`purge`](OnlineReachabilityPreservers/InteriorPurge.lean#L38)
· [`regularization_list_frozen_half_interior`](OnlineReachabilityPreservers/InteriorHalf.lean#L11)
· [`regularization_list_frozen_half_interior_distinct`](OnlineReachabilityPreservers/InteriorHalf.lean#L33)

### Full exclusion at every fixed cutoff, with output averages

**Lemma 39, full benchmark.** For every fixed cutoff k, take any positive-mass family of simple indexed paths of total mass M excluding full bridges through k. Within both budgets there are simple paths with the same exclusion and mass S with

    S ≤ M ≤ fullFixedCutoffLoss(k) S.

The four factor-four bounds use the **output averages**. The result includes the indexed maximum at positive budgets. At any feasible exact maximum of distinct nonempty paths with k ≥ 2 and positive budgets the output can be distinct and nonempty with a further factor of 18. The loss depends only on k. This extends the previous finite range to every fixed full cutoff. It leaves the original averages in general, the half-bridge case from six on and the comparison with the half maximum printed in Lemma 39 open.

Through fourteen use the previous results. For k ≥ 15 put r = ⌊(k−12)/2⌋, so 2r+12 ≤ k ≤ 2r+13. First remove cycles on at most three distinct paths, keeping mass K ≥ M/64. Two paths now meet at most once. If M ≤ 64 max(n,p), use the linear construction instead. Otherwise divide the remaining paths into blocks of width W = ⌊K/p⌋. Apply the shortest return selection through 2r+9 steps and the second reserve selection through r+3 steps. Their combined loss is C = 4(2r+9)(2r+11)·8(r+3). The selected mass A is at least K/C. The final loss relative to M is at most 64·128 C².

**When a short return remains.** Suppose some selected position can reach an earlier block of its path in at most r+3 comparisons on distinct other paths that all still have selected positions. Every selected comparison within a block can then be reversed in at most r+4 steps, using either of two disjoint reserves of inactive paths and one step on its own path. The reverse can end at any later position than the comparison's start as well.

Consider a forward chain x → y → z → t with consecutive steps on different original paths. In the selected blocks the two endpoints determine the entire chain. A common middle path forces both middle vertices to agree, since a triangle on three different paths is impossible. A first path cannot serve as a middle or last path of another chain with the same endpoints, and a last path cannot serve as a middle path. When both middle paths and both last paths differ, reverse the first two comparisons of one chain in reverse order using separate reserves, then follow the other chain. This competes with the first chain's last comparison. For a common first path, end its reverse at the other chain's first intermediate vertex and omit that chain's first step. With a common last path, order the two penultimate vertices on it. Reverse only the first comparison of the chain with later penultimate vertex and compete with its middle step. All the routes use distinct original paths and the largest resulting bridge has size at most 2(r+4)+3+1 ≤ k.

There are at most 3p block slots. Put D = ⌊A/(12n)⌋ and L = ⌊A/(36p)⌋. Each of three rounds discards the last L positions in each remaining block and then vertices with at most D remaining blocks. At most 3(3pL+nD) ≤ A/2 positions are lost. From one surviving vertex, unfold the rounds backwards. At each step there are D different paths avoiding the preceding one and L possible successors per path. Every endpoint is different, so (DL)³ ≤ n. For A ≥ 72 max(n,p) this implies A⁶ ≤ 72⁶n⁴p³. Up to 576 max(n,p) the linear construction suffices. Above it, the all-size lattice construction at mass parameter ⌊A/72⌋ and its output-average cleaning give the claim.

**When no short return remains.** In any hypothetical new bridge, a closest repetition of an original path in the competing chain encloses at least r+4 steps. A shorter gap on distinct other paths would either give a forbidden original bridge or be an active return to an earlier block. Two visits to different blocks always have this minimum spacing. A segment competing with one original comparison and avoiding its path must have at least two steps exterior to any repeated pair, by unique intersection and triangle exclusion.

If the river path recurs, the initial and final gaps are both at least r+4. Thus it recurs only once and each gap has at most r+7 steps. A forward gap would require a repeated pair with at least two exterior steps, hence at least r+8 steps. Both gaps must descend, impossible since the river endpoints share a block. Two disjoint repeated spans would fill the entire chain, giving a triangle of pairwise intersections with the river. The steps exterior to a widest pair therefore have distinct labels. If the pair goes forward, shorten it to a single comparison. Otherwise use the shortest repeated gap to supply a reverse at the river terminal and follow the exterior to compete with the backward pair's direct comparison. Both cases contradict original exclusion. The selected blocks are safe, so capacity trimming finishes the proof.

[`Leg`](OnlineReachabilityPreservers/CascadeLeg.lean#L12)
· [`Leg.go`](OnlineReachabilityPreservers/CascadeLeg.lean#L18)
· [`legs`](OnlineReachabilityPreservers/CascadeLeg.lean#L21)
· [`Base`](OnlineReachabilityPreservers/CascadeLeg.lean#L54)
· [`miss`](OnlineReachabilityPreservers/CascadeLeg.lean#L64)
· [`fork`](OnlineReachabilityPreservers/CascadeLeg.lean#L73)
· [`Chain`](OnlineReachabilityPreservers/CascadeMeet.lean#L12)
· [`apart`](OnlineReachabilityPreservers/CascadeMeet.lean#L25)
· [`absent`](OnlineReachabilityPreservers/CascadeMeet.lean#L31)
· [`outside`](OnlineReachabilityPreservers/CascadeMeet.lean#L36)
· [`sameLast`](OnlineReachabilityPreservers/CascadeMeet.lean#L50)
· [`otherLast`](OnlineReachabilityPreservers/CascadeMeet.lean#L71)
· [`unique`](OnlineReachabilityPreservers/CascadeMeet.lean#L91)
· [`Fan`](OnlineReachabilityPreservers/CascadeBranch.lean#L12)
· [`advance`](OnlineReachabilityPreservers/CascadeBranch.lean#L16)
· [`root`](OnlineReachabilityPreservers/CascadeTree.lean#L13)
· [`tree`](OnlineReachabilityPreservers/CascadeTree.lean#L33)
· [`size`](OnlineReachabilityPreservers/CascadeVolume.lean#L12)
· [`volume`](OnlineReachabilityPreservers/CascadeVolume.lean#L34)
· [`Output`](OnlineReachabilityPreservers/CascadeLattice.lean#L12)
· [`Output.lift`](OnlineReachabilityPreservers/CascadeLattice.lean#L19)
· [`Output.weaken`](OnlineReachabilityPreservers/CascadeLattice.lean#L26)
· [`linear`](OnlineReachabilityPreservers/CascadeLattice.lean#L30)
· [`lattice`](OnlineReachabilityPreservers/CascadeLattice.lean#L43)
· [`Quiet`](OnlineReachabilityPreservers/CascadeGap.lean#L13)
· [`gap`](OnlineReachabilityPreservers/CascadeGap.lean#L22)
· [`spacing`](OnlineReachabilityPreservers/CascadeGap.lean#L47)
· [`short`](OnlineReachabilityPreservers/CascadeGap.lean#L73)
· [`margin`](OnlineReachabilityPreservers/CascadeEdge.lean#L14)
· [`distance`](OnlineReachabilityPreservers/CascadeEdge.lean#L53)
· [`off`](OnlineReachabilityPreservers/CascadeRiver.lean#L14)
· [`exists_pair`](OnlineReachabilityPreservers/CascadeRiver.lean#L55)
· [`inside`](OnlineReachabilityPreservers/CascadeRiver.lean#L71)
· [`overlap`](OnlineReachabilityPreservers/CascadeOutside.lean#L14)
· [`widest`](OnlineReachabilityPreservers/CascadeOutside.lean#L49)
· [`impossible`](OnlineReachabilityPreservers/CascadeBypass.lean#L26)
· [`split`](OnlineReachabilityPreservers/CascadeSplit.lean#L24)
· [`cost`](OnlineReachabilityPreservers/CascadeTrim.lean#L13)
· [`loss`](OnlineReachabilityPreservers/CascadeTrim.lean#L15)
· [`cost_min`](OnlineReachabilityPreservers/CascadeTrim.lean#L17)
· [`trim`](OnlineReachabilityPreservers/CascadeTrim.lean#L24)
· [`fullFixedCutoffLoss`](OnlineReachabilityPreservers/CascadeFull.lean#L15)
· [`regularization_list_output_average_full_fixed_cutoff`](OnlineReachabilityPreservers/CascadeFull.lean#L20)
· [`localOrderExtremal_output_average_full_fixed_cutoff`](OnlineReachabilityPreservers/CascadeFull.lean#L68)
· [`localOrderDistinctExtremal_output_average_full_fixed_cutoff`](OnlineReachabilityPreservers/CascadeFull.lean#L83)
