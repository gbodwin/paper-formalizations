
The factor-tuned entry uses one exact threshold profile for the original and
transformed totals. It selects precision equal to the original factor times the
caller-supplied multiplier, then uses the larger of the two factors in the
rational recurrence. When the transformed factor is at most twice the original
factor, the proved horizon bound scales with the vertex count times the
multiplier and a logarithmic term. The uniform and finite fair-tape edge
marginals are bounded by sixteen times the original factor and original arc
weight. The empty cut suffices below unit original total, where the profile is
unused. With at least two vertices and positive multiplier, if the exact profile
declines to prepare a family for a decoded graph, its original total lies in a
threshold window of precision `2^(level-1) * multiplier`. The sampler can
prepare a family inside a window. Bounded draw rejection and tape exhaustion
are separate from family preparation.

The charged binary arithmetic certificate covers the exact transformed total.
The separate literal draw certificate establishes successful cut validity,
bounded rejection, and the exact unread suffix. The profile generator and
priced-cut oracle still use exhaustive general algorithms.

For arbitrary real edge weights, the same factor-dependent learning rate
gives a uniform family of length at most the ceiling of
`2 n m log(n² m (2W + n² m))` plus one, where `m` is the positive multiplier.
Every member is a cut of the original graph for the original distance-one
demands. Each original arc has marginal at most sixteen times its original
weight times `efg(n,W)`. This holds when the actual transformed factor is at
most twice the original factor, and therefore outside the narrower critical
windows. The exact width of a closed window of precision `k` is its upper
endpoint divided by `k+1`. Neither the width identity nor membership in a
window decides whether a particular instance can use the shorter horizon.

There are two further real-weight guarantees. Allowing logarithmic marginal
slack gives the same leading horizon with marginal bound
`16 floor(log₂ n) efg(n,W) w(e)`. The alternative budgets are confined to
levels from `floor(log₂(floor(log₂ n)))+1` to `floor(log₂(n−1))`.
For a given offset, the precision of a surviving level is
`2^(level−offset) * multiplier`. The logarithmic option removes the lower
threshold levels and can make the remaining intervals wider.

The paid-edge theorem applies even inside those intervals. Include every
actual arc whose cap `8 efg(n,W) w(e)` is at least one in each cut.
If these arcs carry at least `W/(efg(n,W) * multiplier+1)` of the original
weight, the scaled residual stays within the original total. The lifted
family then has the shorter horizon at marginal bound
`8 efg(n,W) w(e)`. Every lifted cut meets the original distance demands.

For real weights with at least two vertices and original total `W ≥ 1`,
choose positive integer multiplier and slack. Pay every original edge whose
permitted marginal reaches one. If the factor at the actual transformed
residual total is at most `slack * efg(n,W)`, the lifted family has the
shorter horizon and marginal bound `8 * slack * efg(n,W) * w(e)`. At slack one,
the transformed residual stays within the original total exactly when the
union of paid arcs and arcs at or below the reweighting cutoff carries at
least `W/(efg(n,W)*multiplier+1)`. The union counts overlap once. The mass
condition suffices for the factor comparison, and every lifted cut serves
the original demands. The unrestricted case remains open.

After removing paid edges, a label constant along every residual arc lets
each label block use the factor at its own transformed total with the
original vertex count. The original total sets one common horizon, so the
aligned block cuts preserve the marginal bound without a padding loss.
At slack one it suffices that each transformed block budget fits the
original total. Their sum can exceed that total. More generally, a block
with a reachable threshold demand at the block's original weights can
supply any certified rounding factor within the allowance. A block with no reachable threshold
demand contributes empty cuts. Reintroducing the paid edges preserves the
original demands. At slack one, a residual block with at most
`8 * efg(n,W) + 1` vertices contributes empty cuts automatically. Only larger
blocks need to pass the transformed budget check.

A single paid cut suffices if each reachable pair in the residual graph
has some path with at most `8 * efg(n,W)` edges. In particular, for
`n ≥ 2` and `W ≥ 1`, it suffices to have a direct residual arc or two
certified neighbor sets for each reachable pair. The source's out-neighbor
set and destination's in-neighbor set must have combined size greater
than `n`, which gives a path of at most two edges through their intersection.
The condition applies after deleting the paid edges.

The literal paid-residual sampler checks the actual transformed residual
sum against the original total, with one exact-profile query for the
original factor. It inserts the paid edges in every output cut. On accepted
inputs with at least two vertices, Lean verifies original threshold demands,
the near-linear horizon in the supplied multiplier, the finite fair-tape
law, and the exact unread suffix given sufficient tape. The sampler can decline after parsing when the transformed budget is too large. It returns the empty
family member below unit total without consulting the profile. The measured
binary sum has a separate recorded bound from the complete sampler.

The literal singleton entry can certify the empty cut before computing
weighted demands. At original total at least one, it checks whether every
distinct pair in the graph left after removing factor-one paid arcs has a
direct arc or a two-hop route. Each such route has original weight below
one, so the shortcut returns the same empty cut as the demand check.
If this check fails, the entry tries the empty cut and the factor-one paid
cut against the computed demands. Either successful check gives a valid original cut
without querying the profile. At total at least one and with at least two
vertices the original factor is at least one. A factor-one paid cut
therefore meets the original allowance. If neither check succeeds, the
entry queries the original profile once and checks the paid edges at its
factor. The check uses Boolean residual reachability. With the exact
profile, an accepted input returns one valid cut with the factor-eight
original marginals and preserves the entire tape.
This entry has its own acceptance guard and bypasses the transformed
budget test and price rounds. The earlier paid-residual sampler keeps its
existing behavior. General profile generation and end-to-end addressed
bit time remain open.

The compiled singleton guard uses the charged threshold-demand builder and
the addressed residual closure checker where those stages are reached.
Their ordered demands and cut decisions agree exactly with the reference,
so the literal result and unread tape remain identical. Existing work
bounds cover each reached demand build and packed closure. They leave the
complete addressed-machine cost of the whole entry open.

The measured singleton entry `singletonPaidWork` returns the exact same
optional cut for every supplied profile. It accounts for one reached
weighted-demand build and up to three reached addressed closure checks.
The bound uses the weight storage width and the vertex count, with at most
`n²` demands. The below-unit and two-hop shortcuts record zero work for
these stages. The bound excludes the structural shortcut test, paid-mask
construction, profile lookup and host storage operations.

The measured literal entry `drawSingletonPaidWork` also accounts for
source parsing and fixed wrapper work. It returns the exact prior optional
wire result, including the entire supplied tape on success. Its recorded
bound uses the decoded size and the source bit length. A rejected parse
records only the parser and wrapper work. Computing the original total,
checking the structural shortcut, constructing the paid mask and looking
up the exact profile remain outside this ledger.

The extended entry `drawSingletonPaidBudgetWork` charges the exact
unreduced original-weight sum and the binary test against one. It reuses
the earlier parser and demand/closure bounds and returns the same
optional dimension, cut and full tape for each supplied catalogue and
source. On the profile fallback it uses the exact stored sum for the
lookup argument. Conversion of that argument, exact profile lookup,
paid-mask construction, the structural shortcut and host storage
operations remain outside the recorded bound.

The separately measured factor-one guard scans the paid mask and residual
adjacency once, packs the residual Boolean matrix and short-circuits
using addressed reads. Its result equals the original two-hop test.
The recorded bound includes the mask scan, the matrix pack and the
reached label comparisons and edge reads, with at most a cubic number of
route checks. This entry gives a measured guard for subsequent use in the
complete singleton ledger. The existing demand-work helper also shares a
single original-total computation with its fallback.

The stored-factor lookup takes the unreduced original budget and a supplied
packed catalogue. Lean proves that it returns exactly the previous rational
lookup result at that total. Its recorded work includes binary input
conversion and the charged endpoint comparisons. The bound uses the
stored fraction and supplied catalogue entry widths. Generating the
catalogue and packing it for use remain separate obligations.

The composed literal entry `drawSingletonPaidPreparedWork` accepts a
supplied packed catalogue. It accounts for parsing, the stored original
sum and comparison, the factor-one residual and two-hop test, the reached
weighted-demand and closure calls, and the reached stored-profile lookup.
It returns the same optional dimension, cut and unread tape as the
original singleton for a catalogue packed from the supplied rational
table. The bound uses graph and source sizes and the packed catalogue's
entry widths. Building or packing the catalogue, materializing candidate
paid cuts and masks after the structural test, and whole-program host
storage operations remain outside this bound.

The extended `drawSingletonPaidCompleteWork` wire reuses the same
factor-one paid mask and residual for its structural lookup and later
closure check. It prepares the factor-specific mask only on the
supplied-profile fallback, and converts an accepted mask to the returned
finite cut only when needed. Its recorded polynomial bound accounts for
these stages along with all previously composed stages. The full optional
cut and unread tape exactly match the original singleton for a matching
packed catalogue. General exact-catalogue generation and packing, and a
whole-program bound for physical host operations, remain separate.

The measured mask wire has a separate output-equality theorem for every
matching packed catalogue, without a catalogue width premise. With the
exact catalogue it has the original acceptance condition and returns a
valid cut with the factor-eight marginal allowance and the original
unread tape. The storage width premise pertains to the work bound.

Tail-specific thresholds give another original-budget certificate. A
common positive floor on those thresholds retains the existing edge
horizon. The sum of the largest dropped weight at each tail bounds the
loss on every simple path, and the theorem requires that loss to be at
most one quarter and the retained clipped mass to fit the rescaled
original budget. The resulting short family meets the original factor
with allowance sixteen. A five-vertex witness at total `9/8` and universal
dimension-and-budget factor two passes the tail-specific budget certificate at the same
horizon parameter for which the uniform-cutoff budget certificate fails.
The prior theorem is the constant-threshold specialization.

The same certificate can be sought among a finite collection of
threshold profiles. Each row needs at most one more candidate than
the number of vertices. Lowering a threshold to the common floor or
largest discarded actual clipped weight, whichever is larger, keeps
every discarded weight and the total loss exactly the same. The
finite criterion is equivalent to existence of the original
certificate. Proving that it succeeds on every graph, or finding
feasible profiles efficiently, requires a separate result.

If each row is given a loss cap, the caps sum to at most one
quarter, and each cap covers its row's mandatory loss at the
common floor, the best admissible profile separates by row.
The score is the dropped row mass minus the original total
times the row loss. Independently maximizing this score over
the admissible row choices decides feasibility under those
caps. The candidate counts sum to at most n(n+1), counting
each row separately. This bounds the number of scores to
compare. Computing suitable caps for general inputs and
bounding the cost of scoring the candidates are separate
obligations. A finite feasible profile gives the stated
original-budget short family.

The tail-budget certificate has a verified obstruction. If clipping
saves no mass, each row has at most d positive clipped arcs of weight
at most a quarter, the original total exceeds d, and the common floor
forces a positive drop, the rescaling inequality fails for every
threshold profile meeting the common floor and the quarter-loss limit.
The obstruction applies to this certificate, while a short family may
follow from a different argument. A separate Lean witness checks the
complete directed graph on four vertices with one weight 1/128 and
eleven weights 1/2. No tail threshold profile meets this certificate at
the original dimension-and-budget factor and horizon parameter four.

The same witness now gives an explicit one-cut family. Cutting the
eleven half-weight arcs leaves every avoiding path with total weight
at most 1/128. The cut meets every original threshold-one demand,
and each selected arc obeys the factor-two marginal allowance at the
original universal factor.

The compiled exact oracle now checks the allowed zero-price arcs after
trying the empty cut. If the free arcs cut every demand, it visits the
free choices in reverse enumeration order and omits an arc whenever the
remaining free arcs together with the fixed choices still give a cut.
This returns the identical first minimum under the original candidate
order, including ties. The native checks compare against exhaustive
selection on mixed prices and forbidden arcs, and check a 56-arc graph
with a reachable demand and a free seven-arc separator. Other nonempty
cases still use exact subset enumeration.

The positive-price fallback checks the full allowed arc set before
enumerating cuts. If a demand survives, every allowed subset also
leaves a path and the oracle returns the same refusal immediately.
The executable checks include a forbidden diamond path compared with
the exhaustive result and two infeasible demands in a 56-arc graph.
Feasible positive-price queries still use the exact ordered
enumeration.

Raising the reverse arc (1,0) to unit weight gives a second complete
example. A potential of zero at 1, one at 0, and one half at the other
two vertices proves that (1,0) is a reachable original threshold-one
demand. The total is now 769/128 and the mandatory drop still prevents
a tail-budget certificate. The paid-edge result supplies a one-cut
family at the original universal factor with allowance sixteen.

The general compiled fallback now searches the original ordered
candidate tree with two pruning checks. If the first cut in a branch
already works, all supersets cost at least as much. If the maximal
cut leaves a demand path, all subsets leave it. When neither test
decides the branch, the two child minima are combined with the
original left-biased price rule. Lean equates this result to exhaustive
selection for every demand list, permitted arc set and nonnegative
price function. The executable checks include sixteen positive-price
masks on the ordered reference and a 43-arc graph whose last-ordered
bridge is mandatory. Before adding an incumbent, the pruned search
can still explore exponentially many branches. For example, with a sole
demand path on an isolated earliest arc and a separate dense component
of later positive-price arcs, both guards leave both choices in play
until the required arc is reached. Complete bit-time accounting
remains open.

The compiled fallback now carries its earlier best cut into each
later branch. The price of the branch's chosen arcs is a lower bound
on every completion, so a branch cannot change the result when that
price meets or exceeds the earlier cut's price. This preserves the
identical first minimum, including ties and infeasible cases. Native
checks cover sixteen distinct prices on the four allowed diamond
arcs, cheaper later cuts, equal-price ties, and the earlier mandatory
arc in a graph with 42 irrelevant positive-price arcs. These checks
give no general polynomial worst-case bound.

The recorded counterpart of the incumbent search returns the same
optional cut. With m allowed arcs it visits at most 2^(m+1)-1 nodes
and invokes the feasibility predicate at most twice per visit. With
unit prices and a sole required arc first in the original order,
the same definition visits exactly 2r+3 nodes and makes 2r+4
feasibility calls for r later optional arcs. The native graph
fixture with r=42 records 87 visits and 88 calls, and the positive
diamond selects the exact cut in 17 visits. These counts cover
search and feasibility invocations. Dispatch, the internal costs
of feasibility calls, and complete addressed-machine bit time
have separate obligations.

A direct demand arc is itself a path that each feasible cut must hit.
The compiled positive-price branch now includes every such realized
arc in the price lower bound, together with its chosen arcs. Lean
proves the same first exact minimum, including ties and a forbidden
mandatory arc. The native example selects the earliest arc priced
43 among 42 irrelevant arcs of unit price. The preceding recorded
work bounds describe the chosen-arc price guard. The strengthened
direct-demand guard has separate work accounting.

The counted direct-demand search includes all required arcs in
the price guard. Each incumbent is feasible and therefore already
contains those arcs, so the adjusted price preserves every guard
and the returned cut. The earliest sole-required-arc family now
has exactly 2r+3 visited nodes and 2r+4 feasibility calls for any
monotone price function. Native regression records 87 visits and
88 calls with the mandatory arc priced 43. Forbidding that arc
gives exact refusal in one visit and two calls. The general tree
envelope still allows exponential visits, and the total machine
cost of a visit or feasibility check is a separate question.

The compiled price guard also uses two-edge routes for the first
listed demand. Distinct internal vertices give edge-disjoint
routes. Each route untouched by the chosen and mandatory arcs
must have an arc in any feasible completion, at a price at least
the lesser of its two arc prices. Lean proves the resulting
lower bound and equality to the original first minimum-price
choice, including ties. Native checks compare with the exhaustive
diamond reference and exercise a price-43 two-edge path with
42 irrelevant arcs and forbidden-arc cases. The preceding
direct-demand counter applies to its stated search. General
worst-case runtime and the cost of evaluating this guard are
separate obligations.

The recorded two-hop fallback projects to the same exact cut.
It counts at most two feasibility calls and one evaluated price
bound per visited node. The generic envelope still allows
2^(m+1)-1 visits for m allowed arcs. If feasibility means choosing
at least one of two specified arcs, those two arcs come first
in the original order, and the first arc's fee is at most the
certified lower bound for every chosen set, then r optional arcs
give exactly 2r+5 visits, 2r+6 feasibility calls and r+1 price
checks. The native price-43 path at r=42
records 89, 90 and 43. The one-forbidden and both-forbidden
cases preserve their exact outputs and record 87/88/42 and
1/2/0. Dispatch, constructing the mandatory set and the costs
inside the counted calls remain separate.

The exact positive-price fallback now searches only the allowed
arcs in the demand corridor, in the original order. Every original
demand path lies in the corridor. Adding a skipped arc cannot
change feasibility or lower a cut's nonnegative price, and the
earlier candidate retains equal-price ties. Lean proves the same
optional minimum and bounds the recorded search by the retained
arc count. Native checks compare 48 results with the exhaustive
small reference. A three-arc route with 42 positive distractors
keeps its ordered cut and refusal behavior under exclusions, and
its counted fallback records seven visits, eight feasibility calls
and two price checks. The bound concerns the fallback tree.
Computing the corridor, dispatch and work inside tests are separate.
