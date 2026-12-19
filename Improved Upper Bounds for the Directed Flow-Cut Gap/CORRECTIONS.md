# Proof issues and repair status

Source: [arXiv:2604.03412v3](https://arxiv.org/abs/2604.03412v3), 9 July 2026.
First checked on 9 October 2026. Updated 19 December 2026. These issues concern printed auxiliary statements or
constructions; they do not refute the headline directed flow-cut bounds.
The original published PDF and source archive are unchanged.

## Lemma 18: retain demand endpoints

Vertex cuts are defined using internal vertices, but Lemma 18 requires its
witnesses to lie on paths in G\X. This can delete a remaining demand's endpoint
without actually cutting that demand.

For any integer L>=5, take the chain 0→1→…→L+2, with n=L+3. The three reachable
initial demands are A=(0,L+1), B=(0,L+2), C=(1,L+2); all other demands are
unreachable. The first minimum-candidate mass is 3, and the algorithm starts a
new epoch. Allowed optimal weights for A and B put 4/L on vertex 1 and
(L−4)/(L(L−1)) on each vertex 2,…,L. For C put 1/L on vertices 2,…,L+1.
Unreachable demands have zero candidate mass.

Select A and a level strictly between 0 and 4/L. Exactly vertex 1 enters X.
At the next round, current mass is 2−4/L while minimum candidate mass outside X
is 1, so no epoch switch occurs for natural or binary logarithms. Nevertheless,
none of the remaining demands has a path in G\X. Lemma 18(2) forces an empty
witness system, contradicting its positive lower bound in (3). The family is
unbounded in n; asymptotic constants do not remove it. For any other fixed log
base, take L sufficiently large.

The correct residual graph for a pair (s,t) retains both endpoints:
G\(X\{s,t}). `Basic.lean` proves this exact cut/disconnection equivalence.
WitnessPrefix.lean and WitnessSystem.lean now construct the full corrected
stable-state family using internally avoiding carriers and retained internal
vertices. The carriers may have deleted original endpoints, while all witness
subpaths lie in the common residual graph. PathSystemCharging.lean proves
the finite current-mass value bound. CandidateSchedule.lean retests the gate
after each installation. AdaptiveEpoch, AdaptiveRounding and AdaptiveCost
now supply the actual stopped process, exact sampling law and unconditional
expected-cost assembly under explicit global parameter inequalities.

## Theorem 29: contraction must preserve endpoint demands

Take vertices v,u,t, edges v→u, u→v, u→t, unit costs, and weights
w(v)=w(t)=0, w(u)=1. Vertex v is nonterminal and eligible for the printed
low-weight contraction. The original demand (v,t) has internal distance 1 and
requires cutting u.

After contracting v, the graph has u→t and possibly a self-loop at u. No
reachable pair has positive minimum internal distance. The subsequent weight
and cost changes admit the empty reduced cut, which omits u and fails to cut
(v,t) in the original graph. Even vacuously including the deleted v in the
inverse mapping does not help, since v is the demand endpoint.

TerminalPorts.lean proves a permanent-representative construction with exactly
three vertices per original vertex, actual path lifting and loop-erased
projection, exact endpoint-demand distances and cut feasibility, and exact
weight/cost preservation. ShortcutContraction.lean now proves actual shortcut compression/expansion,
removed-mass weight loss, doubled fractional feasibility, and endpoint-preserving
cut/cost pullback. UnitCostReduction.lean assembles clipping, normalization and actual capacity
replication with at most 4n² vertices, weight at most 3W, and cost pullback factor 6.
The finite reduction takes a bounded-instance unit-cost oracle. The final
comparison in [ExactUnitCostComparison.lean](DirectedFlowCutGap/ExactUnitCostComparison.lean)
discharges that hypothesis. Define vufg(m,B) to be the least natural number
that works for every finite unit-cost instance with exactly m vertices and
total weight B. The theorem proves, for every n and W,

    ∃ m ≤ 4n², ∃ B ≤ 3W, vfg(n,W) ≤ 6 vufg(m,B).

If this failed for every such m and B, the integer floor of (vfg(n,W)−1)/6
would work uniformly as the unit-cost bound. The repaired reduction would
then contradict minimality of vfg. This argument makes no monotonicity
assumption about exact total weight. It proves the comparison with the
two big-O arguments interpreted as bounded choices.

[PortChainRegression.lean](DirectedFlowCutGap/PortChainRegression.lean)
proves that the source core in the example is actually removed, the demand
is at threshold, and every valid prepared cut pulls back to one containing u.
The source and sink representatives survive because only cores are contracted.

## Theorem 33: scale every multiplicative update

On printed page 32, x=w(e)α is assumed at most 1, then the proof uses
log(1+1/x)=Θ(1/x). This is false as x tends to zero. For x=2^(−m), the logarithm
grows linearly in m while 1/x grows exponentially.

The unscaled update can itself fail: on a two-edge chain with weights
ε=1/(2n), 1−ε and isolated padding, total weight is 1 and the gap factor is 1.
A cheapest-edge cut oracle multiplies the two selected-edge costs by 1+2n and
approximately 2. It selects the ε-edge in a Θ(1/log n) fraction of sufficiently
many rounds, exceeding the required polylogarithmic multiple of 1/n.

The replacement uses a common positive learning rate η<=αw(e), updating a
selected cost by 1+η/(αw(e)). The weighted potential grows by at most 1+η,
and log(1+η/(αw(e)))>=η/(2αw(e)). This gives the bound

q_e/T <= 2αw(e) [1 + log(W/w(e))/(ηT)].

`MultiplicativeWeights.lean` proves the positive-weight oracle-to-family
reduction, choosing η=min(1,αw_min) and a sufficient positive integer T so
q_e/T<=4αw(e). ZeroWeights.lean extends the finite-family theorem to arbitrary
nonnegative weights and approximation factors. A penalty argument derives
zero-weight avoidance from the original oracle; it is not an extra premise.
VertexRounding.lean instantiates this theorem using actual graph cuts and an
explicit rounding-factor premise. The scaled update changes the algorithm. For a zero factor the zero-cost
case applies directly.

[OriginalMassUniformLaws.lean](DirectedFlowCutGap/OriginalMassUniformLaws.lean)
instantiates the scaled method in both models at the original total W. For
every graph at unit threshold it gives a nonempty finite family. Sampling
a uniform index returns a valid cut for every index, with inclusion probability
at most 4 f times the weight, where f is the corresponding exact integer gap.
The separate vertex_law and edge_law in WeakCutExactMarginal give coefficient
one for a general probability law. The finite existence proof does not establish
efficient generation of the family. The printed short-list target is tracked
separately. Rounding tiny weights to zero and doubling the others can change
the total to B ≤ 2W. A bound in terms of efg(n,B) cannot be substituted for
one in terms of efg(n,W) without a comparison.

[UnscaledChain.lean](DirectedFlowCutGap/UnscaledChain.lean) checks the printed
recurrence with factor one and ties going to the light edge. For n = 2^m,
every positive horizon T has light-edge frequency at least 1/(m+3).
For each C ≥ 0 and natural k this eventually exceeds C m^k/(2n), uniformly
in T. This is a proof about the recurrence. The graph interpretation above
uses the fact that the unit-total edge factor is one for n ≥ 2.

## Lemma 26: account only for genuinely deleted vertices

WitnessThinning.lean gives a corrected numerical greedy scan. A surviving index
skipped by thinning is controlled by the failed threshold test, while only
actually deleted indices contribute to the deleted-weight budget. No monotonicity
of distances along the carrier path is assumed. Under the explicit prefix and
increment bounds, the actual selected list satisfies L/(4B)<=q−1<=L for B>=1
and L>=64B. WitnessPrefix.lean proves the suitable first-crossing graph prefix and
WitnessSystem.lean constructs the maximal endpoint-safe indexed family. Their
stable-state guarantees are now applied to the actual adaptive process by
EpochParameterBridge and AdaptiveCost.

## Constant correction in Theorem 32

The threshold w(v)>=n^(−c/(1+c))/4 bounds cost(v) by
4 n^(c/(1+c)) cost(v)w(v). The first displayed cost(X1) comparison instead
places a factor 1/4 where 4 is needed. Correcting this factor leaves the
claimed asymptotic exponent unchanged.

`verification/check_counterexamples.py` checks the finite endpoint examples
with rational arithmetic and records representative logarithmic comparisons.
The symbolic arguments above explain their asymptotic scope; numerical checks
are supplemental and are not substitutes for Lean proofs of the repairs.

The supplemental unscaled-update checker follows the actual cheapest-edge oracle
in log costs. If A=log(1+2n), B=log(1+1/(1−1/(2n))) and q is the number of
small-edge selections after T rounds, its log-cost difference D satisfies
−B<=D<=A and q/T=(B+D/T)/(A+B). Hence the limiting fraction is B/(A+B),
which is Θ(1/log n), while the small edge weight is 1/(2n). The checker records
finite trajectories and their invariant with floating-log tolerances; the
identity and growth comparison supply the symbolic explanation.

## Constant bookkeeping in the base-path lemma (Lemma 19)

The proof on printed page 14 passes from Θ estimates to the displayed exact
fixed-λ bound. That loses a universal constant. For the chain s,v1,…,v9,t,
all 11 vertices of weight 1/8, L=8, λ=1, and the single witness (v1,…,v9),
the witness has eight steps with distance increments 1/8 and final distance 1.
Its average incidence degree is 9/11 and its only base-path suffix score is 2,
while the displayed Ld/λ equals 72/11. The witness-count/mass ratio is8/11.
This checks the structural witness conditions at fixed parameters; it is not
claimed to reconstruct a complete Algorithm 2 execution.

The surrounding source explicitly permits choosing the subpolynomial factors
non-circularly. Enlarging λ before the counting argument repairs the intended
asymptotic use. The formal counting component retains explicit conservative
constants instead of inferring a factor 1 inequality from Θ notation. This is
constant bookkeeping, not a further counterexample to the headline theorem.

A related rounding detail in the charging proof (body.tex lines720–724) uses
more than a real σ intersections to infer index separation at least σ. With
σ=3/2, two consecutive intersections have separation1. The finite repair uses
2σ in that intermediate count bound for σ>=1, which supplies the required
separation and only changes a universal constant. The direct-charge comparison in Lemma 25 also writes σ/L ≫ σ/λ².
The actual threshold in the charging rule is σ/(λ² L). The direct charge
σ/L meets that threshold for λ ≥ 1. This retains the asymptotic lemma.


## Assemble expectations without conditioning away failures

In the proof of Lemma9 following the rounds-per-epoch bound
(`tex/body.tex`, lines430–435), the source assumes that every high-probability
epoch bound holds and then multiplies the unconditional expected-cost estimate
by that horizon. Conditioning on continued survival or on a favorable horizon
does not itself preserve the unconditional sampling or expectation statements.
This step needs an explicit failure contribution; it is not a counterexample
to the claimed asymptotic bound.

AdaptiveCost.lean proves the actual joint active-prefix event bound using the
supported coupling to a pre-sampled permutation and independent levels. It
bounds full-epoch cost by the unconditional truncated cost plus n times the
overrun probability. Its finite pair union bound gives an explicit failure
contribution n³ exp(−H), while rounding the horizon contributes nB/L.
The exact finite outer PMF tower then sums these unconditional bounds over
adaptive epochs. This preserves the intended estimate under the displayed
global parameter conditions, without assuming uniformity after conditioning.


## Make the sparsest-cut weight normalization explicit

The sparsest-cut corollary does not specify the scale convention for its
fractional lengths. A sparsest fractional ratio is unchanged when all lengths
are multiplied by a positive constant, whereas their total weight W changes.
Consequently a mass-sensitive bound requires an explicit normalization.

The formalized version uses W_avg=|P|·W/S, where S is the sum of the finite
demanded distances, |P|>0, and S>0. Equivalently, normalize the average demanded
distance to one (S=|P|), after which W_avg equals the total fractional weight.
The actual harmonic-threshold construction has scaled mass at most
H_|P|·W_avg and sparsity loss at most the stated main factor times the required
harmonic powers. All these factors are absorbed with explicit positive exponent
slack. Unreachable and zero-distance cases are treated separately.

This is a stated interpretation of an unspecified parameter convention, not
a refutation of the main flow-cut results. The formalization does not assert
the same sqrt(W) bound for raw mass under the different convention S=1;
under that convention its parameter is |P|W. See SPARSEST_CUT_NORMALIZATION.md
for exact statements and scope.

## Diameter normalization in Corollary 8

For a positive target diameter Δ the paper divides all weights by Δ to
reduce to threshold one. The mass parameter in that application is W/Δ.
The unit-threshold statements use the sum of the normalized weights.
