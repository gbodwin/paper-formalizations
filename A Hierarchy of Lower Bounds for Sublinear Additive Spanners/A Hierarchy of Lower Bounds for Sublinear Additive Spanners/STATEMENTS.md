# Statement index for arXiv 1607.07497v3

L refers to the frozen extraction. The file link is an entry point. Exact quantifiers, alternate arguments and scope qualifications are in [Scope](SCOPE.md).

## 2.1 · Original modular paths

**Variant** · L741 · [Modular21.lean](Modular21.lean)

Under the source average-free condition, through and unique identify every intermediate vertex of a forward path in the one- and two-coordinate graphs, including unequal coordinate sizes.

## 2.2 · Retained count and lower bound

**Correction** · L865 · [Scale22.lean](Scale22.lean)

At L872 replace “on the order of” with “at least on the order of”. Retained22.shared and Tower.number count the exact aggregate for each bijection. Tower.lower22 gives p²≤|P_K|D^(2(K−1)) at recursively square orders. Tower.roundedLoss handles floors. Tower.Jump.separation rules out the reverse bound in general.

## 2.3 · Unweighted modular paths

**Main** · L900 · [Visits23.lean](Visits23.lean)

The length is (2(K−1)ℓ+1)(2ℓ−1)^(K−1). Tower.fromBiclique and replaceMatch prove ordered uniqueness. Tower.unitTally and tallyNext count (2ℓ−1)^(K−1) distinct base copies on the actual path.

## 2.4 · Critical edges

**Definition** · L930 · [Equiv59.lean](Equiv59.lean)

Tower.onePath and Tower.pathCell characterize consecutive path steps inside each child in both directions. Tower.descend lifts these marks from the biclique. Tower.criticalIff identifies exactly the edges removed by the query mask.

## 2.5 · Deletion gap

**Main** · L932 · [Amplify.lean](Amplify.lean)

Tower.detour and promote force the extra 2(2ℓ−1)^(K−1) for a deleted query. The inequality applies to every walk, including walks through subdivision vertices.

## 2.6 · Disjoint charges

**Main** · L950 · [Private59.lean](Private59.lean)

Tower.privateStep excludes every other selected query’s key from the ordered path. Tower.exactSplit derives the covering property. Tower.edges injects demands into retained edges and Tower.bits distinguishes all subsets.

## 2.7 · Original size recursion

**Qualified** · L989 · [AllOrders27.lean](AllOrders27.lean)

Tower.allOrders27 and allEdges27 bound vertices, pairs and actual unordered edges. Tower.anyAlphabet propagates a monotone subpolynomial alphabet loss through every large nominal order, with any fixed factor 1+δ per rounding. The input alphabet existence in 2.1 is cited.

## 2.8 · Sublinear lower bound

**Main** · L1050 · [Quant211.lean](Quant211.lean)

For fixed K≥2 and c<2/(K−1)^(1−1/K), Tower.polylog211 bounds the loss by exp(C√(log n log log n)) for fixed log-power terms and cutoff. Tower.intro2 and introGraph separately prescribe any diverging subpolynomial integer distance and any fixed smaller exponent.

## 2.9 · Emulator lower bound at the test distance

**Correction** · L1072 · [Light29.lean](Light29.lean)

Expand only same-terminal emulator edges of weight at most f(d_K). Tower.Steiner.expand preserves every designated test with at most 2m floor(f(d_K)) input edges, enough for the original lower bound. Tower.Drift.growing refutes the general diameter premise. Tower.Star.tests covers the separate Steiner observation.

## 2.10 · Mixed lower bound

**Qualified** · L1079 · [Odd2.lean](Odd2.lean)

Tower.beta_lower uses odd r in the original product. At any fixed exponent below the threshold, 0<ε with ε(K−1)²≤1/4 and 1/ε+2≤n^η force β≥(1/(ε(K−1)))^(K−1)/4 for every sufficiently large n.

## 2.11 · Distance oracles

**Qualified** · L1126 · [Steiner211.lean](Steiner211.lean)

Tower.rate211 and polylog211 give the quantitative sublinear bound. Tower.mixed gives the fixed smaller exponent at sufficiently small inverse-subpolynomial accuracy. Tower.Steiner.encode handles arbitrary nonnegative real weights with one extra additive unit. Tower.mixedSteiner and bitPrice account for rounding and storage.

## 3.1 · Strict center pairs

**Correction** · L1372 · [Strict31.lean](Strict31.lean)

Zero31.theorem_3_1 uses 0<q₂<q₁≤1 and q₂≤q₁³ with nested promotion. It supplies additive two on strict pairs for any initial set at mean cost ≤8nq₁²/q₂. Failure.lean treats the unrestricted rates. The balanced first two draws obey equality.

## 3.2 · Level substitution

**Discussion** · L1482 · [Law31.lean](Law31.lean)

The level-one substitution keeps the exponent. The discussion about other levels invokes [47] and is outside the verified level-one claim.

## 3.3 · Local alternative

**Definition** · L1527 · [Hierarchy/Intervals.lean](Hierarchy/Intervals.lean)

Local requires either the complete distance or access for both endpoints in the output. A nearest-center forest converts access to the appropriate nearest distance.

## 3.4 · Case recurrence

**Correction** · L1533 · [Joint35.lean](Joint35.lean)

Use the maximum. Endpoints35.local_purchase proves the graph-level alternative for every history and 2≤ℓ≤R with either printed or enlarged higher cutoffs.

## 3.5 · Scale bounds

**Correction** · L1628 · [Exact35.lean](Exact35.lean)

At ℓ=2 use 2·3^(i+1), since 102>81. Endpoints35 handles the small scales. Exact35 proves both larger-scale estimates and the high-girth shift.

## 3.6 · Full plateau composition

**Correction** · L1682 · [Plateau36.lean](Plateau36.lean)

Use Q=max(R,K), joins (Q+4)^i, nearest forests, capped promotions and sampling parameter R if K≤R or 2K otherwise. Plateau36.full includes every 4≤ℓ<K. Plateau36.ordered gives the monotone integer guarantee with leading 4K at fixed K uniformly over R≥4. Mixed accuracy uses 0<ε≤1.

## 4.1 · Unique weighted shortest paths

**Main** · L1920 · [Unique41.lean](Unique41.lean)

For the actual recursive graph, Ports.uniqueShortest proves uniqueness of the entire ordered edge list. The distance is (2K−1)ℓ(2ℓ−1)^(K−1).

## 4.2 · Long edges

**Definition** · L1931 · [Cells43.lean](Cells43.lean)

Cells.IsLong uses the least containing order. Exterior ports and individual bottom vertices are singleton cells.

## 4.3 · Long-only metric hops

**Variant** · L1943 · [PortBox.lean](PortBox.lean)

Ports.convert uses the recursively built cells. The replacement has at most 2|H| metric hops, budget (2K+1)β and the same accuracy.

## 4.4 · Ownership

**Main** · L1969 · [Own44.lean](Own44.lean)

Ports.attestedFamily and corresponds identify the recursive visit table with passage through both least enclosing cells. Ports.ownership44 gives uniqueness for long edges on the actual modular family.

## 4.5 · Unowned query gap

**Variant** · L1999 · [PortChain.lean](PortChain.lean)

Ports.grow and Chain.spine realize the recursive rails, including reversed copies. Spine.lemma45 gives the gap 2(ℓ+1)^(K−1) within (ℓ−1)^K hops on an unowned query.

## 4.6 · Original modular hopset tradeoff

**Main** · L2047 · [Full46.lean](Full46.lean)

Radix.full46 proves the asymptotic hop bound for every sufficiently large N and 1/ε+2≤N^η. The modular label construction, recursion, padding, metric lower bound and quantitative substitution are checked together.

## 4.7 · Constants

**Discussion** · L2094 · [Hierarchy/HopTheorem.lean](Hierarchy/HopTheorem.lean)

A suggested possible improvement in the source. The formal theorem gives its own explicit constant.

## 4.8 · Alternative base

**Discussion** · L2097 · [Hierarchy/HopLayer.lean](Hierarchy/HopLayer.lean)

The hypothetical biclique substitution is outside the proof. The verified weighted base gives exponent K.

## 5.1 · Additive spanner

**Main** · L2110 · [Hierarchy/HighSpanner.lean](Hierarchy/HighSpanner.lean)

The cited [9] conclusion is also reproved by Upper.theorem_5_15_additive. At girth ≥2γ+1, the error is 6γ and the size exponent is 1+1/(2γ+1).

## 5.2 · Girth conjecture

**Premise** · L2119 · [Hierarchy/GirthPremise.lean](Hierarchy/GirthPremise.lean)

The explicit High.Conjecture γ asks for a fixed positive reciprocal degree constant for all sufficiently large orders and girth at least 2γ+2. Only the conditional lower bound needs it.

## 5.3 · High-girth oracle bound

**Main** · L2124 · [Main53.lean](Main53.lean)

Under 5.2 for fixed γ≥1 and K≥2, Tower.main53 gives the claimed bit bound at any fixed smaller exponent and coefficient on the original modular family. Tower.intro5 also covers prescribed diverging subpolynomial integer distances.

## 5.4 · Exact sphere growth

**Main** · L2141 · [Spheres54.lean](Spheres54.lean)

Tower.observation54 gives at least (c/2)^d n^(d/γ) vertices at distance exactly d from each vertex for 0≤d≤γ, all large n, minimum degree ≥c n^(1/γ) and girth ≥2γ+1.

## 5.5 · Required edges

**Definition** · L2149 · [Actual56.lean](Actual56.lean)

Terminal.actual supplies for every retained edge a pair at distance γ for which every walk of length at most γ+1 contains that edge.

## 5.6 · Disjoint terminal selection

**Correction** · L2151 · [Finish56.lean](Finish56.lean)

Ring56.full56 derives exact girth 2γ+2, disjoint terminal sets at the stated orders and the required-edge property for 1≤i≤γ. The conjectured host is needed at every sufficiently large order.

## 5.7 · Distinct witnesses

**Main** · L2173 · [Cover57.lean](Cover57.lean)

Private57.unrestricted first chooses one witness per edge. The light-edge selection on that cover gives at least |E|/(4γ³) selected paths with private edges, without a terminal-size upper bound. Base57 supplies simultaneous deletion masks.

## 5.8 · Imbalanced recursive product

**Main** · L2353 · [Position58.lean](Position58.lean)

Tower.rigidStep, markedHost and replaceMatch give ordered shortest-path uniqueness for the imbalanced family. The length is γ(2(K−1)ℓ+1)(2ℓ−1)^(K−1). Tower.excursion supplies the off-route lower bound above the floor.

## 5.9 · Critical edges

**Definition** · L2437 · [Marked59.lean](Marked59.lean)

Tower.markedHost keeps the private edge assignment from 5.7. Each replacement propagates the assignment in every prescribed child. Tower.criticalIff identifies the keys with exactly the deleted edges, and Tower.pathCell checks their locations.

## 5.10 · Masked detour

**Main** · L2460 · [Iteration.lean](Iteration.lean)

Tower.grow preserves the extra 2(2ℓ−1)^(K−1) for a deleted query and preserves the exact baseline for every retained query. Tower.first accepts the finite selected base.

## 5.11 · Preserving one pair

**Main** · L2500 · [Restricted5.lean](Restricted5.lean)

Tower.retainOne preserves the selected distance after deleting the other queries’ critical edges. Tower.restricted and Tower.output give the subsequent high-girth encoding bound after padding. Tower.fitModel proves girth at least 2γ+1 and the exact counts after a replacement.

## 5.12 · Sampled base

**Premise** · L2669 · [Hierarchy/Clusters.lean](Hierarchy/Clusters.lean)

The sampled base estimate is credited to [9]. The new randomized bound adds its mean explicitly. The deterministic theorem proves its own clustering result.

## 5.13 · Complete or incomplete

**Correction** · L2756 · [Base513.lean](Base513.lean)

For independent samples at the balanced rates, one rule supplies H=E₀∪F, expected added size ≤(16γ+5)na and a fixed nearest pivot in H. For d≤ℓ either distance is ≤d+6γ or pivot access costs ≤ℓ+3γ. This replaces the strict center-pair assertion.

## 5.14 · Touched clusters

**Correction** · L2770 · [Remark514.lean](Remark514.lean)

A geodesic has at most (2γ+1) times the number of touched clusters in missing steps. Two tails in the same cluster differ in index by at most 2γ. Score accounting bounds repeated improvements separately.

## 5.15 · High-girth upper bounds

**Qualified** · L2914 · [Monotone515.lean](Monotone515.lean)

For fixed K and γ use error max{24γ·4^K,38Kγd^(1−1/K)}. The second term suffices at d≥16^K. The mixed clause uses 0<ε≤1. The 4γ emulator, 6γ spanner and stated asymptotic powers are retained. Rates515.randomized keeps the prescribed sampling analysis.

## 6.1 · Periodic product

**Variant** · L3001 · [Shortcuts61.lean](Shortcuts61.lean)

Original k-coordinate schedule. Diameter kℓ for nonempty query family. Every closure-preserving replacement of diameter D with D(k−1)<kℓ uses at least (p·|L[p]|)^k edges for per-coordinate modulus p.

## 6.2 · Transitive closure

**Main** · L3034 · [Full62.lean](Full62.lean)

Cyl.full62 proves the cited conclusion on the original modular product. For every ε>0 there are δ,B>0 and graphs of every sufficiently large order n with diameter ceil(n^δ), ≤n^(1+ε) arcs and ≥n^(2−ε) arcs required by any closure-equivalent graph of diameter D with BD<ceil(n^δ).
