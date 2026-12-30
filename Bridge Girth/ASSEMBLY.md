# From the source to the finite estimates

## Original budgets, arbitrary sequences of subsystem moves

[FiniteReach](Proofs/FiniteReach.lean) defines a zero-or-more step reachability test for a printed bridge. Each move maps a forward pair to a forward pair, preserves the ordering of separated blocks of a split path and pulls the priority predicate back along the parent map. This includes all three deletions in §2 and the path and vertex splits used by the regularization proof. The order test compares the original tags, so siblings can never act as earlier arcs of their own river in ordered mode. Intermediate systems have no budget cap. Only the initial system contributes to size or budgets.

The relation on forward pairs permits abstract refinements. The resulting test is exact. The direction from arbitrary sequences uses induction and the parent-trimming lemma. For the converse the formal proof constructs the two-point pieces of a shortest failing walk. They are realizable literally by deleting unused labels and incidences and splitting between the retained pairs on each parent. The endpoints are distinct and repeated pairs on one parent have disjoint, strictly separated positions. No identification, copying or interleaving of incidences is required. The final translation from an abstract pair refinement to that list of elementary deletions and cuts is a paper argument.

[FiniteScope](Proofs/FiniteScope.lean) and [FiniteReach.extremal](Proofs/FiniteReach.lean) assemble L10 and L67 at every cutoff from WingOptionalClean. L75 and L77 use positive size T≥max(n,p), as specified in [the corrections](CORRECTIONS.md). The regular witness retains at least T/16, the source-restricted witness at least T/131072. The original girth lower threshold b corresponds to k=b−1. In the Lean source legacy names Free, Feasible and Maximum still denote printed tests. Use Starting for corrected finite feasibility and Optimal for its equivalent maximum formulation.

* unchanged transfers all old witnesses through cutoff three, including T7/T11, L12–13, T78–81 and T83 at the cutoffs used. ordinaryAll and orderedAll transfer every approved infinite construction, including C41 and T29, to every finite cutoff. This preserves the lower bounds irrespective of whether a particular external construction has itself been formalized.
* Ordinary safety implies ordered safety on the same paths by restricting the allowed arc labels. Decreasing the cutoff preserves safety. The corrected maxima therefore decrease weakly with k. The numerical T14 upper bound below even holds for the legacy class.
* L50 uses the uniform argument for every legal stretch at k≥3, which permits inserting the corrected mass into its stretch formula. At cutoff two the class is unchanged. The previous stronger finite upper comparisons in T51 imply their corrected versions by inclusion. The theorem is conditional. Conjecture 9 remains a conjecture.

## T8, T14 and C3

[SamplingFinal](Proofs/SamplingFinal.lean) proves the following alternatives for all positive n,p and **every** printed ordinary cutoff-four system of mass T. B and G here are fixed integer constants in the sampling namespace.

    T ≤ 64n   or   T ≤ 64p   or
    T⁴ ≤ 128⁴ B n³ p²   or   T¹⁶ ≤ 128¹⁶ G n¹⁰ p¹¹.

This gives the exponents (3/4,1/2) and (5/8,11/16). FiniteScope.theorem8_14 applies the result to the approved class. C3 follows by applying the same estimate to A(n,p) and using RP≤3A from T37.

The proof thins before cleaning. Let q count active rows, L=⌊T/(64p)⌋ and d=⌊T/(64n)⌋ outside the two small cases. Count R≥qL²d² oriented witnesses. Set H=⌊2048q/(Ld²)⌋+1. For H>L the first alternative of [SampleScales.alternative](Proofs/SampleScales.lean) follows directly. Otherwise use h=H+1, with K=⌈512L/H⌉ bins. Strict forward windows omit the anchor. [SampleEvents](Proofs/SampleEvents.lean) proves

    R² ≤ q² K (R + 2 Σ moments).

The single R pays for the diagonal. The two orientations use the checked injection from [ForwardPairs](Proofs/ForwardPairs.lean). Volume, dyadic summation and T80 bound the moments. [SampleBalance](Proofs/SampleBalance.lean) and SampleScales give L⁶d¹⁰≤Gq⁵ or Ld³≤Bq. Multiplication by the original denominator powers and q≤p closes the estimate. For L24–25 with the original witness count, see [the accompanying argument](SOURCE.md).

## T5, T52 and T64

[NetworkModel](Proofs/NetworkModel.lean) through [NetworkBoth](Proofs/NetworkBoth.lean) implement an unweighted edge instance. Every path from a private source to its paired sink goes through a gate for each visited product cell. The first and last cells can be over arbitrary row vertices. There is no direct terminal arc. Every walk pays exactly t gate units by [NetworkWalk](Proofs/NetworkWalk.lean) and Claim 58. Assign 1/t to each gate for multicut. For sparsity assign 1/(t times the number of surviving demands) to each gate and the reciprocal demand count to each demand. All other arcs have zero length. At most N gates can be charged. Project any deleted edge to one adjacent cell. The number of cells deleted is at most the number of edges, and every surviving route lifts to an intact path. These facts give both normalized inequalities with integer arithmetic.

For T=A(n,n)≥2⁴⁰n, C42 supplies a DAG witness of size J between T/2 and T. Regularize and take d=⌊J/(128n)⌋, t=⌊d/(512(⌊log₂ d⌋+1))⌋. The initial cyclic assignment of rows to groups differs in size by at most one. Balanced exchanges cover ≥N/2 cells for N equal to d times the number of base vertices. Losses from layers, short rows and a residual target ⌊n/262144⌋ leave ≥N/4 in the margin inequality. [ProductMargin](Proofs/ProductMargin.lean) uses price ⌊Nt/2²⁵⌋. [ProductScale](Proofs/ProductScale.lean) checks the node bound 2N+2q≤T and T≤2¹⁹n(⌊log₂ n⌋+1)t.

[ProductFinal](Proofs/ProductFinal.lean) proves for either positive integer comparison factor K on the displayed feasible LP lengths

    T ≤ 2⁴⁴ n (⌊log₂ n⌋+1) K.

For smaller T the conclusion follows from K≥1. [ProductPaths](Proofs/ProductPaths.lean), [ProductWeak](Proofs/ProductWeak.lean) and [ProductDual](Proofs/ProductDual.lean) additionally prove the flow form of the inequality. A scaled path flow is a list F of labeled edge-simple routes with each occurrence worth 1/b. For each edge at most b occurrences use it, counting across all commodities. The gate charge proves |F|t≤Nb. If each demand receives at least k occurrences, the checked concurrent bound is |D|tk≤Nb. The resulting flowCut theorem applies directly to the scaled comparison guarantees MCG and SCG on these instances.

For exact supports and rational attainment see [the LP construction](DETAILS.md). The proof uses weak duality only. The polynomial corollary uses C41 at d=2. For an arbitrary large graph budget X choose the greatest n with A(n,n)≤X. Such n exists and is finite since A(n,n)≥n. From a maximizing (n+1,n+1) system remove a row and a vertex and refill any empty rows with singletons. This costs at most 2n+1 incidences, so X<A(n+1,n+1)≤A(n,n)+2n+1≤4A(n,n). C41 gives A(n,n)≥c n^(7/6), thus n≤(X/c)^(6/7). Padding the constructed instance to X gives the claimed order X^(1/7)/log X. This interpolation uses the external RP lower bound and is a paper deduction.

Two further source details follow by averaging. The covered pairs contribute at least vd/2 over d groups, each containing at most v distinct base vertices. Consequently at least d/3 groups cover ≥v/4 vertices, with group sizes between ⌊q/d⌋ and ⌊q/d⌋+1. For any integral cut disconnecting at least half the residual demands, the sparsity inequality forces cost greater than price/(2t). Thus the stronger partial multicut assertion after T52 holds with a factor two loss.

## T6, T65 and Claim 66

[FlowModel](Proofs/FlowModel.lean) encodes an explicit path-flow certificate. For each commodity there are b supporting occurrences, each containing a walk in the graph. Select a simple path from each support by erasing cycles and give it weight 1/b. For each edge separately, only occurrences containing that edge contribute. Thus the per-commodity load is at most cap(e)/b. Unit cost slots, with multiplicity, specify the edge weights. Free edges add no cost. The objective is at most price/b. For every feasible integral purchase Y the checked inequality is

    (T price)² ≤ n³ (K cost(Y) b)².

The positive right-hand target and strictly positive displayed price rule out routing all demands using free edges. The finite path LP therefore has positive optimum. The resulting gap is at least T/(K n^(3/2)). Isolated vertices supply any unused budget. [JoinGap](Proofs/JoinGap.lean) separately proves the general node-to-edge transfer for support flows and arbitrary integral choices. For Claim 66 use positive denominator, unit-cost nonterminals with terminals free, and apply the [arbitrary-weight transfer](Proofs/Weighted66.lean). The reverse simulation of a vertex purchase takes its joins and all free moves.

[FlowFinal](Proofs/FlowFinal.lean) covers all 1≤p≤K M(n) for fixed integer K≥1, including p<n by a gap-one star. The formal external hypothesis is eventual validity of 1024000⌊n/20⌋≤M(n) and K M(n)≤⌊n/4⌋². It follows from the cited external estimates M(n)=n^(2−o(1)) and M(n)=o(n²). The comparison constant is 4096000(27+2K). At p=M(n), peak uses M(n) directly in the numerator with constant 4096000·27. This yields n^(1/2−o(1)) using the external lower estimate. No arbitrary near-quadratic threshold is substituted.
