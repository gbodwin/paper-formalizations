# Cubic progress in active states of Algorithm 2

This guide accompanies the Lean proof for [arXiv v2, §5.2.2](https://arxiv.org/html/2511.20111v2#S5.SS2.SSS2). It uses the printed raw objective, every legal insertion and arbitrary maximizing ties. The proof works for any admissible cover and requires only the stated path properties. The proof concerns an important price M ≥ 3 with n ≤ M³. In particular it applies whenever that price exceeds the cube-root stopping threshold for n ≥ 8. See [the source audit](../source-scope.md) for the distinction between this result and the literal phase statement.

Write G for the largest current raw drop. We show M ≤ 2^42 G^(1/3) with deliberately loose constants. Thus at M ≥ L/2 in an active phase the raw drop is at least L³/2^129. This does not validate 1/216 or 1/256. The new ingredient is to bound the number of *representatives* needed for an avoidance argument using cheap incoming rows, with a different rank spacing at each scale.

## Local facts

Fix the initial graph, chains, legal current state and one root s. Write x → y for reflexive **original** reachability. Write d(x,y) for the normalized minimum in x's filter, r(y)=d(s,y) when s → y. Only reachable prices are used. A root entry is an important target from s. Let

    W(v,R) = { y : s → y → v and d(y,v) ≤ R }.

No rank or label restriction is placed on y here. This matters for the intermediate vertices used below. A path admitted under root s has a suffix admitted from its own start y whenever the original prefix reaches y. An earlier chain entry reachable from y would also be reachable from s. For a suffix beginning within a chain, its new first vertex is itself the earliest reachable there by acyclicity. This only proves validity. It supplies upper bounds on rebased minima.

Use three facts from the Lean library.

1. Along a minimum from any root, each positive rank through the terminal price occurs at a distinct important entry. Prefix prices equal these ranks with the **same** root. From a rank-j entry the inherited suffix costs at most total price minus j plus one. These follow from fixed-root concatenation and rebasing. See `minimum_take`, `exists_entry_level`, `count_append_exact`, `allowed_rebase`.
2. Let v be a root entry, δ ≥ 1, and z the entry at rank r(v)−δ ≥ 1 of a root minimum to v. For every b → z and any set Y of rows s → y → b,

       δ Σ_{y in Y} max(0, d(y,v)−d(y,b)−δ) ≤ G.               (1)

   Indeed insert b into the first of the last δ entries by a single dart. The old suffix from each such entry to v remains valid from y. The new route to that entry uses a y-minimum to b and an admitted dart into a root entry. For the j-th of these entries xⱼ (1 ≤ j ≤ δ), the old price from y is at least d(y,v)−(δ−j) by concatenating the inherited suffix. The new price is at most d(y,b)+j. Each entry remains earliest from y because it is reachable from y and any earlier choice from y would be reachable from s. The δ distinct targets are important for each y. See `shared_suffix_margin`. This works for arbitrary b including one outside every root minimum.
3. If r(y)+R < r(v) for a root entry v, and y cannot reach v or d(y,v) ≤ R, then a root entry p at rank r(v)−R reaches v and y cannot reach p. See `rank_cut_admitted_avoidance`. In the reachable case take the last dart of a cheap y-minimum rejected by s. Its chain's earlier s-entry is inaccessible to y, but can reach v by a same-chain move and the remaining admitted suffix. Its rank is at least r(v)−R. Take the desired rank on a root minimum to this entry. Without a rejected dart, fixed-root concatenation contradicts the rank gap.

All three facts apply in the current state. Count all rows as distinct physical vertices.

## Transferring a bound on cheap incoming rows

Let r(v)>δ, and let a be its rank r(v)−δ entry as in (1). Let δ ≤ w be positive integers and R ≥ 16w. Set X=|W(v,R)|. Then

    |W(a,R+4w)| ≤ (X + G/(δw)) (1 + G/(δw²)).                (2)

Put B=W(a,R−4w). Rows in B outside W(v,R) contribute at least δw each in (1) with b=a. Thus |B| ≤ X+G/(δw). For y in W(a,R+4w) outside the union of B and W(v,R), take a **y**-minimum to a. Its price exceeds R−4w ≥ 12w. Its entries b of ranks 8w+1 through 9w are w distinct vertices with d(y,b) ≤ 9w. Their inherited suffixes give d(b,a) ≤ R+4w−8w = R−4w, so all b lie in B. For each fixed b, (1) with z=a charges at least δw per such y because d(y,v)>R. Summing over b bounds the outside rows by |B|G/(δw²).

For the stated product in (2), use an additional observation to avoid counting the overlap twice. Rows in W(v,R) contribute at most X in total, and the remaining members of B at most G/(δw). The outside rows have just been bounded. No minimum in this argument is asserted shortest after a change of source. Lean proves the coarser form used below directly, bounding the result by 4FU if X ≤ U, G ≤ Fδ³, F ≥ 1 and Fδ ≤ U.

## One scale

Take the least power of two K ≥ 16 strictly exceeding G^(1/3), so K ≤ 16 G^(1/3) since the direct dart on the violating pair gives G ≥ 1. Set k=K/2^i. We establish thresholds H_i such that every root entry u with r(u) ≥ H_i satisfies

    |W(u,k)| k² > G.                                         (3)

Start at H_0=K, by the last K entries on a root minimum and K³ > G. For a step with k ≥ 32 put

    δ=k/32, F=(K/δ)³=2^(15+3i), J=17+3i, q=4096(i+1)²,
    H_{i+1} = H_i + 2k + 4k q² + (4J+1)δ.

Suppose a root entry v at rank ≥ H_{i+1} has |W(v,k/2)| (k/2)² ≤ G. Initially the count is at most Fδ. Start R=16δ. For each j=0,...,J−1 put w=2^j δ, apply (2) four times with this w, moving to a rank δ earlier each time and adding 4w to R each time. At the start of each group R=16w. Both G/(δw) ≤ Fδ and G/(δw²) ≤ F. If the previous bound U is at least Fδ, the next bound is at most 4FU. This reaches a root entry a at rank ≥ H_i+2k+4k q²+δ with

    |W(a,64Fδ)| ≤ (4F)^(4J+1) δ = Cδ.                         (4)

Here 16·2^J=64F. Let z be the rank r(a)−δ entry of a root minimum to a.

### Small sets of representatives

For any j ≥ 1 with j+k−1 ≤ r(z), consider all root entries x → z at rank ≥ j+k−1. For each take a root minimum to x and its block of k entries of ranks j,...,j+k−1. Take a maximal pairwise vertex-disjoint subfamily of these blocks and retain the rank-j first entry of each selected block. Every x under consideration has a retained ancestor. Indeed its block meets a selected block, whose first entry reaches that intersection. Only original reachability is needed.

Each selected block contains at least δ members of W(a,64Fδ). Its last entry b reaches z and each of its k rows y has d(y,b) ≤ k. A row outside W(a,64Fδ) would contribute at least Fδ² to (1) with terminal a and pivot b, since k=32δ and F ≥ 2^15. There are fewer than δ such rows since G<Fδ³. Thus at most C blocks were selected, by (4).

For the bottom layer j=H_i we require the following restriction. Lean uses it at every layer for uniformity. For each x under consideration first take a topologically earliest root entry x' reaching x with r(x') ≥ H_i+k−1. Its rank equals H_i+k−1 by the existence of every earlier rank on a minimum. Use the block ending at x' in place of the block for x. The intersection argument and count still hold. Each retained pivot u now has **every** y with s → y → u of rank ≤ H_i+k−1. Otherwise a root minimum to y supplies an entry at rank H_i+k−1 preceding x', since u strictly precedes x'. This contradicts the choice of x'. In particular this controls even rows in W(u,k) whose own minima need a different filter.

### Descents

For any retained bottom pivot u and root entry t with r(t) ≥ H_i+4k, some root entry p at rank r(t)−3k reaches t and is unreachable from u. Otherwise u reaches all such entries, including the one on a root minimum to t. All rows y in W(u,k) have r(y)+3k<r(t) and reach all these entries. By fact 3, d(y,t)>3k. Apply (1) with δ replaced by k and b=u. Its reach to the rank r(t)−k entry follows along that minimum. The gain is ≥ k²|W(u,k)| > G, impossible.

For ranks j_l=H_i+4k l, l=0,...,q², form the representative sets above, using the restricted version at zero. They are nonempty since z qualifies at every rank. At each node t of layer l≥1 let its population be all retained bottom pivots reaching t. This is nonempty. At layer zero use the same definition, which includes t. For any specified population member, descend as just proved to p, then take a representative at layer l−1 reaching p. This is possible since r(p)=j_{l−1}+k. Its population is contained in that of t and misses the specified member. The total number of nodes is at most (q²+1)C < 2^q. Indeed log₂ C=(17+3i)(69+12i) ≤ 1173(i+1)² and log₂(q²+1) ≤ 25+4i.

This contradicts the companion's finite `LayerAvoidance.rank_lt_square_of_small_populations`. To recall its count, any q requested members can be avoided in q steps, filling in with arbitrary remaining members when necessary. If every endpoint retained over half the starting population, each could accommodate at most a 2^(−q) fraction of all ordered q-tuples. Fewer than 2^q endpoints cannot cover them. Thus a block of q steps can halve the population. Repeating q times contradicts nonemptiness. This proves the induction step of (3).

## Finishing at small scale

Stop at k=16, writing H for the last threshold. The threshold H is at most 2^36 K. For example each increment is bounded by 2^27 k(i+1)^4 and the sum of (i+1)^4/2^i over i≥0 is 300, by expanding fourth powers into falling factorials and summing the geometric series. Including H_0 gives H ≤ (1+300·2^27)K ≤ 2^36 K. Lean uses the equivalent finite telescoping inequality in `reserve_decrease`, with reserve polynomial 2^27(2i⁴+16i³+72i²+208i+300).

Repeat only the descent argument with k=16, q=2+floor(log₂ n). If M ≥ H+2k+4k q², take z to be the original entry of price M. Construct the same representatives using the bottom restriction. The nodes now number at most n because distinct layers have distinct ranks. We need no estimate (4). Thus

    M < 2^36 K + 32 + 64 (2+floor(log₂ n))².

For M ≥ 2^24 put j=floor(log₂ M). Then n ≤ M³ gives q ≤ 3j+4 and 32+64(3j+4)² ≤ 2^(j−1) ≤ M/2. Check j=24, then the left side grows by a factor less than two. Thus M < 2^37 K ≤ 2^41 G^(1/3), with slack for the stated bound. Lean uses q=3j+4 directly in this large case. Smaller M use G ≥ 1 directly.

The initial phase budget is |S|L ≤ 2n^(5/3)L. Every active step with M ≥ L/2 spends at least L³/2^129. This yields the printed asymptotic budget until reaching half or stopping. For a phase whose half is still above the stopping threshold, this is the halving assertion. The final crossing phase need only run to the algorithm cutoff. Summing the budgets geometrically gives O(n) greedy additions, so the existing O(n log* n) preprocessing and hop proof give the claimed asymptotic conclusion. With an arbitrary phase-start bound L, the same argument works while active and above half. A literal requirement to keep adding after Algorithm 2 has already stopped, or a threshold below the two-endpoint floor, is separate from this implication.
