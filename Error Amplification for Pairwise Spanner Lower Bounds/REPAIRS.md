# Balanced tokens in Error Amplification for Pairwise Spanner Lower Bounds

## Exact statement

Use finite simple unweighted undirected graphs, spanning subgraphs, extended distances and ordered demands. Write n,p,t for input vertices, pairs and distinct endpoints. Let m be the minimum number of edges in an exact preserver. Lean chooses this minimum before splitting cases. On an edge-essential graph m equals the input edge count. For an input with e ≤ C m, converting the lower bound to e costs the fixed factor C. The earlier raw-edge result and its padding argument are unchanged.

For each k,h ≥ 1, put L₀ = 1 and Lᵢ₊₁ = Lᵢ + ⌈Lᵢ/h⌉. If m ≤ t the inherited Amplification.Output already gives the four scales and hardness, also for empty demands. If m > t, TokenProof.Adjusted gives a graph H with N vertices and a demand set Q. For an active port count u the checked inequalities are

    t ≤ 32u,    u ≤ 16th²
    nt^(k−1) ≤ N ≤ nt^(k−1) + k u^(k−1)(2n+u) + k²u^k
    t^k ≤ |T(Q)| ≤ t^k + 2u^k
    pt^(k−1) ≤ |Q| ≤ 3pt^(k−1) + 8Lₖ p u^(k−1)
    |E(H)| ≤ k u^(k−1)(2m+u) + k²u^k
    mt^(k−1) ≤ 32^(k−1) · 8Lₖ₋₁ · |E(F)|

The final line holds for every +(2k−1) spanner F of H on Q, including H itself. Since t ≤ n and t < m, setting h = 1 recovers all four orders with constants depending only on k. The two routes have different finite constants.

## Where the proof changes

### Ownership and degrees, pp. 847–848

Assign each essential edge to a demand requiring it. Use the inherited positive block size b = ⌊m/(2p)⌋+1. Its c full bins satisfy m ≤ 2cb, c ≤ 4p and t ≤ 32c. Lift each bin to the parity double cover with the destination on sheet zero. The projection of every owned edge recovers its original edge.

There are y = 2t candidate endpoints. If c ≥ 2yh², let d = ⌊c/(2yh²)⌋ and a = hd. Repeatedly remove endpoints with fewer than ha incidences, losing at most half the records. An endpoint with remaining degree D gets ⌊D/a⌋ slots. There are at least h slots, so even splitting gives each between a and a+d incidences. Otherwise give every incidence a separate slot with a = 1. The number u of active slots lies between min(y,c) and 8yh². Attach one pendant leaf per slot. Every retained record has both orientations. An indexed record and a distinct neighboring vertex can have different multiplicities.

### Lemma 2.1 and the slack remark, p. 849

At each of the u^k starting tuples place aLₖ tokens. In layer i, indexed from zero, distribute them as evenly as possible over the outgoing records in the current copy. The two role counts are in [a,(1+1/h)a]. The split uses cyclic allocation within each fiber. Each move changes only coordinate i. Run and Tuple construct a single consistent sequence across all k steps. Before step i the stock per tuple lies in [aLₖ₋ᵢ,aLₖ₊ᵢ]. Each outgoing record in a copy receives between Lₖ₋ᵢ₋₁ and Lₖ₊ᵢ tokens.

For h = 1, Lᵢ = 2^i exactly. For every real ε > 0 choose an integer h > 1/ε once. TokenProof.tuning proves degree ratio ≤ 1+ε and Lᵢ ≤ (h+1)(1+ε)^i, with integral loads. This controls the exponential base of the load recurrence. Port overhead and the factor 32^(k−1) in the final inequality remain separate. No corresponding improvement of every constant in the whole theorem follows.

### Lemmas 2.2–2.5, pp. 850–851

The inherited shortest-path and detour arguments apply to the leaf graph. Suppose each token has some layer with all its required edges retained. Choose that layer separately for each token and charge all b edges of its owned block. The edge with one orientation bit recovers its layer, record, block position and frozen coordinates. The coordinates earlier than i are final and the later ones initial. At most L₂ₖ₋₁ tokens use the same tagged charge. Thus

    u^k a Lₖ b ≤ 2L₂ₖ₋₁ |E(F)|.

Under the strict reverse inequality some token misses a required edge in every layer. Its reachable demand incurs excess at least 2k. Submultiplicativity L₂ₖ₋₁ ≤ Lₖ Lₖ₋₁ and m ≤ 4uab give the product bound.

The number of distinct requests is at most the token count. With injective ordered record endpoints the image contains at least au^k requests. The proof for arbitrary inputs never invokes this extra condition. Every starting tuple occurs, giving at least u^k terminals. Embed the product with nt^(k−1) additional isolated vertices, take a set of t^k vertices, and include pt^(k−1) distinct pairs on that set and all its diagonals. Overlap does not reduce either lower count. Spanners restrict back to the product. Added demands may be diagonal or disconnected.

## Which proof instructions need changes?

**Ownership and deletion, p. 847.** When b = floor(m/(2p)) > 0, an owner with c ≥ b retains floor(c/b)b ≥ c/2. Final.original_bins proves the global half bound and p ≤ number of copies < 4p. The printed 3p estimate can fail. Zero floors are genuine obstructions. For the second step refix p and t after copying and take a = floor(p/(2t)) > 0. A single simultaneous deletion can leave a terminal with fewer than a records. On the graph subdividing K₁₁ and a two-edge pendant path once per edge, demand all 57 original edges between their original ends. Each request owns its two unique edges. Copying gives 114 records, a = 4. Deleting the two records at the pendant endpoint leaves two at the preceding terminal, giving zero clones.

Use repeated deletion with fixed a. Final.peel bounds loss by ta ≤ p/2. For c ≥ a records distribute them evenly over floor(c/a) clones. Final.clone puts each load in [a,2a]. With two incidences per retained record, Final.recount puts the new terminal count in [t,8t) and retains at least half the records. These calculations count records. Independent endpoint assignments can identify distinct records. Four disjoint eight-edge paths, each with its end demand and three redundant unit demands, allow a balanced assignment of 32 copied records to just 16 distinct leaf pairs. Consequently those degree inequalities cannot silently be reused for sets. A positive integral block per distinct request also fails in general as proved in Extension.sparse_obstruction.

**Tokens, pp. 848–850.** Final.distinct_impossible shows that 2^k a tokens cannot all receive different destinations from a set of size ≤ 2a when k ≥ 2 and a > 0. Even after allowing repeated choices the incidence hypothesis can fail to control the two directed roles. The continuation checked that case and the separate assignment obstruction. There is another issue even with symmetric choices.

Take the path 0,…,32. Demand (0,4), (4,7), (7,32) and the first 13 individual edges. Assign all edges to the three long demands by interval. The block size is one, so 32 copied records survive, with four terminals and a = 4. Their loads at 0,4,7,32 are 4,7,28,25. The respective clone counts are 1,1,7,6. Assign each endpoint's successive appearances cyclically to its clones. The three copies of (4,7) go to different clones at 7. Every load lies in [4,7]. After the parity double cover, on each sheet the clone at 0 has a single distinct peer, the clone at 4, whose four distinct peers receive exactly two tokens each at k = 1 under an even split of eight. The first clone therefore receives two instead of the asserted minimum four. This uses record incidence in preprocessing and the set of distinct destinations in Step 2. If copies become separate slots the example does not apply. If copies are discarded, degree regularity itself is lost. These finite tests are executed in Evidence/examples.py. The Lean directed and assignment counterexamples and replacement proof remain independent.

**Marking, p. 852.** For r = 3 take a tree whose center has four children with 2,2,1,0 further leaves. Demand all nine edges and any 18 more distinct pairs. Every closed-neighborhood triple touches fewer than nine distinct edges. Yet marking the center and its first three children marks four vertices and nine edges. This tests the distinct-edge reading. Counting incidences with multiplicity changes this example.

Paid trees can also invalidate the progress inference. Use an r²-leaf star and r³−r² extra leaf edges for r ≥ 2. Demand the star edges first, then the extras, all unit paths. At threshold the center's BFS tree restores the entire star. If H is tested after every insertion including paid edges, the next trigger can remove only one outstanding path and restore the same star each time. If a fresh false-to-true transition is required, the condition stays true and stopping need not mean the trigger is absent. This concerns the charging proof.

The checked repair in Final.by_marking uses a batch of routes and keeps paid trees separate. Choose r ≥ 1 with p ≤ r³. If r vertices in a closed G-neighborhood touch r² distinct residual edges, remove every residual request touching them and buy the root BFS tree. Each touched request reroutes with cost ≤ +2. An incident oriented edge's tail has distance label within two of the root's label toward the target. The labels are injective along the route, so at most five distinct incident edges come from each route. Every purchase removes at least r²/5 requests. At stopping, mark a center and r−1 unmarked neighbors when possible. Otherwise mark only the center. This charges at most r per marked vertex on average, including shared edges. The proof yields ≤ 6nr edges and thus O(n p^(1/3)) for the ceiling cube root when p > 0. The empty case is already proved. It verifies the corrected batch proof and leaves the literal online order unasserted.
