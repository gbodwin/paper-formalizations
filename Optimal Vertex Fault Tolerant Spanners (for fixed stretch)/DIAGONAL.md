# Stretch three on arbitrary unweighted graphs

This is a separate result about the query model of [1710.03164v1](https://arxiv.org/pdf/1710.03164v1), lines 167–184. Theorem 5 specifies actual graph edges as the only legal failures. Appendix C.3, lines 1750–1751, invokes the edge-fault spanner argument. The analysis here concerns **oracle bits**, with no spanner requirement. It uses no girth hypothesis and requires no known blowup or input-specific advice.

The rendered v1 pages numbered 3 and 24 agree with the extraction on the k=2 exponent, the conditions F ⊆ E and |F| ≤ f, the distance inequalities, and the last sentence of C.3. Theorem 3 explicitly uses unweighted graphs. Theorem 5 says G=(V,E) without restating a weight convention. This review addresses unweighted inputs. Its upper bound has no implication for arbitrary weighted inputs.

## The quantifiers decide which assertion fails

Let n be the number of vertices. At k=2, the proposed scale is √f n^(3/2). Use positive integer comparison factors C to avoid roots. Write B(f,n) for the bit budget of one scheme. The reader is common to all graphs on the given vertex type for fixed f. Only the bit string, the two vertices and the failure labels go into the reader.

* **Fixed f.** For each fixed positive f, theorem5_real rules out space little-o of √f n^(3/2) as n tends to infinity. The needed girth premise at k=2 is internally proved. There is no conflict with the results below.
* **Simultaneous pointwise lower bound.** A claim requiring f n³ ≤ C B(f,n)² at every sufficiently large n and every f in 1…n fails for arbitrary unweighted input graphs at stretch three. Even an arbitrarily small fixed proportional cap on f does not repair it. This is a counterexample to that strengthening. The printed statement explicitly quantifies k and f before the little-o expression.
* **One lower constant, arbitrarily large orders after f.** The subsequent UNIFORM.md proves this assertion false. This earlier construction alone leaves open whether some C independent of f forces f n³ ≤ C b(n)² for every fixed f ≥ 1 and every admissible b at arbitrarily large n depending on f and b. Refuting that would require a bad fixed f and a scheme beating C at every sufficiently large n, for each proposed C. A single bad size per growing f does not suffice. Even an eventual threshold depending on f could exclude the sizes treated here.

The same distinction applies to a claim requiring small space uniformly over all f including f=1. Such a scheme would already violate the fixed-f result. No further verdict on the unrestricted k≥3 question follows. There the proposed scale has a different power of f.

## What Lean proves

The namespace is FixedStretch.Rectangle. The declaration fits supplies one B = bits satisfying Fits .edge 3 f (B f) for **every f**. For every finite labeled vertex type and budget the representation has at most B(f,n) bits and covers every simple undirected unweighted graph. At a legal fault set F ⊆ E of size at most f, each estimate lies between the distance in G minus F and triple that distance, including disconnected pairs.

    subquadratic    ∀ P,R ≥ 1   ∃ N   ∀ n ≥ N   ∀ f ≤ P n       R B(f,n) < n²
    diagonal        ∀ P,C ≥ 1   ∃ N   ∀ n ≥ N   ∀ n/P ≤ f ≤ P n   C B(f,n)² < f n³

The second line follows by using R = PC+1 and n ≤ P f. At f=n the ratio to the proposed scale tends to zero. The declaration separated supplies the following finite witnesses for any integers P ≥ 1 and C,M ≥ 0.

    ∃ f ≥ M,   f > 0   and   C B(f,Pf)² < f (Pf)³.

Taking P=C=i+1 and M=i yields witnesses with f→∞ and f/n=1/(i+1)→0. Their squared ratio is less than 1/(i+1). This inference uses the witness inequalities, not a Lean theorem about limits along arbitrary sublinear schedules. No rate such as f=√n is asserted.

## Why equal codes are enough

For any two inputs H,K with the same string, consider a surviving edge ab in H. We construct a walk of at most three edges in K after the same deletions. This comparison only needs legality on H. Concatenation compares all distances. For a query, take the largest distance among graphs with that code on which the query is legal. The true graph is one of them, and every other candidate has distance at most three times the true value. Grouping.comparison and Grouping.decoder_iff perform this step using extended distances. The decoder has no access to the true edge set.

## Divide the adjacency matrix

Use a rectangle U × W. Its sides can overlap. The root uses all vertices twice. A link is a distinct unordered edge, even when both orientations occur in the rectangle. Fix a positive integer r, set D=32r², and call A ⊆ U large when D times its size exceeds the size of U. Use the same rule on the other side.

1. **Color the neighborhoods.** For a side of size m, use at most 2^(⌊m/r⌋+1) colors on subsets. Two unequal subsets of the same size and color each have more than m/D elements missing from the other. To see the count, let S be the number of subsets of size at most ⌊m/D⌋. With L=4r and b=2^(2L), summing b^(m−j) over subsets of size j gives S b^(m−⌊m/D⌋) ≤ (1+b)^m. Now (1+b)^L ≤ 2 b^L and b^(L⌊m/D⌋) ≤ 2^m, so S^L ≤ 2^(2m). A neighborhood with both differences small is specified by the two differences. Hence at most S² < 2^(⌊m/r⌋+1) conflicts per subset, counting itself. Greedy coloring works. See small_count and palette in the file Palette.lean.
2. **Dense case.** Suppose every large A × B contains more than f links. Record the color and size of every row and column neighborhood within the rectangle. Equal codes distinguish this case from the sparse case. If H contains ab and K lacks it, take A to be the neighbors of b in U belonging only to K and B the neighbors of a in W belonging only to K. The palette makes both large. Every outer edge to these sets survives since it lies outside H and F ⊆ E(H). Some middle link uv from A × B survives since there are more than f distinct choices in K. The walk a–v–u–b has length three. If K contains ab, use it directly. See rows and dense.
3. **Sparse case.** Choose a large A × B with at most f links. Record the two masks and the links exactly. Equal sparse records agree on the selected rectangle and all its edges. Recurse on (U minus A) × W and A × (W minus B). Their total area is at most the parent area times 1−1/D². The partition uses ordered matrix positions. Repeated unordered edges across pieces do not affect correctness. At depth zero use an exact adjacency mask. See record, join, sparse and rectangles.

The use of F ⊆ E(H) is essential in step 2. Allowing absent edge labels would permit failures of the replacement walk's outer edges. The earlier lower bounds for host-label queries and for inputs with two possible weights therefore remain intact.

## Space accounting

Write w=⌊log₂ n⌋+1 for n positive, T=2n(1+w)+2fw+2n+2 and L=rD². The code at depth d for an area a uses at most

    ⌊(L−d)a/L⌋ + 3^d T      whenever 0 ≤ d ≤ L−2D².

The dense case uses at most 2a/r plus the row and column rounding and count fields. The sparse case spends one tag bit, 2n mask bits and at most 2fw bits for f padded unordered pairs. The two depth-(d−1) children fit because the area removed is at least a/D² and the coefficient L−d+1 is at least D². The term 3^d T pays for both child overheads and the split. The inequalities dense_bound and split_bound include the floors.

For any desired factor R choose r=4R and d=L−2D², constants independent of n and f. The root area term is at most n²/(2R). For f ≤ P n the overhead is bounded by 3^d (8+2P) w n. Eventually this is less than n²/(2R). The depth and thresholds can be enormous. The proof promises no practical savings at ordinary sizes. The function bits chooses the least available budget over permissible r,d, so the scheme need not know P or R.

## Independent checks and limits of the implementation

The consumer contract for the proportional-budget result in checks/Fidelity.lean restates the oracle using edge sets of unordered pairs, unit weights, deletion, explicit distance inequalities and a single function on f and n. The proof source uses classical choices and supplies a deterministic existence result. It is not extracted executable code. For labeled finite inputs, one can also enumerate partitions of the finite graph space in a fixed order and test all common legal queries by shortest paths. Choose the first valid partition with the fewest parts and use a fixed-length index for each part. The singleton partition guarantees termination. The comparison lemma shows how to read any valid part. This elementary implementation observation gives no useful time bound and is separate from the Lean proofs.

The independent rectangle_test.py recovers all 1,024 graphs on five vertices with three levels of splitting and checks 91 integer palette estimates. To exercise genuine collisions at small sizes it uses an illustrative D=3 with explicitly paired far-apart neighborhoods, independently checking the color condition. This smaller D is specific to the examples and supplies no asymptotic bit estimate. The nine-vertex example uses the 3 × 3 rook graph and its complement. The eighteen-vertex bipartite pair has nine common edges and a budget of two. The minimum number of unordered links on a large rectangle is two for each rook input and five and six respectively on the bipartite cross blocks. The tests compare all 2,997 and 656,424 ordered answers across the unions of the legal query domains, including cases where only one input admits a failure set. The examples test the reasoning independently of Lean. No human or separate-agent review is claimed.
