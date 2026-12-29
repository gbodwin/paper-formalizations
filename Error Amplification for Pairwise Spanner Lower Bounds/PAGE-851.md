# Page 851 • which paths does the fraction count?

**Approved convention.** In the proof of Lemma 2.4 count indexed paths with multiplicity through the intersection. Once a token has been selected, take its endpoint pair. The final demands remain a set of ordered pairs. This changes only the interpretation of the intermediate fraction.

## Exact source

Amir Abboud and Greg Bodwin, [Error Amplification for Pairwise Spanner Lower Bounds](https://www.weizmann.ac.il/math/AmirAbboud/sites/math.AmirAbboud/files/uploads/Error%20Amplification.pdf), SODA 2016, proof of Lemma 2.4 on p. 851, indexed B983–987. Line wrapping and mathematical glyphs are restored from extraction B.

> As an intermediate step, we will prove the following statement: for all d > 0, there is an e > 0 such that if H has only an e fraction as many layer ℓ edges as G′ for some fixed ℓ, then at least a (1 − d) fraction of the paths in P′ are missing a required layer ℓ edge in H.

The paper uses both conventions. Definition 1 at B66–70 specifies a set of endpoint pairs. B573–580 explicitly copies demands, giving each copy a separate block. B615–618 requires balanced allocation to neighboring leaves but no distinctness of ordered clone pairs. At B801–805 it says “For each token, add its start node and its end node as a pair to P′. The number of pairs is equal to the number of tokens”. B944–949 distributes edges to tokens, while B998–1011 counts pairs in P′. The p. 849 neighbor rule uses a set of nodes. Thus indexed copies are built into preprocessing, but equality of token and endpoint-image cardinalities and injectivity of ordered records are not guaranteed.

## A separating family at k = 1

Take r ≥ 20 divisible by four. Attach 2r² disjoint private arms of length r/2 to one hub in a complete bipartite graph K_{r,r}. Their tips are Lᵢ and Rᵢ, 1 ≤ i ≤ r². Use all matched tip demands and all core edge demands, one orientation each. Add M/2 − 2r² distinct off-diagonal Lᵢ,Rⱼ demands, where M = r³+r². There are enough such pairs. Each matched demand has a unique path through the hub. Every arm edge is necessary, as is each core edge. Assign each arm edge to its match and each core edge to its own demand. Extra demands receive nothing.

The ownership floor is one. Deleting the zero-owner requests and copying gives M indexed records. There are t = 2r²+2r endpoints, each incident to r records. The next floor is α = M/(2t) = r/4. No endpoint is deleted. Each gets exactly four clones with α records each. The r records of a match have at most sixteen distinct clone pairs, regardless of balance. Aligned blocks at the two ends give just four. Each core demand has distinct parents. This forces collisions even for the best possible choice of leaf assignments for this ownership.

At depth one the layer is a copy of the preprocessed graph. Keep the core and all its pendant port edges and discard the arms and their ports. Before the parity lift this keeps r²+8r of M+4t edges, a fraction 1/(r+1). The parity lift doubles both counts. Each short request retains its unique three-edge path. Every long request misses a required edge. The lift and symmetric orientations multiply both request counts equally.

* For the balanced indexed rule, every port sends two tokens per outgoing record. All record weights agree. The complete token fraction is 1/(r+1).
* For distinct endpoint pairs, the complete fraction is at least 1/17 for every clone allocation, and exactly 1/5 for aligned blocks. This also holds when counting distinct path sequences, since the relevant shortest paths are unique.

Fix d = 1/18. For any e > 0 choose r large enough that 1/(r+1) < e. More than d of the distinct requests still retain every required edge of the layer. This fails before any padding. At r = 20 the graph check gives 1,120 of 23,520 layer edges, 3,200 of 67,200 tokens and 1,600 of 8,000 distinct requests complete.

The literal instruction assigning each token to a different neighboring node is already impossible here. A long port has at most four peers and starts with r/2 tokens. The example therefore tests the endpoint image of the balanced indexed routing repair, not a successful execution of that impossible instruction. It also applies to the natural even split permitting repeated neighboring nodes at k = 1, since all peers receive a token. The initial owner assignment is permitted. This is not an impossibility result for all different preprocessing algorithms. The separate conditional implication from genuine disjoint ownership with coverage remains valid.

## Author-approved intermediate step

> Count one path per token, retaining multiplicity until after the intersection argument. For every d > 0 there is e > 0, independent of the input and layer, such that retaining at most an e fraction of a nonempty layer's edges leaves at least a 1 − d fraction of these indexed paths missing a required edge in that layer. Take the endpoint pair of a surviving witness only after finding a token missing a required edge in every layer.

For fixed balancing parameter h and depth k the verified choice is e = d/(18 L_(2k−1)), with L₀ = 1 and Lᵢ₊₁ = Lᵢ + ⌈Lᵢ/h⌉. The factor accounts for both orientation and coverage. With h = 1 this becomes d/(18·2^(2k−1)). Release.uniform gives the indexed inequality. It also yields the distinct unpadded estimate for injective ordered record endpoints. The actual construction requires no injectivity assumption. Lemma 2.4 only needs a single witness. The already checked congestion proof obtains one directly and Lemma 2.5 applies to its ordered endpoints. No theorem, table entry or prior author-approved scope changes.

## Verification boundary

[Gate.Counting](Gate/Counting.lean) proves the floor identities, feasibility arithmetic, collision obstruction, aligned ratio and failure for every e > 0 at d = 1/18 in the finite endpoint-count model. The graph realization and reduction to those counts are the argument above, [independently reviewed](Record/counts-review.md) and [tested](Evidence/Page851/example.py) for r = 20, 24 and 32. They are not a universal graph construction in Lean.

[Release.Fraction](Release/Fraction.lean) proves the approved uniform estimate. The bound on the base edge count used in Release.uniform follows from Release.base_size with the inequalities in [TokenProof.build](TokenProof/Build.lean). The [independent fraction review](Record/fraction-review.md) checks this interface. For d = 1/(2k), the union of the complete-token sets has size at most half the total token count. On a nonempty token set some token lies outside the union. The checked [missing and detour theorems](TokenProof/Charge.lean) directly derive the same witness by congestion, without any assertion about the fraction of the final padded set.

The [text fingerprints](Record/page851.json) identify the source passages inspected. Reviews citing a pending decision or a separate supplement predate this integration. The author-approved convention above supersedes those status descriptions.
