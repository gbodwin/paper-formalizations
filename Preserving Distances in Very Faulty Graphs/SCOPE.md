## The abstract and introduction

This supplement covers claims outside the numbered statement map of [arXiv 1703.10293v1](https://arxiv.org/pdf/1703.10293v1). Line numbers refer to the pinned extraction described in README.md. A second Codex reviewer read all four new mathematical modules and independently checked the interpretation. No human review is implied.

### How much error is necessary? · L25–35 and L123–127

Unit.Tradeoff.linear_error takes ε=p/r with positive integers p,r and p≤2r. Assume εf≥4. For every fixed natural size constant C, at every sufficiently large n there is an undirected unweighted n-vertex instance and a distinct pair such that every f-edge-fault additive spanner H for the pair with |H|^r ≤ C n^(2r−p) must have additive budget β ≥ εf/4. The graph precedes both H and β in the quantifiers. Larger constants C can absorb the r-th power of any fixed size factor, including one depending on f.

Choose h=⌊2r/p⌋ and q=⌊f/(2h)⌋. We have 2hq≤f, q≥1 and pf≤8rq. If β<2q then Theorem 3.1 applies. Raising its bound to the power r and applying the size cap gives n^(2hr) ≤ (24qh)^(2hr) C^(h+1) n^((2r−p)(h+1)). The exponent difference is p(h+1)−2r≥1. Thus n greater than the coefficient and at least the threshold of 3.1 rules this out. The proof needs no statement about small f or simultaneous growth of f with n.

For a real loss 0<ε≤2, choose rational ε′ between ε/2 and ε. An O_f(n^(2−ε)) bound implies the weaker cap at ε′. When εf≥8 this gives β≥εf/8. This density and real-power comparison is a mathematical reading of the integer theorem and lies outside the Lean proof. Losses above 2 give a vanishing edge budget, impossible even on a connected nontrivial pair. An f-independent positive lower bound at every small f would contradict exact one-fault undirected preservation.

### Directed weighted lower bound · L36–40 and L71–74

Digits.directed_edges constructs exactly n vertices for every n≥2 and every fault allowance f≥2. It forces ⌊n/2⌋² arcs under Weighted.FT with ordered arc names, nonnegative real weights and a single fixed pair. Keeping all arcs gives the elementary n² upper bound in this model.

Write k=⌊n/2⌋. The left spine runs from 0 toward k−1. The right spine runs from 2k−1 toward k. All crossings point left to right. Turn reverses a pair exactly when both endpoints belong to the right side, and it is applied to each failed arc as well. The last index on either side needs no failed arc. A selected crossing gives a directed route at its designated price. Every competing directed route maps to an undirected walk of the same weight after translating the arc names. Crossing.separates then forces the crossing. This proves the directed statement without charging two directed failures for one failed undirected edge.

### Oracle storage · L137–144 and L974–978

The paper uses “size” in the introductory summary and explicitly lower-bounds bits in Theorem 4.4. Storage units matter for exact weighted distances. In either direction model, Weighted.Records.one_fault supplies at most n tagged real values and at most n−1 edge names. Keep the ordinary distance and the replacement value for each member of a shortest-path tree rooted at the source. If the failed edge is absent from that tree, a shortest route remains whenever one originally existed. A missing value represents infinity. The common decoder also handles no failure. For larger fault budgets, retaining the graph gives the elementary quadratic bound in weighted edge records. Preprocessing and query time are outside L133–134.

Digits.label multiplies every crossing cost by a positive radix d and adds a free digit in [0,d). The spines still have weight zero. All costs are below d(6k+1). Digits.read proves that the threshold set for cuts at i,j starts exactly at d(6k−i−j) plus the digit. A cheaper walk would avoid that crossing and, after removing the low digits, cost at most 6k−i−j in the original graph. Crossing.separates forbids such a walk. With one fault only the left spine is present and the destination is fixed in column zero.

Digits.square_states forces d^(k²) distinct states for f≥2. Digits.linear_states forces d^k for f=1. These use a single decoder over a fixed topology and pair, varying only the weights. Both cover directed and undirected graphs. Only fault sets contained in the input must be answered. Digits.charge converts d=2^a to a k² or a k bits respectively, including variable-length codes. The original 4.4 bit lower bound remains intact.

Choosing a=⌊log₂ k⌋ for k≥2 keeps weights below k(6k+1). Thus even polynomial weights rule out a literal O(n²)-bit upper bound for two faults, and a literal O(n)-bit upper bound for one fault. Taking d arbitrarily large also rules out any finite uniform bit cap at fixed n≥2 for unbounded weights. For polynomial integer weights the stored names, weights and finite distances fit O(log n) bits per record, so the summary is consistent in words of Θ(log n) bits. This word interpretation and the choice of logarithm are consequences of the checked parameterized inequalities. No RAM encoding or bit upper bound for arbitrary reals is claimed.

### Outstanding scope

L87–88 states a linear bound for one unweighted pair and one edge fault in directed and undirected graphs. A chain forces n−1 edges in both modes. The undirected upper bound specializes Theorem 4.1. The subsequent Detour.no_linear proof refutes the directed linear upper bound. See ONE-FAULT.md for the construction and corrected bound.

The runtime claims in 2.1, 2.2 and 2.8 still have the scan-model qualification described in README.md. The announced derandomization at L739–740 lacks an efficient deterministic implementation here. The previous repairs and the scope distinctions for 2.4–2.6, 3.2, 4.2 and the appendix remain as recorded in AUTHOR-REVIEW.md. The quantified results concern deterministic common oracle decoders. Literature claims, novelty, open problems, the entire tie-breaking convention and every individual step of the printed proofs are outside this certificate.

### Verification

Conclusions imports the preserved 64-module proof library plus four new modules. The aggregate counts as a fifth new module. The former author archive has SHA-256 e44374f22040def5bf3ccaa9eed426aaf62241a6e4a6f8ff374c1fa3f4003d2c. Its proof files match byte for byte. The earlier review.log and the first seven finite-check logs are retained evidence from that archive. In this combined archive verification.log covers the clean project build, recursive declaration audit and fresh kernel replay including the new Detour aggregate. The separate review file remains outside the proof libraries.

The independent Python checks in checks/conclusions.py use shortest-path searches with actual failures and deleted crossings, test a one-fault table with all possible edge names on small graphs, and enumerate integer budgets near rounding boundaries. They are diagnostics. The proof does not rely on their outputs.
