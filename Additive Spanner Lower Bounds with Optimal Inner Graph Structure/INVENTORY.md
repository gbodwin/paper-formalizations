# Statement map of arXiv 2404.18337v1

[Additive Spanner Lower Bounds with Optimal Inner Graph Structure](https://arxiv.org/pdf/2404.18337v1) by Greg Bodwin, Gary Hoppenworth, Virginia Vassilevska Williams, Nicole Wein and Zixuan Xu, 29 April 2024. The assigned source is the versioned 38-page PDF, 503374 bytes, SHA-256 `740f8a77d4e72d2fd1b5c2eb99fcdb45d1d449f7edad779e0365b3f42ab72437`. Printed and PDF pages agree. Only this version is in scope.

See STATEMENTS.md for 55 individual assessments and Lean line references, SCOPE.md for the corrected statements and REVIEW.md for the mathematical comparison. ISSUES.md records discrepancies. Definitions, constructions and repeated results have their own entries so they cannot be mistaken for independent theorems.

| Page | Item | Obligation |
|---|---|---|
| 1 | Definition 1.1 | Additive and multiplicative stretch for finite distances on the same vertex set |
| 1 | Theorem 1.2 | External ADD+93 multiplicative result, background |
| 2, 29–30 | Theorem 1.3 | Spanner lower bound with exponent 3/17 from 7.20 for arbitrary linear budget |
| 4 | Definition 1.4 | Same-vertex weighted emulators, both distance inequalities |
| 4, 15 | Theorem 1.5 | Emulator lower bound with exponent 1/14, explicit budget-dependent constants and unbounded orders |
| 2–8 | Tables 1–5 and overview | Table 5 final row has r² generators and Θ(r⁴) lattice points by Table5.lean. Historical comparisons are background. The proof uses explicit alignment scales and an integral product. BL98 optimum is external |
| 8–9 | Theorem 4.1 | For r≥4 and a≥8r, counts, unique shortest paths, length threshold, intersection and edge coverage |
| 9 | Definition 4.2 | Two parabolic coordinate families and sumset |
| 9–10 | Lemma 4.3 | Extremality in the real convex hull of the four printed signed families |
| 10–11 | Construction 4.2 | Two grid copies, alternating steps, start slab, maximum complete pairs, length filter, unused-edge pruning |
| 11 | Claim 4.4 | Unique shortest including comparison with shorter walks, and length at least a/(4r) |
| 11–12 | Claim 4.5 | Common vertices lie in a single edge or point, both starting parities |
| 12 | Claim 4.6 | Inclusive alphabet bound floor(r/2)+1. The printed r/2 can fail |
| 12 | Claim 4.7 | Vertex, path and edge counts via surviving starts and congestion |
| 12–13 | Construction 5.1 | Biclique ports, subdivisions, lifted paths, pruning, bijection |
| 14 | Claims 5.1, 5.2 | Distinct paths have disjoint clique edges, each uses at least a/(4r)−1 |
| 14 | Lemma 5.3 | Missing clique edges force stretch, including contracted walks and excess length |
| 15 | Lemma 5.4 | Transfer to weighted emulators with fewer than one edge per 32 critical paths |
| 15–16 | Claim 6.1 | Closed stripes with h+1 letters, diameter h and separation at least 7r/(16c) |
| 16 | Definitions 6.2, 6.4 | Stripe sets and product restricted to matching stripe |
| 16 | Claims 6.3, 6.5 | Stripe metrics, cardinalities, ambient inclusions and extremality |
| 17 | Theorem 6.6 | For c,h≥1, r=16c³h and a≥8r, modified outer graph with path count proportional to a²r⁴/c⁵ and edge count proportional to a³r²/c² |
| 17–18, 31–32, 38 | Lemmas 6.7 and A.1 | Positive integer range m=q², ν=2^d, ν²=mf, dm³≤ν, A=400q³f, Cᵢ=16m. All five size estimates, private edges, all source–sink distances and complete equal-distance blocks. Uniqueness proved separately in A.9. CE06 is a precedent. The construction is checked locally |
| 18–20 | Construction 6.3 | Integer parameters, disjoint ports, lift, pruning and path correspondence |
| 19 | Claim 6.8 | Port incidence at most one and image in matching block, for both step families |
| 20–21 | Theorem 6.9 | Vertex exponent −35/3, density exponent 1/3, full lifted family, exact coverage and f designated private edges per internal visit |
| 21 | Definition 7.1 and Claim 7.2 | Partition the given path at sources. Charge whole crossings with a possible final inner tail |
| 22 | Definitions 7.3, 7.4, 7.5, 7.6 | Move vectors, scalar projections, unit length and difference |
| 22 | Claim 7.7 | Telescoping potential, positive denominator |
| 22–23, 26 | Claims 7.8, 7.12, 7.13 | Approximate and exact unit length and critical move cost |
| 23–24 | Claims 7.9, 7.10 | Backward and zigzag positive costs |
| 25 | Claim 7.11 | Different sink stripe gains order ψ/c² |
| 26–27 | Claims 7.14, 7.15 | Different source stripe loses at most ψ/c³ with a costly predecessor |
| 27–28 | Claim 7.16 | Two same-stripe lower bounds, alternation, individual loss |
| 28–29 | Claim 7.17 | Amortization with boundary indices and no repeated use of charges |
| 29 | Claim 7.18 and Lemma 7.19 | Forward sequences and original walks with a marked nonreference crossing |
| 29–30 | Theorem 7.20 | All large budgets, infinitely many orders, exponent 3/17, private core counting and path charging |
| 32–33 | Construction A.1 | Integral grid, rectangles, steps, auxiliary unit edges, translated sink sets |
| 33 | Claim A.2 | One-step exit from the repaired seed region |
| 33–34 | Claim A.3 | Band count, square sizes, progressions and disjointness for each direction |
| 34–35 | Claim A.4 | Factor sizes and partitions, unique matched row and residue, grid distances |
| 35 | Claim A.5 | Subdivided tree size, root lengths and repaired leaf spacing of order √A Cᵢ^(3/4) |
| 36 | Claims A.6, A.7 | Merging trees preserves grid distances and vertex count scale |
| 36–37 | Claim A.8 | Sources, sinks, block sizes and critical pair count |
| 37 | Claim A.9 | Unique minimum through the matched leaves including comparison with other trees |
| 37–38 | Claim A.10 | Private core edges via uniqueness of start and matched factor pair |

BH22 and LVWX22 are credited precedents. See REVIEW.md for the checked local arguments and changes to the move decomposition. No imported paper theorem is treated as a Lean axiom.
