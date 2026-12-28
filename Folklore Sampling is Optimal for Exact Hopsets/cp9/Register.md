# Exact hopsets • source register
Greg Bodwin and Gary Hoppenworth, [arXiv 2304.02193v3](https://arxiv.org/pdf/2304.02193v3), 22 April 2024. The sole paper source is paper.pdf (443434 bytes, 29 PDF pages, SHA256 8808369e950cc534f8ad6ee5d840d9b138c818c6c81309ca73ff2ecacbdd9fc6). Each entry gives PDF page, then one-based line in Poppler pdftotext -layout output. Printed pages are one less than PDF pages. D means definition, T theorem, C corollary, L lemma, P proposition. A reference to an earlier result describes the intended mathematics and does not assume a corresponding Lean proof. See Status.md and Independent.md for actual coverage. Each claim column describes the source. A corrected declaration has the scope stated in the review.

| ID | PDF:line | Claim and key input |
|---|---|---|
| D1 | 2:52 | Added arcs respect directed reachability. Every reachable ordered pair can be joined within D hops. |
| D2 | 2:91 | Added edges carry original distances. Require some route of ≤D edges and weight ≤(1+ε) times the distance for each reachable pair. Exact means ε=0. |
| T1 | 2:70 | Folklore [34], linear shortcut budget and soft O(√n) hops. Prefix and suffix samples. |
| T2 | 2:77 | Prior [29], linear shortcut budget and soft O(n^(1/3)) hops. External background. |
| T3 | 3:103 | Folklore, same as T1 for exact and approximate hopsets, hence also implies T1. |
| T4 | 3:111 | Prior [7,29], fixed positive ε, linear budget and soft O(n^(1/3)) hops on weighted directed inputs. Last noun is shortcut set in print. External background. |
| T5 | 3:153 | Some weighted inputs resist every O(n) exact hopset up to soft Ω(√n). T7 with p=Cn. |
| T6 | 4:166 | Directed linear shortcut budget forces soft Ω(n^(1/4)). T8. |
| C1 | 5:227 | Undirected unit weights, exact linear budget forces soft Ω(n^(1/4)). Layered transfer, footnote 2. |
| T7 | 9:447 | For each integer 1≤p≤n², an undirected weighted n-vertex instance forces Ω(n/√(p log n)) for every exact augmentation of ≤p edges. L1 with surplus paths, §4.1. |
| L1 | 9–10:456 | p unique geodesics across ℓ=Θ(n/√(p log n)) layers, pair load ≤ℓ/z at positive hop distance z and vertex load O(ℓp/n). L2,L5,L6,P4. Scope issue. |
| P1 | 12:582 | Almost sure simultaneous uniqueness of nearest shifted step, finite tie sets. |
| P2 | 13:629 | At every nonfinal critical vertex all candidate steps fit, by accumulated drift. |
| L2 | 13:654 | Almost surely all critical routes are unique shortest. P1–3, telescoping displacements. |
| P3 | 13:657 | Pointwise smaller absolute deviation and equal sums imply smaller or equal sum of squares, equality only at equal deviations. |
| P4 | 14:717 | Distinct paths in one direction are disjoint, by translation. |
| L3 | 14:735 | Conditional split probability at least min(Δ,1) for directional gap Δ, using a fresh shift. |
| L4 | 15:777 | Gap 0<Δ<1 gives intersection ≤8 log(n)/Δ except with probability n⁻⁸, gap ≥1 gives ≤1. L2,L3. |
| L5 | 16:818 | Load of a positive-distance pair ≤max(16q log(n)/z,1). P4,L4 and extremal directions. |
| L6 | 17:901 | Directed chain expansion for p≤n, claimed L1 properties. Proof in Appendix A, PDF 27–28. Uniform obstruction. |
| T8 | 18:934 | Directed p shortcuts force Ω(n/(p^(3/4) log n)) up to n/(α log n), then Ω(n^(5/4)/(p log^(9/4)n)) up to n^(5/4). L7,L13. |
| L7 | 18:950 | Small regime p unique directed paths across Θ(n/(p^(3/4) log n)) layers with pair load ≤ℓ/z. L9,L12,P7, expansion. |
| L8 | 18:979 | External [3,8], Θ(r^(2/3)) positive planar lattice vectors in radius r, each strictly self-exposing. |
| P5 | 19:997 | Dot product with either extreme increases strictly toward it along an angular triple. L8. |
| P6 | 20:1118 | Mean consecutive chord length ≤16r³/q for W(r³). Polygon perimeter. |
| P7 | 21:1186 | All paths reach at least ℓq/(128r²) layers with probability ≥1/2. P6, Markov. |
| L9 | 22:1223 | Unique directed route per critical pair via strict projection maximization. P5,L8. |
| P8 | 23:1270 | Distinct same-direction paths disjoint by translation. |
| L10 | 23:1289 | Split chance ≥index gap g divided by q. Actual successors require a boundary correction. L8,P5,P8. |
| L11 | 23:1327 | Positive g gives intersection ≤8q log(n)/g except with probability n⁻⁸. L9–10. |
| L12 | 24:1359 | Pair load ≤max(16q log(n)/z,1). P8,L11. |
| L13 | 28:1611 | Worst-case shortcut diameter S(n,p/x)≤16x log(n) S(n,p) for 1≤x≤n, proof on PDF 29. |

Open Questions 1 and 2 (PDF 5, lines 218 and 235) are research questions, outside the result count. Section 3 counts path vertices, while a hop counts an edge.
