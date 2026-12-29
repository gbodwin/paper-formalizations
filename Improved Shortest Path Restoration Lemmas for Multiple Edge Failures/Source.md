# Bodwin and Wang • source register

The only paper version used is [arXiv:2309.07964v2](https://arxiv.org/pdf/2309.07964v2), 5 March 2024. The PDF has 18 pages and 1,301,698 bytes. Printed numbers coincide with the PDF page indices starting at 1. Its SHA-256 is `088bb6b202548e0818ec3a57150d42843f14567d20ad47e723e25f700c13bd2b`.

## Inventory and correspondence

| Printed pages | Anchor | Obligation | Dependencies and qualifications |
|---|---|---|---|
| 1 | Definition 1 | A replacement path minimizes length after removing some set of at most f edges | Undirected, unit edges until weights introduced. The subset is unrestricted in the definition. |
| 2 | Theorem 2 | Original f + 1 restoration bound | External [ABBK+02]. |
| 2 | Corollary 3 | Remove up to f − k initial failures, then apply Theorem 2 for at most k remaining failures | Attributed to [ABBK+02]. The short reduction in v2 is distinct from its premise. |
| 2–3 | Theorem 4, upper | For positive integers k ≤ f, at most 8k + 1 subpaths, each with fault budget floor(f/k) | §§4.1–4.3. The existential statement allows arbitrary witnesses. |
| 2–3 | Theorem 4, lower | Some example forbids 2k pieces each with budget floor(f/k) − 2 | §3. A negative budget is impossible, not truncated to zero. |
| 3 | Theorem 5 | Prior weighted alternating bound | External [ABBK+02]. |
| 3 | Theorem 6 | Weighted O(k) pieces alternating with O(k) individual edges, pieces may be empty | §5. Weighted lengths are nonnegative reals. The analysis only needs nonnegativity. |
| 3 | Following Theorem 6 | Metric simplification and necessity of exceptions in general | Separate consequences. |
| 3 | §1.3, Algorithmic Considerations, opening paragraph | Enumeration over F tests only the restricted witness condition. Definition 1 permits arbitrary subsets of E within budget. | Approved clarification L6. Compare Path.Replacement, Output and Reading.output_witness. The polynomial algorithms use no such exhaustive test. |
| 3–4 | Theorems 7 and 8 | Polynomial time, actual subpaths and witness subsets of F, respectively ordinary and alternating decompositions | §6. Distinguish graph algorithms from comparison, matching and shortest-distance primitives. |
| 4–6 | §1.4, Figures 2–3 | Equal-length, first-fault intuition and motivation | Ordered.overview proves the count for unrestricted minimum witnesses. See Fidelity.md for the counterexample to subset selection at the same boundary. |
| 6 | Lemma 9 | Hall equivalence | External finite marriage theorem. |
| 6 | Definition 10 and Remark 11 | All graphs and paths, monotonicity in piece and fault budgets | Empty pieces allow padding. |
| 7–8 | Proposition 12, Figure 4 | Even and odd f two-piece lower example | Proved with the approved protected chain, see Repairs.md L1. |
| 8–10 | Proposition 13, Lemma 14, Figure 5 | k copies, intact half-arc obstruction, divisible and nondivisible cases | Includes arbitrary containing paths in both directions and unrestricted deletion semantics. |
| 10 | Corollary 15 | Odd piece count | Depends on Proposition 13 and Remark 11. |
| 10 | §4.1 and Definition 16 | Furthest admissible endpoint, strict excess for one-edge extensions, pre-light and post-light comparisons | The last piece has no extension. The fraction claim is replaced by L2. |
| 11 | Definitions 17 and 18 | Strict shortcuts include nonsimple walks. Left and right FS-pairs use a fault-free route from the corresponding end | Distinguish first-fault witnesses from general proximity. |
| 11–12 | Lemma 19 | Saturating assignment of distinct base faults from expansion | External Hall's theorem instantiated on the generating faults. |
| 11–12 | Lemma 20 | Exchange an arbitrary subset of the generating faults for its base neighborhood, preserve validity | Both orientations. For existential minimum sets the generating faults need not belong to the original F. |
| 12 | §4.2 conclusion | Minimal cardinality implies expansion and an injection | Distinct from inclusion-minimality. |
| 12–13 | Lemma 21, Corollary 22 | At most four pairs per fault, 4f total for each direction, any partition | Unit overlaps and an intact shortest path force separation. |
| 13 | End of §4 | Derive q ≤ 8k + 1 | Proved using the approved adjacency count L2. |
| 13–14 | Lemma 23, §5 | Weighted nonoverlapping extensions, at most four pairs per fault in either direction | Needs both pre- and post-light versions. |
| 14–16 | Algorithm 1, Lemma 24, Figure 6 | Initialize with F, repeat deficient-neighborhood exchanges until both matchings saturate. Bound iterations and cost. | Uses Lemma 20 and Lemma 25. No minimum guarantee. Matching with Hall certificate is a cited primitive. |
| 16 | Lemma 25 | Ordered.exact_minimum and Ordered.lemma25_general. Two orientations for coincidence and four per applicable order for distinct edges, in both directions | The approved additional order handles any generator outside F. Ordered.unreachable treats disconnected pairs. Ordered.algorithm1 proves agreement and the work bound on all active rows. |
| 16–17 | Algorithm 2, Theorem 26 | Search for next certified piece, output boundaries and retain witnesses. Analyze calls and correctness. | Approved boundary-search repair L3. No maximum claim. |
| 17 | Final paragraph | Weighted adaptation of Algorithm 2 | Skip a single edge after the accepted segment, allow empty pieces. |
| 17–18 | References | No further original results | No other paper version imported. |

## Reading notes

* Page 9 refers to a copy indexed by 2f/k in Lemma 14's proof. The construction around it uses f/k.
* Page 11 interchanges the membership labels before Lemma 19. The generator is in the current deletion set, the base in F, as specified by B(e).
* Page 12 writes a set where its cardinality is needed in the Hall inequality.
* Page 13 calls the last undefined augmentation q. With zero-based indexing it is q − 1.
* Page 16's prose uses “or” for successful matching tests. Algorithm 1 on page 15 returns only if both succeed. The replacement is (current minus A) union B, per Lemma 20. This order matters when A and B intersect.
* The k in the main results is a positive integer. The incidental real-k phrase on page 10 is not substituted for the hypotheses of Theorem 4.
