# Source record

Greg Bodwin, Keerti Choudhary, Merav Parter and Noa Shahar, *New Fault Tolerant Subset Preservers*, 47th ICALP, LIPIcs 168 (2020), article 15, pp. 15:1–15:19. DOI 10.4230/LIPIcs.ICALP.2020.15, URN urn:nbn:de:0030-drops-124222. The paper credits its authors under CC BY. The source map and notes here are original summaries with corrections.

* [Greg Bodwin's publications](https://gregbodwin.com/publications/) linked the title directly to the [19-page proceedings PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol168-icalp2020/LIPIcs.ICALP.2020.15/LIPIcs.ICALP.2020.15.pdf). The title, authors, conference and DOI in the PDF agree with the [publisher record](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2020.15).
* This is the explicitly authorized exception to the arXiv-first convention. Searches of arXiv-indexed results by title and by author combination, general full-version searches and searches for coauthor copies found no exact preprint. The indexed [Parter publication list](https://www.weizmann.ac.il/math/parter/publications) also lists the conference work. This search cannot establish nonexistence. No later development or similarly titled paper has been substituted.
* Version pin is the published ICALP 2020 text at the above URL. The research reader returned text, and the runtime's allowed download hosts omit Dagstuhl. PDF byte SHA-256 unavailable. SHA-256 of the extracted text with line labels is 8304b7d9e59f3873d5f710e4e36a0681c19d65c8a8f26ff3c1913c849d7d1431 (UTF-8, L0@P0 through L1165@P18 inclusive, LF after each line, excluding web metadata). This reader-specific digest is unsuitable for checking PDF bytes.
* For each statement the table gives the printed article page (prefix 15), zero-based extraction line at the statement, dependencies in the paper and corresponding checked declarations if any. The map distinguishes a paper dependency from a Lean dependency. See the import graph and the proofs for the latter.

## Vocabulary outside numbered statements

| Pages | Notation and role | Representation |
|---|---|---|
| 2–5 | G, demand relation P, exact distances, S×S, {r}×S, S×T, VFT, EFT | Rel, Cost, Walk, Within, Preserves, productPairs, rootPairs, single, General in Basic and Single |
| 3, 5 | Gap is the diameter of the set of demanded finite distances. Layering and hypothetical hardness | Open. Empty sets and infinite distances need conventions |
| 6–7 | n vertices and m edges, positive weights, selected shortest path π, subpaths, rooted trees, descendants, LCA, replacement paths, detours | Fin n, Covers, Scale, Best, Out, InTree, Below, cut. Ordered cost refinement replaces unique shortest paths. No LCA or exact global π selector |
| 7–11 | Heavy paths, short and long replacement sets, per-source families, leftovers, partitions U/D/O, virtual edges and auxiliary shortest trees | Alternative proofs use branch, tier, Rare, Hard, Stock, Cheap and Splits. Printed path families and their union counts remain open |
| 11–15 | Sampling scale L and suffix length ℓ, partial detour, baseline H₀, minimum completion H_Q, α blocks and K targets per group | lemma24 handles the metric step. General directed construction remains open |
| 15–16 | Two directed trees, crossing edge, landmark terminals and short segments | bothTrees, dagBridge, landmarks, extend |
| 16–17 | Spine U, terminals W, spoke costs, failure selector and forced edges | Comb.graph, weight, failure, route, rigid, forced, grid, emit. Conditional gadgets and their size reductions remain open |
