# Automated fidelity review for the unweighted edge-fault result

I found no mathematical gap in the checked statement. A distinct automated mathematical reviewer working from the archived proof, Lean sources and pinned paper reached the same conclusion independently. Human peer review remains outstanding.

## Claim suitable for review

Consider deterministic, unweighted stretch-three distance oracles for finite simple undirected graphs. The query specifies two vertices and at most f distinct unordered edges of the actual input graph. The reader knows the label set and budget. It gets the bit string and query, with no input graph argument or time bound.

There are absolute natural constants K and H such that for every integer h ≥ H, fixing f = h⁴ gives one bit budget b and one size threshold N(h). The scheme serves all orders. For **every** n ≥ N(h),

    b(n)² ≤ K h² n³
    K = 4 [2²⁰ (1 + 2 · 36 · 2³⁶)]²
      = 107667467658621707034714502931043844096.

Thus the upper coefficient of n^(3/2) is O(h), with an absolute constant. Against any integer comparison factor C > 0, take h sufficiently large that h² > CK, then fix f = h⁴. The scheme satisfies C b(n)² < f n³ for every sufficiently large n. This excludes one positive lower coefficient independent of f even when the lower assertion only asks for arbitrarily large orders after f has been chosen.

**The fixed-f theorem survives.** The same b and f also have a possibly different D > 0 with f n³ ≤ D b(n)² at arbitrarily large n. The Lean check Review.coexist proves both facts together for that one budget. It uses the internally proved stretch-three girth family for the fixed-f lower assertion. The upper result requires no girth hypothesis.

## Fidelity to arXiv 1710.03164v1

I inspected printed pages 3 and 24 and the pinned extraction, independently of the second reviewer. Theorem 5 at lines 167–184 specifies the input-edge restriction, unrestricted query time and little-o with the positive parameters given first. Appendix C.3 at lines 1730–1751 invokes the edge-fault construction in the final sentence. Host labels can fail to be legal on both subgraphs. A common answer need only satisfy graphs on which the query is legal. The proposed uniform lower coefficient is a strengthening of the fixed-f reading. A headline claiming that this disproves Theorem 5 would overstate the conclusion.

Theorem 5 itself does not explicitly repeat Theorem 3's unweighted restriction. This review covers the unweighted information model. It gives no conclusion about general weighted inputs, larger stretch, spanner sizes, or unrestricted failure labels. The Lean proof establishes deterministic functions, with a reader common to all graphs on a given vertex type. The proof note's exhaustive table search on finite public labels is an informal effectiveness argument. There is no verified running time or executable implementation.

The separate review in independent-fidelity.md followed the original verification stage.

## New Lean consumer and direct dependency audit

Review.lean is separate from the original proof root. Review.auditMetric identifies the unit-weight infimum with mathlib's ordinary graph distance for reachable pairs and with infinity otherwise. Review.exactTail reconstructs the bound directly from the local tariff, budget and composition results. Its type fixes the decimal value of K, specializes to public labels Fin n, requires a common literal Boolean-list length, exposes the reader arguments and compares answers to distance on the graph with the queried edges deleted. This checks the tail. The archived unweighted_oracle additionally covers all finite vertex types and the small-order prefix.

I traversed the kernel declaration types and proof bodies directly, bypassing the cached axiom collector. The new check fails on missing declarations, incomplete traversal, unexpected local dependencies or extra axioms. The only axioms found were propext, Classical.choice and Quot.sound.

| Declaration | Reachable constants | Uses LocalBounds and localBounds |
|---|---:|---|
| Review.exactTail | 16,309 | Neither |
| Review.coexist | 32,695 | Neither |
| Transfer.unweighted_oracle | 16,516 | Neither |
| Transfer.localBounds | 16,051 | Both, including its own declaration |
| Transfer.not_uniform | 16,518 | Both |

The historical Protocol.reduction argument is conditional. In the current project the condition has a proof, FixedStretch.Transfer.localBounds. The quantitative theorem also takes a route independent of that condition. All five traversals reach the actual tariff proof. No new mathematical premise was added.

## Attempts to falsify the result

The independent reviewer enumerated source comparisons and compatible pairs and triples for graphs up to four vertices, including the empty vertex set and zero or excessive budgets. At four vertices with f = 1 this covered 16,128 ordered source comparisons and 52,512 reader checks. The reviewer also supplied a concrete four-vertex negative control with a triangle and a leaf.

I separately implemented the one-sided rectangle fields in C++ and sorted exact field tuples for all 2,097,152 simple graphs on seven labels. The four row labels are contained in the seven column labels. The record uses q = 2 and f = 1, tests self-pairs, consults the entire graph for common neighbors and sends the three edges among the remaining labels literally. I recomputed all distances by Floyd–Warshall. Singleton records determine their graphs exactly. The 15,536 nonsingleton records contained 52,320 graphs, with at most 36 graphs per record.

All 39,273,696 legal ordered queries in nonsingleton classes passed. They included 5,610,528 equal-terminal and 282,816 disconnected cases. The maximum answer attained stretch exactly three on 127,260 positive-distance queries.

My first negative control expected failures if the maximum also included targets on which the deletion was illegal. The test correctly found zero such errors on legal source queries, causing my initial diagnostic assertion to fail. The local Settled guarantee is stronger than required on the target side. I corrected the control to test both interpretations separately. Allowing arbitrary failures in the source as well gave 161,712 violations. These are failures of that altered query model. No Lean proof change was needed.

These small tests check local records, legal domains and decoding. They do not realize the asymptotic parameter thresholds, certify the cost savings experimentally or replace the proof of three-round packing.

## Verification provenance

This review refers to the original proof checkpoint. Its public derivative updates presentation and checksums without changing the Lean sources or build inputs. It retains the 64 imported project modules plus the root, all 1,295 audited project declarations, its original proof note and companion. The exact archive SHA-256 is 56c792a845cd54a289a8c51c9f013acc1e3689603903e5d905f28f55e5eabc5b.

I rechecked every one of its 105 files, 74 input hashes and 65 local compiled module hashes. The original strict clean build passed 2,368 jobs and the recorded fresh root replay took 491.145119508 seconds. The root did not change. This audit verified that replay's inputs, objects and log, reran the full recursive axiom audit, compiled the separate consumer with warnings as errors, and replayed the new Review module against those imports. It did not repeat the entire fresh dependency replay. The three additional Lean stages took 14.063292979 seconds total with a maximum reported child RSS of 2,888,640 KiB. Logs include CPU and individual resource measurements.

I checked all 1,753 extraction line hashes and all 25 page-render hashes. The extraction SHA-256 is 5980b7571402d9706c5d79a19e24869cbc404dc4356f7960b4fd3206cbdec1f6. No original PDF byte hash is claimed.

The separate reviewer report follows below.

---

# Independent mathematical review of the uniform lower constant

**Disposition.** I found no mathematical gap in the narrowly stated result. The new theorem rules out a single positive lower coefficient valid for every fixed fault budget on arbitrarily large orders in the deterministic unweighted stretch-three actual-edge model. The fixed-budget little-o theorem survives. Describing this as a disproof of Theorem 5 without qualification would be incorrect.

## Pinned source and reading

I compared the supplied arXiv:1710.03164v1 text extraction (SHA-256 `5980b7571402d9706c5d79a19e24869cbc404dc4356f7960b4fd3206cbdec1f6`, matching the archived ledger) with the rendered printed pages 3 and 24. Both raster hashes match the archived page manifest. These hashes identify local evidence, not original PDF bytes. I reviewed the original proof note `UNIFORM.md` (SHA-256 `5953360dd47ddffbdcb3b14027c1c20c3153817a5a82a00f008d1e8b789b7aff`) against the extracted Lean sources.

Theorem 5 (lines 167–184) quantifies over positive fixed parameters k ≥ 2 and f, assumes the girth conjecture and uses little-o of √f n^(3/2) at k = 2. It allows unlimited query time, requires F ⊆ E with |F| ≤ f, and requires an answer between distance and three times distance at k = 2. Unlike Theorem 3, Theorem 5 does not explicitly restrict its general input class to unweighted graphs. Appendix C.3 (1729–1751) transfers the distinction of all subgraphs to the edge case by reference. The edge failures in a host need not be legal on both subgraphs. Only a shared legal query can force their codes to differ this way. The upper result concerns the unweighted interpretation motivated by this construction. It cannot refute a lower bound on a larger weighted input class.

## Quantifier and constant audit

`Uniform` in `Protocol.lean` (in namespace `FixedStretch.Transfer`) requires one positive natural C before f, the budget function, and an arbitrary order threshold. The inequality at a witness order is f n³ ≤ C b(n)². This is equivalent to asking for one positive coefficient in the ordinary unsquared scale, using a sufficiently large integer reciprocal square. It is stronger than the fixed-f little-o exclusion.

In `Uniform.lean`, `unweighted_oracle` has K,H first, then **every** h ≥ H, then N and b, then correctness at all sizes and the bound b(n)² ≤ K h² n³ at **every** n ≥ N. The exact f is h⁴. The global scale threshold comes from `eventually_band`. The order threshold in `eventually_size` is chosen for h alone and covers all 1 ≤ u ≤ h at once. The other branch uses h⁴ < u⁵ and the absolute scale inequalities. In particular, there is no threshold choice per graph, residual or query.

I obtained a = 262144 · 64³ = 2³⁶, A = 36a and M = 2²⁰(1 + 2A) = 5188146770731859968 from `PackCore`, `ThreeRounds`, `PayPack` and `BudgetSum`. The witness K is 4M². The i-th capped charge is bounded by A h 2²⁰ grid(n)/2ⁱ, giving the factor 2 on summation. An integer local cost subtracted from a single eligible scale survives the floor by `deduct`. The remaining factor 4 comes from grid(n)² ≤ 4n³. No h-dependent constant enters K.

For proposed C, taking h ≥ H positive with h² > CK makes C b(n)² < f n³ throughout the positive tail. Fixing that h leaves an upper ratio √K/h independent of n. It does not give little-o for that fixed f. In `theorem5_fixed` in `Conventions.lean` the lower comparison constant may depend on f, using the empty failure query. `theorem5_real` accepts `GirthFamily k`, available internally at 2 via `girth_two`. The earlier uniform `theorems3_5` uses host-legal labels for subgraphs or a binary weighted fixed graph for the oracle parts. Neither gives the disputed uniform claim in this model.

## Information and proof obligations

- `Fits` in `Rates.lean` chooses encoder and decoder before every graph on the vertex type. Specializing to Fin n fixes public labels independently of input. `Legal` in `Blowup.lean` requires no vertex faults and an unordered finite subset of the actual input edge set. `dist` in `Queries.lean` with `unitW` measures surviving walk lengths, with zero on equal terminals and infinity when disconnected. There is no host promise or hidden original graph argument to the reader.
- `cash` in `Tail.lean` obtains one common settled set per occupied code. Its arbitrary choice for unused codes only pays a budget. `compose` in `Protocol.lean` pads recursive indices and embeds the pair within the full budget. `all_graphs` uses the complete graph as universal upper host and embeds into a Boolean list of exact length. `total_rate` covers the finite prefix by `Rectangle.fits`. No list of residual sets or branch flags needs extra storage.
- `Settled` requires legality in the source alone. This stronger local requirement is used consistently. In `covers` in `PatchCode.lean`, if every target group neighbor is deleted, legality in the source implies inclusion in its neighbor set. Equal counts then force equality, contradicting survival. Leftover self-pairs are included and near tests use the whole graph. In `Grouping.decoder_iff`, the supremum ranges only over graphs with the given bits and a legal query. The true graph is among them. Concatenating replacement walks bounds every term, even when disconnected.
- I checked the maximal packing and continuation interfaces. A new allowed box in the cooled set would respect all singleton and adjacent pair caps, contradicting maximum size. The no-rectangle branch removes the self entry before counting high overlap and uses both orientations. `next` in `Cells.lean` charges only cells still relevant after each selection. The three nested `layer` applications propagate the edge promise to all graphs sharing the record. A fixed terminal and unordered fault cost at most 3 · 2 · 2B boxes, including reversed occurrences. The strict 24afB < 32a(f+1)B leaves a surviving walk. The initial promise is vacuous.
- The note's exhaustive finite table search is a valid informal effectiveness argument on public labels with public n and f. Fixed-length tables suffice because the tail proof gives those lengths and literal adjacency is always an available fallback. Lean proves existence of functions. It does not verify executable search, time, or a machine model.

`reduction` in `Protocol.lean` is conditional, but `localBounds` in `Uniform.lean` proves its premise from `tariff` and `billing`. The independent route `total_rate factor tariff` gives the quantitative theorem directly. Neither public conclusion takes a girth or local estimate hypothesis. I inspected the recursive defining-module audit and archived log, which report only propext, Classical.choice and Quot.sound for the three new conclusions and an allowed-axiom check over 195 + 1100 declarations. I did not rerun the kernel in this reviewer process.

## Independent falsification attempt

I wrote and ran `independent-fidelity-test.py` using only the Python standard library. It enumerates graphs up to four vertices and selected budgets, checking source-legal edge replacement against all-pairs distances and the maximum reader for all compatible pairs and triples. At n = 4 and f = 1 there were 16,128 ordered source tests, 87 compatible pairs, 136 compatible triples and 52,512 reader comparisons. No mismatch occurred.

For a direct negative control take a triangle on 0,1,2 with leaf 3 attached to any one of the three vertices. All three graphs can share a code at f = 1. A legal deletion of one triangle edge leaves at most two steps between any triangle vertices. A deleted leaf edge is legal only on its own attachment. If arbitrary failures were admitted, deleting {1,3} would instead give distances 1 and infinity from 0 to 3 on attachments 0 and 1. This test probes the decoder distinction specifically. It does not instantiate the enormous asymptotic threshold or certify the entire construction experimentally.

**Signed by the independent automated mathematical reviewer, Codex.** This is a separate automated source and proof review. Human peer review is not claimed.
