# Identified leaves in Appendix B

Verification note for arXiv 1703.10293v1 · [Lean formalization]

## What changed

The earlier proof of Theorems 3.4 and 3.5 included direct constructions and a reduction using extra links. The pinned source at L1561–1564 and L1703–1705 instead shares vertices between the core and the selectors. The new Ledger modules verify the shared-vertex construction. All earlier theorem files are unchanged. No main bound is refuted by either of the path-inference issues below.

## B.4 and exact preservation

The core lives on a distinguished set Z in a common vertex space. Each tree embeds injectively. Their images are disjoint and meet Z exactly at the chosen leaves. Each identified leaf is the actual corresponding core vertex. The edge set is a union with no connector edges. Layout and unionGraph give these definitions.

At L1570–1579 a suffix from an exterior vertex on the target side need never cross the core. Identify.lemmaB4 proves both assertions without this suffix inference. The core supplies a potential with a difference of L between opposite terminals. After erasing a forced edge, its witness pair admits difference L+1. In the latter case the source terminal values are in [0,1] and the target terminal values in [L,L+1]. Assign 0 and L to the two kinds of exterior vertices. Every tree edge changes the value by at most one, so every walk has the required lower bound. The original witness still attains L in the intact union.

Identify.exact gives inclusion of all core edges in every exact two-fault preserver for the two roots. An injective assignment of terminals to the first-level leaves suffices. The derivation viaB3 uses one leaf per terminal, the floor-square-root condition and the original forced-edge premise.

## B.7 and additive preservation

For T¹ the root distance of leaf j is j + 3(d−j). The designated cut is the next spine edge when present and empty at the last index. Identify.lemmaB7_all checks minimality among all leaves with a two-step margin. Identify.lemmaB7 gives the larger integer gap g among the designated leaves when their intact radii are separated by g. Both are selector-only statements. The cut uses at most one edge, including when d = 1. This verifies B.7 for the T¹ trees used in the proof of Theorem 3.5. No arbitrary-height greedy selection theorem is asserted.

For a completed greedy selection with exclusion radius b, keep the chosen leaf and mark the other leaves in the closed band. The final radii differ by at least b+1 and every original radius is within b of a chosen one. Identify.count proves d ≤ k(2b+1) and k(b+1) ≤ 3d+b+1 for any k chosen leaves satisfying those two invariants. The upper bound packs disjoint intervals of integer lengths b+1. The lower bound encodes a covered leaf by a center and a signed offset. These prove the stated order when 1 ≤ b ≤ d. The Lean count takes the two final invariants as inputs. The construction itself takes every g-th leaf, avoiding an assumption that two independently selected greedy sets have exactly the requested cardinalities.

At L1758–1788 a different good leaf can be reached through a short core path, so the tree-only gap need not hold for the distance in the whole graph. Identify.extend extends prescribed terminal values to the surviving tree by a minimum over the root and all identified leaves. The distance spread just proved makes the prescribed values compatible. Identify.shield pastes these two extensions to the sparse-core potential. A route that leaves and reenters the core still pays at least the sum of the two selected root distances, the common length L and the gap. Identify.transfer proves a lower bound on the number of core edges retained by any preserver, taking the sparse core to be the actual intersection with the subgraph.

## Sizes and the order of quantifiers

Identify.build constructs a simple undirected graph. Unused copies of identified terminals are isolated, so the exact vertex count includes that padding. For equal selector widths d and a core of size n the total is N = n + 3d² + 5d. The earlier selector budget alone would not justify using the entire raw gap from the B.6 construction here.

Identify.viaB6 takes b = floor(n^(1/30734)) and sets the required integer gap to b+1. The raw gap is at least this large by strict inequality. For the number m of terminals on one side, Additive.Sized gives (bm)² ≤ n. Thus d = m(b+1) satisfies d² ≤ 4n. The total lies between n and 33n. Identify.additive instantiates the result with the checked Additive.build for every sufficiently large core size n. Every two-edge-fault preserver at tolerance b requires at least k edges with k^20000 ≥ n^20001. These inequalities use the core size and imply the corresponding orders at the assembled size. The separate direct proofs give the earlier guarantees at every sufficiently large prescribed output size.

## Review and boundaries

A separate Codex reviewer read the identified-vertex arguments, the strengthened quantifiers and the final size proof. The independent queue-BFS script checks all nonempty square incidence patterns up to three by three with uniform route lengths one through three. It also enumerates all greedy outcomes through width eleven with exclusion radii zero through 2d+1 and tests additive cases through width seven. See gluing.log for exact counts. These finite checks complement the Lean proofs.

All previous qualifications remain in effect. The L87–88 directed claim and its correction are in ONE-FAULT.md. The B.8 ownership issue is independent of the direct Theorem 3.6 proof. The runtime treatment for Section 2 counts specified scans. Total RAM cost, the derandomization announcement, and preservation of a prescribed representative among shortest-path ties remain outside the checked scope. The source digest refers to the pinned web-reader extraction. No claim about raw PDF bytes is made.
