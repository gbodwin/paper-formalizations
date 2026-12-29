# Prescribed paths and greedy selection

Verification note for arXiv 1703.10293v1 · [Lean formalization]

## What the paper asks for

At L209–214 the paper fixes a consistent choice among shortest paths. At L459–461 it asks that every round's selected positive-length replacement path contribute its last edge to the target set. At L510–512 and L641–654 the detour or its sampled suffix is itself the next instance's chosen path. The prefix argument at L662–668 uses consistency across different targets. These are stronger requirements than distance equality alone. The earlier Source proof needs only one optimal last edge and remains unchanged.

At L1652–1663, the proposed closed exclusion interval contains its center. If all labels in this interval are overwritten, even the first chosen leaf loses its good label. A one-leaf tree already witnesses the problem. The natural reading keeps the chosen leaf and marks only other unlabelled leaves bad. That explicit convention suffices.

## A fixed choice of shortest path

The new namespace is VeryFaulty.Source.Tie. A Rule gives one successor relation per graph and destination. Its arcs are input arcs and each vertex has at most one successor. Every finite minimum distance is realized. The prefix of a selected path agrees with the prescribed path to its intermediate endpoint. A selected path that survives a change of graph remains selected if every arc reachable from the start in the new graph was already available in the old one. These are the exact laws used in the proof. There are no assumed global constants for a rule.

Tie.lex constructs a rule from any injective priority on vertices. At each step take the least-ranked successor among those that complete a shortest path. The proof of initial shows that a better first step to the intermediate endpoint could also be used to the final endpoint. The proof of persist shows that competing routes in the new graph were already competitors. Tie.ordered supplies such a rule on every finite vertex type. The convention treats ordered routes. It does not require a route to reverse under an endpoint swap on an undirected graph.

The quantifier is one fixed rule before sampling. The algorithm reads the same rule on all intermediate graphs. Its target tree is the support of the selected paths. The result does not require one sampled output to contain every tied shortest path or to work for every possible rule simultaneously. On a two-branch diamond with no faults, keeping only one branch preserves the source-to-target distance but can omit the other branch's prescribed last edge.

## How a prescribed suffix survives

Tie.unchanged handles a surviving selected tree path. If a prescribed replacement has a new last edge, Tie.charge proves that the remaining fault budget strictly decreases. Tie.split uses the selected relation itself to split at the last tree vertex before the destination. The revised pruning convention excludes the target from the internal tree vertices. It forbids reentry into the tree and removes recorded final edges. This retains the correction to the printed vertex-fault rule documented in the earlier review.

In the smaller instance some dropped faults can re-enable arcs. For a surviving suffix, every arc reachable from its starting vertex is still available in the original failed graph. The proof uses recover_step and recover_path. Tie.same_suffix certifies a path in the intersection of the two prescribed relations at the original suffix length. Since both relations have at most one successor at each vertex, this gives edge-for-edge agreement.

Tie.with_sample branches on the divergence vertex's original distance to the target. Equality with the threshold belongs to the short case. In the long case a suffix of c+1 edges has c internal vertices. Tie.long discards the first edge and counts at least the threshold number of eligible internal splits. The hitting event excludes both the divergence vertex and the target. Each sampled candidate lies on the selected path and can use the same suffix argument.

## From rounds to the final subgraph

Tie.run_correct controls all adaptive rounds on one tape. Tie.lemma24 transfers the last-edge certificate for each residual output to the same final target set. Tie.last_mem gives membership for any prescribed penultimate vertex at the required distance. Tie.full combines the prefixes with the last edges. Tie.same_output shows that applying the rule again to the surviving output chooses the same route.

For a nonempty source set, Tie.randomized21 quantifies over the input relation, fault orientation, budget f and confidence parameter c. With n vertices, q = 2^f and k = trials n f c, the checked integer size inequality is

    |H|^q ≤ |S| (32 n k)^q n^(q−1).

The total failure probability is strictly below 1/n^c under uniform finite tapes. Success is simultaneous over targets, all permitted fault sets and prescribed routes. The recursive branch uses L ≥ 2 and certifies every round. The L = 1 fallback keeps the full graph and has no rounds to certify. The statements include mixed edge and vertex failures under the documented diagonal encoding. Paths of length zero and unreachable pairs have no last edge.

This is the repaired construction. It uses the previous integer threshold schedule, capped sampling with replacement and the common pruning rule. These are explicit implementation choices. The earlier scan bounds concern the earlier construction. No time bound for evaluating a rule or claim about derandomization is added here.

## Every greedy order

The new namespace is VeryFaulty.Unit.Identify.Greedy. For exclusion radius b take the integer floor of the real radius, since the selector distances are integers. The state consists of retained leaves G and unlabelled leaves U. Pick any i in U, insert it into G and remove its entire closed band from U. All other leaves are bad. A previous good leaf cannot lie in this band because i was unlabelled.

Greedy.overwrite checks the literal first-step failure. Greedy.smaller proves strict progress at every legal choice. Greedy.finish supplies a terminating run from every state. Greedy.invariant proves separation and characterizes the unlabelled leaves exactly as those outside every chosen band. Greedy.complete starts with all d leaves unlabelled. For every completed order, the number m of good leaves equals the number of steps, and

    m ≤ d,     d ≤ m(2b+1),     m(b+1) ≤ 3d+b+1.

The proof invokes Identify.count with the derived invariants and Identify.lemmaB7 on the actual good leaves. The chosen leaf is nearest among all leaves by Identify.lemmaB7_all. The larger gap b+1 applies among good leaves. This covers T¹ in Theorem 3.5. Two independent greedy runs need not have exactly equal sizes. The earlier identified-vertex construction uses regular spacing to provision the requested counts.

## Independent checks

A separate Codex reviewer checked both arguments, including the final restriction to internal detour vertices. The finite tests enumerate the repaired greedy choices through width seven, and compare selected routes using separate breadth-first search and simple-path enumeration. The graph tests cover all loopless directed and undirected four-vertex graphs under two opposite priority orders, with one fault for directed inputs and up to two for undirected inputs. They use threshold one and a constructed internal hitting set to exercise the deterministic implications. The probability calculation is proved separately in Lean.

The earlier notes are historical snapshots. This note supersedes their statements about greedy final invariants and prescribed choices for the unweighted sourcewise result. The weighted tie discussion, the directed L87–88 correction, and the independent B.8 diagnostic retain their previous scope. No other manuscript or externally cited theorem is required for the additions.
