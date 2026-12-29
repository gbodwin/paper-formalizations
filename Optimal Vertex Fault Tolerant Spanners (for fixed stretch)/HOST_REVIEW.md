# What Appendix C.3 can prove

This is the earlier host-specific analysis of the unweighted, input-legal edge-query model in [1710.03164v1](https://arxiv.org/pdf/1710.03164v1), lines 167–184 and 1730–1752. It is separate from the paper. No additional girth conjecture is assumed here.

## The two quantifier orders

Write k ≥ 2, s = 2k−1, d = 1 for k=2 and d = 2 otherwise. Let N denote the input vertex count. An oracle may return any number between the true surviving distance and s times that distance. It must answer only when all failed edges are present in its input, and there are at most f of them.

**The fixed-f theorem.** For every fixed f ≥ 1, the GirthFamily k hypothesis excludes a worst-case bit bound little-o of f^((k−1)/(kd)) N^(1+1/k) over all input graphs as N tends to infinity. Even the empty fault query on high-girth graphs suffices. The corresponding lower constant can depend on f. See theorem5_real. The family premise is verified for k=2,3,5 in this range.

**The stronger question.** For each k, is there a positive integer C independent of f such that, for every positive f, every bit budget b satisfying Fits .edge s f, and every threshold M, some N ≥ M satisfies f^(k−1) N^((k+1)d) ≤ C b(N)^(kd)? This earlier result does not resolve that order of quantifiers. UNIFORM.md proves a counterexample for k=2 on arbitrary unweighted inputs. The separate result in DIAGONAL.md excludes a pointwise bound at k=2 for growing proportional budgets. Fixing a bound on f or requiring a single little-o tolerance to work also at f=1 is different. A statement allowing arbitrary superquadratic growth in f at a prescribed N would introduce an additional saturation issue. The question here lets N grow after choosing f.

## A counterexample to the proposed proof

The proof of Theorem 4 compares subgraphs using a vertex query legal in both. Theorem 5 restricts failures to input edges. Replacing the vertex query by the row-and-column faults from the spanner proof can ask about absent labels. At k=2 and f=13 let the base consist of one edge and form its sevenfold blowup. Partition its 49 edges by whether the sum of the two copy indices modulo seven belongs to {0,1,3}. Both complementary subgraphs have diameter at most three. Only the empty fault set is legal in both. For any two distinct endpoints the answer 3 is common then. On other legal queries the failed labels identify which input is possible. Examples.bad_pair and Examples.shared_decoder prove this. The two graphs can share a codeword.

The packing argument for all subgraphs would need more than the pairwise counterexample to rule out every smaller constant. The following compression theorem gives that stronger obstruction. It also applies when the base girth is higher than required.

## A shorter code on every fixed blowup host

Let G be a base graph of n vertices and m edges. The known host J replaces each vertex by t copies and each edge by the full t by t bundle. Thus N = nt and the host has mt² edges. The input H may be **any** spanning subgraph of J. For fixed G, t and f the same encoder and decoder work for every H. The host is known to both and is not charged to the bit string.

1. **Groups.** Inside each cluster, two copies are related in H if they have more than 2f common neighbors. This test includes a copy paired with itself. Any such pair has a two-step walk after the deletion of at most f edges, since at most 2f candidate middle vertices can be ruled out. Greedily extract groups of more than q pairwise related copies until none remain, with q ≤ t ≤ q². There are at most q groups per cluster. The leftover set has no such group.
2. **Rare pairs.** For every ordered pair in a cluster, store the list of all common neighbors if there are at most 2f, padding to 2f slots. Otherwise store an empty list. If a leftover copy i is adjacent to y, its adjacency is recorded whenever another copy j adjacent to y, possibly i itself, fails the relation with i.
3. **The remaining entries.** For each directed base edge u→v and each copy y of v, record the number of neighbors of y in each group over u. Also list the leftover neighbors not already witnessed by a rare pair. These are pairwise related and therefore number at most q.
4. **Shared queries.** Suppose H and K have the same summary and a query F is legal in both. For a surviving H-edge from a leftover copy to y, the lists force that same edge in K. For a grouped copy, all failed labels in that group at y belong to both graphs. Subtracting the same number of failed edges from equal counts leaves at least one surviving K-edge. Its endpoint in the group can be reached in at most two steps in K after failures. Appending that edge gives a walk of length at most three. This reasoning works for every ordered pair of inputs. Replacing every edge of a surviving walk bounds all surviving distances, including disconnected pairs.
5. **Decoder.** Return the supremum of the distances over all subgraphs with that summary for which F is legal. The actual input belongs to this set. The comparison gives the upper stretch bound for the supremum. The finite set permits exhaustive decoding. No time bound is claimed. The theorem decoder_iff proves the necessary and sufficient condition for a common decoder for arbitrary codes.

With t+1 ≤ 2^L and nt+1 ≤ 2^B the exact fixed length in bits is

    b = ntL + nt²(2f)B + 2mt(qL + qL).

The first term records group labels, the second records rare-pair witnesses, and the third records counts and the remaining neighbors. The padding uses one reserved label. The formal implementation embeds the finite product of field types into binary strings of exactly b bits. The formula is an upper bound and can exceed the adjacency mask for small parameters.

## Consequence and precise limit

For every k ≥ 2 and every positive integer R, host_rate gives a threshold for t. After t and f are fixed, all sufficiently large n and every base graph with no cycle of length at most 2k admit a code satisfying

    (R b)^k ≤ n^(k+1) (t²)^k.

The proof takes q = floor(sqrt(t))+1 for large t, L equal to the bit width of t and B twice the bit width of n for n ≥ t. The first two terms are eventually small at that order. The last term uses m^k ≤ 72^k n^(k+1) and the fact that qL/t tends to zero. The verified form uses explicit eventual integer inequalities.

In the paper's family t = ceil(f/2) at k=2 and t = floor(sqrt(f)) for k≥3. Thus t^d ≤ f. The theorem host_uniform_fails proves for each proposed C, **for all sufficiently large f, then all sufficiently large base orders n**, every such known host has a code for all of its subgraphs satisfying

    C b^(kd) < f^(k−1) (nt)^((k+1)d).

Here b is the number of bits, not an uncharged index into different decoders for different inputs H. The decoder is chosen after the host and before H. The assumption on the base is only an upper restriction on short cycles. If also n^(k+1) ≤ A m^k for a fixed A, separation gives R b < mt² for any desired R ≥ 1 in the same order of thresholds. In contrast, the uniform lower bounds using host-edge fault labels or a fixed host with weights 1 and 2k both require at least mt² bits on some input. The theorem stretch_three proves the separation unconditionally at every sufficiently large base order using the affine graph in lemma4.

Consequently no choice of subfamily on any one of these known hosts can restore the claimed uniform counting argument with input-legal faults. **This does not settle the all-graphs lower bound.** Combining codes for a union of unknown hosts must account for identifying the host or provide a single rule that works across hosts. The present proof uses that host information. DIAGONAL.md treats arbitrary input graphs in a different parameter range. It does not change the spanner lower bounds or the fixed-f incompressibility result.

## Independent review and tests

The typecheck in checks/Fidelity.lean exposes the subgraph relation by adjacency, uses the actual set of failed unordered pairs, and passes just the string, two endpoints and failure set to the reader. It also tests a version with the exact host count m t². The declaration audit includes the four host modules. No second-agent or human review is asserted.

compression_test.py independently computes a deterministic clique packing, uses explicit padded binary fields, and computes distances by breadth-first search. It enumerates all 65,536 subgraphs of K4,4 for f=1, giving distinct codes in that small case. All 120 matching complements of K5,5 share a summary for f=1. A sample of 64 matching complements of K7,7 shares a summary for f=2. The latter two tests check respectively 2,600 and 221,284 endpoint answers over all fault sets legal for at least one graph in each tested class. These finite checks provide examples of ambiguity and do not establish the asymptotic savings. The claims quantified over all inputs of a known host are proved in Lean.
