# Error Amplification • historical constructions on pp. 844–845

The main amplification theorem uses k ≥ 1. The author-approved k ≥ 2 qualification applies only to the additional qualitative subset comparison on p. 845.

## Statements

**Page 844.** The paper's amplification applied to the actual Coppersmith–Elkin boundary frame yields a strict gain over the three unconditional Table 1 powers at every fixed pair exponent 1 ≤ x < 1+1/k. The transferred power stays below the conditional row. The Lean theorem takes the precise quantitative external grid estimates as an explicit premise. The derivation of that premise from the cited construction is given below. This is not a proof from an arbitrary sparse subsequence of preserver inputs.

**Page 845.** For every fixed k ≥ 2 the original amplified complete bipartite graph gives a strict improvement over the three unconditional Table 2 powers for a range extending up to the linear endpoint, with the endpoint excluded. Only the set of marked demands changes. This recovers the scale of Woodruff's Theorem 9. A two-ended adaptation of Parter gives a wider range within the same layered construction. There is no historical evidence identifying which interpretation the authors intended.

## Pinned texts

* Amir Abboud and Greg Bodwin, [Error Amplification for Pairwise Spanner Lower Bounds](https://www.weizmann.ac.il/math/AmirAbboud/sites/math.AmirAbboud/files/uploads/Error%20Amplification.pdf), SODA 2016, 841–854, DOI 10.1137/1.9781611974331.ch60. Authorized author-hosted proceedings exception. No exact arXiv counterpart was located. Indexed rendering B in Record/index.json has SHA-256 d3f862411471b523bb08fe3e701502cd554d1fcb7cb753d6fb0c0da39096a110. See B135–162 for prior results, B176–201 for the amplifier, B230–244 and B344–393 for scope and B507–532 for Woodruff's graph and the pair-selection distinction.
* Don Coppersmith and Michael Elkin, [Sparse Source-wise and Pair-wise Distance Preservers](https://citeseerx.ist.psu.edu/document?doi=4dd851a400f595628a442d6e58fa7c64f064d65f&repid=rep1&type=pdf), SODA 2005 extended abstract, 660–669, §3, especially Lemma 3.1 and (3.2). The 2016 abstract names SODA 2005, while [CE06] in the bibliography identifies the [2006 SIAM J. Discrete Math. edition](https://doi.org/10.1137/050630696), 20(2), 463–501. The detailed input here uses the indexed extended abstract. Equality of the full journal text or its quantifiers is unconfirmed.
* David P. Woodruff, [Lower Bounds for Additive Spanners, Emulators, and More](https://www.cs.cmu.edu/afs/cs/user/dwoodruf/www/w06b.pdf), FOCS 2006, 389–398, DOI 10.1109/FOCS.2006.45. Author copy, Lemmas 5–7 and Theorem 9, Cases 1 and 2 and Claims 10–12. The historical term “source-wise” in that theorem uses two endpoints in the designated set. The proof restricts the first and last levels.
* Merav Parter, [Bypassing Erdős’ Girth Conjecture: Hybrid Stretch and Sourcewise Spanners](https://people.csail.mit.edu/parter/papers/icalp14.pdf), author copy marked arXiv:1404.6835v1, 27 April 2014, §3.2, construction following Theorem 9. The paper cites ICALP 2014 Part II, 608–619, DOI 10.1007/978-3-662-43951-7_49. Here sourcewise means S × V. Only the coordinate ranges and equal layer counts are used. The indexed theorem display differs from the ensuing calculation, so no independent claim depends on that display.

The PDF hosts did not supply binaries to this workspace. Audit/primary-digests.json pins the indexed passages actually inspected, using UTF-8 with the L-number prefix and one following space removed and LF per line, concatenating the listed inclusive ranges in order. These are text hashes. The copyrighted source files are omitted.

## Pairwise derivation

Write N for output vertices, P for the pair budget and k for the depth. Fix d ≥ 3. In CE §3 take integer radius T = r^(d+1), side length L T with L > 5, and direction scale D = r^(d(d−1)). The d-dimensional box has n = L F vertices for F = L^(d−1) T^d. The compulsory edge count is Ω_d(nD) by the extreme direction count and Lemma 3.1. Its boundary frame has between F and 2d F vertices by taking one face slab and then the union of all 2d slabs. The pair endpoints are in that frame. There are O_d(FD) pairs. Adding just the frame diagonals fills the terminal count without affecting the bound or any old distance. Ordered demands are permitted in Definition 1.

In applying the grid proof, an antipode is the last point of the maximal progression with the given extreme **step**. This distinction matters for a nonprimitive vector such as (T,0,…,0). A farthest lattice point on the whole supporting line need not be reached by integral multiples of that step. Maximal progressions give the same frame count, since the next step of length at most T exits the box. Every interior directed edge belongs to one such progression. An equally short or shorter route would express the extreme step as an average of allowed steps, padded by zero as needed. Extremality forces it to follow the progression. The CE direction estimate is uniform in large integer T for fixed d, as stated at indexed lines 662–677 and 779–797. History.Frame and History.CE record exactly the external finite estimates admitted here. This explanation of their source is mathematical, outside the kernel proof. No theorem from a later paper is substituted.

Under that input Theorem 1.1 supplies order O(L F^k), pairs O(D F^k) and required edges Ω(L D F^k). History/Pair.lean proves the transfer with graph-level witnesses. For x = 1 + z/k, 0 ≤ z < 1, write l and t for the intended base-N exponents of L and T. Let c = (d+1)/(d−1) and set

    l = (1−cz)/(1+k(d−1+c)),   y = l+z/k,   t = cy/d.
    f = (d−1)l + dt,           l+kf = 1,    y+kf = x.

For z < 1/4 choose d = 3. Otherwise take d > (1+z)/(1−z) with d ≥ 3. Both l and t are positive. The forced exponent 1+y strictly exceeds x, 10/11+x(k+3)/(11(k+1)) and 9/11+x(2k+4)/(11(k+1)). It is strictly below 2/3+x(k+3)/(3(k+1)). History/Power.lean checks these signs. History/Floors.lean and History/Interpolate.lean round L and r down after a common constant shrink and pad to every sufficiently large exact N and every feasible P ≥ N^x. The strict comparison refers to the chosen exponent x, including P = ⌈N^x⌉. Padding alone does not improve the comparison at larger P. Constants and onset may depend on x and k.

## Subsets with the graph unchanged

Use the existing Amplification.Clique.family, an amplified complete bipartite base with two classes of m vertices. At depth k the graph has at most (k+k²)2^k m^k vertices. Existing tokens go from a word w over the cyclic group of order m to w+j, where the same j is added in every coordinate. Select q whole orbits of the simultaneous translation action. A shape is the list of differences from coordinate zero. There are m^(k−1) available shapes. The q m words at either end support q m² selected demands. Each selected demand must keep its designated edge in some layer by the original detour lemma. Two different selected tokens cannot charge the same retained edge, by the original no-collision lemma. Thus at least q m² edges are needed even for this restricted set. Passing to the terminal square preserves the lower bound.

History/Orbit.lean proves this without changing the graph. History/Unchanged.lean chooses m and q with integer rounding, pads exactly and proves

    e ≥ Ω_k(X N^(1/k))       for N^(1/k) ≤ X ≤ N,

where X is the exact terminal count and e counts edges of any +(2k−1) subset spanner. For k ≥ 2 and X of fixed exponent x, strict gain over all three unconditional rows holds whenever

    max{1/k, (10k−11)/(10k−3), (9k−11)/(9k−4)} < x < 1.

The gain over the clique row is (N/X)^(1/k), up to constants. Hence above any fixed lower exponent strictly inside this range the gain persists for X = o(N) approaching linear size. It vanishes in order at X = Θ(N). This recovers a scale already present in Woodruff's proof. It is an improvement over Table 2 alone, without a claim of historical novelty.

## One alphabet adjustment at each end

Parter enlarges only the first coordinate on output. Reflect that choice at the last coordinate on input. Formally we restrict the same Abboud–Bodwin product of a complete bipartite base with class size m u. A symbol has an ordinary digit and an extra digit. All extra digits vanish except the first on the right side and last on the left side. History/Product.lean uses the induced subgraph on exactly these states. No sharing trees, altered distances or new transition paths are needed.

For each ordinary word w, displacement j and labels a,b, the canonical route starts with label a on the last input coordinate and ends with b on the first output coordinate. Each fixed a,b embeds the old product as a graph homomorphism. Each canonical edge reveals both labels, since the last input is visible before the step and the first output after it. Its changing digit reveals j. The prefix and suffix determine w. History/Tokens.lean proves this recovery also for unordered edges. History/Force.lean uses the unchanged detour lemma in the ambient product, so no shortcut through the different label choices is overlooked.

    vertices ≤ (k+k²)2^k u² m^k
    terminals ≤ 2 u m^k
    required edges ≥ u² m^(k+1)

History/Round.lean chooses u = ⌊N/X⌋ and the largest m fitting A u² m^k ≤ N, with A = (k+k²)2^k+4. For every 2 ≤ X ≤ N with A N ≤ X² the padded lower bound is Ω_k(N^(1−1/k) X^(2/k)). History/Compare.lean checks that this beats all three unconditional rows for k = 2 and 9/17 < x < 1, and for k ≥ 3 and 1/2 < x < 1. It agrees with Woodruff's large-subset scale at k = 2 and exceeds it for k > 2 and fixed x < 1. Compared with the hypothetical row, the exponent difference is (k−3)(1−x)/(3k). No assumption on Hypothesis 1 is made. The two-ended adjustment is our derivation from the cited constructions. It is optional for the qualitative result.

## Where a literal reading fails

B391–393 names no specific family. An input lower estimate e ≤ t² on t distinct endpoints yields e t^(k−1) ≤ t^(k+1) after the black-box transfer. This is at most the clique scale for X = t^k. History.ceiling checks this. It applies to Woodruff's displayed subset estimate, to the Parter sourcewise estimate when counting both ends, and to the CE boundary-frame scale by History.frame_vs_clique. It concerns the given numerical deduction only.

For k = 1 the Woodruff and Parter one-layer graphs are complete bipartite. History.one proves an upper bound of 3 X² edges by retaining short routes for the terminal square, regardless of class imbalance. Thus no subset gain over the clique term arises by these endpoint restrictions at k = 1. Neither this argument nor the CE calculation refutes the existence of a different family.
