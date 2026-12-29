# Vertex Fault-Tolerant Emulators

Greg Bodwin, Michael Dinitz and Yasamin Nazari · [arXiv 2109.08042v2](https://arxiv.org/pdf/2109.08042v2) · 19 November 2021

Private paper-only candidate CP28. This edition verifies the theorem outputs under the corrections below. [The crosswalk](CROSSWALK.md) distinguishes the printed statements, proofs that work under the printed hypotheses, intermediate assertions with counterexamples and the repairs. The original paper is unchanged.

## Main results

For positive integer fault budget f ≤ n, links are repriced by distances in the surviving input graph. All results concern one output that works simultaneously for every allowed failure set and all surviving pairs.

| Result | Lean entry point in VFTEmulators | Scope |
|---|---|---|
| 1.1 | theorem_1_1_online | Weighted stretch 2k−1 for k ≥ 1 via the original online test and one coin per undirected simple path |
| 1.1, computation | theorem_1_1_efficient | Same stretch and size exponents, with the corrected polynomial construction |
| 1.2 | theorem_1_2 | Unweighted stretch-three lower bound Ω(√f n^(3/2)) on n ≥ 2 vertices |
| 1.3 | theorem_1_3 | Conditional unweighted lower bound Ω(n^(1+1/k) f^((k−1)/(2k))/k) for fixed k ≥ 3 under all-orders girth supply |
| 1.4 | theorem_1_4 and Fast.theorem_1_4_time | Unweighted additive +2, Õ(√f n^(3/2)) |
| 1.5 | theorem_1_5 and Fast.theorem_1_5_time | Unweighted additive +4, Õ(f^(1/3)n^(4/3) + nf) |

### Dependence on k

Put L = ⌈log₂(n+1)⌉ and K = 2^(64k⌈log₂(k+1)⌉). Both upper bounds for 1.1 give

    |E(H)| ≤ K · max(nf, L² n^(1+1/k) f^(⌊k/2⌋/k))

The final factor is f^((k−1)/(2k)) for odd k and √f for even k. The Lean statement uses integer powers and a disjunction. The explicit dependence is 2^{O(k log k)}. The source’s displayed local sampling calculation uses O(k)^k, and this edition makes that growth explicit. It does not establish a uniform constant-base C^k.

### Girth assumption

For fixed k, assume some positive density parameter C and threshold N₀ such that every integer N ≥ N₀ admits an N-vertex graph of girth at least 2k+2 with at least N^(1+1/k)/C edges. This is an external conjectural hypothesis. C and N₀ may depend on k. It gives the 1.3 lower bound with denominator 64kC when n ≥ max(6,4N₀²), uniformly over f. The version for all n ≥ 6 uses denominator 64k max(C,N₀²). The printed infinite-family conjecture alone yields the separate result theorem_1_3_family on arbitrarily large intervals for fixed f.

### Algorithm distinctions

The exact weighted scan of Algorithm 2 retains its original insertion test and bias d^(1−j). Its size failure probability is at most (n+1)^(−7) for each fixed path convention. Section 4 itself notes the cost of the exact gate. The polynomial construction instead tests the weight sublevel, groups ordered local walks and uses bounded fair-bit sampling. Size failure is at most 2(n+1)^(−7). Both have deterministic stretch. Algorithm 2 explicitly specifies odd k. The even case is a verified extension.

## Verification

The principal imports are in [Paper.lean](VFTEmulators/Paper.lean). This project contains only the emulator formalization, its checks and supporting evidence. No other paper formalization is required. The pinned Lean version is 4.34.0. The package relies on mathlib and the package revisions in lake-manifest.json. Install the pinned dependencies and their build artifacts, then run the following from the extracted project directory.

    sha256sum --quiet -c SHA256SUMS
    bash verify/run.sh

The script checks dependencies, compiles all project modules into a new directory with strict options, checks axioms recursively and replays the logical closure in a fresh kernel. See [review evidence](evidence/REVIEW.md), [source pin](evidence/pin.txt) and [verification record](evidence/verification.json). No compiled artifacts are included.
