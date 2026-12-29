# Private independent review of degree adaptation

**Reviewer** — Codex review agent `blind`, separate from the proof author. I used my earlier direct reading of the STACS 2016 paper and the local pin and crosswalk in `docs/SOURCE.md` and `docs/CROSSWALK.md`. This is a mathematical source review. I did not run Lean, inspect external services or edit the proofs.

## What needs a proof

The unnumbered remark after Theorem 21 (p. 5:11, L610–615) proposes increasing a guessed degree cap after exceeding a time limit. The known-cap theorems impose no success condition above the guess. Thus even a quick return can be wrong, and a timeout alone gives no certificate. An adaptive result must choose a single program before learning the true degree, control false acceptance at every guess and distinguish the probability of a long run from the probability of an incorrect graph. Application to geodetic graphs extends the remark to the setting of Theorem 28.

## Exact verification

* In `Certificate.lean`, `tree_cert_aux` chooses splits on a public candidate. Its tests compare exact descendant sets at internal nodes and all ancestry bits at small leaves. Equality of each tested set gives the same child domains. Claims 17 and 19 give star closure on the hidden graph, then Claim 20 glues the same tree. A singleton needs no tests. Conservation of |X|−1 and the 8D cutoff justify the cost. Only the candidate needs the degree cap.
* In `VerifyGraph.lean`, `good_centers` uses a strictly subunit error bound to obtain centers on the candidate alone. For any connected hidden graph passing the tests, common trees force equal distance rows, hence equal cells. Claims 25 and 27 justify exact reconstruction there. Candidate cell sizes suffice to charge the cost. In `verify28`, both graphs are promised connected and geodetic, so the two directions of `Spanning.transfer` fix ancestry, and `finish` needs a degree cap only on its reference graph. Thus both verifiers decide equality without assuming the guessed cap on the hidden graph.
* In `Meter.lean`, `checked_attempt` rejects inadmissible candidates and applies the verifier to all others. For a generator and verifier each capped at q, one attempt costs at most 2q. Wrong acceptance has probability zero for every promised input. A valid cap bounds rejection probability by the generator error. The meter charges one per betweenness query and zero per draw. Its score upper-bounds spent queries along every branch, including padded executions. These are decision-tree results with free offline computation.

## Retry accounting and final claims

In `Schedule.lean` put F(i) = C·(2ⁱ)ᵖ with p ≥ 1. At stage j a checked attempt contributes at most 2F(j) to the score. For a target i ≥ j whose cap 2ⁱ is valid, the invariant bounds the probability that score + 2F(j) exceeds 4F(i). At j = i only rejection can cause excess. For j < i, acceptance fits immediately. On rejection the continuation's reserve 2F(j+1) covers the required 4F(j). Fresh continuation draws give the same tail bound ε, without summing an error per guess. When 2ʲ ≥ n the deterministic Theorem 9 fallback fits since 4n² ≤ 2F(j). This guarantees termination and exact recovery even after repeated failed attempts.

In `Adaptive.lean`, `UnknownDegree` fixes a single finite program before the graph and D. Taking i = ⌊log₂ D⌋+1 gives D < 2ⁱ ≤ 2D. For every positive upper bound D on the true degree, the score exceeds 4C(2D)ᵖ with probability at most ε. Its meter therefore gives the same tail bound on actual queries. Let J(c) = 8(c+32)(⌊log₂ n⌋+2) for n ≥ 1.

| Result | Hidden graph promise | C | p | ε |
|---|---|---:|---:|---:|
| `adaptive21` | connected | 2,500,000(⌊√n⌋+1)³ J(c+1)⁶ | 4 | (n+1)⁻⁽ᶜ⁺¹⁾ |
| `adaptive28` | connected and geodetic | 301,000 n J(c)³ | 2 | (n+1)⁻ᶜ |

**Verdict.** I found no mathematical gap in these five modules. For fixed positive c the new construction preserves the degree-dependent rates with high probability and has zero probability of returning an incorrect graph. The second tail bound is vacuous at c = 0. The connected singleton permits D = 1. The finite program has a global bound, but its bound in terms of the actual degree is probabilistic. This resolves the unknown-degree issue in that precise sense by adding verification and a guaranteed fallback. It leaves the printed timeout-only argument unproved.
