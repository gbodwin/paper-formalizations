> Historical checkpoint. See the [current proof package](README.md) for binding scope, review and replay evidence.

# Proposed correction to Theorems 4.1 and 5.1

**Recommended edit for real s.** Replace the exponent 2/s in both statements by

    e(s) = 1 / floor((s+1)/2).

Keep every occurrence of s in the metric, thresholds, output parameters and cut multiplier. This changes the exponent alone. It is the strongest uniform rounding rule checked here. There is no assertion of optimality for every s.

## Original statements

The [arXiv record](https://arxiv.org/abs/2510.10227) lists v1. The two statements are on [printed page 11](https://arxiv.org/pdf/2510.10227v1#page=12). The following is a mathematical restatement with notation expanded from [§2](https://arxiv.org/html/2510.10227v1#S2).

Let G be a finite undirected graph with nonnegative real lengths ℓ and polynomially bounded integral capacities U. Let A be a nonnegative integral node weighting at most the capacity-weighted degree at every vertex. Write N = Σᵥ A(v). A cut C is a nonnegative edge function with cost |C| = Σₑ Uₑ C(e). Its application at scale b changes lengths to ℓ + b C. The paper requires a nonzero cut in Definition 2.5.

**Theorem 4.1.** For h ≥ 1, s ≥ 2, φ > 0 and length-constrained cuts C₁,…,Cₖ, set T = Σᵢ |Cᵢ|. Evaluate Mᵢ = A₍ₕ,ₛ₎(Cᵢ) at lengths ℓ + hs Σⱼ<ᵢ Cⱼ. This is the maximum integral ordered demand with both row and column sums bounded by A, supported on pairs at distance ≤ h before stage i and strictly above hs after it. Let M = Σᵢ Mᵢ and R = T/M. The cut

    C* = (1 + 1/(s−1)) Σᵢ Cᵢ

is (h′,s′)-length φ′-sparse with respect to A, where h′ = 2h, s′ = (s−1)/2 and φ′ = O(s N^(2/s) R). Individual inputs need not be sparse. The positive parameter φ is quantified but unused. The ratio presumes M > 0.

**Theorem 5.1.** For h ≥ 1, s ≥ 2 and φ > 0, there exists an (h,s)-length φ-expander decomposition with respect to A of slack κ = O(s N^(2/s)). Thus |C| ≤ κ φ N and the graph with lengths ℓ + hs C has no (h,s)-length φ-sparse cut with respect to A.

## Verified replacement and alternatives

Set t = 2 floor((s+1)/2), so e(s) = 2/t. The [new Lean module](LengthExpander/RoundedCutBounds.lean) proves these exact choices.

| Statement | Explicit all-real guarantee | Proposed printed form |
|---|---|---|
| 4.1 | φ′ = 512 t N^(2/t) R | O(s N^e(s) R) |
| 5.1 | κ = 8 t (2N)^(2/t) | O(s N^e(s)) |

Here t ≤ s + 1 ≤ 3s/2 and 2/t ≤ 1. The verified geometry still uses real s. The existing formal conventions include finite sequences, positive volume for sparsity, M > 0, allowing zero as a decomposition for degenerate cases, and evaluating the output predicate at s′ < 2 when necessary. General results allow arbitrary integral budgets and capacities. No new restriction on the inputs is required.

* For every integer s the original rate holds. For even s the exponent equals 2/s. For odd s it improves to 2/(s+1). If only integers were intended, stating this explicitly is sufficient for the exponent issue.
* The simpler 2/floor(s) also works. It is weaker when floor(s) is odd. A uniform one-line edit across Theorems 1.3, 4.1 and 5.1 can use 2/floor(s), already covered by the historical forest result and the new cut estimates. Rounding up to 2/ceil(s) fails at s = 5/2.
* The exponent e(s) is ≤ 3/s. Theorems 1.2 and 1.4 retain s n^O(1/s) with the existing conventions. For unit capacities and degree weights N = 2m ≤ n², so substitution suffices. Existing integer estimates remain available unchanged. A downstream use requiring literal 2/s for nonintegral s with even floor needs rechecking. No algorithmic runtime claim changes.

## Why this rounding works

The auxiliary graph uses disjoint outgoing and incoming copies. Every walk joining the endpoints of an edge has odd length. The original metric argument excludes all earlier walks of length ≤ floor(s). If that floor is odd, the next length is even and cannot occur. Thus the graph has the parallel-greedy property at t. The earlier integer density and dispersion proofs apply at t. Projection, strict separation, rescaling, and maximality remain at the original s. The decomposition uses the unscaled sum. This reasoning concerns the auxiliary graph and does not assume arbitrary parallel-greedy graphs are bipartite.

## Counterexample and proof corrections

Take K(a,a), a > 0, unit capacities and node budgets, h = 10, s = 5/2, φ = 1 and initial edge length 9. N = 2a. A singleton cut of value one costs 1. For a ≥ 2 a shortest possible detour after this cut is shown below.

    u ───── 9 ───── x
    │               │
   34               9
    │               │
    v ───── 9 ───── y

The direct length is 34 and any detour costs at least 27 > hs = 25. Any expanding result must have every edge longer than 10, since otherwise a further singleton cut separates its endpoints with positive demand and sparsity ≤ 1. Thus each edge receives > 1/25 and total cost exceeds a²/25, contradicting O(a^(9/5)).

Cut each edge once in any order. At each stage only that edge's two ordered pairs are newly separated among near pairs. Mᵢ = 2, T = a², M = 2a², R = 1/2. The prescribed union has cost 5a²/3 and volume exactly 2a by a bidirectional perfect matching. Its sparsity is 5a/6, a loss of 5a/3 over R, contradicting O(a^(4/5)). At a = 10 the cost is 500/3 and sparsity 25/3. The family as a grows rules out every constant.

The [Lean counterexample](LengthExpander/SharpCutCounterexamples.lean) uses a maximal sparse sequence and the same lower-bound mechanism. The explicit singleton calculation above is separate. At s = 5/2 the union outputs s′ = 3/4. The [independently reviewed second family](verification/sharp/ARGUMENT.md) has s = 13/2, s′ = 11/4 and refutes both rates even if both slacks must exceed two. The second family is mathematical only.

These two failures concern statements. The sum-of-ratios error, the claim of expansion after rescaling, and the directed-copy and fractional-demand steps need proof corrections independently of the exponent. The [separate reviewed repair of Lemma 4.2](verification/sharp/LEMMA42.md) even gives 6α in place of 8α on the stated domain. It is not a Lean theorem here.

## Verification

Private proof commit 127f4cbd344c41818108ce5b6c9326abb3de08a2 extends f31c0c992e8d03102d943618b52d1e7431dddecf. All 48 previous module hashes match. Those modules had passed individual kernel replay and the root had passed fresh replay at the previous proof checkpoint. This increment added one module and one import. Lean 4.34.0 built the new root, mk_all passed, leanchecker replayed the new module and the recursive allowed-axiom audit passed all 649 declarations. No second fresh replay of the unchanged dependency tree was performed. See the [audit log](verification/rounded/audit.log), [review](verification/rounded/REVIEW.md) and [incremental replay commands](verification/rounded/replay.sh). Earlier audit records and manifests are historical and refer to their own checkpoints.
