# Two local changes to the witness statements

The line references are to arXiv 2604.03412v3. Both examples below use the stated Algorithm 2 on strongly connected directed graphs. They concern the literal proof statements. Both events have positive probability independently of how optimal ties are resolved. The asymptotic guarantees for the main theorems and for Lemma 9 stay unchanged.

## Lemma 18, L813–830 and L1294

Part 2 requires a vertex subsequence of an s-to-t path in G minus X. Part 3 requires at least the current mass times a positive inverse-subpolynomial factor in paths. Interpreting deletion as ordinary vertex deletion, including the two demand endpoints, makes these requirements incompatible.

Take the forward directed cycle of n=L+2 vertices for arbitrarily large integer L. The n far demands are exactly (s,s−1) modulo n. The unique simple path for each has L internal vertices. Initially the mass is n²/L. The candidate minimum has mass n since every demand needs unit mass and can use 1/L on its interior. Thus the first gate does not switch. Draw any demand and a level strictly between zero and 1/L. Exactly its source s and the next vertex s+1 are selected. Brackets denote selected vertices.

    [s] → [s+1] → s+2 → ··· → s−1
     ↑                          │
     └──────────────────────────┘

Every remaining demand except (s+1,s) has a selected interior vertex. For that exceptional demand, **both endpoints are selected and its entire interior survives**. Current mass at the second gate is (n−1)(n−2)/L=n−1. The new minimum active mass is 1, forcing a switch. All optima assign zero active weight to each of the other n−2 demands. Choose any one of those. Its active weights are zero and inactive weights are one, so the distance labels are integers. Almost surely no new active vertex is selected. At the third gate both masses equal 1. The remaining n−2 demands have no literal route in G minus X. Part 2 would force zero paths, contradicting Part 3. The probability of the illustrated class of prefixes is (1/L)(n−2)/(n−1)=1/(n−1).

**Approved statement.** Use G ∖ (X ∖ {s,t}) for the underlying demand path and keep every witness vertex outside X. For a demand (s,t) in these two passages, require a path with interior in U=V minus X. Equivalently use the induced graph on U ∪ {s,t}. Keep the selected subsequence inside the interior. All subsequent shortcut endpoints and spine vertices are still active. The original internal-cut requirement at L289–295 already forces us to keep considering a demand whose endpoint was selected. Under that convention this edit clarifies the intended meaning. Relative to ordinary induced deletion it changes the literal auxiliary assertion. The example rules out describing ordinary deletion as equivalent. The repricing step now covers every route that has no selected interior vertex.

## Lemma 17, L778–785 and Lemma 19, L851–859

Lemma 17 asks in every round for a reachable pair in G minus X attaining a lower bound proportional to current mass. Here both nodes really must be active. A zero right side does not create an active pair in an empty graph. The following construction also avoids relying on a draw exactly at an endpoint of an interval.

Take a directed cycle through two blocks of 2L vertices each, and two additional vertices x,y. The only extra arcs are the two displayed detours, one to each vertex of the corresponding block.

    A₁ → ··· → A₂L → B₁ → ··· → B₂L ──┐
    ↑          │                │     │
    └──────────┼────────────────┼─────┘
               ↓                ↓
               x → every Aᵢ     y → every Bᵢ

Write n=4L+2 and p for the number of initial far demands. For L≥10 and log₂ n≥200, both first gates on the history below are nonswitch gates. Indeed all forward A-pairs (Aᵢ,Aⱼ) with j−i≥L+1 are far. Their unique simple forward paths stay in A. While A is untouched, each such demand still requires at least one unit of active mass. Neither of the chosen demands is in this family. Its size is R=L(L−1)/2. The total current mass is at most n³/L, and n³/(LR) ≤ 2·4.2³/0.9 <165.

1. Draw (y,Aⱼ), with L+1≤j≤2L, and a level in (0,1/L). Exactly y and the B block are selected.
2. Draw (x,Bₖ), with L+1≤k≤2L, and a level in (0,1/L). Exactly x and the A block are newly selected.

Both demand types are far. Reaching Aⱼ from y requires B₂L and the preceding j−1 vertices of A, with the symmetric requirement for Bₖ. At the next gate p−2 demands remain, U is empty and both masses are zero. There is no reachable active pair. The displayed prefix class has probability (L/p)(1/L)(L/(p−1))(1/L)=1/[p(p−1)], of order n⁻⁴.

**Approved statement.** Require a reachable active gain witness only at strictly positive current mass. Account for zero mass separately even if U is nonempty. Invoke the base-path selection of Lemma 19 only on a nonempty path family. Positive mass forces that condition by Lemma 18. Algorithm 2 can keep removing demands when U is empty, with no additional cut cost. No change to its stopping rule is necessary.

## Formal scope and impact

Accepted.lean proves restored, endpoints, lemma18 and lemma17 in Directed.Accepted. Records retains the ordered sublist of one simple route through Origin. Its interior lies in U, so the same route lies in G ∖ (X ∖ {s,t}). The endpoint lemma alone is a reachability equivalence. It is the Records clause that keeps the provenance of the entire subsequence. Only the route for its own demand can use the restored endpoints. Neither the witness vertices nor the reachable pair in Lemma 17 get that exception.

When M=0, nonnegativity forces each active weight to vanish. A strict switch is impossible. The half-open hit set is empty. In zero_epoch every finite-law branch can finish all remaining draws with the active set unchanged, hence expected additional cost zero. In zero_prefix the expected additional charge for a stopped prefix is at most zero. With closed intervals a hit can only occur at equality with a distance level (no_hit). At each fixed history this is a finite null set for a fresh continuous uniform level, hence the same conclusion almost surely over finitely many draws. This last measure argument is ordinary mathematics. It does not exclude exceptional closed-endpoint histories. The finite tape exhaustion fallback is a separate algorithmic safeguard and is not part of this suffix law.


Outer.Interior proves the endpoint-restoration equivalence, the distinction when either endpoint is selected, and the active, nonendpoint provenance of each retained set. Its nonempty_paths theorem derives nonemptiness of the combined labelled family with the predecessor's exact length and mass bounds. The all_mass theorem includes the nonswitch hypothesis, the same gain estimate and the empty-state alternative. The two graph families above are independent mathematical proofs with finite computational checks. The complete random histories for these families are not themselves Lean theorems.

The positive-mass restriction is a local correction to the unconditional existence statement. Requiring a nonempty collection when sampling a base path is an implied condition in its actual use. Thinning to a fixed number of points with a spare point and using the last-quarter spine are choices of proof, without any claim that every printed greedy sequence works. L1288–1289 explicitly places the construction in the analysis. None of these edits weakens the original internal cut requirement, modifies the randomized rounding law, or revives the false entry-mass duration argument. The approved current-mass estimate and the direct drift proof of Lemma 9 remain in force.
