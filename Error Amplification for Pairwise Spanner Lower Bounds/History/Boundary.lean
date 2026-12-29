import History.Pair
open SimpleGraph Finset Amplification Amplification.Product
open scoped Classical
namespace History
noncomputable section
variable {m u k : ℕ}

variable {V : Type} [Fintype V]

/-- At k=1 a one-layer complete bipartite graph, including unbalanced
alphabet choices, has no asymptotic subset advantage over the clique. -/
theorem one (G : SimpleGraph V) (color : V → Fin 2)
    (full : ∀ x y, G.Adj x y ↔ color x ≠ color y) (S : Finset V) :
    ∃ H, Spans G H (S ×ˢ S) 1 ∧ H.edgeFinset.card ≤ 3*S.card^2 := by
  have short (x y : V) : G.dist x y ≤ 2 := by
    by_cases reach : G.Reachable x y
    · by_cases a : G.Adj x y
      · rw [dist_eq_one_iff_adj.mpr a]; exact Nat.le_succ _
      by_cases h : x = y
      · simp [h]
      obtain ⟨z,e,_⟩ := descent reach h
      have eq : color x = color y := by simpa [full] using a
      have e' := (full z y).mpr (eq ▸ (full x z).mp e |>.symm)
      exact dist_le (SimpleGraph.Walk.cons e e'.toWalk)
    · simp [SimpleGraph.dist,edist_eq_top_of_not_reachable reach]
  choose F hF using fun q : V × V => route_exists G q.1 q.2
  let P := S ×ˢ S
  have ha : Uses G (P.biUnion F) := by
    intro a h
    obtain ⟨q,_,e⟩ := mem_biUnion.mp h
    exact (hF q).valid _ e
  obtain ⟨H,h,u,b⟩ := realize ha
  refine ⟨H,⟨h,?_⟩,b.trans ?_⟩
  · intro q hq
    exact ((hF q).exactPath H fun a he => u a (mem_biUnion.mpr ⟨q,hq,he⟩)).trans le_self_add
  · have lim (q : V × V) : (F q).card ≤ 3 := by
      have h : (F q).card ≤ (range 3).card := card_le_card_of_injOn
        (fun a => G.dist a.1 q.2)
        (fun a he => mem_range.mpr (Nat.lt_succ_of_le (((hF q).rank a he).trans (short _ _))))
        (hF q).unique
      simpa only [card_range] using h
    exact (card_biUnion_le_card_mul P F 3 (fun q _ => lim q)).trans_eq
      (by rw [show P.card = S.card^2 by simp [P,sq],mul_comm])

/-- CE §3 with T=t^(d+1), box side L*T. D is the direction scale.
At its actual frame size the edge scale is bounded by the clique term. -/
theorem frame_vs_clique (d L t k : ℕ) (hd : 2 ≤ d) (ht : 0 < t) :
    let F := L^(d-1) * t^(d*(d+1))
    let D := t^(d*(d-1))
    L * D * F^k ≤ F^k * F := by
  intro F D
  have h : L * D ≤ F := Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
    (Nat.pow_le_pow_right ht (Nat.mul_le_mul_left _ (by omega)))
  rw [mul_comm (F^k)]
  exact Nat.mul_le_mul_right _ h
end
end History
