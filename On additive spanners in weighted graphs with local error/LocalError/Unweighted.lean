import LocalError.TwoCompletion

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} {H : Finset (Sym2 V)}
 {P : Finset (V × V)}

omit [DecidableEq V] [Fintype V] in
theorem unit_cost (hw : ∀ e ∈ N.G.edgeSet, N.w e = 1) {s t : V} (p : N.G.Walk s t) :
    N.cost p = p.length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [cost_cons,hw _ (N.G.mem_edgeSet.mpr a),ih,Walk.length_cons,Nat.cast_succ,add_comm]

omit [Fintype V] in
theorem roundError (hw : ∀ e ∈ N.G.edgeSet, N.w e = 1) (k : ℕ)
    (h : N.Spans P H (k + (1:ℝ)/2)) : N.Additive P H k := by
  refine ⟨h.1,?_⟩
  intro z hz p hp
  obtain ⟨q,hq,hc⟩ := h.2 _ hz p hp
  have hw1 : N.peak p ≤ 1 := by
    unfold peak
    rw [fold_max_le]
    refine ⟨zero_le_one,fun e he => ?_⟩
    exact (hw _ (p.edges_subset_edgeSet (List.mem_toFinset.mp he))).le
  refine ⟨q,hq,?_⟩
  rw [unit_cost hw,unit_cost hw] at hc ⊢
  have ht : (q.length : ℝ) < (p.length : ℝ) + k + 1 := by
    linarith [mul_le_mul_of_nonneg_left hw1 (show 0 ≤ (k:ℝ)+1/2 by positivity)]
  have ht' : q.length < p.length + k + 1 := by exact_mod_cast ht
  exact_mod_cast (show q.length ≤ p.length+k by omega)

theorem unweighted (hw : ∀ e ∈ N.G.edgeSet, N.w e = 1) (P : Finset (V × V)) :
    (∃ H, N.Additive P H 2 ∧ H.card^3 ≤ 2454^3*(Fintype.card V)^3*P.card) ∧
    (∃ H, N.Additive P H 6 ∧ H.card^4 ≤ 2454^4*(Fintype.card V)^4*P.card) := by
  have hc : ⌈(8:ℝ)/(1/2)⌉₊ = 16 := by norm_num
  obtain ⟨H,hH,hh⟩ := N.theorem11 P (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨K,hK,hk⟩ := N.theorem12 P (by norm_num : (0:ℝ) < 1/2)
  rw [hc] at hh hk
  exact ⟨⟨H,by simpa using roundError hw 2 (P := P) (H := H) (by simpa using hH),hh⟩,
    ⟨K,by simpa using roundError hw 6 (P := P) (H := K) (by simpa using hK),hk⟩⟩

end LocalError.Network
