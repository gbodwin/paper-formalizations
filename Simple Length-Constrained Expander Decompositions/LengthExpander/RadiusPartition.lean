import LengthExpander.RealParameterArboricity

/-! Separate standalone result for consideration concerning Theorem 1.3.
This applies to arbitrary parallel-greedy graphs, without bipartiteness. -/
namespace LengthExpander
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

noncomputable def radiusBudget (n r : ℕ) : ℕ :=
  ⌈8 * (r:ℝ) * (n:ℝ)^((r:ℝ)⁻¹)⌉₊

theorem radius_partition {index : Sym2 V → ℕ} {s r : ℕ}
    (H : IsParallelGreedy G index s) (hr : 0 < r) (hrs : 2*r ≤ s+1) :
    ∃ P : Fin (radiusBudget (Fintype.card V) r) → SimpleGraph V,
      (∀ i, (P i).IsAcyclic) ∧ (∀ i, P i ≤ G) ∧
      (∀ u v, G.Adj u v → ∃! i, (P i).Adj u v) := by
  classical
  let K := radiusBudget (Fintype.card V) r
  have low : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ K := by
    intro S hS
    letI : Nonempty S := hS.to_subtype
    have Hi := parallelGreedy_comap H (Subtype.val : S → V) Subtype.val_injective
    have he := uniform_edge_bound Hi hr hrs
    have hn : (0:ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
    have hc : (Fintype.card S:ℝ) ≤ Fintype.card V := by
      exact_mod_cast Fintype.card_le_of_injective (Subtype.val : S → V) Subtype.val_injective
    have hp := Real.rpow_le_rpow hn.le hc (by positivity : (0:ℝ) ≤ (r:ℝ)⁻¹)
    have hd : 2 * (((G.induce (S:Set V)).edgeFinset.card):ℝ) / Fintype.card S ≤
        8*(r:ℝ)*(Fintype.card V:ℝ)^((r:ℝ)⁻¹) := by
      apply (div_le_iff₀ hn).mpr
      have hm := mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 8*(r:ℝ)*Fintype.card S)
      change ((G.induce (S:Set V)).edgeFinset.card:ℝ) ≤ _ at he
      linarith
    obtain ⟨v,hv⟩ := exists_degree_le_real (G.induce (S:Set V)) _ hd
    refine ⟨v,v.property,?_⟩
    rw [← degree_induce_eq_filter S v]
    unfold K radiusBudget
    exact_mod_cast hv.trans (Nat.le_ceil _)
  obtain ⟨L,hnd,hL,horder⟩ := exists_sparse_order G K low univ
  obtain ⟨F,ha,hle,hcover⟩ := forest_cover_of_sparse_order G _ horder hnd
  have hG : graphOn G L.toFinset = G := by
    rw [hL]
    ext u v
    simp [graphOn]
  rw [hG] at hle hcover
  exact partition_of_forest_cover F ha hle hcover

/-- The unweighted hop threshold floors exactly. The best available
counting radius is floor((s+1)/2), including for noninteger real s. -/
theorem real_radius_partition {index : Sym2 V → ℕ} {s : ℝ}
    (H : IsRealParallelGreedy G index s) (hs : 2 ≤ s) :
    ∃ P : Fin (radiusBudget (Fintype.card V) ⌊(s+1)/2⌋₊) → SimpleGraph V,
      (∀ i, (P i).IsAcyclic) ∧ (∀ i, P i ≤ G) ∧
      (∀ u v, G.Adj u v → ∃! i, (P i).Adj u v) := by
  have hk := (real_parallelGreedy_iff_floor (by linarith : 0 ≤ s)).mp H
  apply radius_partition hk
  · exact Nat.le_floor (by norm_num; linarith)
  · have hx := Nat.floor_le (by linarith : 0 ≤ (s+1)/2)
    have hy := Nat.lt_floor_add_one s
    have hz : (2:ℝ) * (⌊(s+1)/2⌋₊:ℝ) < (⌊s⌋₊:ℝ) + 2 := by linarith
    have zz : 2 * ⌊(s+1)/2⌋₊ < ⌊s⌋₊ + 2 := by exact_mod_cast hz
    omega

end LengthExpander
