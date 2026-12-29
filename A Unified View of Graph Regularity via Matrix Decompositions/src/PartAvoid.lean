import PartLoops
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Gate.Intro
variable {ι α : Type} [Fintype ι]
theorem avoid (U : α → Submodule ℝ (Vec ι)) (h : ∀ a, U a ≠ ⊤)
    (F : Finset α) : ∃ x, ∀ a ∈ F, x ∉ U a := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a F _ ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases u : x ∈ U a
    · obtain ⟨y,hy⟩ : ∃ y, y ∉ U a := by
        by_contra! k
        exact h a (eq_top_iff.mpr fun z _ => k z)
      let bad (b : α) : Set ℝ := {t | x + t • y ∈ U b}
      have v (b) (hb : b ∈ F) : (bad b).Finite := by
        apply Set.Subsingleton.finite
        intro t ht r hr
        by_contra ne
        have m := (U b).sub_mem ht hr
        rw [add_sub_add_left_eq_sub,← sub_smul] at m
        have k := (U b).smul_mem (t-r)⁻¹ m
        rw [inv_smul_smul₀ (sub_ne_zero.mpr ne)] at k
        exact hx b hb (by simpa using (U b).sub_mem ht ((U b).smul_mem t k))
      obtain ⟨t,ht⟩ := ((F.finite_toSet.biUnion v).insert (0:ℝ)).exists_notMem
      simp only [Set.mem_insert_iff,Set.mem_iUnion,mem_coe,not_or,not_exists] at ht
      refine ⟨x + t • y,?_⟩
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · intro e
        have k := (U b).smul_mem t⁻¹ ((U b).sub_mem e u)
        rw [add_sub_cancel_left,inv_smul_smul₀ ht.1] at k
        exact hy k
      · exact ht.2 b hb
    · exact ⟨x,fun b hb => (mem_insert.mp hb).elim (fun e => e.symm ▸ u) (hx b)⟩
end GraphRegularity.Gate.Intro
