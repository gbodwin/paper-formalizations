import OnlineReachabilityPreservers.PineCharge

/-! A fractional cover yields an independent set for every choice of individual probabilities. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Pine
open Finset
noncomputable section
variable {V J : Type} [DecidableEq V] [Fintype J]
variable {U S : Finset V} {F : Finset (Finset V)} {t : J → Finset V}
variable {w : J → ℝ} {x : V → ℝ}


theorem vertex (inside : ∀ j, t j ⊆ U) (fixed : ∀ v ∈ U, x v = 0 ∨ x v = 1) :
    ∃ S ⊆ U, gain U t w x = (S.card:ℝ) - bill t w S := by
  classical
  let S := U.filter fun v => x v = 1
  have count : ∑ v ∈ U, x v = (S.card:ℝ) := by
    calc
      _ = ∑ v ∈ U, if x v = 1 then (1:ℝ) else 0 := by
        refine sum_congr rfl fun v h => ?_
        rcases fixed v h with eq|eq <;> simp [eq]
      _ = _ := by rw [← sum_filter];simp [S]
  refine ⟨S,filter_subset ..,?_⟩
  rw [gain,count,bill]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases sub : t j ⊆ S
  · rw [ite_eq_left sub,prod_eq_one (fun v hv => (mem_filter.mp (sub hv)).2),mul_one]
  obtain ⟨v,on,off⟩ := not_subset.mp sub
  have zero := (fixed v (inside j on)).resolve_right (fun eq =>
    off (mem_filter.mpr ⟨inside j on,eq⟩))
  rw [ite_eq_right sub,prod_eq_zero on zero,mul_zero]

theorem extract (inside : ∀ j, t j ⊆ U) (box : ∀ v ∈ U, 0 ≤ x v ∧ x v ≤ 1)
    (pos : ∀ j, 0 ≤ w j) (cover : Covers F t w) :
    ∃ S ⊆ U, gain U t w x ≤ S.card ∧ ∀ e ∈ F, ¬ e ⊆ S := by
  obtain ⟨y,fixed,le⟩ := round t w U Subset.rfl box (fun _ on off => (off on).elim)
  obtain ⟨T,sub,eq⟩ := vertex (w := w) inside fixed
  obtain ⟨S,h,good,free⟩ := pay pos cover T
  exact ⟨S,h.trans sub,(le.trans_eq eq).trans good,free⟩

end
end OnlineReachabilityPreservers.Pine
