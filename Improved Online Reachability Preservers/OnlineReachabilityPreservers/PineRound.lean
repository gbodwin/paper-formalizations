import OnlineReachabilityPreservers.PineAffine

/-! Round an arbitrary fractional assignment with no decrease of the potential. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Pine
open Finset
noncomputable section
variable {V J : Type} [DecidableEq V] [Fintype J]
variable {U S : Finset V} {F : Finset (Finset V)} {t : J → Finset V}
variable {w : J → ℝ} {x : V → ℝ}


theorem round (t : J → Finset V) (w : J → ℝ) (T : Finset V)
    (inside : T ⊆ U) (box : ∀ v ∈ U, 0 ≤ x v ∧ x v ≤ 1)
    (fixed : ∀ v ∈ U, v ∉ T → x v = 0 ∨ x v = 1) :
    ∃ y : V → ℝ, (∀ v ∈ U, y v = 0 ∨ y v = 1) ∧ gain U t w x ≤ gain U t w y := by
  induction T using Finset.induction_on generalizing x with
  | empty => exact ⟨x,fun v h => fixed v h (notMem_empty _),le_rfl⟩
  | @insert v T _ ih =>
    have step : ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ gain U t w x ≤ gain U t w (Function.update x v b) := by
      have on : v ∈ U := inside (mem_insert_self ..)
      by_cases left : gain U t w x ≤ gain U t w (Function.update x v 0)
      · exact ⟨0,.inl rfl,left⟩
      refine ⟨1,.inr rfl,le_of_not_gt fun bad => ?_⟩
      obtain ⟨lo,hi⟩ := box v on
      have a := mul_lt_mul_of_pos_left (lt_of_not_ge left) (show 0 < 1-x v from by
        by_contra! h
        have eq : x v = 1 := by linarith
        have l := line U t w x v
        rw [eq,sub_self,zero_mul,one_mul,zero_add] at l
        exact bad.ne l.symm)
      linarith only [a,mul_le_mul_of_nonneg_left bad.le lo,line U t w x v]

    obtain ⟨b,hb,le⟩ := step
    obtain ⟨y,yes,good⟩ := ih (x := Function.update x v b) ((subset_insert ..).trans inside) (by
      intro u hu
      by_cases eq : u = v
      · subst u;rw [Function.update_self];rcases hb with rfl|rfl <;> norm_num
      rw [Function.update_of_ne eq]
      exact box u hu) (by
      intro u hu off
      by_cases eq : u = v
      · subst u;rw [Function.update_self];exact hb
      rw [Function.update_of_ne eq];exact fixed u hu (by simp [off,eq]))
    exact ⟨y,yes,le.trans good⟩

end
end OnlineReachabilityPreservers.Pine
