import OnlineReachabilityPreservers.PineAllSizes

/-! Repeated coverage of one incidence by subsets with arbitrary overlap. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Pine
open Finset
noncomputable section
variable {V J : Type} [DecidableEq V] [Fintype J]
variable {U S : Finset V} {F : Finset (Finset V)} {t : J → Finset V}
variable {w : J → ℝ} {x : V → ℝ}


def Repeated (F T : Finset (Finset V)) (h j : ℕ) :=
  (∀ s ∈ T, j ≤ s.card) ∧ ∀ e ∈ F, ∃ v ∈ e, h ≤ (T.filter fun s => s ⊆ e ∧ v ∈ s).card

theorem count {T : Finset (Finset V)} {M h j : ℕ} (pos : 0 < h)
    (hit : Repeated F T h j) (size : 360*(T.card:ℝ)*(2/3:ℝ)^j ≤ 17*M*h) :
    Test F M := by
  have ph : 0 < (h:ℝ) := by exact_mod_cast pos
  refine ⟨T,fun _ => 1/(h:ℝ),2/3,by norm_num,by norm_num,fun _ _ => by positivity,?_,?_⟩
  · intro e m
    obtain ⟨v,on,le⟩ := hit.2 e m
    refine ⟨v,on,?_⟩
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,one_le_div ph]
    exact_mod_cast le
  have top : ∑ s ∈ T, 1/(h:ℝ)*(2/3:ℝ)^s.card ≤ T.card*((2/3:ℝ)^j/h) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun s m => ?_
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (hit.1 _ m)) ph.le
  rw [← mul_div_assoc] at top
  have le := (le_div_iff₀ ph).mp top
  apply le_of_mul_le_mul_right _ ph
  linarith only [le,size]

theorem nine {T : Finset (Finset V)} {M : ℕ}
    (hit : Repeated F T 3 9) (size : T.card ≤ 5*M) : Test F M := by
  have le : (T.card:ℝ) ≤ 5*(M:ℝ) := by exact_mod_cast size
  apply count (by decide : 0 < 3) hit
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) M]

theorem thirteen {T : Finset (Finset V)} {M : ℕ}
    (hit : Repeated F T 3 13) (size : T.card ≤ 27*M) : Test F M := by
  have le : (T.card:ℝ) ≤ 27*(M:ℝ) := by exact_mod_cast size
  apply count (by decide : 0 < 3) hit
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) M]

end
end OnlineReachabilityPreservers.Pine
