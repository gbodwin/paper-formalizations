import Directed.Tangent
noncomputable section
namespace Directed.Adaptive
open Finset
variable {X : Type} [DecidableEq X] {P : Finset X} {f : X → ℝ}

def avg (P : Finset X) (f : X → ℝ) := (∑ j ∈ P, f j)/(P.card:ℝ)

omit [DecidableEq X] in
theorem avg_mul (P : Finset X) (f : X → ℝ) : (P.card:ℝ)*avg P f = ∑ j ∈ P, f j := by
  by_cases h : P = ∅
  · simp [h]
  exact mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr h)).ne')

omit [DecidableEq X] in
theorem avg_nn (h : ∀ j ∈ P, 0 ≤ f j) : 0 ≤ avg P f := div_nonneg (sum_nonneg h) (by positivity)

theorem maclaurin_step {k : ℕ} (h : ∀ j ∈ P, 0 ≤ f j) (hk : k+1 ≤ P.card) :
    (∑ j ∈ P, f j*(avg (P.erase j) f)^k) ≤ P.card * (avg P f)^(k+1) := by
  by_cases z : k = 0
  · simp [z,avg_mul]
  let n := (P.card:ℝ)-1
  have hkn : (k:ℝ) ≤ n := le_sub_iff_add_le.mpr (by exact_mod_cast hk)
  have hn : 0 < n := lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)) hkn
  let r := avg P f
  let a := (k:ℝ)/n
  calc
    _ ≤ ∑ j ∈ P, (f j-a*(f j-r))*r^k := by
      apply sum_le_sum
      intro j hj
      refine tangent (avg_nn h) (avg_nn (fun i hi => h _ (erase_subset _ _ hi))) (h _ hj) hn hkn ?_
      have e : ((P.erase j).card:ℝ) = n := by rw [card_erase_of_mem hj,Nat.cast_sub (card_pos.mpr ⟨_,hj⟩),Nat.cast_one]
      have eq := avg_mul (P.erase j) f
      rw [e] at eq
      have t := sum_erase_add _ f hj
      rw [← eq,← avg_mul P f] at t
      unfold r n at *
      linarith only [t]
    _ = _ := by
      rw [← sum_mul,sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
      rw [← avg_mul P f]
      unfold r
      ring
end Directed.Adaptive
