import Growth
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow

noncomputable section
set_option autoImplicit false
namespace BBW.Grid

theorem absorb {β : ℝ} (hb : 1 < β) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ L : ℕ, T ≤ L → 2*(L:ℝ)*β^(L/2) ≤ β^L := by
  have hpos : 0 < β-1 := by linarith
  obtain ⟨s,hs⟩ := exists_nat_gt (14 / (β-1)^2)
  refine ⟨4*(s+1),by omega,?_⟩
  intro L hL
  let n := L/4
  have hns : s ≤ n := by unfold n; omega
  have hln : L ≤ 7*n := by unfold n; omega
  have hs' := (div_lt_iff₀ (show 0 < (β-1)^2 by positivity)).mp
    (hs.trans_le (show (s : ℝ) ≤ n by exact_mod_cast hns))
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hs'.le hn
  have h2 : (L:ℝ) ≤ 7*n := by exact_mod_cast hln
  have h3 : 2*(L:ℝ) ≤ ((n:ℝ)*(β-1))^2 := by linarith
  have bern := one_add_mul_sub_le_pow (show -1 ≤ β by linarith) n
  have h4 : ((n:ℝ)*(β-1))^2 ≤ (β^n)^2 :=
    pow_le_pow_left₀ (mul_nonneg hn hpos.le) (by linarith) 2
  rw [← pow_mul] at h4
  have h5 : 2*(L:ℝ) ≤ β^(L-L/2) :=
    (h3.trans h4).trans (pow_le_pow_right₀ hb.le (by unfold n; omega))
  have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ β^(L/2) from
    pow_nonneg (by linarith) _)
  rwa [← pow_add,Nat.sub_add_cancel (by omega : L/2 ≤ L)] at h6

/-- Theorem 1.10, with n = (L+1)² and an explicit floor in the exponent. -/
theorem theorem110 {α β : ℝ} (hb : 1 < β) (ha : 1 < α) :
    ∃ T : ℕ, ∀ L : ℕ, T ≤ L →
      Fintype.card (V L) = (L+1)^2 ∧ Acyclic (@E L) ∧ Positive (@E L) (g α) ∧
      (L+1 ≤ 3*(L/2)) ∧
      ∀ h : Weight (V L), Positive E h → TwoSided E (g α) h β α →
        ∃ r, Aspect E h r ∧ β^(L/2) ≤ r := by
  obtain ⟨T,hT,ht⟩ := absorb hb
  refine ⟨T,?_⟩
  intro L hL
  refine ⟨by simp [V,Ix,pow_two],dag,positive ha,by omega,?_⟩
  intro h hp pres
  obtain ⟨r,ar,bd⟩ := finite_grid ha hb (by omega) hp pres
  have pos : 0 < L := by omega
  exact ⟨r,ar,le_of_mul_le_mul_left ((ht L hL).trans bd) (by positivity)⟩

end BBW.Grid
