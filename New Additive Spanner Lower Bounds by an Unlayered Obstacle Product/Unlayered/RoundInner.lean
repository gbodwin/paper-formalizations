import Unlayered.RoundGrid
namespace Unlayered.Round.Setup
open Unlayered.Pairwise Grid InnerGrid Inner Base
noncomputable section
variable {P : Param} (R : Setup P)

theorem huge : 4294967296*(P.c : ℤ)^22 ≤ P.r := by
  have hc : 16 ≤ (P.c : ℤ) := by exact_mod_cast P.large
  have ha : 4294967296 ≤ (P.c : ℤ)^8 := by
    exact pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 16) hc 8
  rw [Param.r,Nat.cast_pow]
  calc
    _ ≤ (P.c : ℤ)^8 * (P.c : ℤ)^22 := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by omega) (by decide)

theorem L_eq : (P.L : ℤ) = 1073741824*(P.c : ℤ)^20 * R.d := by
  exact_mod_cast R.L

theorem tolerance : R.d ≤ P.t := by
  rw [R.eqn]
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos P.cp)

theorem small : 2*(R.d : ℝ) ≤ P.m :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr R.tolerance) (by norm_num)).trans P.t_small

theorem amount (a : P.Idx) :
    (P.L : ℝ) ≤ len P.hi a ∧ (len P.hi a : ℝ) ≤ (P.L : ℝ)+R.d := by
  have hd := P.displacement a
  obtain ⟨hx,hx',_⟩ := P.hi.shape _ a.2.property
  have hp : 0 < a.2.val.1 := by have := P.rp; omega
  have h₁ : (P.L : ℤ) ≤ len P.hi a := Int.le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left hx' (Int.natCast_nonneg P.L)).trans hd.ge) hp
  have h₂ : (len P.hi a : ℤ) ≤ (P.L : ℤ) + R.d := by
    have hm : a.2.val ∈ (W P.c : Set Vec) := a.2.property
    rw [exact_set] at hm
    obtain ⟨i,hi,he⟩ := hm
    have hxi : (P.r : ℤ) - P.c ≤ a.2.val.1 := by
      rw [he,Param.r,Nat.cast_pow]; simp only [X]; have := hi.1; omega
    have hpow : (P.c : ℤ)^21 ≤ (P.c : ℤ)^22 :=
      pow_le_pow_right₀ (by have := P.cp; omega) (by decide)
    have h₃ : (P.L : ℤ)*P.c ≤ R.d*a.2.val.1 := by
      have hhh : 1073741824*(P.c : ℤ)^21 ≤ a.2.val.1 := by linarith [(huge (P := P))]
      rw [R.L_eq]
      linarith only [mul_le_mul_of_nonneg_left hhh (Int.natCast_nonneg R.d)]
    apply Int.le_of_mul_le_mul_right _ hp
    linarith only [hd,h₃,mul_le_mul_of_nonneg_left hxi (Int.natCast_nonneg P.L)]
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem cost_bounds (a b : P.Idx) :
    (P.L : ℝ)-R.d ≤ P.cost a b ∧ P.cost a b ≤ (P.L : ℝ)+R.d := by
  have ha := R.amount b
  have hs := ((P.innerF a).strict b.2.property).2.1
  have hsize : (P.L : ℤ) * ((P.innerF a).form a.2.val - (P.innerF a).form b.2.val)
      ≤ (R.d : ℤ) * (P.innerF a).form a.2.val := by
    apply (mul_le_mul_of_nonneg_left (P.drop_bound a b) (Int.natCast_nonneg P.L)).trans
    have hh : 1073741824*(P.c : ℤ)^22 ≤ (P.innerF a).form a.2.val := by
      linarith [(huge (P := P)),P.denom a,Int.natCast_nonneg P.r]
    rw [R.L_eq]
    linarith only [mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg R.d)]
  have hreal : (P.L : ℝ)*(((P.innerF a).form a.2.val : ℝ) - (P.innerF a).form b.2.val)
      ≤ (R.d : ℝ)*(P.innerF a).form a.2.val := by exact_mod_cast hsize
  have hl : (P.L : ℝ)-R.d ≤ (P.L : ℝ) * (P.innerF a).score b.2.val := by
    unfold Functional.score
    rw [← mul_div_assoc, le_div_iff₀ (P.innerF a).pos]
    linarith only [hreal]
  have hlt : (R.d : ℝ) ≤ P.L := by
    have h₁ : R.d ≤ P.m := R.tolerance.trans
      (Nat.le_mul_of_pos_left _ (by have := P.cp; positivity))
    exact_mod_cast h₁.trans (Nat.le_mul_of_pos_left _ P.cp)
  have hn : 0 ≤ (P.innerF a).score b.2.val := by
    have hL : 0 < (P.L : ℝ) := by exact_mod_cast P.lp
    exact nonneg_of_mul_nonneg_right (by linarith only [hlt,hl] :
      0 ≤ (P.L : ℝ) * (P.innerF a).score b.2.val) hL
  exact ⟨hl.trans (mul_le_mul_of_nonneg_right ha.1 hn),
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hs).trans ha.2⟩
end
end Unlayered.Round.Setup
