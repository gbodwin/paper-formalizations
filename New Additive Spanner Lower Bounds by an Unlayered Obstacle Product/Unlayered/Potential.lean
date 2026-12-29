import Unlayered.UnitLength
namespace Unlayered.Round.Setup
open Unlayered.Pairwise Grid Inner
noncomputable section
variable {P : Param} (R : Setup P)

theorem slack : 16 ≤ R.d := by
  have h : P.c^102 ≤ P.t := (Nat.self_le_factorial _).trans
    (Nat.le_of_dvd P.pos P.multiple)
  rw [R.eqn] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 17) P.cp)
  exact (Nat.mul_le_mul_left _ P.large).trans
    ((Nat.pow_le_pow_right P.cp (by decide : 18 ≤ 102)).trans h)

theorem height : 8*(P.h : ℤ) ≤ (P.r : ℤ)*R.d := by
  have hc : 16 ≤ (P.c : ℤ) := by exact_mod_cast P.large
  have hh : 8*(P.h : ℤ) ≤ 48*(P.c : ℤ)^2*P.L := by
    unfold Param.h;push_cast
    linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ (P.L : ℤ) by have := P.lp;omega) (sq_nonneg (P.c : ℤ))]
  have h : 48*1073741824*(P.c : ℤ)^22 ≤ P.r := by
    have hl : 48*1073741824 ≤ (P.c : ℤ)^10 :=
      (by decide : 48*1073741824 ≤ (16 : ℤ)^10).trans (pow_le_pow_left₀ (by decide) hc 10)
    rw [Param.r,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (P.c : ℤ)^22)).trans
      (by rw [← pow_add];exact pow_le_pow_right₀ (by omega) (by decide))
  rw [R.L_eq] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right h (Int.natCast_nonneg R.d)]

abbrev Place (P : Param) := Cell P.w P.h
def potential (a : P.Idx) (s : Place P) :=
  Φ P.r P.c (P.tag a) (x s) (y s)

theorem pot_bounds (a : P.Idx) (s : Place P) (hs : Start P.r s) :
    0 ≤ potential a s ∧ 2*potential a s ≤ R.d := by
  let i := P.tag a
  have hi : 1 ≤ i := (P.valid a).1
  have hr : 2*(P.c : ℤ) ≤ P.r := by linarith [radius_inner (P := P),sq_nonneg (P.c : ℤ)]
  have hp : 0 < (Inner.scale P.r P.c i : ℝ) := by
    exact_mod_cast scale_pos radius_inner (P.valid a)
  have hx : 0 ≤ x s := by unfold x;omega
  have hy : 0 ≤ y s := by unfold y;omega
  have h₁ : 0 ≤ score i (x s) (y s) := by unfold score;positivity
  have h₂ : 2*score i (x s) (y s) ≤ (R.d : ℤ)*Inner.scale P.r P.c i := by
    have hd : (16 : ℤ) ≤ R.d := by exact_mod_cast R.slack
    have hu := (X_bounds (P.valid a) hr).1
    change (P.r : ℤ) ≤ 2*X P.r P.c i at hu
    have hh := R.height
    have h₃ := mul_le_mul_of_nonneg_left hs.1 (by omega : 0 ≤ i)
    have h₄ := mul_le_mul_of_nonneg_left hu (show 0 ≤ (R.d : ℤ)*i by positivity)
    have h₅ := mul_le_mul_of_nonneg_right hd (show 0 ≤ (P.r : ℤ)*i by positivity)
    have h₆ := mul_le_mul_of_nonneg_right hi (show 0 ≤ (P.r : ℤ)*R.d by positivity)
    unfold score Inner.scale
    linarith only [h₃,h₄,h₅,h₆,hh,hs.2,Int.natCast_nonneg P.h]
  change 0 ≤ (score i (x s) (y s) : ℝ)/Inner.scale P.r P.c i ∧
    2*((score i (x s) (y s) : ℝ)/Inner.scale P.r P.c i) ≤ R.d
  rw [← mul_div_assoc,div_le_iff₀ hp]
  exact ⟨div_nonneg (by exact_mod_cast h₁) hp.le,by exact_mod_cast h₂⟩

theorem proposition9 (a : P.Idx) {s t : Place P} (hs : Start P.r s) (ht : Start P.r t)
    {Δ : ℝ} (hd : (R.d : ℝ) ≤ Δ) :
    Δ/2 ≤ Δ - (potential a t - potential a s) ∧
    Δ - (potential a t - potential a s) ≤ 3*Δ/2 := by
  obtain ⟨hl,hu⟩ := R.pot_bounds a s hs
  obtain ⟨hl',hu'⟩ := R.pot_bounds a t ht
  constructor <;> linarith
end
end Unlayered.Round.Setup
