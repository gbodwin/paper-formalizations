import Unlayered.RoundResults
namespace Unlayered.ProofArithmetic
open Unlayered.Pairwise Round

theorem slope_repair (x y k : ℤ) (hx : 1 < x) (hy : 0 < y) (hk : 0 < k) :
    x * (k*y) = y * (k*x) ∧ k*y < y * (k*x) := by
  have h := mul_lt_mul_of_pos_right hx (mul_pos hk hy)
  constructor <;> linarith

theorem absorbs_two (P : Param) : 8 * P.c^20 ≤ 4 * P.m := by
  have h : P.c^102 ≤ P.t := (Nat.self_le_factorial _).trans (Nat.le_of_dvd P.pos P.multiple)
  unfold Param.m
  have h' := Nat.mul_le_mul_left (P.c^2) ((Nat.pow_le_pow_right P.cp (by decide : 18 ≤ 102)).trans h)
  linarith only [h', Nat.zero_le (P.c^20)]

theorem ratio_remainder (P : Param) :
    P.w*P.h % (P.c*P.β) = 2*P.β ∧ 0 < 2*P.β := by
  have h := Nat.mod_add_div (P.w*P.h) (P.c*P.β)
  rw [Setup.subdivision] at h
  exact ⟨by linarith only [h, Setup.exact_area (P := P)], Nat.mul_pos (by decide) P.bp⟩

theorem radius_large (b N : ℕ) (hb : 1 ≤ b) :
    ∃ (P : Param) (R : Setup P), P.c = 16384*b ∧ N < R.ro ∧ N < R.d := by
  obtain ⟨P,R,he,hd⟩ := parameters b hb (N+1)
  refine ⟨P,R,he,?_,hd⟩
  have hs : R.s ≤ R.T := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos P.cp))
  exact lt_of_lt_of_le hd ((Nat.pow_le_pow_left hs 2).trans (Nat.pow_le_pow_right R.tp (by decide)))

theorem infeasible_count (n : ℕ) (p : Finset (Fin n × Fin n)) :
    p.card < n^2+1 := by
  have h := Finset.card_le_univ p
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  rw [sq]; omega

theorem zero_coefficient (u v : ℤ × ℤ) (h : u ≠ v) :
    let a : Fin 2 → ℝ := fun j => if j = 0 then 1 else 0
    let f : Fin 2 → ℤ × ℤ := fun j => if j = 0 then u else v
    (∑ j, |a j|) = 1 ∧ (∑ j, a j * (f j).1) = (u.1 : ℝ) ∧
      (∑ j, a j * (f j).2) = (u.2 : ℝ) ∧ f 1 ≠ u := by
  simp [Fin.sum_univ_two,h.symm]
end Unlayered.ProofArithmetic
