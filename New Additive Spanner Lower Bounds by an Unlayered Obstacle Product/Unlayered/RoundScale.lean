import Unlayered.Projection
import Unlayered.Size

namespace Unlayered.Round
open Unlayered.Pairwise Annulus
noncomputable section

/-- Scale matching the paper's powers of c and the outer radius. -/
structure Setup (P : Param) where
  s : ℕ
  pos : 0 < s
  many : 10000 ≤ P.c
  eqn : P.t = P.c^17*s^2

namespace Setup
variable {P : Param} (R : Setup P)
def d := R.s^2
def T := 1400000000000*P.c^65*R.s
def ro := R.T^3

theorem dp : 0 < R.d := Nat.pow_pos R.pos
theorem tp : 0 < R.T := by have := R.pos;have := P.cp;unfold T;positivity
theorem rp : 0 < R.ro := Nat.pow_pos R.tp
theorem re : 2 ∣ R.ro := dvd_pow
  (show 2 ∣ R.T from dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by decide : 3 ≠ 0)

theorem wide : 16*P.c^5 ≤ R.T := by
  have he : P.c^5 ≤ P.c^65 := Nat.pow_le_pow_right P.cp (by decide)
  exact (Nat.mul_le_mul (by decide : 16 ≤ 1400000000000) he).trans
    (Nat.le_mul_of_pos_right _ R.pos)

theorem thousand : 1000 ≤ R.T := by
  have he := Nat.le_mul_of_pos_right 1400000000000 (Nat.pow_pos (n := 65) P.cp)
  exact ((show 1000 ≤ 1400000000000 by decide).trans he).trans (Nat.le_mul_of_pos_right _ R.pos)

theorem L : P.L = 1073741824 * P.c^20 * R.d := by
  unfold Param.L Param.m d
  rw [R.eqn];ring

theorem beta : P.c^104*P.L ≤ P.β ∧ 2*P.β ≤ 3*P.c^104*P.L := by
  obtain ⟨hl,hu⟩ := P.jl
  unfold Param.J at hl hu
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*P.c by have := P.cp;positivity)
    linarith only [hl]
  · apply Nat.le_of_mul_le_mul_left _ P.cp
    linarith only [hu]

theorem scale : Scale (R.T : ℝ) P.c P.β := by
  refine ⟨by exact_mod_cast R.thousand,R.many,P.bp,?_,?_⟩
  · have h : 1000000000000000*P.c^6*P.β ≤ R.T^2 := by
      have hh := Nat.mul_le_mul_left (P.c^6) (beta (P := P)).2
      unfold T
      rw [R.L,d] at hh
      linarith only [hh,Nat.zero_le (P.c^130*R.s^2)]
    exact_mod_cast h
  · have h : R.T^2 ≤ 2000000000000000*P.c^6*P.β := by
      have hh := Nat.mul_le_mul_left (P.c^6) (beta (P := P)).1
      unfold T
      rw [R.L,d] at hh
      linarith only [hh,Nat.zero_le (P.c^130*R.s^2)]
    exact_mod_cast h

def family := (lemma8 R.scale).choose

theorem exact_area : P.w*P.h = (4*P.m*P.c+2)*P.β := by
  have hr := Nat.mul_div_cancel' P.re
  have hh := Nat.mul_div_cancel' P.he
  have hw : P.w = (2*P.L+1)*(P.r/2) := by
    unfold Param.w
    linarith only [congrArg (P.L * ·) hr]
  rw [hw,Param.β]
  calc
    _ = (4*P.m*P.c+2)*(P.r/2)*(P.h/2) := by
      have he := congrArg (fun u => (2*P.L+1)*(P.r/2)*u) hh
      unfold Param.L at *
      linarith only [he]
    _ = _ := by ring

theorem subdivision : P.w*P.h / (P.c*P.β) = 4*P.m := by
  have hp := Nat.mul_pos P.cp P.bp
  have hl : 2*P.β < P.c*P.β :=
    Nat.mul_lt_mul_of_pos_right (by have := P.large;omega) P.bp
  rw [exact_area (P := P)]
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hp]
    linarith only [hl]
  · rw [Nat.le_div_iff_mul_le hp]
    linarith only [Nat.zero_le P.β]
end Setup
end
end Unlayered.Round
