import Unlayered.Relaxation

namespace Unlayered.LP
open Finset Inner
noncomputable section

def rightMass (S : Finset ℤ) (w : ℤ → ℝ) (i : ℤ) :=
  dot S w (fun j => max ((j : ℝ) - i) 0)

def leftMass (S : Finset ℤ) (w : ℤ → ℝ) (i : ℤ) :=
  dot S w (fun j => max (-((j : ℝ) - i)) 0)

/-- Proposition 16. The second family of variables is unchanged, contributing
the same horizontal displacement A and objective B on both sides.
A nonzero weight comes with a valid index and both actual coordinates. -/
theorem neighborTransfer {S : Finset ℤ} {c i : ℤ} (hi : Valid c i)
    (hs : ∀ j ∈ S, Valid c j) {w : ℤ → ℝ} (hw : ∀ j ∈ S, 0 ≤ w j)
    (A B : ℝ) :
    let R := rightMass S w i
    let L := leftMass S w i
    0 ≤ R ∧ 0 ≤ L ∧
    (R ≠ 0 → Valid c (i+1) ∧ Y c (i+1) - Y c i = -i) ∧
    (L ≠ 0 → Valid c (i-1) ∧ Y c (i-1) - Y c i = i-1) ∧
    dot S w (fun j => (j : ℝ) - i) + A = R - L + A ∧
    dot S w (fun j => (Y c j : ℝ) - Y c i) + B ≤ -(i : ℝ)*R + (i-1)*L + B := by
  have h₁ (j : ℤ) (_ : j ∈ S) :
      (Y c j : ℝ) - Y c i ≤ -(i : ℝ) * ((j : ℝ)-i) := by
    have : Y c j - Y c i ≤ -i * (j-i) := by
      linarith only [parabola c i j, consecutive (j-i)]
    exact_mod_cast this
  have h₂ (j : ℤ) (_ : j ∈ S) :
      (Y c j : ℝ) - Y c i ≤ -((i : ℝ)-1) * ((j : ℝ)-i) := by
    have : Y c j - Y c i ≤ -(i-1) * (j-i) := by
      linarith only [parabola c i j, consecutive (i-j)]
    exact_mod_cast this
  obtain ⟨hr,hl,hx,hy⟩ := compress hw h₁ h₂
  refine ⟨hr,hl,?_,?_,congrArg (· + A) hx,add_le_add_left hy B⟩
  · intro h
    constructor
    · by_contra hn
      apply h
      apply sum_eq_zero
      intro j hj
      have hji : j ≤ i := by
        have := hs j hj
        unfold Valid at *
        omega
      dsimp only
      rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast hji)), mul_zero]
    · linarith only [parabola c i (i+1)]
  · intro h
    constructor
    · by_contra hn
      apply h
      apply sum_eq_zero
      intro j hj
      have hji : i ≤ j := by
        have := hs j hj
        unfold Valid at *
        omega
      dsimp only
      rw [max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr (by exact_mod_cast hji))), mul_zero]
    · linarith only [parabola c i (i-1)]
end
end Unlayered.LP
