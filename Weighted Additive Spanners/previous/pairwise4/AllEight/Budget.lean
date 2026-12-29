import AllEight.Links
open Finset
namespace WA.Exec.Eight
variable {V : Type} [LinearOrder V] [Fintype V]
local notation "n" => Fintype.card V

/-- Absorb the ceiling loss using the actual two-threshold charge. -/
theorem rounding {s d : ℕ} (lo : s ≤ d^2) (hi : d^2 ≤ 2^2*s) :
    (d^2 + 6*s)^2 ≤ 7^2*s*d^2 := by
  have le : d^2 ≤ 36*s := by omega
  have ha : (0:ℤ) ≤ (d:ℤ)^2 - s := sub_nonneg.mpr (by exact_mod_cast lo)
  have hb : (0:ℤ) ≤ 36*s - (d:ℤ)^2 := sub_nonneg.mpr (by exact_mod_cast le)
  have key : ((d:ℤ)^2+6*s)^2 ≤ 7^2*(s:ℤ)*d^2 := by linarith only [mul_nonneg ha hb]
  exact_mod_cast key

theorem charge_size (N : Network V) (R : Finset V) :
    #((Exec.solve N R).graph)^2 ≤ (7*n)^2*#R := by
  let d := degree #R
  let O := Exec.solve N R
  obtain ⟨_,light,sz⟩ := initial_spec N d
  obtain ⟨_,_,hist,_,_,_,_,old,_⟩ := Exec.solve_spec N R
  obtain ⟨lo,hi⟩ := degree_bounds #R
  by_cases zero : d = 0
  · have h : #R = 0 := Nat.eq_zero_of_le_zero (by
      change #R ≤ d^2 at lo
      simpa [zero] using lo)
    simpa only [h,mul_zero] using old
  obtain ⟨_,_,cost⟩ := hist.bounds light
  have count : #(marks N.real R O.graph) ≤ #R * (n * 2) := by
    classical
    apply (card_le_card (filter_subset ..)).trans
    simp
  have le : #O.graph*d ≤ n*(d^2+6*#R) := by
    apply (Nat.le_add_right _ _).trans cost |>.trans
    apply (Nat.add_le_add (Nat.mul_le_mul_right d sz) (Nat.mul_le_mul_left 3 count)).trans
    apply le_of_eq
    ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d^2 from Nat.pow_pos (Nat.pos_of_ne_zero zero))
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left le 2).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ (rounding lo hi)).trans
  apply le_of_eq
  unfold d
  ring

end WA.Exec.Eight
