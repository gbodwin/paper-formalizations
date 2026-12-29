import Spanning.StageBase
import Spanning.StageRoot
import Spanning.WordCaps

namespace Spanning.Stage.Start
open Memory.Bounds Multi Color Scan Finset
variable {n : ℕ}

/-- Every degree subtotal and the square tested by the early branch,
the power in the cutoff search and the largest doubled endpoint fit
in the same registers used in Section 2. -/
theorem header_fits (I : Input n) (hn : 2 ≤ n) (m : Mode) :
    let L := Nat.clog 2 n
    (∀ S : Finset (Vertex n), Fits L (∑ v ∈ S, I.degree v)) ∧
    Fits L (volume I.graph ^ 2) ∧ Fits L (n^3) ∧
    (∀ i ≤ n, Fits L (i^degreePower m)) ∧
    (∀ i ≤ L+1, Fits L (2^i*base m n)) ∧ Fits L (setupFee n) := by
  intro L
  have h : n ≤ 2^L := Nat.le_pow_clog (by decide) n
  have small : L ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have cut : base m n ≤ n := by
    have q : 1 ≤ degreePower m := by cases m <;> decide
    exact Nat.find_min' (exists_root m n)
      (by simpa using Nat.pow_le_pow_right (by omega : 0 < n) q)
  have cap := (volume_cap I.graph).trans (Nat.mul_le_mul h h)
  have bound : Fits L (n^3) :=
    smaller (fits_pow (by decide : 3 ≤ 8)) ((Nat.pow_le_pow_left h 3).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  refine ⟨fun S => ?_,?_,bound,fun i hi => ?_,fun i hi => ?_,?_⟩
  · have d : I.degree = deg I.graph := funext fun v => (degree_match I v).symm
    rw [d]
    apply smaller (fits_pow (by decide : 2 ≤ 8))
    apply le_trans (show ∑ v ∈ S, deg I.graph v ≤ volume I.graph from
      sum_le_sum_of_subset (subset_univ _))
    rw [pow_two]
    exact cap.trans (Nat.le_mul_of_pos_left _ (by decide))
  · apply smaller (fits_pow (by decide : 4 ≤ 8))
    apply le_trans (Nat.pow_le_pow_left cap 2)
    exact le_trans (by ring : (2^L*2^L)^2 = (2^L)^4).le (Nat.le_mul_of_pos_left _ (by decide))
  · apply smaller bound
    exact (Nat.pow_le_pow_left hi _).trans
      (Nat.pow_le_pow_right (by omega) (by cases m <;> decide))
  · apply smaller (fits_pow (by decide : 2 ≤ 8))
    apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hi) (cut.trans h))
    rw [pow_succ,pow_two]
    nlinarith
  · apply smaller (fits_pow (by decide : 2 ≤ 8))
    change 10*n+3+18*n+12+(L+1)*(12*n+22) ≤ _
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
    have a := Nat.mul_le_mul_right (12*n+22) (Nat.add_le_add_right small 1)
    nlinarith

end Spanning.Stage.Start
