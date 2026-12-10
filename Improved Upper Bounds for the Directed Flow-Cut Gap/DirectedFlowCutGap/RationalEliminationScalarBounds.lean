import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.BigOperators

/-! Size bounds for the normalized scalar operations used in exact rational
elimination. The allowance bounds both the absolute numerator and the
positive denominator. -/
namespace DirectedFlowCutGap.RationalEliminationScalarBounds

def Bounded (allowance : Nat) (q : ℚ) : Prop :=
  q.num.natAbs ≤ allowance ∧ q.den ≤ allowance

theorem Bounded.mono {a b : Nat} {q : ℚ} (h : Bounded a q) (le : a ≤ b) : Bounded b q :=
  ⟨h.1.trans le,h.2.trans le⟩

theorem Bounded.positive {a : Nat} {q : ℚ} (h : Bounded a q) : 0 < a :=
  (Nat.pos_of_ne_zero q.den_nz).trans_le h.2

theorem zero {a : Nat} (h : 0 < a) : Bounded a 0 := by
  exact ⟨Nat.zero_le _,h⟩

theorem one {a : Nat} (h : 0 < a) : Bounded a 1 := by
  exact ⟨h,h⟩

theorem natural (n : Nat) : Bounded (max 1 n) (n : ℚ) := by
  simp only [Bounded,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast]
  exact ⟨Nat.le_max_right ..,Nat.le_max_left ..⟩

/-- Magnitude bit widths of the encoded absolute numerator and denominator,
with one digit reserved for zero. -/
theorem Bounded.bitWidth {a : Nat} {q : ℚ} (h : Bounded a q) :
    q.num.natAbs.log2+1 ≤ a.log2+1 ∧ q.den.log2+1 ≤ a.log2+1 := by
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact ⟨Nat.add_le_add_right (Nat.log_mono_right h.1) _,Nat.add_le_add_right (Nat.log_mono_right h.2) _⟩

private theorem normalized {num : Int} {den : Nat} (nz : den ≠ 0) :
    (mkRat num den).num.natAbs ≤ num.natAbs ∧ (mkRat num den).den ≤ den := by
  simp only [Rat.num_mkRat,Rat.den_mkRat,nz,ite_false]
  exact ⟨Int.natAbs_ediv_le_natAbs _ _,Nat.div_le_self _ _⟩

/-- Converting a positive-denominator natural fraction to a normalized
rational can only decrease its numerator and denominator magnitudes. -/
theorem naturalQuotient {num den a : Nat} (positive : 0 < den) (numFit : num ≤ a) (denFit : den ≤ a) :
    Bounded a ((num : ℚ)/(den : ℚ)) := by
  change Bounded a (((Int.ofNat num : Int) : ℚ)/(den : ℚ))
  rw [← Rat.mkRat_eq_div]
  have reduced := normalized (num := Int.ofNat num) positive.ne'
  exact ⟨reduced.1.trans numFit,reduced.2.trans denFit⟩

theorem Bounded.neg {a : Nat} {q : ℚ} (h : Bounded a q) : Bounded a (-q) := by
  simpa only [Bounded,Rat.neg_num,Rat.neg_den,Int.natAbs_neg] using h

theorem Bounded.add {a b : Nat} {q r : ℚ} (h : Bounded a q) (j : Bounded b r) :
    Bounded (2*(a*b)) (q+r) := by
  rw [Rat.add_def']
  have product := Nat.mul_le_mul h.2 j.2
  have first := Nat.mul_le_mul h.1 j.2
  have second := Nat.mul_le_mul j.1 h.2
  rw [Nat.mul_comm b a] at second
  have reduced := normalized (num := q.num * ↑r.den + r.num * ↑q.den) (Nat.mul_ne_zero q.den_nz r.den_nz)
  refine ⟨reduced.1.trans ((Int.natAbs_add_le _ _).trans ?_),reduced.2.trans (product.trans ?_)⟩
  · simp only [Int.natAbs_mul,Int.natAbs_natCast]
    omega
  · omega

theorem Bounded.sub {a b : Nat} {q r : ℚ} (h : Bounded a q) (j : Bounded b r) :
    Bounded (2*(a*b)) (q-r) := by
  rw [sub_eq_add_neg]
  exact h.add j.neg

theorem Bounded.mul {a b : Nat} {q r : ℚ} (h : Bounded a q) (j : Bounded b r) :
    Bounded (a*b) (q*r) := by
  rw [Rat.mul_def']
  have reduced := normalized (num := q.num*r.num) (Nat.mul_ne_zero q.den_nz r.den_nz)
  refine ⟨reduced.1.trans ?_,reduced.2.trans (Nat.mul_le_mul h.2 j.2)⟩
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul h.1 j.1

theorem Bounded.inv {a : Nat} {q : ℚ} (h : Bounded a q) : Bounded a q⁻¹ := by
  unfold Bounded
  simp only [Rat.num_inv,Rat.den_inv,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_sign]
  by_cases isZero : q.num = 0
  · simpa [isZero] using Nat.succ_le_of_lt h.positive
  · simpa [isZero] using And.intro h.2 h.1

theorem Bounded.div {a b : Nat} {q r : ℚ} (h : Bounded a q) (j : Bounded b r) :
    Bounded (a*b) (q/r) := by
  rw [div_eq_mul_inv]
  exact h.mul j.inv

end DirectedFlowCutGap.RationalEliminationScalarBounds
