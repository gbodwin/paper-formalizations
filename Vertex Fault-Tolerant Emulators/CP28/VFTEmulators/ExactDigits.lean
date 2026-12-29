import VFTEmulators.StreamGuarantee
namespace VFTEmulators.Stream
open Finset Live Length
open scoped Classical
noncomputable section
variable {n k d t Q D R m : ℕ}

def bottom (d k t : ℕ) := d^(k*2^t)
abbrev alphabet (n k d : ℕ) := cells n k * bottom d k (depth n k)
def stopAt (d k t Q : ℕ) (i : Fin k) (m : ℕ) :=
  Q*(d^i.val-1)^m * d^(k*2^t-i.val*m)

theorem denom (d Q : ℕ) (i : Fin k) (size : m < 2^t) :
    Q * bottom d k t = Q * (d^i.val)^m * d^(k*2^t-i.val*m) := by
  have le := Nat.mul_le_mul i.isLt.le size.le
  rw [bottom,← pow_mul,mul_assoc,← pow_add,Nat.add_sub_of_le le]

theorem stop_le (d Q : ℕ) (i : Fin k) (size : m < 2^t) :
    stopAt d k t Q i m ≤ Q * bottom d k t := by
  rw [denom d Q i size]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le ..) _))

theorem ratio (hd : 0 < d) (hq : 0 < Q) (i : Fin k) (size : m < 2^t) :
    (stopAt d k t Q i m:ℚ)/(↑(Q*bottom d k t):ℚ) = prob (d^i.val) m := by
  rw [denom d Q i size,stopAt,prob]
  have one : 1 ≤ d^i.val := Nat.one_le_pow _ d hd
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub one,Nat.cast_one]
  field_simp

def exactDraw (d t Q : ℕ) (i : Fin k) (m : ℕ) (x : Fin (Q * bottom d k t)) :=
  let a := grid (d^i.val) Q t m
  let top := x.val / bottom d k t
  if top < a then true
  else if a + 3^t ≤ top then false
  else decide (x.val < stopAt d k t Q i m)

theorem branch (hd : 0 < d) (hq : 0 < Q) (i : Fin k) (size : m < 2^t)
    (x : Fin (Q * bottom d k t)) :
    exactDraw d t Q i m x = decide (x.val < stopAt d k t Q i m) := by
  let a := grid (d^i.val) Q t m
  let R := bottom d k t
  let z := stopAt d k t Q i m
  have pos : 0 < R := by unfold R bottom;positivity
  obtain ⟨lo,up⟩ := grid_error (pow_pos hd i.val) hq t m size
  rw [← ratio hd hq i size,Nat.cast_mul] at lo up
  have l : a*R ≤ z := by
    change (a:ℚ)/Q ≤ (z:ℚ)/(Q*(R:ℚ)) at lo
    field_simp at lo
    exact_mod_cast lo
  have u : z ≤ (a+3^t)*R := by
    change (z:ℚ)/(Q*(R:ℚ)) - (a:ℚ)/Q ≤ 3^t/(Q:ℚ) at up
    field_simp at up
    have h : (z:ℚ) ≤ (a+3^t)*(R:ℚ) := by linarith
    exact_mod_cast h
  unfold exactDraw
  dsimp only
  split
  · rename_i lt
    exact (decide_eq_true (lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul pos).mp lt) l)).symm
  split
  · rename_i ge
    exact (decide_eq_false (not_lt_of_ge (u.trans ((Nat.le_div_iff_mul_le pos).mp ge)))).symm
  rfl

def exactRule (n d k : ℕ) : Rule k (alphabet n k d) :=
  exactDraw d (depth n k) (cells n k)

theorem exact_close (n k : ℕ) (hd : 0 < d) : Approx n d (exactRule n d k) 0 := by
  intro i m le
  have hq : 0 < cells n k := by unfold cells;positivity
  have size := depth_ok i le
  simp only [exactRule,branch hd hq i size,decide_eq_true_eq]
  rw [avg_cut (stop_le d (cells n k) i size),ratio hd hq i size,sub_self]
  exact ⟨le_rfl,le_rfl⟩
end
end VFTEmulators.Stream
