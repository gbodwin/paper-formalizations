import OnlineReachabilityPreservers.RaffleResidue

/-! Geometric length classes separated by deleting one residue class.
The powers and all comparisons are exact integers. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Raffle
variable {a b d r : ℕ}

def Above (d a : ℕ) := 51^d ≤ 50^d*a

theorem above_mono (h : Above d a) (e : r ≤ d) : Above r a := by
  induction d, e using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    apply ih
    unfold Above at *
    rw [pow_succ,pow_succ] at h
    nlinarith only [h,Nat.zero_le (51^m)]

theorem exists_scale (a : ℕ) : ∃ d, ¬ Above (d+1) a := by
  have growth (r : ℕ) : 50^r*(50+r) ≤ 51^r*50 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ,pow_succ]
      nlinarith only [Nat.mul_le_mul_left 51 ih,Nat.zero_le (50^r*r)]
  refine ⟨50*a,fun h => ?_⟩
  unfold Above at h
  have high := growth (50*a+1)
  have pos : 0 < 50^(50*a+1) := by positivity
  nlinarith only [Nat.mul_le_mul_right 50 h,high,pos]

open scoped Classical in
noncomputable def scale (a : ℕ) := Nat.find (exists_scale a)

theorem lower (pos : 0 < a) : Above (scale a) a := by
  classical
  cases he : scale a with
  | zero => simpa [Above] using (show 1 ≤ a from pos)
  | succ m =>
    by_contra bad
    have le : scale a ≤ m := Nat.find_min' (exists_scale a) bad
    omega

theorem upper : 50^(scale a+1)*a < 51^(scale a+1) := by
  classical
  exact lt_of_not_ge (Nat.find_spec (exists_scale a))

theorem near (pa : 0 < a) (h : 50*a ≤ 51*b) :
    scale a ≤ scale b + 1 := by
  by_contra! lt
  have hi := above_mono (lower pa) (Nat.succ_le_of_lt lt)
  unfold Above at hi
  rw [pow_succ 51 (scale b+1),pow_succ 50 (scale b+1)] at hi
  have lo := upper (a := b)
  nlinarith only [hi,Nat.mul_le_mul_left (50^(scale b+1)) h,Nat.mul_lt_mul_of_pos_left lo
    (by decide : 0 < 51)]

theorem close (pb : 0 < b) (h : scale a < scale b + 32) : 10*a ≤ 19*b := by
  have below : 50^(scale b+32)*a < 51^(scale b+32) := by
    exact lt_of_not_ge fun bad =>
      (upper (a := a)).not_ge (above_mono (d := scale b+32) bad (by omega))
  rw [pow_add,pow_add] at below
  have size : 10*51^32 ≤ 19*50^32 := by decide
  have base := lower pb
  unfold Above at base
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 50^scale b*50^32 by positivity)
  nlinarith only [Nat.mul_lt_mul_of_pos_left below (by decide : 0 < 10),
    Nat.mul_le_mul_left (51^scale b) size,Nat.mul_le_mul_right (19*50^32) base]

end OnlineReachabilityPreservers.Raffle
