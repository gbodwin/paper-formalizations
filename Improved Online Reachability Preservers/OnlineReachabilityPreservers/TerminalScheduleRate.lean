import OnlineReachabilityPreservers.TerminalScheduleOutput

/-! The loss is little-o of log p at every fixed cutoff and fixed
path-budget multiplier. Use a dyadic value of the scale parameter. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalSequence

theorem exponent_eq (h : ℕ) : exponent h = (exponent h - 1) + 1 := by
  unfold exponent
  rw [RankSchedule.power]
  omega

theorem grow (j : ℕ) (large : 4 ≤ j) : j*j ≤ 2^j := by
  induction j, large using Nat.le_induction with
  | base => decide
  | succ t h ih =>
    rw [pow_succ]
    nlinarith

theorem charge_scale (h j : ℕ) :
    charge h (2^(j+1)) = charge h 2 * 2^(j*(exponent h-1)) := by
  unfold charge price RankSchedule.budget exponent
  rw [← pow_mul,add_mul,one_mul,pow_add]
  ring

private theorem adjust (C y : ℕ) :
    Nat.log 2 (C*2^y) ≤ Nat.log 2 C + y := by
  have a : C * 2^y < 2^(Nat.log 2 C + y + 1) := by
    rw [Nat.add_right_comm,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) _) (by positivity)
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _) a)

theorem cost_bound (h j r : ℕ) :
    loss h (2^(j+1)) r ≤
      loss h 2 r * ((exponent h+1)*(j+1)) * 2^(j*(exponent h-1)) := by
  let y := j*(exponent h-1)
  let c := (exponent h+1)*(j+1)
  have pos : 0 < c := by unfold c; positivity
  have fit : y+1 ≤ c := by
    have := Nat.mul_le_mul_left j (Nat.sub_le (exponent h) 1)
    unfold c y
    nlinarith
  let A := charge h 2
  let B := 32*(16*(24*A)*r)
  have shift : 32*(16*(24*charge h (2^(j+1)))*r) = B*2^y := by
    rw [charge_scale]
    unfold B A y
    ring
  have logBound : Nat.log 2 (B*2^y)+1 ≤ (Nat.log 2 B+1)*c := by
    have := Nat.le_mul_of_pos_right (Nat.log 2 B) pos
    have := adjust B y
    rw [add_mul,one_mul]
    omega
  apply max_le
  · have base : WindowRange.loss h A r ≤ loss h 2 r := le_max_left ..
    refine le_trans ?_ (Nat.mul_le_mul_right (2^y) (base.trans (Nat.le_mul_of_pos_right _ pos)))
    unfold WindowRange.loss WindowRange.selection
    rw [charge_scale]
    unfold A y
    exact le_of_eq (by ring)
  have base : 24*A*spreadLoss (16*(24*A)*r) ≤ loss h 2 r := le_max_right ..
  refine le_trans ?_ (Nat.mul_le_mul_right (2^y) (Nat.mul_le_mul_right c base))
  unfold spreadLoss
  rw [shift,charge_scale]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ logBound)))).trans_eq ?_
  unfold B A y
  ring

/-- Every prescribed multiple of the loss is eventually at most log₂ p.
The threshold may depend on h, r and that multiple, never on n. -/
theorem sublog (h r C : ℕ) :
    ∃ P, ∀ p ≥ P, ∃ T : ℕ, 0 < T ∧ p < 2^(T^exponent h) ∧ C * loss h T r ≤ Nat.log 2 p := by
  let E := exponent h
  have pos : 0 < E := by have := exponent_eq h; unfold E; omega
  let F := C * loss h 2 r * (E+1)
  let J := 4 + 2*F
  refine ⟨2^(2^(J*E)),?_⟩
  intro p big
  let H := Nat.log 2 p
  have large : 2^(J*E) ≤ H := Nat.le_log_of_pow_le (by decide) big
  let j := Nat.log 2 H / E
  have high : J ≤ j := (Nat.le_div_iff_mul_le pos).mpr (Nat.le_log_of_pow_le (by decide) large)
  have fit : F*(j+1) ≤ 2^j := by
    refine le_trans ?_ (grow j (by unfold J at high; omega))
    unfold J at high
    nlinarith
  have up : H < (2^(j+1))^E := by
    rw [← pow_mul,mul_comm]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.lt_mul_div_succ (Nat.log 2 H) pos))
  have hpos : 0 < H := lt_of_lt_of_le (by positivity) large
  have low : 2^(j*E) ≤ H := Nat.pow_le_of_le_log hpos.ne' (Nat.div_mul_le_self ..)
  refine ⟨2^(j+1),by positivity,?_,?_⟩
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).trans_le (Nat.pow_le_pow_right (by decide) up)
  calc
    _ ≤ C * (loss h 2 r * ((exponent h+1)*(j+1)) * 2^(j*(exponent h-1))) :=
      Nat.mul_le_mul_left _ (cost_bound ..)
    _ = F*(j+1) * 2^(j*(exponent h-1)) := by unfold F E; ring
    _ ≤ 2^j * 2^(j*(exponent h-1)) := Nat.mul_le_mul_right _ fit
    _ = 2^(j*E) := by
      rw [← pow_add,show j*E = j+j*(exponent h-1) by
        have h1 : E = 1+(exponent h-1) := by unfold E; rw [add_comm]; exact exponent_eq h
        rw [h1,mul_add,mul_one]]
    _ ≤ H := low

end OnlineReachabilityPreservers.TerminalSequence
