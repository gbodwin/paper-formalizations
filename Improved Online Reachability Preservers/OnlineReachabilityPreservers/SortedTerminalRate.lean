import OnlineReachabilityPreservers.SortedTerminal

/-! An integer bound on the loss, without a real-power convention.
The multiplier of log p in the exponent is 1 − 1/E, with E = 2^q. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SortedTerminal
open TerminalSequence (depth finalLoss)
variable {a g T r p : ℕ}

theorem scale (a g j : ℕ) :
    cost a g (2^(j+1)) = cost a g 2 * 2^(j*(exponent a-1)) := by
  unfold cost selection RankPrefix.budget exponent
  rw [← pow_mul,add_mul,one_mul,pow_add]
  ring

theorem grow (h A r y : ℕ) :
    finalLoss h (A*2^y) r ≤ finalLoss h A r * (y+1) * 2^y := by
  apply max_le
  · have base : WindowRange.loss h A r ≤ finalLoss h A r := le_max_left ..
    refine le_trans ?_ (Nat.mul_le_mul_right _ (base.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos y))))
    unfold WindowRange.loss WindowRange.selection
    exact le_of_eq (by ring)
  have base : 24*A*spreadLoss (16*(24*A)*r) ≤ finalLoss h A r := le_max_right ..
  let B := 32*(16*(24*A)*r)
  have small : B*2^y < 2^(Nat.log 2 B + y + 1) := by
    rw [Nat.add_right_comm,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) _) (by positivity)
  have logBound : Nat.log 2 (B*2^y)+1 ≤ (Nat.log 2 B+1)*(y+1) := by
    have lo := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _) small
    nlinarith
  refine le_trans ?_ (Nat.mul_le_mul_right (2^y) (Nat.mul_le_mul_right (y+1) base))
  unfold spreadLoss
  rw [show 32*(16*(24*(A*2^y))*r) = B*2^y by unfold B;ring]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ logBound)))).trans_eq ?_
  unfold B
  ring

/-- A common choice of scale works for every vertex budget. -/
theorem choose_scale (a g r : ℕ) (hp : 2 ≤ p) :
    ∃ T : ℕ, 0 < T ∧ p < 2^(T^exponent a) ∧
      (18*loss a g T r)^exponent a ≤
        (18*loss a g 2 r*(Nat.log 2 (Nat.log 2 p)+1))^exponent a *
        (Nat.log 2 p)^(exponent a-1) := by
  let H := Nat.log 2 p
  let E := exponent a
  have e : 0 < E := Nat.two_pow_pos _
  let j := Nat.log 2 H / E
  let y := j*(E-1)
  have cap : j*E ≤ Nat.log 2 H := Nat.div_mul_le_self ..
  have up : H < (2^(j+1))^E := by
    rw [← pow_mul,mul_comm]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.lt_mul_div_succ (Nat.log 2 H) e))
  refine ⟨2^(j+1),by positivity,?_,?_⟩
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).trans_le (Nat.pow_le_pow_right (by decide) up)
  have hpos : 0 < H := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hp : 2^1 ≤ p)
  have low : 2^(j*E) ≤ H := Nat.pow_le_of_le_log hpos.ne' cap
  have bound : y ≤ Nat.log 2 H := (Nat.mul_le_mul_left j (Nat.sub_le ..)).trans cap
  have le : loss a g (2^(j+1)) r ≤ loss a g 2 r*(Nat.log 2 H + 1)*2^y := by
    unfold loss
    rw [scale]
    exact (grow ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ bound)))
  have le' := Nat.pow_le_pow_left (Nat.mul_le_mul_left 18 le) E
  rw [← mul_assoc,← mul_assoc,mul_pow _ (2^y)] at le'
  refine le'.trans (Nat.mul_le_mul_left _ ?_)
  rw [← pow_mul,show y*E = j*E*(E-1) by unfold y; ring,pow_mul]
  exact Nat.pow_le_pow_left low _

end OnlineReachabilityPreservers.SortedTerminal
