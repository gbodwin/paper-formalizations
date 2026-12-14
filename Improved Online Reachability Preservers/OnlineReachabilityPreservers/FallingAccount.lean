import OnlineReachabilityPreservers.FallingPower

/-! Count one index only when every eligible path count at that
index has a box. The loss for decreasing the auxiliary path budget
is charged only on those simultaneous successes. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Falling
open Finset
open scoped Classical
variable {k a l c : ℕ} {Q r : ℕ → ℕ}

def Good (k a : ℕ) (Q : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ p : ℕ, 2*max (Q (i-1)) (Q i) ≤ p → p ≤ 145*Q i →
    16*p ≤ (2^(a+i))^2 → Strip.Box k (2^(a+i)) p

noncomputable def wins (k a : ℕ) (Q : ℕ → ℕ) (l : ℕ) :=
  (Ioc 0 l).filter (Good k a Q)

noncomputable def debt (k a : ℕ) (Q r : ℕ → ℕ) (l : ℕ) :=
  ∑ i ∈ wins k a Q l, (47+48*r i)

theorem advance (k a l : ℕ) (Q r : ℕ → ℕ) :
    debt k a Q r (l+1) = debt k a Q r l +
      if Good k a Q (l+1) then 47+48*r (l+1) else 0 := by
  have eq : Ioc 0 (l+1) = insert (l+1) (Ioc 0 l) := by
    ext i; simp only [mem_insert,mem_Ioc]; omega
  have fresh : l+1 ∉ Ioc 0 l := by simp
  unfold debt wins
  rw [sum_filter,eq,sum_insert fresh,add_comm,← sum_filter]

theorem step (lo : 6 ≤ k) (hi : k ≤ 8) (hu : 0 < Q l) (hq : 0 < Q (l+1))
    (le : Q l ≤ 2^r (l+1)*Q (l+1)) (a : ℕ) :
    2^47*(peak k (2^(a+l)) (Q l))^48 ≤
      (peak k (2^(a+(l+1))) (Q (l+1)))^48 *
      2^(if Good k a Q (l+1) then 47+48*r (l+1) else 0) := by
  rw [← add_assoc a l 1,pow_succ' (2:ℕ) (a+l)]
  split
  · have h := Nat.pow_le_pow_left (shrink k (show 0 < 2^(a+l) by positivity) hu hq le) 48
    apply (Nat.mul_le_mul_left (2^47) h).trans_eq
    rw [mul_pow,← pow_mul,pow_add (2:ℕ) 47,mul_comm (r (l+1)) 48]
    ring
  rename_i bad
  unfold Good at bad
  push Not at bad
  obtain ⟨p,left,right,room,miss⟩ := bad
  rw [← add_assoc a l 1,pow_succ' (2:ℕ) (a+l)] at room miss
  rw [pow_zero,mul_one]
  exact rise (jump lo hi (by positivity) hu hq left right room miss)

theorem account (lo : 6 ≤ k) (hi : k ≤ 8) (start : 2^c ≤ Q 0)
    (pos : ∀ j ≤ l, 0 < Q j) (ratio : ∀ j < l, Q j ≤ 2^r (j+1)*Q (j+1)) (a : ℕ) :
    2^(48*c+47*l) ≤ (peak k (2^(a+l)) (Q l))^48 * 2^debt k a Q r l := by
  induction l with
  | zero =>
    obtain ⟨_,_,_,_,_,_,large⟩ := attain k (show 0 < 2^a by positivity) (pos 0 le_rfl)
    simp only [debt,wins,Ioc_self,filter_empty,sum_empty,pow_zero,mul_one,mul_zero,add_zero]
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (start.trans large) _
  | succ l ih =>
    have old := ih (fun j v => pos j (by omega)) (fun j v => ratio j (by omega))
    have h := step lo hi (pos l (by omega)) (pos _ le_rfl) (ratio l (by omega)) a
    rw [show 48*c+47*(l+1)=47+(48*c+47*l) by omega,pow_add]
    apply (Nat.mul_le_mul_left _ old).trans
    rw [← mul_assoc,advance,pow_add (2:ℕ) (debt k a Q r l)]
    exact (Nat.mul_le_mul_right _ h).trans_eq (by ring)

end OnlineReachabilityPreservers.Falling
