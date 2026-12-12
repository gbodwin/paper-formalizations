import OnlineReachabilityPreservers.LedgerMask

/-! Use one active color out of b. If at most half as many labels as
colors must stay inactive, this costs at most a factor two. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beacon

theorem odds {r b : ℕ} (pos : 0 < b) (small : 2*r ≤ b) :
    b^r ≤ 2*(b-1)^r := by
  have aux (n : ℕ) (fit : n ≤ b) : (b-n)*b^n ≤ b*(b-1)^n := by
    induction n with
    | zero => simp
    | succ k ih =>
      have step : (b-(k+1))*b ≤ (b-k)*(b-1) := by
        obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le fit
        rw [ed,show k.succ+d-(k+1) = d by omega,show k.succ+d-k = d+1 by omega,
          show k.succ+d-1 = k+d by omega]
        nlinarith
      calc
        _ = (b-(k+1))*b*b^k := by rw [pow_succ]; ring
        _ ≤ (b-k)*(b-1)*b^k := Nat.mul_le_mul_right _ step
        _ = (b-k)*b^k*(b-1) := by ring
        _ ≤ b*(b-1)^k*(b-1) := Nat.mul_le_mul_right _ (ih (by omega))
        _ = _ := by rw [pow_succ,mul_assoc]
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ (2*(b-r))*b^r := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((b-r)*b^r) := by ring
    _ ≤ 2*(b*(b-1)^r) := Nat.mul_le_mul_left _ (aux r (by omega))
    _ = _ := by ring

end OnlineReachabilityPreservers.Detour.Beacon
