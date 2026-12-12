import OnlineReachabilityPreservers.HalfSixWidthSelection

/-! A doubly exponential list of widths. A row of length d chooses
a width W with at most d/L pairs of earlier blocks. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers

def gridLevel (L d : ℕ) := Nat.log 2 (Nat.log 2 (d/L))

def gridWidth (L d : ℕ) := L*2^(2^(gridLevel L d))

theorem gridWidth_bounds {L d : ℕ} (pos : 0 < L) :
    L ≤ gridWidth L d ∧ gridWidth L d ≤ d+2*L ∧
    (d/gridWidth L d)*(d/gridWidth L d) ≤ d/L := by
  let h := Nat.log 2 (d/L)
  let e := 2^(Nat.log 2 h)
  let q := 2^e
  have hp : 0 < q := by unfold q; positivity
  have width : gridWidth L d = L*q := rfl
  rw [width]
  refine ⟨Nat.le_mul_of_pos_right L hp,?_,?_⟩
  · by_cases zero : h=0
    · have : q=2 := by simp [q,e,zero]
      rw [this]; omega
    have hn : d/L ≠ 0 := by
      intro eq
      simp [h,eq] at zero
    have low : q ≤ d/L :=
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.pow_log_le_self 2 zero)).trans
        (Nat.pow_log_le_self 2 hn)
    rw [mul_comm]
    exact ((Nat.le_div_iff_mul_le pos).mp low).trans (Nat.le_add_right ..)
  have lt : h < e+e := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h
    rw [pow_succ] at hh
    unfold e
    omega
  have big : d/L < q*q := by
    unfold q
    rw [← pow_add]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide) lt)
  rw [← Nat.div_div_eq_div_mul]
  have small : d/L/q < q := (Nat.div_lt_iff_lt_mul hp).mpr big
  exact (Nat.mul_le_mul_left _ small.le).trans (Nat.div_mul_le_self ..)

end OnlineReachabilityPreservers
