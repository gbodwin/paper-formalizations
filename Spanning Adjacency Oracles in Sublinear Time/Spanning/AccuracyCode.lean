import Spanning.GuardedInteger

namespace Spanning.Total
open Sampling.Machine State
variable {n L R : ℕ} {ε : ℝ}

theorem round_encoded (lp : 0 < L) (h : R ≤ L*(n+1)) :
    rounded L R n L = R := by
  rw [rounded,ite_eq_left h]
  apply eq_of_forall_ge_iff
  intro t
  rw [Levels.div_ceil_le lp,Nat.mul_le_mul_left_iff lp]

theorem code_fits (lg : L = Nat.clog 2 n) (hn : 2 ≤ n) (bound : R ≤ L*(n+1)) :
    R ≤ (2^L)^7 := by
  have a : L ≤ n := by rw [lg]; exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have b : n ≤ 2^L := by rw [lg]; exact Nat.le_pow_clog (by decide) _
  calc
    _ ≤ n*(n+1) := bound.trans (Nat.mul_le_mul_right _ a)
    _ ≤ n^3 := by
      rw [pow_succ,mul_comm]
      exact Nat.mul_le_mul_right n (show n+1 ≤ n^2 by nlinarith)
    _ ≤ (2^L)^3 := Nat.pow_le_pow_left b _
    _ ≤ (2^L)^7 := Nat.pow_le_pow_right (by positivity) (by decide)

theorem encode_accuracy (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    let q := loadParams n L R
    0 < L ∧ L < R ∧ R ≤ (2^L)^7 ∧
    q.val.1.val = L ∧ q.val.2.val = R ∧ q.steps ≤ startup n := by
  intro L R q
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have bound : R ≤ L*(n+1) := counter_limit ep n L
  have width := code_fits rfl hn bound
  have lt : L < R := by
    obtain ⟨a,b⟩ := resolution_range hn ep es
    have pos : (0:ℝ) < L := by exact_mod_cast lp
    apply lt_of_not_ge
    intro bad
    have u := Nat.ceil_le.mp bad
    rw [div_le_iff₀ a] at u
    exact (not_lt_of_ge u) (mul_lt_of_lt_one_right pos b)
  obtain ⟨l,r,t⟩ := input_ok (n := n) rfl lt.le width
  exact ⟨lp,lt,width,l,r.trans (round_encoded lp bound),t⟩

end Spanning.Total
