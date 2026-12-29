import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Spanning.Scales

theorem square_bound (m : ℕ) (h : 4 ≤ m) : m*m ≤ 2^m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [pow_succ]
    nlinarith

theorem eventual_power (c d : ℕ) : ∃ M : ℕ, ∀ m ≥ M, c*(m+2)^d ≤ 2^m := by
  induction d generalizing c with
  | zero =>
    refine ⟨c,fun m h => ?_⟩
    simpa using h.trans (Nat.lt_two_pow_self (n := m)).le
  | succ d ih =>
    obtain ⟨M,h⟩ := ih (c*2^d)
    refine ⟨2*M+8,fun m hm => ?_⟩
    let a := m/2
    let b := m-a
    have first := h a (by unfold a; omega)
    have last : m+2 ≤ 2^b := by
      apply le_trans _ (square_bound b (by unfold b a; omega))
      have one : m+2 ≤ 3*b := by unfold b a; omega
      exact one.trans (Nat.mul_le_mul_right b (by unfold b a; omega))
    calc
      _ = c*(m+2)^d*(m+2) := by ring
      _ ≤ c*(2*(a+2))^d*(m+2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by unfold a; omega) _))
      _ = c*2^d*(a+2)^d*(m+2) := by rw [mul_pow,← mul_assoc]
      _ ≤ 2^a*2^b := Nat.mul_le_mul first last
      _ = 2^m := by rw [← pow_add,show a+b=m by unfold b a; omega]

def Poly (f : ℕ → ℕ) := ∃ c d N : ℕ, ∀ n ≥ N, f n ≤ c*(Nat.clog 2 n+1)^d

theorem Poly.eventual {f : ℕ → ℕ} (h : Poly f) :
    ∃ N, ∀ n ≥ N, 2 ≤ n ∧ f n ≤ n := by
  obtain ⟨c,d,N,u⟩ := h
  obtain ⟨M,v⟩ := eventual_power c d
  refine ⟨max (max N 2) (2^M+1),fun n hn => ?_⟩
  obtain ⟨l,u2⟩ := max_le_iff.mp hn
  obtain ⟨le,two⟩ := max_le_iff.mp l
  refine ⟨two,?_⟩
  have a : M < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr u2
  have b := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) two
  apply (u n le).trans
  rw [Nat.pred_eq_sub_one] at b
  apply le_trans _ b.le
  simpa only [show (Nat.clog 2 n-1)+2 = Nat.clog 2 n+1 by omega] using
    v (Nat.clog 2 n-1) (by omega)

end Spanning.Scales
