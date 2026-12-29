import Net
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs

namespace PathDiscrepancy.Grid.Dyadic.Net

theorem round_nat {q r : ℕ} (hr : r < q) (even : q%2=0) (j : ℕ) :
    2*(rise q r j*q)+2*r+1 < 2*q+2*j+q ∧
    2*q+2*j < 2*(rise q r j*q)+2*r+1+q := by
  have pos : 0 < q := by omega
  have lo : rise q r j*q ≤ q+j+q/2-(r+1) := Nat.div_mul_le_self _ _
  have hi : q+j+q/2-(r+1) < (rise q r j+1)*q := by
    rw [← Nat.div_lt_iff_lt_mul pos]
    exact Nat.lt_succ_self _
  rw [Nat.succ_mul] at hi
  omega

theorem cap_bound {q r j B : ℕ} (hr : r < q) (hj : q+j ≤ B*q) :
    rise q r j ≤ B := by
  rw [← Nat.lt_succ_iff,rise,Nat.div_lt_iff_lt_mul (by omega : 0 < q),Nat.succ_mul]
  omega

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def delta (R : Type*) [Field R] (q r : ℕ) : R := (2*(r:R)+1)/(2*q)

theorem unit {q r : ℕ} (hr : r < q) : 0 < delta R q r ∧ delta R q r < 1 := by
  have h : (r:R) < q := Nat.cast_lt.mpr hr
  have hz : (0:R) ≤ r := Nat.cast_nonneg _
  have h1 : (r:R)+1 ≤ q := by exact_mod_cast hr
  have two : 0 < 2*(q:R) := by linarith
  unfold delta
  exact ⟨div_pos (by linarith) two,(div_lt_iff₀ two).mpr (by linarith)⟩

theorem close {q r : ℕ} (hr : r < q) (even : q%2=0) (j : ℕ) :
    |(rise q r j:R)+delta R q r-(1+(j:R)/q)| < 1/2 := by
  obtain ⟨a,b⟩ := round_nat hr even j
  have a' : 2*((rise q r j:R)*q)+2*r+1 < 2*q+2*j+q := by exact_mod_cast a
  have b' : 2*(q:R)+2*j < 2*((rise q r j:R)*q)+2*r+1+q := by exact_mod_cast b
  have qp : (0:R) < q := Nat.cast_pos.mpr (by omega)
  have tp : 0 < 2*(q:R) := by linarith
  have h : delta R q r * (2*q) = 2*(r:R)+1 := div_mul_cancel₀ _ tp.ne'
  have e : (j:R)/q*q = j := div_mul_cancel₀ _ qp.ne'
  apply abs_lt.mpr
  constructor
  · apply (mul_lt_mul_iff_left₀ tp).mp
    linarith only [b',e,h]
  · apply (mul_lt_mul_iff_left₀ tp).mp
    linarith only [a',e,h]

theorem unique {f : ℕ} {x b : R} (h : |(f:R)+x-b| < 1/2) (m : ℕ) :
    |(f:R)+x-b| ≤ |(m:R)+x-b| ∧
      (|(f:R)+x-b| = |(m:R)+x-b| → f = m) := by
  by_cases eq : f = m
  · subst m; exact ⟨le_rfl,fun _ => rfl⟩
  have strict : |(f:R)+x-b| < |(m:R)+x-b| := by
    by_contra! bad
    obtain ⟨a,c⟩ := abs_lt.mp h
    obtain ⟨d,e⟩ := abs_lt.mp (bad.trans_lt h)
    rcases Nat.lt_or_gt_of_ne eq with lt|lt
    · have l : (f:R)+1 ≤ m := by exact_mod_cast lt
      linarith
    · have l : (m:R)+1 ≤ f := by exact_mod_cast lt
      linarith
  exact ⟨strict.le,fun e => (strict.ne e).elim⟩

end PathDiscrepancy.Grid.Dyadic.Net
