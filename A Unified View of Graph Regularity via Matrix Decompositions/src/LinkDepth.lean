import TrialRuntime
import TreeSixteen
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
inductive CountLog where
  | grow (h r c : ℕ)
  | twice (h r c t : ℕ)
  | erase (h c : ℕ)
  | done (h : ℕ)
def depth : Box ℕ ℕ where
  S := CountLog
  start n := .grow 0 (n-1) 1
  step
    | .grow h 0 c => some (.erase h c)
    | .grow h (r+1) c => some (.twice (h+1) (r+1) c 0)
    | .twice h r (c+1) t => some (.twice h (r-1) c (t+2))
    | .twice h r 0 t => some (.grow h r t)
    | .erase h (c+1) => some (.erase h c)
    | .erase h 0 => some (.done h)
    | _ => none
  out
    | .done h => some h
    | _ => none
theorem twiceT (h r c t : ℕ) :
    Within depth.step (c+1) (CountLog.twice h r c t) (.grow h (r-c) (t+2*c)) := by
  induction c generalizing t r with
  | zero => rw [mul_zero,add_zero];exact .one rfl
  | succ c ih =>
    rw [show t+2*(c+1)=t+2+2*c by omega,show r-(c+1)=r-1-c by omega]
    exact .cons rfl (ih _ _)
theorem levels (h : ℕ) (hh : h ≤ Nat.clog 2 n) :
    Within depth.step (h*(n+2)) (CountLog.grow 0 (n-1) 1)
      (.grow h (n-2^h) (2^h)) := by
  induction h with
  | zero => rw [pow_zero,zero_mul];exact .exactT (.refl _)
  | succ h ih =>
    have le : 2^h < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hh
    have k := twiceT (h+1) (n-2^h) (2^h) 0
    rw [zero_add,←pow_succ',show n-2^h-2^h=n-2^(h+1) by rw [pow_succ];omega] at k
    rw [Nat.succ_mul]
    apply (ih (by omega)).trans
    refine (Within.cons ?_ k).mono (by omega)
    cases e : n-2^h with
    | zero => omega
    | succ _ => rfl
theorem eraseT (h c : ℕ) :
    Within depth.step (c+1) (CountLog.erase h c) (.done h) := by
  induction c with
  | zero => exact .one rfl
  | succ c ih => exact .cons rfl ih
def depthCost (n : ℕ) := n*(n+2)+(2*n+1+1)
theorem depthT (n : ℕ) [NeZero n] : depth.Runs (depthCost n) n (Nat.clog 2 n) := by
  have hi : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=n)).le
  have v := levels (n:=n) (Nat.clog 2 n) le_rfl
  rw [Nat.sub_eq_zero_of_le (Nat.le_pow_clog (by decide : 1 < 2) n)] at v
  exact ⟨_,(v.mono (Nat.mul_le_mul_right _ hi)).trans (.cons rfl
    ((eraseT _ _).mono (Nat.succ_le_succ (Balanced.cap n)))),rfl,rfl⟩
end GraphRegularity.Gate.Trial.Handoff
