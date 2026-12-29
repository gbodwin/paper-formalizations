import PartTag
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
namespace Guard
inductive Compare where
  | test (s d : ℕ)
  | check (s d : ℕ)
  | clear (k : ℕ) (b : Bool)
def compare : Box (ℕ × ℕ) Bool where
  S := Compare
  start x := .test x.1 x.2
  step
    | .test 0 d => some (.clear d false)
    | .test (s+1) d => some (.check (s+1) d)
    | .check s 0 => some (.clear s true)
    | .check 0 (d+1) => some (.clear (d+1) false)
    | .check 1 (d+1) => some (.clear (d+1) false)
    | .check (s+2) (d+1) => some (.check s d)
    | .clear (k+1) b => some (.clear k b)
    | _ => none
  out
    | .clear 0 b => some b
    | _ => none
theorem clearT (k : ℕ) (b : Bool) :
    Within compare.step k (Compare.clear k b) (.clear 0 b) := by
  induction k with
  | zero => exact .exactT (.refl _)
  | succ k ih => exact .cons rfl ih
theorem checkT (s d : ℕ) :
    Within compare.step (s+d+1) (Compare.check s d) (.clear 0 (decide (d+d ≤ s))) := by
  induction d generalizing s with
  | zero => simp only [Nat.zero_add,Nat.zero_le,decide_true];exact .cons rfl (clearT _ _)
  | succ d ih =>
    match s with
    | 0 | 1 =>
      rw [decide_eq_false (by omega)]
      exact Within.mono (.cons rfl (clearT (d+1) false)) (by omega)
    | s+2 =>
      simp only [show d+1+(d+1) ≤ s+2 ↔ d+d ≤ s by omega]
      exact Within.mono (.cons rfl (ih _)) (by omega)
theorem compareT (s d : ℕ) :
    compare.Runs (s+d+1+1) (s,d) (decide (0<s) && decide (d+d ≤ s)) := by
  cases s with
  | zero => exact ⟨_,.mono (.cons rfl (clearT d false)) (by omega),rfl,rfl⟩
  | succ s =>
    simp only [Nat.succ_pos,decide_true,Bool.true_and]
    exact ⟨_,.cons rfl (checkT _ _),rfl,rfl⟩
end Guard
end GraphRegularity.Gate.Trial.Partition.Looped
