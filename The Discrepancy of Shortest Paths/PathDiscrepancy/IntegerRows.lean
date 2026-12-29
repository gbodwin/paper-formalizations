import PathDiscrepancy.PreCost

/-! Exact preprocessing on finite-precision input. The same comparison
decisions are made with integer costs under positive common scaling. -/
namespace PathDiscrepancy.Search
open Ordered
variable {V R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {z : V → V → ℤ} {w : V → V → R} {r : R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem scaled_walk (repr : ∀ x y, (z x y : R) = r*w x y) (p : List V) :
    ((cost z p : ℤ) : R) = r*cost w p := by
  induction p using List.twoStepInduction with
  | nil => simp [cost]
  | singleton x => simp [cost]
  | cons_cons x y t _ ih => rw [cost,cost,Int.cast_add,repr,ih y,mul_add]

theorem scaled_pick (pos : 0 < r) (repr : ∀ x y, (z x y : R) = r*w x y)
    (T : List (List V)) : pick z T = pick w T := by
  induction T with
  | nil => rfl
  | cons p T ih =>
    change better z p (pick z T) = better w p (pick w T)
    rw [ih]
    have cmp (q : List V) : cost z p ≤ cost z q ↔ cost w p ≤ cost w q := by
      rw [← Int.cast_le (R := R),scaled_walk repr,scaled_walk repr,mul_le_mul_iff_right₀ pos]
    simp only [better,cmp]

variable [DecidableEq V]

def integerRows (a : V → V → Prop) [DecidableRel a] (z : V → V → ℤ) (L : List V) :=
  L.flatMap fun x => L.map fun y => clean (solve a z L L.length x y)

theorem same_rows (a : V → V → Prop) [DecidableRel a] (L : List V)
    (pos : 0 < r) (repr : ∀ x y, (z x y : R) = r*w x y) :
    integerRows a z L = rows a w L := by
  have one (t : V) (T : List (List V)) : advance a z t T = advance a w t T :=
    funext fun _ => scaled_pick pos repr _
  have table (t : V) (h : ℕ) : layer a z L t h = layer a w L t h := by
    induction h with
    | zero => rfl
    | succ h ih => simp only [layer,ih,one]
  simp only [integerRows,rows,path,solve,table,one]

end PathDiscrepancy.Search
