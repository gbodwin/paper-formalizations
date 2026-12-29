import SymRead
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
def flag (i j : ℕ) : Box Store (Store × Bool) where
  S := Device
  start m := Gate.start m i j
  step := Gate.step
  out
    | .done m b => some (m,b)
    | _ => none
theorem flagT {i l : ℕ} {x y : ℚ} {xs : List ℚ} (hi : At xs i x) (hl : At xs l y)
    (hx : Bits b (x:ℝ)) (hy : Bits b (y:ℝ)) (n : ℕ) :
    let w := precision n b
    (flag i l).Runs (elapsed w i l) (table w xs) (table w xs,decide (x ≤ y)) := by
  intro w
  obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨v,rfl⟩ := List.getElem?_eq_some_iff.mp hl
  have g : b ≤ Expr.width (adjOps n) b := Nat.le_add_left _ _
  exact ⟨_,.exactT (compareTable _ _ _ _ u v (fits_bits (hx.mono g)) (fits_bits (hy.mono g))),rfl,rfl⟩
theorem isZero (ht : Bits b (τ:ℝ)) (n j : ℕ) :
    let w := precision n b
    (flag 4 0).Runs (elapsed w 4 0) (header w n j τ) (header w n j τ,decide (τ ≤ 0)) :=
  flagT (i:=4) (l:=0) (x:=τ) (y:=0) (xs:=Orbit.fields n j τ) rfl rfl ht (by rw [Rat.cast_zero];exact Bits.zero) n
end GraphRegularity.Gate.Trial.Symmetric
