import DepthMachine
namespace GraphRegularity.Gate.Calib
open Machine Addr Occ.Word Cost
variable {n b : ℕ} {A : MatrixQ n} {C ε : ℚ}
def input (A : MatrixQ n) (C ε : ℚ) : Data n :=
  ⟨A,fun _ => C,fun p => if p.1 then 4 else ε,fun p => if p.1 then n else 2⟩
def total (A : MatrixQ n) := collect fun i => collect fun j => Expr.lit (A (i,j))
def diag (A : MatrixQ n) := collect fun i => Expr.lit (A (i,i))
def expression (A : MatrixQ n) (C ε : ℚ) : Expr :=
  .binary .div (.binary .mul (.binary .mul (.lit 4) (.lit ε))
    (.binary .mul (.lit C) (.binary .div (.binary .plus (total A) (diag A)) (.lit 2)))) (.lit n)
def η (A : MatrixQ n) (C ε : ℚ) := (RefineRun.tolerance A 1 (max 1 C) ε).1
def delta (A : MatrixQ n) (C ε : ℚ) := η A C ε / n
def bits (n b : ℕ) := tolWidth n b + n
def width (n b : ℕ) := Weak.width n (bits n b)
theorem eq (A : MatrixQ n) (C ε : ℚ) :
    (expression A (max 1 C) ε).value = delta A C ε := by
  rw [delta,η,← tolEq]
  simp only [tolExpr,total,diag,expression,Expr.value,eval,mul_one]
theorem large (n b : ℕ) : b+4 ≤ bits n b := by
  unfold bits tolWidth Expr.width; omega
theorem cap [NeZero n] : tolOps n ≤ residualOps n := by
  have t := Nat.pos_of_ne_zero (NeZero.ne n)
  have u := Nat.mul_le_mul (show 1 ≤ n from t) (show 2 ≤ n*2 by omega)
  unfold tolOps residualOps edgeOps
  rw [Nat.mul_add n (n*2),Nat.mul_one]
  omega

private theorem promote {e:Expr} {a b : ℕ} (h:Expr.Small a e) (p:a≤b) : Expr.Small b e := by
  induction e with
  | lit x => exact Cost.Bits.mono h p
  | binary o x y ih ij => exact ⟨ih h.1,ij h.2⟩
theorem valid [NeZero n] (h : WL.Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    WL.Valid (nextWidth n (bits n b)) (residualOps n) (expression A C ε) := by
  let B := nextWidth n (bits n b)
  have z := collectBudget (n:=n) (b:=b) (k:=n)
    (fun i => collect fun j => Expr.lit (A (i,j))) (fun i => by
      simpa using collectBudget (n:=n) (k:=0) (b:=b)
        (fun j => Expr.lit (A (i,j))) (fun _ => ⟨h _,le_rfl⟩))
  have d := collectBudget (n:=n) (b:=b) (k:=0)
    (fun i => Expr.lit (A (i,i))) (fun _ => ⟨h _,le_rfl⟩)
  have hb : b+4 ≤ B := (large n b).trans (Weak.roomInput _ _)
  have hn : n ≤ B := (Nat.le_add_left _ _).trans (Weak.roomInput n (bits n b))
  have a := tolValid h (WL.oneBit (b := b)) hc he
  have p : Expr.Small (b+4) (Expr.binary .mul (Expr.binary .mul (.lit 4) (.lit ε))
      (Expr.binary .mul (.lit C) (Expr.binary .div (Expr.binary .plus (total A) (diag A)) (.lit 2)))) :=
    ⟨⟨a.1.1.1.1,a.1.1.2⟩,a.1.2⟩
  refine ⟨⟨?_,WL.natBit hn⟩,?_⟩
  · exact promote p hb
  · refine le_trans ?_ (cap (n := n))
    have u := z.2
    have v := d.2
    simp only [expression,total,diag,tolOps,Expr.ops]
    omega
end GraphRegularity.Gate.Calib
