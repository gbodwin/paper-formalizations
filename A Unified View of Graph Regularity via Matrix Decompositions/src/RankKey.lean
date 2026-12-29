import LevelReply
import CalibLiteral
import WSMain
namespace GraphRegularity.Gate.Rank
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w : ℕ} {A : QMat n} {d : Fin n → ℕ} {C D : Pair n} {e : Env}
def score (A : QMat n) (d : Fin n → ℕ) (C : Pair n) :=
  -Search.key (Search.num A) (costsQ d) C
def side (d : Fin n → ℕ) (f : Fin n → Bool) :=
  Machine.collect fun i => Expr.lit (if f i then costsQ d i else 0)
def formula (A : QMat n) (d : Fin n → ℕ) (C : Pair n) :=
  let x := WS.numE A C
  Expr.binary .minus (.lit 0) (.binary .div (.binary .mul x x)
    (.binary .mul (side d C.1) (side d C.2)))
theorem positive (h : ∀ p, 0 ≤ A p) (C : Pair n) : 0 ≤ Search.num A C := by
  apply Finset.sum_nonneg
  intro p _
  split
  · exact h _
  · exact le_rfl
theorem value (h : ∀ p, 0 ≤ A p) (d : Fin n → ℕ) (C : Pair n) :
    (formula A d C).value = score A d C := by
  rw [score,Search.key,abs_of_nonneg (positive h C)]
  simp only [formula,WS.numE,side,Expr.value,eval,collected,Search.num,Search.den,
    Fintype.sum_prod_type,SelectorRun.atom,zero_sub]
theorem better (h : ∀ p, 0 ≤ A p) (d : Fin n → ℕ) (C D : Pair n) :
    score A d C < score A d D ↔ 0 < Search.den (costsQ d) C ∧
      Search.key (Search.num A) (costsQ d) D < Search.key (Search.num A) (costsQ d) C := by
  rw [score,score,neg_lt_neg_iff]
  refine ⟨fun u => ⟨?_,u⟩,And.right⟩
  by_contra hn
  have z := le_antisymm (le_of_not_gt hn) (show 0 ≤ Search.den (costsQ d) C by
    rw [den_eq]; positivity)
  rw [Search.key,Search.key,z,div_zero,den_eq] at u
  have a := positive h D
  exact (not_lt_of_ge (by positivity)) u

def ops (n : ℕ) := 2*WS.adds n+2*n+4
def precision (n B : ℕ) := Expr.width (ops n) B + 1
theorem valid (h : LP.Input A b) (d : Fin n → ℕ) (C : Pair n) :
    WL.Valid (b+W d) (ops n) (formula A d C) := by
  have a := WS.valid (b:=b+W d) (A:=A) (fun p => (h p).mono (Nat.le_add_right _ _)) C
  have u (f : Fin n → Bool) : WL.Valid (b+W d) n (side d f) := by
    have t (i : Fin n) : WL.Valid (b+W d) 0 (Expr.lit (if f i then costsQ d i else 0)) := by
      refine ⟨?_,le_rfl⟩
      split
      · exact WL.natBit ((Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left (W d) b))
      · change Bits _ ((0:ℚ):ℝ)
        rw [Rat.cast_zero];exact Bits.zero
    simpa [WL.Valid,side] using collectBudget _ t
  have z := u C.1
  have y := u C.2
  refine ⟨⟨?_,⟨a.1,a.1⟩,z.1,y.1⟩,?_⟩
  · change Bits _ ((0:ℚ):ℝ)
    rw [Rat.cast_zero];exact Bits.zero
  · simp only [formula,ops,Expr.ops]
    have t := z.2
    have s := y.2
    omega
theorem fit (h : LP.Input A b) (hn : ∀ p, 0 ≤ A p) (d : Fin n → ℕ) (C : Pair n) :
    Fits (precision n (b+W d)) (rep (score A d C)) := by
  have a := valid h d C
  rw [← value hn]
  exact fits_bits ((Expr.valBits a.1).mono (by unfold Expr.width; gcongr; exact a.2))
end GraphRegularity.Gate.Rank
