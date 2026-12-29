import OccBits
import WLChoose

namespace GraphRegularity.Occ.Word
open GraphRegularity.Machine GraphRegularity.Machine.WL GraphRegularity.Cost

variable {n b : ℕ} {A : MatrixQ n} {a C ε : ℚ}

/-- Compute four times a times ε times C times the loop-corrected total.
All arithmetic goes through the scalar word evaluator. -/
def tolExpr (A : MatrixQ n) (a C ε : ℚ) : Expr :=
  let z := collect fun i => collect fun j => Expr.lit (A (i,j))
  let d := collect fun i => Expr.lit (A (i,i))
  let g := Expr.binary .div (.binary .plus z d) (.lit 2)
  Expr.binary .mul (.binary .mul (.binary .mul (.lit 4) (.lit a)) (.lit ε))
    (.binary .mul (.lit C) g)

def tolOps (n : ℕ) := n*(n+1)+n+6
def tolWidth (n b : ℕ) := Expr.width (tolOps n) (b+4)
def tolPrice (n b : ℕ) := WL.price (b+4) (tolOps n)

theorem tolLarge (n b : ℕ) : b ≤ tolWidth n b := by
  unfold tolWidth Expr.width
  omega

theorem tolEq (A : MatrixQ n) (a C ε : ℚ) :
    (tolExpr A a C ε).value = (RefineRun.tolerance A a C ε).1 := by
  simp only [tolExpr,Expr.value,eval,collected,RefineRun.tolerance,
    RefineRun.binary,RefineRun.addUp,RefineRun.load,Prod.fst_sum,Fintype.sum_prod_type]

theorem tolValid (hA : Sized b A) (ha : Bits b (a:ℝ))
    (hC : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    WL.Valid (b+4) (tolOps n) (tolExpr A a C ε) := by
  have z := collectBudget (n:=n) (b:=b+4) (k:=n)
    (fun i => collect fun j => Expr.lit (A (i,j))) (fun i => by
      simpa using collectBudget (n:=n) (k:=0) (b:=b+4)
        (fun j => Expr.lit (A (i,j))) (fun _ => ⟨(hA _).mono (Nat.le_add_right _ _),le_rfl⟩))
  have d := collectBudget (n:=n) (b:=b+4) (k:=0)
    (fun i => Expr.lit (A (i,i))) (fun _ => ⟨(hA _).mono (Nat.le_add_right _ _),le_rfl⟩)
  have four : Bits (b+4) ((4:ℚ):ℝ) := by simpa using natBit (Nat.le_add_left 4 b)
  have two : Bits (b+4) ((2:ℚ):ℝ) := by simpa using natBit (show 2 ≤ b+4 by omega)
  have l := Nat.le_add_right b 4
  refine ⟨⟨⟨⟨four,ha.mono l⟩,he.mono l⟩,hC.mono l,⟨z.1,d.1⟩,two⟩,?_⟩
  have t := z.2
  have u := d.2
  simp only [tolExpr,tolOps,Expr.ops]
  omega

def tolBill (hA : Sized b A) (ha : Bits b (a:ℝ)) (hC : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    Bill (RefineRun.tolerance A a C ε).1 (tolPrice n b) := by
  let v := runE _ (tolValid hA ha hC he)
  exact ⟨v.out,v.ticks,v.exactOut.trans (tolEq A a C ε),v.within⟩

theorem tolBits (hA : Sized b A) (ha : Bits b (a:ℝ)) (hC : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    Bits (tolWidth n b) ((tolBill hA ha hC he).out:ℝ) := by
  rw [(tolBill hA ha hC he).exactOut,← tolEq]
  have v := tolValid hA ha hC he
  exact (Expr.valBits v.1).mono (by unfold tolWidth Expr.width; gcongr; exact v.2)

def maxPrice (b : ℕ) := 10*(b+1)+7+1
def maxBill (hC : Bits b (C:ℝ)) : Bill (max 1 C) (maxPrice b) := by
  let t := lessEq (b+1) (rep 1) (rep C)
  have h := compare_spec (fits_bits (oneBit (b:=b))) (fits_bits hC)
  refine ⟨if t.1 then C else 1,t.2+1,?_,Nat.add_le_add_right h.2 _⟩
  unfold t
  rw [h.1]
  simp only [decide_eq_true_eq]
  split
  · exact (max_eq_right (by assumption)).symm
  · exact (max_eq_left (le_of_not_ge (by assumption))).symm

theorem maxBits (hC : Bits b (C:ℝ)) : Bits b ((maxBill hC).out:ℝ) := by
  rw [(maxBill hC).exactOut]
  rcases le_total 1 C with h|h
  · rw [max_eq_right h]; exact hC
  · rw [max_eq_left h]; exact oneBit
end GraphRegularity.Occ.Word
