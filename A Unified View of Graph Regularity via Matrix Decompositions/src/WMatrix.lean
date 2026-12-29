import WLTest
import UniformRun
namespace GraphRegularity.Machine.WL
open Cost Expr
variable {n b k : ℕ} {A F : MatrixQ n} {z : DistQ n} {τ : ℚ}

/-- Row-major pairs with the computed values and charges sharing an array. -/
def gridBill {f : MatrixQ n} (p : ∀ i, Bill (f i) k) : Bill f (n*(n*k)) := by
  let r := fun i => tab (f := fun j => f (i,j)) fun j => p (i,j)
  let v := Vector.ofFn (fun i => ((r i).out,(r i).ticks))
  refine ⟨fun i => v[i.1].1 i.2,((List.finRange n).map fun i => v[i].2).sum,?_,?_⟩
  · funext ⟨i,j⟩; simpa [v] using congrFun (r i).exactOut j
  · have g := list_charge (List.finRange n) (fun i => v[i].2) (a := n*k)
      (fun i _ => by simpa [v] using (r i).within)
    rwa [List.length_finRange] at g

def weightE (z : DistQ n) (i : Fin n) := binary .plus (.lit (z i)) (flat n)
theorem weight_ok (hn : n ≤ b) (hz : Sized b z) (i) :
    Valid b 2 (weightE z i) := ⟨⟨hz i,(flat_ok hn).1⟩,le_rfl⟩

def weightsWord (hn : n ≤ b) (hz : Sized b z) :
    Bill (weightsQ z) (n*price b 2) :=
  tab fun i => runE _ (weight_ok hn hz i)

def subE (A : MatrixQ n) (z : DistQ n) (F : MatrixQ n) (p : Fin n × Fin n) :=
  binary .minus (.lit (A p)) (binary .mul
    (binary .mul (weightE z p.1) (weightE z p.2)) (.lit (F p)))

theorem sub_ok (hn : n ≤ b) (ha : Sized b A) (hz : Sized b z) (hf : Sized b F) (p) :
    Valid b 7 (subE A z F p) :=
  ⟨⟨ha p,⟨(weight_ok hn hz p.1).1,(weight_ok hn hz p.2).1⟩,hf p⟩,le_rfl⟩

def subWord (hn : n ≤ b) (ha : Sized b A) (hz : Sized b z) (hf : Sized b F) :
    Bill (resid A z F) (n*(n*price b 7)) :=
  gridBill fun p => runE _ (sub_ok hn ha hz hf p)

theorem sub_bits (hn : n ≤ b) (ha : Sized b A) (hz : Sized b z) (hf : Sized b F) :
    Sized (Expr.width 7 b) (resid A z F) :=
  fun p => Expr.valBits (sub_ok hn ha hz hf p).1

def prodWord (ha : Sized b A) (hf : Sized b F) :
    Bill (hadQ A F) (n*(n*price b 1)) :=
  gridBill fun p => runE (binary .mul (.lit (A p)) (.lit (F p))) ⟨⟨ha p,hf p⟩,le_rfl⟩

def readE (A : MatrixQ n) (C : Cut (Fin n)) :=
  collect fun i => collect fun j => .lit (if inside C (i,j) then A (i,j) else 0)

def sumOps (n : ℕ) := n*(n+1)
theorem read_ok (ha : Sized b A) (C : Cut (Fin n)) :
    Valid b (sumOps n) (readE A C) := by
  apply collectBudget (k := n)
  intro i
  have h : n = n*(0+1) := by simp
  refine (collectBudget (b := b) (k := 0) _ ?_).imp_right (fun u => u.trans_eq h.symm)
  intro j
  refine ⟨?_,le_rfl⟩
  change Bits b (((if inside C (i,j) then A (i,j) else 0):ℚ):ℝ)
  split
  · exact ha _
  · rw [Rat.cast_zero]; exact Bits.zero

theorem read_value (A : MatrixQ n) (C : Cut (Fin n)) : (readE A C).value = read A C := by
  simp only [readE,collected,Expr.value,read,Fintype.sum_prod_type]

def readWord (ha : Sized b A) (C : Cut (Fin n)) :
    Bill (read A C) (price b (sumOps n)) := by
  let r := runE _ (read_ok ha C)
  exact ⟨r.out,r.ticks,r.exactOut.trans (read_value A C),r.within⟩

def readWidth (n b : ℕ) := Expr.width (sumOps n) b
theorem read_bits (ha : Sized b A) (C : Cut (Fin n)) :
    Bits (readWidth n b) (read A C:ℝ) := by
  have h := read_ok ha C
  rw [← read_value]
  exact (Expr.valBits h.1).mono (by unfold readWidth Expr.width; gcongr; exact h.2)

def mag (v : ℚ) := if v.num < 0 then -v else v
theorem mag_eq (v : ℚ) : mag v = |v| := by
  unfold mag; simp only [Rat.num_neg]; split
  · exact (abs_of_neg (by assumption)).symm
  · exact (abs_of_nonneg (le_of_not_gt (by assumption))).symm

end GraphRegularity.Machine.WL
