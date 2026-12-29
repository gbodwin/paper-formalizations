import TableRunEnd
import FormRun
open Finset
namespace GraphRegularity.WT
open Machine Cost DPTime
variable {V : Type} [Fintype V] [DecidableEq V] {n r a : ℕ}
abbrev Row (n : ℕ) := Vector Bool n
variable (e : Fin n ≃ V)
omit [Fintype V] in
def encode (S : Finset V) : Row n := Vector.ofFn (fun i => decide (e i ∈ S))

def blank (n : ℕ) : Row n := Vector.replicate n false
def singleton (n : ℕ) (j : Fin n) : Row n := Vector.ofFn (fun i => decide (i = j))
def unite (X Y : Row n) : Row n := Vector.ofFn (fun i => X[i] || Y[i])
def count (X : Row n) := ((List.finRange n).map fun i => if X[i] then 1 else (0:ℕ)).sum

omit [Fintype V] in
theorem blank_eq : blank n = encode e ∅ := by ext; simp [blank,encode]
omit [Fintype V] in
theorem singleton_eq (v : V) : singleton n (e.symm v) = encode e {v} := by
  ext; simp [singleton,encode,Equiv.eq_symm_apply]
omit [Fintype V] in
theorem unite_eq (X Y : Finset V) :
    unite (encode e X) (encode e Y) = encode e (X ∪ Y) := by ext; simp [unite,encode]
theorem count_eq (X : Finset V) : count (encode e X) = X.card := by
  rw [count,← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange]
  calc
    _ = ∑ v : V, if v ∈ X then 1 else (0:ℕ) :=
      Fintype.sum_equiv e _ _ (fun i => by simp [encode])
    _ = _ := by rw [← sum_filter]; simp

theorem litSmall {x : ℚ} (h : Bits a (x:ℝ)) (p : Bool) :
    Expr.Small a (.lit (if p then x else 0)) := by
  change Bits a (((if p then x else 0) : ℚ) : ℝ)
  split
  · exact h
  rw [Rat.cast_zero]
  exact Bits.zero

variable (w : V → ℚ) (C : Fin r → Cut V) (d : ℕ)
def part (S : Row n) (i : Fin r × Bool) :=
  collect fun j => Expr.lit (if S[j] && (if i.2 then (C i.1).1 (e j) else (C i.1).2 (e j))
    then w (e j) else 0)

theorem part_eq (S : Finset V) (i : Fin r × Bool) :
    (part e w C (encode e S) i).value = qPart w C S i := by
  rw [part,collected,qPart]
  conv => rhs; arg 1; rw [← inter_univ S,inter_comm,← filter_mem_eq_inter]
  rw [sum_filter]
  exact Fintype.sum_equiv e _ _ (fun j => by simp [encode,Expr.value,ite_and])

omit [Fintype V] [DecidableEq V] in
theorem part_size (h : ∀ i, Bits a (w i:ℝ)) (S : Row n) (i : Fin r × Bool) :
    Expr.Small a (part e w C S i) ∧ (part e w C S i).ops ≤ n := by
  unfold part
  simpa using collectBudget (n := n) (k := 0) (b := a)
    (fun j => Expr.lit (if S[j] && (if i.2 then (C i.1).1 (e j) else (C i.1).2 (e j))
      then w (e j) else 0)) (fun j => ⟨litSmall (h _) _,le_rfl⟩)

def bucketExpr (U S : Row n) (i : Fin r × Bool) :=
  Expr.binary .div (.binary .mul (.lit d) (part e w C S i)) (part e w C U i)

def kOps (n : ℕ) := n+1+n+1
def sOps (n : ℕ) := n*(n+1)+1
def fuel (n a : ℕ) := Expr.width (kOps n + sOps n) a + 1
def fieldCharge (n a : ℕ) := kOps n * scalarTime (fuel n a) + (8*fuel n a+4) + (40*n+25)

def field (a : ℕ) (U S : Row n) (i : Fin r × Bool) : Timed ℕ :=
  let t := Expr.amount (fuel n a) (bucketExpr e w C d U S i)
  (min d t.1.1,t.2+(40*n+25))

theorem field_ok (h : ∀ i, Bits a (w i:ℝ)) (hd : d ≤ a) (U S : Finset V) (i : Fin r × Bool) :
    (field e w C d a (encode e U) (encode e S) i).1 = ((qCode w C d U S).2 i).val ∧
    (field e w C d a (encode e U) (encode e S) i).2 ≤ fieldCharge n a := by
  obtain ⟨s,l⟩ := part_size e w C h (encode e S) i
  obtain ⟨u,m⟩ := part_size e w C h (encode e U) i
  have z : Expr.Small a (.lit d) := by
    change Bits a ((d:ℚ):ℝ)
    rw [Rat.cast_natCast]; exact Bits.nat hd
  let p := bucketExpr e w C d (encode e U) (encode e S) i
  have sp : Expr.Small a p := ⟨⟨z,s⟩,u⟩
  have op : p.ops ≤ kOps n := by
    simp only [p,bucketExpr,Expr.ops,kOps]; omega
  obtain ⟨val,tm⟩ := Expr.amount_ok sp (w := Expr.width (kOps n + sOps n) a)
    (by unfold Expr.width; gcongr; omega)
  refine ⟨?_,Nat.add_le_add_right (tm.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ op) _)) _⟩
  change min d (Expr.amount (fuel n a) p).1.1 = _
  rw [fuel,val]
  simp only [p,bucketExpr,Expr.value,eval,part_eq,qCode]

end GraphRegularity.WT
