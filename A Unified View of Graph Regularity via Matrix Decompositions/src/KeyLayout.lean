import KeyFloor
namespace GraphRegularity.Gate.Key
open Addr Machine DPTime
variable {n r : ℕ}
abbrev Idx (r : ℕ) := Fin r × Bool
def indices (r : ℕ) : List (Idx r) := (List.finRange r) ×ˢ [true,false]
@[simp] theorem indices_len (r : ℕ) : (indices r).length = r*2 := by
  simp [indices,List.length_product]
theorem complete (i : Idx r) : i ∈ indices r := by
  obtain ⟨i,b⟩ := i
  cases b <;> simp [indices]
def vs (n : ℕ) := List.finRange n
def tag (C : Fin r → Cut (Fin n)) (i : Idx r) :=
  fun v => if i.2 then (C i.1).1 v else (C i.1).2 v
def data (w : DistQ n) (D : ℕ) : Data n := ⟨0,w,fun _ => D,0⟩
def encode (f : Fin n → Bool) := Gate.row ((vs n).map f)
def suffix (C : Fin r → Cut (Fin n)) (U : Finset (Fin n)) :=
  encode (mark U) ++ (indices r).flatMap fun i => encode (tag C i)
def grid (C : Fin r → Cut (Fin n)) (U X : Finset (Fin n)) :=
  encode (mark X) ++ suffix C U
@[simp] theorem encLen (f : Fin n → Bool) : (encode f).length = n+1 := by
  simp [encode,Gate.row,vs]
theorem pos (f : Fin n → Bool) (i : Fin n) : At (encode f) i.val (some (f i)) := by
  simp [At,encode,Gate.row,vs]
variable (C : Fin r → Cut (Fin n)) (U X : Finset (Fin n))
theorem first (i : Fin n) : At (grid C U X) i.val (some (mark X i)) := by
  rw [At,grid,List.getElem?_append_left (by simp)]
  exact pos _ _
theorem second (i : Fin n) : At (grid C U X) (n+1+i.val) (some (mark U i)) := by
  rw [At,grid,List.getElem?_append_right (by simp),encLen,Nat.add_sub_cancel_left,
    suffix,List.getElem?_append_left (by simp)]
  exact pos _ _
theorem third (j : ℕ) (h : j < (indices r).length) (i : Fin n) :
    At (grid C U X) ((n+1)+(n+1)+(j*(n+1)+i.val)) (some (tag C (indices r)[j] i)) := by
  rw [At,grid,suffix,← List.append_assoc,List.getElem?_append_right (by simp),
    List.length_append,encLen,encLen,Nat.add_sub_cancel_left]
  exact At.flat (fun a => encode (tag C a)) (x := (indices r)[j]) (k := j)
    (List.getElem?_eq_getElem h) (fun _ => encLen _) (pos _ i)

def termE (w : DistQ n) (S : Finset (Fin n)) (p : Idx r) (i : Fin n) :=
  Expr.lit (if mark S i && tag C p i then w i else 0)
def fieldE (w : DistQ n) (D : ℕ) (p : Idx r) :=
  Expr.binary .div (.binary .mul (.lit D) (collect (termE C w X p))) (collect (termE C w U p))
def countE (S : Finset (Fin n)) := collect fun i => .lit (if mark S i then 1 else 0)
def vals (w : DistQ n) (D : ℕ) :=
  (countE X).value :: (indices r).map fun p => (fieldE C U X w D p).value
def K (n : ℕ) := n+1+n+1
def width (n b : ℕ) := Expr.width (K n) b + 1
end GraphRegularity.Gate.Key
