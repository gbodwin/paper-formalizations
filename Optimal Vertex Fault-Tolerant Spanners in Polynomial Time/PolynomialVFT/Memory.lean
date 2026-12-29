import PolynomialVFT.Closure

namespace PolynomialVFT.Memory
open Propagation
variable {n : ℕ}
abbrev Bits (n : ℕ) := Vector Bool n
abbrev Table (n : ℕ) := Vector (Bits n) n
abbrev Lists (n : ℕ) := Vector (List (Fin n)) n
abbrev Edge (n : ℕ) := Fin n × Fin n

def tag (i : Fin n) : Node (Fin n) := (i,0)
def edge (a : Edge n) : Arc (Fin n) := (tag a.1,tag a.2)
def bits (r : Bits n) : Row (Fin n) := fun x => if x.2 = 0 then r[x.1.val] else false
def lists (A : Lists n) : Out (Fin n) :=
  fun x => if x.2 = 0 then A[x.1.val].map tag else []
def matrix (R : Table n) : Matrix (Fin n) :=
  fun x => if x.2 = 0 then bits R[x.1.val] else fun y => decide (x=y)

@[simp] theorem read_bit (r : Bits n) (x : Fin n) : bits r (tag x) = r[x.val] := by
  simp [bits,tag]

@[simp] theorem read_list (A : Lists n) (x : Fin n) :
    lists A (tag x) = A[x.val].map tag := by simp [lists,tag]

@[simp] theorem read_source (R : Table n) (x : Fin n) :
    matrix R (tag x) = bits R[x.val] := by simp [matrix,tag]

theorem set_bit (r : Bits n) (x : Fin n) :
    bits (r.set x.val true) = Function.update (bits r) (tag x) true := by
  funext ⟨y,j⟩
  by_cases h : j = 0
  · subst j
    by_cases he : y = x
    · subst y
      simp [bits,tag]
    · simp [bits,tag,he,Ne.symm (Fin.val_ne_of_ne he)]
  · simp [bits,tag,h]

theorem write_source (R : Table n) (x : Fin n) (v : Bits n) :
    matrix (R.set x.val v) = Function.update (matrix R) (tag x) (bits v) := by
  funext ⟨y,j⟩
  by_cases h : j = 0
  · subst j
    by_cases he : y = x
    · subst y
      simp [matrix,tag]
    · simp [matrix,tag,he,Ne.symm (Fin.val_ne_of_ne he)]
  · simp [matrix,tag,h]

def attach (A : Lists n) (a : Edge n) := A.set a.1.val (a.2 :: A[a.1.val])

theorem attach_eq (A : Lists n) (a : Edge n) :
    lists (attach A a) = extend (lists A) (edge a) := by
  funext ⟨y,j⟩
  by_cases h : j = 0
  · subst j
    by_cases he : y = a.1
    · subst y
      simp [lists,attach,extend,tag,edge]
    · simp [lists,attach,extend,tag,edge,he,Ne.symm (Fin.val_ne_of_ne he)]
  · simp [lists,extend,tag,edge,h]

/-- Direct-index worklist. Every branch computes a concrete count as
well as the updated bit row. -/
def visit (A : Lists n) : ℕ → Bits n → List (Fin n) → Bits n × ℕ
  | 0, r, _ => (r,0)
  | _+1, r, [] => (r,0)
  | m+1, r, x::l =>
    if r[x.val] then
      let z := visit A m r l
      (z.1,z.2+2)
    else
      let ys := A[x.val]
      let z := visit A m (r.set x.val true) (ys ++ l)
      (z.1,z.2 + 4 + 2*ys.length)

theorem visit_eq (A : Lists n) (m : ℕ) (r : Bits n) (l : List (Fin n)) :
    flood (lists A) m (bits r) (l.map tag) = (bits (visit A m r l).1,(visit A m r l).2) := by
  induction m generalizing r l with
  | zero => simp [flood,visit]
  | succ m ih =>
    cases l with
    | nil => simp [flood,visit]
    | cons x l =>
      simp only [List.map_cons,flood,visit,read_bit]
      split
      · simp [ih]
      · rw [← set_bit,read_list,← List.map_append,ih]
        simp
end PolynomialVFT.Memory
