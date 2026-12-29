import Spanning.FiniteBankLive

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L : ℕ}

def editCost (L : ℕ) (ins : Bool) (d : Vertex n → ℕ) (x : Vertex n) : ℕ :=
  let y := enc L (d x)
  if 0 < y.val then 3+(bin y).steps+(if ins then 13 else 19) else 3

theorem edit_cost (L : ℕ) (ins : Bool) (a : Index (Vertex n)) (d : Vertex n → ℕ)
    (x : Vertex n) : editCost L ins d x = (adjust L ins a d x).steps := by
  cases ins <;> simp only [editCost,adjust] <;> split <;> rfl

def insertCost (a : Live (Vertex n)) (d : Vertex n → ℕ) (lo up : W L) : List (Vertex n) → ℕ
| [] => L*(12*n+5)+1
| x::xs => insertCost a d lo up xs + (9+(if (inside a lo up x).val then editCost L true d x else 0))

theorem insert_cost (a : Live (Vertex n)) (base : Vertex n) (d : Vertex n → ℕ)
    (lo up : W L) (xs : List (Vertex n)) :
    insertCost a d lo up xs = (insertSlots a base d lo up xs).steps := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertCost,insertSlots,seq_steps,iterate,test,ih]
    have c : (inside a lo up x).steps = 5 := rfl
    rw [c]
    split
    · rw [edit_cost L true (insertSlots a base d lo up xs).val]
      omega
    · rw [ret_steps]

def resetCost (L : ℕ) (a : Live (Vertex n)) (d : Vertex n → ℕ) (o : Order n) (b : ℕ) :=
  let lo := power L b
  2+insertCost a d lo (plus lo lo) o.listed

theorem reset_cost (L : ℕ) (a : Live (Vertex n)) (d : Vertex n → ℕ) (o : Order n) (b : ℕ) :
    resetCost L a d o b = (resetSlots L a d o b).steps := by
  simp only [resetCost,resetSlots,insert_cost a o.base]

def eraseCost (c : Chain (Vertex n)) (d : Vertex n → ℕ) : ℕ → W L → ℕ
| 0, _ => 1
| k+1, p =>
  2+(editCost L false d (c.vertex p.val)+(3+eraseCost c d k (enc L (c.tail p.val))))

theorem erase_cost (c : Chain (Vertex n)) (d : Vertex n → ℕ) (k : ℕ) (p : W L)
    (a : Index (Vertex n)) : eraseCost c d k p = (removeSlots L c d k p a).steps := by
  induction k generalizing p a with
  | zero => rfl
  | succ k ih =>
    simp only [eraseCost,removeSlots,← ih,edit_cost L false a]

def groupCost (L : ℕ) (m : Memory.Table (Vertex n)) (d : Vertex n → ℕ)
    (active : Bool) (i : Vertex n) :=
  if active then 3+eraseCost m.mem d (enc L (m.count i)).val (enc L (m.head i)) else 1

theorem group_cost (L : ℕ) (m : Memory.Table (Vertex n)) (d : Vertex n → ℕ)
    (active : Bool) (i : Vertex n) (a : Index (Vertex n)) :
    groupCost L m d active i = (removeGroup L m d active i a).steps := by
  cases active <;> simp [groupCost,removeGroup,← erase_cost]

end Spanning.Memory.Register
