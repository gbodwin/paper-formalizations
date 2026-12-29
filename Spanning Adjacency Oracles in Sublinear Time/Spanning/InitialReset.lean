import Spanning.ClearBanks

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R : ℕ}

def cleanFill (old : Banks n L) (a : Live (Vertex n)) (base : Vertex n)
    (d : Vertex n → ℕ) (lo up : W L) : List (Vertex n) → CPU.Task (Banks n L)
| [] =>
  let z := eraseAll old base
  ⟨allocated z.val base,z.steps⟩
| x::xs =>
  let t := cleanFill old a base d lo up xs
  if (inside a lo up x).val then
    ⟨editBanks true t.val d x,t.steps+(9+editCost L true d x)⟩
  else ⟨t.val,t.steps+9⟩

theorem clean_fill (h : Limits n L R) (old : Banks n L) (a : Live (Vertex n)) (v : Vertex n)
    (d : Vertex n → ℕ) (lo up : W L) (xs : List (Vertex n)) :
    let t := cleanFill old a v d lo up xs
    t.val = fillBanks a v d lo up xs ∧ t.steps ≤ insertCost a d lo up xs := by
  induction xs with
  | nil => exact erase_all h old v
  | cons x xs ih =>
    obtain ⟨e,c⟩ := ih
    simp only [cleanFill,fillBanks,insertCost,e]
    split <;> (exact ⟨rfl,Nat.add_le_add c le_rfl⟩)

def refresh (old : Banks n L) (a : Live (Vertex n)) (d : Vertex n → ℕ) (o : Order n)
    (b : ℕ) : CPU.Task (Cells n L) :=
  let lo := power L b
  let t := cleanFill old a o.base d lo (plus lo lo) o.listed
  ⟨⟨a.names,a.table,t.val⟩,2+t.steps⟩

theorem refresh_ok (h : Limits n L R) (old : Banks n L) (a : Live (Vertex n)) (d : Vertex n → ℕ)
    (o : Order n) (b : ℕ) :
    (refresh old a d o b).val = refillCells L a d o b ∧
    (refresh old a d o b).steps ≤ resetCost L a d o b := by
  let lo := power L b
  obtain ⟨e,c⟩ := clean_fill h old a o.base d lo (plus lo lo) o.listed
  exact ⟨congrArg (Cells.mk a.names a.table) e,Nat.add_le_add le_rfl c⟩

end Spanning.Memory.Register
