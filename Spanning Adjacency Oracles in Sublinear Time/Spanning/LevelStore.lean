import Spanning.PairGrow

namespace Spanning.Levels
open Finset PairSet
variable {n : ℕ}

def store : List (Edge n) → Memory.CPU.Task RAM.Heap
| [] => ⟨RAM.nilHeap,4⟩
| e::es =>
  let q := store es
  let t := addKey q.val e
  ⟨t.val,q.steps+t.steps+9⟩

theorem store_ok (es : List (Edge n)) :
    Encodes (store es).val es.toFinset ∧
    (store es).steps ≤ es.length*(25*height n+33)+4 := by
  induction es with
  | nil => exact ⟨empty_encodes n,by simp [store]⟩
  | cons e es ih =>
    have k := key_cost (store es).val e
    rw [store,List.length_cons,List.toFinset_cons,Nat.succ_mul]
    dsimp only
    exact ⟨ih.1.add _,by omega⟩

end Spanning.Levels
