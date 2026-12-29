import Spanning.CPULinks
import Spanning.CPUFill

namespace Spanning.Memory.CPU
open Sampling
variable {n L : ℕ}

def relocate (a : Live (Vertex n)) (i j : Vertex n) : Task (Move (Vertex n) × Table (Vertex n)) := do
  let h ← load a.table.head i
  let t ← load a.table.head j
  let c ← load a.table.count i
  let d ← load a.table.count j
  let z ← copyLoop a.table.mem a.names j t c h
  let r ← store a.table.head j z.root
  let total ← add d c
  let s ← store a.table.count j total
  pure (z,⟨z.mem,r,s⟩)

theorem relocate_spec (a : Live (Vertex n)) (i j : Vertex n) :
    let z := move a.table a.names i j
    (relocate a i j).val = (z,amend a.table i j z) ∧
    (relocate a i j).steps = 14*a.table.count i+8 := by
  obtain ⟨eq,le⟩ := copy_spec a.table.mem a.names j (a.table.head j)
    (a.table.count i) (a.table.head i)
  simp only [relocate,move,seq_val,seq_steps,ret_val,ret_steps,load,add,store,eq,le]
  exact ⟨rfl,by omega⟩

def subtractRow (L : ℕ) (m : Table (Vertex n)) (d : Vertex n → ℕ)
    (active : Bool) (i : Vertex n) (rows : Index (Vertex n)) : Task (Index (Vertex n)) := do
  if ← test active then
    let c ← load m.count i
    let p ← load m.head i
    dropLoop L m.mem d c p rows
  else pure rows

theorem subtract_spec (m : Table (Vertex n)) (d : Vertex n → ℕ) (small : ∀ x, d x < 2^L)
    (active : Bool) (i : Vertex n) (rows : Index (Vertex n)) :
    let z := subtractRow L m d active i rows
    z.val = dropOne m d active i rows ∧
      z.steps ≤ (if active then m.count i else 0)*(7*L+32)+4 := by
  cases active with
  | false => exact ⟨rfl,by simp [subtractRow,test]⟩
  | true =>
    obtain ⟨eq,h⟩ := drop_spec m.mem d small (m.count i) (m.head i) rows
    simp only [subtractRow,test,seq_val,seq_steps,ite_true,load,dropOne,eq]
    exact ⟨trivial,by omega⟩


end Spanning.Memory.CPU
