import Spanning.UpdateRow

namespace Spanning.Memory.CPU
open Sampling
variable {n L : ℕ}

def dropLoop (L : ℕ) (a : Chain (Vertex n)) (d : Vertex n → ℕ) :
    ℕ → ℕ → Index (Vertex n) → Task (Index (Vertex n))
| 0, _, rows => do
  jump
  pure rows
| k+1, p, rows => do
  let v ← load a.vertex p
  let q ← load a.tail p
  let out ← changeRow L false rows d v
  iterate
  dropLoop L a d k q out

theorem drop_spec (a : Chain (Vertex n)) (d : Vertex n → ℕ)
    (small : ∀ x, d x < 2^L) (k p : ℕ) (rows : Index (Vertex n)) :
    (dropLoop L a d k p rows).val = remove a d k p rows ∧
    (dropLoop L a d k p rows).steps ≤ k*(7*L+32)+1 := by
  induction k generalizing p rows with
  | zero => exact ⟨rfl,by simp [dropLoop,jump]⟩
  | succ k ih =>
    obtain ⟨eq,b⟩ := change_spec false rows d _ (small (a.vertex p))
    have h := ih (a.tail p) (edit false rows d (a.vertex p))
    simp only [dropLoop,remove,seq_val,seq_steps,load,iterate,eq,Nat.succ_mul k]
    exact ⟨h.1,by have := h.2; omega⟩

/-- Store the vertex on a stack before the recursive call. Pop and
prepend it to the destination on return. No transfer copies the tail. -/
def copyLoop (a : Chain (Vertex n)) (labels : Vertex n → Vertex n)
    (dest : Vertex n) (q : ℕ) : ℕ → ℕ → Task (Move (Vertex n))
| 0, _ => do
  jump
  pure ⟨a,q,labels,0,0⟩
| k+1, p => do
  let x ← load a.vertex p
  let tail ← load a.tail p
  iterate
  let frame ← store (fun _ : ℕ => dest) k x
  let z ← copyLoop a labels dest q k tail
  let y ← load frame k
  let r ← add z.mem.last 1
  let v ← store z.mem.vertex r y
  let t ← store z.mem.tail r z.root
  let f ← store z.labels y dest
  iterate
  pure ⟨⟨r,v,t⟩,r,f,z.reads+2,z.writes+3⟩

theorem copy_spec (a : Chain (Vertex n)) (labels : Vertex n → Vertex n)
    (dest : Vertex n) (q k p : ℕ) :
    (copyLoop a labels dest q k p).val = slide a labels dest q k p ∧
      (copyLoop a labels dest q k p).steps = 14*k+1 := by
  induction k generalizing p with
  | zero => exact ⟨rfl,by simp [copyLoop,jump]⟩
  | succ k ih =>
    obtain ⟨eq,c⟩ := ih (a.tail p)
    simp only [copyLoop,slide,seq_val,seq_steps,ret_val,ret_steps,
      iterate,load,store,eq,c,add,push,Function.update_self]
    exact ⟨trivial,by omega⟩

end Spanning.Memory.CPU
