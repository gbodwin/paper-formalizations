import Spanning.Scalar

namespace Spanning.Memory.CPU
open RAM
variable {n : ℕ}

def newNode (H : Heap) (x : Node) : Task Heap := do
  let p ← add H.top 1
  let b ← store (fun i => (H.cells i).bit) p x.bit
  let l ← store (fun i => (H.cells i).left) p x.left
  let r ← store (fun i => (H.cells i).right) p x.right
  pure ⟨p,fun i => ⟨b i,l i,r i⟩⟩

theorem new_node (H : Heap) (x : Node) :
    (newNode H x).val = alloc H x ∧ (newNode H x).steps = 4 := by
  refine ⟨?_,rfl⟩
  simp only [newNode,seq_val,add,store,ret_val,alloc,Heap.mk.injEq,true_and]
  funext i
  by_cases e : i = H.top+1
  · subst i; simp
  · simp [e]

def evenBit (x : ℕ) : Task Bool := ⟨decide (x%2 = 0),1⟩
def half (x : ℕ) : Task ℕ := ⟨x/2,1⟩
def times (x y : ℕ) : Task ℕ := ⟨x*y,1⟩

/-- Save a direction and the untouched sibling's address at each level.
The stack slot is indexed by the remaining height. -/
def insert (H : Heap) (p x : ℕ) : ℕ → Task Heap
| 0 => do
  jump
  newNode H ⟨true,0,0⟩
| h+1 => do
  let l ← load (fun i => (H.cells i).left) p
  let r ← load (fun i => (H.cells i).right) p
  let d ← evenBit x
  let y ← half x
  let toLeft ← test d
  let a ← store (fun _ : ℕ => false) h toLeft
  let b ← store (fun _ : ℕ => 0) h (if toLeft then r else l)
  iterate
  let t ← insert H (if toLeft then l else r) y h
  let u ← load a h
  let v ← load b h
  iterate
  if ← test u then newNode t ⟨false,t.top,v⟩ else newNode t ⟨false,v,t.top⟩

theorem insert_spec (H : Heap) (p x h : ℕ) :
    (insert H p x h).val = (put H p x h).1 ∧ (insert H p x h).steps = 20*h+5 := by
  induction h generalizing p x with
  | zero => exact ⟨(new_node _ _).1,rfl⟩
  | succ h ih =>
    have l := ih (H.cells p).left (x/2)
    have r := ih (H.cells p).right (x/2)
    by_cases left : x%2 = 0
    · simp only [insert,put,seq_val,seq_steps,load,store,evenBit,half,test,iterate,
        Function.update_self,decide_eq_true_eq,left,ite_true,l.1,l.2,
        (new_node _ _).1,(new_node _ _).2]
      exact ⟨trivial,by omega⟩
    · simp only [insert,put,seq_val,seq_steps,load,store,evenBit,half,test,iterate,
        Function.update_self,decide_eq_true_eq,left,ite_false,r.1,r.2,
        (new_node _ _).1,(new_node _ _).2]
      exact ⟨trivial,by omega⟩

def install (H : Heap) (height : ℕ) (e : Edge n) : Task Heap := do
  let m ← times n e.2.val
  let a ← add e.1.val m
  insert H H.top a height

theorem install_spec (H : Heap) (e : Edge n) :
    (install H (height n) e).val = update H (some e) ∧
      (install H (height n) e).steps ≤ 20*(height n+1) := by
  obtain ⟨eq,u⟩ := insert_spec H H.top (Spanning.address e) (height n)
  exact ⟨eq,show 1+(1+(insert H H.top (Spanning.address e) (height n)).steps) ≤ _ by omega⟩

end Spanning.Memory.CPU
