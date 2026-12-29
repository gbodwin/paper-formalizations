import Spanning.Heap

namespace Spanning.RAM

/-- The stack stores the unaffected sibling's pointer at each descent.
Return the enlarged heap and the number of child fields read. The
new root always has address equal to the final allocation counter. -/
def put (H : Heap) (p x : ℕ) : ℕ → Heap × ℕ
| 0 => (alloc H ⟨true,0,0⟩,0)
| h+1 =>
  let u := H.cells p
  if x%2 = 0 then
    let y := put H u.left (x/2) h
    (alloc y.1 ⟨false,y.1.top,u.right⟩,y.2+2)
  else
    let y := put H u.right (x/2) h
    (alloc y.1 ⟨false,u.left,y.1.top⟩,y.2+2)

theorem put_cost (H : Heap) (p x h : ℕ) :
    (put H p x h).1.top = H.top+(h+1) ∧ (put H p x h).2 = 2*h := by
  induction h generalizing p x with
  | zero => exact ⟨rfl,rfl⟩
  | succ h ih =>
    rw [put]
    dsimp only
    split <;> simp only [alloc,(ih _ _).1,(ih _ _).2] <;> omega

theorem put_extends (H : Heap) (p x h : ℕ) : Extends H (put H p x h).1 := by
  induction h generalizing p x with
  | zero => exact alloc_fresh _ _
  | succ h ih =>
    rw [put]
    dsimp only
    split
    · exact (ih (H.cells p).left _).trans (alloc_fresh ..)
    · exact (ih (H.cells p).right _).trans (alloc_fresh ..)

theorem branch {H : Heap} {x y h : ℕ} {a b : Bits}
    (l : denotes H x a h) (r : denotes H y b h) :
    let J := alloc H ⟨false,x,y⟩
    denotes J J.top (.fork a b) (h+1) := by
  intro J
  rw [denotes,show J.cells J.top = ⟨false,x,y⟩ from alloc_here ..]
  exact ⟨le_rfl,l.mono (alloc_fresh ..),r.mono (alloc_fresh ..)⟩

theorem put_ok {H : Heap} {p h : ℕ} {t : Bits} (rep : denotes H p t h) (x : ℕ) :
    let J := (put H p x h).1
    denotes J J.top (Bits.insertAt h t x).1 h := by
  induction h generalizing p t x with
  | zero =>
    dsimp only [put,Bits.insertAt]
    rw [denotes,alloc_here]
    exact ⟨le_rfl,rfl⟩
  | succ h ih =>
    rw [denotes] at rep
    dsimp only [put,Bits.insertAt]
    split
    · exact branch (ih rep.2.1 (x/2)) (rep.2.2.mono (put_extends ..))
    · exact branch (rep.2.1.mono (put_extends ..)) (ih rep.2.2 (x/2))

end Spanning.RAM
