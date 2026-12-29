import Spanning.ClearLoop

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R : ℕ}

/-- The address space outside the allocated prefix is mathematical
padding. This view is used solely to compare total functions. -/
def paddedView {A : Type} (k : ℕ) (x : A) (f : W L → A) (i : W L) : A :=
  if i.val < k then f i else x

def eraseAll (old : Banks n L) (v : Vertex n) : CPU.Task (Banks n L) :=
  let t := wipe (PairMem.mk old.count old.mass) (enc L 0) (enc L 0) L
  let len := (mul (enc L L) (enc L n)).val
  let f := wipe (PairMem.mk old.atSlot old.pos) v (enc L 0) len
  ⟨⟨t.val.left,t.val.right,f.val.left,f.val.right⟩,1+t.steps+f.steps⟩

def allocated (B : Banks n L) (v : Vertex n) : Banks n L :=
  ⟨paddedView L (enc L 0) B.count,paddedView L (enc L 0) B.mass,
    paddedView (L*n) v B.atSlot,paddedView (L*n) (enc L 0) B.pos⟩

theorem erase_len (h : Limits n L R) :
    (mul (enc L L) (enc L n)).val = L*n := by
  have l := exact_enc (smaller (space h).total (Nat.le_add_left L n))
  have t := exact_enc (within h).1
  rw [mul_eq (by rw [l,t]; exact (space h).entries),l,t]

theorem erase_all (h : Limits n L R) (old : Banks n L) (v : Vertex n) :
    allocated (eraseAll old v).val v = blankBanks L v ∧
    (eraseAll old v).steps ≤ L*(12*n+5)+1 := by
  constructor
  · let a := PairMem.mk old.count old.mass
    let b := PairMem.mk old.atSlot old.pos
    simp only [eraseAll,allocated,blankBanks,erase_len h]
    congr 1
    · funext i
      rw [paddedView]
      split
      next p => exact (wipe_read a _ _ _ i p).1
      next => rfl
    · funext i
      rw [paddedView]
      split
      next p => exact (wipe_read a _ _ _ i p).2
      next => rfl
    · funext i
      rw [paddedView]
      split
      next p => exact (wipe_read b _ _ _ i p).1
      next => rfl
    · funext i
      rw [paddedView]
      split
      next p => exact (wipe_read b _ _ _ i p).2
      next => rfl
  · simp only [eraseAll,erase_len h,wipe_cost]
    have p := Nat.mul_pos h.basic.1 (show 0 < n by have := h.nLarge;omega)
    nlinarith

end Spanning.Memory.Register
