import Spanning.FiniteBankDrop

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R k : ℕ} {a : Index (Vertex n)} {B : Banks n L} {v : Vertex n}

def decodeBanks (v : Vertex n) (B : Banks n L) : Index (Vertex n) := fun i =>
  if i < L then
    let u := enc L i
    ⟨(B.count u).val,(B.mass u).val,
     fun j => if j < n then B.atSlot (offset n u (enc L j)) else v,
     fun x => (B.pos (offset n u (enc L x.val))).val⟩
  else Packed.empty v

structure Padded (L : ℕ) (v : Vertex n) (a : Index (Vertex n)) : Prop where
  rows : ∀ i, L ≤ i → a i = Packed.empty v
  cols : ∀ i j, n ≤ j → (a i).slot j = v

theorem decode_ok (m : Represents a B) (p : Padded L v a) :
    decodeBanks v B = a := by
  funext i
  by_cases r : i < L
  · obtain ⟨cc,mm,ss,pp⟩ := m i r
    have f : (fun j => if j < n then B.atSlot (offset n (enc L i) (enc L j)) else v) =
        (a i).slot := by
      funext j
      by_cases t : j < n
      · exact (ite_eq_left t).trans (ss j t)
      · exact (ite_eq_right t).trans (p.cols i j (le_of_not_gt t)).symm
    simp only [decodeBanks,r,ite_true,cc,mm,f,funext pp]
  · rw [decodeBanks,ite_eq_right r]
    exact (p.rows i (le_of_not_gt r)).symm

theorem patch_padded (p : Padded L v a) {z : Patch (Vertex n)}
    (r : z.bin < L) (s : z.slot < n) : Padded L v (applyPatch a z) := by
  constructor
  · intro i h
    rw [applyPatch,Function.update_of_ne (show i ≠ z.bin by omega)]
    exact p.rows i h
  · intro i j h
    by_cases t : i = z.bin
    · subst i
      simp only [applyPatch,Function.update_self,Function.update_of_ne (show j ≠ z.slot by omega)]
      exact p.cols _ _ h
    · rw [applyPatch,Function.update_of_ne t]
      exact p.cols _ _ h

theorem edit_padded (h : Limits n L R) (I : Input n) (x : Vertex n)
    (ins : Bool) (p : Padded L v a) (r : Rows a k) (lt : ins = true → k < n) :
    Padded L v (edit ins a I.degree x) := by
  rw [edit]
  split
  · exact p
  next e =>
    have b := (bin_lt h I x e).1
    split
    next t => exact patch_padded p b ((r.counts _).trans_lt (lt t))
    next => exact patch_padded p b (r.positions _ _)

end Spanning.Memory.Register
