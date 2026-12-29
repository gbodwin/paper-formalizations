import Spanning.FinitePadLoop

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap} {B : Banks n L}

structure Cells (n L : ℕ) where
  names : Vertex n → Vertex n
  table : Memory.Table (Vertex n)
  rows : Banks n L

def view (v : Vertex n) (s : Cells n L) : Live (Vertex n) :=
  ⟨s.names,s.table,decodeBanks v s.rows⟩

theorem decode_rep (v : Vertex n) (B : Banks n L) : Represents (decodeBanks v B) B := by
  intro i row
  simp only [decodeBanks,row,ite_true]
  exact ⟨trivial,trivial,fun j hj => (ite_eq_left hj).symm,fun _ => trivial⟩

theorem decode_pad (v : Vertex n) (B : Banks n L) : Padded L v (decodeBanks v B) := by
  constructor
  · intro i hi
    simp [decodeBanks,not_lt.mpr hi]
  · intro i j hj
    by_cases e : i < L <;> simp [decodeBanks,e,not_lt.mpr hj,Packed.empty]

def refillCells (L : ℕ) (a : Live (Vertex n)) (d : Vertex n → ℕ) (o : Order n) (b : ℕ) :
    Cells n L := ⟨a.names,a.table,reindex L a d o b⟩

theorem refill_view (h : Limits n L R) (z : Tags L a) (I : Input n) (o : Order n) (le : b ≤ L) :
    view o.base (refillCells L a I.degree o b) = (resetSlots L a I.degree o b).val := by
  rw [view,refillCells]
  dsimp only
  rw [reindex_exact h z I o le]
  rfl

def subtractBoth (m : Memory.Table (Vertex n)) (d : Vertex n → ℕ)
    (l u : Bool) (x y : Vertex n) (r : Banks n L) :=
  eraseCluster m d u y (eraseCluster m d l x r)

theorem subtract_both (h : Limits n L R) (v : Vertex n) (s : Cells n L)
    (z : Safe (view v s) H b L f) (I : Input n)
    (l u : Bool) (x y : Vertex n) :
    decodeBanks v (subtractBoth s.table I.degree l u x y s.rows) =
      (Register.join (view v s) I.degree L l u x y).val.index := by
  let a := view v s
  have d : ∀ w, I.degree w < 2^L := fun w => (I.degree_small w).trans_le h.basic.2.2.1
  have ok : Rows (removeGroup L a.table I.degree l x a.index).val n := by
    rw [remove_group h z I l x z.live.rows,(subtract_spec _ _ d _ _ _).1]
    exact drop_rows _ _ _ _ z.live.rows
  have p : Padded L v (removeGroup L a.table I.degree l x a.index).val := by
    rw [remove_group h z I l x z.live.rows,(subtract_spec _ _ d _ _ _).1]
    exact drop_padded h I _ _ _ (decode_pad v s.rows) z.live.rows
  exact erase_exact h z I u y ok
    (erase_cluster h I l x z.live.rows (decode_rep v s.rows)) p

end Spanning.Memory.Register
