import Spanning.PortPacking

namespace Spanning.Lower
open Finset

structure Matching (V : Type) (s : ℕ) where
  mate : PortPair V s → PortPair V s
  inv : ∀ x, mate (mate x) = x
  ne : ∀ x, x ≠ mate x

namespace Matching
variable {n s : ℕ} {V : Type} (rank : PortPair V s ↪ ℕ) (M : Matching V s)

abbrev Rep := {x : PortPair V s // rank x < rank (M.mate x)}

def select (x : PortPair V s) : M.Rep rank :=
  if h : rank x < rank (M.mate x) then ⟨x,h⟩
  else ⟨M.mate x,by
    rw [M.inv]
    exact lt_of_le_of_ne (le_of_not_gt h) (fun e => M.ne x (rank.injective e.symm))⟩

def packed : Packed V (M.Rep rank) s where
  src e := e.val
  dst e := (M.mate e.val).1
  inj := Subtype.val_injective

theorem select_mate (x : PortPair V s) : M.select rank (M.mate x) = M.select rank x := by
  apply Subtype.ext
  by_cases h : rank x < rank (M.mate x)
  · simp [select,M.inv,h,not_lt_of_ge h.le]
  · have k : rank (M.mate x) < rank x :=
      lt_of_le_of_ne (le_of_not_gt h) (fun e => M.ne x (rank.injective e.symm))
    simp [select,M.inv,h,k]

theorem select_rep (e : M.Rep rank) : M.select rank e.val = e := by
  simp [select,e.property]

def pairs : M.Rep rank × Bool ≃ PortPair V s where
  toFun u := if u.2 then M.mate u.1.val else u.1.val
  invFun x := (M.select rank x,decide (rank (M.mate x) < rank x))
  left_inv := by
    rintro ⟨e,b⟩
    cases b <;> simp [M.inv,M.select_mate,M.select_rep,e.property,not_lt_of_ge e.property.le]
  right_inv x := by
    rcases lt_or_gt_of_ne (show rank x ≠ rank (M.mate x) from
      fun e => M.ne x (rank.injective e)) with h|h
    · simp [select,h,not_lt_of_ge h.le]
    · simp [select,h,not_lt_of_ge h.le,M.inv]

theorem wires [Fintype V] :
    Fintype.card (M.Rep rank)*2 = Fintype.card V*(s*s) := by
  simpa only [PortPair,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using
    Fintype.card_congr (M.pairs rank)

def read (L : Bundle V s ≃ Vertex n) (x : PortPair V s) :=
  (M.packed rank).wire L (M.select rank x)

theorem read_same (L : Bundle V s ≃ Vertex n) (N : Matching V s) (x : PortPair V s)
    (same : M.mate x = N.mate x) :
    M.read rank L x = N.read rank L x := by
  by_cases h : rank x < rank (N.mate x)
  · simp [read,packed,Packed.wire,select,same,h]
  · have u : M.mate (N.mate x) = x := by rw [← same,M.inv]
    simp [read,packed,Packed.wire,select,same,h,u,N.inv]

end Matching
end Spanning.Lower
