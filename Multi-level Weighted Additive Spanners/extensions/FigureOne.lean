import MLWAS
namespace MLWAS.FigureOne
open Finset

/-- Vertex (row,column) has number 5*row+column, both coordinates zero-based.
    Each pair is an undirected edge written smaller endpoint first. -/
abbrev E := ℕ × ℕ

def grid : Finset E :=
  ((range 25).filter (fun v => v % 5 < 4)).image (fun v => (v,v+1)) ∪
  (range 20).image (fun v => (v,v+5))

def inner : Finset E :=
  grid.filter fun e => e.1 ∈ ({6,7,8,11,12,13,16,17,18}:Finset ℕ) ∧
    e.2 ∈ ({6,7,8,11,12,13,16,17,18}:Finset ℕ)

def top : Finset E :=
  {(6,12),(7,11),(7,13),(8,12),(11,17),(12,16),(12,18),(13,17),(12,13)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem counts : grid.card = 40 ∧ inner.card = 12 ∧ top.card = 9 ∧
    (grid ∩ top).card = 1 := by decide +kernel

theorem figure : top.card + grid.card ≤ inner.card + grid.card ∧
    (grid ∪ top).card = 48 ∧ (grid ∪ inner).card = 40 ∧
    top.card + (grid ∪ top).card = 57 ∧ inner.card + (grid ∪ inner).card = 52 := by
  obtain ⟨a,b,c,d⟩ := counts
  have e := card_union_add_card_inter grid top
  have f : inner ⊆ grid := filter_subset _ _
  rw [union_eq_left.mpr f]
  omega

/-- The union can be strictly suboptimal given the illustrated validity
    assumptions. Only the comparator's feasibility is needed. -/
theorem comparison (P : Problem E) (lo : Valid P 0 grid) (hi : Valid P 1 inner)
    (picked : Valid P 1 top) :
    ∃ A B, Feasible P 2 A ∧ Feasible P 2 B ∧ cost 2 A = 57 ∧ cost 2 B = 52 ∧
      cost 2 B < cost 2 A := by
  let f := fun i : ℕ => if i = 0 then grid else top
  let g := fun i : ℕ => if i = 0 then grid else inner
  have a : Feasible P 2 (rounding 2 f) := round_valid (P:=P) (L:=2) (f:=f) (by
    intro i h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact lo
    · exact picked)
  have b : Feasible P 2 (rounding 2 g) := round_valid (P:=P) (L:=2) (f:=g) (by
    intro i h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact lo
    · exact hi)
  refine ⟨_,_,a,b,?_⟩
  have h (t : ℕ → Finset E) : cost 2 (rounding 2 t) = (t 1).card + (t 0 ∪ t 1).card := by
    simp [cost,rounding,show depth 2 = 2 by decide,first,propagate,show range 2 = {0,1} by decide,filter_insert,filter_singleton]
    rw [Nat.add_comm]
    apply congrArg (fun s : Finset E => (t 1).card + s.card)
    ext e
    simp
  rw [h,h]
  change top.card + (grid ∪ top).card = 57 ∧ inner.card + (grid ∪ inner).card = 52 ∧
    inner.card + (grid ∪ inner).card < top.card + (grid ∪ top).card
  obtain ⟨_,_,_,u,v⟩ := figure
  exact ⟨u,v,by omega⟩
end MLWAS.FigureOne
