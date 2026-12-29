import VeryFaulty.Walk
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
namespace VeryFaulty.Unit
open Finset

variable {V W : Type} {G H : Edges V}
def one : Cost V := fun _ => 1
def Clean (G : Edges V) : Prop := ∀ ⦃x y⦄, (x,y) ∈ G → (y,x) ∉ G

def mapEdge (f : V → W) (e : V × V) := (f e.1,f e.2)

theorem map_inj {f : V → W} (hf : Function.Injective f) : Function.Injective (mapEdge f) := by
  intro x y h
  exact Prod.ext (hf (Prod.mk.inj h).1) (hf (Prod.mk.inj h).2)

def lift [DecidableEq W] (f : V → W) (G : Edges V) := G.image (mapEdge f)

theorem lift_mem [DecidableEq W] {x y : V} (f : V → W) (h : (x,y) ∈ G) :
    (f x,f y) ∈ lift f G := mem_image_of_mem (mapEdge f) h

theorem walk_map {I : Edges W} {s t : V} {d : ℕ} (p : Walk G one s t d) (f : V → W)
    (h : ∀ ⦃x y⦄, (x,y) ∈ G → (f x,f y) ∈ I) : Walk I one (f s) (f t) d := by
  induction p with
  | nil => exact .nil
  | forward _ he ih => exact ih.forward (h he)
  | backward _ he ih => exact ih.backward (h he)

def restrict [DecidableEq W] (f : V → W) (E : Edges W) (G : Edges V) := G.filter fun e => mapEdge f e ∈ E

theorem restrict_card [DecidableEq W] {E : Edges W} {f : V → W} (hf : Function.Injective f) :
    (restrict f E G).card ≤ E.card := by
  apply card_le_card_of_injOn (mapEdge f)
  · exact fun _ he => (mem_filter.mp he).2
  · exact (map_inj hf).injOn

structure Tree where
  V : Type
  L : Type
  [fv : Fintype V]
  [fl : Fintype L]
  [de : DecidableEq V]
  graph : Edges V
  root : V
  leaf : L → V

attribute [instance] Tree.fv Tree.fl Tree.de

def Select (T : Tree) (h B : ℕ) (i : T.L) : Prop :=
  ∃ F ⊆ T.graph, F.card ≤ h ∧ ∃ d ≤ B, Walk (T.graph \ F) one T.root (T.leaf i) d ∧
    ∃ φ, Feasible (T.graph \ F) one φ ∧ φ T.root = 0 ∧ φ (T.leaf i) = d ∧
      ∀ j, j ≠ i → d+2 ≤ φ (T.leaf j)

structure Good (T : Tree) (h B : ℕ) : Prop where
  simple : Clean T.graph
  inj : Function.Injective T.leaf
  choose : ∀ i, Select T h B i

end VeryFaulty.Unit
