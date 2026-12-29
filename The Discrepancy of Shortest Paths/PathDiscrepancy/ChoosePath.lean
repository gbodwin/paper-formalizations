import PathDiscrepancy.Geodesic

/-! Theorem 1.5. Minimum-cost selection with the empty list denoting
an absent candidate. Only comparisons and additions of input costs. -/
namespace PathDiscrepancy.Search
open Ordered
variable {V R : Type*} [CommRing R] [LinearOrder R]

def better (w : V → V → R) (p q : List V) :=
  if p = [] then q else if q = [] then p else if cost w p ≤ cost w q then p else q

def pick (w : V → V → R) (ps : List (List V)) := ps.foldr (better w) []

variable {p q : List V} {w : V → V → R} {ps : List (List V)}

theorem picked (h : pick w ps ≠ []) : pick w ps ∈ ps := by
  induction ps with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    change better w x (pick w xs) ≠ [] at h
    change better w x (pick w xs) ∈ x::xs
    unfold better at *
    split_ifs at h ⊢ <;> simp_all

theorem dominates (w : V → V → R) (hp : p ∈ ps) (live : p ≠ []) :
    pick w ps ≠ [] ∧ cost w (pick w ps) ≤ cost w p := by
  induction ps with
  | nil => simp at hp
  | cons x xs ih =>
    change better w x (pick w xs) ≠ [] ∧ cost w (better w x (pick w xs)) ≤ cost w p
    unfold better
    rcases List.mem_cons.mp hp with rfl|m
    · split_ifs <;> grind
    obtain ⟨ne,le⟩ := ih m
    split_ifs <;> grind

variable [DecidableEq V] {a : V → V → Prop} [DecidableRel a] {s t : V}

def offer (a : V → V → Prop) [DecidableRel a] (x : V) : List V → List V
  | [] => []
  | y::ys => if a x y then x::y::ys else []

def choices (a : V → V → Prop) [DecidableRel a] (s t : V) (T : List (List V)) :=
  (if s = t then [s] else []) :: T.map (offer a s)

def advance (a : V → V → Prop) [DecidableRel a] (w : V → V → R)
    (t : V) (T : List (List V)) (s : V) := pick w (choices a s t T)

def layer (a : V → V → Prop) [DecidableRel a] (w : V → V → R)
    (L : List V) (t : V) : ℕ → List (List V)
  | 0 => []
  | h+1 =>
    let T := layer a w L t h
    L.map (advance a w t T)

theorem layer_length (w : V → V → R) (L : List V) (h : ℕ) :
    (layer a w L t h).length ≤ L.length := by
  cases h <;> simp [layer]

end PathDiscrepancy.Search
