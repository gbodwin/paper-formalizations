import Spanning.Stars
import Mathlib.Data.Nat.Find

namespace Spanning
variable {V : Type} {G H : Graph V} {x y : V} {k l : ℕ}

open Classical in
/-- Finite distance, parameterized by a proof of reachability. -/
noncomputable def distance (h : Reach G x y) : ℕ := Nat.find (show ∃ l, Walk G x y l from h)

theorem shortest (h : Reach G x y) : Walk G x y (distance h) := by
  classical
  exact Nat.find_spec (show ∃ l, Walk G x y l from h)

theorem distance_le (h : Reach G x y) (w : Walk G x y l) : distance h ≤ l := by
  classical
  exact Nat.find_min' (show ∃ l, Walk G x y l from h) w

/-- The distance comparison on disconnected pairs is ∞ ≤ ∞, since
an edge subgraph cannot connect a pair disconnected in the input. -/
def DistanceBound (G H : Graph V) (k : ℕ) :=
  H ⊆ G ∧ ∀ x y, (∀ h : Reach G x y, ∃ g : Reach H x y, distance g ≤ k * distance h) ∧
    (¬ Reach G x y → ¬ Reach H x y)

theorem distance_iff : Spanner G H k ↔ DistanceBound G H k := by
  constructor
  · intro s
    refine ⟨s.1,fun x y => ⟨?_,fun no h => no (h.mono s.1)⟩⟩
    intro h
    obtain ⟨m,b,w⟩ := s.2 x y _ (shortest h)
    exact ⟨⟨m,w⟩,(distance_le _ w).trans b⟩
  · intro d
    refine ⟨d.1,fun x y l w => ?_⟩
    obtain ⟨g,b⟩ := (d.2 x y).1 ⟨l,w⟩
    exact ⟨distance g,b.trans (Nat.mul_le_mul_left _ (distance_le _ w)),shortest g⟩

theorem distance_edges : DistanceBound G H k ↔
    H ⊆ G ∧ ∀ e ∈ G, Short H e.1 e.2 k := by
  rw [← distance_iff]
  constructor
  · intro s
    refine ⟨s.1,fun e he => ?_⟩
    simpa [Short] using s.2 e.1 e.2 1 (.edge he)
  · exact fun h => spanner_of_edges h.1 h.2

end Spanning
