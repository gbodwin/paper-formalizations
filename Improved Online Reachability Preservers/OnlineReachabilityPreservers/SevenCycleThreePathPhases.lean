import OnlineReachabilityPreservers.MixedComponentPhaseSelection

/-! Safe phases for a seven-cycle with a three-vertex pendant path. -/
set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- The cycle occupies positions zero through six. Positions seven,
eight, and nine form the path attached at vertex six. -/
def sevenCycleThreePath : SimpleGraph (Fin 10) where
  Adj a b :=
    a.val+1=b.val ∨ b.val+1=a.val ∨
    (a.val=0 ∧ b.val=6) ∨ (b.val=0 ∧ a.val=6)
  symm := ⟨by intro _ _ h; rcases h with p | p | p | p
              · exact Or.inr (Or.inl p)
              · exact Or.inl p
              · exact Or.inr (Or.inr (Or.inr p))
              · exact Or.inr (Or.inr (Or.inl p))⟩
  loopless := ⟨by
    intro a h
    change (a.val+1=a.val ∨ a.val+1=a.val ∨
      (a.val=0 ∧ a.val=6) ∨ (a.val=0 ∧ a.val=6)) at h
    omega⟩

instance (a b : Fin 10) : Decidable (sevenCycleThreePath.Adj a b) := by
  unfold sevenCycleThreePath
  infer_instance

/-- Seven equally weighted phases. Repeating a mask gives it two of the
seven phases. -/
def sevenCycleThreePathMask : Fin 7 → Finset (Fin 10) :=
  ![{0,1,3,4,7,9}, {0,2,3,5,7,9}, {0,2,3,5,7,9}, {1,2,4,6,7,9},
    {0,2,3,6,8,9}, {1,3,5,6,8,9}, {1,3,5,6,8,9}]

theorem sevenCycleThreePathMask_card :
    ∀ phase : Fin 7, (sevenCycleThreePathMask phase).card = 6 := by decide +kernel

theorem sevenCycleThreePathMask_safe :
    ∀ phase : Fin 7, HasAtMostOneNeighbor sevenCycleThreePath.Adj (sevenCycleThreePathMask phase) := by
  unfold HasAtMostOneNeighbor
  decide +kernel

theorem sevenCycleThreePathMask_edge_bound :
    ∀ x y : Fin 10, sevenCycleThreePath.Adj x y →
      7*((univ : Finset (Fin 7)).filter
        (fun a => x ∈ sevenCycleThreePathMask a ∧ y ∈ sevenCycleThreePathMask a)).card ≤ 3*7 := by
  decide +kernel

/-- A cycle edge and the first pendant edge each have at least one
retained endpoint in every phase. Each of the three possible occupancy
patterns occurs in at most three phases. -/
theorem sevenCycleThreePathMask_balanced_edges :
    ∀ x y : Fin 10, (x=0 ∧ y=1) ∨ (x=6 ∧ y=7) →
      (∀ a, x ∈ sevenCycleThreePathMask a ∨ y ∈ sevenCycleThreePathMask a) ∧
      ((univ : Finset (Fin 7)).filter
        (fun a => x ∈ sevenCycleThreePathMask a ∧ y ∉ sevenCycleThreePathMask a)).card ≤ 3 ∧
      ((univ : Finset (Fin 7)).filter
        (fun a => x ∉ sevenCycleThreePathMask a ∧ y ∈ sevenCycleThreePathMask a)).card ≤ 3 ∧
      ((univ : Finset (Fin 7)).filter
        (fun a => x ∈ sevenCycleThreePathMask a ∧ y ∈ sevenCycleThreePathMask a)).card ≤ 3 := by
  decide +kernel

/-- The cycle with its three-vertex pendant path supplies
seven safe phases on any component carrying these coordinates. -/
theorem passiveMask_of_sevenCycleThreePath {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : G.ConnectedComponent} (position : Fin 10 ≃ ↥c.supp)
    (adjacency : ∀ a b, G.Adj (position a).val (position b).val ↔ sevenCycleThreePath.Adj a b) :
    Nonempty (PassiveComponentMasks c) := by
  apply passiveComponentMasks_of_component_coordinates position adjacency 7 (by decide)
    sevenCycleThreePathMask sevenCycleThreePathMask_safe
  · simp [sevenCycleThreePathMask_card]
  · intro x y adjacent
    convert sevenCycleThreePathMask_edge_bound x y adjacent using 2
    apply congrArg Finset.card
    ext a
    simp

end OnlineReachabilityPreservers
