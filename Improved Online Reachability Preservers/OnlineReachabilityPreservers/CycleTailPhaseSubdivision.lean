import OnlineReachabilityPreservers.CycleTailSubdivisionCoordinates
import OnlineReachabilityPreservers.SevenCycleThreePathPhases

/-! Transport safe phases along the consecutive-edge subdivisions of a cycle-and-tail graph. -/
set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

/-- The phase data used by a local mask before embedding it into an incidence system. -/
structure SevenSparsePhases {V : Type*} [Fintype V] (G : SimpleGraph V) where
  mask : Fin 7 → Finset V
  safe : ∀ a, HasAtMostOneNeighbor G.Adj (mask a)
  edgeBound : ∀ {x y}, G.Adj x y →
    7*((univ : Finset (Fin 7)).filter (fun a => x ∈ mask a ∧ y ∈ mask a)).card ≤ 3*7
  mass : (3*7)*Fintype.card V ≤ 5*(∑ a, (mask a).card)

/-- An oriented edge is covered in every phase, and each nonempty endpoint
pattern occurs in at most three phases. -/
def SevenPhasesBalanced {V : Type*} (mask : Fin 7 → Finset V) (u v : V) : Prop :=
  (∀ a, u ∈ mask a ∨ v ∈ mask a) ∧
  ∀ pattern : Fin 3,
    7*((univ : Finset (Fin 7)).filter (fun a =>
      retainedEdgePattern (u ∈ mask a) (v ∈ mask a) pattern)).card ≤ 3*7

noncomputable def SevenSparsePhases.map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (phase : SevenSparsePhases G)
    (labels : V ≃ W) (adj : ∀ x y, G.Adj x y ↔ H.Adj (labels x) (labels y)) :
    SevenSparsePhases H where
  mask a := (phase.mask a).map labels.toEmbedding
  safe := by
    intro a x y z hx hy hz xy xz
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
    exact congrArg labels (phase.safe a hu hv hw
      (xy.imp (adj u v).mpr (adj v u).mpr) (xz.imp (adj u w).mpr (adj w u).mpr))
  edgeBound := by
    intro x y edge
    obtain ⟨u, rfl⟩ := labels.surjective x
    obtain ⟨v, rfl⟩ := labels.surjective y
    convert phase.edgeBound ((adj u v).mpr edge) using 2
    apply congrArg Finset.card
    ext a
    simp
  mass := by
    simpa only [card_map, ← Fintype.card_congr labels] using phase.mass

theorem SevenSparsePhases.map_balanced {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (phase : SevenSparsePhases G)
    (labels : V ≃ W) (adj : ∀ x y, G.Adj x y ↔ H.Adj (labels x) (labels y))
    {u v : V} (balanced : SevenPhasesBalanced phase.mask u v) :
    SevenPhasesBalanced (phase.map labels adj).mask (labels u) (labels v) := by
  constructor
  · intro a
    simpa [SevenSparsePhases.map] using balanced.1 a
  · intro p
    convert balanced.2 p using 2
    apply congrArg Finset.card
    ext a
    simp [SevenSparsePhases.map]

/-- Subdivide a covered, balanced edge while leaving the other old coordinates in place. -/
noncomputable def SevenSparsePhases.subdivide {V : Type*} [Fintype V]
    {G : SimpleGraph V} (phase : SevenSparsePhases G) {u v : V} (edge : G.Adj u v)
    (balanced : SevenPhasesBalanced phase.mask u v) :
    SevenSparsePhases (subdivideEdgeByThree G u v) where
  mask a := subdivisionMask u v (phase.mask a)
  safe a := subdivisionMask_degreeOne edge (phase.safe a)
  edgeBound := by
    intro x y adj
    convert subdivisionMask_preserves_edge_probability phase.mask balanced.1 balanced.2
      (fun {_ _} old => phase.edgeBound old) adj using 2
    apply congrArg Finset.card
    ext a
    simp
  mass := subdivisionMask_preserves_phase_mass phase.mask balanced.1 phase.mass

theorem SevenSparsePhases.subdivide_first_balanced {V : Type*} [Fintype V]
    {G : SimpleGraph V} (phase : SevenSparsePhases G) {u v : V} (edge : G.Adj u v)
    (balanced : SevenPhasesBalanced phase.mask u v) :
    SevenPhasesBalanced (phase.subdivide edge balanced).mask (.inl u) (.inr 0) :=
  subdivisionMask_path_edge_is_balanced phase.mask balanced.1 balanced.2 0

theorem SevenSparsePhases.subdivide_old_balanced {V : Type*} [Fintype V]
    {G : SimpleGraph V} (phase : SevenSparsePhases G) {u v : V} (edge : G.Adj u v)
    (balanced : SevenPhasesBalanced phase.mask u v)
    {x y : V} (other : SevenPhasesBalanced phase.mask x y) :
    SevenPhasesBalanced (phase.subdivide edge balanced).mask (.inl x) (.inl y) := by
  constructor
  · intro a
    simpa [SevenSparsePhases.subdivide] using other.1 a
  · intro pattern
    rw [show (phase.subdivide edge balanced).mask =
        (fun a => subdivisionMask u v (phase.mask a)) from rfl,
      subdivisionMask_old_edge_pattern_count]
    exact other.2 pattern

namespace SourceAudit

/-- Pull the phase construction back to consecutive coordinates after subdivision. -/
noncomputable def cycleTailSubdividedPhases {n : ℕ} (atEdge : Fin n) (attachment : Fin (n+1))
    (nondegenerate : 2 ≤ attachment.val)
    (phase : SevenSparsePhases (cycleTailGraph attachment (by omega)))
    (balanced : SevenPhasesBalanced phase.mask atEdge.castSucc atEdge.succ) :
    SevenSparsePhases (cycleTailGraph (n := n+3) (insertThreeAfter atEdge (.inl attachment))
      (by
        rw [insertThreeAfter_old_val]
        split <;> omega)) :=
  (phase.subdivide (Or.inl rfl) balanced).map (insertThreeAfter atEdge)
    (cycleTailGraph_subdivision_coordinates atEdge attachment nondegenerate)

theorem cycleTailSubdividedPhases_first_balanced {n : ℕ} (atEdge : Fin n)
    (attachment : Fin (n+1)) (nondegenerate : 2 ≤ attachment.val)
    (phase : SevenSparsePhases (cycleTailGraph attachment (by omega)))
    (balanced : SevenPhasesBalanced phase.mask atEdge.castSucc atEdge.succ) :
    SevenPhasesBalanced (cycleTailSubdividedPhases atEdge attachment nondegenerate phase balanced).mask
      (insertThreeAfter atEdge (.inl atEdge.castSucc)) (insertThreeAfter atEdge (.inr 0)) :=
  (phase.subdivide (Or.inl rfl) balanced).map_balanced (insertThreeAfter atEdge)
    (cycleTailGraph_subdivision_coordinates atEdge attachment nondegenerate)
    (phase.subdivide_first_balanced (Or.inl rfl) balanced)

theorem cycleTailSubdividedPhases_old_balanced {n : ℕ} (atEdge : Fin n)
    (attachment : Fin (n+1)) (nondegenerate : 2 ≤ attachment.val)
    (phase : SevenSparsePhases (cycleTailGraph attachment (by omega)))
    (balanced : SevenPhasesBalanced phase.mask atEdge.castSucc atEdge.succ)
    {x y : Fin (n+1)} (other : SevenPhasesBalanced phase.mask x y) :
    SevenPhasesBalanced (cycleTailSubdividedPhases atEdge attachment nondegenerate phase balanced).mask
      (insertThreeAfter atEdge (.inl x)) (insertThreeAfter atEdge (.inl y)) :=
  (phase.subdivide (Or.inl rfl) balanced).map_balanced (insertThreeAfter atEdge)
    (cycleTailGraph_subdivision_coordinates atEdge attachment nondegenerate)
    (phase.subdivide_old_balanced (Or.inl rfl) balanced other)

end SourceAudit
end OnlineReachabilityPreservers
