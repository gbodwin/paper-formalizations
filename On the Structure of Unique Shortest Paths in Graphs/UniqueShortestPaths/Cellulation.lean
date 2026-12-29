import UniqueShortestPaths.TraceReading
import UniqueShortestPaths.Transitions

/-! An explicit geometric domain. The closed surface is partitioned
into points, open intervals and open face disks. The two families
are indexed by the perfect matching of closing edges. Boundary
traversals are supplied individually, with no pairing of ordinary sides.
Coherent cellular direction is stated on open half-arcs only. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set Pairing
open scoped Classical
variable {J V E X : Type*} [TopologicalSpace X]

def region (s : Skeleton V E X) (F G : J → C(Disk,X)) : (J ⊕ J) ⊕ E ⊕ V → Set X
  | .inl (.inl i) => range (insideOf F i)
  | .inl (.inr i) => range (insideOf G i)
  | .inr (.inl e) => s.edge e '' innerSeg
  | .inr (.inr v) => {s.vertex v}

structure Cellulation (P Q : J → Path V) (E X : Type*) [TopologicalSpace X] where
  compact : CompactSpace X
  connected : ConnectedSpace X
  hausdorff : T2Space X
  countable : SecondCountableTopology X
  plane : Nonempty (ChartedSpace ℂ X)
  graph : Skeleton V E X
  F : J → C(Disk,X)
  G : J → C(Disk,X)
  cells : ∀ x, ∃! c, x ∈ region graph F G c
  left : Traces graph P F
  right : Traces graph Q G
  closing : ∀ i, left.name (.inl i) = right.name (.inl i)
  colors : Interiors F
  grays : Interiors G
  weak : WeakFaces F
  sides : ∀ e z, z ∈ innerSeg →
    OneSide (patch F) (graph.edge e z) ∧ OneSide (patch G) (graph.edge e z)

namespace Cellulation
variable {P Q : J → Path V} (s : Cellulation P Q E X)

def Directed : Prop :=
  (∃ A, OrientedAtlas (X := X) A ∧ ∀ H ∈ ({s.F,s.G} : Set (J → C(Disk,X))),
    ∀ i, ∃ e ∈ A, e.source = range (insideOf H i) ∧
      ∀ z, e (insideOf H i z) = z.val) ∧
  ∃ arrow, s.left.Follows arrow ∧ s.right.Follows arrow

theorem off (e : E) (i : J) (z : OpenDisk) :
    insideOf s.F i z ≠ s.graph.mark e ∧ insideOf s.G i z ≠ s.graph.mark e := by
  have he : s.graph.mark e ∈ region s.graph s.F s.G (.inr (.inl e)) :=
    ⟨signed false 1,(inner_signed _ _).mpr zero_lt_one,rfl⟩
  constructor
  · intro h
    exact Sum.inl_ne_inr ((s.cells _).unique (y₁ := .inl (.inl i)) ⟨z,h⟩ he)
  intro h
  exact Sum.inl_ne_inr ((s.cells _).unique (y₁ := .inl (.inr i)) ⟨z,h⟩ he)

variable [TopologicalSpace J] [DiscreteTopology J]

def board : Board P Q E X where
  F := s.F
  G := s.G
  mark := s.graph.mark
  left := s.left.name
  right := s.right.name
  arc := s.closing
  weak := s.weak
  colorful := s.colors
  gray := s.grays
  front e := (s.sides e _ ((inner_signed false 1).mpr zero_lt_one)).1
  back e := (s.sides e _ ((inner_signed false 1).mpr zero_lt_one)).2
  readF := s.left.reading fun e i z => (s.off e i z).1
  readG := s.right.reading fun e i z => (s.off e i z).2

theorem unordered : s.board.Undirected :=
  ⟨fun e => (s.graph.pole e false,s.graph.pole e true),s.left.unordered,s.right.unordered⟩

theorem ordered (h : s.Directed) : s.board.Directed := by
  let _ := s.hausdorff
  obtain ⟨arrow,hl,hr⟩ := h.2
  exact ⟨fun e => (s.graph.pole e (arrow e),s.graph.pole e (!arrow e)),
    s.left.ordered hl,s.right.ordered hr⟩

end Cellulation
end UniqueShortestPaths.Surface
