import UniqueShortestPaths.SurfaceGraph

/-! Surface witnesses and both forbidden-system tests on the explicitly
defined geometric domain. The tests remember no auxiliary labels. -/
noncomputable section
namespace UniqueShortestPaths
open Topology Set Surface Pairing
open scoped Classical
universe u v w
variable {J V E X : Type*} {P Q : J → Path V}

namespace Gluing
variable (g : Gluing V)

theorem region_eq (c : g.pairing.Cell) :
    region g.pairing.skeleton (g.pairing.family false) (g.pairing.family true) c =
      g.pairing.cell c := by
  rcases c with (i|i)|e|v <;> rfl

theorem open_sides (c : Bool) (d : Dart g.P) {z : Segment} (hz : z ∈ innerSeg) :
    OneSide (patch (g.pairing.family c)) (g.pairing.edge (.inl d) z) := by
  let _ : TopologicalSpace g.Faces := ⊥
  let _ : DiscreteTopology g.Faces := ⟨rfl⟩
  exact g.pairing.colored_side c d hz

def cells : Cellulation g.colorful g.gray (Dart g.P) g.Space where
  compact := g.realization.compact
  connected := g.realization.connected
  hausdorff := g.realization.hausdorff
  countable := g.realization.secondCountable
  plane := g.realization.plane
  graph := g.pairing.skeleton
  F := g.pairing.family false
  G := g.pairing.family true
  cells x := by simp_rw [g.region_eq]; exact g.pairing.partition x
  left := g.pairing.traversal false g.pairing.mFront g.pairing.face_front g.pairing.nodes_front
  right := g.pairing.traversal true g.pairing.mBack g.pairing.face_back g.pairing.nodes_back
  closing _ := rfl
  colors := g.pairing.disk_interiors false
  grays := g.pairing.disk_interiors true
  weak := g.pairing.disk_weak false
  sides e _ hz := ⟨g.open_sides false e hz,g.open_sides true e hz⟩

theorem cells_directed : g.cells.Directed := by
  refine ⟨⟨g.pairing.atlas,g.pairing.atlas_oriented,?_⟩,fun _ => false,
    g.pairing.follows false g.pairing.mFront g.pairing.face_front g.pairing.nodes_front,
    g.pairing.follows true g.pairing.mBack g.pairing.face_back g.pairing.nodes_back⟩
  intro H h i
  rcases (show H = g.cells.F ∨ H = g.cells.G from h) with rfl|rfl
  · exact g.pairing.face_chart (.inl i)
  exact g.pairing.face_chart (.inr i)

end Gluing

namespace Surface.Cellulation
variable [TopologicalSpace X] (s : Cellulation P Q E X)
include s

theorem pair (h : s.Directed) : Nonempty (Pairing P Q) := by
  let _ : TopologicalSpace J := ⊥
  let _ : DiscreteTopology J := ⟨rfl⟩
  let _ := s.hausdorff
  let _ := s.compact
  exact s.board.extract (s.ordered h)

theorem upair : Nonempty (UPairing P Q) := by
  let _ : TopologicalSpace J := ⊥
  let _ : DiscreteTopology J := ⟨rfl⟩
  let _ := s.hausdorff
  let _ := s.compact
  exact s.board.extractU s.unordered

theorem exclusion [Fintype V] (h : s.Directed) (hd : range P ≠ range Q) {T : Set (Path V)}
    (hs : Subsystem T (range P) ∨ Subsystem T (range Q)) : ¬ SetStrong T := by
  let _ := s.compact
  let _ := s.weak.finite
  let _ := Fintype.ofFinite J
  exact theorem_1_8 (s.pair h).some hd hs

end Surface.Cellulation

variable {I : Type u} {W : Type v}

def AvoidsCells (S : Set (Path W)) :=
  ∀ (K U E X : Type w) [TopologicalSpace X] (A B : K → Path U) (q : Cellulation A B E X),
    q.Directed → range A ≠ range B → ∀ f : U → W, imagePaths A f ≠ imagePaths B f →
      ¬ Subsystem S (imagePaths A f) ∧ ¬ Subsystem S (imagePaths B f)

def AvoidsUCells (S : Set (Path W)) :=
  ∀ (K U E X : Type w) [TopologicalSpace X] (A B : K → Path U) (_ : Cellulation A B E X),
    saturate (range A) ≠ saturate (range B) →
    ∀ f : U → W, saturate (imagePaths A f) ≠ saturate (imagePaths B f) →
      ¬ USubsystem S (imagePaths A f) ∧ ¬ USubsystem S (imagePaths B f)

variable [Fintype W] [Fintype I]

theorem directed_cells (R : I → Path W) :
    Strong R ↔ (∀ i, (R i).Simple) ∧ Consistent R ∧
      AvoidsCells.{v,max u v} (range R) := by
  constructor
  · intro h
    obtain ⟨hs,hc⟩ := strong_regular h
    refine ⟨hs,hc,?_⟩
    intro K U E X tx A B q hd _ f hne
    let _ := q.compact
    let _ := q.weak.finite
    let _ := Fintype.ofFinite K
    exact forward_1_10 (q.pair hd).some f ((strong_range R).mpr h) hne
  rintro ⟨hs,hc,ha⟩
  by_contra hn
  obtain ⟨g,f,hd,hne,hsub⟩ := reverse_1_10 hs hc hn
  exact (ha g.Faces g.Vertices (Dart g.P) g.Space _ _ g.cells g.cells_directed hd f hne).1
    (Subsystem.refl.subset hsub)

theorem undirected_cells (R : I → Path W) :
    UndirectedStrong R ↔ (∀ i, (R i).Simple) ∧ Consistent (both R) ∧
      AvoidsUCells.{v,max u v} (range R) := by
  constructor
  · intro h
    obtain ⟨hs,hc⟩ := strong_regular ((corollary_1_15 R).mp h)
    refine ⟨fun i => hs (false,i),hc,?_⟩
    intro K U E X tx A B q _ f hne
    let _ := q.compact
    let _ := q.weak.finite
    let _ := Fintype.ofFinite K
    exact forward_1_13 q.upair.some f ((u_range R).mpr h) hne
  rintro ⟨hs,hc,ha⟩
  by_contra hn
  obtain ⟨g,f,hd,hne,hsub⟩ := reverse_1_13 hs hc hn
  exact (ha g.Faces g.Vertices (Dart g.P) g.Space _ _ g.cells hd f hne).1
    (USubsystem.refl.choose hsub)

end UniqueShortestPaths
