import UniqueShortestPaths.DiskCover
import UniqueShortestPaths.Circular

/-! Both implications with source-circle order and all vertices
accounted for. For the forward direction even the larger class of
Cellulation records suffices. The reverse witnesses meet every check. -/
noncomputable section
namespace UniqueShortestPaths
open Topology Set Surface Pairing
open scoped Classical
universe u v w

namespace Surface
variable {X : Type*} [TopologicalSpace X] {S T : Set X} {x : X}

theorem TwoSides.germs (h : TwoSides S T x) : OneSide S x ∧ OneSide T x := by
  have aux (R : Set X)
      (hp : ∀ U, IsOpen U → x ∈ U → ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsConnected (W ∩ R)) :
      OneSide R x := by
    constructor
    · apply mem_closure_iff.mpr
      intro U ho hx
      obtain ⟨W,_,hu,hk⟩ := hp U ho hx
      exact hk.1.mono (inter_subset_inter hu Subset.rfl)
    intro U ho hx
    obtain ⟨W,hw,hu,hk⟩ := hp U ho hx
    obtain ⟨V,hv,hvo,hxv⟩ := mem_nhds_iff.mp hw
    exact ⟨V,W ∩ R,hvo,hxv,hk.2,inter_subset_inter hv Subset.rfl,
      inter_subset_inter hu Subset.rfl⟩
  constructor
  · apply aux
    intro U ho hx
    obtain ⟨W,hw,hu,hk,_⟩ := h.2 U ho hx
    exact ⟨W,hw,hu,hk⟩
  apply aux
  intro U ho hx
  obtain ⟨W,hw,hu,_,hk⟩ := h.2 U ho hx
  exact ⟨W,hw,hu,hk⟩

theorem local_colors_iff : TwoSides S T x ↔ Disjoint S T ∧ OneSide S x ∧ OneSide T x :=
  ⟨fun h => ⟨h.1,h.germs⟩,fun h => twoSides h.1 h.2.1 h.2.2⟩

end Surface

namespace Surface.Cellulation
variable {J U E X : Type*} [TopologicalSpace X] {P Q : J → Path U}
  (q : Cellulation P Q E X)

def Oriented := q.CornersUsed ∧ q.Directed ∧ q.left.InOrder (fun _ => false) ∧
  q.right.InOrder (fun _ => true)

def Unoriented := q.CornersUsed ∧ (∃ rev, q.left.InOrder rev) ∧
  (∃ rev, q.right.InOrder rev)

theorem forget (h : q.Oriented) : q.Unoriented :=
  ⟨h.1,⟨_,h.2.2.1⟩,⟨_,h.2.2.2⟩⟩


end Surface.Cellulation

namespace Gluing
variable {V : Type*} (g : Gluing V)

theorem ordered_surface : g.cells.Oriented :=
  ⟨⟨g.inhabited,g.pairing.covered_vertices⟩,g.cells_directed,
    g.pairing.color_order,g.pairing.reverse_order⟩

end Gluing
variable {I : Type u} {W : Type v}

def AvoidsOriented (S : Set (Path W)) :=
  ∀ (K U E X : Type w) [TopologicalSpace X] (A B : K → Path U) (q : Cellulation A B E X),
    q.Oriented → range A ≠ range B → ∀ f : U → W, imagePaths A f ≠ imagePaths B f →
      ¬ Subsystem S (imagePaths A f) ∧ ¬ Subsystem S (imagePaths B f)

def AvoidsNonoriented (S : Set (Path W)) :=
  ∀ (K U E X : Type w) [TopologicalSpace X] (A B : K → Path U) (q : Cellulation A B E X),
    q.Unoriented → saturate (range A) ≠ saturate (range B) →
    ∀ f : U → W, saturate (imagePaths A f) ≠ saturate (imagePaths B f) →
      ¬ USubsystem S (imagePaths A f) ∧ ¬ USubsystem S (imagePaths B f)

variable [Fintype W] [Fintype I]

theorem surface_1_8 {K U E X : Type*} [TopologicalSpace X] [Fintype U]
    {A B : K → Path U} (q : Cellulation A B E X) (h : q.Oriented)
    (hd : range A ≠ range B) {T : Set (Path U)}
    (hs : Subsystem T (range A) ∨ Subsystem T (range B)) : ¬ SetStrong T :=
  q.exclusion h.2.1 hd hs

theorem surface_1_10 (R : I → Path W) :
    Strong R ↔ (∀ i, (R i).Simple) ∧ Consistent R ∧
      AvoidsOriented.{v,max u v} (range R) := by
  constructor
  · intro h
    obtain ⟨hs,hc,ha⟩ := (directed_cells R).mp h
    exact ⟨hs,hc,fun K U E X _ A B q ho => ha K U E X A B q ho.2.1⟩
  rintro ⟨hs,hc,ha⟩
  by_contra hn
  obtain ⟨g,f,hd,hne,hsub⟩ := reverse_1_10 hs hc hn
  exact (ha g.Faces g.Vertices (Dart g.P) g.Space _ _ g.cells g.ordered_surface hd f hne).1
    (Subsystem.refl.subset hsub)

theorem surface_1_13 (R : I → Path W) :
    UndirectedStrong R ↔ (∀ i, (R i).Simple) ∧ Consistent (both R) ∧
      AvoidsNonoriented.{v,max u v} (range R) := by
  constructor
  · intro h
    obtain ⟨hs,hc,ha⟩ := (undirected_cells R).mp h
    exact ⟨hs,hc,fun K U E X _ A B q _ => ha K U E X A B q⟩
  rintro ⟨hs,hc,ha⟩
  by_contra hn
  obtain ⟨g,f,hd,hne,hsub⟩ := reverse_1_13 hs hc hn
  exact (ha g.Faces g.Vertices (Dart g.P) g.Space _ _ g.cells
    (g.cells.forget g.ordered_surface) hd f hne).1 (USubsystem.refl.choose hsub)

end UniqueShortestPaths
