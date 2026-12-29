import UniqueShortestPaths.Recover

/-! Obstruction tests with arbitrary attaching maps. The two
orientations of a gray boundary are distinguished only in the
directed formulation. -/
noncomputable section
namespace UniqueShortestPaths
open Set Topology Surface
open scoped Classical
universe u v w
variable {I : Type u} {W : Type v}

def AvoidsDirectedSurfaces (S : Set (Path W)) :=
  ∀ (K U E X : Type w) [TopologicalSpace X] (A B : K → Path U) (q : Decomposition K U E X),
    q.Directed A B → range A ≠ range B → ∀ f : U → W, imagePaths A f ≠ imagePaths B f →
      ¬ Subsystem S (imagePaths A f) ∧ ¬ Subsystem S (imagePaths B f)

def AvoidsUndirectedSurfaces (S : Set (Path W)) :=
  ∀ (K U E X : Type w) [TopologicalSpace X] (A B : K → Path U) (q : Decomposition K U E X),
    q.Unoriented A B → saturate (range A) ≠ saturate (range B) →
    ∀ f : U → W, saturate (imagePaths A f) ≠ saturate (imagePaths B f) →
      ¬ USubsystem S (imagePaths A f) ∧ ¬ USubsystem S (imagePaths B f)

theorem geometry_1_8 {K U E X : Type*} [TopologicalSpace X] [Fintype U]
    {A B : K → Path U} (q : Decomposition K U E X) (h : q.Directed A B)
    (hd : range A ≠ range B) {T : Set (Path U)}
    (hs : Subsystem T (range A) ∨ Subsystem T (range B)) : ¬ SetStrong T :=
  q.obstruction h hd hs

variable [Fintype W] [Fintype I]

theorem geometry_1_10 (R : I → Path W) :
    Strong R ↔ (∀ i, (R i).Simple) ∧ Consistent R ∧
      AvoidsDirectedSurfaces.{v,max u v} (range R) := by
  constructor
  · intro h
    obtain ⟨hs,hc,_⟩ := (directed_cells R).mp h
    exact ⟨hs,hc,fun _ _ _ _ _ _ _ q ho _ f hd => q.directed ho f ((strong_range _).mpr h) hd⟩
  rintro ⟨hs,hc,ha⟩
  by_contra hn
  obtain ⟨g,f,hd,hne,hsub⟩ := reverse_1_10 hs hc hn
  have h := g.ordered_surface
  exact (ha g.Faces g.Vertices (Dart g.P) g.Space _ _ (g.cells.asDecomposition h.1)
    (g.cells.recover h) hd f hne).1 (Subsystem.refl.subset hsub)

theorem geometry_1_13 (R : I → Path W) :
    UndirectedStrong R ↔ (∀ i, (R i).Simple) ∧ Consistent (both R) ∧
      AvoidsUndirectedSurfaces.{v,max u v} (range R) := by
  constructor
  · intro h
    obtain ⟨hs,hc,_⟩ := (undirected_cells R).mp h
    exact ⟨hs,hc,fun _ _ _ _ _ _ _ q ho _ f hd => q.undirected ho f ((u_range _).mpr h) hd⟩
  rintro ⟨hs,hc,ha⟩
  by_contra hn
  obtain ⟨g,f,hd,hne,hsub⟩ := reverse_1_13 hs hc hn
  have h := g.ordered_surface
  have h' := g.cells.recover h
  exact (ha g.Faces g.Vertices (Dart g.P) g.Space _ _ (g.cells.asDecomposition h.1)
    ⟨_,_,h'.2⟩ hd f hne).1 (USubsystem.refl.choose hsub)

end UniqueShortestPaths
end
