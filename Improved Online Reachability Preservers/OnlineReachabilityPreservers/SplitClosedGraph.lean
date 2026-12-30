import OnlineReachabilityPreservers.SplitClosed
import OnlineReachabilityPreservers.OfflineIndependence

/-! Ordered split closure of the actual DAG purchase and ownership systems. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SplitClosed

open Finset
variable {V : Type} [LinearOrder V] [Fintype V] {G : Arcs V}

/-- Reverse topological order turns the first-arc test into the last-arc
test. This works at every finite size simultaneously. -/
theorem ordered_forward (dag : IsDAG G) (D : List (V × V)) (k : ℕ) :
    Free true k (PathBefore (topologicalPaths G (compressed G D))) := by
  apply common_iff.mpr
  intro d _ b
  let old : Bridge (CompressedBefore G D) d :=
    b.reverse.mapVertices (topologicalEquiv G).symm (topologicalEquiv G).symm.injective
      (fun _ _ _ h => topologicalPaths_step dag
        (fun i {_ _} hx hy ne => compressedBefore_total (G := G) (D := D) (i := i) hx hy ne) h)
  simpa [old, Bridge.mapVertices, Bridge.reverse, Function.comp_def, Fin.rev_zero] using
    no_earlier_first_arc dag old

theorem reverse_compression (dag : IsDAG G) (D : List (V × V)) (k : ℕ) :
    Free true k (fun i x y => CompressedBefore G D i y x) := by
  refine Free.split (R := PathBefore (topologicalPaths G (compressed G D))) (ordered_forward dag D k) ?_
  refine ⟨id,topologicalEquiv G,monotone_id,?_,fun _ _ a b => ⟨a,(topologicalEquiv G).injective b⟩⟩
  intro i x y step
  refine ⟨mem_map.mpr ⟨x,step.2.1,rfl⟩,mem_map.mpr ⟨y,step.1,rfl⟩,?_⟩
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (compressedBefore_topological dag step))

/-- Lemma 10 on every forward split, including repeated projected arc labels. -/
theorem forward (dag : IsDAG G) (D : List (V × V))
    {W J : Type} [LinearOrder J] {S : J → W → W → Prop}
    (f : Split (CompressedBefore G D) S) {d : ℕ} (b : Bridge S d) :
    ¬ f.row (b.arc 0) < f.row b.river := by
  let g : Split (fun i x y => CompressedBefore G D i y x) (fun j x y => S j y x) :=
    ⟨f.row,f.vertex,f.tags,fun h => f.step h,by
      rintro i j x y ⟨a,h⟩ ⟨c,l⟩
      exact f.unique ⟨a,h.symm⟩ ⟨c,l.symm⟩⟩
  have h : HalfBridgeFree (fun j x y => S j y x) (d+2) := reverse_compression dag D _ g
  have no := mt (g.earlier_iff b.reverse).mpr (h le_rfl b.reverse)
  simpa only [g,Bridge.reverse,Function.comp_apply,Fin.rev_last] using no

/-- Backward growth uses the original time order in the reversed graph. -/
theorem backward (dag : IsDAG G) (D : List (V × V)) (k : ℕ) :
    Free true k (BackwardCompressedBefore G D) :=
  reverse_compression (reverseArcs_dag dag) (D.map Prod.swap) k

/-- The actual pruned offline system has split closure without requiring
that every demand have a unique path in the input. -/
theorem offline (dag : IsDAG G) (D : List (V × V)) :
    let H := offlinePrune G D
    let paths := topologicalPaths H (criticalCompressed H D)
    H ⊆ G ∧ Preserves G H D ∧
      (∑ i : Fin D.length, (paths i).card) = H.card + D.length ∧
      ∀ k, Free false k (PathBefore paths) := by
  obtain ⟨sub,correct,mass,ordinary⟩ := theorem14_dag_compression dag D
  refine ⟨sub,correct,mass,?_⟩
  intro k
  apply common_iff.mpr
  exact ordinary k

/-- The online and offline witnesses live on the same fixed condensation.
The ownership witness is used only in the offline argument. -/
theorem condensation_systems (G : Arcs V) (D : List (V × V)) :
    let C := condensation G
    let E := D.map (projectDemand G)
    let H := offlinePrune C E
    ∀ k, Free true k (PathBefore (topologicalPaths C (compressed C E))) ∧
      Free true k (BackwardCompressedBefore C E) ∧
      Free false k (PathBefore (topologicalPaths H (criticalCompressed H E))) := by
  intro C E H k
  have dag := condensation_dag G
  exact ⟨ordered_forward dag E k,backward dag E k,(offline dag E).2.2.2 k⟩

end OnlineReachabilityPreservers.SplitClosed
