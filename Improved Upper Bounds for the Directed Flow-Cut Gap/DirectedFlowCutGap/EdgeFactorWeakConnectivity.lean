import DirectedFlowCutGap.EdgeRounding

/-! Zero-weight arcs from outside one weak component into a fixed center
make the graph weakly connected. Original connected demands can still use
only original arcs, which lets an exact factor bound transfer back. -/
namespace DirectedFlowCutGap.EdgeFactorWeakConnectivity

open scoped BigOperators NNReal ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*}

def SameComponent (G : Digraph V) (s t : V) : Prop := Relation.EqvGen G.Adj s t

def WeaklyConnected (G : Digraph V) : Prop := ∀ s t, SameComponent G s t

def bridged (G : Digraph V) (center : V) : Digraph V where
  Adj u v := G.Adj u v ∨ (¬ SameComponent G u center ∧ v = center)

private theorem sameComponent_mono {G H : Digraph V} (subset : ∀ {u v}, G.Adj u v → H.Adj u v)
    {s t : V} (before : SameComponent G s t) : SameComponent H s t := by
  induction before with
  | rel _ _ edge => exact .rel _ _ (subset edge)
  | refl => exact .refl _
  | symm _ _ _ opposite => exact .symm _ _ opposite
  | trans _ _ _ _ _ left right => exact .trans _ _ _ left right

theorem bridged_connected (G : Digraph V) (center : V) : WeaklyConnected (bridged G center) := by
  have reaches (u : V) : SameComponent (bridged G center) u center := by
    by_cases existing : SameComponent G u center
    · exact sameComponent_mono (H:=bridged G center) (fun edge => Or.inl edge) existing
    · exact .rel _ _ (.inr ⟨existing,rfl⟩)
  intro s t
  exact .trans _ _ _ (reaches s) (.symm _ _ (reaches t))

theorem bridged_loopless (G : Digraph V) (center : V) (loopless : ∀ v, ¬ G.Adj v v) :
    ∀ v, ¬ (bridged G center).Adj v v := by
  intro v edge
  rcases edge with old | ⟨outside,rfl⟩
  · exact loopless v old
  · exact outside (.refl _)

private theorem sameComponent_path {G : Digraph V} {s t : V} (p : SimplePath G s t) :
    SameComponent G s t := by
  have reached (i : Fin (p.edgeLength+1)) : SameComponent G s (p.vertex i) := by
    induction i using Fin.induction with
    | zero => rw [p.source_eq]; exact .refl _
    | succ i earlier => exact .trans _ _ _ earlier (.rel _ _ (p.adjacent i))
  simpa only [p.target_eq] using reached (Fin.last p.edgeLength)

private theorem bridge_touch {G : Digraph V} {center u v : V} (edge : (bridged G center).Adj u v)
    (source : SameComponent G u center) : SameComponent G v center :=
  match edge with
  | .inl old => .trans _ _ _ (.symm _ _ (.rel _ _ old)) source
  | .inr ⟨outside,_⟩ => (outside source).elim

private theorem touched_suffix {G : Digraph V} {center s t : V} (p : SimplePath (bridged G center) s t)
    (i j : Fin (p.edgeLength+1)) (forward : i ≤ j) (inside : SameComponent G (p.vertex i) center) :
    SameComponent G (p.vertex j) center := by
  induction j using Fin.induction with
  | zero =>
    have same : i = 0 := Fin.le_zero_iff.mp forward
    simpa only [same] using inside
  | succ k prev =>
    by_cases same : i = k.succ
    · simpa only [same] using inside
    · have less : i < k.succ := lt_of_le_of_ne forward same
      have earlier : i ≤ k.castSucc := by
        have number : i.val < k.val+1 := less
        change i.val ≤ k.val
        omega
      exact bridge_touch (p.adjacent k) (prev earlier)

private theorem no_bridge_between {G : Digraph V} {center s t : V}
    (same : SameComponent G s t) (p : SimplePath (bridged G center) s t) (i : Fin p.edgeLength) :
    G.Adj (p.vertex i.castSucc) (p.vertex i.succ) := by
  rcases p.adjacent i with prior | ⟨outside,root⟩
  · exact prior
  · exfalso
    have endReaches : SameComponent G t center := by
      have inside : SameComponent G (p.vertex i.succ) center := by rw [root]; exact .refl _
      have beyond : i.succ ≤ Fin.last p.edgeLength := Fin.le_last _
      simpa only [p.target_eq] using touched_suffix p i.succ (Fin.last p.edgeLength) beyond inside
    have startReaches : SameComponent G s center := .trans _ _ _ same endReaches
    have start : SameComponent G (p.vertex 0) center := by rwa [p.source_eq]
    exact outside (touched_suffix p 0 i.castSucc (Fin.zero_le _) start)

def withoutBridges {G : Digraph V} {center s t : V} (same : SameComponent G s t)
    (p : SimplePath (bridged G center) s t) : SimplePath G s t where
  edgeLength := p.edgeLength
  vertex := p.vertex
  source_eq := p.source_eq
  target_eq := p.target_eq
  injective := p.injective
  adjacent := no_bridge_between same p

def intoBridged {G : Digraph V} (center : V) {s t : V} (p : SimplePath G s t) :
    SimplePath (bridged G center) s t where
  edgeLength := p.edgeLength
  vertex := p.vertex
  source_eq := p.source_eq
  target_eq := p.target_eq
  injective := p.injective
  adjacent i := .inl (p.adjacent i)

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem arcs_subset (G : Digraph V) (center : V) :
    graphEdges G ⊆ graphEdges (bridged G center) :=
  fun _ old => (mem_graphEdges _ _).mpr (.inl ((mem_graphEdges _ _).mp old))

omit [DecidableEq V] in
theorem weightedCost_same (G : Digraph V) (center : V) (c w : V × V → ℝ≥0) :
    weightedEdgeCost (bridged G center) c (actualEdgeWeight G w) = weightedEdgeCost G c w := by
  unfold weightedEdgeCost
  calc
    _ = ∑ edge ∈ graphEdges G, c edge * actualEdgeWeight G w edge := by
      symm
      apply Finset.sum_subset (arcs_subset G center)
      intro edge _ missing
      have absent : ¬ G.Adj edge.1 edge.2 := fun yes => missing ((mem_graphEdges G edge).mpr yes)
      simp only [actualEdgeWeight,ite_eq_right absent,mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro edge present
      simp only [actualEdgeWeight,ite_eq_left ((mem_graphEdges G edge).mp present)]

omit [DecidableEq V] in
theorem total_same (G : Digraph V) (center : V) (w : V × V → ℝ≥0) :
    totalEdgeWeight (bridged G center) (actualEdgeWeight G w) = totalEdgeWeight G w := by
  simpa only [weightedEdgeCost,totalEdgeWeight,one_mul] using weightedCost_same G center (fun _ => 1) w

omit [Fintype V] in
private theorem samePathWeight (G : Digraph V) (w : V × V → ℝ≥0) {center s t : V}
    (same : SameComponent G s t) (p : SimplePath (bridged G center) s t) :
    p.edgeWeight (actualEdgeWeight G w) = (withoutBridges same p).edgeWeight w := by
  have unchanged : (withoutBridges same p).edges = p.edges := rfl
  simp only [SimplePath.edgeWeight,unchanged]
  apply Finset.sum_congr rfl
  intro edge present
  obtain ⟨i,rfl⟩ := (p.mem_edges edge).mp present
  have old : G.Adj (p.edgeAt i).1 (p.edgeAt i).2 := no_bridge_between same p i
  rw [actualEdgeWeight,ite_eq_left old]

/-- One-way bridges preserve the total and transfer every exact rounding
factor for genuinely weakly connected inputs to the original graph. -/
theorem transfer_factor (G : Digraph V) (center : V) (w : V × V → ℝ≥0) {α : ℝ}
    (works : HasEdgeRoundingFactor (bridged G center) (actualEdgeWeight G w) α) :
    HasEdgeRoundingFactor G w α := by
  refine ⟨works.nonneg, fun c => ?_⟩
  obtain ⟨X,contained,valid,paid⟩ := works.round c
  let cut := X ∩ graphEdges G
  have actual : cut ⊆ graphEdges G := Finset.inter_subset_right
  refine ⟨cut,actual,?_,?_⟩
  · intro s t far p
    have same := sameComponent_path p
    have farNew : (s,t) ∈ edgeThresholdDemands (bridged G center) (actualEdgeWeight G w) := by
      change (1 : ℝ≥0∞) ≤ edgeDistance (bridged G center) _ s t
      apply (le_edgeDistance_iff _ _ _ _ _).mpr
      intro q
      rw [samePathWeight G w same q]
      exact (le_edgeDistance_iff G w s t 1).mp far (withoutBridges same q)
    obtain ⟨edge,pathEdge,inCut⟩ := valid s t farNew (intoBridged center p)
    change edge ∈ p.edges at pathEdge
    obtain ⟨i,rfl⟩ := (p.mem_edges edge).mp pathEdge
    exact ⟨p.edgeAt i,p.edgeAt_mem_edges i,Finset.mem_inter.mpr ⟨inCut,(mem_graphEdges G _).mpr (p.adjacent i)⟩⟩
  · rw [edgeCutCost_eq_sum_of_subset G c actual]
    rw [edgeCutCost_eq_sum_of_subset _ c contained,weightedCost_same] at paid
    apply le_trans _ paid
    exact_mod_cast (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_left : cut ⊆ X)
      (fun _ _ _ => zero_le))

end
end DirectedFlowCutGap.EdgeFactorWeakConnectivity
