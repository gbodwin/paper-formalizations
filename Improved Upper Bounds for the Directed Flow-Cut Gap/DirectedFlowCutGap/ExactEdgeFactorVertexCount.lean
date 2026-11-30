import DirectedFlowCutGap.ExactEdgeFactorBoundaries

/-! Padding with isolated vertices preserves the edge threshold problem and
all weighted comparators. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal

noncomputable section

private def padGraph {V U : Type} (f : V ↪ U) (G : Digraph V) : Digraph U where
  Adj a b := ∃ s t, f s = a ∧ f t = b ∧ G.Adj s t

private def padPair {V U : Type} (f : V ↪ U) : (V × V) ↪ (U × U) where
  toFun e := (f e.1, f e.2)
  inj' := by
    intro _ _ h
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))

private theorem padGraph_edges {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (f : V ↪ U) (G : Digraph V) :
    graphEdges (padGraph f G) = (graphEdges G).map (padPair f) := by
  ext e
  rw [mem_graphEdges, Finset.mem_map]
  constructor
  · rintro ⟨s,t,source,target,adjacent⟩
    exact ⟨(s,t),(mem_graphEdges G (s,t)).mpr adjacent,Prod.ext source target⟩
  · rintro ⟨⟨s,t⟩,member,rfl⟩
    exact ⟨s,t,rfl,rfl,(mem_graphEdges G (s,t)).mp member⟩

private def padPath {V U : Type} (f : V ↪ U) {G : Digraph V} {s t : V}
    (p : SimplePath G s t) : SimplePath (padGraph f G) (f s) (f t) where
  edgeLength := p.edgeLength
  vertex i := f (p.vertex i)
  source_eq := congrArg f p.source_eq
  target_eq := congrArg f p.target_eq
  injective := fun _ _ h => p.injective (f.injective h)
  adjacent i := ⟨_,_,rfl,rfl,p.adjacent i⟩

private theorem padPath_edges {V U : Type} [DecidableEq V] [DecidableEq U] (f : V ↪ U)
    {G : Digraph V} {s t : V} (p : SimplePath G s t) :
    (padPath f p).edges = p.edges.map (padPair f) := by
  ext e
  rw [SimplePath.mem_edges, Finset.mem_map]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨p.edgeAt i,(p.mem_edges _).mpr ⟨i,rfl⟩,rfl⟩
  · rintro ⟨a,mem,rfl⟩
    obtain ⟨i,rfl⟩ := (p.mem_edges a).mp mem
    exact ⟨i,rfl⟩

private theorem padPath_in_range {V U : Type} (f : V ↪ U) {G : Digraph V} {s t : V}
    (p : SimplePath (padGraph f G) (f s) (f t)) (i : Fin (p.edgeLength+1)) :
    p.vertex i ∈ Set.range f := by
  by_cases zero : i.val = 0
  · have start : i = 0 := Fin.ext (by simpa using zero)
    exact ⟨s, (p.source_eq.symm).trans (congrArg p.vertex start.symm)⟩
  · let k : Fin p.edgeLength := ⟨i.val-1, by have bound := i.isLt; omega⟩
    have next : k.succ = i := Fin.ext (by simp only [Fin.val_succ,k]; omega)
    obtain ⟨_,v,_,atNext,_⟩ := p.adjacent k
    exact ⟨v, atNext.trans (congrArg p.vertex next)⟩

private def restrictPath {V U : Type} [Nonempty V] (f : V ↪ U) {G : Digraph V} {s t : V}
    (p : SimplePath (padGraph f G) (f s) (f t)) : SimplePath G s t where
  edgeLength := p.edgeLength
  vertex i := Function.invFun f (p.vertex i)
  source_eq := by rw [p.source_eq, Function.leftInverse_invFun f.injective]
  target_eq := by rw [p.target_eq, Function.leftInverse_invFun f.injective]
  injective := by
    intro i j same
    have recover (k : Fin (p.edgeLength+1)) : f (Function.invFun f (p.vertex k)) = p.vertex k := by
      obtain ⟨v,h⟩ := padPath_in_range f p k
      rw [← h, Function.leftInverse_invFun f.injective]
    exact p.injective ((recover i).symm.trans ((congrArg f same).trans (recover j)))
  adjacent := by
    intro k
    obtain ⟨a,b,source,target,edge⟩ := p.adjacent k
    rw [← source, ← target, Function.leftInverse_invFun f.injective, Function.leftInverse_invFun f.injective]
    exact edge

private theorem restrictPath_weight {V U : Type} [Nonempty V] [DecidableEq V] [DecidableEq U]
    (f : V ↪ U) {G : Digraph V} {s t : V} (p : SimplePath (padGraph f G) (f s) (f t))
    (w : V × V → ℝ≥0) :
    (restrictPath f p).edgeWeight w =
      p.edgeWeight (fun a => w (Function.invFun f a.1, Function.invFun f a.2)) := by
  have edges : (padPath f (restrictPath f p)).edges = p.edges := by
    have recover (k : Fin (p.edgeLength+1)) : (padPath f (restrictPath f p)).vertex k = p.vertex k := by
      obtain ⟨v,h⟩ := padPath_in_range f p k
      change f (Function.invFun f (p.vertex k)) = p.vertex k
      rw [← h, Function.leftInverse_invFun f.injective]
    have same (i : Fin p.edgeLength) : (padPath f (restrictPath f p)).edgeAt i = p.edgeAt i :=
      Prod.ext (recover i.castSucc) (recover i.succ)
    ext a
    rw [SimplePath.mem_edges, SimplePath.mem_edges]
    change (∃ i : Fin p.edgeLength, (padPath f (restrictPath f p)).edgeAt i = a) ↔
      (∃ i : Fin p.edgeLength, p.edgeAt i = a)
    simp only [same]
  rw [padPath_edges] at edges
  rw [SimplePath.edgeWeight, SimplePath.edgeWeight, ← edges, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  change w e = w (Function.invFun f (f e.1), Function.invFun f (f e.2))
  rw [Function.leftInverse_invFun f.injective, Function.leftInverse_invFun f.injective]

/-- Increasing the vertex count by adding isolated labels cannot decrease
the universal least integer edge factor at the same total weight. -/
theorem efg_mono_vertex_count {m n : ℕ} (size : m ≤ n) (W : ℝ≥0) : efg m W ≤ efg n W := by
  classical
  by_cases empty : m = 0
  · rw [efg_zero_of_card_le_one (by omega)]
    exact Nat.zero_le _
  let _ : Nonempty (Fin m) := ⟨⟨0,Nat.pos_of_ne_zero empty⟩⟩
  let f : Fin m ↪ Fin n := Fin.castLEEmb size
  let pair := padPair f
  let lift (w : Fin m × Fin m → ℝ≥0) (e : Fin n × Fin n) :=
    w (Function.invFun f e.1, Function.invFun f e.2)
  have lifted (w : Fin m × Fin m → ℝ≥0) (e : Fin m × Fin m) : lift w (pair e) = w e := by
    change w (Function.invFun f (f e.1), Function.invFun f (f e.2)) = w e
    rw [Function.leftInverse_invFun f.injective, Function.leftInverse_invFun f.injective]
  apply efg_le
  intro G w total
  let H := padGraph f G
  have edges : graphEdges H = (graphEdges G).map pair := padGraph_edges f G
  have weight : totalEdgeWeight H (lift w) = W := by
    simpa only [totalEdgeWeight, edges, Finset.sum_map, lifted] using total
  let oracle := efg_bound n W H (lift w) weight
  refine ⟨oracle.nonneg, fun c => ?_⟩
  obtain ⟨X,actual,hit,price⟩ := oracle.round (lift c)
  let Y := (graphEdges G).filter fun e => pair e ∈ X
  have real : Y ⊆ graphEdges G := Finset.filter_subset ..
  have chosen : Y.map pair = X := by
    ext e
    constructor
    · intro member
      obtain ⟨a,selected,rfl⟩ := Finset.mem_map.mp member
      exact (Finset.mem_filter.mp selected).2
    · intro member
      have support := actual member
      rw [edges] at support
      obtain ⟨a,orig,rfl⟩ := Finset.mem_map.mp support
      exact Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨orig,member⟩,rfl⟩
  have cut : IsIntegralEdgeCut G Y (edgeThresholdDemands G w) := by
    intro s t demand p
    have far : (f s,f t) ∈ edgeThresholdDemands H (lift w) := by
      apply (coe_le_edgeDistance_iff H (lift w) (f s) (f t) 1).mpr
      intro path
      rw [← restrictPath_weight f path w]
      exact (coe_le_edgeDistance_iff G w s t 1).mp demand (restrictPath f path)
    obtain ⟨edge,used,selected⟩ := hit _ _ far (padPath f p)
    rw [padPath_edges] at used
    obtain ⟨e,onPath,rfl⟩ := Finset.mem_map.mp used
    exact ⟨e,onPath,Finset.mem_filter.mpr ⟨p.edges_subset_graphEdges onPath,selected⟩⟩
  have sameCost : edgeCutCost H (lift c) X = edgeCutCost G c Y := by
    rw [edgeCutCost_eq_sum_of_subset H _ actual, edgeCutCost_eq_sum_of_subset G _ real,
      ← chosen, Finset.sum_map]
    simp only [lifted]
  have sameWeight : weightedEdgeCost H (lift c) (lift w) = weightedEdgeCost G c w := by
    simp only [weightedEdgeCost, edges, Finset.sum_map, lifted]
  rw [sameCost, sameWeight] at price
  exact ⟨Y,real,cut,price⟩

end
end DirectedFlowCutGap.ExactFlowCutGap
