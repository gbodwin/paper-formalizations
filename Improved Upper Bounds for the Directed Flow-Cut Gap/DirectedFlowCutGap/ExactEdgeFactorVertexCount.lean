import DirectedFlowCutGap.ExactEdgeFactorBoundaries

/-! Padding with isolated vertices preserves the edge threshold problem and
all weighted comparators. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal ENNReal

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

private theorem restrictPath_padEdges {V U : Type} [Nonempty V] [DecidableEq V] [DecidableEq U]
    (f : V ↪ U) {G : Digraph V} {s t : V} (p : SimplePath (padGraph f G) (f s) (f t)) :
    (restrictPath f p).edges.map (padPair f) = p.edges := by
  rw [← padPath_edges]
  have recover (k : Fin (p.edgeLength+1)) :
      (padPath f (restrictPath f p)).vertex k = p.vertex k := by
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

private theorem restrictPath_weight {V U : Type} [Nonempty V] [DecidableEq V] [DecidableEq U]
    (f : V ↪ U) {G : Digraph V} {s t : V} (p : SimplePath (padGraph f G) (f s) (f t))
    (w : V × V → ℝ≥0) :
    (restrictPath f p).edgeWeight w =
      p.edgeWeight (fun a => w (Function.invFun f a.1, Function.invFun f a.2)) := by
  rw [SimplePath.edgeWeight, SimplePath.edgeWeight, ← restrictPath_padEdges f p, Finset.sum_map]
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

private theorem restrictPath_originalWeight {V U : Type} [Nonempty V]
    [DecidableEq V] [DecidableEq U] (f : V ↪ U) {G : Digraph V} {s t : V}
    (p : SimplePath (padGraph f G) (f s) (f t)) (w : U × U → ℝ≥0) :
    (restrictPath f p).edgeWeight (fun e => w (padPair f e)) = p.edgeWeight w := by
  rw [SimplePath.edgeWeight, SimplePath.edgeWeight, ← restrictPath_padEdges f p, Finset.sum_map]

private theorem padPath_originalWeight {V U : Type} [DecidableEq V] [DecidableEq U]
    (f : V ↪ U) {G : Digraph V} {s t : V} (p : SimplePath G s t) (w : U × U → ℝ≥0) :
    (padPath f p).edgeWeight w = p.edgeWeight (fun e => w (padPair f e)) := by
  rw [SimplePath.edgeWeight, SimplePath.edgeWeight, padPath_edges, Finset.sum_map]

private theorem padDemand_iff {V U : Type} [Nonempty V] [DecidableEq V]
    [DecidableEq U] (f : V ↪ U) (G : Digraph V) (w : U × U → ℝ≥0) (s t : V) :
    (f s,f t) ∈ edgeThresholdDemands (padGraph f G) w ↔
      (s,t) ∈ edgeThresholdDemands G (fun e => w (padPair f e)) := by
  change (1 : ℝ≥0∞) ≤ edgeDistance (padGraph f G) w (f s) (f t) ↔
    (1 : ℝ≥0∞) ≤ edgeDistance G (fun e => w (padPair f e)) s t
  rw [le_edgeDistance_iff,le_edgeDistance_iff]
  constructor
  · intro far p
    simpa only [padPath_originalWeight] using far (padPath f p)
  · intro far p
    simpa only [restrictPath_originalWeight] using far (restrictPath f p)

private theorem padDemand_endpoints {V U : Type} [DecidableEq U]
    (f : V ↪ U) {G : Digraph V} (w : U × U → ℝ≥0) {s t : U}
    (demand : (s,t) ∈ edgeThresholdDemands (padGraph f G) w)
    (p : SimplePath (padGraph f G) s t) : s ∈ Set.range f ∧ t ∈ Set.range f := by
  have positive : 0 < p.edgeLength := by
    by_contra! nonpos
    have noEdges : p.edges = ∅ :=
      Finset.card_eq_zero.mp (p.card_edges.trans (Nat.eq_zero_of_le_zero nonpos))
    have mass := (coe_le_edgeDistance_iff (padGraph f G) w s t 1).mp demand p
    simp [SimplePath.edgeWeight,noEdges] at mass
  let first : Fin p.edgeLength := ⟨0,positive⟩
  let last : Fin p.edgeLength := ⟨p.edgeLength-1,by omega⟩
  obtain ⟨v,_,start,_,_⟩ := p.adjacent first
  obtain ⟨_,u,_,finish,_⟩ := p.adjacent last
  have firstIndex : first.castSucc = 0 := Fin.ext rfl
  have lastIndex : last.succ = Fin.last p.edgeLength := by
    apply Fin.ext
    simp only [Fin.val_succ,Fin.val_last,last]
    omega
  exact ⟨⟨v,start.trans ((congrArg p.vertex firstIndex).trans p.source_eq)⟩,
    ⟨u,finish.trans ((congrArg p.vertex lastIndex).trans p.target_eq)⟩⟩

/-- Isolated padding preserves the exact per-instance factor, with arbitrary
weights on pairs outside the image of the compact graph. -/
private theorem edge_factor_pad_iff {V U : Type} [Nonempty V] [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] (f : V ↪ U) (G : Digraph V) (w : U × U → ℝ≥0) (α : ℝ) :
    HasEdgeRoundingFactor (padGraph f G) w α ↔
      HasEdgeRoundingFactor G (fun e => w (padPair f e)) α := by
  classical
  let pair := padPair f
  let H := padGraph f G
  have edges : graphEdges H = (graphEdges G).map pair := padGraph_edges f G
  constructor
  · intro bound
    refine ⟨bound.nonneg,fun c => ?_⟩
    let lift (e : U × U) := c (Function.invFun f e.1, Function.invFun f e.2)
    have lifted (e : V × V) : lift (pair e) = c e := by
      change c (Function.invFun f (f e.1), Function.invFun f (f e.2)) = c e
      rw [Function.leftInverse_invFun f.injective, Function.leftInverse_invFun f.injective]
    obtain ⟨X,actual,hit,cheap⟩ := bound.round lift
    let Y := (graphEdges G).filter fun e => pair e ∈ X
    have yEdges : Y ⊆ graphEdges G := Finset.filter_subset ..
    have mapped : Y.map pair = X := by
      ext e
      constructor
      · rintro selected
        obtain ⟨a,inY,rfl⟩ := Finset.mem_map.mp selected
        exact (Finset.mem_filter.mp inY).2
      · intro selected
        obtain ⟨a,inG,rfl⟩ := Finset.mem_map.mp (edges ▸ actual selected)
        exact Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨inG,selected⟩,rfl⟩
    refine ⟨Y,yEdges,?_,?_⟩
    · intro s t demand p
      have far := (padDemand_iff f G w s t).mpr demand
      obtain ⟨edge,used,selected⟩ := hit _ _ far (padPath f p)
      rw [padPath_edges] at used
      obtain ⟨e,onPath,rfl⟩ := Finset.mem_map.mp used
      exact ⟨e,onPath,Finset.mem_filter.mpr ⟨p.edges_subset_graphEdges onPath,selected⟩⟩
    · have price : edgeCutCost H lift X = edgeCutCost G c Y := by
        rw [edgeCutCost_eq_sum_of_subset H _ actual, edgeCutCost_eq_sum_of_subset G _ yEdges,
          ← mapped,Finset.sum_map]
        simp only [lifted]
      have mass : weightedEdgeCost H lift w =
          weightedEdgeCost G c (fun e => w (pair e)) := by
        simp only [weightedEdgeCost,edges,Finset.sum_map,lifted]
      rw [price,mass] at cheap
      exact cheap
  · intro bound
    refine ⟨bound.nonneg,fun c => ?_⟩
    obtain ⟨X,actual,hit,cheap⟩ := bound.round (fun e => c (pair e))
    have mapped : X.map pair ⊆ graphEdges H := by
      rw [edges]
      exact Finset.map_subset_map.mpr actual
    refine ⟨X.map pair,mapped,?_,?_⟩
    · intro s t demand p
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := padDemand_endpoints f w demand p
      subst s
      subst t
      have far := (padDemand_iff f G w a b).mp demand
      let q := restrictPath f p
      obtain ⟨e,onPath,selected⟩ := hit a b far q
      have edge := Finset.mem_map_of_mem pair onPath
      change pair e ∈ q.edges.map (padPair f) at edge
      rw [restrictPath_padEdges] at edge
      exact ⟨pair e,edge,Finset.mem_map_of_mem pair selected⟩
    · have price : edgeCutCost H c (X.map pair) = edgeCutCost G (fun e => c (pair e)) X := by
        rw [edgeCutCost_eq_sum_of_subset H _ mapped,edgeCutCost_eq_sum_of_subset G _ actual,
          Finset.sum_map]
      have mass : weightedEdgeCost H c w =
          weightedEdgeCost G (fun e => c (pair e)) (fun e => w (pair e)) := by
        simp only [weightedEdgeCost,edges,Finset.sum_map]
      rw [price,mass]
      exact cheap


/-- Retract isolated labels without changing the factor of the weighted
graph on the retained labels. The adjacency witness identifies the actual
arcs, including weight-zero connectors. -/
theorem edge_factor_embedding_iff {V U : Type} [Nonempty V] [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] (f : V ↪ U) (G : Digraph V) (H : Digraph U)
    (adjacency : ∀ s t, H.Adj s t ↔ ∃ a b, f a = s ∧ f b = t ∧ G.Adj a b)
    (w : U × U → ℝ≥0) (α : ℝ) : HasEdgeRoundingFactor H w α ↔
      HasEdgeRoundingFactor G (fun e => w (f e.1,f e.2)) α := by
  have identified : H = padGraph f G := by
    ext s t
    exact adjacency s t
  rw [identified]
  exact edge_factor_pad_iff f G w α

end
end DirectedFlowCutGap.ExactFlowCutGap
