import DirectedFlowCutGap.RationalCheckedReplacementFamily

/-! Remove an arc when the graph without it still has a route of at most
its length. Verify that the entire greedy pass preserves distances. -/
namespace DirectedFlowCutGap.RationalGreedyReplacementSubgraph

open scoped NNReal NNRat ENNReal BigOperators
open IntegralNetworkFlow IntegralNetworkFlow.Tabulated
open BinaryFractionalWalkOracle (Adjacency graph decodeCost shortest shortest_decode)
open RationalEdgeThresholds (Weights cost weights)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open RationalCheckedReplacementRoutes (shortRoute shortRoute_sound accepts)

variable {n : Nat}

private theorem pathCost_cast (H : Adjacency n) (w : Weights n) {s t : Fin n}
    (p : SimplePath (graph H) s t) :
    (FractionalCoverWalkOracle.pathCost (fun e => FractionalCoverRawCore.rational (decodeCost (cost w) e)) p : ℝ) =
      (p.edgeWeight (weights w) : ℝ) := by
  simp only [FractionalCoverWalkOracle.pathCost,SimplePath.edgeWeight,NNReal.coe_sum,Rat.cast_sum,
    weights,FractionalCoverRawCore.rational]
  rfl

private theorem shortRoute_complete (H : Adjacency n) (w : Weights n) (e : Edge n)
    (p : SimplePath (graph H) e.1 e.2) (bound : p.edgeWeight (weights w) ≤ weights w e) :
    (shortRoute H w e).isSome = true := by
  let E := ResidualSearch.Enumeration.fin n
  let c := fun f => FractionalCoverRawCore.rational (decodeCost (cost w) f)
  obtain ⟨q,result,minimum⟩ := FractionalCoverPathOracle.shortest_minimum E (graph H) c
    (fun _ => NNRat.coe_nonneg _) e.1 e.2 p
  have ref := congrArg Prod.fst (FractionalCoverRawOracle.shortest_refines E (graph H)
    (decodeCost (cost w)) e.1 e.2)
  change ((FractionalCoverRawOracle.shortest E (graph H) (decodeCost (cost w)) e.1 e.2).1.map
    FractionalCoverRawOracle.decode) = (FractionalCoverPathOracle.shortest E (graph H) c e.1 e.2).1 at ref
  rw [← shortest_decode,result] at ref
  cases computed : (shortest E H (cost w) e.1 e.2).1 with
  | none => rw [computed] at ref; cases ref
  | some r =>
    rw [computed,Option.map_some,Option.map_some] at ref
    have equal := Option.some.inj ref
    have price : (FractionalCoverWalkOracle.pathCost c p : ℝ) ≤ (c e : ℝ) := by
      rw [pathCost_cast H w p]
      exact NNReal.coe_le_coe.mpr bound
    have rationalBound : FractionalCoverRawCore.rational (BinaryRational.decode r.cost) ≤ c e :=
      (congrArg (fun q : FractionalCoverWalkOracle.Candidate (Fin n) => q.cost) equal).trans_le
        (minimum.trans (by exact_mod_cast price))
    have resultLe : (BinaryRational.le r.cost (cost w e).1).1 = true := by
      rw [BinaryRational.le_decode,RawNonnegativeRational.Code.le_eq_true]
      exact_mod_cast rationalBound
    have computedInput : (shortest (ResidualSearch.Enumeration.fin n) H (cost w) e.1 e.2).1 = some r := computed
    unfold shortRoute
    rw [computedInput]
    change (if (BinaryRational.le r.cost (cost w e).1).1 = true then some r.edges else none).isSome = true
    rw [ite_eq_left resultLe]
    rfl

private theorem shortRoute_iff_distance (H : Adjacency n) (w : Weights n) (e : Edge n) :
    (shortRoute H w e).isSome = true ↔ edgeDistance (graph H) (weights w) e.1 e.2 ≤ (weights w e : ℝ≥0∞) := by
  constructor
  · intro found
    obtain ⟨es,result⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨p,_,bound⟩ := shortRoute_sound H w e result
    exact (edgeDistance_le_weight _ p).trans (ENNReal.coe_le_coe.mpr bound)
  · intro bound
    have existsPath : Nonempty (SimplePath (graph H) e.1 e.2) := by
      by_contra none
      rw [(edgeDistance_eq_top_iff _ _ _ _).mpr none] at bound
      exact ENNReal.coe_ne_top (top_le_iff.mp bound)
    obtain ⟨p,result⟩ := edgeDistance_attained (weights w) existsPath
    rw [result] at bound
    exact shortRoute_complete H w e p (ENNReal.coe_le_coe.mp bound)

private theorem distance_le_from_arcs (G H : Digraph (Fin n)) (w : Edge n → ℝ≥0)
    (routes : ∀ s t, G.Adj s t → edgeDistance H w s t ≤ (w (s,t) : ℝ≥0∞)) (s t : Fin n) :
    edgeDistance H w s t ≤ edgeDistance G w s t := by
  apply (le_edgeDistance_iff_all_walks G w s t _).mpr
  intro p
  induction p with
  | refl s => simp [DirectedWalk.edgeWeight]
  | @cons a b t arc tail ih =>
    exact (edgeDistance_triangle H w a b t).trans (by
      rw [DirectedWalk.edgeWeight,ENNReal.coe_add]
      exact add_le_add (routes a b arc) ih)

private def erase (A : Adjacency n) (e : Edge n) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => A[s.val][t.val] && !(decide ((s,t) = e))

private theorem erase_adj (A : Adjacency n) (e : Edge n) (s t : Fin n) :
    (graph (erase A e)).Adj s t ↔ (graph A).Adj s t ∧ (s,t) ≠ e := by
  change (erase A e)[s.val][t.val] = true ↔ A[s.val][t.val] = true ∧ (s,t) ≠ e
  simp [erase]

private def tryDrop (A : Adjacency n) (w : Weights n) (e : Edge n) : Adjacency n :=
  if A[e.1.val][e.2.val] then
    let H := erase A e
    if (shortRoute H w e).isSome then H else A
  else A

private theorem tryDrop_subset (A : Adjacency n) (w : Weights n) (e : Edge n) (s t : Fin n) :
    (graph (tryDrop A w e)).Adj s t → (graph A).Adj s t := by
  unfold tryDrop
  split
  · dsimp only
    split
    · exact fun h => ((erase_adj A e s t).mp h).1
    · exact id
  · exact id

private theorem tryDrop_distance (A : Adjacency n) (w : Weights n) (e : Edge n) (s t : Fin n) :
    edgeDistance (graph (tryDrop A w e)) (weights w) s t = edgeDistance (graph A) (weights w) s t := by
  apply le_antisymm
  · unfold tryDrop
    split
    · dsimp only
      split
      · rename_i routed
        apply distance_le_from_arcs
        intro a b arc
        by_cases same : (a,b) = e
        · subst e
          exact (shortRoute_iff_distance (erase A (a,b)) w (a,b)).mp routed
        · exact edgeDistance_le_of_adj (weights w) ((erase_adj A e a b).mpr ⟨arc,same⟩)
      · exact le_rfl
    · exact le_rfl
  · apply distance_le_from_arcs
    intro a b arc
    exact edgeDistance_le_of_adj (weights w) (tryDrop_subset A w e a b arc)

/-- Greedily remove arcs in the canonical ordered-pair order, using one
shortest-route query for each actual arc considered. -/
def select (A : Adjacency n) (w : Weights n) : Adjacency n :=
  (RetainedTapeInput.allPairs n).foldl (fun H e => tryDrop H w e) A

theorem select_spec (A : Adjacency n) (w : Weights n) :
    (∀ s t, (graph (select A w)).Adj s t → (graph A).Adj s t) ∧
    ∀ s t, edgeDistance (graph (select A w)) (weights w) s t = edgeDistance (graph A) (weights w) s t := by
  unfold select
  generalize RetainedTapeInput.allPairs n = pending
  induction pending generalizing A with
  | nil => exact ⟨fun _ _ => id,fun _ _ => rfl⟩
  | cons e pending ih =>
    simp only [List.foldl_cons]
    have next := ih (tryDrop A w e)
    exact ⟨fun s t present => tryDrop_subset A w e s t (next.1 s t present),
      fun s t => (next.2 s t).trans (tryDrop_distance A w e s t)⟩

theorem select_accepted (A : Adjacency n) (w : Weights n) : accepts A (select A w) w = true := by
  let H := select A w
  have spec := select_spec A w
  change accepts A H w = true
  have contains : arcSet H ⊆ arcSet A := by
    rw [arcSet_value,arcSet_value]
    intro e inH
    exact (mem_graphEdges (graph A) e).mpr (spec.1 e.1 e.2 ((mem_graphEdges (graph H) e).mp inH))
  simp only [RationalCheckedReplacementRoutes.accepts,RationalCheckedReplacementRoutes.acceptsPrepared,
    RationalCheckedReplacementRoutes.routeAt_prepare,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨contains,fun e _ => ?_⟩
  by_cases actual : e ∈ arcSet A
  · have arc := (mem_graphEdges (graph A) e).mp ((arcSet_value A) ▸ actual)
    have bound : edgeDistance (graph H) (weights w) e.1 e.2 ≤ (weights w e : ℝ≥0∞) :=
      (spec.2 e.1 e.2).le.trans (edgeDistance_le_of_adj (weights w) arc)
    have route := (shortRoute_iff_distance H w e).mpr bound
    simp [actual,route]
  · simp [actual]

/-- Construct the replacement family from the automatically chosen subgraph. -/
def family (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  RationalCheckedReplacementFamily.cuts A (select A w) w

theorem family_accepted (A : Adjacency n) (w : Weights n) : ∃ L, family A w = some L := by
  unfold family RationalCheckedReplacementFamily.cuts
  dsimp only
  have passed := select_accepted A w
  unfold accepts at passed
  rw [ite_eq_left passed]
  exact ⟨_,rfl⟩

end DirectedFlowCutGap.RationalGreedyReplacementSubgraph
