import DirectedFlowCutGap.RationalEdgeThresholds
import DirectedFlowCutGap.RationalExactEdgeOracle

/-! Check a proposed replacement subgraph using the actual shortest-path
edge lists. A retained route never outweighs the original arc. -/
namespace DirectedFlowCutGap.RationalCheckedReplacementRoutes

open scoped NNReal NNRat ENNReal BigOperators
open IntegralNetworkFlow IntegralNetworkFlow.Tabulated
open BinaryFractionalWalkOracle (Adjacency graph decodeCost shortest shortest_valid)
open RationalEdgeThresholds (Weights cost weights)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)

variable {n : Nat}

/-- Return the actual edge sequence of a route no longer than the original arc. -/
def shortRoute (H : Adjacency n) (w : Weights n) (e : Edge n) : Option (List (Edge n)) := do
  let route ← (shortest (ResidualSearch.Enumeration.fin n) H (cost w) e.1 e.2).1
  if (BinaryRational.le route.cost (cost w e).1).1 then some route.edges else none

theorem shortRoute_sound (H : Adjacency n) (w : Weights n) (e : Edge n) {es : List (Edge n)}
    (accepted : shortRoute H w e = some es) :
    ∃ p : SimplePath (graph H) e.1 e.2, p.edges = es.toFinset ∧ p.edgeWeight (weights w) ≤ weights w e := by
  unfold shortRoute at accepted
  obtain ⟨q,computed,chosen⟩ := Option.bind_eq_some_iff.mp accepted
  have valid := shortest_valid (ResidualSearch.Enumeration.fin n) H (cost w) e.1 e.2 computed
  split at chosen
  · rename_i comparison
    cases chosen
    obtain ⟨p,listEq,pathCost⟩ := valid
    change q.edges = FlowTable.edgeList p at listEq
    change FractionalCoverRawCore.rational (BinaryRational.decode q.cost) = _ at pathCost
    have bound := (RawNonnegativeRational.Code.le_eq_true _ _).mp
      ((BinaryRational.le_decode _ _).symm ▸ comparison)
    refine ⟨p,?_,?_⟩
    · rw [listEq]
      ext f
      simp [FlowTable.edgeList,SimplePath.edges]
    · have boundQ : FractionalCoverRawCore.rational (BinaryRational.decode q.cost) ≤
          FractionalCoverRawCore.rational (decodeCost (cost w) e) := by exact_mod_cast bound
      rw [pathCost] at boundQ
      have cast : (FractionalCoverWalkOracle.pathCost
          (fun f => FractionalCoverRawCore.rational (decodeCost (cost w) f)) p : ℝ) ≤
          (FractionalCoverRawCore.rational (decodeCost (cost w) e) : ℝ) := by exact_mod_cast boundQ
      simp only [FractionalCoverWalkOracle.pathCost, SimplePath.edgeWeight,
        Rat.cast_sum, weights, FractionalCoverRawCore.rational] at cast ⊢
      exact_mod_cast cast
  · cases chosen

abbrev RouteTable (n : Nat) := Vector (Vector (Option (List (Edge n))) n) n

/-- Compute each pair's route once and retain its edge list for all cut lifts. -/
def prepare (H : Adjacency n) (w : Weights n) : RouteTable n :=
  Vector.ofFn fun s => Vector.ofFn fun t => shortRoute H w (s,t)

def routeAt (R : RouteTable n) (e : Edge n) : Option (List (Edge n)) := R[e.1.val][e.2.val]

@[simp] theorem routeAt_prepare (H : Adjacency n) (w : Weights n) (e : Edge n) :
    routeAt (prepare H w) e = shortRoute H w e := by
  simp [routeAt,prepare]

/-- Check subgraph containment and every original arc's replacement. -/
def acceptsPrepared (A H : Adjacency n) (R : RouteTable n) : Bool :=
  let original := arcSet A
  (decide (arcSet H ⊆ original)) && (RetainedTapeInput.allPairs n).all (fun e =>
    !(decide (e ∈ original)) || (routeAt R e).isSome)

def accepts (A H : Adjacency n) (w : Weights n) : Bool :=
  acceptsPrepared A H (prepare H w)

theorem accepts_sound (A H : Adjacency n) (w : Weights n) (accepted : accepts A H w = true) :
    graphEdges (graph H) ⊆ graphEdges (graph A) ∧
      ∀ e ∈ graphEdges (graph A), ∃ es : List (Edge n), shortRoute H w e = some es := by
  rw [← arcSet_value,← arcSet_value]
  simp only [accepts,acceptsPrepared,routeAt_prepare,Bool.and_eq_true] at accepted
  obtain ⟨included,checked⟩ := accepted
  refine ⟨of_decide_eq_true included,fun e member => ?_⟩
  have checkedArc := List.all_eq_true.mp checked e (RetainedTapeInput.mem_allPairs e)
  rw [decide_eq_true member] at checkedArc
  exact Option.isSome_iff_exists.mp checkedArc

/-- Delete an original arc exactly when its checked replacement meets the cut. -/
def liftCutPrepared (A : Adjacency n) (R : RouteTable n) (Y : Finset (Edge n)) : Finset (Edge n) :=
  (arcSet A).filter fun e =>
    ((routeAt R e).any fun es => es.any fun f => decide (f ∈ Y)) = true

def liftCut (A H : Adjacency n) (w : Weights n) (Y : Finset (Edge n)) : Finset (Edge n) :=
  liftCutPrepared A (prepare H w) Y

theorem mem_liftCut (A H : Adjacency n) (w : Weights n) (Y : Finset (Edge n)) (e : Edge n) :
    e ∈ liftCut A H w Y ↔ e ∈ graphEdges (graph A) ∧
      ∃ es, shortRoute H w e = some es ∧ ∃ f ∈ es, f ∈ Y := by
  simp only [liftCut,liftCutPrepared,routeAt_prepare,Finset.mem_filter,arcSet_value]
  cases shortRoute H w e <;> simp [Option.any,List.any_eq_true]

private theorem deleted_walk_exists (A H : Adjacency n) (w : Weights n) (Y : Finset (Edge n))
    (checked : accepts A H w = true) {s t : Fin n}
    (p : DirectedWalk (edgeDeletedGraph (graph A) (liftCut A H w Y)) s t) :
    Nonempty (DirectedWalk (edgeDeletedGraph (graph H) Y) s t) := by
  induction p with
  | refl s => exact ⟨.refl s⟩
  | @cons a b t arc tail ih =>
    have actual := (mem_graphEdges (graph A) (a,b)).mpr arc.1
    obtain ⟨es,route⟩ := (accepts_sound A H w checked).2 (a,b) actual
    obtain ⟨q,edges,_⟩ := shortRoute_sound H w (a,b) route
    have avoids : q.EdgeAvoids Y := by
      intro f member selected
      rw [edges,List.mem_toFinset] at member
      exact arc.2 ((mem_liftCut A H w Y (a,b)).mpr ⟨actual,es,route,f,member,selected⟩)
    obtain ⟨first⟩ := (nonempty_simplePath_iff_directedWalk).mp ⟨q.liftEdgeAvoiding Y avoids⟩
    obtain ⟨last⟩ := ih
    exact ⟨first.append last⟩

theorem liftCut_hit (A H : Adjacency n) (w : Weights n) (Y : Finset (Edge n))
    (checked : accepts A H w = true) {s t : Fin n} (cut : EdgeCutsPair (graph H) Y s t) :
    EdgeCutsPair (graph A) (liftCut A H w Y) s t := by
  rw [edgeCutsPair_iff_no_deleted_walk] at cut ⊢
  rintro ⟨p⟩
  exact cut (deleted_walk_exists A H w Y checked p)

/-- A certified replacement preserves every original threshold obligation. -/
theorem liftCut_good (A H : Adjacency n) (w : Weights n) (Y : Finset (Edge n))
    (checked : accepts A H w = true) (valid : RationalEdgeDecomposition.Good H w Y) :
    RationalEdgeDecomposition.Good A w (liftCut A H w Y) := by
  refine ⟨fun e member => ((mem_liftCut A H w Y e).mp member).1,fun s t demand => ?_⟩
  apply liftCut_hit A H w Y checked
  apply valid.2 s t
  apply (RationalEdgeThresholds.demands_iff H w (s,t)).mpr
  have far := (RationalEdgeThresholds.demands_iff A w (s,t)).mp demand
  apply (coe_le_edgeDistance_iff (graph H) (weights w) s t 1).mpr
  intro p
  let lifted : SimplePath (graph A) s t := p.changeGraph fun i =>
    (mem_graphEdges (graph A) (p.edgeAt i)).mp ((accepts_sound A H w checked).1
      ((mem_graphEdges (graph H) (p.edgeAt i)).mpr (p.adjacent i)))
  exact (coe_le_edgeDistance_iff (graph A) (weights w) s t 1).mp far lifted

private theorem count_get {T : Type*} (xs : List T) (p : T → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin xs.length => p (xs.get i)).card =
      xs.countP (fun x => decide (p x)) := by
  let labels := List.finRange xs.length
  have values : labels.map xs.get = xs := by
    change (List.ofFn fun i : Fin xs.length => i).map xs.get = xs
    rw [List.map_ofFn]
    exact List.ofFn_get xs
  have univ : labels.toFinset = Finset.univ := by ext i; simp [labels]
  calc
    _ = (labels.toFinset.filter fun i : Fin xs.length => p (xs.get i)).card := by rw [univ]
    _ = labels.countP (fun i : Fin xs.length => decide (p (xs.get i))) :=
      (List.nodup_finRange xs.length).card_eq_countP
    _ = (labels.map xs.get).countP (fun x => decide (p x)) := by simp only [List.countP_map,Function.comp_def]
    _ = _ := by rw [values]

/-- The probability of a route meeting the cut is bounded by the sum of
its edge probabilities. The checked length prevents any marginal loss. -/
theorem liftCuts_marginal (A H : Adjacency n) (w : Weights n) (L : List (Finset (Edge n)))
    (checked : accepts A H w = true) {α : ℝ} (nonneg : 0 ≤ α)
    (marginal : ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / L.length ≤ α * (weights w e : ℝ))
    (e : Edge n) :
    ((L.map (fun X => liftCut A H w X)).countP (fun X => decide (e ∈ X)) : ℝ) / L.length ≤
      α * (weights w e : ℝ) := by
  rw [List.countP_map]
  dsimp only [Function.comp_def]
  rw [← count_get L (fun X => e ∈ liftCut A H w X)]
  let reached := Finset.univ.filter fun i : Fin L.length => e ∈ liftCut A H w (L.get i)
  change (reached.card : ℝ) / L.length ≤ _
  by_cases actual : e ∈ graphEdges (graph A)
  · obtain ⟨es,route⟩ := (accepts_sound A H w checked).2 e actual
    obtain ⟨p,edges,weight⟩ := shortRoute_sound H w e route
    let hits (f : Edge n) := Finset.univ.filter fun i : Fin L.length => f ∈ L.get i
    have covered : reached ⊆ p.edges.biUnion hits := by
      intro i selected
      obtain ⟨_,xs,hxs,f,member,hit⟩ := (mem_liftCut A H w (L.get i) e).mp (Finset.mem_filter.mp selected).2
      have same := Option.some.inj (route.symm.trans hxs)
      subst xs
      exact Finset.mem_biUnion.mpr ⟨f,edges.symm ▸ List.mem_toFinset.mpr member,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i,hit⟩⟩
    have card : reached.card ≤ ∑ f ∈ p.edges, (hits f).card :=
      (Finset.card_le_card covered).trans Finset.card_biUnion_le
    have cast : (reached.card : ℝ) ≤ ∑ f ∈ p.edges, ((hits f).card : ℝ) := by exact_mod_cast card
    calc
      _ ≤ (∑ f ∈ p.edges, ((hits f).card : ℝ)) / L.length :=
        div_le_div_of_nonneg_right cast (Nat.cast_nonneg _)
      _ = ∑ f ∈ p.edges, ((hits f).card : ℝ) / L.length := Finset.sum_div ..
      _ ≤ ∑ f ∈ p.edges, α * (weights w f : ℝ) := Finset.sum_le_sum (fun f _ => by
        change ((Finset.univ.filter fun i : Fin L.length => f ∈ L.get i).card : ℝ) / L.length ≤ _
        rw [count_get L (fun X => f ∈ X)]
        exact marginal f)
      _ = α * (p.edgeWeight (weights w) : ℝ) := by rw [SimplePath.edgeWeight,NNReal.coe_sum,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr weight) nonneg
  · have noHits : reached = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i member
      exact actual ((mem_liftCut A H w (L.get i) e).mp (Finset.mem_filter.mp member).2).1
    rw [noHits,Finset.card_empty,Nat.cast_zero,zero_div]
    exact mul_nonneg nonneg (NNReal.coe_nonneg _)

end DirectedFlowCutGap.RationalCheckedReplacementRoutes
