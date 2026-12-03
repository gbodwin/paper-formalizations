import DirectedFlowCutGap.EdgeFactorWeakConnectivityCheck
import DirectedFlowCutGap.RationalEdgeFactorRegions
import DirectedFlowCutGap.RationalInstanceEdgeFactor
import DirectedFlowCutGap.ExactEdgeFactorBoundaries
import DirectedFlowCutGap.ExactEdgeFactorHalfBudget
import DirectedFlowCutGap.ExactSmallEdgeFactors
import DirectedFlowCutGap.ExactFourEdgeFactors
import DirectedFlowCutGap.EdgeFactorOrderedGeneration
import DirectedFlowCutGap.EdgeFactorOrientation
import DirectedFlowCutGap.EdgeFactorTieOrder
import DirectedFlowCutGap.RationalNearUnitEdgeFactor

/-! Compute the paper's least integer edge factor for a rational total
weight. This enumerates all labelled graphs and demand sets, then a
finite list of rational assignments that covers every real price query. -/
namespace DirectedFlowCutGap.RationalUniversalEdgeFactor

open scoped BigOperators NNReal NNRat ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open ExactFlowCutGap (EdgeBound efg efg_le efg_round_atMost)
open RationalEdgeFactorRegions (Edge pairs mem_pairs rows rows_iff encode encode_value)
open RationalFacetCandidates (candidates candidates_sound)
open EdgeFactorOrientation (preferred preferred_relabel preferred_or_transpose transpose graph_transpose)

private def adjacencyOf {n : ℕ} (edges : List (Edge n)) : Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide ((u,v) ∈ edges)

private theorem adjacencyOf_iff {n : ℕ} (edges : List (Edge n)) (u v : Fin n) :
    (graph (adjacencyOf edges)).Adj u v ↔ (u,v) ∈ edges := by
  change (adjacencyOf edges)[u.val][v.val] = true ↔ _
  simp [adjacencyOf]

private def graphs (n : ℕ) : List (Adjacency n) :=
  (pairs n).sublists.map adjacencyOf

private theorem graphs_complete {n : ℕ} (G : Digraph (Fin n)) :
    ∃ A ∈ graphs n, graph A=G := by
  classical
  let edges := (pairs n).filter fun e => decide (G.Adj e.1 e.2)
  refine ⟨adjacencyOf edges,List.mem_map.mpr ⟨edges,List.mem_sublists.mpr List.filter_sublist,rfl⟩,?_⟩
  ext u v
  rw [adjacencyOf_iff]
  simp [edges,mem_pairs]

private abbrev RegionCandidates (n : ℕ) :=
  Adjacency n → ℚ≥0 → List (Edge n) → List (RationalEdgeFactorRegions.Values n ℚ)

private def facets {n : ℕ} : RegionCandidates n := fun A W P => candidates (rows A W P)

private def Sound {n : ℕ} (enumerate : RegionCandidates n) (W : ℚ≥0) : Prop :=
  ∀ A P q, q ∈ enumerate A W P → RationalFourierMotzkin.Satisfies (rows A W P) q

private def Complete {n : ℕ} (enumerate : RegionCandidates n) (W : ℚ≥0) : Prop :=
  ∀ (A : Adjacency n) (w c : Edge n → ℝ≥0) (P : List (Edge n)),
    totalEdgeWeight (graph A) w ≤ (W : ℝ≥0) →
    (∀ p ∈ P, p ∈ edgeThresholdDemands (graph A) w) →
    ∃ q ∈ enumerate A W P,
      let x : RationalEdgeFactorRegions.Values n ℝ := fun i => q i
      RationalEdgeFactorRegions.Valid A W P x ∧
        weightedEdgeCost (graph A) c (RationalEdgeFactorRegions.weight x) ≤ weightedEdgeCost (graph A) c w

private def caseFactors {n : ℕ} (graphChoices : List (Adjacency n)) (demandPairs : Adjacency n → List (Edge n))
    (enumerate : RegionCandidates n) (W : ℚ≥0) : List ℕ :=
  graphChoices.flatMap fun A => (demandPairs A).sublists.flatMap fun P =>
    (enumerate A W P).map fun q => RationalInstanceEdgeFactor.leastSupported A (encode q)

private def candidateMax {n : ℕ} (graphChoices : List (Adjacency n)) (demandPairs : Adjacency n → List (Edge n))
    (enumerate : RegionCandidates n) (W : ℚ≥0) : ℕ :=
  (caseFactors graphChoices demandPairs enumerate W).max?.getD 0

def compute : (n : ℕ) → ℚ≥0 → ℕ
  | 0,_ => 0
  | n+1,W => candidateMax (graphs (n+1)) (fun _ => pairs (n+1)) facets W

private theorem compute_positive {n : ℕ} (hn : 0<n) (W : ℚ≥0) :
    compute n W = candidateMax (graphs n) (fun _ => pairs n) facets W := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ => rfl

private theorem empty_edge_factor (W : ℝ≥0) : efg 0 W = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply efg_le
  intro G w _
  refine ⟨by norm_num,fun _ => ⟨∅,Finset.empty_subset _,fun s => s.elim0,?_⟩⟩
  simp [edgeCutCost]

private theorem factor_le {n : ℕ} (hn : 0<n) (W : ℚ≥0) {f : ℕ}
    {graphChoices : List (Adjacency n)} {demandPairs : Adjacency n → List (Edge n)}
    {enumerate : RegionCandidates n} (sound : Sound enumerate W)
    (occurs : f ∈ caseFactors graphChoices demandPairs enumerate W) : f ≤ efg n (W : ℝ≥0) := by
  obtain ⟨A,_,later⟩ := List.mem_flatMap.mp occurs
  obtain ⟨P,_,last⟩ := List.mem_flatMap.mp later
  obtain ⟨q,q_mem,rfl⟩ := List.mem_map.mp last
  have good := (rows_iff A W P (fun i => (q i : ℝ))).mp
    (RationalFourierMotzkin.rational_to_real _ _ (sound A P q q_mem))
  rw [RationalInstanceEdgeFactor.leastSupported_eq]
  apply RationalInstanceEdgeFactor.least_le_of_factor
  rw [encode_value q good.nonneg]
  exact efg_round_atMost hn _ _ (RationalEdgeFactorRegions.weight_budget good)

private theorem max_le {n : ℕ} (hn : 0<n) {graphChoices : List (Adjacency n)}
    {demandPairs : Adjacency n → List (Edge n)} {enumerate : RegionCandidates n}
    (W : ℚ≥0) (sound : Sound enumerate W) :
    candidateMax graphChoices demandPairs enumerate W ≤ efg n (W : ℝ≥0) := by
  unfold candidateMax
  cases top : (caseFactors graphChoices demandPairs enumerate W).max? with
  | none => simp
  | some _ => exact factor_le hn W sound (List.max?_eq_some_iff.mp top).1

private theorem factor_le_max {n : ℕ} {graphChoices : List (Adjacency n)}
    {demandPairs : Adjacency n → List (Edge n)} {enumerate : RegionCandidates n}
    (W : ℚ≥0) {f : ℕ} (occurs : f ∈ caseFactors graphChoices demandPairs enumerate W) :
    f ≤ candidateMax graphChoices demandPairs enumerate W := by
  unfold candidateMax
  cases top : (caseFactors graphChoices demandPairs enumerate W).max? with
  | none => exact (List.not_mem_nil ((List.max?_eq_none_iff.mp top) ▸ occurs)).elim
  | some k => exact (List.max?_eq_some_iff.mp top).2 _ occurs

private theorem max_factor_on {n : ℕ} {graphChoices : List (Adjacency n)}
    {demandPairs : Adjacency n → List (Edge n)} {enumerate : RegionCandidates n}
    (W : ℚ≥0) (complete : Complete enumerate W)
    (available : ∀ A w p, p ∈ edgeThresholdDemands (graph A) w →
      Nonempty (SimplePath (graph A) p.1 p.2) → p ∈ demandPairs A)
    (A : Adjacency n) (admitted : A ∈ graphChoices) (w : Edge n → ℝ≥0)
    (total : totalEdgeWeight (graph A) w ≤ (W : ℝ≥0)) :
    HasEdgeRoundingFactor (graph A) w (candidateMax graphChoices demandPairs enumerate W : ℝ) := by
  classical
  refine ⟨by positivity,fun c => ?_⟩
  let P := (demandPairs A).filter fun p => decide (p ∈ edgeThresholdDemands (graph A) w)
  have demands (p : Edge n) (member : p ∈ P) : p ∈ edgeThresholdDemands (graph A) w :=
    decide_eq_true_eq.mp (List.mem_filter.mp member).2
  obtain ⟨q,q_mem,good,cheaper⟩ := complete A w c P total demands
  let f := RationalInstanceEdgeFactor.leastSupported A (encode q)
  have f_mem : f ∈ caseFactors graphChoices demandPairs enumerate W := List.mem_flatMap.mpr ⟨A,admitted,
    List.mem_flatMap.mpr ⟨P,List.mem_sublists.mpr List.filter_sublist,List.mem_map.mpr ⟨q,q_mem,rfl⟩⟩⟩
  have factor : HasEdgeRoundingFactor (graph A) (RationalEdgeThresholds.weights (encode q)) (f : ℝ) := by
    change HasEdgeRoundingFactor _ _ (RationalInstanceEdgeFactor.leastSupported A (encode q) : ℝ)
    rw [RationalInstanceEdgeFactor.leastSupported_eq]
    exact RationalInstanceEdgeFactor.least_valid A (encode q)
  rw [encode_value q good.nonneg] at factor
  obtain ⟨X,arcs,valid,cost⟩ := factor.round c
  refine ⟨X,arcs,?_,?_⟩
  · intro s t demand path
    have retained : (s,t) ∈ P :=
      List.mem_filter.mpr ⟨available A w (s,t) demand ⟨path⟩, decide_eq_true_eq.mpr demand⟩
    exact valid s t (RationalEdgeFactorRegions.weight_threshold good retained) path
  have numeric : (f : ℝ) ≤ candidateMax graphChoices demandPairs enumerate W := by
    exact_mod_cast factor_le_max W f_mem
  calc
    _ ≤ (f : ℝ)*(weightedEdgeCost (graph A) c (RationalEdgeFactorRegions.weight (fun i => (q i : ℝ))) : ℝ) := cost
    _ ≤ (f : ℝ)*(weightedEdgeCost (graph A) c w : ℝ) :=
      mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr cheaper) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right numeric (NNReal.coe_nonneg _)

/-- On rational budgets the executable maximum is the exact universal
integer factor, including all real weight vectors at that budget. -/
theorem compute_eq (n : ℕ) (W : ℚ≥0) : compute n W = efg n (W : ℝ≥0) := by
  by_cases zero : n=0
  · subst n
    exact (empty_edge_factor _).symm
  · have hn := Nat.pos_of_ne_zero zero
    rw [compute_positive hn]
    apply le_antisymm (max_le hn W (fun A P q found => candidates_sound (rows A W P) q found))
    apply efg_le
    intro G w total
    obtain ⟨A,admitted,rfl⟩ := graphs_complete G
    exact max_factor_on W (fun A w c P => RationalEdgeFactorRegions.region_minimize A W w c P)
      (fun _ _ p _ _ => mem_pairs p) A admitted w total.le

private def distinctPairs (n : ℕ) : List (Edge n) :=
  (pairs n).filter fun e => decide (e.1 ≠ e.2)

private def looplessGraphs (n : ℕ) : List (Adjacency n) :=
  (distinctPairs n).sublists.map adjacencyOf

private def eligible {n : ℕ} (A : Adjacency n) : Bool :=
  preferred A && EdgeFactorWeakConnectivity.check A && EdgeFactorTieOrder.check A

private def orderedGraphs (n : ℕ) : List (Adjacency n) :=
  ((EdgeFactorOrderedGeneration.edgeLists n).map adjacencyOf).filter eligible

private theorem component_map {V U : Type*} {G : Digraph V} {H : Digraph U} (f : V → U)
    (each : ∀ u v, G.Adj u v → EdgeFactorWeakConnectivity.SameComponent H (f u) (f v))
    {s t : V} (linked : EdgeFactorWeakConnectivity.SameComponent G s t) :
    EdgeFactorWeakConnectivity.SameComponent H (f s) (f t) := by
  induction linked with
  | rel u v edge => exact each u v edge
  | refl => exact .refl _
  | symm _ _ _ prior => exact .symm _ _ prior
  | trans _ _ _ _ _ before after => exact .trans _ _ _ before after

private theorem loopless_complete {n : ℕ} (G : Digraph (Fin n)) (loopless : ∀ v, ¬G.Adj v v) :
    ∃ A ∈ looplessGraphs n, graph A = G := by
  classical
  let edges := (distinctPairs n).filter fun e => decide (G.Adj e.1 e.2)
  refine ⟨adjacencyOf edges,List.mem_map.mpr ⟨edges,List.mem_sublists.mpr List.filter_sublist,rfl⟩,?_⟩
  ext s t
  rw [adjacencyOf_iff]
  simp only [edges, List.mem_filter, decide_eq_true_eq]
  refine ⟨And.right, fun present => ⟨?_,present⟩⟩
  have different : s ≠ t := by
    rintro rfl
    exact loopless s present
  exact List.mem_filter.mpr ⟨mem_pairs (s,t),decide_eq_true_eq.mpr different⟩

private theorem demanded_path_reachable {n : ℕ} (A : Adjacency n) (w : Edge n → ℝ≥0) (p : Edge n)
    (far : p ∈ edgeThresholdDemands (graph A) w) (path : Nonempty (SimplePath (graph A) p.1 p.2)) :
    p ∈ EdgeFactorSearchDomain.reachablePairs A := by
  have different : p.1 ≠ p.2 := by
    obtain ⟨s,t⟩ := p
    change s ≠ t
    rintro rfl
    have bad : (1 : ℝ≥0∞) ≤ 0 := by
      simpa only [edgeThresholdDemands, Set.mem_ofPred_eq, edgeDistance_self] using far
    exact (not_le_of_gt zero_lt_one) bad
  exact (EdgeFactorSearchDomain.mem_reachablePairs A p).mpr ⟨different,path⟩

private theorem active_factor_on_preferred {n : ℕ} (W : ℚ≥0) (A : Adjacency n)
    (loopless : ∀ v, ¬(graph A).Adj v v) (retained : preferred A = true)
    (connected : EdgeFactorWeakConnectivity.WeaklyConnected (graph A)) (w : Edge n → ℝ≥0)
    (budget : totalEdgeWeight (graph A) w ≤ (W : ℝ≥0)) :
    HasEdgeRoundingFactor (graph A) w
      (candidateMax (orderedGraphs n) EdgeFactorSearchDomain.reachablePairs
        RationalEdgeFactorRegions.boundedActiveCandidates W : ℝ) := by
  obtain ⟨e,ordered,tied⟩ := EdgeFactorTieOrder.exists_checked_relabel A
  let B := EdgeFactorDegreeOrder.relabel e A
  have noLoops (v : Fin n) : ¬ (graph B).Adj v v := by
    intro adjacent
    exact loopless (e v) ((EdgeFactorDegreeOrder.relabel_adj e A v v).mp adjacent)
  obtain ⟨edges,listed,represents⟩ := EdgeFactorOrderedGeneration.edgeLists_complete B noLoops
    ((EdgeFactorDegreeOrder.degreeOrdered_iff B).mp ordered)
  have sameGraph : graph (adjacencyOf edges) = graph B := by
    ext s t
    exact (adjacencyOf_iff edges s t).trans (represents s t)
  have sameComponent : EdgeFactorWeakConnectivity.WeaklyConnected (graph B) := by
    intro s t
    have each (u v : Fin n) (adjacent : (graph A).Adj u v) :
        EdgeFactorWeakConnectivity.SameComponent (graph B) (e.symm u) (e.symm v) := by
      apply Relation.EqvGen.rel
      apply (EdgeFactorDegreeOrder.relabel_adj e A (e.symm u) (e.symm v)).mpr
      simpa only [Equiv.apply_symm_apply] using adjacent
    simpa only [Equiv.symm_apply_apply] using component_map e.symm each (connected (e s) (e t))
  have admitted : B ∈ orderedGraphs n := by
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨edges,listed,EdgeFactorDegreeOrder.graph_injective sameGraph⟩,?_⟩
    have admitsOrientation : preferred B = true := by simpa only [B,preferred_relabel] using retained
    rw [eligible,admitsOrientation,(EdgeFactorWeakConnectivity.check_iff B).mpr sameComponent,tied]
    rfl
  let weight : Edge n → ℝ≥0 := fun p => w ((Equiv.prodCongr e e) p)
  have relabeled : totalEdgeWeight (graph B) weight ≤ (W : ℝ≥0) := by
    rw [EdgeFactorDegreeOrder.relabel_total e A w]
    exact budget
  apply EdgeFactorDegreeOrder.transfer_factor e A w
  exact max_factor_on W (fun A w c P => RationalEdgeFactorRegions.bounded_active_region_minimize A W w c P)
    demanded_path_reachable B admitted weight relabeled

private theorem activeMax_exact {n : ℕ} (hn : 0<n) (W : ℚ≥0) :
    candidateMax (orderedGraphs n) EdgeFactorSearchDomain.reachablePairs
      RationalEdgeFactorRegions.boundedActiveCandidates W = efg n (W : ℝ≥0) := by
  apply le_antisymm (max_le hn W
    (fun A P _ valid => RationalEdgeFactorRegions.boundedActiveCandidates_sound A W P valid))
  apply efg_le
  intro G w total
  apply EdgeFactorSearchDomain.transfer_factor G w
  let reduced := EdgeFactorSearchDomain.withoutLoops G
  let center : Fin n := ⟨0,hn⟩
  let H := EdgeFactorWeakConnectivity.bridged reduced center
  let weight := actualEdgeWeight reduced w
  apply EdgeFactorWeakConnectivity.transfer_factor reduced center w
  have noLoops : ∀ v, ¬H.Adj v v :=
    EdgeFactorWeakConnectivity.bridged_loopless reduced center (EdgeFactorSearchDomain.no_self_edge G)
  obtain ⟨A,_,same⟩ := loopless_complete H noLoops
  have budget : totalEdgeWeight (graph A) weight ≤ (W : ℝ≥0) := by
    rw [same]
    change totalEdgeWeight (EdgeFactorWeakConnectivity.bridged reduced center) (actualEdgeWeight reduced w) ≤ _
    rw [EdgeFactorWeakConnectivity.total_same]
    exact (EdgeFactorSearchDomain.total_le G w).trans_eq total
  have loopless (v : Fin n) : ¬(graph A).Adj v v := by rw [same]; exact noLoops v
  have connected : EdgeFactorWeakConnectivity.WeaklyConnected (graph A) := by
    rw [same]
    exact EdgeFactorWeakConnectivity.bridged_connected reduced center
  change HasEdgeRoundingFactor H weight _
  rw [← same]
  rcases preferred_or_transpose A with forward | backward
  · exact active_factor_on_preferred W A loopless forward connected weight budget
  · apply EdgeFactorReversal.transfer_factor (graph A) weight
    rw [← graph_transpose A]
    have reversedLoopless (v : Fin n) : ¬(graph (transpose A)).Adj v v := by
      rw [graph_transpose]
      exact loopless v
    have reversedConnected : EdgeFactorWeakConnectivity.WeaklyConnected (graph (transpose A)) := by
      rw [graph_transpose]
      intro s t
      have each (u v : Fin n) (edge : (graph A).Adj u v) :
          EdgeFactorWeakConnectivity.SameComponent (EdgeFactorReversal.reverseGraph (graph A)) u v :=
        .symm _ _ (.rel _ _ edge)
      exact component_map id each (connected s t)
    have reversedBudget : totalEdgeWeight (graph (transpose A)) (fun e => weight e.swap) ≤ (W : ℝ≥0) := by
      rw [graph_transpose,EdgeFactorReversal.total_reverse]
      exact budget
    exact active_factor_on_preferred W (transpose A) reversedLoopless backward reversedConnected (fun e => weight e.swap) reversedBudget

/-- Stop after the running maximum reaches a valid universal bound. -/
def maxUntil {A : Type*} (limit : ℕ) (measure : A → ℕ) : List A → ℕ → ℕ
  | [],best => best
  | item::rest,best =>
    let next := max best (measure item)
    if limit ≤ next then next else maxUntil limit measure rest next

theorem maxUntil_spec {A : Type*} (limit : ℕ) (measure : A → ℕ) (items : List A)
    (known : ∀ item ∈ items, measure item ≤ limit) (best : ℕ) :
    let result := maxUntil limit measure items best
    best ≤ result ∧ (∀ item ∈ items, measure item ≤ result) ∧
      ∀ bound, best ≤ bound → (∀ item ∈ items, measure item ≤ bound) → result ≤ bound := by
  induction items generalizing best with
  | nil => exact ⟨le_rfl,by simp,fun _ h _ => h⟩
  | cons item rest ih =>
    let next := max best (measure item)
    have old : best ≤ next := le_max_left _ _
    have head : measure item ≤ next := le_max_right _ _
    have tail : ∀ a ∈ rest, measure a ≤ limit := fun a h => known a (List.mem_cons_of_mem _ h)
    let result := if limit ≤ next then next else maxUntil limit measure rest next
    change best ≤ result ∧ (∀ a ∈ item::rest, measure a ≤ result) ∧
      ∀ bound, best ≤ bound → (∀ a ∈ item::rest, measure a ≤ bound) → result ≤ bound
    dsimp only [result]
    by_cases done : limit ≤ next
    · rw [ite_eq_left done]
      refine ⟨old,?_,?_⟩
      · intro a inList
        rcases List.mem_cons.mp inList with rfl | later
        · exact head
        · exact (tail a later).trans done
      · intro bound before allowed
        exact (max_le_iff.mpr ⟨before,allowed item (List.mem_cons_self ..)⟩ : next ≤ bound)
    · rw [ite_eq_right done]
      obtain ⟨nextLe,each,least⟩ := ih tail next
      refine ⟨old.trans nextLe,?_,?_⟩
      · intro a inList
        rcases List.mem_cons.mp inList with rfl | later
        · exact head.trans nextLe
        · exact each a later
      · intro bound before allowed
        exact least bound (max_le_iff.mpr ⟨before,allowed item (List.mem_cons_self ..)⟩)
          (fun a later => allowed a (List.mem_cons_of_mem _ later))

private def candidateForGraph {n : ℕ} (limit : ℕ) (demandPairs : Adjacency n → List (Edge n))
    (enumerate : RegionCandidates n) (W : ℚ≥0) (A : Adjacency n) : ℕ :=
  maxUntil limit (fun P =>
    maxUntil limit (fun q => RationalInstanceEdgeFactor.leastSupported A (encode q)) (enumerate A W P) 0)
    (demandPairs A).sublists 0

private def candidateMaxUntil {n : ℕ} (limit : ℕ) (graphChoices : List (Adjacency n))
    (demandPairs : Adjacency n → List (Edge n)) (enumerate : RegionCandidates n) (W : ℚ≥0) : ℕ :=
  maxUntil limit (candidateForGraph limit demandPairs enumerate W) graphChoices 0

set_option maxHeartbeats 850000 in
private theorem candidateMaxUntil_eq {n limit : ℕ} (hn : 0<n) (W : ℚ≥0)
    (graphChoices : List (Adjacency n)) (demandPairs : Adjacency n → List (Edge n))
    (enumerate : RegionCandidates n) (sound : Sound enumerate W) (ceiling : efg n (W : ℝ≥0) ≤ limit) :
    candidateMaxUntil limit graphChoices demandPairs enumerate W = candidateMax graphChoices demandPairs enumerate W := by
  let point := fun (A : Adjacency n) (q : RationalEdgeFactorRegions.Values n ℚ) =>
    RationalInstanceEdgeFactor.leastSupported A (encode q)
  let byDemand := fun (A : Adjacency n) P => maxUntil limit (point A) (enumerate A W P) 0
  let byGraph := fun A => maxUntil limit (byDemand A) (demandPairs A).sublists 0
  have occurs (A) (listed : A ∈ graphChoices) (P) (considered : P ∈ (demandPairs A).sublists)
      (q) (valid : q ∈ enumerate A W P) : point A q ∈ caseFactors graphChoices demandPairs enumerate W :=
    List.mem_flatMap.mpr ⟨A,listed,List.mem_flatMap.mpr ⟨P,considered,List.mem_map.mpr ⟨q,valid,rfl⟩⟩⟩
  have pointBound A (listed : A ∈ graphChoices) P (considered : P ∈ (demandPairs A).sublists) :
      ∀ q ∈ enumerate A W P, point A q ≤ limit := by
    intro q valid
    exact (factor_le hn W sound (occurs A listed P considered q valid)).trans ceiling
  have demandBound A (listed : A ∈ graphChoices) :
      ∀ P ∈ (demandPairs A).sublists, byDemand A P ≤ limit := by
    intro P considered
    exact (maxUntil_spec limit (point A) _ (pointBound A listed P considered) 0).2.2 _ (Nat.zero_le _)
      (pointBound A listed P considered)
  have graphBound : ∀ A ∈ graphChoices, byGraph A ≤ limit := by
    intro A listed
    exact (maxUntil_spec limit (byDemand A) _ (demandBound A listed) 0).2.2 _ (Nat.zero_le _) (demandBound A listed)
  have whole := maxUntil_spec limit byGraph graphChoices graphBound 0
  apply le_antisymm
  · apply whole.2.2 _ (Nat.zero_le _)
    intro A listed
    apply (maxUntil_spec limit (byDemand A) _ (demandBound A listed) 0).2.2 _ (Nat.zero_le _)
    intro P considered
    apply (maxUntil_spec limit (point A) _ (pointBound A listed P considered) 0).2.2 _ (Nat.zero_le _)
    intro q valid
    exact factor_le_max W (occurs A listed P considered q valid)
  · unfold candidateMax
    cases top : (caseFactors graphChoices demandPairs enumerate W).max? with
    | none => exact Nat.zero_le _
    | some amount =>
      have found := (List.max?_eq_some_iff.mp top).1
      obtain ⟨A,listed,h⟩ := List.mem_flatMap.mp found
      obtain ⟨P,considered,hq⟩ := List.mem_flatMap.mp h
      obtain ⟨q,valid,rfl⟩ := List.mem_map.mp hq
      exact ((maxUntil_spec limit (point A) _ (pointBound A listed P considered) 0).2.1 q valid).trans
        (((maxUntil_spec limit (byDemand A) _ (demandBound A listed) 0).2.1 P considered).trans (whole.2.1 A listed))

private theorem demandCandidate_bound {n limit : ℕ} (hn : 0 < n) (W : ℚ≥0)
    (demandPairs : Adjacency n → List (Edge n)) (enumerate : RegionCandidates n)
    (sound : Sound enumerate W) (ceiling : efg n (W : ℝ≥0) ≤ limit) (A : Adjacency n)
    (P : List (Edge n)) (included : P ∈ (demandPairs A).sublists) :
    maxUntil limit (fun q => RationalInstanceEdgeFactor.leastSupported A (encode q)) (enumerate A W P) 0 ≤ limit := by
  let point := fun q => RationalInstanceEdgeFactor.leastSupported A (encode q)
  have each (q) (listed : q ∈ enumerate A W P) : point q ≤ limit := by
    have occurs : point q ∈ caseFactors [A] demandPairs enumerate W :=
      List.mem_flatMap.mpr ⟨A,List.mem_singleton_self _,List.mem_flatMap.mpr
        ⟨P,included,List.mem_map.mpr ⟨q,listed,rfl⟩⟩⟩
    exact (factor_le hn W sound occurs).trans ceiling
  exact (maxUntil_spec limit point _ each 0).2.2 limit (Nat.zero_le _) each

private theorem graphCandidate_bound {n limit : ℕ} (hn : 0 < n) (W : ℚ≥0)
    (demandPairs : Adjacency n → List (Edge n)) (enumerate : RegionCandidates n)
    (sound : Sound enumerate W) (ceiling : efg n (W : ℝ≥0) ≤ limit) (A : Adjacency n) :
    candidateForGraph limit demandPairs enumerate W A ≤ limit := by
  let byDemand := fun P =>
    maxUntil limit (fun q => RationalInstanceEdgeFactor.leastSupported A (encode q)) (enumerate A W P) 0
  have bounded : ∀ P ∈ (demandPairs A).sublists, byDemand P ≤ limit :=
    demandCandidate_bound hn W demandPairs enumerate sound ceiling A
  exact (maxUntil_spec limit byDemand _ bounded 0).2.2 limit (Nat.zero_le _) bounded

private theorem reached_ceiling_fold {A : Type*} (limit : ℕ) (measure : A → ℕ) (items : List A) (best : ℕ)
    (finished : limit ≤ best) :
    items.foldl (fun seen item => if limit ≤ seen then seen else max seen (measure item)) best = best := by
  induction items with
  | nil => rfl
  | cons item rest ih => simpa only [List.foldl_cons,ite_eq_left finished] using ih

private theorem foldl_maxUntil {A : Type*} (limit : ℕ) (measure : A → ℕ) (items : List A) (best : ℕ)
    (bounded : ∀ a ∈ items, measure a ≤ limit) :
    items.foldl (fun seen item => if limit ≤ seen then seen else max seen (measure item)) best =
      maxUntil limit measure items best := by
  induction items generalizing best with
  | nil => rfl
  | cons item rest ih =>
    by_cases finished : limit ≤ best
    · have atMost := (bounded item (List.mem_cons_self ..)).trans finished
      rw [reached_ceiling_fold limit measure _ _ finished,maxUntil,max_eq_left atMost,ite_eq_left finished]
    · simp only [List.foldl_cons,ite_eq_right finished,maxUntil]
      by_cases reached : limit ≤ max best (measure item)
      · rw [ite_eq_left reached,reached_ceiling_fold limit measure _ _ reached]
      · rw [ite_eq_right reached]
        exact ih _ (fun a member => bounded a (List.mem_cons_of_mem _ member))

private def streamedMaximum {A : Type*} (limit : ℕ) (measure : List A → ℕ) (items : List A) : ℕ :=
  EdgeFactorOrderedGeneration.foldSublistsUntil (fun best : ℕ => decide (limit ≤ best))
    (fun best choice => max best (measure choice)) items 0

private theorem streamedMaximum_eq {A : Type*} (limit : ℕ) (measure : List A → ℕ) (items : List A)
    (bounded : ∀ choice ∈ items.sublists', measure choice ≤ limit) :
    streamedMaximum limit measure items = maxUntil limit measure items.sublists' 0 := by
  rw [streamedMaximum,EdgeFactorOrderedGeneration.foldSublistsUntil_eq_foldl]
  simp only [decide_eq_true_eq]
  exact foldl_maxUntil limit measure items.sublists' 0 bounded

private def streamedGraphCandidate {n : ℕ} (limit : ℕ) (demandPairs : Adjacency n → List (Edge n))
    (enumerate : RegionCandidates n) (W : ℚ≥0) (A : Adjacency n) : ℕ :=
  streamedMaximum limit
    (fun P => maxUntil limit (fun q => RationalInstanceEdgeFactor.leastSupported A (encode q))
      (enumerate A W P) 0) (demandPairs A)

private theorem streamedGraphCandidate_eq {n limit : ℕ} (hn : 0 < n) (W : ℚ≥0)
    (demandPairs : Adjacency n → List (Edge n)) (enumerate : RegionCandidates n)
    (sound : Sound enumerate W) (ceiling : efg n (W : ℝ≥0) ≤ limit) (A : Adjacency n) :
    streamedGraphCandidate limit demandPairs enumerate W A = candidateForGraph limit demandPairs enumerate W A := by
  let measure := fun P =>
    maxUntil limit (fun q => RationalInstanceEdgeFactor.leastSupported A (encode q)) (enumerate A W P) 0
  let ds := demandPairs A
  have sameMembers (P : List (Edge n)) : P ∈ ds.sublists' ↔ P ∈ ds.sublists :=
    List.mem_sublists'.trans List.mem_sublists.symm
  have oldBound : ∀ P ∈ ds.sublists, measure P ≤ limit :=
    demandCandidate_bound hn W demandPairs enumerate sound ceiling A
  have newBound : ∀ P ∈ ds.sublists', measure P ≤ limit := fun P member => oldBound P ((sameMembers P).mp member)
  have exactFold : streamedGraphCandidate limit demandPairs enumerate W A = maxUntil limit measure ds.sublists' 0 :=
    streamedMaximum_eq limit measure ds newBound
  have first := maxUntil_spec limit measure ds.sublists' newBound 0
  have second := maxUntil_spec limit measure ds.sublists oldBound 0
  rw [exactFold]
  exact le_antisymm
    (first.2.2 _ second.1 (fun P member => second.2.1 P ((sameMembers P).mp member)))
    (second.2.2 _ first.1 (fun P member => first.2.1 P ((sameMembers P).mpr member)))

private def streamedCandidateMax {n : ℕ} (limit : ℕ) (demandPairs : Adjacency n → List (Edge n))
    (enumerate : RegionCandidates n) (W : ℚ≥0) : ℕ :=
  EdgeFactorOrderedGeneration.foldUntil (fun best : ℕ => decide (limit ≤ best))
    (fun best support =>
      let A := adjacencyOf support
      if eligible A then max best (streamedGraphCandidate limit demandPairs enumerate W A) else best) 0

private theorem streamedCandidateMax_eq {n limit : ℕ} (hn : 0 < n) (W : ℚ≥0)
    (demandPairs : Adjacency n → List (Edge n)) (enumerate : RegionCandidates n)
    (sound : Sound enumerate W) (ceiling : efg n (W : ℝ≥0) ≤ limit) :
    streamedCandidateMax limit demandPairs enumerate W = candidateMax (orderedGraphs n) demandPairs enumerate W := by
  let measure := candidateForGraph limit demandPairs enumerate W
  have loop : (orderedGraphs n).foldl (fun best A => if limit ≤ best then best else max best (measure A)) 0 =
      candidateMaxUntil limit (orderedGraphs n) demandPairs enumerate W :=
    foldl_maxUntil limit measure _ _ (fun A _ => graphCandidate_bound hn W demandPairs enumerate sound ceiling A)
  have same : streamedCandidateMax limit demandPairs enumerate W =
      (orderedGraphs n).foldl (fun best A => if limit ≤ best then best else max best (measure A)) 0 := by
    simp only [streamedCandidateMax,EdgeFactorOrderedGeneration.foldUntil_eq_foldl,decide_eq_true_eq,
      orderedGraphs,List.foldl_filter,List.foldl_map,measure,streamedGraphCandidate_eq hn W demandPairs enumerate sound ceiling]
    apply congrArg (fun step => (EdgeFactorOrderedGeneration.edgeLists n).foldl step 0)
    funext best support
    by_cases reached : limit ≤ best <;> simp [reached]
  exact same.trans (loop.trans (candidateMaxUntil_eq hn W (orderedGraphs n) demandPairs enumerate sound ceiling))

/-- Skip infeasible active regions. In feasible regions, reuse the first
solution and visit only tight subsets of size at most the active dimension. -/
def streamedActiveRegionMax {n : ℕ} (limit : ℕ) (A : Adjacency n) (W : ℚ≥0) (P : List (Edge n)) : ℕ :=
  let C := RationalEdgeFactorRegions.activeCoordinates A P
  let constraints := RationalCoordinateProjection.project C (rows A W P)
  if limit = 0 then 0
  else
    match RationalFacetCandidates.solveTight constraints [] with
    | none => 0
    | some base =>
      EdgeFactorOrderedGeneration.foldSmallSublistsUntil (fun best : ℕ => decide (limit ≤ best))
        (fun best tight =>
          let candidate := match tight with
            | [] => some base
            | _ :: _ => RationalFacetCandidates.solveTight constraints tight
          max best (candidate.elim 0 fun q =>
            RationalInstanceEdgeFactor.leastSupported A (encode (RationalCoordinateProjection.expand C q))))
        constraints C.size 0

set_option maxHeartbeats 1400000 in
theorem streamedActiveRegionMax_eq {n limit : ℕ} (hn : 0<n) (W : ℚ≥0)
    (ceiling : efg n (W : ℝ≥0) ≤ limit) (A : Adjacency n) (P : List (Edge n)) :
    streamedActiveRegionMax limit A W P =
      maxUntil limit (fun q => RationalInstanceEdgeFactor.leastSupported A (encode q))
        (RationalEdgeFactorRegions.boundedActiveCandidates A W P) 0 := by
  let C := RationalEdgeFactorRegions.activeCoordinates A P
  let constraints := RationalCoordinateProjection.project C (rows A W P)
  let small := EdgeFactorOrderedGeneration.smallSublists constraints C.size
  let points := RationalEdgeFactorRegions.boundedActiveCandidates A W P
  let point := fun q => RationalInstanceEdgeFactor.leastSupported A (encode q)
  let measure := fun t => (RationalFacetCandidates.solveTight constraints t).elim 0
    (fun q => point (RationalCoordinateProjection.expand C q))
  have sameChoices (t) : t ∈ small ↔ t ∈ RationalFacetCandidates.smallTightSubsets constraints :=
    (EdgeFactorOrderedGeneration.mem_smallSublists constraints t C.size).trans
      (RationalFacetCandidates.mem_smallTightSubsets constraints t).symm
  have included (t) (listed : t ∈ small) (q)
      (solved : RationalFacetCandidates.solveTight constraints t = some q) :
      RationalCoordinateProjection.expand C q ∈ points :=
    List.mem_map.mpr ⟨q,List.mem_filterMap.mpr ⟨t,(sameChoices t).mp listed,solved⟩,rfl⟩
  have pointBound (q) (listed : q ∈ points) : point q ≤ limit := by
    let choose : Adjacency n → List (Edge n) := fun _ => P
    have query : P ∈ (choose A).sublists := List.mem_sublists.mpr (List.Sublist.refl P)
    have occurs : point q ∈ caseFactors [A] choose RationalEdgeFactorRegions.boundedActiveCandidates W :=
      List.mem_flatMap.mpr ⟨A,List.mem_singleton_self _,List.mem_flatMap.mpr
        ⟨P,query,List.mem_map.mpr ⟨q,listed,rfl⟩⟩⟩
    exact (factor_le hn W (fun B demands _ seen =>
      RationalEdgeFactorRegions.boundedActiveCandidates_sound B W demands seen) occurs).trans ceiling
  have subsetBound (t) (listed : t ∈ small) : measure t ≤ limit := by
    cases found : RationalFacetCandidates.solveTight constraints t with
    | none => simpa only [measure,found,Option.elim_none] using Nat.zero_le limit
    | some q => simpa only [measure,found,Option.elim_some] using pointBound _ (included t listed q found)
  have old := maxUntil_spec limit point points pointBound 0
  have new := maxUntil_spec limit measure small subsetBound 0
  have result : streamedActiveRegionMax limit A W P = maxUntil limit measure small 0 := by
    change (if limit = 0 then 0 else match RationalFacetCandidates.solveTight constraints [] with
      | none => 0
      | some base => EdgeFactorOrderedGeneration.foldSmallSublistsUntil
          (fun best => decide (limit ≤ best))
          (fun best tight => max best ((match tight with
            | [] => some base
            | _ :: _ => RationalFacetCandidates.solveTight constraints tight).elim 0 fun q =>
              point (RationalCoordinateProjection.expand C q))) constraints C.size 0) = _
    by_cases zero : limit = 0
    · rw [ite_eq_left zero]
      exact (Nat.eq_zero_of_le_zero (new.2.2 0 (le_refl _) (fun t listed =>
        (subsetBound t listed).trans (Nat.le_of_eq zero)))).symm
    rw [ite_eq_right zero]
    cases base : RationalFacetCandidates.solveTight constraints [] with
    | none =>
      have noPoint (t : List _) : measure t ≤ 0 := by
        change ((RationalFacetCandidates.solveTight constraints t).elim 0 fun q =>
          point (RationalCoordinateProjection.expand C q)) ≤ 0
        rw [RationalFacetCandidates.solveTight_none_of_base_none constraints t base]
        exact Nat.le_refl _
      exact (Nat.eq_zero_of_le_zero (new.2.2 0 (le_refl _) (fun t _ => noPoint t))).symm
    | some q =>
      have cached (tight : List _) : ((match tight with
          | [] => some q
          | _ :: _ => RationalFacetCandidates.solveTight constraints tight).elim 0 fun x =>
            point (RationalCoordinateProjection.expand C x)) = measure tight := by
        cases tight with
        | nil => simp only [measure,base]
        | cons _ _ => rfl
      simp only [cached,EdgeFactorOrderedGeneration.foldSmallSublistsUntil_eq_foldl,decide_eq_true_eq]
      exact foldl_maxUntil limit measure small 0 subsetBound
  rw [result]
  refine le_antisymm (new.2.2 _ old.1 ?_) (old.2.2 _ new.1 ?_)
  · intro t listed
    cases found : RationalFacetCandidates.solveTight constraints t with
    | none => simpa only [measure,found,Option.elim_none] using old.1
    | some q => simpa only [measure,found,Option.elim_some] using old.2.1 _ (included t listed q found)
  · intro q listed
    obtain ⟨x,valid,rfl⟩ := List.mem_map.mp listed
    obtain ⟨tight,occurs,found⟩ := List.mem_filterMap.mp valid
    have traversed : tight ∈ small := (sameChoices tight).mpr occurs
    have solved : RationalFacetCandidates.solveTight constraints tight = some x := found
    simpa only [measure,solved,Option.elim_some] using new.2.1 tight traversed

private def streamedActiveFactor (n limit : ℕ) (W : ℚ≥0) : ℕ :=
  EdgeFactorOrderedGeneration.foldUntil (n := n) (fun best : ℕ => decide (limit ≤ best))
    (fun best support =>
      let A := adjacencyOf support
      if eligible A then
        max best (streamedMaximum limit (streamedActiveRegionMax limit A W) (EdgeFactorSearchDomain.reachablePairs A))
      else best) 0

private theorem streamedActiveFactor_eq {n limit : ℕ} (hn : 0<n) (W : ℚ≥0)
    (ceiling : efg n (W : ℝ≥0) ≤ limit) :
    streamedActiveFactor n limit W =
      streamedCandidateMax (n := n) limit EdgeFactorSearchDomain.reachablePairs
        RationalEdgeFactorRegions.boundedActiveCandidates W := by
  have same (A : Adjacency n) : streamedActiveRegionMax limit A W =
      fun P => maxUntil limit (fun q => RationalInstanceEdgeFactor.leastSupported A (encode q))
        (RationalEdgeFactorRegions.boundedActiveCandidates A W P) 0 := by
    funext P
    exact streamedActiveRegionMax_eq hn W ceiling A P
  simp only [streamedActiveFactor,streamedCandidateMax,streamedGraphCandidate,same]

def cappedBudget (n : ℕ) (W : ℚ≥0) : ℚ≥0 := min W ((n*(n-1) : ℕ) : ℚ≥0)

theorem cappedBudget_preserves_factor (n : ℕ) (W : ℚ≥0) :
    efg n (W : ℝ≥0) = efg n (cappedBudget n W : ℝ≥0) := by
  by_cases small : W ≤ ((n*(n-1) : ℕ) : ℚ≥0)
  · rw [cappedBudget, min_eq_left small]
  · rw [cappedBudget, min_eq_right (le_of_not_ge small)]
    simpa only [NNRat.cast_natCast] using ExactFlowCutGap.efg_saturated n (W : ℝ≥0) (by
      exact_mod_cast le_of_not_ge small)

def halfCappedBudget (n : ℕ) (W : ℚ≥0) : ℚ≥0 :=
  min W (((n*(n-1) : ℕ) : ℚ≥0)/2)

theorem halfCappedBudget_preserves_factor {n : ℕ} (large : 4≤n) (W : ℚ≥0) :
    efg n (W : ℝ≥0) = efg n (halfCappedBudget n W : ℝ≥0) := by
  by_cases small : W ≤ (((n*(n-1) : ℕ) : ℚ≥0)/2)
  · rw [halfCappedBudget,min_eq_left small]
  · rw [halfCappedBudget,min_eq_right (le_of_not_ge small)]
    have enough : (((n*(n-1) : ℕ) : ℝ≥0)/2) ≤ (W : ℝ≥0) := by
      have below : (((n*(n-1) : ℕ) : ℚ≥0)/2) ≤ W := le_of_not_ge small
      simpa only [NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_ofNat] using
        (NNRat.cast_le (K := ℝ≥0)).mpr below
    simpa only [NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_ofNat] using
      ExactFlowCutGap.efg_eq_at_half_nonloop_budget large enough

private def computeAtBoundaries (n : ℕ) (W : ℚ≥0) : ℕ :=
  if n ≤ 1 then 0
  else if W < 1 then 0
  else if n = 2 ∨ W = 1 then 1
  else if n = 3 then if W < 3/2 then 1 else 2
  else if n = 4 then 2
  else if RationalNearUnitEdgeFactor.SmallSurplus n W then 2
  else streamedActiveFactor n (n-2) (halfCappedBudget n W)

/-- Use the closed formulas before running finite enumeration. These exact
boundary cases leave the universal definition and theorem unchanged. -/
@[csimp] theorem compute_compiler_eq : @compute = @computeAtBoundaries := by
  funext n W
  rw [compute_eq]
  symm
  unfold computeAtBoundaries
  split
  · rename_i few
    exact (ExactFlowCutGap.efg_zero_of_card_le_one few _).symm
  · rename_i many
    split
    · rename_i small
      exact (ExactFlowCutGap.efg_zero_of_small_budget (by exact_mod_cast small)).symm
    · rename_i enough
      split
      · rename_i boundary
        rcases boundary with two | unit
        · subst n
          have enough_real : (1 : ℝ≥0) ≤ (W : ℝ≥0) := by exact_mod_cast le_of_not_gt enough
          exact (ExactFlowCutGap.efg_two_eq_one enough_real).symm
        · subst W
          simpa only [NNRat.cast_one] using (ExactFlowCutGap.efg_one_budget_eq_one (show 2 ≤ n by omega)).symm
      · rename_i notBoundary
        split
        · rename_i three
          subst n
          split
          · rename_i below
            have realEnough : (1 : ℝ≥0) ≤ (W : ℝ≥0) := by exact_mod_cast le_of_not_gt enough
            have realBelow : (W : ℝ≥0) < 3/2 := by
              simpa only [NNRat.cast_div, NNRat.cast_ofNat] using (NNRat.cast_lt (K := ℝ≥0)).mpr below
            exact (ExactFlowCutGap.efg_three_eq_one realEnough realBelow).symm
          · rename_i above
            have realAbove : (3/2 : ℝ≥0) ≤ (W : ℝ≥0) := by
              have rationalAbove : (3/2 : ℚ≥0) ≤ W := le_of_not_gt above
              simpa only [NNRat.cast_div, NNRat.cast_ofNat] using (NNRat.cast_le (K := ℝ≥0)).mpr rationalAbove
            exact (ExactFlowCutGap.efg_three_eq_two realAbove).symm
        · split
          · rename_i four
            subst n
            have above : (1 : ℚ≥0) < W := lt_of_le_of_ne (le_of_not_gt enough)
              (fun equal => notBoundary (Or.inr equal.symm))
            have aboveReal : (1 : ℝ≥0) < (W : ℝ≥0) := by exact_mod_cast above
            exact (ExactFlowCutGap.efg_four_eq_two aboveReal).symm
          · split
            · rename_i near
              exact (RationalNearUnitEdgeFactor.exact_of_smallSurplus near).symm
            · have cap := ExactFlowCutGap.efg_le_sub_two (show 4 ≤ n by omega) (halfCappedBudget n W : ℝ≥0)
              have same := streamedCandidateMax_eq (n := n) (show 0<n by omega) (halfCappedBudget n W)
                EdgeFactorSearchDomain.reachablePairs RationalEdgeFactorRegions.boundedActiveCandidates
                (fun A P _ h => RationalEdgeFactorRegions.boundedActiveCandidates_sound A _ P h) cap
              exact (streamedActiveFactor_eq (show 0<n by omega) (halfCappedBudget n W) cap).trans
                (same.trans ((activeMax_exact (show 0<n by omega) (halfCappedBudget n W)).trans
                (halfCappedBudget_preserves_factor (by omega) W).symm))

end DirectedFlowCutGap.RationalUniversalEdgeFactor
