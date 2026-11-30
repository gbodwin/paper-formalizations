import DirectedFlowCutGap.RationalEdgeFactorRegions
import DirectedFlowCutGap.RationalInstanceEdgeFactor
import DirectedFlowCutGap.ExactEdgeFactorBoundaries
import DirectedFlowCutGap.ExactSmallEdgeFactors
import DirectedFlowCutGap.ExactFourEdgeFactors
import DirectedFlowCutGap.EdgeFactorDegreeOrder

/-! Compute the paper's least integer edge factor for a rational total
weight. This enumerates all labelled graphs and demand sets, then a
finite list of rational assignments that covers every real price query. -/
namespace DirectedFlowCutGap.RationalUniversalEdgeFactor

open scoped BigOperators NNReal NNRat ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open ExactFlowCutGap (EdgeBound efg efg_le efg_round_atMost)
open RationalEdgeFactorRegions (Edge pairs mem_pairs rows rows_iff encode encode_value)
open RationalFacetCandidates (candidates candidates_sound)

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

private def orderedGraphs (n : ℕ) : List (Adjacency n) :=
  (looplessGraphs n).filter EdgeFactorDegreeOrder.degreeOrdered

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

private theorem activeMax_exact {n : ℕ} (hn : 0<n) (W : ℚ≥0) :
    candidateMax (orderedGraphs n) EdgeFactorSearchDomain.reachablePairs
      RationalEdgeFactorRegions.activeCandidates W = efg n (W : ℝ≥0) := by
  apply le_antisymm (max_le hn W (fun A P _ valid => RationalEdgeFactorRegions.activeCandidates_sound A W P valid))
  apply efg_le
  intro G w total
  apply EdgeFactorSearchDomain.transfer_factor G w
  obtain ⟨A,_,same⟩ := loopless_complete (EdgeFactorSearchDomain.withoutLoops G)
    (EdgeFactorSearchDomain.no_self_edge G)
  obtain ⟨e,ordered⟩ := EdgeFactorDegreeOrder.exists_degree_ordered_relabel A
  let B := EdgeFactorDegreeOrder.relabel e A
  have loopless (v : Fin n) : ¬ (graph B).Adj v v := by
    intro adjacent
    have old := (EdgeFactorDegreeOrder.relabel_adj e A v v).mp adjacent
    rw [same] at old
    exact EdgeFactorSearchDomain.no_self_edge G (e v) old
  obtain ⟨C,inList,repr⟩ := loopless_complete (graph B) loopless
  have admitted : B ∈ orderedGraphs n := by
    have identical := EdgeFactorDegreeOrder.graph_injective repr
    rw [identical] at inList
    exact List.mem_filter.mpr ⟨inList,ordered⟩
  have budget : totalEdgeWeight (graph A) w ≤ (W : ℝ≥0) := by
    rw [same]
    exact (EdgeFactorSearchDomain.total_le G w).trans_eq total
  let weight : Edge n → ℝ≥0 := fun p => w ((Equiv.prodCongr e e) p)
  have relabeled : totalEdgeWeight (graph B) weight ≤ (W : ℝ≥0) := by
    rw [EdgeFactorDegreeOrder.relabel_total e A w]
    exact budget
  rw [← same]
  apply EdgeFactorDegreeOrder.transfer_factor e A w
  exact max_factor_on W (fun A w c P => RationalEdgeFactorRegions.active_region_minimize A W w c P)
    demanded_path_reachable B admitted weight relabeled

def cappedBudget (n : ℕ) (W : ℚ≥0) : ℚ≥0 := min W ((n*(n-1) : ℕ) : ℚ≥0)

theorem cappedBudget_preserves_factor (n : ℕ) (W : ℚ≥0) :
    efg n (W : ℝ≥0) = efg n (cappedBudget n W : ℝ≥0) := by
  by_cases small : W ≤ ((n*(n-1) : ℕ) : ℚ≥0)
  · rw [cappedBudget, min_eq_left small]
  · rw [cappedBudget, min_eq_right (le_of_not_ge small)]
    simpa only [NNRat.cast_natCast] using ExactFlowCutGap.efg_saturated n (W : ℝ≥0) (by
      exact_mod_cast le_of_not_ge small)

private def computeAtBoundaries (n : ℕ) (W : ℚ≥0) : ℕ :=
  if n ≤ 1 then 0
  else if W < 1 then 0
  else if n = 2 ∨ W = 1 then 1
  else if n = 3 then if W < 3/2 then 1 else 2
  else if n = 4 then 2
  else candidateMax (orderedGraphs n) EdgeFactorSearchDomain.reachablePairs
    RationalEdgeFactorRegions.activeCandidates (cappedBudget n W)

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
          · exact (activeMax_exact (show 0<n by omega) (cappedBudget n W)).trans
              (cappedBudget_preserves_factor n W).symm

end DirectedFlowCutGap.RationalUniversalEdgeFactor
