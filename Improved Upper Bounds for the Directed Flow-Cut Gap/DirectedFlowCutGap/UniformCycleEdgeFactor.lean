import DirectedFlowCutGap.RationalInstanceEdgeFactor

/-! A uniformly weighted directed cycle at the longest-path threshold
needs exactly two cuts under uniform prices. Rotating a two-edge cut
supplies the matching upper factor for arbitrary nonnegative prices. -/
namespace DirectedFlowCutGap.UniformCycleEdgeFactor

open scoped NNReal ENNReal NNRat BigOperators

noncomputable section

def cycle (n : ℕ) [NeZero n] : Digraph (Fin n) where
  Adj s t := t = s+1

def arc {n : ℕ} [NeZero n] (s : Fin n) : Fin n × Fin n := (s,s+1)

private def indexedArc (n : ℕ) [NeZero n] : Fin n ↪ Fin n × Fin n :=
  ⟨arc,fun _ _ eq => congrArg Prod.fst eq⟩

private theorem graphEdges_cycle (n : ℕ) [NeZero n] :
    graphEdges (cycle n) = Finset.univ.map (indexedArc n) := by
  ext ⟨s,t⟩
  rw [mem_graphEdges,Finset.mem_map]
  constructor
  · intro adjacent
    exact ⟨s,Finset.mem_univ _,Prod.ext rfl adjacent.symm⟩
  · rintro ⟨u,_,indexed⟩
    rw [← indexed]
    rfl

private theorem cycle_card (n : ℕ) [NeZero n] : (graphEdges (cycle n)).card = n := by
  simp only [graphEdges_cycle,Finset.card_map,Finset.card_univ,Fintype.card_fin]

private theorem ofNat_succ (n k : ℕ) [NeZero n] : Fin.ofNat n k+1 = Fin.ofNat n (k+1) := by
  rw [Fin.ofNat_add]
  apply Fin.ext
  simp only [Fin.val_ofNat,Fin.val_one',Nat.add_mod_mod]

private theorem vertex_eq {n : ℕ} [NeZero n] {s t : Fin n} (p : SimplePath (cycle n) s t)
    (k : ℕ) (bound : k ≤ p.edgeLength) :
    p.vertex ⟨k,Nat.lt_succ_of_le bound⟩ = s+Fin.ofNat n k := by
  induction k with
  | zero =>
    have start : (⟨0,Nat.lt_succ_of_le bound⟩ : Fin (p.edgeLength+1)) = 0 := Fin.ext rfl
    rw [start,Fin.ofNat_zero,add_zero,p.source_eq]
  | succ k ih =>
    have left : k < p.edgeLength := by omega
    have adjacent := p.adjacent ⟨k,left⟩
    change p.vertex ⟨k+1,Nat.lt_succ_of_le bound⟩ =
      p.vertex ⟨k,Nat.lt_succ_of_le left.le⟩+1 at adjacent
    rw [adjacent,ih left.le,add_assoc,ofNat_succ]

def longPath {k : ℕ} (s : Fin (k+1)) : SimplePath (cycle (k+1)) s (s+Fin.ofNat (k+1) k) where
  edgeLength := k
  vertex i := s+i
  source_eq := add_zero s
  target_eq := by
    congr 1
    apply Fin.ext
    simp only [Fin.val_last,Fin.val_ofNat,Nat.mod_eq_of_lt (Nat.lt_succ_self k)]
  injective := fun _ _ eq => add_left_cancel eq
  adjacent := by
    intro i
    change s+i.succ = (s+i.castSucc)+1
    rw [add_assoc]
    congr 1
    have e : i.succ = Fin.ofNat (k+1) (i.val+1) := by
      apply Fin.ext
      rw [Fin.val_succ,Fin.val_ofNat,Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]
    have f : i.castSucc = Fin.ofNat (k+1) i.val := by
      apply Fin.ext
      rw [Fin.val_castSucc,Fin.val_ofNat,Nat.mod_eq_of_lt (i.isLt.trans (Nat.lt_succ_self k))]
    rw [e,f,ofNat_succ]

private theorem long_length {k : ℕ} {s : Fin (k+1)} (p : SimplePath (cycle (k+1)) s (s+Fin.ofNat (k+1) k)) :
    p.edgeLength = k := by
  have endpoint := vertex_eq p p.edgeLength le_rfl
  change p.vertex (Fin.last p.edgeLength) = _ at endpoint
  rw [p.target_eq] at endpoint
  have same := congrArg Fin.val (add_left_cancel endpoint)
  have short : p.edgeLength < k+1 := p.edgeLength_lt_card.trans_eq (Fintype.card_fin (k+1))
  simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt short,Nat.mod_eq_of_lt (Nat.lt_succ_self k)] using same.symm

private theorem longPath_misses {k : ℕ} (s : Fin (k+1)) :
    arc (s+Fin.ofNat (k+1) k) ∉ (longPath s).edges := by
  intro member
  obtain ⟨i,hi⟩ := ((longPath s).mem_edges _).mp member
  change Fin k at i
  have first := congrArg Prod.fst hi
  change s+i.castSucc = s+Fin.ofNat (k+1) k at first
  have same := congrArg Fin.val (add_left_cancel first)
  have smaller : i.val < k := i.isLt
  simp only [Fin.val_castSucc,Fin.val_ofNat,Nat.mod_eq_of_lt (Nat.lt_succ_self k)] at same
  omega

private def lengthWeight (k : ℕ) (_ : Fin (k+1) × Fin (k+1)) : ℝ≥0 := (k : ℝ≥0)⁻¹

private theorem path_weight {k : ℕ} {s t : Fin (k+1)} (p : SimplePath (cycle (k+1)) s t) :
    p.edgeWeight (lengthWeight k) = (p.edgeLength : ℝ≥0)*(k : ℝ≥0)⁻¹ := by
  simp only [SimplePath.edgeWeight,lengthWeight,Finset.sum_const,p.card_edges,nsmul_eq_mul]

private theorem long_demand {k : ℕ} (positive : 0 < k) (s : Fin (k+1)) :
    (s,s+Fin.ofNat (k+1) k) ∈ edgeThresholdDemands (cycle (k+1)) (lengthWeight k) := by
  apply (coe_le_edgeDistance_iff _ _ _ _ 1).mpr
  intro p
  rw [path_weight,long_length,mul_inv_cancel₀ (by exact_mod_cast positive.ne')]

private theorem threshold_length {k : ℕ} (positive : 0 < k) {s t : Fin (k+1)}
    (demand : (s,t) ∈ edgeThresholdDemands (cycle (k+1)) (lengthWeight k))
    (p : SimplePath (cycle (k+1)) s t) : p.edgeLength = k := by
  have length := (coe_le_edgeDistance_iff (cycle (k+1)) (lengthWeight k) s t 1).mp demand p
  rw [path_weight,← div_eq_mul_inv] at length
  have ge := (le_div_iff₀ (by exact_mod_cast positive : (0 : ℝ≥0) < k)).mp length
  rw [one_mul] at ge
  have cap : p.edgeLength < k+1 := p.edgeLength_lt_card.trans_eq (Fintype.card_fin (k+1))
  exact le_antisymm (Nat.le_of_lt_succ cap) (by exact_mod_cast ge)

private theorem cut_at_least_two {k : ℕ} (positive : 0 < k) {X : Finset (Fin (k+1) × Fin (k+1))}
    (actual : X ⊆ graphEdges (cycle (k+1)))
    (hits : IsIntegralEdgeCut (cycle (k+1)) X (edgeThresholdDemands (cycle (k+1)) (lengthWeight k))) :
    2 ≤ X.card := by
  classical
  by_contra! tooSmall
  have small : X.card ≤ 1 := by omega
  let s : Fin (k+1) := 0
  obtain ⟨selected,_,inCut⟩ := hits s _ (long_demand positive s) (longPath s)
  have onGraph := actual inCut
  obtain ⟨tail,_,exactArc⟩ := Finset.mem_map.mp (graphEdges_cycle (k+1) ▸ onGraph)
  let origin := tail-Fin.ofNat (k+1) k
  obtain ⟨chosen,onPath,cut⟩ := hits origin _ (long_demand positive origin) (longPath origin)
  have only := (Finset.card_le_one.mp small) chosen cut selected inCut
  have edge : chosen = arc (origin+Fin.ofNat (k+1) k) := by
    change chosen = arc ((tail-Fin.ofNat (k+1) k)+Fin.ofNat (k+1) k)
    rw [sub_add_cancel,only,← exactArc]
    rfl
  exact longPath_misses origin (edge ▸ onPath)

private theorem neighbor_distinct {k : ℕ} (positive : 0 < k) (s : Fin (k+1)) :
    arc s ≠ arc (s+1) := by
  intro eq
  have tail := congrArg Prod.fst eq
  change s = s+1 at tail
  have step : (0 : Fin (k+1)) = 1 := add_left_cancel ((add_zero s).trans tail)
  have index := congrArg Fin.val step
  rw [Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < k+1)] at index
  exact Nat.zero_ne_one index

def pairCut {k : ℕ} (s : Fin (k+1)) : Finset (Fin (k+1) × Fin (k+1)) :=
  {arc s,arc (s+1)}

private theorem pair_actual {k : ℕ} (s : Fin (k+1)) : pairCut s ⊆ graphEdges (cycle (k+1)) := by
  intro e he
  simp only [pairCut,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl
  all_goals exact (mem_graphEdges _ _).mpr rfl

private theorem pair_hits {k : ℕ} (positive : 0 < k) (s : Fin (k+1)) :
    IsIntegralEdgeCut (cycle (k+1)) (pairCut s) (edgeThresholdDemands (cycle (k+1)) (lengthWeight k)) := by
  classical
  intro u v demand p
  let unused := graphEdges (cycle (k+1)) \ p.edges
  have single : unused.card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset p.edges_subset_graphEdges,cycle_card,p.card_edges,threshold_length positive demand p]
    simp
  by_cases first : arc s ∈ p.edges
  · exact ⟨arc s,first,Finset.mem_insert_self ..⟩
  · have next : arc (s+1) ∈ p.edges := by
      by_contra missing
      have actual := pair_actual s
      have a : arc s ∈ unused := Finset.mem_sdiff.mpr ⟨actual (Finset.mem_insert_self ..),first⟩
      have b : arc (s+1) ∈ unused := Finset.mem_sdiff.mpr
        ⟨actual (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),missing⟩
      exact neighbor_distinct positive s ((Finset.card_le_one.mp single) _ a _ b)
    exact ⟨arc (s+1),next,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

private theorem weighted_cost {k : ℕ} (prices : Fin (k+1) × Fin (k+1) → ℝ≥0) :
    weightedEdgeCost (cycle (k+1)) prices (lengthWeight k) =
      (∑ s : Fin (k+1), prices (arc s)) / k := by
  simp only [weightedEdgeCost,graphEdges_cycle,Finset.sum_map,lengthWeight,
    div_eq_mul_inv,Finset.sum_mul,indexedArc]
  rfl

private theorem pair_price {k : ℕ} (positive : 0 < k)
    (prices : Fin (k+1) × Fin (k+1) → ℝ≥0) (s : Fin (k+1)) :
    edgeCutCost (cycle (k+1)) prices (pairCut s) = prices (arc s)+prices (arc (s+1)) := by
  rw [edgeCutCost_eq_sum_of_subset _ _ (pair_actual s)]
  simp [pairCut,neighbor_distinct positive s]

theorem factor_two {k : ℕ} (positive : 0 < k) : HasEdgeRoundingFactor (cycle (k+1)) (lengthWeight k) 2 := by
  classical
  refine ⟨by norm_num,?_⟩
  intro prices
  let payment := weightedEdgeCost (cycle (k+1)) prices (lengthWeight k)
  have affordable : ∃ s : Fin (k+1), edgeCutCost (cycle (k+1)) prices (pairCut s) ≤ 2*payment := by
    by_contra! costly
    have sum := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      (f := fun _ : Fin (k+1) => 2*payment)
      (g := fun s => edgeCutCost (cycle (k+1)) prices (pairCut s))
      Finset.univ_nonempty (fun s _ => costly s)
    have rotated : (∑ s : Fin (k+1), prices (arc (s+1))) = ∑ s : Fin (k+1), prices (arc s) :=
      Equiv.sum_comp (Equiv.addRight 1) (fun s : Fin (k+1) => prices (arc s))
    simp only [pair_price positive,Finset.sum_add_distrib,rotated,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,← two_mul] at sum
    let total := ∑ s : Fin (k+1), prices (arc s)
    have kpos : (0 : ℝ≥0) < (k : ℝ≥0) := by exact_mod_cast positive
    have mass : payment = total / k := weighted_cost prices
    have cap : 2*total ≤ ((k+1 : ℕ) : ℝ≥0)*(2*payment) := calc
      2*total = (k : ℝ≥0)*(2*payment) := by rw [mass]; field_simp [kpos.ne']
      _ ≤ ((k+1 : ℕ) : ℝ≥0)*(2*payment) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
    exact (not_lt_of_ge cap) sum
  obtain ⟨s,priced⟩ := affordable
  exact ⟨pairCut s,pair_actual s,pair_hits positive s,by exact_mod_cast priced⟩

theorem factor_one_impossible {k : ℕ} (large : 2 ≤ k) :
    ¬ HasEdgeRoundingFactor (cycle (k+1)) (lengthWeight k) 1 := by
  intro claimed
  let prices : Fin (k+1) × Fin (k+1) → ℝ≥0 := fun _ => 1
  obtain ⟨X,actual,valid,price⟩ := claimed.round prices
  have cost : (2 : ℝ≥0) ≤ edgeCutCost (cycle (k+1)) prices X := by
    rw [edgeCutCost_eq_sum_of_subset _ _ actual]
    simpa only [prices,Finset.sum_const,nsmul_eq_mul,mul_one] using
      (show (2 : ℝ≥0) ≤ (X.card : ℝ≥0) by exact_mod_cast cut_at_least_two (by omega : 0 < k) actual valid)
  have cheap : weightedEdgeCost (cycle (k+1)) prices (lengthWeight k) < 2 := by
    rw [weighted_cost]
    simp only [prices,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    apply (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < k))).mpr
    exact_mod_cast (show k+1 < 2*k by omega)
  have paid : edgeCutCost (cycle (k+1)) prices X ≤ weightedEdgeCost (cycle (k+1)) prices (lengthWeight k) := by
    rw [one_mul] at price
    exact_mod_cast price
  exact (not_lt_of_ge (cost.trans paid)) cheap

theorem universal_factor_ge_two {k : ℕ} (large : 2 ≤ k) :
    2 ≤ ExactFlowCutGap.efg (k+1) (totalEdgeWeight (cycle (k+1)) (lengthWeight k)) := by
  by_contra! smaller
  let total := totalEdgeWeight (cycle (k+1)) (lengthWeight k)
  change ExactFlowCutGap.efg (k+1) total < 2 at smaller
  have bound : (ExactFlowCutGap.efg (k+1) total : ℝ) ≤ 1 := by
    exact_mod_cast (show ExactFlowCutGap.efg (k+1) total ≤ 1 by omega)
  have valid := ExactFlowCutGap.efg_bound (k+1) total (cycle (k+1)) (lengthWeight k) rfl
  exact factor_one_impossible large (WeakDecomposition.edge_factor_mono valid bound)

/-- Exactly two of the cyclic shifts contain a given actual arc. -/
theorem pairCut_count {k : ℕ} (positive : 0 < k) (u : Fin (k+1)) :
    ((Finset.univ.filter fun s => arc u ∈ pairCut s).card) = 2 := by
  have sites : (Finset.univ.filter fun s => arc u ∈ pairCut s) = {u,u-1} := by
    ext s
    have injective (a b : Fin (k+1)) : arc a = arc b ↔ a=b :=
      ⟨congrArg Prod.fst,congrArg arc⟩
    have second : u = s+1 ↔ s=u-1 := by
      constructor
      · rintro rfl
        exact (add_sub_cancel_right s 1).symm
      · rintro rfl
        exact (sub_add_cancel u 1).symm
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,pairCut,Finset.mem_insert,Finset.mem_singleton,
      injective,second,eq_comm (a := u) (b := s)]
  have distinct : u ≠ u-1 := by
    intro same
    have adjacent := neighbor_distinct positive (u-1)
    rw [sub_add_cancel,← same] at adjacent
    exact adjacent rfl
  rw [sites,Finset.card_pair distinct]

theorem pairCut_marginal {k : ℕ} (positive : 0 < k) {e : Fin (k+1) × Fin (k+1)}
    (listed : e ∈ graphEdges (cycle (k+1))) :
    (((Finset.univ.filter fun i => e ∈ pairCut i).card : ℕ) : ℝ≥0) / ((k+1 : ℕ) : ℝ≥0) ≤ 2*lengthWeight k e := by
  rw [graphEdges_cycle] at listed
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp listed
  change (((Finset.univ.filter fun i => arc u ∈ pairCut i).card : ℕ) : ℝ≥0) /
      ((k+1 : ℕ) : ℝ≥0) ≤ _
  rw [pairCut_count positive]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by exact_mod_cast positive : (0 : ℝ≥0) < k) (by exact_mod_cast Nat.le_succ k)) (by norm_num)

/-- This cycle class has a uniform family of one pair cut per vertex. -/
theorem rotated_family {k : ℕ} (positive : 0 < k) :
    ∃ cuts : Fin (k+1) → Finset (Fin (k+1) × Fin (k+1)),
      (∀ i, cuts i ⊆ graphEdges (cycle (k+1)) ∧
        IsIntegralEdgeCut (cycle (k+1)) (cuts i) (edgeThresholdDemands (cycle (k+1)) (lengthWeight k))) ∧
      ∀ e ∈ graphEdges (cycle (k+1)),
        (((Finset.univ.filter fun i => e ∈ cuts i).card : ℕ) : ℝ≥0) / ((k+1 : ℕ) : ℝ≥0) ≤ 2*lengthWeight k e :=
  ⟨pairCut,fun i => ⟨pair_actual i,pair_hits positive i⟩,fun _ actual => pairCut_marginal positive actual⟩

theorem rotated_family_at_original_factor {k : ℕ} (large : 2 ≤ k) :
    let G := cycle (k+1)
    let w := lengthWeight k
    let α := ExactFlowCutGap.efg (k+1) (totalEdgeWeight G w)
    ∃ cuts : Fin (k+1) → Finset (Fin (k+1) × Fin (k+1)),
      (∀ i, cuts i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (cuts i) (edgeThresholdDemands G w)) ∧
      ∀ e ∈ graphEdges G,
        (((Finset.univ.filter fun i => e ∈ cuts i).card : ℕ) : ℝ≥0) / ((k+1 : ℕ) : ℝ≥0) ≤ (α : ℝ≥0)*w e := by
  obtain ⟨cuts,valid,bound⟩ := rotated_family (by omega : 0 < k)
  refine ⟨cuts,valid,fun e actual => (bound e actual).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast universal_factor_ge_two large) (by positivity)

private theorem factor_congr {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    (w q : V × V → ℝ≥0) (α : ℝ) (agrees : ∀ s t, G.Adj s t → w (s,t) = q (s,t)) :
    HasEdgeRoundingFactor G w α ↔ HasEdgeRoundingFactor G q α := by
  classical
  have demands : edgeThresholdDemands G w = edgeThresholdDemands G q := by
    ext ⟨s,t⟩
    change (1 : ℝ≥0∞) ≤ edgeDistance G w s t ↔ (1 : ℝ≥0∞) ≤ edgeDistance G q s t
    rw [edgeDistance_congr_on_edges G s t agrees]
  have cost (prices : V × V → ℝ≥0) : weightedEdgeCost G prices w = weightedEdgeCost G prices q := by
    unfold weightedEdgeCost
    apply Finset.sum_congr rfl
    rintro ⟨s,t⟩ actual
    rw [agrees s t ((mem_graphEdges _ _).mp actual)]
  constructor
  · intro h
    refine ⟨h.nonneg,fun prices => ?_⟩
    simpa only [demands,cost prices] using h.round prices
  · intro h
    refine ⟨h.nonneg,fun prices => ?_⟩
    rw [demands,cost prices]
    exact h.round prices

end

open BinaryArithmetic (value)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)

/-- Recognize a directed cycle in the supplied vertex order, with weight
one over the longest simple path length on every actual arc. -/
def recognizes {k : ℕ} (A : Adjacency (k+1)) (w : Weights (k+1)) : Bool :=
  decide (2 ≤ k) && (List.finRange (k+1)).all fun s => (List.finRange (k+1)).all fun t =>
    decide ((A[s.val][t.val] = true ↔ t = s+1) ∧
      (t = s+1 → value w[s.val][t.val].num*k = value w[s.val][t.val].den))

private theorem recognizes_data {k : ℕ} (A : Adjacency (k+1)) (w : Weights (k+1))
    (checked : recognizes A w = true) :
    2 ≤ k ∧ graph A = cycle (k+1) ∧
      ∀ s t, (cycle (k+1)).Adj s t → weights w (s,t) = lengthWeight k (s,t) := by
  simp only [recognizes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
  have shape : graph A = cycle (k+1) := by
    ext s t
    exact (checked.2 s (List.mem_finRange _) t (List.mem_finRange _)).1
  have positive : 0 < k := by omega
  have arcWeights (s t : Fin (k+1)) (actual : (cycle (k+1)).Adj s t) :
      weights w (s,t) = lengthWeight k (s,t) := by
    let cell := w[s.val][t.val]
    have cross := (checked.2 s (List.mem_finRange _) t (List.mem_finRange _)).2 actual
    have denominator : (0 : ℝ≥0) < value cell.den := by exact_mod_cast cell.den_pos
    have divisor : (0 : ℝ≥0) < k := by exact_mod_cast positive
    change ((((value cell.num : ℚ≥0) / value cell.den : ℚ≥0) : ℝ≥0)) = (k : ℝ≥0)⁻¹
    rw [NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_natCast,inv_eq_one_div,
      div_eq_div_iff denominator.ne' divisor.ne',one_mul]
    exact_mod_cast cross
  exact ⟨checked.1,shape,arcWeights⟩

theorem recognizes_factor {k : ℕ} (A : Adjacency (k+1)) (w : Weights (k+1))
    (checked : recognizes A w = true) : RationalInstanceEdgeFactor.least A w = 2 := by
  obtain ⟨large,shape,arcWeights⟩ := recognizes_data A w checked
  have positive : 0 < k := by omega
  have upper : RationalInstanceEdgeFactor.least A w ≤ 2 := by
    apply RationalInstanceEdgeFactor.least_le_of_factor A w
    rw [shape]
    exact (factor_congr _ _ _ _ arcWeights).mpr (factor_two positive)
  have lower : 2 ≤ RationalInstanceEdgeFactor.least A w := by
    by_contra! short
    have valid := RationalInstanceEdgeFactor.least_valid A w
    rw [shape] at valid
    have uniform := (factor_congr _ _ _ _ arcWeights).mp valid
    have small : (RationalInstanceEdgeFactor.least A w : ℝ) ≤ 1 := by
      exact_mod_cast (show RationalInstanceEdgeFactor.least A w ≤ 1 by omega)
    exact factor_one_impossible large (WeakDecomposition.edge_factor_mono uniform small)
  exact le_antisymm upper lower

def recognizesTable : (n : ℕ) → Adjacency n → Weights n → Bool
  | 0,_,_ => false
  | _+1,A,w => recognizes A w

theorem recognizesTable_factor {n : ℕ} (A : Adjacency n) (w : Weights n)
    (checked : recognizesTable n A w = true) : RationalInstanceEdgeFactor.least A w = 2 := by
  cases n with
  | zero => contradiction
  | succ k => exact recognizes_factor A w checked


/-- The executable family is available when the ordered cycle certificate passes. -/
def build : (n : ℕ) → Adjacency n → Weights n → Option (Fin n → Finset (Fin n × Fin n))
  | 0,_,_ => none
  | _+1,A,w => if recognizes A w then some pairCut else none

theorem build_sound {n : ℕ} (A : Adjacency n) (w : Weights n)
    {cuts : Fin n → Finset (Fin n × Fin n)} (found : build n A w = some cuts) :
    let G := graph A
    let lengths := weights w
    let α := ExactFlowCutGap.efg n (totalEdgeWeight G lengths)
    (∀ i, cuts i ⊆ graphEdges G ∧
      IsIntegralEdgeCut G (cuts i) (edgeThresholdDemands G lengths)) ∧
      ∀ e ∈ graphEdges G,
        (((Finset.univ.filter fun i => e ∈ cuts i).card : ℕ) : ℝ≥0) / (n : ℝ≥0) ≤ (α : ℝ≥0)*lengths e := by
  cases n with
  | zero => contradiction
  | succ k =>
    change (if recognizes A w then some pairCut else none) = some cuts at found
    split at found
    · rename_i checked
      obtain rfl := Option.some.inj found
      obtain ⟨large,shape,arcWeights⟩ := recognizes_data A w checked
      dsimp only
      rw [shape]
      have positive : 0 < k := by omega
      have demands : edgeThresholdDemands (cycle (k+1)) (weights w) =
          edgeThresholdDemands (cycle (k+1)) (lengthWeight k) := by
        ext ⟨s,t⟩
        change (1 : ℝ≥0∞) ≤ edgeDistance (cycle (k+1)) (weights w) s t ↔
          (1 : ℝ≥0∞) ≤ edgeDistance (cycle (k+1)) (lengthWeight k) s t
        rw [edgeDistance_congr_on_edges _ _ _ arcWeights]
      have total : totalEdgeWeight (cycle (k+1)) (weights w) =
          totalEdgeWeight (cycle (k+1)) (lengthWeight k) := by
        unfold totalEdgeWeight
        apply Finset.sum_congr rfl
        rintro ⟨s,t⟩ listed
        exact arcWeights s t ((mem_graphEdges _ _).mp listed)
      rw [demands,total]
      refine ⟨fun i => ⟨pair_actual i,pair_hits positive i⟩,?_⟩
      rintro ⟨s,t⟩ listed
      rw [arcWeights s t ((mem_graphEdges _ _).mp listed)]
      exact (pairCut_marginal positive listed).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast universal_factor_ge_two large) (by positivity))
    · contradiction

end DirectedFlowCutGap.UniformCycleEdgeFactor
