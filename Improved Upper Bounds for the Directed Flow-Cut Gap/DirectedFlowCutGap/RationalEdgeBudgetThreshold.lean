import DirectedFlowCutGap.RationalCutPrices
import DirectedFlowCutGap.RationalStrictBudget
import DirectedFlowCutGap.RationalEdgeFactorRegions
import DirectedFlowCutGap.RationalExactEdgeOracle
import DirectedFlowCutGap.WeakDecompositionWeightBudget

/-! Precompute exact rational budget cutovers for a fixed graph, demand
set and proposed factor. The preprocessing enumerates price candidates. -/
namespace DirectedFlowCutGap.RationalEdgeBudgetThreshold

open scoped BigOperators NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeFactorRegions (Edge Space Values Valid rows rows_iff weight activeCoordinates)
open RationalFourierMotzkin (Satisfies)
open RationalStrictBudget (Threshold threshold threshold_correct)
open RationalCoordinateProjection (Coordinates expand restrict project project_satisfies expand_at_index sum_expand)

private def index (n : Nat) : Edge n ≃ Fin (n * n) := finProdFinEquiv

private def cap (n : Nat) : ℚ≥0 := (n * n : Nat)

private def cutIndices {n : Nat} (A : Adjacency n) (demands : List (Edge n)) : List (Finset (Fin (n * n))) :=
  (RationalExactEdgeOracle.candidates A demands ∅).map (fun X => X.map (index n).toEmbedding)

private noncomputable def flatWeight {n : Nat} (A : Adjacency n) (w : Edge n → ℝ≥0) (i : Fin (n * n)) : ℝ :=
  actualEdgeWeight (graph A) w ((index n).symm i)

private def massCoeff {n : Nat} (A : Adjacency n) : Fin (Space n) → ℚ :=
  RationalEdgeFactorRegions.objective A (fun _ => 1)

private def priceCoeff {n : Nat} (A : Adjacency n) (factor : Nat) (q : Fin (n * n) → ℚ) : Fin (Space n) → ℚ :=
  RationalEdgeFactorRegions.objective A (fun e => (factor : ℚ) * q (index n e))

private def prices {m : Nat} (small : Bool) (cuts : List (Finset (Fin m))) : List (Fin m → ℚ) :=
  if small then RationalCutPrices.smallCandidates cuts else RationalCutPrices.candidates cuts

private theorem prices_valid {m : Nat} {small : Bool} {cuts : List (Finset (Fin m))} {q : Fin m → ℚ}
    (member : q ∈ prices small cuts) (i : Fin m) : 0 ≤ (q i : ℝ) := by
  have contained : q ∈ RationalCutPrices.candidates cuts := by
    cases small with
    | false => exact member
    | true => exact (List.mem_filter.mp member).1
  exact ((RationalCutPrices.candidates_valid contained).1 i).1

private theorem counterprice {m : Nat} (small : Bool) (cuts : List (Finset (Fin m)))
    (w : Fin m → ℝ) (nonnegative : ∀ i, 0 ≤ w i) {factor : ℝ} (positive : 0 ≤ factor) :
    (∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ cut ∈ cuts, factor * RationalCutPrices.total w c < ∑ i ∈ cut, c i) ↔
      ∃ q ∈ prices small cuts, factor * RationalCutPrices.total w (fun i => (q i : ℝ)) < 1 := by
  cases small with
  | false => exact RationalCutPrices.fixed_price_counterexample cuts w nonnegative positive
  | true => exact RationalCutPrices.fixed_small_price_counterexample cuts w nonnegative positive

private def entriesFor {n : Nat} (small : Bool) (A : Adjacency n) (demands : List (Edge n)) (factor : Nat) : List Threshold :=
  let C := activeCoordinates A demands
  (prices small (cutIndices A demands)).filterMap fun q =>
    threshold (project C (rows A (cap n) demands)) (restrict C (massCoeff A)) (restrict C (priceCoeff A factor q)) 1

def entries {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (factor : Nat) : List Threshold :=
  entriesFor false A demands factor

def boundedEntries {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (factor : Nat) : List Threshold :=
  entriesFor true A demands factor

private theorem projectedObjective {d : Nat} (C : Coordinates d) (coeff : Fin d → ℚ) (z : Fin C.size → ℝ) :
    RationalStrictBudget.objective (restrict C coeff) z = RationalStrictBudget.objective coeff (expand C z) :=
  (sum_expand C (fun i => (coeff i : ℝ)) z).symm

private theorem regionObjective_cast {n : Nat} (A : Adjacency n) (c : Edge n → ℚ) (i : Fin (Space n)) :
    (RationalEdgeFactorRegions.objective (K := ℚ) A c i : ℝ) =
      RationalEdgeFactorRegions.objective A (fun e => (c e : ℝ)) i := by
  unfold RationalEdgeFactorRegions.objective
  split
  · split <;> simp
  · simp

private theorem massCost {n : Nat} (A : Adjacency n) (x : Values n ℝ) (nonnegative : ∀ i, 0 ≤ x i) :
    RationalStrictBudget.objective (massCoeff A) x = (totalEdgeWeight (graph A) (weight x) : ℝ) := by
  unfold RationalStrictBudget.objective massCoeff
  simp_rw [regionObjective_cast, Rat.cast_one]
  have price := RationalEdgeFactorRegions.objective_weight A (fun _ => 1) x nonnegative
  simp only [NNReal.coe_one] at price
  rw [price]
  simp [weightedEdgeCost, totalEdgeWeight]

private theorem flatPrice {n : Nat} (A : Adjacency n) (w : Edge n → ℝ≥0) (c : Fin (n * n) → ℝ)
    (nonnegative : ∀ i, 0 ≤ c i) :
    (weightedEdgeCost (graph A) (fun e => (c (index n e)).toNNReal) w : ℝ) =
      RationalCutPrices.total (flatWeight A w) c := by
  unfold RationalCutPrices.total flatWeight
  rw [← Equiv.sum_comp (index n) (fun i => (actualEdgeWeight (graph A) w ((index n).symm i) : ℝ) * c i),
    coe_weightedEdgeCost_eq_mwPotential, mwPotential]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Equiv.symm_apply_apply, Real.coe_toNNReal _ (nonnegative _), mul_comm]

private theorem priceCost {n : Nat} (A : Adjacency n) (k : Nat) (q : Fin (n * n) → ℚ)
    (x : Values n ℝ) (nonnegative : ∀ i, 0 ≤ x i) (prices : ∀ i, 0 ≤ (q i : ℝ)) :
    RationalStrictBudget.objective (priceCoeff A k q) x =
      (k : ℝ) * RationalCutPrices.total (flatWeight A (weight x)) (fun i => (q i : ℝ)) := by
  let c : Edge n → ℝ≥0 := fun e => (q (index n e) : ℝ).toNNReal
  rw [← flatPrice A (weight x) (fun i => (q i : ℝ)) prices,
    ← RationalEdgeFactorRegions.objective_weight A c x nonnegative, Finset.mul_sum]
  unfold RationalStrictBudget.objective priceCoeff
  apply Finset.sum_congr rfl
  intro i _
  rw [regionObjective_cast]
  unfold RationalEdgeFactorRegions.objective
  split
  · split
    · simp [c, Real.coe_toNNReal _ (prices _), mul_assoc]
    · simp
  · simp

private theorem boxed {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (x : Values n ℝ)
    (good : Satisfies (rows A (cap n) demands) x) (i : Fin (Space n)) :
    -max 1 (((cap n : ℚ≥0) : ℚ) : ℝ) ≤ x i ∧ x i ≤ max 1 (((cap n : ℚ≥0) : ℚ) : ℝ) := by
  have valid := (rows_iff A (cap n) demands x).mp good
  exact ⟨(neg_nonpos.mpr (zero_le_one.trans (le_max_left _ _))).trans (valid.nonneg i), valid.bounded i⟩

private def bad {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (k : Nat) (w : Edge n → ℝ≥0) : Prop :=
  ∃ c : Fin (n * n) → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ cut ∈ cutIndices A demands,
    (k : ℝ) * RationalCutPrices.total (flatWeight A w) c < ∑ i ∈ cut, c i

private theorem lp_entries {n : Nat} (small : Bool) (A : Adjacency n) (demands : List (Edge n)) (k : Nat) (W : ℝ≥0) :
    (∃ t ∈ entriesFor small A demands k, t.admits (W : ℝ)) ↔
      let C := activeCoordinates A demands
      ∃ z : Fin C.size → ℝ, let x := expand C z
        Valid A (cap n) demands x ∧
        totalEdgeWeight (graph A) (weight x) ≤ W ∧ bad A demands k (weight x) := by
  let cuts := cutIndices A demands
  let rows := rows A (cap n) demands
  let C := activeCoordinates A demands
  let U : ℝ := max 1 (((cap n : ℚ≥0) : ℚ) : ℝ)
  have projectionBox (z : Fin C.size → ℝ) (valid : Satisfies (project C rows) z) (i : Fin C.size) :
      -U ≤ z i ∧ z i ≤ U := by
    have expanded := boxed A demands (expand C z) ((project_satisfies C rows z).mp valid) (C.index i)
    simpa only [expand_at_index] using expanded
  have linearized (q : Fin (n * n) → ℚ) :=
    threshold_correct (project C rows) (restrict C (massCoeff A)) (restrict C (priceCoeff A k q)) 1
      U projectionBox (W : ℝ)
  constructor
  · rintro ⟨t, member, admits⟩
    obtain ⟨q, listed, found⟩ := List.mem_filterMap.mp member
    have prices (i : Fin (n * n)) := prices_valid listed i
    obtain ⟨z, valid, violates, fits⟩ := (linearized q).mp ⟨t, found, admits⟩
    let x := expand C z
    have good := (rows_iff A (cap n) demands x).mp ((project_satisfies C rows z).mp valid)
    rw [projectedObjective, massCost A x good.nonneg] at fits
    rw [projectedObjective, priceCost A k q x good.nonneg prices, Rat.cast_one] at violates
    refine ⟨z, good, NNReal.coe_le_coe.mp fits, ?_⟩
    exact (counterprice small cuts (flatWeight A (weight x))
      (fun _ => NNReal.coe_nonneg _) (Nat.cast_nonneg k)).mpr ⟨q, listed, violates⟩
  · rintro ⟨z, good, fits, failure⟩
    let x := expand C z
    obtain ⟨q, listed, violates⟩ := (counterprice small cuts (flatWeight A (weight x))
      (fun _ => NNReal.coe_nonneg _) (Nat.cast_nonneg k)).mp failure
    have prices (i : Fin (n * n)) := prices_valid listed i
    have inside : Satisfies (project C rows) z :=
      (project_satisfies C rows z).mpr ((rows_iff A (cap n) demands x).mpr good)
    have cost : RationalStrictBudget.objective (restrict C (priceCoeff A k q)) z < (1 : ℚ) := by
      rw [projectedObjective, priceCost A k q x good.nonneg prices, Rat.cast_one]
      exact violates
    have mass : RationalStrictBudget.objective (restrict C (massCoeff A)) z ≤ (W : ℝ) := by
      rw [projectedObjective, massCost A x good.nonneg]
      exact NNReal.coe_le_coe.mpr fits
    obtain ⟨t, found, admits⟩ := (linearized q).mpr ⟨z, inside, cost, mass⟩
    exact ⟨t, List.mem_filterMap.mpr ⟨q, listed, found⟩, admits⟩

private theorem cutCost {n : Nat} (A : Adjacency n) (c : Fin (n * n) → ℝ) (nonnegative : ∀ i, 0 ≤ c i)
    {X : Finset (Edge n)} (arcs : X ⊆ graphEdges (graph A)) :
    (edgeCutCost (graph A) (fun e => (c (index n e)).toNNReal) X : ℝ) =
      ∑ i ∈ X.map (index n).toEmbedding, c i := by
  rw [edgeCutCost_eq_sum_of_subset _ _ arcs, NNReal.coe_sum, Finset.sum_map]
  simp only [Equiv.toEmbedding_apply, Real.coe_toNNReal _ (nonnegative _)]

private theorem bad_iff {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (k : Nat) (w : Edge n → ℝ≥0) :
    bad A demands k w ↔ ∃ c : Edge n → ℝ≥0, ∀ X : Finset (Edge n), X ⊆ graphEdges (graph A) →
      IsIntegralEdgeCut (graph A) X {p | p ∈ demands} →
      (k : ℝ) * (weightedEdgeCost (graph A) c w : ℝ) < (edgeCutCost (graph A) c X : ℝ) := by
  constructor
  · rintro ⟨costs, nn, failure⟩
    refine ⟨fun e => (costs (index n e)).toNNReal, fun X edges valid => ?_⟩
    rw [flatPrice A w costs nn, cutCost A costs nn edges]
    apply failure
    exact List.mem_map.mpr ⟨X, (RationalExactEdgeOracle.mem_candidates A demands X ∅).mpr
      ⟨edges, valid, Finset.disjoint_empty_right _⟩, rfl⟩
  · rintro ⟨c, failure⟩
    let costs (i : Fin (n * n)) : ℝ := c ((index n).symm i)
    have nn (i : Fin (n * n)) : 0 ≤ costs i := NNReal.coe_nonneg _
    have same : (fun e => (costs (index n e)).toNNReal) = c := by
      funext e
      simp [costs]
    refine ⟨costs, nn, ?_⟩
    intro C present
    obtain ⟨X, listed, rfl⟩ := List.mem_map.mp present
    obtain ⟨edges, valid, _⟩ := (RationalExactEdgeOracle.mem_candidates A demands X ∅).mp listed
    rw [← flatPrice A w costs nn, ← cutCost A costs nn edges, same]
    exact failure X edges valid

private theorem cap_weight_total {n : Nat} (A : Adjacency n) (w : Edge n → ℝ≥0) :
    totalEdgeWeight (graph A) (fun e => min 1 (w e)) ≤ (cap n : ℝ≥0) := by
  unfold totalEdgeWeight cap
  calc
    _ ≤ ∑ _e ∈ graphEdges (graph A), (1 : ℝ≥0) := Finset.sum_le_sum fun _ _ => min_le_left ..
    _ = ((graphEdges (graph A)).card : ℝ≥0) := by simp
    _ ≤ _ := by
      have number := Finset.card_le_univ (graphEdges (graph A))
      simp only [Fintype.card_prod, Fintype.card_fin] at number
      exact_mod_cast number

/-- Every rational cutover describes a genuinely violating graph weight,
and every violating weight at this budget is detected by a cutover. -/
private theorem entries_correct {n : Nat} (small : Bool) (A : Adjacency n) (demands : List (Edge n)) (k : Nat) (W : ℝ≥0) :
    (∃ t ∈ entriesFor small A demands k, t.admits (W : ℝ)) ↔
      ∃ w : Edge n → ℝ≥0, totalEdgeWeight (graph A) w ≤ W ∧
        (∀ p ∈ demands, p ∈ edgeThresholdDemands (graph A) w) ∧ bad A demands k w := by
  rw [lp_entries]
  constructor
  · rintro ⟨z, good, fits, failure⟩
    exact ⟨weight (expand (activeCoordinates A demands) z), fits,
      fun _ included => RationalEdgeFactorRegions.weight_threshold good included, failure⟩
  · rintro ⟨w, fits, far, failure⟩
    let capped (e : Edge n) := min 1 (w e)
    have capped_fits : totalEdgeWeight (graph A) capped ≤ W :=
      (Finset.sum_le_sum (fun e _ => min_le_right 1 (w e))).trans fits
    have carries (p : Edge n) (member : p ∈ demands) : p ∈ edgeThresholdDemands (graph A) capped := by
      apply (coe_le_edgeDistance_iff (graph A) capped p.1 p.2 1).mpr
      intro path
      exact ExactFlowCutGap.one_le_clamped_path path w
        ((coe_le_edgeDistance_iff (graph A) w p.1 p.2 1).mp (far p member) path)
    obtain ⟨z, good, observed⟩ := RationalEdgeFactorRegions.exists_active_weight_witness A (cap n) capped demands
      (cap_weight_total A w) carries
    let x := expand (activeCoordinates A demands) z
    have exactWeights (e : Edge n) : weight x e = actualEdgeWeight (graph A) capped e := by
      apply NNReal.coe_injective
      change (Real.toNNReal (RationalEdgeFactorRegions.length x e) : ℝ) = _
      rw [show RationalEdgeFactorRegions.length x e = _ from observed e]
      exact Real.coe_toNNReal _ (NNReal.coe_nonneg _)
    have smaller (e : Edge n) : weight x e ≤ w e := by
      rw [exactWeights]
      unfold actualEdgeWeight
      split
      · exact min_le_right ..
      · exact bot_le
    refine ⟨z, good, ?_, ?_⟩
    · unfold totalEdgeWeight at capped_fits ⊢
      exact (Finset.sum_le_sum (fun e member => (exactWeights e).le.trans
        (le_of_eq (actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp member))))).trans capped_fits
    · obtain ⟨c, nn, proof⟩ := failure
      refine ⟨c, nn, fun C member => ?_⟩
      have weighted : RationalCutPrices.total (flatWeight A (weight x)) c ≤ RationalCutPrices.total (flatWeight A w) c := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (nn i)
        apply NNReal.coe_le_coe.mpr
        unfold actualEdgeWeight
        split
        · exact smaller _
        · exact le_rfl
      exact (mul_le_mul_of_nonneg_left weighted (Nat.cast_nonneg _)).trans_lt (proof C member)

theorem entries_counterprice {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (k : Nat) (W : ℝ≥0) :
    (∃ t ∈ entries A demands k, t.admits (W : ℝ)) ↔
      ∃ w : Edge n → ℝ≥0, totalEdgeWeight (graph A) w ≤ W ∧
        (∀ p ∈ demands, p ∈ edgeThresholdDemands (graph A) w) ∧
        ∃ c : Edge n → ℝ≥0, ∀ X : Finset (Edge n), X ⊆ graphEdges (graph A) →
          IsIntegralEdgeCut (graph A) X {p | p ∈ demands} →
          (k : ℝ) * (weightedEdgeCost (graph A) c w : ℝ) < (edgeCutCost (graph A) c X : ℝ) := by
  simp only [entries, entries_correct, bad_iff]

theorem boundedEntries_counterprice {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (k : Nat) (W : ℝ≥0) :
    (∃ t ∈ boundedEntries A demands k, t.admits (W : ℝ)) ↔
      ∃ w : Edge n → ℝ≥0, totalEdgeWeight (graph A) w ≤ W ∧
        (∀ p ∈ demands, p ∈ edgeThresholdDemands (graph A) w) ∧
        ∃ c : Edge n → ℝ≥0, ∀ X : Finset (Edge n), X ⊆ graphEdges (graph A) →
          IsIntegralEdgeCut (graph A) X {p | p ∈ demands} →
          (k : ℝ) * (weightedEdgeCost (graph A) c w : ℝ) < (edgeCutCost (graph A) c X : ℝ) := by
  simp only [boundedEntries, entries_correct, bad_iff]

open RationalTightSystemWidths (Fits RowBound rowBound_of_fits)
open RationalFourierMotzkin (Row)

private theorem fits_natMul {B : Nat} {q : ℚ} (fits : Fits B q) (k : Nat) :
    Fits (max 1 k * B) ((k : ℚ) * q) := by
  let numerator : ℤ := (k : ℤ) * q.num
  have normal : (k : ℚ) * q = Rat.divInt numerator (q.den : ℤ) := by
    simp only [Rat.divInt_eq_div, numerator, Int.cast_mul, Int.cast_natCast, mul_div_assoc, Rat.num_div_den]
  have positive : (0 : ℤ) < q.den := Int.natCast_pos.mpr q.den_pos
  have numBound : numerator.natAbs ≤ max 1 k * B := by
    simp only [numerator, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (le_max_right ..) fits.1
  rw [normal]
  refine ⟨?_, ?_⟩
  · by_cases zero : numerator = 0
    · simp [zero]
    · exact (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd numerator positive.ne') zero).trans numBound
  · have reduced := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd numerator (q.den : ℤ)) positive.ne'
    simp only [Int.natAbs_natCast] at reduced
    have one : 0 < max 1 k := (by decide : 0 < 1).trans_le (le_max_left ..)
    exact reduced.trans (fits.2.trans (Nat.le_mul_of_pos_left _ one))

private theorem project_bounds {d B : Nat} (C : Coordinates d) (rows : List (Row d))
    (bounded : ∀ r ∈ rows, RowBound B r) : ∀ row ∈ project C rows, RowBound B row := by
  intro row member
  obtain ⟨r, listed, rfl⟩ := List.mem_map.mp (List.mem_filter.mp member).1
  obtain ⟨scale, coeff, rhs, nonzero, casted, constant, fits, rhsFits⟩ := bounded r listed
  exact ⟨scale, restrict C coeff, rhs, nonzero, fun i => casted (C.index i), constant,
    fun i => fits (C.index i), rhsFits⟩

private def priceWidth (n : Nat) : Nat := max 1 n * RationalCutPrices.priceBound (n * n)

private def rowWidth (n : Nat) : Nat := max (max 3 (n * n)) (priceWidth n ^ (Space n + 2))

def thresholdBound (n : Nat) : Nat :=
  max 1 (Space n) * IntegralSystemWidths.determinantBound (Space n) (rowWidth n)

theorem boundedEntry_width {n k : Nat} (factor : k ≤ n) {A : Adjacency n} {P : List (Edge n)} {t : Threshold}
    (listed : t ∈ boundedEntries A P k) : Fits (thresholdBound n) t.value := by
  let C := activeCoordinates A P
  let D := Space n
  let system := project C (rows A (cap n) P)
  let mass := restrict C (RationalEdgeFactorRegions.objective A (fun _ => (1 : ℤ)))
  obtain ⟨q, member, computed⟩ := List.mem_filterMap.mp listed
  have qfit (i : Fin (n * n)) : Fits (RationalCutPrices.priceBound (n * n)) (q i) :=
    RationalCutPrices.smallCandidate_width member i
  have dBound : C.size ≤ D := by
    have all := Finset.card_le_univ (s := C.keys.toFinset)
    simpa only [List.toFinset_card_of_nodup C.distinct, Fintype.card_fin, D] using all
  have pricePositive : 0 < priceWidth n := by
    unfold priceWidth RationalCutPrices.priceBound
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.factorial_pos _))
  have costFits (e : Edge n) : Fits (priceWidth n) ((k : ℚ) * q (index n e)) := by
    have smaller := fits_natMul (qfit (index n e)) k
    have bound : max 1 k * RationalCutPrices.priceBound (n * n) ≤ priceWidth n :=
      Nat.mul_le_mul_right _ (max_le_max_left _ factor)
    exact ⟨smaller.1.trans bound, smaller.2.trans bound⟩
  have coordinate (i : Fin C.size) : Fits (priceWidth n) (restrict C (priceCoeff A k q) i) := by
    unfold restrict priceCoeff RationalEdgeFactorRegions.objective
    split
    · split
      · exact costFits _
      · exact ⟨Nat.zero_le _, pricePositive⟩
    · exact ⟨Nat.zero_le _, pricePositive⟩
  have extra : RowBound (rowWidth n) ⟨fun i => -(restrict C (priceCoeff A k q) i), 1⟩ := by
    refine (rowBound_of_fits _ (fun i => ?_) (by exact ⟨pricePositive, pricePositive⟩)).mono ?_
    · simpa only [Fits, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, Int.natAbs_neg] using coordinate i
    · exact (Nat.pow_le_pow_right pricePositive (Nat.add_le_add_right dBound 2)).trans (le_max_right ..)
  have systemBound (r : Row C.size) (hit : r ∈ system) : RowBound (rowWidth n) r :=
    (project_bounds C (rows A (cap n) P) (RationalEdgeFactorRegions.rows_integral A (n * n) P) r hit).mono
      (le_max_left ..)
  have massCast (i : Fin C.size) : (mass i : ℚ) = restrict C (massCoeff A) i :=
    RationalEdgeFactorRegions.objective_intCast A (fun _ => (1 : ℤ)) (C.index i)
  have massSmall (i : Fin C.size) : (mass i).natAbs ≤ 1 := by
    unfold mass restrict RationalEdgeFactorRegions.objective
    split
    · split <;> norm_num
    · norm_num
  have systemBox (x : Fin C.size → ℝ) (valid : Satisfies system x) (i : Fin C.size) :
      -max 1 (((cap n : ℚ≥0) : ℚ) : ℝ) ≤ x i ∧ x i ≤ max 1 (((cap n : ℚ≥0) : ℚ) : ℝ) := by
    have expanded := boxed A P (expand C x) ((project_satisfies C _ x).mp valid) (C.index i)
    simpa only [expand_at_index] using expanded
  have width := RationalStrictBudget.threshold_width system mass (restrict C (priceCoeff A k q)) 1 _
    systemBox systemBound extra massSmall (t := t) (by simpa only [massCast] using computed)
  have heightPositive : 0 < rowWidth n :=
    (by decide : 0 < 3).trans_le ((le_max_left 3 (n*n)).trans (le_max_left ..))
  have detBound : IntegralSystemWidths.determinantBound C.size (rowWidth n) ≤
      IntegralSystemWidths.determinantBound D (rowWidth n) := by
    exact Nat.mul_le_mul (Nat.factorial_le dBound) (Nat.pow_le_pow_right heightPositive dBound)
  have count : C.size ≤ max 1 D := dBound.trans (le_max_right ..)
  have countPositive : 0 < max 1 D := (by decide : 0 < 1).trans_le (le_max_left ..)
  have numeratorBound : t.value.num.natAbs ≤ C.size * IntegralSystemWidths.determinantBound C.size (rowWidth n) := by
    simpa only [mul_one] using width.1
  exact ⟨numeratorBound.trans (Nat.mul_le_mul count detBound),
    width.2.trans (detBound.trans (Nat.le_mul_of_pos_left _ countPositive))⟩

def thresholdBits (n : Nat) : Nat :=
  let m := n * n
  let d := Space n
  d + d * d + d * (2 + m + (d + 2) * (n + m + m * m))

theorem thresholdBound_le_two_pow (n : Nat) : thresholdBound n ≤ 2 ^ thresholdBits n := by
  let m := n * n
  let d := Space n
  let priceBits := n + m + m * m
  let rowBits := 2 + m + (d + 2) * priceBits
  have maximum (x : Nat) : max 1 x ≤ 2^x :=
    max_le (Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < 2))) x.lt_two_pow_self.le
  have factorial (x : Nat) : x.factorial ≤ 2^(x*x) := by
    calc
      _ ≤ x^x := Nat.factorial_le_pow x
      _ ≤ (2^x)^x := Nat.pow_le_pow_left x.lt_two_pow_self.le _
      _ = _ := (pow_mul ..).symm
  have priceBounded : priceWidth n ≤ 2^priceBits := by
    unfold priceWidth RationalCutPrices.priceBound
    calc
      _ ≤ 2^n * (2^m * 2^(m*m)) := Nat.mul_le_mul (maximum n) (Nat.mul_le_mul (maximum m) (factorial m))
      _ = _ := by simp only [priceBits, pow_add, mul_assoc]
  have rowsBounded : rowWidth n ≤ 2^rowBits := by
    unfold rowWidth
    apply max_le
    · apply max_le
      · exact (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by unfold rowBits; omega))
      · exact m.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by unfold rowBits; omega))
    · calc
        _ ≤ (2^priceBits)^(d+2) := Nat.pow_le_pow_left priceBounded _
        _ = 2^((d+2)*priceBits) := by rw [← pow_mul, Nat.mul_comm priceBits]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold rowBits; omega)
  unfold thresholdBound IntegralSystemWidths.determinantBound
  calc
    _ ≤ 2^d * (2^(d*d) * (2^rowBits)^d) :=
      Nat.mul_le_mul (maximum d) (Nat.mul_le_mul (factorial d) (Nat.pow_le_pow_left rowsBounded _))
    _ = _ := by rw [← pow_mul, Nat.mul_comm rowBits]; simp only [thresholdBits, pow_add, mul_assoc, d, m, rowBits, priceBits]

/-- At a cutover's boundary, the closed price witness is already strict
for every smaller integer factor. -/
theorem entry_below_rejects_smaller {n a k : Nat} (smaller : a < k)
    (A : Adjacency n) (demands : List (Edge n)) {W : ℝ≥0} {t : Threshold}
    (listed : t ∈ entries A demands k) (atMost : (t.value : ℝ) ≤ (W : ℝ)) :
    ∃ w : Edge n → ℝ≥0, totalEdgeWeight (graph A) w ≤ W ∧
      (∀ p ∈ demands, p ∈ edgeThresholdDemands (graph A) w) ∧
      ∃ c : Edge n → ℝ≥0, ∀ X : Finset (Edge n), X ⊆ graphEdges (graph A) →
        IsIntegralEdgeCut (graph A) X {p | p ∈ demands} →
        (a : ℝ) * (weightedEdgeCost (graph A) c w : ℝ) < (edgeCutCost (graph A) c X : ℝ) := by
  let C := activeCoordinates A demands
  let cuts := cutIndices A demands
  let rows := rows A (cap n) demands
  obtain ⟨q, member, computed⟩ := List.mem_filterMap.mp listed
  have normalized (i : Fin (n * n)) := ((RationalCutPrices.candidates_valid member).1 i).1
  obtain ⟨z, valid, massAt, priceAt⟩ := RationalStrictBudget.threshold_closed_witness
    (project C rows) (restrict C (massCoeff A)) (restrict C (priceCoeff A k q)) 1 computed
  let x := expand C z
  have good := (rows_iff A (cap n) demands x).mp ((project_satisfies C rows z).mp valid)
  rw [projectedObjective, massCost A x good.nonneg] at massAt
  rw [projectedObjective, priceCost A k q x good.nonneg normalized, Rat.cast_one] at priceAt
  refine ⟨weight x, NNReal.coe_le_coe.mp (massAt.le.trans atMost),
    fun _ included => RationalEdgeFactorRegions.weight_threshold good included, ?_⟩
  apply (bad_iff A demands a (weight x)).mp
  apply (RationalCutPrices.fixed_price_counterexample cuts (flatWeight A (weight x))
    (fun _ => NNReal.coe_nonneg _) (Nat.cast_nonneg a)).mpr
  refine ⟨q, member, ?_⟩
  let value := RationalCutPrices.total (flatWeight A (weight x)) (fun i => (q i : ℝ))
  change (a : ℝ) * value < 1
  by_contra! notStrict
  have positive : 0 < value := by
    by_contra! nonpositive
    have lower := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ a from Nat.cast_nonneg a) nonpositive
    linarith
  have strict : (a : ℝ) * value < (k : ℝ) * value := mul_lt_mul_of_pos_right (by exact_mod_cast smaller) positive
  exact (not_le_of_gt (lt_of_le_of_lt notStrict strict)) priceAt

end DirectedFlowCutGap.RationalEdgeBudgetThreshold
