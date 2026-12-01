import DirectedFlowCutGap.BinaryRawRational
import DirectedFlowCutGap.ExactEdgeFactorSaturation
import DirectedFlowCutGap.RationalInstanceEdgeFactor

/-! Run the rational drop-and-double construction with the exact
instance factor of the modified weights. The original budget and factor
control its length and marginals in the large-budget range. -/
namespace DirectedFlowCutGap.RationalLargeBudgetEdgeFamily

open scoped BigOperators NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph decodeCost)
open RationalEdgeThresholds (Weights weights cost demands_iff)
open RationalEdgeDecomposition (Good weightQ originalWeight modifiedWeight originalTotal)
open RationalExactEdgeOracle (Edge)
open ExactFlowCutGap (efg)

private def processedWeight {n : ℕ} (w : Weights n) (e : Edge n) : ℚ≥0 :=
  let length := weightQ w e
  if length ≤ (2*(n : ℚ≥0))⁻¹ then 0 else 2*length

def processed {n : ℕ} (w : Weights n) : Weights n :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (processedWeight w (u,v)))).1

theorem processed_value {n : ℕ} (w : Weights n) :
    weights (processed w) = TinyEdgePreprocessing.weight (weights w) := by
  funext e
  rcases e with ⟨u,v⟩
  have encoded : weights (processed w) (u,v) = (processedWeight w (u,v) : ℝ≥0) := by
    simp [processed,weights,decodeCost,cost,BinaryRawRational.encode_eq]
  rw [encoded]
  have threshold : (((2*(n : ℚ≥0))⁻¹ : ℚ≥0) : ℝ≥0) = (2*(n : ℝ≥0))⁻¹ := by
    simp only [NNRat.cast_inv,NNRat.cast_mul,NNRat.cast_ofNat,NNRat.cast_natCast]
  have raw : weights w (u,v) = (weightQ w (u,v) : ℝ≥0) := rfl
  have guard : weightQ w (u,v) ≤ (2*(n : ℚ≥0))⁻¹ ↔
      weights w (u,v) ≤ (2*(n : ℝ≥0))⁻¹ := by
    rw [raw,← threshold,NNRat.cast_le]
  unfold processedWeight TinyEdgePreprocessing.weight
  simp only [Fintype.card_fin]
  by_cases light : weightQ w (u,v) ≤ (2*(n : ℚ≥0))⁻¹
  · rw [ite_eq_left light,ite_eq_left (guard.mp light),NNRat.cast_zero]
  · rw [ite_eq_right light,ite_eq_right (fun h => light (guard.mpr h)),NNRat.cast_mul,NNRat.cast_ofNat,raw]

theorem processed_originalWeight {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    originalWeight A (processed w) e = modifiedWeight A w e := by
  rcases e with ⟨u,v⟩
  by_cases arc : A[u.val][v.val] = true
  · simp [processed,processedWeight,originalWeight,modifiedWeight,arc,weightQ,decodeCost,cost,
      BinaryRawRational.encode_eq]
  · simp [originalWeight,modifiedWeight,arc]

def factor {n : ℕ} (A : Adjacency n) (w : Weights n) : ℕ :=
  RationalInstanceEdgeFactor.leastSupported A (processed w)

theorem factor_valid {n : ℕ} (A : Adjacency n) (w : Weights n) :
    HasEdgeRoundingFactor (graph A) (TinyEdgePreprocessing.weight (weights w)) (factor A w : ℝ) := by
  rw [← processed_value w,factor,RationalInstanceEdgeFactor.leastSupported_eq]
  exact RationalInstanceEdgeFactor.least_valid ..

private theorem good_original {n : ℕ} (A : Adjacency n) (w : Weights n) {X : Finset (Edge n)}
    (valid : Good A (processed w) X) : Good A w X := by
  refine ⟨valid.1,fun s t demand => valid.2 s t ?_⟩
  apply (demands_iff A (processed w) (s,t)).mpr
  rw [processed_value]
  exact TinyEdgePreprocessing.thresholdDemands_subset (graph A) (weights w) ((demands_iff A w (s,t)).mp demand)

private theorem oracle_spec {n : ℕ} (A : Adjacency n) (w : Weights n) (c : Edge n → ℚ≥0) :
    let X := RationalExactEdgeOracle.run A (processed w) c
    Good A w X ∧ (∑ e ∈ X, c e) ≤ (factor A w : ℚ≥0)*∑ e, c e*modifiedWeight A w e := by
  have checked := RationalExactEdgeOracle.run_spec A (processed w) c (factor A w : ℚ≥0) (by
    rw [processed_value,NNRat.cast_natCast]
    exact factor_valid A w)
  exact ⟨good_original A w checked.1,by simpa only [processed_originalWeight] using checked.2⟩

private theorem empty_at_zero {n : ℕ} (A : Adjacency n) (w : Weights n) (zero : factor A w = 0) :
    Good A w ∅ := by
  let X := RationalExactEdgeOracle.run A (processed w) (fun _ => 1)
  have checked := oracle_spec A w (fun _ => 1)
  have price : (∑ e ∈ X, (1 : ℚ≥0)) ≤ 0 := by
    simpa only [X,zero,Nat.cast_zero,zero_mul] using checked.2
  have count : (X.card : ℚ≥0) ≤ 0 := by simpa [nsmul_eq_mul] using price
  have empty : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast count))
  have valid : Good A w X := checked.1
  simpa only [empty] using valid

def family {n : ℕ} (A : Adjacency n) (w : Weights n) : RationalWeakFamily.History (Edge n) :=
  if factor A w = 0 then ⟨fun _ => 1,[∅]⟩
  else RationalEdgeDecomposition.build A w (factor A w : ℚ≥0)
    (RationalExactEdgeOracle.run A (processed w))

theorem family_length {n : ℕ} (A : Adjacency n) (w : Weights n) :
    let L := (family A w).cuts
    0<L.length ∧ L.length≤RationalWeakFamily.edgeRounds n (originalTotal A w) := by
  unfold family
  split
  · exact ⟨Nat.one_pos,RationalWeakFamily.edgeRounds_pos ..⟩
  · simp only [RationalEdgeDecomposition.build,RationalWeakFamily.runEdge_length,le_refl,and_true]
    exact RationalWeakFamily.edgeRounds_pos ..

theorem family_spec {n : ℕ} (hn : 0<n) (A : Adjacency n) (w : Weights n) :
    let L := (family A w).cuts
    (∀ X ∈ L, Good A w X) ∧ ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
      8*(originalWeight A w e : ℝ)*(factor A w : ℝ) := by
  by_cases zero : factor A w = 0
  · simp [family,zero,empty_at_zero A w zero]
  · have one : (1 : ℚ≥0) ≤ (factor A w : ℚ≥0) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
    have checked := RationalEdgeDecomposition.build_spec hn A w (factor A w : ℚ≥0)
      (RationalExactEdgeOracle.run A (processed w)) one (oracle_spec A w)
      (by simpa only [NNRat.cast_natCast] using factor_valid A w)
    rw [family,ite_eq_right zero]
    exact ⟨fun X member => (checked.1 X member).1,by simpa only [NNRat.cast_natCast] using checked.2⟩

theorem family_at_original_factor {n multiplier : ℕ} (hn : 0<n) (scale : 0 < multiplier)
    (A : Adjacency n) (w : Weights n)
    (positive : 0 < efg n (totalEdgeWeight (graph A) (weights w)))
    (enough : ((n*(n-1) : ℕ) : ℝ≥0) ≤
      totalEdgeWeight (graph A) (weights w)*((multiplier*efg n (totalEdgeWeight (graph A) (weights w)) : ℕ) : ℝ≥0)) :
    let W := totalEdgeWeight (graph A) (weights w)
    let L := (family A w).cuts
    0<L.length ∧ L.length≤RationalWeakFamily.edgeRounds n (originalTotal A w) ∧
    (∀ X ∈ L, Good A w X) ∧ ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
      8*(originalWeight A w e : ℝ)*(multiplier : ℝ)*(efg n W : ℝ) := by
  let W := totalEdgeWeight (graph A) (weights w)
  let ceiling := multiplier*efg n W
  have old : efg n W ≤ ceiling := by
    calc
      efg n W = 1*efg n W := (one_mul _).symm
      _ ≤ ceiling := Nat.mul_le_mul_right _ scale
  have all := ExactFlowCutGap.efg_le_of_budget_mul_bound hn (Nat.mul_pos scale positive) old enough
    (totalEdgeWeight (graph A) (weights (processed w)))
  have bound : factor A w ≤ ceiling := by
    rw [factor,RationalInstanceEdgeFactor.leastSupported_eq]
    exact (RationalInstanceEdgeFactor.least_le_original_factor A (processed w)).trans all
  have realBound : (factor A w : ℝ) ≤ (multiplier : ℝ)*(efg n W : ℝ) := by
    exact_mod_cast (show factor A w ≤ multiplier*efg n W from bound)
  have len := family_length A w
  obtain ⟨valid,marginal⟩ := family_spec hn A w
  refine ⟨len.1,len.2,valid,fun e => (marginal e).trans ?_⟩
  calc
    _ ≤ 8*(originalWeight A w e : ℝ)*((multiplier : ℝ)*(efg n W : ℝ)) :=
      mul_le_mul_of_nonneg_left realBound (by positivity)
    _ = _ := by ring

end DirectedFlowCutGap.RationalLargeBudgetEdgeFamily
