import DirectedFlowCutGap.WeightedCycleFactorBand
import DirectedFlowCutGap.RationalWeightedCycleWire

/-! Check a hop-count band and the factor certificate on a rational cycle. -/
namespace DirectedFlowCutGap.RationalWeightedCycleFactorBand

open scoped NNRat NNReal BigOperators
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalWeightedCycleWire (arcWeights ordered ordered_graph)
open UniformCycleEdgeFactor (cycle arc indexedArc graphEdges_cycle)
open PeriodicCycleEdgeFactor (phaseCount)

private def values {n : ℕ} [NeZero n] (w : Weights n) : Finset ℚ≥0 :=
  Finset.univ.image (arcWeights w)

private theorem nonempty {n : ℕ} [NeZero n] (w : Weights n) : (values w).Nonempty :=
  Finset.univ_nonempty.image _

private def minimum {n : ℕ} [NeZero n] (w : Weights n) : ℚ≥0 :=
  (values w).min' (nonempty w)

private def maximum {n : ℕ} [NeZero n] (w : Weights n) : ℚ≥0 :=
  (values w).max' (nonempty w)

private def mass {n : ℕ} [NeZero n] (w : Weights n) : ℚ≥0 := ∑ s : Fin n, arcWeights w s

private theorem scalar {n : ℕ} [NeZero n] (w : Weights n) (s : Fin n) :
    (arcWeights w s : ℝ≥0) = weights w (arc s) := rfl

private theorem mass_value {n : ℕ} [NeZero n] (w : Weights n) :
    (mass w : ℝ≥0) = totalEdgeWeight (cycle n) (weights w) := by
  simp only [mass,NNRat.cast_sum,scalar,totalEdgeWeight,graphEdges_cycle,Finset.sum_map,indexedArc]
  rfl

private def atDepth {n : ℕ} [NeZero n] (w : Weights n) (d : ℕ) : Option ℕ :=
  let phase := phaseCount n d
  let total := mass w
  let k : ℕ := if (phase : ℚ≥0) ≤ total then 1 else 2
  if 0 < d ∧ d < n ∧ 1 ≤ (d : ℚ≥0)*minimum w ∧ (((d-1 : ℕ) : ℚ≥0)*maximum w) < 1 ∧
      (phase : ℚ≥0) ≤ (n : ℚ≥0)*(k : ℚ≥0)*minimum w ∧
      ((k-1 : ℕ) : ℚ≥0)*total < (phase : ℚ≥0) then some k else none

private theorem atDepth_sound {n d k : ℕ} [NeZero n] (A : Adjacency n) (w : Weights n)
    (shape : graph A = cycle n) (found : atDepth w d = some k) :
    RationalInstanceEdgeFactor.least A w = k := by
  let proposed : ℕ := if (phaseCount n d : ℚ≥0) ≤ mass w then 1 else 2
  change (if 0 < d ∧ d < n ∧ 1 ≤ (d : ℚ≥0)*minimum w ∧ (((d-1 : ℕ) : ℚ≥0)*maximum w) < 1 ∧
      (phaseCount n d : ℚ≥0) ≤ (n : ℚ≥0)*(proposed : ℚ≥0)*minimum w ∧
      ((proposed-1 : ℕ) : ℚ≥0)*mass w < (phaseCount n d : ℚ≥0) then some proposed else none) = some k at found
  by_cases checks : 0 < d ∧ d < n ∧ 1 ≤ (d : ℚ≥0)*minimum w ∧ (((d-1 : ℕ) : ℚ≥0)*maximum w) < 1 ∧
      (phaseCount n d : ℚ≥0) ≤ (n : ℚ≥0)*(proposed : ℚ≥0)*minimum w ∧
      ((proposed-1 : ℕ) : ℚ≥0)*mass w < (phaseCount n d : ℚ≥0)
  · rw [ite_eq_left checks] at found
    obtain ⟨positive,active,loCut,hiCut,limit,lower⟩ := checks
    have positiveLo : (1 : ℝ≥0) ≤ (d : ℝ≥0)*(minimum w : ℝ≥0) := by exact_mod_cast loCut
    have hiSmall : (((d-1 : ℕ) : ℝ≥0)*(maximum w : ℝ≥0)) < 1 := by
      simpa only [NNRat.cast_mul,NNRat.cast_natCast,NNRat.cast_one] using (NNRat.cast_lt (K := ℝ≥0)).mpr hiCut
    have lowsHighs (e : Fin n × Fin n) (present : e ∈ graphEdges (cycle n)) :
        (minimum w : ℝ≥0) ≤ weights w e ∧ weights w e ≤ (maximum w : ℝ≥0) := by
      rw [graphEdges_cycle,Finset.mem_map] at present
      obtain ⟨s,_,rfl⟩ := present
      have member : arcWeights w s ∈ values w := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      change (minimum w : ℝ≥0) ≤ weights w (arc s) ∧ weights w (arc s) ≤ (maximum w : ℝ≥0)
      rw [← scalar]
      exact ⟨by exact_mod_cast Finset.min'_le _ _ member,by exact_mod_cast Finset.le_max' _ _ member⟩
    have demandEq := WeightedCycleFactorBand.threshold_eq_of_band positive (weights w) positiveLo hiSmall lowsHighs
    have fk := Option.some.inj found
    have fits : ∀ s : Fin n, (phaseCount n d : ℝ≥0) ≤ (n : ℝ≥0)*(k : ℝ≥0)*weights w (arc s) := by
      intro s
      have direct : (phaseCount n d : ℝ≥0) ≤ (n : ℝ≥0)*(k : ℝ≥0)*(minimum w : ℝ≥0) := by
        rw [← fk]
        exact_mod_cast limit
      have actual : arc s ∈ graphEdges (cycle n) := by
        rw [graphEdges_cycle]
        exact Finset.mem_map.mpr ⟨s,Finset.mem_univ _,rfl⟩
      exact direct.trans (mul_le_mul_of_nonneg_left (lowsHighs (arc s) actual).1 bot_le)
    have predecessor : ((k-1 : ℕ) : ℝ≥0)*totalEdgeWeight (cycle n) (weights w) < (phaseCount n d : ℝ≥0) := by
      rw [← mass_value,← fk]
      simpa only [NNRat.cast_mul,NNRat.cast_natCast] using (NNRat.cast_lt (K := ℝ≥0)).mpr lower
    exact WeightedCycleFactorBand.least_of_band_certificate positive active A w shape demandEq fits predecessor
  · rw [ite_eq_right checks] at found
    contradiction

def evaluate : (n : ℕ) → Adjacency n → Weights n → Option ℕ
  | 0,_,_ => none
  | n+1,A,w =>
    if ordered A then
      let f := w[(0 : Fin (n+1)).val][(1 : Fin (n+1)).val]
      if 0 < value f.num then atDepth w (UniformRationalCycleFactor.threshold (value f.num) (value f.den)) else none
    else none

theorem evaluate_sound {n k : ℕ} (A : Adjacency n) (w : Weights n) (found : evaluate n A w = some k) :
    k = RationalInstanceEdgeFactor.least A w := by
  cases n with
  | zero => contradiction
  | succ n =>
    simp only [evaluate] at found
    split at found
    · rename_i shape
      split at found
      · exact (atDepth_sound A w (ordered_graph shape) found).symm
      · contradiction
    · contradiction

def evaluateSource (source : Bits) : Option ℕ :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ => evaluate n A w

theorem evaluateSource_sound {source : Bits} {n k : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (found : evaluateSource source = some k) : k = RationalInstanceEdgeFactor.least A w := by
  simp only [evaluateSource,parsed,Option.bind_some] at found
  exact evaluate_sound A w found

end DirectedFlowCutGap.RationalWeightedCycleFactorBand
