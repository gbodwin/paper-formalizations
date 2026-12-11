import DirectedFlowCutGap.RationalCertifiedShortUniformSearch
import DirectedFlowCutGap.MeasuredCertifiedPaidFactor
import DirectedFlowCutGap.MeasuredHeavyMask
import DirectedFlowCutGap.MeasuredDirectDemandMask

/-! Check the all-paid shortcut using original binary rational fields.
The recorded bound covers the certificate, paid-mask scan and residual sum. -/
namespace DirectedFlowCutGap.MeasuredCertifiedAllPaidCut

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalTotal)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open BinaryRational (Fraction StoredBounded decode)
open MeasuredCommonArcs (maskSupport)
open MeasuredDirectDemandMask (labelEq labelEq_value labelEq_paid comparisonCap table table_cell tableBudget table_paid)
open RationalShortUniformSearch (eligible eligible_value)

private def loopless {n : Nat} (A : Adjacency n) : Adjacency n × Nat :=
  table fun s t =>
    let same := labelEq s t
    let edge := EncodedArrayStorage.readCallback A[s.val] t
    (!same.1 && edge.1,same.2+edge.2+3)

private theorem loopless_cell {n : Nat} (A : Adjacency n) (s t : Fin n) :
    (loopless A).1[s.val][t.val] = true ↔ A[s.val][t.val] = true ∧ s ≠ t := by
  simp only [loopless,table_cell,labelEq_value,EncodedArrayStorage.readCallback,
    Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,and_comm]

private theorem loopless_paid {n : Nat} (A : Adjacency n) :
    (loopless A).2 ≤ tableBudget n (comparisonCap n+10) := by
  apply table_paid
  intro s t
  have paid := labelEq_paid s t
  change (labelEq s t).2+7+3 ≤ _
  omega

private def threshold (factor : Nat) (positive : 0 < factor) : Fraction × Nat :=
  let encoded := BinaryNaturalView.encode factor
  let denominator := false :: encoded.1
  (⟨[true],denominator,by
    simp [denominator,encoded,BinaryArithmetic.value,BinaryNaturalView.encode_value]
    omega⟩,encoded.2+4)

private theorem threshold_value (factor : Nat) (positive : 0 < factor) :
    (decode (threshold factor positive).1).value = 1/(2*(factor : ℚ≥0)) := by
  simp [threshold,BinaryRational.decode,RawNonnegativeRational.Code.value,
    BinaryArithmetic.value,BinaryNaturalView.encode_value]

private theorem threshold_paid {n factor : Nat} (positive : 0 < factor) (fits : factor ≤ n) :
    StoredBounded (threshold factor positive).1 (n+1) ∧
      (threshold factor positive).2 ≤ 16*(n+1)^2+4 := by
  have width : factor.size ≤ n := (Nat.size_le.mpr factor.lt_two_pow_self).trans fits
  have encodeFee := BinaryNaturalView.encode_paid factor
  have bound : 16*(factor.size+1)^2 ≤ 16*(n+1)^2 := by gcongr
  constructor
  · constructor
    · simp [threshold]
    · simpa [threshold,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using width
  · exact Nat.add_le_add_right (encodeFee.trans bound) 4

def prepare {n : Nat} (A : Adjacency n) (w : Weights n) : Option (Adjacency n) × Nat :=
  let classified := MeasuredCertifiedPaidFactor.prepare A w
  if positive : 0 < classified.1.1 then
    let noLoops := loopless A
    let cutoff := threshold classified.1.1 positive
    let split := MeasuredHeavyMask.scanAt noLoops.1 w cutoff.1
    let residual := MeasuredUnitBudgetPreparation.arcMass split.1.2 w
    let zero := BinaryRational.isZero residual.1
    (if zero.1 then some split.1.1 else none,classified.2+noLoops.2+cutoff.2+split.2+residual.2+zero.2+5)
  else (none,classified.2+4)

def budget (n width : Nat) : Nat :=
  MeasuredCertifiedPaidFactor.budget n width + tableBudget n (comparisonCap n+10) +
    (16*(n+1)^2+4)+MeasuredHeavyMask.budgetAt n width (n+1)+
    BinaryFractionalRows.sumBound (n*n) width+4*(n*n*(width+1)+2)+5

private theorem factor_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    (MeasuredCertifiedPaidFactor.prepare A w).1.1 ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) := by
  rw [MeasuredCertifiedPaidFactor.prepare_value,← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast]
  exact RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)

private theorem factor_fits {n : Nat} (A : Adjacency n) (w : Weights n) :
    (MeasuredCertifiedPaidFactor.prepare A w).1.1 ≤ n :=
  (factor_le A w).trans ((ExactFlowCutGap.efg_le_path_length n _).trans (Nat.sub_le ..))

theorem prepare_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (one : 1 ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) : (prepare A w).2 ≤ budget n width := by
  let classified := MeasuredCertifiedPaidFactor.prepare A w
  have classification := MeasuredCertifiedPaidFactor.prepare_paid A w one (fun s t => fit (s,t))
  change classified.2 ≤ _ at classification
  by_cases positive : 0 < classified.1.1
  · let cutoff := threshold classified.1.1 positive
    let scan := MeasuredHeavyMask.scanAt (loopless A).1 w cutoff.1
    let residual := MeasuredUnitBudgetPreparation.arcMass scan.1.2 w
    have ⟨stored,prepared⟩ := threshold_paid positive (factor_fits A w)
    have removed := loopless_paid A
    have measured := (MeasuredHeavyMask.scan_spec_at (loopless A).1 w cutoff.1 stored fit).2.2
    have ⟨mass,sumFee⟩ := MeasuredUnitBudgetPreparation.arcMass_bounds scan.1.2 w one fit
    have zero := BinaryRational.isZero_charge mass
    simp only [prepare,show 0 < (MeasuredCertifiedPaidFactor.prepare A w).1.1 from positive,dite_true]
    change classified.2+(loopless A).2+cutoff.2+scan.2+residual.2+(BinaryRational.isZero residual.1).2+5 ≤ _
    change cutoff.2 ≤ _ at prepared
    change scan.2 ≤ _ at measured
    change residual.2 ≤ _ at sumFee
    change (BinaryRational.isZero residual.1).2 ≤ _ at zero
    unfold budget
    omega
  · simp only [prepare,show ¬0 < (MeasuredCertifiedPaidFactor.prepare A w).1.1 from positive,dite_false]
    change classified.2+4 ≤ _
    unfold budget
    omega

private theorem loopless_arc {n : Nat} (A : Adjacency n) (e : Edge n) :
    e ∈ arcSet (loopless A).1 ↔ e ∈ arcSet A ∧ e.1 ≠ e.2 := by
  rw [arcSet_value,arcSet_value,mem_graphEdges,mem_graphEdges]
  exact loopless_cell A e.1 e.2

private theorem loopless_weight {n : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n)
    (nonloop : e.1 ≠ e.2) : originalWeight (loopless A).1 w e = originalWeight A w e := by
  by_cases actual : A[e.1.val][e.2.val] = true
  · have dropped := (loopless_cell A e.1 e.2).mpr ⟨actual,nonloop⟩
    simp only [originalWeight,actual,dropped,ite_true]
  · have absent : ¬(loopless A).1[e.1.val][e.2.val] = true :=
      fun entered => actual ((loopless_cell A e.1 e.2).mp entered).1
    simp only [originalWeight,actual,absent]

private theorem residual_zero {n k : Nat} (A : Adjacency n) (w : Weights n) (positive : 0 < k)
    (mass : originalTotal (HeavyResidualSurplusQuota.remove (loopless A).1
      (MeasuredHeavyMask.atThreshold (loopless A).1 w (threshold k positive).1)) w = 0) :
    let H := MeasuredHeavyMask.atThreshold (loopless A).1 w (threshold k positive).1
    H = eligible A w ∧ ∀ e ∈ H, (1 : ℚ≥0) ≤ 2*(k : ℚ≥0)*originalWeight A w e := by
  let H := MeasuredHeavyMask.atThreshold (loopless A).1 w (threshold k positive).1
  let residual := HeavyResidualSurplusQuota.remove (loopless A).1 H
  have kPos : 0 < (2*(k : ℚ≥0)) := by positivity
  have payment (e : Edge n) (member : e ∈ H) :
      (1 : ℚ≥0) ≤ 2*(k : ℚ≥0)*originalWeight A w e := by
    have hArc := (loopless_arc A e).mp (Finset.mem_filter.mp member).1
    have price := (Finset.mem_filter.mp member).2
    rw [threshold_value,loopless_weight A w e hArc.2] at price
    exact (div_le_iff₀ kPos).mp price |>.trans_eq (mul_comm ..)
  refine ⟨Finset.Subset.antisymm ?_ ?_,payment⟩
  · intro e member
    obtain ⟨actual,nonloop⟩ := (loopless_arc A e).mp (Finset.mem_filter.mp member).1
    have weightPositive : 0 < originalWeight A w e := by
      by_contra! bad
      have needed := payment e member
      rw [le_antisymm bad zero_le,mul_zero] at needed
      exact (not_le_of_gt zero_lt_one) needed
    exact Finset.mem_filter.mpr ⟨actual,nonloop,weightPositive⟩
  · intro e member
    obtain ⟨actual,nonloop,weightPositive⟩ := Finset.mem_filter.mp member
    have kept := (loopless_arc A e).mpr ⟨actual,nonloop⟩
    by_contra unpaid
    change e ∉ H at unpaid
    have present : (loopless A).1[e.1.val][e.2.val] = true := by
      exact (mem_graphEdges _ _).mp (arcSet_value (loopless A).1 ▸ kept)
    have stillPresent : residual[e.1.val][e.2.val] = true := by
      simp [residual,HeavyResidualSurplusQuota.remove,present,unpaid]
    have weight : originalWeight residual w e = originalWeight A w e := by
      have entry : A[e.1.val][e.2.val] = true := (mem_graphEdges _ _).mp (arcSet_value A ▸ actual)
      dsimp only [originalWeight]
      rw [ite_eq_left stillPresent,ite_eq_left entry]
    have charged : originalWeight residual w e ≤ originalTotal residual w :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ e)
    have zero : originalTotal residual w = 0 := mass
    rw [weight,zero] at charged
    exact (not_le_of_gt weightPositive) charged

private theorem eligible_valid {n : Nat} (A : Adjacency n) (w : Weights n) : Good A w (eligible A w) := by
  obtain ⟨L,_,positive,_,admitted,_⟩ := RationalCertifiedShortUniformSearch.search_spec A w
  obtain ⟨X,member⟩ := List.length_pos_iff_exists_mem.mp positive
  obtain ⟨good,subset⟩ := admitted X member
  refine ⟨?_,fun s t request => edgeCutsPair_mono subset (good.2 s t request)⟩
  rw [eligible_value]
  exact Finset.filter_subset _ _

theorem prepare_sound {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) {flags : Adjacency n}
    (accepted : (prepare A w).1 = some flags) :
    maskSupport flags = eligible A w ∧ Good A w (maskSupport flags) ∧
      ∀ e ∈ maskSupport flags, (1 : ℝ) ≤
        2*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(originalWeight A w e : ℝ) := by
  let classified := MeasuredCertifiedPaidFactor.prepare A w
  by_cases positive : 0 < classified.1.1
  · let cutoff := threshold classified.1.1 positive
    let scan := MeasuredHeavyMask.scanAt (loopless A).1 w cutoff.1
    let residual := MeasuredUnitBudgetPreparation.arcMass scan.1.2 w
    have stored := (threshold_paid positive (factor_fits A w)).1
    have spec := MeasuredHeavyMask.scan_spec_at (loopless A).1 w cutoff.1 stored fit
    simp only [prepare,show 0 < (MeasuredCertifiedPaidFactor.prepare A w).1.1 from positive,dite_true] at accepted
    change (if (BinaryRational.isZero residual.1).1 then some scan.1.1 else none) = some flags at accepted
    split at accepted
    · rename_i zero
      have flagsEq := Option.some.inj accepted
      have mass : originalTotal scan.1.2 w = 0 := by
        change (BinaryRational.isZero (MeasuredUnitBudgetPreparation.arcMass scan.1.2 w).1).1 = true at zero
        rw [BinaryRational.isZero_decode,← RawNonnegativeRational.Code.value_eq_zero,
          MeasuredUnitBudgetPreparation.arcMass_value] at zero
        exact zero
      have residualEq : scan.1.2 = HeavyResidualSurplusQuota.remove (loopless A).1
          (MeasuredHeavyMask.atThreshold (loopless A).1 w cutoff.1) := spec.2.1
      have exhausted := residual_zero A w positive (residualEq ▸ mass)
      have support : maskSupport flags = eligible A w := (congrArg maskSupport flagsEq).symm.trans
        (spec.1.trans exhausted.1)
      refine ⟨support,support.symm ▸ eligible_valid A w,fun e member => ?_⟩
      have thresholdEdge := spec.1 ▸ ((congrArg maskSupport flagsEq).symm ▸ member)
      have paidQ := exhausted.2 e thresholdEdge
      have paid := (NNRat.cast_le (K := ℝ)).mpr paidQ
      simp only [NNRat.cast_one,NNRat.cast_mul,NNRat.cast_ofNat,NNRat.cast_natCast] at paid
      exact paid.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (factor_le A w)) (by norm_num)) (by positivity))
    · contradiction
  · simp only [prepare,show ¬0 < (MeasuredCertifiedPaidFactor.prepare A w).1.1 from positive,
      dite_false,reduceCtorEq] at accepted

end DirectedFlowCutGap.MeasuredCertifiedAllPaidCut
