import DirectedFlowCutGap.MeasuredFallbackResidualMass
import DirectedFlowCutGap.MeasuredFallbackProcessedWeights
import DirectedFlowCutGap.MeasuredHeavyMask
import DirectedFlowCutGap.RationalResidualBudgetEdgeFamily

/-! Scan the paid mask and residual mass on the processed input using the
same threshold as the legacy residual guards. -/
namespace DirectedFlowCutGap.MeasuredFallbackResidualScan

open scoped NNRat
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge arcSet)
open RationalEdgeDecomposition (originalWeight originalTotal modifiedWeight)
open RationalResidualBudgetEdgeFamily (heavy residualTotal)
open HeavyResidualSurplusQuota (remove)
open MeasuredCommonArcs (maskSupport)
open MeasuredFallbackMassBackend (Backend checked)

private def threshold (lower : Nat) (positive : 0 < lower) : Fraction × Nat :=
  let denominator := DirectNaturalView.encode lower
  (⟨[true],denominator.1,by
    simp only [denominator,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
    omega⟩,denominator.2+4)

private theorem threshold_value (lower : Nat) (positive : 0 < lower) :
    (decode (threshold lower positive).1).value = 1/(lower : ℚ≥0) := by
  simp [threshold,BinaryRational.decode,RawNonnegativeRational.Code.value,value,
    DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]

private theorem threshold_paid {n lower : Nat} (positive : 0 < lower) (small : lower ≤ n) :
    StoredBounded (threshold lower positive).1 n ∧ (threshold lower positive).2 ≤ 16*(n+1)^2+4 := by
  have size : lower.size ≤ n := (Nat.size_le.mpr lower.lt_two_pow_self).trans small
  constructor
  · constructor
    · change 1 ≤ n
      omega
    · simpa only [threshold,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using size
  · have encode : (DirectNaturalView.encode lower).2 ≤ 16*(n+1)^2 := by
      rw [DirectNaturalView.encode_eq]
      exact (BinaryNaturalView.encode_paid lower).trans
        (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) 2))
    exact Nat.add_le_add_right encode _

private theorem removeWeight {n : Nat} (A : Adjacency n) (w : Weights n)
    (H : Finset (Edge n)) (e : Edge n) :
    originalWeight (remove A H) w e = if e ∈ H then 0 else originalWeight A w e := by
  obtain ⟨u,v⟩ := e
  by_cases inside : (u,v) ∈ H <;> simp [remove,originalWeight,inside]

private theorem remainingMass {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) :
    originalTotal (remove A (heavy A w lower)) (RationalLargeBudgetEdgeFamily.processed w) =
      residualTotal A w lower := by
  classical
  let H := heavy A w lower
  have filter : (Finset.univ : Finset (Edge n)).filter (fun e => e ∈ arcSet A \ H) = arcSet A \ H := by
    ext e
    simp
  change (∑ e, originalWeight (remove A H) (RationalLargeBudgetEdgeFamily.processed w) e) =
    ∑ e ∈ arcSet A \ H, modifiedWeight A w e
  rw [← filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rw [removeWeight,RationalLargeBudgetEdgeFamily.processed_originalWeight]
  by_cases inside : e ∈ H
  · simp [inside]
  · by_cases present : A[e.1.val][e.2.val] = true
    · have arc : e ∈ arcSet A := by
        rw [RationalExactEdgeOracle.arcSet_value,mem_graphEdges]
        exact present
      simp [inside,arc]
    · have arc : ¬ e ∈ arcSet A := by
        rw [RationalExactEdgeOracle.arcSet_value,mem_graphEdges]
        exact present
      simp [inside,arc,modifiedWeight,originalWeight,present]

private def emptyMask (n : Nat) : Adjacency n := Vector.replicate n (Vector.replicate n false)

private def scan {n : Nat} (A : Adjacency n) (adjusted : Weights n) (lower : Nat) :
    (Adjacency n × Adjacency n) × Nat :=
  if positive : 0 < lower then
    let cutoff := threshold lower positive
    let out := MeasuredHeavyMask.scanAt A adjusted cutoff.1
    (out.1,cutoff.2+out.2+4)
  else ((emptyMask n,A),6*n*n+8)

private theorem threshold_cut {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat)
    (positive : 0 < lower) :
    MeasuredHeavyMask.atThreshold A (RationalLargeBudgetEdgeFamily.processed w) (threshold lower positive).1 =
      heavy A w lower := by
  ext e
  simp only [MeasuredHeavyMask.atThreshold,heavy,threshold_value,Finset.mem_filter,
    RationalLargeBudgetEdgeFamily.processed_originalWeight]
  refine and_congr_right fun _ => ?_
  have nonzero : (0 : ℚ≥0) < lower := by exact_mod_cast positive
  rw [div_le_iff₀ nonzero,mul_comm]

private def scanBudget (n width : Nat) : Nat :=
  16*(n+1)^2+4+MeasuredHeavyMask.budgetAt n width n+4+(6*n*n+8)

private theorem scan_spec {n width lower : Nat} (A : Adjacency n) (w : Weights n) (le : lower ≤ n)
    (fit : ∀ e : Edge n, StoredBounded (RationalLargeBudgetEdgeFamily.processed w)[e.1.val][e.2.val] width) :
    let out := scan A (RationalLargeBudgetEdgeFamily.processed w) lower
    maskSupport out.1.1 = heavy A w lower ∧
      out.1.2 = remove A (heavy A w lower) ∧ out.2 ≤ scanBudget n width := by
  by_cases positive : 0 < lower
  · obtain ⟨cutoffFit,fee⟩ := threshold_paid positive le
    obtain ⟨support,residual,work⟩ := MeasuredHeavyMask.scan_spec_at A (RationalLargeBudgetEdgeFamily.processed w)
      (threshold lower positive).1 cutoffFit fit
    rw [threshold_cut A w lower positive] at support residual
    simp only [scan,positive,dite_true,support,residual,true_and]
    unfold scanBudget
    omega
  · have zero : lower = 0 := by omega
    subst lower
    have cut : heavy A w 0 = ∅ := by simp [heavy]
    have mask : maskSupport (emptyMask n) = ∅ := by
      ext e
      simp [MeasuredCommonArcs.mem_maskSupport,emptyMask]
    have same : remove A ∅ = A := by
      apply Vector.ext
      intro i hi
      apply Vector.ext
      intro j hj
      simp [remove]
    simp only [scan,Nat.lt_irrefl,dite_false,cut,mask,same,true_and]
    unfold scanBudget
    omega

structure Result (n : Nat) where
  flags : Adjacency n
  mass : Fraction
  work : Nat

private def buildWithMass {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat)
    (total : Adjacency n → Weights n → Fraction × Nat) : Result n :=
  let adjusted := MeasuredFallbackProcessedWeights.build w
  let paid := scan A adjusted.1 lower
  let remaining := total paid.1.2 adjusted.1
  ⟨paid.1.1,remaining.1,adjusted.2+paid.2+remaining.2+20*n*n+12*n+4⟩

def build {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) : Result n :=
  buildWithMass A w lower MeasuredUnitBudgetPreparation.arcMass

def buildUsing {n : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n) (lower : Nat) : Result n :=
  buildWithMass A w lower (fun residual weights =>
    let measured := backend.build residual weights
    (measured.mass,measured.arithmeticWork+measured.addressWork))

theorem buildUsing_shape {n : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n) (lower : Nat) :
    let checked := buildUsing backend A w lower
    let old := build A w lower
    (checked.flags,checked.mass) = (old.flags,old.mass) := by
  simp only [buildUsing,build,buildWithMass]
  exact congrArg (fun mass => (_,mass)) (congrArg Prod.fst (backend.exactValue _ _))

theorem buildUsing_work {n width : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n) (lower : Nat) (size : n.size ≤ width) :
    (buildUsing backend A w lower).work ≤ (build A w lower).work+backend.budget n width := by
  let adjusted := MeasuredFallbackProcessedWeights.build w
  let paid := scan A adjusted.1 lower
  let measured := backend.build paid.1.2 adjusted.1
  have readFee : measured.addressWork ≤ backend.budget n width :=
    backend.paid paid.1.2 adjusted.1 size
  have arithmetic : measured.arithmeticWork = (MeasuredUnitBudgetPreparation.arcMass paid.1.2 adjusted.1).2 :=
    congrArg Prod.snd (backend.exactValue paid.1.2 adjusted.1)
  change adjusted.2+paid.2+(measured.arithmeticWork+measured.addressWork)+20*n*n+12*n+4 ≤
    adjusted.2+paid.2+(MeasuredUnitBudgetPreparation.arcMass paid.1.2 adjusted.1).2+20*n*n+12*n+4+
      backend.budget n width
  rw [arithmetic]
  omega

def buildChecked {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) : Result n :=
  buildUsing checked A w lower

theorem buildChecked_shape {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) :
    let measured := buildChecked A w lower
    let old := build A w lower
    (measured.flags,measured.mass) = (old.flags,old.mass) :=
  buildUsing_shape checked A w lower

theorem buildChecked_work {n width : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) (size : n.size ≤ width) :
    (buildChecked A w lower).work ≤ (build A w lower).work+MeasuredFallbackCheckedMass.budget n width :=
  buildUsing_work checked A w lower size

def adjustedWidth (n width : Nat) : Nat := MeasuredFallbackProcessedWeights.widthFor n width+4

def budget (n width : Nat) : Nat :=
  MeasuredFallbackProcessedWeights.budget n width+scanBudget n (adjustedWidth n width)+
    BinaryFractionalRows.sumBound (n*n) (adjustedWidth n width)+20*n*n+12*n+4

theorem budget_mono {n m width wider : Nat} (vertices : n ≤ m) (fit : width ≤ wider) :
    budget n width ≤ budget m wider := by
  have adjusted : adjustedWidth n width ≤ adjustedWidth m wider := by
    unfold adjustedWidth MeasuredFallbackProcessedWeights.widthFor
    gcongr
  have scanFee : scanBudget n (adjustedWidth n width) ≤ scanBudget m (adjustedWidth m wider) := by
    have maskFee := MeasuredHeavyMask.budgetAt_mono vertices adjusted vertices
    unfold scanBudget
    gcongr
  unfold budget MeasuredFallbackProcessedWeights.budget MeasuredFallbackProcessedWeights.thresholdBudget
    MeasuredFallbackProcessedWeights.cellBudget MeasuredFallbackProcessedWeights.widthFor
    BinaryRationalNormalize.budget BinaryRationalNormalize.budgetBits BinaryEuclidean.stepBudget BinaryFractionalRows.sumBound
  dsimp only
  gcongr

theorem build_spec {n width lower : Nat} (A : Adjacency n) (w : Weights n) (le : lower ≤ n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let result := build A w lower
    maskSupport result.flags = heavy A w lower ∧ (decode result.mass).value = residualTotal A w lower ∧
      StoredBounded result.mass (n*n*(adjustedWidth n width+1)+1) ∧ result.work ≤ budget n width := by
  let adjusted := MeasuredFallbackProcessedWeights.build w
  let selected := scan A adjusted.1 lower
  obtain ⟨adjustedFit,adjustedFee⟩ := MeasuredFallbackProcessedWeights.build_paid w fit
  obtain ⟨mask,remaining,paid⟩ : maskSupport selected.1.1 = heavy A w lower ∧
      selected.1.2 = remove A (heavy A w lower) ∧ selected.2 ≤ scanBudget n (adjustedWidth n width) := by
    simpa only [selected,adjusted,MeasuredFallbackProcessedWeights.build_value] using
      scan_spec (width := adjustedWidth n width) A w le
        (by simpa only [← MeasuredFallbackProcessedWeights.build_value,adjustedWidth] using adjustedFit)
  obtain ⟨mass,fee⟩ := MeasuredUnitBudgetPreparation.arcMass_bounds selected.1.2 adjusted.1
    (show 1 ≤ adjustedWidth n width from Nat.le_add_left 1 (MeasuredFallbackProcessedWeights.widthFor n width+3)) adjustedFit
  refine ⟨mask,?_,mass,?_⟩
  · change (decode (MeasuredUnitBudgetPreparation.arcMass selected.1.2 adjusted.1).1).value = _
    rw [MeasuredUnitBudgetPreparation.arcMass_value,remaining,
      show adjusted.1 = RationalLargeBudgetEdgeFamily.processed w from MeasuredFallbackProcessedWeights.build_value w]
    exact remainingMass A w lower
  · change adjusted.2+selected.2+(MeasuredUnitBudgetPreparation.arcMass selected.1.2 adjusted.1).2+20*n*n+12*n+4 ≤ _
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add adjustedFee paid) fee) _) _) _

end DirectedFlowCutGap.MeasuredFallbackResidualScan
