import DirectedFlowCutGap.ZeroQuotaWeights
import DirectedFlowCutGap.BinaryLargestQuota
import DirectedFlowCutGap.PaidMaskCount
import DirectedFlowCutGap.MeasuredMandatoryMask
import DirectedFlowCutGap.SortedSurplusGuard

/-! Measure the original-graph sorted surplus predicate. Its arithmetic
uses the supplied binary fractions, including their stored padding. -/
namespace DirectedFlowCutGap.MeasuredSortedQuota

open scoped NNRat
open BinaryArithmetic (value lessEqual lessEqual_spec compare_spec)
open BinaryRational (Fraction StoredBounded decode)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open RationalEdgeDecomposition (originalWeight originalTotal)
open RationalNearUnitEdgeFamily (mandatory)
open MeasuredCommonArcs (maskSupport mem_maskSupport)
open MeasuredCommonQuotaPreparation (massWidth)
open MeasuredUnitBudgetPreparation (arcFraction arcFraction_stored arcFraction_value arcMass arcMass_bounds arcMass_value)

private def collect {n width : Nat} (A mask : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    List (BinaryLargestQuota.Entry width) :=
  ((RetainedTapeInput.allPairs n).filter fun e => A[e.1.val][e.2.val] && !mask[e.1.val][e.2.val]).map
    fun e => ⟨arcFraction A w e, arcFraction_stored A w e positive (fits e)⟩

private theorem collect_length {n width : Nat} (A mask : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (collect A mask w positive fits).length ≤ n*n := by
  rw [collect, List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  simp [RetainedTapeInput.allPairs]

theorem collect_arc_bound {n width : Nat} (A mask : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (collect A mask w positive fits).length ≤ (arcSet A).card := by
  let kept := (RetainedTapeInput.allPairs n).filter fun e =>
    A[e.1.val][e.2.val] && !mask[e.1.val][e.2.val]
  have nodup := (RetainedTapeInput.allPairs_nodup n).filter
    (fun e => A[e.1.val][e.2.val] && !mask[e.1.val][e.2.val])
  change (kept.map _).length ≤ _
  rw [List.length_map, ← List.toFinset_card_of_nodup nodup]
  apply Finset.card_le_card
  intro e member
  have keptEdge := List.mem_filter.mp (List.mem_toFinset.mp member)
  rw [arcSet_value, mem_graphEdges]
  exact (Bool.and_eq_true_iff.mp keptEdge.2).1

private theorem collect_allowance {n width : Nat} (A mask : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (support : maskSupport mask = mandatory A w) (q : Nat) :
    OptimalQuotaCeiling.largest q ((collect A mask w positive fits).map BinaryLargestQuota.value) =
      OptimalQuotaCeiling.largest q (((RetainedTapeInput.allPairs n).filter fun e =>
        decide (e ∉ mandatory A w)).map (originalWeight A w)) := by
  have rank (e : Edge n) : (!mask[e.1.val][e.2.val]) = decide (e ∉ mandatory A w) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, ← mem_maskSupport, support]
  simp only [collect, List.map_map, Function.comp_def, BinaryLargestQuota.value,
    arcFraction_value, rank, ← List.filter_filter]
  apply ZeroQuotaWeights.largest_filter
  intro e _ absent
  simp [originalWeight, absent]

private def quarters : Fraction := ⟨[true,true], [false,false,true], by decide⟩

private def layout (n width : Nat) : Nat := 16*n*n+12*n+16*(width+1)^2+16

private def runWith {n width : Nat} (A : Adjacency n) (w : Weights n) (span : Nat)
    (positive : 1 ≤ width) (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (top : Nat → List (BinaryLargestQuota.Entry width) → Fraction × Nat) : Bool × Nat :=
  let vertices := BinaryNaturalView.encode n
  let maximum := BinaryNaturalView.encode span
  let total := arcMass A w
  let mask := MeasuredMandatoryMask.scan A w total.1
  let mandatoryCount := PaidMaskCount.run mask.1
  let quota := BinaryDivision.sub maximum.1 mandatoryCount.1
  let largest := top (value quota.1) (collect A mask.1 w positive fits)
  let openBand := BinaryArithmetic.compare total.1.den total.1.num
  let enough := lessEqual [false,false,true] vertices.1
  let within := BinaryRational.le largest.1 quarters
  (enough.1 && openBand.less && within.1, vertices.2+maximum.2+total.2+mask.2+mandatoryCount.2+
    quota.2+largest.2+openBand.steps+enough.2+within.2+layout n width)

def run {n width : Nat} (A : Adjacency n) (w : Weights n) (span : Nat)
    (positive : 1 ≤ width) (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) : Bool × Nat :=
  runWith A w span positive fits BinaryLargestQuota.run

def runBalanced {n width : Nat} (A : Adjacency n) (w : Weights n) (span : Nat)
    (positive : 1 ≤ width) (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) : Bool × Nat :=
  runWith A w span positive fits BinaryLargestQuota.runBalanced

private def comparisonWidth (n width : Nat) : Nat := massWidth n width + width + 3

private def budgetWith (n width quotaBudget : Nat) : Nat :=
  32*(width+1)^2 + BinaryFractionalRows.sumBound (n*n) width +
    MeasuredMandatoryMask.budget n width (massWidth n width) + PaidMaskCount.budget n +
    64*(width+n*n+1) + quotaBudget +
    33*(comparisonWidth n width+1) + 2048*(comparisonWidth n width+1)^2+layout n width

private def listBudget (n width : Nat) : Nat :=
  RecordedSort.budget (n*n) (2048*(width+1)^2) +
    BinaryFractionalRows.sumBound (n*n) width + 8*(n*n)+8

private def listArcLogBudget (arcs width : Nat) : Nat :=
  RecordedSortLogBudget.budget arcs (2048*(width+1)^2) +
    BinaryFractionalRows.sumBound arcs width + 8*arcs+8

def budget (n width : Nat) : Nat := budgetWith n width (listBudget n width)

def budgetArcLog (n arcs width : Nat) : Nat := budgetWith n width (listArcLogBudget arcs width)

private def listBalancedBudget (arcs width : Nat) : Nat :=
  RecordedSortLogBudget.budget arcs (2048*(width+1)^2) +
    BalancedQuotaSum.budget arcs width + 8*arcs+8

def budgetBalanced (n arcs width : Nat) : Nat := budgetWith n width (listBalancedBudget arcs width)

private theorem run_spec_with {n width : Nat} (A : Adjacency n) (w : Weights n) (span : Nat)
    (limited : span ≤ n) (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) (quotaBudget : Nat)
    (top : Nat → List (BinaryLargestQuota.Entry width) → Fraction × Nat)
    (topSpec : ∀ q entries, (decode (top q entries).1).value =
      OptimalQuotaCeiling.largest q (entries.map BinaryLargestQuota.value) ∧
      StoredBounded (top q entries).1 (min q entries.length*(width+1)+1))
    (quotaPaid : ∀ (q : Nat) (entries : List (BinaryLargestQuota.Entry width)),
      entries.length ≤ n*n → entries.length ≤ (arcSet A).card →
        (top q entries).2 ≤ quotaBudget) :
    ((runWith A w span positive fits top).1 = true ↔ SortedSurplusGuard.admits A w span) ∧
      (runWith A w span positive fits top).2 ≤ budgetWith n width quotaBudget := by
  let vertices := BinaryNaturalView.encode n
  let maximum := BinaryNaturalView.encode span
  let total := arcMass A w
  let mask := MeasuredMandatoryMask.scan A w total.1
  let mandatoryCount := PaidMaskCount.run mask.1
  let quota := BinaryDivision.sub maximum.1 mandatoryCount.1
  let off := collect A mask.1 w positive fits
  let largest := top (value quota.1) off
  let B := comparisonWidth n width
  have largestValue := (topSpec (value quota.1) off).1
  have weight := arcMass_value A w
  obtain ⟨totalWidth, totalFee⟩ := arcMass_bounds A w positive fits
  obtain ⟨support, maskFee⟩ := MeasuredMandatoryMask.scan_spec A w total.1 weight positive fits totalWidth
  obtain ⟨mandatoryValue, mandatoryFit, mandatoryFee⟩ := PaidMaskCount.run_spec mask.1
  have quotaValue : value quota.1 = span - (mandatory A w).card := by
    dsimp only [quota]
    rw [(BinaryDivision.sub_spec _ _).1, BinaryNaturalView.encode_value, mandatoryValue, support]
  have above : (BinaryArithmetic.compare total.1.den total.1.num).less = true ↔ 1 < originalTotal A w := by
    rw [(compare_spec _ _).1, ← weight]
    change _ ↔ (1 : ℚ≥0) < (value total.1.num : ℚ≥0) / (value total.1.den : ℚ≥0)
    rw [lt_div_iff₀ (Nat.cast_pos.mpr total.1.den_pos), one_mul]
    norm_cast
  constructor
  · change ((lessEqual [false,false,true] vertices.1).1 &&
        (BinaryArithmetic.compare total.1.den total.1.num).less &&
        (BinaryRational.le largest.1 quarters).1) = true ↔ _
    have enough : (lessEqual [false,false,true] vertices.1).1 = true ↔ 4 ≤ n := by
      rw [(lessEqual_spec _ _).1, BinaryNaturalView.encode_value]
      rfl
    simp only [Bool.and_eq_true, and_assoc, enough, above, BinaryRational.le_decode,
      RawNonnegativeRational.Code.le_eq_true]
    change (4 ≤ n ∧ 1 < originalTotal A w ∧ (decode largest.1).value ≤ 3/4) ↔ _
    rw [largestValue, collect_allowance A mask.1 w positive fits support, quotaValue]
    rfl
  · have spanWidth := (Nat.size_le_size limited).trans dimension
    have vertexBits : vertices.1.length ≤ width := by
      simpa only [vertices, BinaryNaturalView.encode_bits, ← Nat.size_eq_bits_len] using dimension
    have spanBits : maximum.1.length ≤ width := by
      simpa only [maximum, BinaryNaturalView.encode_bits, ← Nat.size_eq_bits_len] using spanWidth
    have vertexFee := (BinaryNaturalView.encode_paid n).trans
      (show 16*(n.size+1)^2 ≤ 16*(width+1)^2 by gcongr)
    have spanFee := (BinaryNaturalView.encode_paid span).trans
      (show 16*(span.size+1)^2 ≤ 16*(width+1)^2 by gcongr)
    have quotaFee := (BinaryDivision.sub_spec maximum.1 mandatoryCount.1).2.2
    have quotaCap : quota.2 ≤ 64*(width+n*n+1) := by
      change quota.2 ≤ _ at quotaFee
      change mandatoryCount.1.length ≤ n*n at mandatoryFit
      omega
    have offLen : off.length ≤ n*n := collect_length A mask.1 w positive fits
    have taken : min (value quota.1) off.length ≤ n*n := (Nat.min_le_right _ _).trans offLen
    have offArcs : off.length ≤ (arcSet A).card := collect_arc_bound A mask.1 w positive fits
    have largestFee : largest.2 ≤ quotaBudget := quotaPaid (value quota.1) off offLen offArcs
    have largestFit := (topSpec (value quota.1) off).2
    have wideLargest : StoredBounded largest.1 B := by
      apply BinaryFractionalWalkBounds.stored_mono largestFit
      have product := Nat.mul_le_mul_right (width+1) taken
      unfold B comparisonWidth massWidth
      omega
    have wideTotal : StoredBounded total.1 B :=
      BinaryFractionalWalkBounds.stored_mono totalWidth (by unfold B comparisonWidth massWidth; omega)
    have wideCap : StoredBounded quarters B := by
      have three : 3 ≤ B := by unfold B comparisonWidth; omega
      constructor <;> simp [quarters] <;> omega
    have withinFee := BinaryRational.le_charge wideLargest wideCap
    have aboveFee := (compare_spec total.1.den total.1.num).2.2
    have aboveCap : (BinaryArithmetic.compare total.1.den total.1.num).steps ≤ 16*(B+1) := by
      have fits : max total.1.den.length total.1.num.length ≤ B := max_le wideTotal.2 wideTotal.1
      omega
    have enoughFee := (lessEqual_spec [false,false,true] vertices.1).2
    have enoughCap : (lessEqual [false,false,true] vertices.1).2 ≤ 17*(B+1) := by
      have fits : max [false,false,true].length vertices.1.length ≤ B := by
        apply max_le
        · simp; unfold B comparisonWidth; omega
        · unfold B comparisonWidth; omega
      omega
    change vertices.2+maximum.2+total.2+mask.2+mandatoryCount.2+quota.2+largest.2+
      (BinaryArithmetic.compare total.1.den total.1.num).steps+
      (lessEqual [false,false,true] vertices.1).2+(BinaryRational.le largest.1 quarters).2+layout n width ≤ _
    change vertices.2 ≤ _ at vertexFee
    change maximum.2 ≤ _ at spanFee
    change total.2 ≤ _ at totalFee
    change mask.2 ≤ MeasuredMandatoryMask.budget n width (massWidth n width) at maskFee
    change mandatoryCount.2 ≤ _ at mandatoryFee
    change largest.2 ≤ _ at largestFee
    unfold budgetWith
    change _ ≤ _ + 33*(B+1)+2048*(B+1)^2+layout n width
    omega

theorem run_spec {n width : Nat} (A : Adjacency n) (w : Weights n) (span : Nat)
    (limited : span ≤ n) (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    ((run A w span positive fits).1 = true ↔ SortedSurplusGuard.admits A w span) ∧
      (run A w span positive fits).2 ≤ budget n width := by
  apply run_spec_with A w span limited positive dimension fits (listBudget n width) BinaryLargestQuota.run
    (fun q entries => ⟨(BinaryLargestQuota.spec q entries).1, BinaryLargestQuota.stored q entries⟩)
  intro q entries count _
  have taken : min q entries.length ≤ n*n := (Nat.min_le_right _ _).trans count
  have paid := (BinaryLargestQuota.spec q entries).2
  have sortFee : RecordedSort.budget entries.length (2048*(width+1)^2) ≤
      RecordedSort.budget (n*n) (2048*(width+1)^2) := by
    unfold RecordedSort.budget
    gcongr
  have sumFee := BinaryFractionalWalkBounds.sumBound_mono (B := width) taken
  unfold listBudget
  omega

theorem run_spec_arcLog {n width : Nat} (A : Adjacency n) (w : Weights n) (span : Nat)
    (limited : span ≤ n) (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    ((run A w span positive fits).1 = true ↔ SortedSurplusGuard.admits A w span) ∧
      (run A w span positive fits).2 ≤ budgetArcLog n (arcSet A).card width := by
  apply run_spec_with A w span limited positive dimension fits (listArcLogBudget (arcSet A).card width) BinaryLargestQuota.run
    (fun q entries => ⟨(BinaryLargestQuota.spec q entries).1, BinaryLargestQuota.stored q entries⟩)
  intro q entries _ count
  have taken : min q entries.length ≤ (arcSet A).card := (Nat.min_le_right _ _).trans count
  have paid := BinaryLargestQuota.paid_log q entries
  have sortFee : RecordedSortLogBudget.budget entries.length (2048*(width+1)^2) ≤
      RecordedSortLogBudget.budget (arcSet A).card (2048*(width+1)^2) := by
    unfold RecordedSortLogBudget.budget
    have size := Nat.add_le_add_right (Nat.size_le_size count) 1
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (max_le_max le_rfl count) size)
  have sumFee := BinaryFractionalWalkBounds.sumBound_mono (B := width) taken
  unfold listArcLogBudget
  omega

theorem run_spec_balanced {n width : Nat} (A : Adjacency n) (w : Weights n) (span : Nat)
    (limited : span ≤ n) (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    ((runBalanced A w span positive fits).1 = true ↔ SortedSurplusGuard.admits A w span) ∧
      (runBalanced A w span positive fits).2 ≤ budgetBalanced n (arcSet A).card width := by
  apply run_spec_with A w span limited positive dimension fits (listBalancedBudget (arcSet A).card width)
    BinaryLargestQuota.runBalanced (fun q entries =>
      ⟨(BinaryLargestQuota.balanced_spec q entries).1,(BinaryLargestQuota.balanced_spec q entries).2.1⟩)
  intro q entries _ count
  have taken : min q entries.length ≤ (arcSet A).card := (Nat.min_le_right _ _).trans count
  have paid := (BinaryLargestQuota.balanced_spec q entries).2.2
  have sortFee : RecordedSortLogBudget.budget entries.length (2048*(width+1)^2) ≤
      RecordedSortLogBudget.budget (arcSet A).card (2048*(width+1)^2) := by
    unfold RecordedSortLogBudget.budget
    have size := Nat.add_le_add_right (Nat.size_le_size count) 1
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (max_le_max le_rfl count) size)
  have sumFee : BalancedQuotaSum.budget (min q entries.length) width ≤
      BalancedQuotaSum.budget (arcSet A).card width := by
    unfold BalancedQuotaSum.budget
    gcongr
  unfold listBalancedBudget
  omega

theorem budgetBalanced_mono {n a b width : Nat} (h : a ≤ b) :
    budgetBalanced n a width ≤ budgetBalanced n b width := by
  have sorting : RecordedSortLogBudget.budget a (2048*(width+1)^2) ≤
      RecordedSortLogBudget.budget b (2048*(width+1)^2) := by
    unfold RecordedSortLogBudget.budget
    have bits := Nat.add_le_add_right (Nat.size_le_size h) 1
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (max_le_max le_rfl h) bits)
  have sum : BalancedQuotaSum.budget a width ≤ BalancedQuotaSum.budget b width := by
    unfold BalancedQuotaSum.budget
    gcongr
  unfold budgetBalanced budgetWith listBalancedBudget
  omega

end DirectedFlowCutGap.MeasuredSortedQuota
