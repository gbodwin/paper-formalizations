import DirectedFlowCutGap.MeasuredAdaptiveBudgetArithmetic
import DirectedFlowCutGap.MeasuredUnitBudgetPreparation
import DirectedFlowCutGap.MeasuredRescaleWire
import DirectedFlowCutGap.BinaryNaturalOperations

/-! Compute the actual retained budget with charged binary comparison,
addition, and one final multiplication. -/
namespace DirectedFlowCutGap.MeasuredActualTunedBudget

open scoped BigOperators NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open RawNonnegativeRational (Code)
open MeasuredUnitBudgetPreparation (arcFraction arcFraction_value arcFraction_stored)

private def cutoffCode (n k : Nat) : Code × Nat :=
  let raised := BinaryRawRational.add (Code.ofNat k) Code.one
  let denominator := BinaryRawRational.mul (Code.ofNat n) raised.1
  let reciprocal := BinaryRawRational.div Code.one denominator.1
  (reciprocal.1,raised.2+denominator.2+reciprocal.2+4)

private def cutoffWord (n k : Nat) : Fraction × Nat :=
  let q := cutoffCode n k
  let word := BinaryRawRational.encode q.1
  (word.1,q.2+word.2+4)

private theorem cutoff_value (n k : Nat) :
    (decode (cutoffWord n k).1).value = RationalTunableEdgeFamily.cutoff n k := by
  simp only [cutoffWord,cutoffCode,RationalTunableEdgeFamily.cutoff,BinaryRawRational.encode_value,
    BinaryRawRational.add_value,BinaryRawRational.mul_value,BinaryRawRational.div_value,
    Code.value_add,Code.value_mul,Code.value_div,Code.value_one,Code.value_ofNat,one_div]

private def cutoffBudget (width : Nat) : Nat :=
  3*BinaryRawRational.budget (2*width+1)+40*(2*width+3)^2+8

set_option maxHeartbeats 1200000 in
private theorem cutoff_bounds {n k width : Nat} (size : (Code.ofNat n).Bounded width)
    (precision : (Code.ofNat k).Bounded width) :
    StoredBounded (cutoffWord n k).1 (2*width+2) ∧ (cutoffWord n k).2 ≤ cutoffBudget width := by
  let scale := 2*width+1
  let raised := BinaryRawRational.add (Code.ofNat k) Code.one
  let denominator := BinaryRawRational.mul (Code.ofNat n) raised.1
  let reciprocal := BinaryRawRational.div Code.one denominator.1
  have fitsRaised : raised.1.Bounded (width+1) := by
    simpa only [raised,BinaryRawRational.add_value,Nat.add_zero] using Code.bounded_add precision Code.bounded_one
  have fitsDen : denominator.1.Bounded scale := by
    simpa only [denominator,BinaryRawRational.mul_value,scale,show width+(width+1) = 2*width+1 by omega] using
      Code.bounded_mul size fitsRaised
  have fitsReciprocal : reciprocal.1.Bounded scale := by
    simpa only [reciprocal,BinaryRawRational.div_value,Nat.zero_add] using Code.bounded_div Code.bounded_one fitsDen
  have word := BinaryRawRational.encode_width fitsReciprocal
  have widthLe : width ≤ scale := by unfold scale; omega
  have raisedLe : width+1 ≤ scale := by unfold scale; omega
  have add := BinaryRawRational.add_paid (Code.bounded_mono precision widthLe)
    (Code.bounded_mono Code.bounded_one (Nat.zero_le scale))
  have mul := BinaryRawRational.mul_paid (Code.bounded_mono size widthLe) (Code.bounded_mono fitsRaised raisedLe)
  have div := BinaryRawRational.div_paid (Code.bounded_mono Code.bounded_one (Nat.zero_le scale)) fitsDen
  have encoded := BinaryRawRational.encode_paid fitsReciprocal
  change raised.2 ≤ BinaryRawRational.budget scale at add
  change denominator.2 ≤ BinaryRawRational.budget scale at mul
  change reciprocal.2 ≤ BinaryRawRational.budget scale at div
  refine ⟨word,?_⟩
  change raised.2+denominator.2+reciprocal.2+4+(BinaryRawRational.encode reciprocal.1).2+4 ≤ _
  unfold cutoffBudget
  change _ ≤ 3*BinaryRawRational.budget scale+40*(scale+2)^2+8
  omega

private def retained {n : Nat} (A : Adjacency n) (w : Weights n) (limit : Fraction) (edge : Edge n) : Fraction × Nat :=
  let weight := arcFraction A w edge
  let small := BinaryRational.le weight limit
  (if small.1 then BinaryRational.zero else weight,small.2+8)

private theorem retained_value {n : Nat} (A : Adjacency n) (w : Weights n) (limit : Fraction) (edge : Edge n) :
    (decode (retained A w limit edge).1).value =
      if originalWeight A w edge ≤ (decode limit).value then 0 else originalWeight A w edge := by
  have compared : (BinaryRational.le (arcFraction A w edge) limit).1 = true ↔
      originalWeight A w edge ≤ (decode limit).value := by
    simp only [BinaryRational.le_decode,Code.le_eq_true,arcFraction_value]
  unfold retained
  dsimp only
  by_cases small : originalWeight A w edge ≤ (decode limit).value
  · simp only [ite_eq_left small,ite_eq_left (compared.mpr small),BinaryRational.decode_zero,Code.value_zero]
  · simp only [ite_eq_right small,ite_eq_right (fun seen => small (compared.mp seen)),arcFraction_value]

private theorem retained_width {n width : Nat} (A : Adjacency n) (w : Weights n) (limit : Fraction)
    (edge : Edge n) (positive : 1 ≤ width) (fits : StoredBounded w[edge.1.val][edge.2.val] width) :
    StoredBounded (retained A w limit edge).1 width := by
  unfold retained
  dsimp only
  split
  · exact BinaryFractionalWalkBounds.stored_mono BinaryFractionalWalkBounds.zero_stored positive
  · exact arcFraction_stored A w edge positive fits

private def selected {n : Nat} (A : Adjacency n) (w : Weights n) (limit : Fraction) : List (Fraction × Nat) :=
  (RetainedTapeInput.allPairs n).map (retained A w limit)

private theorem sum_value (xs : List Fraction) :
    (decode (BinaryFractionalRows.sum xs).1).value = (xs.map (fun q => (decode q).value)).sum := by
  induction xs with
  | nil => simp [BinaryFractionalRows.sum]
  | cons a tail ih => simp only [BinaryFractionalRows.sum,BinaryRational.add_decode,Code.value_add,List.map_cons,List.sum_cons,ih]

/-- The recorded fee covers the cutoff, reached comparisons, unreduced
sum, and one scaling operation. -/
def run {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) : Code × Nat :=
  let limit := cutoffWord n k
  let fields := selected A w limit.1
  let accumulated := BinaryFractionalRows.sum (fields.map Prod.fst)
  let raw := BinaryRawRational.decode accumulated.1
  let result := MeasuredAdaptiveBudgetArithmetic.scale k raw.1
  (result.1,limit.2+(fields.map Prod.snd).sum+accumulated.2+raw.2+result.2+20*n*n+8)

theorem run_value {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) :
    (run A w k).1.value = RationalTunableEdgeFamily.adjustedTotal k A w := by
  simp only [run,MeasuredAdaptiveBudgetArithmetic.scale_value,BinaryRawRational.decode_value,sum_value,
    selected,List.map_map,Function.comp_def,retained_value,cutoff_value,RationalTunableEdgeFamily.adjustedTotal]
  congr 1
  rw [← List.sum_toFinset _ (RetainedTapeInput.allPairs_nodup n)]
  congr 1
  ext e
  simp

def budget (n width : Nat) : Nat :=
  let sumWidth := n*n*(width+1)+1
  cutoffBudget width+n*n*(2048*(2*width+3)^2+8)+BinaryFractionalRows.sumBound (n*n) width+
    40*(sumWidth+1)^2+3*BinaryRawRational.budget (MeasuredAdaptiveBudgetArithmetic.scaleWidth sumWidth width)+8+20*n*n+8

theorem run_paid {n k width : Nat} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (size : (Code.ofNat n).Bounded width) (precision : (Code.ofNat k).Bounded width)
    (fieldsFit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) : (run A w k).2 ≤ budget n width := by
  let limit := cutoffWord n k
  let fields := selected A w limit.1
  let accumulated := BinaryFractionalRows.sum (fields.map Prod.fst)
  let raw := BinaryRawRational.decode accumulated.1
  have count : fields.length = n*n := by simp [fields,selected,RetainedTapeInput.allPairs]
  obtain ⟨limitWidth,limitPaid⟩ := cutoff_bounds size precision
  have single (fee : Nat) (member : fee ∈ fields.map Prod.snd) : fee ≤ 2048*(2*width+3)^2+8 := by
    obtain ⟨result,found,rfl⟩ := List.mem_map.mp member
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp found
    have fits := BinaryFractionalWalkBounds.stored_mono (arcFraction_stored A w e positive (fieldsFit e))
      (show width ≤ 2*width+2 by omega)
    exact Nat.add_le_add_right (BinaryRational.le_charge fits limitWidth) 8
  have paidFields : (fields.map Prod.snd).sum ≤ n*n*(2048*(2*width+3)^2+8) := by
    simpa only [List.length_map,count,nsmul_eq_mul,Nat.cast_id] using List.sum_le_length_nsmul _ _ single
  have words : ∀ q ∈ fields.map Prod.fst, StoredBounded q width := by
    intro q found
    obtain ⟨field,present,rfl⟩ := List.mem_map.mp found
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp present
    exact retained_width A w limit.1 e positive (fieldsFit e)
  have paidSum := BinaryFractionalRows.sum_charge (fields.map Prod.fst) width words
  have storedSum := BinaryFractionalRows.sum_stored_bound (fields.map Prod.fst) width
    (fun q found => BinaryFractionalRows.stored_raw_bound (words q found))
  rw [List.length_map,count] at storedSum paidSum
  change limit.2 ≤ cutoffBudget width at limitPaid
  change accumulated.2 ≤ BinaryFractionalRows.sumBound (n*n) width at paidSum
  change StoredBounded accumulated.1 (n*n*(width+1)+1) at storedSum
  have paidDecode : raw.2 ≤ 40*(n*n*(width+1)+1+1)^2 := BinaryRawRational.decode_paid storedSum
  have rawFits : raw.1.Bounded (n*n*(width+1)+1) := by
    rw [show raw.1 = decode accumulated.1 from BinaryRawRational.decode_value _]
    exact BinaryFractionalRows.stored_raw_bound storedSum
  have paidScale := MeasuredAdaptiveBudgetArithmetic.scale_paid precision rawFits
  change limit.2+(fields.map Prod.snd).sum+accumulated.2+raw.2+
    (MeasuredAdaptiveBudgetArithmetic.scale k raw.1).2+20*n*n+8 ≤ _
  unfold budget
  dsimp only
  omega

private theorem budget_dimension_mono {m n : Nat} (dimension : m ≤ n) (width : Nat) :
    budget m width ≤ budget n width := by
  unfold budget BinaryFractionalRows.sumBound MeasuredAdaptiveBudgetArithmetic.scaleWidth BinaryRawRational.budget
  dsimp only
  gcongr

def onSource (source : List Bool) (k : Nat) : Option Code × Nat :=
  let decoded := MeasuredRescaleWire.unpackPaid source
  match decoded.1 with
  | none => (none,decoded.2+4)
  | some ⟨_,A,w⟩ =>
    let computed := run A w k
    (some computed.1,decoded.2+computed.2+4)

theorem onSource_value (source : List Bool) (k : Nat) : (onSource source k).1.map Code.value =
    (MeasuredRescaleWire.unpack source).map fun ⟨_,A,w⟩ => RationalTunableEdgeFamily.adjustedTotal k A w := by
  unfold onSource
  dsimp only
  rw [MeasuredRescaleWire.unpackPaid_value]
  cases MeasuredRescaleWire.unpack source with
  | none => rfl
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    simp only [Option.map_some,run_value]

def sourceBudget (length precisionWidth : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget length length+budget length (length+precisionWidth+1)+4

private theorem unpack_dimension_mono {m n length : Nat} (dimension : m ≤ n) :
    MeasuredRescaleWire.unpackBudget m length ≤ MeasuredRescaleWire.unpackBudget n length := by
  change ChargedSourceAssembly.parseBudget length+(20*m*m+12*m+8)+5 ≤
    ChargedSourceAssembly.parseBudget length+(20*n*n+12*n+8)+5
  gcongr

theorem onSource_paid (source : List Bool) (k : Nat) :
    (onSource source k).2 ≤ sourceBudget source.length k.size := by
  let decoded := MeasuredRescaleWire.unpackPaid source
  let width := source.length+k.size+1
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  change decoded.2 ≤ MeasuredRescaleWire.unpackBudget (decoded.1.map Sigma.fst |>.getD 0) source.length at parser
  unfold onSource
  change (match decoded.1 with
    | none => (none,decoded.2+4)
    | some ⟨_,A,w⟩ => (some (run A w k).1,decoded.2+(run A w k).2+4)).2 ≤ _
  cases seen : decoded.1 with
  | none =>
    simp only [seen,Option.map_none,Option.getD_none] at parser
    have paid := parser.trans (unpack_dimension_mono (Nat.zero_le source.length))
    unfold sourceBudget
    dsimp only
    omega
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    have parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩ :=
      (MeasuredRescaleWire.unpackPaid_value source).symm.trans seen
    obtain ⟨dimension,fields⟩ := MeasuredRescaleWire.unpack_fields parsed
    have ones : 1 ≤ width := by unfold width; omega
    have dim : n.size ≤ width := (BinaryNaturalOperations.size_le_self n).trans
      (dimension.trans (by unfold width; omega))
    have trials : k.size ≤ width := by unfold width; omega
    have fits (e : Edge n) : StoredBounded w[e.1.val][e.2.val] width :=
      BinaryFractionalWalkBounds.stored_mono (fields e.1 e.2) (by unfold width; omega)
    have computed := (run_paid A w ones (BinaryNaturalOperations.ofNat_fit dim)
      (BinaryNaturalOperations.ofNat_fit trials) fits).trans (budget_dimension_mono dimension width)
    simp only [seen,Option.map_some,Option.getD_some] at parser
    exact Nat.add_le_add_right (Nat.add_le_add (parser.trans (unpack_dimension_mono dimension)) computed) 4

end DirectedFlowCutGap.MeasuredActualTunedBudget
