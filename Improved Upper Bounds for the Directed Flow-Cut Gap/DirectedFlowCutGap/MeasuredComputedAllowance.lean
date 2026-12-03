import DirectedFlowCutGap.MeasuredAllowanceCeiling
import DirectedFlowCutGap.MeasuredCutFrequency
import DirectedFlowCutGap.ActualGroupedMarginal

/-! Compute the exact integer allowance of the retained grouped uniform
family with one scan of the original arc fields. -/
namespace DirectedFlowCutGap.MeasuredComputedAllowance

open scoped NNReal
open BinaryArithmetic (Bits value)
open BinaryNaturalView (encode encode_bits encode_value encode_paid)
open BinaryVectorAccess (readMatrix readMatrix_value readMatrix_paid)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open MeasuredCutFrequency (prepare count count_spec)
open MeasuredAllowanceCeiling (arc arc_width arc_paid arc_value arcBudget maxWord maxWord_value maxWord_paid)

variable {n : Nat}

private def inspect (A : Adjacency n) (w : Weights n) (masks : List (Adjacency n))
    (size : Bits) (positive : 0 < value size) (e : Fin n × Fin n) : Bits × Nat :=
  let actual := readMatrix A e.1 e.2
  if actual.1 then
    let length := readMatrix w e.1 e.2
    let hits := count masks e
    let q := arc size hits.1 positive length.1
    (q.1,actual.2+length.2+hits.2+q.2+4)
  else ([],actual.2+4)

private theorem inspect_le (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (size : Bits) (positive : 0 < value size) (e : Fin n × Fin n) (bound : Nat)
    (same : cuts.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w) :
    value (inspect A w (prepare cuts).1 size positive e).1 ≤ bound ↔
      e ∈ graphEdges (graph A) →
      ((TwoSidedGroupedDistanceCover.family A w).countP (fun cut => decide (e ∈ cut)) : ℝ≥0) ≤
        (value size : ℝ≥0)*(bound : ℝ≥0)*weights w e := by
  have edge : e ∈ graphEdges (graph A) ↔ A[e.1.val][e.2.val] = true := mem_graphEdges _ _
  simp only [inspect,readMatrix_value,edge]
  cases actual : A[e.1.val][e.2.val] with
  | false => simp [BinaryArithmetic.value]
  | true =>
    have hitsEq : value (count (prepare cuts).1 e).1 =
        (TwoSidedGroupedDistanceCover.family A w).countP (fun cut => decide (e ∈ cut)) := by
      rw [← same,List.countP_map,MeasuredCutFrequency.count_prepared]
      rfl
    have zero (empty : (BinaryRational.decode w[e.1.val][e.2.val]).value = 0) :
        value (count (prepare cuts).1 e).1 = 0 := by
      have weightZero : weights w e = 0 := by
        change (((BinaryRational.decode w[e.1.val][e.2.val]).value : ℚ≥0) : ℝ≥0) = 0
        simp [empty]
      have law := (TwoSidedGroupedDistanceCover.family_spec A w).2.2.2 e (edge.mpr actual)
      rw [weightZero,mul_zero,nonpos_iff_eq_zero,Nat.cast_eq_zero] at law
      exact hitsEq.trans law
    simp only [ite_true,true_implies]
    rw [arc_value size _ positive _ zero bound,hitsEq]
    rfl

private def inspectBudget (slots width : Nat) : Nat :=
  4*BinaryVectorAccess.budget width+MeasuredCutFrequency.countBudget slots width+arcBudget width+4

private theorem inspect_bounds (A : Adjacency n) (w : Weights n) (masks : List (Adjacency n))
    (size : Bits) (positive : 0 < value size) (e : Fin n × Fin n) {width : Nat}
    (dimension : n.size ≤ width) (slots : size.length ≤ width) (rows : masks.length ≤ width)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (inspect A w masks size positive e).1.length ≤ 2*width+1 ∧
      (inspect A w masks size positive e).2 ≤ inspectBudget masks.length width := by
  simp only [inspect]
  have ar := readMatrix_paid A e.1 e.2 dimension dimension
  split
  · have mw := readMatrix_paid w e.1 e.2 dimension dimension
    have cs := count_spec masks e dimension
    have stored : BinaryRational.StoredBounded (readMatrix w e.1 e.2).1 width := by
      simpa using fits e.1 e.2
    have paid := arc_paid positive slots (cs.2.1.trans rows) stored
    refine ⟨arc_width positive slots (cs.2.1.trans rows) stored,?_⟩
    unfold inspectBudget
    omega
  · refine ⟨by simp,?_⟩
    unfold inspectBudget
    omega

def run (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) : Bits × Nat :=
  let masks := prepare cuts
  let size := encode cuts.length
  let addressed := (RetainedTapeInput.allPairs n).map fun e =>
    inspect A w masks.1 size.1 ((encode_value cuts.length).symm ▸ positive) e
  let q := maxWord addressed
  (q.1,masks.2+size.2+q.2+8*n*n+4)

theorem run_value (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length)
    (same : cuts.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w) :
    value (run A w cuts positive).1 = ActualGroupedMarginal.allowance A w := by
  have len : cuts.length = (TwoSidedGroupedDistanceCover.family A w).length := by
    simpa only [List.length_map] using congrArg List.length same
  apply eq_of_forall_ge_iff
  intro b
  rw [ActualGroupedMarginal.allowance_iff]
  simp only [run,maxWord_value,List.forall_mem_map,RetainedTapeInput.mem_allPairs,true_implies,
    inspect_le A w cuts _ _ _ b same,encode_value,len]
  rfl

def budget (n length width : Nat) : Nat :=
  length*(MeasuredGroupedCutMask.maskBudget n+4)+4+16*(width+1)^2+
    (n*n*(inspectBudget length width+17*(2*width+1+1)+8)+4)+8*n*n+4

theorem budget_mono {n m l k width : Nat} (vertices : n ≤ m) (cuts : l ≤ k) :
    budget n l width ≤ budget m k width := by
  unfold budget inspectBudget MeasuredCutFrequency.countBudget PaidMaskCount.tallyBudget
  gcongr
  exact MeasuredGroupedCutMask.maskBudget_mono vertices

theorem run_paid (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) {width : Nat} (dimension : n.size ≤ width)
    (rows : cuts.length ≤ width) (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (run A w cuts positive).2 ≤ budget n cuts.length width := by
  let size := encode cuts.length
  have sizeWidth : size.1.length ≤ width := by
    simpa only [size,encode_bits,Nat.size_eq_bits_len] using
      (BinaryNaturalOperations.size_le_self cuts.length).trans rows
  have sizeFee : size.2 ≤ 16*(width+1)^2 :=
    (encode_paid cuts.length).trans (by gcongr; exact (BinaryNaturalOperations.size_le_self _).trans rows)
  have len : (prepare cuts).1.length = cuts.length := by rw [(MeasuredCutFrequency.prepare_spec cuts).1,List.length_map]
  let words := (RetainedTapeInput.allPairs n).map fun e =>
    inspect A w (prepare cuts).1 size.1 ((encode_value cuts.length).symm ▸ positive) e
  have each (word : Bits × Nat) (member : word ∈ words) :
      word.1.length ≤ 2*width+1 ∧ word.2 ≤ inspectBudget cuts.length width := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
    simpa only [len] using inspect_bounds A w _ size.1 _ e dimension sizeWidth (len.trans_le rows) fits
  have scanned := (maxWord_paid words each).2
  have amount : words.length = n*n := by simp [words,RetainedTapeInput.allPairs]
  rw [amount] at scanned
  change (prepare cuts).2+size.2+(maxWord words).2+8*n*n+4 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (MeasuredCutFrequency.prepare_spec cuts).2 sizeFee) scanned) _) _

end DirectedFlowCutGap.MeasuredComputedAllowance
