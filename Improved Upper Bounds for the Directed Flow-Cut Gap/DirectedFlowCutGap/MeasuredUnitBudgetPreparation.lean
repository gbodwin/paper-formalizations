import DirectedFlowCutGap.ChargedThresholdPreservation
import DirectedFlowCutGap.MeasuredUnitBudgetFamily

/-! The deterministic part of the original weight-one sampler. The binary
sum checks the original total, and charged shortest-path calls decide whether
the empty cut suffices. Only the other branch builds the quota list. -/
namespace DirectedFlowCutGap.MeasuredUnitBudgetPreparation

open scoped BigOperators NNRat NNReal ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights weights demands demands_iff far_iff)
open RationalEdgeDecomposition (originalWeight originalTotal)
open RationalInstanceEdgeFactor (emptyCutAccepted emptyCutAccepted_iff)
open RationalExactEdgeOracle (Edge)

private def rational (a : Fraction) : ℚ≥0 := (decode a).value

def arcFraction {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) : Fraction :=
  if A[e.1.val][e.2.val] then w[e.1.val][e.2.val] else BinaryRational.zero

theorem arcFraction_value {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    (decode (arcFraction A w e)).value = originalWeight A w e := by
  cases present : A[e.1.val][e.2.val] <;>
    simp [arcFraction,originalWeight,RationalEdgeDecomposition.weightQ,
      BinaryFractionalWalkOracle.decodeCost,RationalEdgeThresholds.cost,present]

theorem arcFraction_stored {n width : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n)
    (one : 1 ≤ width) (fit : StoredBounded w[e.1.val][e.2.val] width) :
    StoredBounded (arcFraction A w e) width := by
  unfold arcFraction
  split
  · exact fit
  · exact BinaryFractionalWalkBounds.stored_mono BinaryFractionalWalkBounds.zero_stored one

private theorem sum_value (xs : List Fraction) :
    rational (BinaryFractionalRows.sum xs).1=(xs.map rational).sum := by
  induction xs with
  | nil => simp [BinaryFractionalRows.sum,rational]
  | cons a tail ih =>
    simp only [BinaryFractionalRows.sum,List.map_cons,List.sum_cons,rational,BinaryRational.add_decode,
      RawNonnegativeRational.Code.value_add] at ih ⊢
    rw [ih]

private def arcFractions {n : ℕ} (A : Adjacency n) (w : Weights n) : List Fraction :=
  (RetainedTapeInput.allPairs n).map (arcFraction A w)

def arcMass {n : ℕ} (A : Adjacency n) (w : Weights n) : Fraction × ℕ :=
  BinaryFractionalRows.sum (arcFractions A w)

theorem arcMass_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (decode (arcMass A w).1).value = originalTotal A w := by
  change rational (BinaryFractionalRows.sum (arcFractions A w)).1 = _
  rw [sum_value]
  simp only [arcFractions,List.map_map,Function.comp_def,rational,arcFraction_value,originalTotal]
  rw [← List.sum_toFinset _ (RetainedTapeInput.allPairs_nodup n)]
  congr 1
  ext e
  simp

private def unitBudgetCheck {n : ℕ} (A : Adjacency n) (w : Weights n) : Bool × ℕ :=
  let total := arcMass A w
  let lower := BinaryRational.le BinaryRational.one total.1
  let upper := BinaryRational.le total.1 BinaryRational.one
  (lower.1 && upper.1,total.2+lower.2+upper.2+20*n*n+12*n+8)

private theorem unitBudgetCheck_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (unitBudgetCheck A w).1=true ↔ originalTotal A w=1 := by
  unfold unitBudgetCheck
  simp only [Bool.and_eq_true,BinaryRational.le_decode,RawNonnegativeRational.Code.le_eq_true,
    BinaryRational.decode_one,RawNonnegativeRational.Code.value_one]
  rw [arcMass_value]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => h ▸ ⟨le_rfl,le_rfl⟩⟩

private def budgetCheckWork (n width : ℕ) : ℕ :=
  BinaryFractionalRows.sumBound (n*n) width+4096*(n*n*(width+1)+1+1)^2+20*n*n+12*n+8

theorem arcMass_bounds {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    StoredBounded (arcMass A w).1 (n*n*(width+1)+1) ∧
      (arcMass A w).2 ≤ BinaryFractionalRows.sumBound (n*n) width := by
  let entries := arcFractions A w
  have count : entries.length=n*n := by simp [entries,arcFractions,RetainedTapeInput.allPairs]
  have fields : ∀ x ∈ entries, StoredBounded x width := by
    rintro x seen
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp seen
    exact arcFraction_stored A w e one (fit e)
  have total := BinaryFractionalRows.sum_stored_bound entries width
    (fun x seen => BinaryFractionalRows.stored_raw_bound (fields x seen))
  have spent := BinaryFractionalRows.sum_charge entries width fields
  rw [count] at total spent
  exact ⟨total,spent⟩

private theorem unitBudgetCheck_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (unitBudgetCheck A w).2 ≤ budgetCheckWork n width := by
  obtain ⟨total,spent⟩ := arcMass_bounds A w one fit
  have targetOne : StoredBounded BinaryRational.one (n*n*(width+1)+1) := by
    constructor <;> simp [BinaryRational.one]
  have lower := BinaryRational.le_charge targetOne total
  have upper := BinaryRational.le_charge total targetOne
  change (arcMass A w).2+(BinaryRational.le BinaryRational.one (arcMass A w).1).2+
    (BinaryRational.le (arcMass A w).1 BinaryRational.one).2+20*n*n+12*n+8 ≤ _
  unfold budgetCheckWork
  omega

private def zeros (n : ℕ) : Weights n := Vector.replicate n (Vector.replicate n BinaryRational.zero)

private theorem zeroWeights (n : ℕ) : weights (zeros n) = fun _ => 0 := by
  funext e
  simp [weights,zeros,RationalEdgeThresholds.cost,BinaryFractionalWalkOracle.decodeCost]

private theorem zero_demand {n : ℕ} (A : Adjacency n) (e : Edge n) :
    e ∈ demands A (zeros n) ↔ ¬ Nonempty (SimplePath (graph A) e.1 e.2) := by
  rw [demands_iff]
  change (1 : ℝ≥0∞) ≤ edgeDistance (graph A) (weights (zeros n)) e.1 e.2 ↔ _
  rw [← ENNReal.coe_one,coe_le_edgeDistance_iff,zeroWeights]
  constructor
  · intro long ⟨path⟩
    simpa [SimplePath.edgeWeight] using long path
  · intro unreachable path
    exact (unreachable ⟨path⟩).elim

def emptyCheck {n : ℕ} (A : Adjacency n) (w : Weights n) : Bool × ℕ :=
  ChargedThresholdPreservation.check A w (zeros n)

theorem emptyCheck_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (emptyCheck A w).1 = emptyCutAccepted A w := by
  unfold emptyCheck
  apply Bool.eq_iff_iff.mpr
  rw [ChargedThresholdPreservation.check_value,emptyCutAccepted_iff]
  change decide (demands A w ⊆ demands A (zeros n)) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro preserved s t far path
    exact ((zero_demand A (s,t)).mp (preserved ((demands_iff A w (s,t)).mpr far)) ⟨path⟩).elim
  · intro cut e member
    apply (zero_demand A e).mpr
    intro ⟨path⟩
    obtain ⟨f,_,removed⟩ := cut e.1 e.2 ((demands_iff A w e).mp member) path
    simp at removed

theorem emptyCheck_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (emptyCheck A w).2 ≤ ChargedThresholdPreservation.budget n width 1 :=
  ChargedThresholdPreservation.check_paid A w (zeros n)
    (fun s t => fit (s,t)) (fun _ _ => by simpa [zeros] using BinaryFractionalWalkBounds.zero_stored)

private def layoutWork (n : ℕ) : ℕ := 24*n*n+16*n+16

def prepare {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) × ℕ :=
  if 0<n then
    let unit := unitBudgetCheck A w
    if unit.1 then
      let clear := emptyCheck A w
      if clear.1 then (some [∅],unit.2+clear.2+layoutWork n+8)
      else
        let vertices := DirectNaturalView.encode n
        let cuts := MeasuredUnitBudgetFamily.build vertices.1 A w
        (some cuts.1,unit.2+clear.2+layoutWork n+vertices.2+cuts.2+12)
    else (none,unit.2+6)
  else (none,4)

def budget (n width : ℕ) : ℕ :=
  budgetCheckWork n width+ChargedThresholdPreservation.budget n width 1+layoutWork n+
    16*(width+1)^2+MeasuredUnitBudgetFamily.scanBudget width (n*n) (2*n)+12

theorem prepare_spec {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (prepare A w).1=(if 0<n ∧ originalTotal A w=1 then some (RationalUnitBudgetEdgeFamily.cuts A w) else none) ∧
      (prepare A w).2 ≤ budget n width := by
  have unitPaid := unitBudgetCheck_paid A w one fit
  have clearPaid := emptyCheck_paid A w fit
  let vertices := DirectNaturalView.encode n
  have numeric : BinaryArithmetic.value vertices.1=n := by
    simp only [vertices,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have vertexWidth : vertices.1.length ≤ width := by
    simpa only [vertices,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using size
  have vertexPaid : vertices.2 ≤ 16*(width+1)^2 := by
    have encoded := BinaryNaturalView.encode_paid n
    rw [← DirectNaturalView.encode_eq] at encoded
    exact encoded.trans (by gcongr)
  by_cases hn : 0<n
  · cases hasUnit : (unitBudgetCheck A w).1 with
    | false =>
      have other : originalTotal A w ≠ 1 := fun yes => by
        have bad := (unitBudgetCheck_value A w).mpr yes
        rw [hasUnit] at bad
        cases bad
      simp only [prepare,hn,ite_true,hasUnit,Bool.false_eq_true,ite_false,other,and_false,true_and]
      unfold budget
      omega
    | true =>
      have unit := (unitBudgetCheck_value A w).mp hasUnit
      cases empty : (emptyCheck A w).1 with
      | true =>
        have found : emptyCutAccepted A w=true := (emptyCheck_value A w).symm.trans empty
        simp only [prepare,hn,ite_true,hasUnit,unit,empty,RationalUnitBudgetEdgeFamily.cuts,found,and_self,true_and]
        unfold budget
        omega
      | false =>
        have found : emptyCutAccepted A w=false := (emptyCheck_value A w).symm.trans empty
        obtain ⟨same,paid⟩ := MeasuredUnitBudgetFamily.active_spec vertices.1 numeric A w hn unit found vertexWidth fit
        simp only [prepare,hn,ite_true,hasUnit,unit,empty,Bool.false_eq_true,ite_false,and_self]
        refine ⟨congrArg some same,?_⟩
        change (unitBudgetCheck A w).2+(emptyCheck A w).2+layoutWork n+
          vertices.2+(MeasuredUnitBudgetFamily.build vertices.1 A w).2+12 ≤ _
        unfold budget
        omega
  · simp only [prepare,hn,ite_false,false_and,true_and]
    unfold budget layoutWork
    omega

end DirectedFlowCutGap.MeasuredUnitBudgetPreparation
