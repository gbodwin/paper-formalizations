import DirectedFlowCutGap.MeasuredNearUnitEdgePreparation

/-! Use the measured unit and near-unit procedures for the first two literal
fallback branches, in their original order and with the same cut lists. -/
namespace DirectedFlowCutGap.MeasuredFallbackShortGuard

open scoped NNRat
open BinaryArithmetic (Bits value lessEqual)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalTotal)
open RationalNearUnitEdgeFamily (NearBudget)

private def active (n : Nat) : Bool × Nat :=
  let vertices := DirectNaturalView.encode n
  let compared := lessEqual [false,true] vertices.1
  (compared.1,vertices.2+compared.2+4)

private theorem active_value (n : Nat) : (active n).1 = decide (2 ≤ n) := by
  apply Bool.eq_iff_iff.mpr
  change (lessEqual [false,true] (DirectNaturalView.encode n).1).1 = true ↔ decide (2 ≤ n) = true
  rw [(BinaryArithmetic.lessEqual_spec ..).1,
    DirectNaturalView.encode_eq,BinaryNaturalView.encode_value,decide_eq_true_eq]
  rfl

private def activeBudget (width : Nat) : Nat := 16*(width+1)^2+17*(width+3)+4

private theorem active_paid {n width : Nat} (size : n.size ≤ width) : (active n).2 ≤ activeBudget width := by
  let vertices := DirectNaturalView.encode n
  have length : vertices.1.length ≤ width := by
    simpa only [vertices,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using size
  have encode : vertices.2 ≤ 16*(width+1)^2 := by
    simp only [vertices,DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid n).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) 2))
  have compare := (BinaryArithmetic.lessEqual_spec [false,true] vertices.1).2
  have paid : (lessEqual [false,true] vertices.1).2 ≤ 17*(width+3) := by
    apply compare.trans
    apply Nat.mul_le_mul_left
    simp only [List.length_cons,List.length_nil,Nat.zero_add]
    omega
  exact Nat.add_le_add_right (Nat.add_le_add encode paid) _

def prepare {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) × Nat :=
  let guard := active n
  if guard.1 then
    let unit := MeasuredUnitBudgetPreparation.prepare A w
    match unit.1 with
    | some cuts => (some cuts,guard.2+unit.2+1)
    | none =>
      let near := MeasuredNearUnitEdgePreparation.prepare A w
      (near.1,guard.2+unit.2+near.2+2)
  else (none,guard.2+1)

theorem prepare_value {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (prepare A w).1 =
      if 2 ≤ n ∧ originalTotal A w=1 then some (RationalUnitBudgetEdgeFamily.cuts A w)
      else if 2 ≤ n ∧ NearBudget n (originalTotal A w) then some (RationalNearUnitEdgeFamily.cuts A w)
      else none := by
  have unit := (MeasuredUnitBudgetPreparation.prepare_spec A w one size fit).1
  have near := (MeasuredNearUnitEdgePreparation.prepare_spec A w one size fit).1
  by_cases vertices : 2 ≤ n
  · have positive : 0 < n := by omega
    by_cases atUnit : originalTotal A w = 1
    · simp only [prepare,active_value,vertices,positive,decide_true,ite_true,true_and,unit,atUnit]
    · simp only [prepare,active_value,vertices,positive,decide_true,ite_true,true_and,unit,near,atUnit,ite_false]
  · simp only [prepare,active_value,vertices,decide_false,Bool.false_eq_true,ite_false,false_and]

def budget (n width : Nat) : Nat :=
  activeBudget width+MeasuredUnitBudgetPreparation.budget n width+MeasuredNearUnitEdgePreparation.budget n width+2

theorem prepare_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (prepare A w).2 ≤ budget n width := by
  have guard := active_paid size
  have unit := (MeasuredUnitBudgetPreparation.prepare_spec A w one size fit).2
  have near := (MeasuredNearUnitEdgePreparation.prepare_spec A w one size fit).2
  unfold prepare budget
  dsimp only
  split
  · split <;> simp only <;> omega
  · omega

theorem budget_mono {n m width wider : Nat} (vertices : n ≤ m) (fit : width ≤ wider) :
    budget n width ≤ budget m wider := by
  have thresholdPair : ChargedEdgeThresholdDemands.pairBudget n width+ChargedEdgeThresholdDemands.pairBudget n 1+6 ≤
      ChargedEdgeThresholdDemands.pairBudget m wider+ChargedEdgeThresholdDemands.pairBudget m 1+6 := by
    unfold ChargedEdgeThresholdDemands.pairBudget BinaryFractionalWalkBounds.shortestBound
    unfold BinaryFractionalWalkBounds.minimizeBound BinaryFractionalWalkBounds.recoverBound
    unfold BinaryFractionalWalkBounds.roundsBound BinaryFractionalWalkBounds.passBound
    unfold BinaryFractionalWalkBounds.relaxBound BinaryFractionalRows.sumBound
    unfold IntegralNetworkFlow.Tabulated.RetainedPathSearch.searchBound
      IntegralNetworkFlow.Tabulated.RetainedPathSearch.visitBound
    gcongr
  have layout : 24*n*n+16*n+16 ≤ 24*m*m+16*m+16 := by gcongr
  unfold budget activeBudget MeasuredUnitBudgetPreparation.budget MeasuredNearUnitEdgePreparation.budget
  unfold ChargedThresholdPreservation.budget BinaryFractionalRows.sumBound
  unfold MeasuredUnitBudgetFamily.scanBudget MeasuredNearUnitEdgePreparation.checkBudget
  unfold MeasuredNearUnitEdgePreparation.doubledBudget BinaryUnitBudgetQuota.budget
  gcongr
  · change BinaryFractionalRows.sumBound (n*n) width+4096*(n*n*(width+1)+1+1)^2+20*n*n+12*n+8 ≤
      BinaryFractionalRows.sumBound (m*m) wider+4096*(m*m*(wider+1)+1+1)^2+20*m*m+12*m+8
    unfold BinaryFractionalRows.sumBound
    gcongr
  · exact thresholdPair
  · exact layout
  · change n*n*(width+1)+1+width+2 ≤ m*m*(wider+1)+1+wider+2
    gcongr
  · exact layout
  · exact thresholdPair
  · change 6144*(2*width+(n*n*(width+1)+1)+4)^2+11 ≤
      6144*(2*wider+(m*m*(wider+1)+1)+4)^2+11
    gcongr
  · exact layout

end DirectedFlowCutGap.MeasuredFallbackShortGuard
