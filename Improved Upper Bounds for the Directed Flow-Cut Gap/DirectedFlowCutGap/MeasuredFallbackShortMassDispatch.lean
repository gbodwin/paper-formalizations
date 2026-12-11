import DirectedFlowCutGap.MeasuredFallbackMassBackend
import DirectedFlowCutGap.MeasuredFallbackShortGuard

/-! Check the short-family budgets using one checked mass. Only the chosen
unit or near-unit construction is reached. -/
namespace DirectedFlowCutGap.MeasuredFallbackShortMassDispatch

open scoped NNRat
open BinaryArithmetic (Bits value lessEqual)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalTotal)
open RationalNearUnitEdgeFamily (NearBudget)
open MeasuredFallbackMassBackend (Backend checked)

private inductive Branch where
  | unit
  | near

private def classify (vertices : Bits) (mass : Fraction) : Option Branch × Nat :=
  let unitLower := BinaryRational.le BinaryRational.one mass
  let unitUpper := BinaryRational.le mass BinaryRational.one
  let unitWork := unitLower.2+unitUpper.2
  if unitLower.1 && unitUpper.1 then (some .unit,unitWork+2)
  else
    let near := MeasuredNearUnitEdgePreparation.check vertices mass
    (if near.1 then some .near else none,unitWork+near.2+4)

private theorem unit_value (mass : Fraction) :
    ((BinaryRational.le BinaryRational.one mass).1 && (BinaryRational.le mass BinaryRational.one).1)=true ↔
      (decode mass).value=1 := by
  simp only [Bool.and_eq_true,BinaryRational.le_decode,RawNonnegativeRational.Code.le_eq_true,
    BinaryRational.decode_one,RawNonnegativeRational.Code.value_one]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => h ▸ ⟨le_rfl,le_rfl⟩⟩

private theorem classify_value (vertices : Bits) (mass : Fraction) :
    (classify vertices mass).1 =
      if (decode mass).value=1 then some .unit else
        if NearBudget (value vertices) (decode mass).value then some .near else none := by
  simp only [classify,unit_value,MeasuredNearUnitEdgePreparation.check_value]
  split
  · rfl
  · rfl

private def classifyBudget (width massWidth : Nat) : Nat :=
  2*(2048*(massWidth+1)^2)+MeasuredNearUnitEdgePreparation.checkBudget (massWidth+width+2)+4

private theorem classify_paid {width massWidth : Nat} (vertices : Bits) (mass : Fraction)
    (size : vertices.length ≤ width) (fit : StoredBounded mass massWidth) (one : 1 ≤ massWidth) :
    (classify vertices mass).2 ≤ classifyBudget width massWidth := by
  have unit : StoredBounded BinaryRational.one massWidth := by
    constructor <;> simpa only [BinaryRational.one,List.length_cons,List.length_nil,Nat.zero_add] using one
  have lower := BinaryRational.le_charge unit fit
  have upper := BinaryRational.le_charge fit unit
  have near := MeasuredNearUnitEdgePreparation.check_paid vertices mass
    (width := massWidth+width+2) (by omega) (size.trans (by omega))
    (BinaryFractionalWalkBounds.stored_mono fit (by omega))
  dsimp only [classify,classifyBudget]
  split <;> simp only <;> omega

private def eligible (vertices : Bits) : Bool × Nat := lessEqual [false,true] vertices

private theorem eligible_value (vertices : Bits) :
    (eligible vertices).1=true ↔ 2 ≤ value vertices := by
  rw [eligible,(BinaryArithmetic.lessEqual_spec ..).1]
  rfl

def prepareUsing {n : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) × Nat :=
  let vertices := DirectNaturalView.encode n
  let gate := eligible vertices.1
  let header := vertices.2+gate.2
  if gate.1 then
    let summed := backend.build A w
    let branch := classify vertices.1 summed.mass
    let cost := header+summed.arithmeticWork+summed.addressWork+branch.2
    match branch.1 with
    | some .unit =>
      let unit := MeasuredUnitBudgetPreparation.prepare A w
      (unit.1,cost+unit.2+2)
    | some .near =>
      let near := MeasuredNearUnitEdgePreparation.prepare A w
      (near.1,cost+near.2+2)
    | none => (none,cost+1)
  else (none,header+1)

theorem prepareUsing_value {n width : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (prepareUsing backend A w).1 = (MeasuredFallbackShortGuard.prepare A w).1 := by
  let vertices := (DirectNaturalView.encode n).1
  let mass := (backend.build A w).mass
  have dimension : value vertices = n := by
    simp only [vertices,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have fraction : mass = (MeasuredUnitBudgetPreparation.arcMass A w).1 :=
    congrArg Prod.fst (backend.exactValue A w)
  have total : (decode mass).value = originalTotal A w := by
    rw [fraction,MeasuredUnitBudgetPreparation.arcMass_value]
  have labeled : (classify vertices mass).1 =
      if originalTotal A w=1 then some .unit else
        if NearBudget n (originalTotal A w) then some .near else none := by
    rw [classify_value,dimension,total]
  have gate : (eligible vertices).1 = true ↔ 2 ≤ n := by rw [eligible_value,dimension]
  rw [MeasuredFallbackShortGuard.prepare_value A w one size fit]
  by_cases eligible : 2 ≤ n
  · have yes := gate.mpr eligible
    have positive : 0<n := by omega
    have unit := (MeasuredUnitBudgetPreparation.prepare_spec A w one size fit).1
    have near := (MeasuredNearUnitEdgePreparation.prepare_spec A w one size fit).1
    by_cases unitBudget : originalTotal A w=1
    · simp only [prepareUsing,vertices,mass,ite_eq_left yes,labeled,ite_eq_left unitBudget,unit,eligible,positive,
        true_and]
    · by_cases nearBudget : NearBudget n (originalTotal A w)
      · simp only [prepareUsing,vertices,mass,ite_eq_left yes,labeled,ite_eq_right unitBudget,ite_eq_left nearBudget,
          near,eligible,positive,true_and]
      · simp only [prepareUsing,vertices,mass,ite_eq_left yes,labeled,ite_eq_right unitBudget,ite_eq_right nearBudget,
          eligible,true_and]
  · have no := fun accepted => eligible (gate.mp accepted)
    simp only [prepareUsing,vertices,ite_eq_right no,eligible,false_and,ite_false]

private def massWidth (n width : Nat) : Nat := n*n*(width+1)+1

def budgetUsing (backend : Backend) (n width : Nat) : Nat :=
  16*(width+1)^2+17*(width+3)+BinaryFractionalRows.sumBound (n*n) width+
    backend.budget n width+classifyBudget width (massWidth n width)+
    MeasuredFallbackShortGuard.budget n width+2

theorem prepareUsing_paid {n width : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (prepareUsing backend A w).2 ≤ budgetUsing backend n width := by
  let vertices := DirectNaturalView.encode n
  let total := backend.build A w
  have length : vertices.1.length ≤ width := by
    simpa only [vertices,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using size
  have encoded : vertices.2 ≤ 16*(width+1)^2 := by
    rw [show vertices.2 = (BinaryNaturalView.encode n).2 by simp only [vertices,DirectNaturalView.encode_eq]]
    exact (BinaryNaturalView.encode_paid n).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) 2))
  have eligiblePaid : (MeasuredFallbackShortMassDispatch.eligible vertices.1).2 ≤ 17*(width+3) := by
    have compare := (BinaryArithmetic.lessEqual_spec [false,true] vertices.1).2
    apply compare.trans
    apply Nat.mul_le_mul_left
    simp only [List.length_cons,List.length_nil,Nat.zero_add]
    omega
  have addresses : total.addressWork ≤ backend.budget n width :=
    backend.paid A w size
  have value := backend.exactValue A w
  have mass : total.mass = (MeasuredUnitBudgetPreparation.arcMass A w).1 := congrArg Prod.fst value
  have arithmetic : total.arithmeticWork = (MeasuredUnitBudgetPreparation.arcMass A w).2 := congrArg Prod.snd value
  obtain ⟨massFit,sumFee⟩ := MeasuredUnitBudgetPreparation.arcMass_bounds A w one fit
  have summed : total.arithmeticWork ≤ BinaryFractionalRows.sumBound (n*n) width := arithmetic.trans_le sumFee
  have classified := classify_paid vertices.1 total.mass length (mass ▸ massFit)
    (show 1 ≤ massWidth n width by unfold massWidth; omega)
  have unit := (MeasuredUnitBudgetPreparation.prepare_spec A w one size fit).2
  have near := (MeasuredNearUnitEdgePreparation.prepare_spec A w one size fit).2
  change (if (MeasuredFallbackShortMassDispatch.eligible vertices.1).1 then
      match (classify vertices.1 total.mass).1 with
      | some .unit => (_,vertices.2+(MeasuredFallbackShortMassDispatch.eligible vertices.1).2+
          total.arithmeticWork+total.addressWork+(classify vertices.1 total.mass).2+
          (MeasuredUnitBudgetPreparation.prepare A w).2+2)
      | some .near => (_,vertices.2+(MeasuredFallbackShortMassDispatch.eligible vertices.1).2+
          total.arithmeticWork+total.addressWork+(classify vertices.1 total.mass).2+
          (MeasuredNearUnitEdgePreparation.prepare A w).2+2)
      | none => (none,vertices.2+(MeasuredFallbackShortMassDispatch.eligible vertices.1).2+
          total.arithmeticWork+total.addressWork+(classify vertices.1 total.mass).2+1)
      else (none,vertices.2+(MeasuredFallbackShortMassDispatch.eligible vertices.1).2+1)).2 ≤ _
  unfold budgetUsing MeasuredFallbackShortGuard.budget
  split
  · split <;> simp only <;> omega
  · omega

theorem budgetUsing_mono {n m width wider : Nat} (backend : Backend) (vertices : n ≤ m) (fit : width ≤ wider) :
    budgetUsing backend n width ≤ budgetUsing backend m wider := by
  have address := backend.budgetMono vertices fit
  have old := MeasuredFallbackShortGuard.budget_mono vertices fit
  have arithmetic : BinaryFractionalRows.sumBound (n*n) width ≤ BinaryFractionalRows.sumBound (m*m) wider := by
    unfold BinaryFractionalRows.sumBound
    gcongr
  have guard : classifyBudget width (massWidth n width) ≤ classifyBudget wider (massWidth m wider) := by
    unfold classifyBudget massWidth MeasuredNearUnitEdgePreparation.checkBudget
    gcongr
  unfold budgetUsing
  gcongr

def prepare {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) × Nat :=
  prepareUsing checked A w

theorem prepare_value {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (prepare A w).1 = (MeasuredFallbackShortGuard.prepare A w).1 :=
  prepareUsing_value checked A w one size fit

def budget (n width : Nat) : Nat := budgetUsing checked n width

theorem prepare_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (prepare A w).2 ≤ budget n width :=
  prepareUsing_paid checked A w one size fit

theorem budget_mono {n m width wider : Nat} (vertices : n ≤ m) (fit : width ≤ wider) :
    budget n width ≤ budget m wider :=
  budgetUsing_mono checked vertices fit

end DirectedFlowCutGap.MeasuredFallbackShortMassDispatch
