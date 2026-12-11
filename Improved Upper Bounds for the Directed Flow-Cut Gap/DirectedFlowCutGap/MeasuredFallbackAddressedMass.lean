import DirectedFlowCutGap.FallbackBitMatrixRead
import DirectedFlowCutGap.MeasuredFallbackCheckedMass

/-! Sum the same stored arc fractions by traversing supplied bit-addressed
row banks. This ledger measures the reached binary reads and arithmetic.
Preparing the banks remains outside the read ledger. -/
namespace DirectedFlowCutGap.MeasuredFallbackAddressedMass

open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackCheckedMass (Result)

private def readArc {n : Nat} (adjacency : List (List Bool)) (weights : List (List Fraction)) (e : Edge n) :
    Fraction × Nat :=
  let present := FallbackBitMatrixRead.readFin adjacency e.1 e.2
  if present.1.getD false then
    let weight := FallbackBitMatrixRead.readFin weights e.1 e.2
    (weight.1.getD BinaryRational.zero,present.2+weight.2+3)
  else (BinaryRational.zero,present.2+2)

private theorem readArc_value {n : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    (readArc (FallbackBitMatrixRead.pack A) (FallbackBitMatrixRead.pack w) e).1 =
      MeasuredUnitBudgetPreparation.arcFraction A w e := by
  simp only [readArc,MeasuredUnitBudgetPreparation.arcFraction,FallbackBitMatrixRead.readFin_value,Option.getD_some]
  split <;> rfl

private def perArcBudget (n width : Nat) : Nat := 2*FallbackBitMatrixRead.finBudget n n width+3

private theorem readArc_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n) (size : n.size ≤ width) :
    (readArc (FallbackBitMatrixRead.pack A) (FallbackBitMatrixRead.pack w) e).2 ≤ perArcBudget n width := by
  have adjacency := FallbackBitMatrixRead.readFin_paid A e.1 e.2 size size
  have weight := FallbackBitMatrixRead.readFin_paid w e.1 e.2 size size
  dsimp only [readArc,perArcBudget]
  split <;> simp only <;> omega

def buildFrom {n : Nat} (adjacency : List (List Bool)) (weights : List (List Fraction)) : Result :=
  let scanned := (RetainedTapeInput.allPairs n).map (readArc adjacency weights)
  let total := BinaryFractionalRows.sum (scanned.map Prod.fst)
  ⟨total.1,total.2,(scanned.map Prod.snd).sum⟩

def build {n : Nat} (A : Adjacency n) (w : Weights n) : Result :=
  buildFrom (n := n) (FallbackBitMatrixRead.pack A) (FallbackBitMatrixRead.pack w)

theorem build_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    let found := build A w
    (found.mass,found.arithmeticWork) = MeasuredUnitBudgetPreparation.arcMass A w := by
  let values : Edge n → Fraction × Nat := readArc (FallbackBitMatrixRead.pack A) (FallbackBitMatrixRead.pack w)
  change BinaryFractionalRows.sum (((RetainedTapeInput.allPairs n).map values).map Prod.fst) = _
  rw [List.map_map]
  have exact : (Prod.fst ∘ values) = MeasuredUnitBudgetPreparation.arcFraction A w :=
    funext (readArc_value A w)
  rw [exact]
  rfl

def budget (n width : Nat) : Nat := n*n*perArcBudget n width

theorem build_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (size : n.size ≤ width) :
    (build A w).addressWork ≤ budget n width := by
  let values : Edge n → Fraction × Nat := readArc (FallbackBitMatrixRead.pack A) (FallbackBitMatrixRead.pack w)
  let fees := ((RetainedTapeInput.allPairs n).map values).map Prod.snd
  have count : fees.length = n*n := by simp [fees,RetainedTapeInput.allPairs]
  have fee (amount : Nat) (member : amount ∈ fees) : amount ≤ perArcBudget n width := by
    simp only [fees,List.map_map,List.mem_map,Function.comp_def] at member
    obtain ⟨edge,_,rfl⟩ := member
    exact readArc_paid A w edge size
  have total := List.sum_le_length_nsmul fees (perArcBudget n width) fee
  rw [count,nsmul_eq_mul] at total
  exact total

theorem budget_mono {n m width wider : Nat} (vertices : n ≤ m) (fit : width ≤ wider) :
    budget n width ≤ budget m wider := by
  unfold budget perArcBudget
  have scan := FallbackBitMatrixRead.finBudget_mono vertices vertices fit
  gcongr

end DirectedFlowCutGap.MeasuredFallbackAddressedMass
