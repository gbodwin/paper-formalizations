import DirectedFlowCutGap.MeasuredUnitBudgetPreparation
import DirectedFlowCutGap.BinaryVectorAccess

/-! Use checked binary matrix coordinates to collect the exact stored arc
fractions before summing their mass. -/
namespace DirectedFlowCutGap.MeasuredFallbackCheckedMass

open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)

structure Result where
  mass : Fraction
  arithmeticWork : Nat
  addressWork : Nat

private def readArc {n : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n) : Fraction × Nat :=
  let present := BinaryVectorAccess.readMatrix A e.1 e.2
  if present.1 then
    let weight := BinaryVectorAccess.readMatrix w e.1 e.2
    (weight.1,present.2+weight.2+3)
  else (BinaryRational.zero,present.2+2)

private theorem readArc_value {n : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    (readArc A w e).1 = MeasuredUnitBudgetPreparation.arcFraction A w e := by
  simp only [readArc,MeasuredUnitBudgetPreparation.arcFraction,BinaryVectorAccess.readMatrix_value]
  split <;> rfl

private def perArcBudget (width : Nat) : Nat := 4*BinaryVectorAccess.budget width+3

private theorem readArc_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n) (size : n.size ≤ width) :
    (readArc A w e).2 ≤ perArcBudget width := by
  have adjacency := BinaryVectorAccess.readMatrix_paid A e.1 e.2 size size
  have weight := BinaryVectorAccess.readMatrix_paid w e.1 e.2 size size
  dsimp only [readArc,perArcBudget]
  split <;> simp only <;> omega

def build {n : Nat} (A : Adjacency n) (w : Weights n) : Result :=
  let scanned := (RetainedTapeInput.allPairs n).map (readArc A w)
  let total := BinaryFractionalRows.sum (scanned.map Prod.fst)
  ⟨total.1,total.2,(scanned.map Prod.snd).sum⟩

theorem build_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    let found := build A w
    (found.mass,found.arithmeticWork) = MeasuredUnitBudgetPreparation.arcMass A w := by
  change BinaryFractionalRows.sum (((RetainedTapeInput.allPairs n).map (readArc A w)).map Prod.fst) = _
  rw [List.map_map]
  have exact : (Prod.fst ∘ readArc A w) = MeasuredUnitBudgetPreparation.arcFraction A w :=
    funext (readArc_value A w)
  rw [exact]
  rfl

def budget (n width : Nat) : Nat := n*n*perArcBudget width

theorem build_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (size : n.size ≤ width) :
    (build A w).addressWork ≤ budget n width := by
  let fees := ((RetainedTapeInput.allPairs n).map (readArc A w)).map Prod.snd
  have count : fees.length = n*n := by simp [fees,RetainedTapeInput.allPairs]
  have fee (amount : Nat) (member : amount ∈ fees) : amount ≤ perArcBudget width := by
    simp only [fees,List.map_map,List.mem_map,Function.comp_def] at member
    obtain ⟨edge,_,rfl⟩ := member
    exact readArc_paid A w edge size
  have total := List.sum_le_length_nsmul fees (perArcBudget width) fee
  rw [count,nsmul_eq_mul] at total
  exact total

theorem budget_mono {n m width wider : Nat} (vertices : n ≤ m) (fit : width ≤ wider) :
    budget n width ≤ budget m wider := by
  unfold budget perArcBudget BinaryVectorAccess.budget
  gcongr

end DirectedFlowCutGap.MeasuredFallbackCheckedMass
