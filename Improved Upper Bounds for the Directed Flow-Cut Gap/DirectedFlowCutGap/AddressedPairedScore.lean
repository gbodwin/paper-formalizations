import DirectedFlowCutGap.AddressedCutPrices
import DirectedFlowCutGap.MeasuredPairedCutSearch
import DirectedFlowCutGap.PhysicalPairedEdge

/-! Replacing the two score readers preserves the winner, tie rule and
second unread suffix. Only reached scores add recorded work. -/
namespace DirectedFlowCutGap.AddressedPairedScore

open BinaryArithmetic (Bits)
open BinaryRational (Fraction StoredBounded)
open BinaryFractionalRows (Row get)
open EncodedEdgeLineInput (lineSize)
open PhysicalCoverAccess (Read)
open MeasuredPairedCutSearch (Solver)

private theorem select_refines {A : Type} (next prior : A → Fraction × ℕ) (cap : ℕ)
    (equal : ∀ pair, (next pair).1 = (prior pair).1)
    (paid : ∀ pair, (next pair).2 ≤ (prior pair).2 + cap) (first second : A) :
    (PairedCutSearch.select next first second).1 = (PairedCutSearch.select prior first second).1 ∧
      (PairedCutSearch.select next first second).2 ≤ (PairedCutSearch.select prior first second).2 + cap + cap := by
  have left := paid first
  have right := paid second
  simp only [PairedCutSearch.select, equal, true_and]
  omega

theorem run_refines {A : Type} (next prior : A → Fraction × ℕ) (cap : ℕ)
    (equal : ∀ pair, (next pair).1 = (prior pair).1)
    (paid : ∀ pair, (next pair).2 ≤ (prior pair).2 + cap)
    (mass size : Solver A) (tape : Bits) :
    (MeasuredPairedCutSearch.run next mass size tape).1 = (MeasuredPairedCutSearch.run prior mass size tape).1 ∧
      (MeasuredPairedCutSearch.run next mass size tape).2 ≤
        (MeasuredPairedCutSearch.run prior mass size tape).2 + cap + cap := by
  cases massResult : (mass tape).1 with
  | none =>
    simp only [MeasuredPairedCutSearch.run, massResult]
    exact ⟨trivial, (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩
  | some massCut =>
    obtain ⟨first, rest⟩ := massCut
    cases sizeResult : (size rest).1 with
    | none =>
      simp only [MeasuredPairedCutSearch.run, massResult, sizeResult]
      exact ⟨trivial, (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩
    | some sizeCut =>
      obtain ⟨second, suffix⟩ := sizeCut
      have compared := select_refines next prior cap equal paid first second
      simp only [MeasuredPairedCutSearch.run, massResult, sizeResult, compared.1]
      exact ⟨trivial, by have bounded := compared.2; omega⟩

def vertexScore {n : ℕ} (costs : Row n) (out : EncodedVertexSolver.Output n) : Fraction × ℕ :=
  let score := AddressedCutPrices.cutScore costs out
  (score.1.1, score.1.2 + score.2)

theorem vertexScore_refines {n width : ℕ} (costs : Row n) (out : EncodedVertexSolver.Output n)
    (stored : ∀ i, StoredBounded (get costs i) width) :
    (vertexScore costs out).1 = (BinaryCutPriceSelection.cutScore costs out).1 ∧
      (vertexScore costs out).2 ≤ (BinaryCutPriceSelection.cutScore costs out).2 +
        AddressedCutPrices.budget n width := by
  obtain ⟨same, paid⟩ := AddressedCutPrices.cutScore_spec costs out stored
  simp only [vertexScore, same, true_and]
  exact Nat.add_le_add_left paid _

def edgeScore {n : ℕ} (costs : Row (lineSize n)) : EncodedEdgeSolver.Output n → Fraction × ℕ
  | .cut mask =>
    let line := BinaryEdgeProjection.toLine mask
    let score := vertexScore costs (.cut line.1)
    (score.1, score.2 + (line.2 + 2))
  | .invalid | .infeasible _ => (BinaryRational.zero, 2)

theorem edgeScore_refines {n width : ℕ} (costs : Row (lineSize n)) (out : EncodedEdgeSolver.Output n)
    (stored : ∀ i, StoredBounded (get costs i) width) :
    (edgeScore costs out).1 = (PhysicalPairedEdge.score costs out).1 ∧
      (edgeScore costs out).2 ≤ (PhysicalPairedEdge.score costs out).2 +
        AddressedCutPrices.budget (lineSize n) width := by
  cases out with
  | cut mask =>
    let line := BinaryEdgeProjection.toLine mask
    let after := vertexScore costs (.cut line.1)
    let before := BinaryCutPriceSelection.cutScore costs (.cut line.1)
    obtain ⟨equal, paid⟩ := vertexScore_refines costs (.cut line.1) stored
    change after.1 = before.1 ∧ after.2+(line.2+2) ≤ before.2+(line.2+2)+AddressedCutPrices.budget (lineSize n) width
    refine ⟨equal, ?_⟩
    change after.2 ≤ before.2+AddressedCutPrices.budget (lineSize n) width at paid
    omega
  | invalid | infeasible _ => exact ⟨rfl, Nat.le_add_right _ _⟩

end DirectedFlowCutGap.AddressedPairedScore
