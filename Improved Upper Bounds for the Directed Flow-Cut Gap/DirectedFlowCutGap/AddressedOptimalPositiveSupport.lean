import DirectedFlowCutGap.AddressedOptimalSpan
import DirectedFlowCutGap.AddressedPositiveSupportCheck

/-! Feed the computed binary span directly to the charged distance search.
The corridor and weight tables are supplied to this component. -/
namespace DirectedFlowCutGap.AddressedOptimalPositiveSupport

open scoped NNRat
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalQuadraticCorridorGuard (corridorAdjacency)

private def limitFraction (span : Bits) : Fraction :=
  ⟨span,[true],by decide⟩

private theorem limit_value (span : Bits) :
    (decode (limitFraction span)).value = (value span : ℚ≥0) := by
  change ((value span : ℚ≥0) / 1) = (value span : ℚ≥0)
  exact div_one _

def search {n : ℕ} (corridor : Adjacency n) (w q : Weights n)
    (total : Fraction) (factor multiplier : Bits) : Bool × ℕ :=
  let span := AddressedOptimalSpan.compute total factor multiplier
  let found := AddressedPositiveSupportCheck.checkWithLimit corridor w q (limitFraction span.1)
  (found.1, span.2 + found.2 + 4)

theorem search_refines {n : ℕ} (corridor : Adjacency n) (w q : Weights n)
    (total : Fraction) (factor multiplier : Bits) :
    (search corridor w q total factor multiplier).1 =
      RationalPositiveSupportSearch.check corridor w q
        (RationalOptimalPositiveSupport.spanBound (decode total).value (value factor) (value multiplier)) := by
  let span := AddressedOptimalSpan.compute total factor multiplier
  have exactSpan := AddressedOptimalSpan.compute_value total factor multiplier
  change value span.1 = _ at exactSpan
  rw [← exactSpan]
  exact AddressedPositiveSupportCheck.checkWithLimit_refines corridor w q _
    (value span.1) (limit_value span.1)

def budget (n width : ℕ) : ℕ :=
  AddressedOptimalSpan.budget width +
    AddressedPositiveSupportCheck.budgetWithLimit n width (AddressedOptimalSpan.width width) + 4

theorem search_paid {n width : ℕ} (corridor : Adjacency n) (w q : Weights n)
    (total : Fraction) (factor multiplier : Bits) (dimension : n.size ≤ width)
    (originalBounds : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (numeratorBounds : ∀ s t : Fin n, q[s.val][t.val].num.length ≤ width)
    (totalFits : StoredBounded total width) (factorFits : factor.length ≤ width)
    (multiplierFits : multiplier.length ≤ width) :
    (search corridor w q total factor multiplier).2 ≤ budget n width := by
  let span := AddressedOptimalSpan.compute total factor multiplier
  obtain ⟨spanFits,spanPaid⟩ := AddressedOptimalSpan.compute_bounds total factor multiplier
    totalFits factorFits multiplierFits
  have limitFits : StoredBounded (limitFraction span.1) (AddressedOptimalSpan.width width) := by
    refine ⟨spanFits,?_⟩
    change 1 ≤ AddressedOptimalSpan.width width
    unfold AddressedOptimalSpan.width
    omega
  exact Nat.add_le_add_right (Nat.add_le_add spanPaid
    (AddressedPositiveSupportCheck.checkWithLimit_paid corridor w q _ limitFits
      dimension originalBounds numeratorBounds)) 4

theorem admits_clipped {n : ℕ} (A : Adjacency n) (w : Weights n)
    (total : Fraction) (factor multiplier : Bits)
    (totalExact : (decode total).value = originalTotal A w)
    (vertices : 2 ≤ n) (positiveFactor : 0 < value factor)
    (positiveMultiplier : 0 < value multiplier) (unit : 1 ≤ originalTotal A w)
    (positiveSpan : 0 < RationalOptimalPositiveSupport.spanBound (originalTotal A w)
      (value factor) (value multiplier))
    (passed : (search (corridorAdjacency A w (value factor)) w
      (RationalTunableEdgeFamily.processed (value factor * value multiplier) w)
      total factor multiplier).1 = true) :
    RationalQuadraticCorridorGuard.clippedGuard A w (value factor) (value multiplier) = true := by
  rw [search_refines,totalExact] at passed
  apply RationalOptimalPositiveSupport.guard_of_check
  rw [RationalOptimalPositiveSupport.check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨vertices,positiveFactor,positiveMultiplier,positiveSpan,unit⟩,passed⟩

end DirectedFlowCutGap.AddressedOptimalPositiveSupport
