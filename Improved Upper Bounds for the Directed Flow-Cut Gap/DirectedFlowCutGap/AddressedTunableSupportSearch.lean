import DirectedFlowCutGap.AddressedTunableSupportMask

/-! Search the supplied corridor using only the original weights and
the exact binary positivity mask. -/
namespace DirectedFlowCutGap.AddressedTunableSupportSearch

open scoped NNReal NNRat
open BinaryArithmetic (Bits value mulCanonical)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights weights)
open RationalTunableEdgeFamily (processed)
open AddressedTunableSupportMask (build build_width cutoffBudget cutoffWidth markBudget)

def search {n : ℕ} (corridor : Adjacency n) (w : Weights n)
    (vertices : Bits) (total : Fraction) (factor multiplier : Bits) : Bool × ℕ :=
  let precision := mulCanonical factor multiplier
  let support := build vertices precision.1 w
  let found := AddressedOptimalPositiveSupport.search corridor w support.1 total factor multiplier
  (found.1,precision.2+support.2+found.2+4)

theorem search_refines {n : ℕ} (corridor : Adjacency n) (w : Weights n)
    (vertices : Bits) (total : Fraction) (factor multiplier : Bits)
    (dimension : value vertices = n) (positiveFactor : 0 < value factor)
    (positiveMultiplier : 0 < value multiplier) :
    (search corridor w vertices total factor multiplier).1 =
      (AddressedOptimalPositiveSupport.search corridor w (processed (value factor * value multiplier) w)
        total factor multiplier).1 := by
  let precision := mulCanonical factor multiplier
  let support := (build vertices precision.1 w).1
  have precisionValue : value precision.1 = value factor * value multiplier :=
    (BinaryArithmetic.canonical_values factor multiplier).2.1
  have positive : 0 < value precision.1 := precisionValue.symm ▸ Nat.mul_pos positiveFactor positiveMultiplier
  have same (e : Fin n × Fin n) :
      0 < weights support e ↔ 0 < weights (processed (value factor * value multiplier) w) e := by
    rw [← precisionValue]
    exact AddressedTunableSupportMask.build_positive_iff vertices precision.1 w dimension positive e
  change (AddressedOptimalPositiveSupport.search corridor w support total factor multiplier).1 = _
  rw [AddressedOptimalPositiveSupport.search_refines,AddressedOptimalPositiveSupport.search_refines]
  apply Bool.eq_iff_iff.mpr
  simp only [RationalPositiveSupportSearch.check_iff,same]

def budget (n width : ℕ) : ℕ :=
  512*(width+1)^2 + (cutoffBudget (2*width) + markBudget n (cutoffWidth (2*width)) + 3) +
    AddressedOptimalPositiveSupport.budget n (width+1) + 4

theorem search_paid {n width : ℕ} (corridor : Adjacency n) (w : Weights n)
    (vertices : Bits) (total : Fraction) (factor multiplier : Bits)
    (dimension : n.size ≤ width) (verticesFit : vertices.length ≤ width)
    (inputFits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (totalFits : StoredBounded total width) (factorFits : factor.length ≤ width)
    (multiplierFits : multiplier.length ≤ width) :
    (search corridor w vertices total factor multiplier).2 ≤ budget n width := by
  let precision := mulCanonical factor multiplier
  let support := build vertices precision.1 w
  have precisionFits : precision.1.length ≤ 2*width := by
    change (mulCanonical factor multiplier).1.length ≤ _
    rw [(BinaryArithmetic.canonical_values factor multiplier).2.2.2]
    have raw := CandidateEnumeration.size_mul_le (value factor) (value multiplier)
    have left := Nat.size_le.mpr (BinaryArithmetic.value_lt factor)
    have right := Nat.size_le.mpr (BinaryArithmetic.value_lt multiplier)
    omega
  have precPaid := (BinaryArithmetic.canonical_charges factorFits multiplierFits).2
  have supportPaid := AddressedTunableSupportMask.build_paid vertices precision.1 w
    (verticesFit.trans (by omega)) precisionFits
    fun s t => BinaryFractionalWalkBounds.stored_mono (inputFits s t) (by omega)
  have nextWidth : width ≤ width+1 := Nat.le_succ _
  have foundPaid := AddressedOptimalPositiveSupport.search_paid corridor w support.1 total factor multiplier
    (dimension.trans nextWidth) (fun s t => BinaryFractionalWalkBounds.stored_mono (inputFits s t) nextWidth)
    (fun s t => (build_width vertices precision.1 w s t).1.trans (by omega))
    (BinaryFractionalWalkBounds.stored_mono totalFits nextWidth) (factorFits.trans nextWidth)
    (multiplierFits.trans nextWidth)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add precPaid supportPaid) foundPaid) 4

theorem admits_clipped {n : ℕ} (A : Adjacency n) (w : Weights n)
    (vertices : Bits) (total : Fraction) (factor multiplier : Bits)
    (dimension : value vertices = n)
    (totalExact : (decode total).value = RationalEdgeDecomposition.originalTotal A w)
    (enoughVertices : 2 ≤ n) (positiveFactor : 0 < value factor)
    (positiveMultiplier : 0 < value multiplier)
    (unit : 1 ≤ RationalEdgeDecomposition.originalTotal A w)
    (positiveSpan : 0 < RationalOptimalPositiveSupport.spanBound
      (RationalEdgeDecomposition.originalTotal A w) (value factor) (value multiplier))
    (passed : (search (RationalQuadraticCorridorGuard.corridorAdjacency A w (value factor))
      w vertices total factor multiplier).1 = true) :
    RationalQuadraticCorridorGuard.clippedGuard A w (value factor) (value multiplier) = true := by
  rw [search_refines _ _ _ _ _ _ dimension positiveFactor positiveMultiplier] at passed
  exact AddressedOptimalPositiveSupport.admits_clipped A w total factor multiplier totalExact
    enoughVertices positiveFactor positiveMultiplier unit positiveSpan passed

end DirectedFlowCutGap.AddressedTunableSupportSearch
