import DirectedFlowCutGap.MeasuredResidualClusterWire

namespace DirectedFlowCutGap.ResidualClusterSourcePolynomial

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open StoredCorridorCutMask (Mask toCut)
open ExactFlowCutGap (efg)
open MeasuredResidualClusterWire (drawSource)

private def extraEnvelope {R : Type*} [Semiring R] (m : R) : R :=
  let array := m^2+15*m+2
  let layout := m*(14+(16*m+array))+array
  let grouping := ClosedShortcutMatrix.budget m +
    m*(m*(2*BinaryVectorAccess.budget m+6)+3)+20*m*m+16*m+8
  let tally := 8*m*(m+1)+4*(m+1)
  let cmp := 2*(7+16*(m+1)^2)+16*(m+1)
  let crossing := 7+m*(7+cmp+2)+(4*m+4)
  let localCost := (tally+m*cmp+(4*m+4)) + (7+(tally+m*7+(4*m+4))) +
    (tally+m*14+(4*m+4)) + 17*(m+5+1) + 32*(m+2) + 4
  let test := 16*(5+1)^2 + m*(crossing+localCost+2) + (4*m+4)
  layout + grouping + test + 3

private theorem extraEnvelope_eval (m : ℕ) : (extraEnvelope Polynomial.X).eval m = extraEnvelope m := by
  simp only [extraEnvelope, Polynomial.eval_X, ClosedShortcutMatrix.budget_eval, BinaryVectorAccess.budget,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one]

private theorem extraEnvelope_bound {n m limit : ℕ} (dimension : n ≤ m) (limitBound : limit ≤ 16) :
    MeasuredResidualClusterPreparation.residualBudget n + AutomaticWeakLabels.budget n +
      MeasuredResidualClusterCertificate.budget n limit + 3 ≤ extraEnvelope m := by
  have nSize : n.size ≤ m := (Nat.size_le.mpr Nat.lt_two_pow_self).trans dimension
  have lSize : (limit+1).size ≤ 5 :=
    (Nat.size_le_size (Nat.add_le_add_right limitBound 1)).trans (by decide)
  have maxSize : max n (limit+1).size ≤ m+5 :=
    max_le (dimension.trans (Nat.le_add_right _ _)) (lSize.trans (Nat.le_add_left _ _))
  have closure := ClosedShortcutMatrix.budget_mono dimension
  let array := m^2+15*m+2
  let layout := m*(14+(16*m+array))+array
  let grouping := ClosedShortcutMatrix.budget m +
    m*(m*(2*BinaryVectorAccess.budget m+6)+3)+20*m*m+16*m+8
  let tally := 8*m*(m+1)+4*(m+1)
  let cmp := 2*(7+16*(m+1)^2)+16*(m+1)
  let crossing := 7+m*(7+cmp+2)+(4*m+4)
  let localCounts := (tally+m*cmp+(4*m+4)) + (7+(tally+m*7+(4*m+4))) +
    (tally+m*14+(4*m+4))
  let localCost := localCounts + 17*(m+5+1) + 32*(m+2) + 4
  have layoutBound : MeasuredResidualClusterPreparation.residualBudget n ≤ layout := by
    unfold MeasuredResidualClusterPreparation.residualBudget EncodedRoundingInput.arrayBound layout array
    simp only [Nat.mul_comm n 16]
    gcongr
  have groupingBound : AutomaticWeakLabels.budget n ≤ grouping := by
    change ClosedShortcutMatrix.budget n + n*(n*(2*BinaryVectorAccess.budget n.size+6)+3)+20*n*n+16*n+8 ≤ _
    dsimp only [grouping, BinaryVectorAccess.budget]
    gcongr
  have crossingBound : MeasuredResidualClusterCertificate.crossingBudget n ≤ crossing := by
    unfold MeasuredResidualClusterCertificate.crossingBudget MeasuredResidualLabelClass.compareBudget crossing cmp
    gcongr
  have countBound : MeasuredResidualDegreeCount.budget n (MeasuredResidualLabelClass.compareBudget n) +
      (7 + MeasuredResidualDegreeCount.budget n 7) + MeasuredResidualDegreeCount.budget n 14 ≤ localCounts := by
    unfold MeasuredResidualDegreeCount.budget PaidMaskCount.tallyBudget MeasuredResidualLabelClass.compareBudget
      localCounts tally cmp
    gcongr
  have localBound : MeasuredResidualClusterCertificate.localBudget n (limit+1).size ≤ localCost := by
    unfold MeasuredResidualClusterCertificate.localBudget localCost
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add countBound
      (Nat.mul_le_mul_left 17 (Nat.add_le_add_right maxSize 1)))
      (Nat.mul_le_mul_left 32 (Nat.add_le_add_right dimension 2))) 4
  have testBound : MeasuredResidualClusterCertificate.budget n limit ≤
      16*(5+1)^2 + m*(crossing+localCost+2) + (4*m+4) := by
    unfold MeasuredResidualClusterCertificate.budget
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add layoutBound groupingBound) testBound) 3

open Polynomial in
noncomputable def sourcePolynomial : Polynomial ℕ :=
  CertifiedPaidCorridorWire.sourceShortcutPolynomial + extraEnvelope X

theorem source_budget_le {n length limit : ℕ} (dimension : n ≤ length) (small : limit ≤ 16) :
    MeasuredRescaleWire.unpackBudget n length +
      MeasuredResidualClusterWire.budget n (length+1) limit ≤ sourcePolynomial.eval length := by
  have base := CertifiedPaidCorridorWire.shortcutBudget_mono dimension length (length+1)
  have extra := extraEnvelope_bound dimension small
  simp only [sourcePolynomial, Polynomial.eval_add, extraEnvelope_eval,
    CertifiedPaidCorridorWire.sourceShortcutPolynomial_eval]
  calc
    MeasuredRescaleWire.unpackBudget n length + MeasuredResidualClusterWire.budget n (length+1) limit =
      CertifiedPaidCorridorWire.shortcutBudget n length (length+1) +
        (MeasuredResidualClusterPreparation.residualBudget n + AutomaticWeakLabels.budget n +
          MeasuredResidualClusterCertificate.budget n limit + 3) := by
        unfold MeasuredResidualClusterWire.budget MeasuredResidualClusterWire.prepareBudget
          CertifiedPaidCorridorWire.shortcutBudget
        ring
    _ ≤ _ := Nat.add_le_add base extra

private theorem limit_le {n : ℕ} (A : Adjacency n) (w : Weights n) :
    8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w) ≤ 16 := by
  unfold RationalCheckedCorridorFamily.lowerFactor
  split <;> first | decide | (split <;> decide)

theorem drawSource_polynomial {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits)
    (accepted : (MeasuredResidualClusterWire.prepare A w).1.2 = true) :
    ∃ mask : Mask n, ∃ written prep,
      (drawSource source tape).1 = some ⟨n, (some ⟨some mask.toList, 0, written, (tape, 0)⟩, prep)⟩ ∧
      (drawSource source tape).2 + prep + written ≤ sourcePolynomial.eval source.length ∧
      Good A w (toCut mask) ∧ ∀ e ∈ toCut mask, (1 : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  obtain ⟨mask,written,prep,output,work,valid,marginal⟩ :=
    MeasuredResidualClusterWire.drawSource_accepted decoded tape accepted
  exact ⟨mask,written,prep,output,
    work.trans (source_budget_le (MeasuredRescaleWire.unpack_fields decoded).1 (limit_le A w)),valid,marginal⟩

open StoredCorridorMaskBitDraw (Output) in
/-- A readback of the three recorded fee fields on any literal outcome. -/
def recordedTotal (result : Option (Σ _ : ℕ, Option Output × ℕ) × ℕ) : ℕ :=
  result.2 + (result.1.map fun decoded =>
    decoded.2.2 + (decoded.2.1.map Output.writeUnits).getD 0).getD 0

theorem drawSource_total_polynomial (source tape : Bits) :
    recordedTotal (drawSource source tape) ≤ sourcePolynomial.eval source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    have parsed := MeasuredRescaleWire.unpackPaid_paid source
    simp only [MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_none, Option.getD_none] at parsed
    have totalBound := source_budget_le (n := 0) (limit := 0) (Nat.zero_le source.length) (by decide)
    have onlyParser : recordedTotal (drawSource source tape) = (MeasuredRescaleWire.unpackPaid source).2 := by
      simp only [recordedTotal, drawSource, MeasuredRescaleWire.unpackPaid_value, decoded,
        Option.map_none, Option.getD_none, Nat.add_zero]
    rw [onlyParser]
    exact parsed.trans ((Nat.le_add_right _ _).trans totalBound)
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    cases accepted : (MeasuredResidualClusterWire.prepare A w).1.2 with
    | false =>
      have parsed := MeasuredRescaleWire.unpackPaid_paid source
      simp only [MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, Option.getD_some] at parsed
      have fit (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (source.length+1) :=
        BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 s t) (Nat.le_succ _)
      have prep := MeasuredResidualClusterWire.prepare_paid A w (by omega) fit
      have setupBound : (MeasuredResidualClusterWire.prepare A w).2 ≤
          MeasuredResidualClusterWire.budget n (source.length+1)
            (8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) :=
        prep.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      simp only [recordedTotal, drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some,
        Option.getD_some, MeasuredResidualClusterWire.draw_refused A w tape accepted, Option.map_none,
        Option.getD_none, Nat.add_zero]
      exact (Nat.add_le_add parsed setupBound).trans
        (source_budget_le (MeasuredRescaleWire.unpack_fields decoded).1 (limit_le A w))
    | true =>
      obtain ⟨mask,written,prep,output,paid,_,_⟩ := drawSource_polynomial decoded tape accepted
      simp only [recordedTotal, output, Option.map_some, Option.getD_some]
      rw [← Nat.add_assoc]
      exact paid

end DirectedFlowCutGap.ResidualClusterSourcePolynomial
