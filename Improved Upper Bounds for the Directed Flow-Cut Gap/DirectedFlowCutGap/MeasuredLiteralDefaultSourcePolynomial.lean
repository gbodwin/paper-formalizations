import DirectedFlowCutGap.MeasuredLiteralDefaultSampler
import DirectedFlowCutGap.AddressedResidualHopSourcePolynomial
import DirectedFlowCutGap.MeasuredOriginalDemandPaidSingletonWire

/-! Bound the sum of the recorded literal default sampler costs. -/
namespace DirectedFlowCutGap.MeasuredLiteralDefaultSourcePolynomial

open scoped NNRat NNReal ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open ExactFlowCutGap (efg)
open MeasuredLiteralDefaultSampler (drawBudget drawSource recordedTotal sampleBudget)
open AddressedResidualDefaultTapeBudget (familyBudget tapeBudget)

private def maskEnvelope {R : Type*} [Semiring R] (n : R) : R :=
  let cells := n*n
  let array := cells^2+15*cells+2
  let insertion := cells*(2*MeasuredDirectDemandMask.comparisonCap n+9)+array
  array + cells*(insertion+3)+1+3*cells+3

private theorem mask_exact (n : ℕ) : maskEnvelope n = MeasuredLiteralCutMask.budget n := rfl

private theorem mask_eval (n : Polynomial ℕ) (length : ℕ) :
    (maskEnvelope n).eval length = maskEnvelope (n.eval length) := by
  simp only [maskEnvelope, MeasuredDirectDemandMask.comparisonCap,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one]

private theorem mask_mono {n m : ℕ} (dimension : n ≤ m) : maskEnvelope n ≤ maskEnvelope m := by
  dsimp only [maskEnvelope, MeasuredDirectDemandMask.comparisonCap]
  gcongr

private noncomputable def familyPolynomial : Polynomial ℕ := RationalHorizonSourceBudget.sourcePolynomial + 4*Polynomial.X + 3

noncomputable def sourcePolynomial : Polynomial ℕ :=
  AddressedResidualHopSourcePolynomial.sourcePolynomial + MeasuredOriginalDemandPaidSingletonWire.sourcePolynomial +
    (BinaryFamilySampler.budget familyPolynomial (familyPolynomial+1)+16*(familyPolynomial+1)^2+3) +
      maskEnvelope Polynomial.X

private theorem extra_eval (length : ℕ) :
    (BinaryFamilySampler.budget familyPolynomial (familyPolynomial+1)+16*(familyPolynomial+1)^2+3
       + maskEnvelope Polynomial.X).eval length = sampleBudget (familyBudget length)+maskEnvelope length := by
  have size : familyPolynomial.eval length = familyBudget length := by
    simp only [familyPolynomial, familyBudget, RationalHorizonSourceBudget.sourcePolynomial_eval,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  simp only [sampleBudget, BinaryFamilySampler.budget, BinaryFamilySampler.listCharge, mask_eval,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one,
    Polynomial.eval_X, size]

theorem source_budget_le {n length limit : ℕ} (dimension : n ≤ length) (limited : limit ≤ 16) :
    MeasuredRescaleWire.unpackBudget n length + drawBudget n (length+1) limit (familyBudget length) ≤
      sourcePolynomial.eval length := by
  have first := AddressedResidualHopSourcePolynomial.source_budget_le dimension limited
  have second := MeasuredOriginalDemandPaidSingletonWire.source_budget_le dimension
  have mask := mask_mono dimension
  rw [mask_exact n] at mask
  have overhead := extra_eval length
  simp only [Polynomial.eval_add] at overhead
  simp only [sourcePolynomial, Polynomial.eval_add]
  unfold drawBudget MeasuredResidualDefaultSetup.budget
  unfold AddressedResidualHopWire.budget at first
  unfold MeasuredOriginalDemandPaidSingletonWire.budget at second
  omega

private theorem small_limit {n : ℕ} (A : Adjacency n) (w : Weights n) :
    8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w) ≤ 16 := by
  unfold RationalCheckedCorridorFamily.lowerFactor
  split <;> first | decide | (split <;> decide)

theorem drawSource_polynomial (source tape : Bits) :
    recordedTotal (drawSource source tape) ≤ sourcePolynomial.eval source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    have parse := MeasuredRescaleWire.unpackPaid_paid source
    simp only [MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_none, Option.getD_none] at parse
    simp only [recordedTotal, drawSource, MeasuredRescaleWire.unpackPaid_value,
      decoded, Option.map_none, Option.getD_none, Nat.add_zero]
    exact parse.trans ((Nat.le_add_right _ _).trans (source_budget_le (Nat.zero_le _) (Nat.zero_le 16)))
  | some data =>
    obtain ⟨n,A,w⟩ := data
    exact (MeasuredLiteralDefaultSampler.drawSource_recorded decoded tape).trans
      (source_budget_le (MeasuredRescaleWire.unpack_fields decoded).1 (small_limit A w))

noncomputable def literalLaw (n bits : ℕ) (source : Bits) : PMF (Option (Finset (Edge n))) :=
  (EncodedSolverBits.fairTape bits).map fun tape =>
    AddressedResidualDefaultReadback.decode n ((drawSource source tape).1.map (fun ⟨m,result⟩ => ⟨m,result.frame⟩))

theorem literalLaw_eq (n bits : ℕ) (source : Bits) :
    literalLaw n bits source = AddressedResidualDefaultReadback.literalLaw n bits source := by
  simp only [literalLaw, AddressedResidualDefaultReadback.literalLaw, MeasuredLiteralDefaultSampler.drawSource_value]

theorem literalLaw_at_source_budget {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    let law := literalLaw n (tapeBudget source.length) source
    law none = 0 ∧ (∀ cut, some cut ∈ law.support → Good A w cut) ∧
      ∀ e, FiniteAmplification.probability law (fun out => out.elim False (fun cut => e ∈ cut)) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  simpa only [literalLaw_eq] using AddressedResidualDefaultTapeBudget.literalLaw_at_source_budget decoded

end DirectedFlowCutGap.MeasuredLiteralDefaultSourcePolynomial
