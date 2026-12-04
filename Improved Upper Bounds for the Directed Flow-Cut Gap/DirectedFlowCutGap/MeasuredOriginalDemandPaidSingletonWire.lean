import DirectedFlowCutGap.MeasuredOriginalDemandPaidSingleton
import DirectedFlowCutGap.CertifiedResidualHopWire

/-! Literal paid-singleton output after measuring the original-demand check. -/
namespace DirectedFlowCutGap.MeasuredOriginalDemandPaidSingletonWire

open scoped NNReal ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open StoredCorridorCutMask (Mask toCut)
open StoredCorridorMaskBitDraw (Output)
open ExactFlowCutGap (efg)
open MeasuredOriginalDemandPaidSingleton (prepareCertified)

def draw {n : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits) : Option Output × ℕ :=
  CertifiedResidualHopWire.emit (prepareCertified A w) tape

def drawSource (source tape : Bits) : Option (Σ _ : ℕ, Option Output × ℕ) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n,A,w⟩ => ⟨n,draw A w tape⟩), parsed.2)

def budget (n width : ℕ) : ℕ :=
  MeasuredCertifiedPaidFactor.budget n width + MeasuredOriginalDemandPaidSingleton.budget n width +
    (n*n*14 + EncodedRoundingInput.arrayBound (n*n)) + MeasuredCorridorMaskOutput.budget n

theorem drawSource_accepted {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits)
    {paid : Adjacency n} (selected : (prepareCertified A w).1 = some paid) :
    ∃ mask : Mask n, ∃ written prep,
      (drawSource source tape).1 = some ⟨n, (some ⟨some mask.toList, 0, written, (tape, 0)⟩, prep)⟩ ∧
      Good A w (toCut mask) ∧ ∀ e ∈ toCut mask, (1 : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let mask := (MeasuredResidualClusterWire.flatten paid).1
  obtain ⟨written, _, wrote⟩ := CertifiedResidualHopWire.emit_accepted selected tape
  refine ⟨mask,written,(draw A w tape).2,?_,?_⟩
  · simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, draw, wrote, mask]
  · rw [show toCut mask = _ from MeasuredResidualClusterWire.flatten_value paid]
    exact MeasuredOriginalDemandPaidSingleton.prepareCertified_sound A w
      (fun s t => (MeasuredRescaleWire.unpack_fields decoded).2 s t) selected

theorem drawSource_refused {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits)
    (refused : (prepareCertified A w).1 = none) :
    (drawSource source tape).1 = some ⟨n, (none,(prepareCertified A w).2)⟩ := by
  simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, draw,
    CertifiedResidualHopWire.emit, refused]

theorem drawSource_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none) (tape : Bits) :
    (drawSource source tape).1 = none ∧
      (drawSource source tape).2 ≤ MeasuredRescaleWire.unpackBudget 0 source.length := by
  have paid := MeasuredRescaleWire.unpackPaid_paid source
  simp only [MeasuredRescaleWire.unpackPaid_value, invalid, Option.map_none, Option.getD_none] at paid
  exact ⟨by simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, invalid, Option.map_none], paid⟩

theorem drawSource_recorded {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits) :
    ResidualClusterSourcePolynomial.recordedTotal (drawSource source tape) ≤
      MeasuredRescaleWire.unpackBudget n source.length + budget n (source.length+1) := by
  have fit (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 s t) (Nat.le_succ _)
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  simp only [MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, Option.getD_some] at parser
  have prepared := MeasuredOriginalDemandPaidSingleton.prepareCertified_paid A w (by omega) fit
  cases selected : (prepareCertified A w).1 with
  | none =>
    rw [ResidualClusterSourcePolynomial.recordedTotal, drawSource_refused decoded tape selected]
    simp only [Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, Nat.add_zero]
    exact (Nat.add_le_add parser prepared).trans (Nat.add_le_add_left
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _)
  | some paid =>
    obtain ⟨written, within, wrote⟩ := CertifiedResidualHopWire.emit_accepted selected tape
    simp only [ResidualClusterSourcePolynomial.recordedTotal, drawSource,
      MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, Option.getD_some, draw, wrote]
    have reached := Nat.add_le_add (Nat.add_le_add prepared (MeasuredResidualClusterWire.flatten_paid paid)) within
    simpa only [budget, Nat.add_assoc] using Nat.add_le_add parser reached

private def demandEnvelope {R : Type*} [Semiring R] (n width : R) : R :=
  let walkWidth := n*(width+2)+1
  let relax := 2+4096*(walkWidth+width+3)^2+64
  let passes := n*(n*((n+1)*relax+17)+1+6)+8
  let column := passes+n*((n+1)*(2048*(n*(width+2)+2)^2+12)+1)+n+1
  (n*column+n+1) + (n*n*(2048*(n*(width+2)+2)^2+7)+1) +
    MeasuredDirectDemandClosure.packedChecksBudget n (n*n) + 4

private theorem demandEnvelope_eval (n width : Polynomial ℕ) (length : ℕ) :
    (demandEnvelope n width).eval length = demandEnvelope (n.eval length) (width.eval length) := by
  simp only [demandEnvelope, MeasuredDirectDemandClosure.packedChecksBudget_eval,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one]

private theorem demandEnvelope_mono {n m width : ℕ} (dimension : n ≤ m) :
    demandEnvelope n width ≤ demandEnvelope m width := by
  have closure := MeasuredDirectDemandClosure.packedChecksBudget_mono dimension (Nat.mul_le_mul dimension dimension)
  dsimp only [demandEnvelope]
  gcongr

noncomputable def sourcePolynomial : Polynomial ℕ :=
  CertifiedPaidCorridorWire.sourceShortcutPolynomial + demandEnvelope Polynomial.X (Polynomial.X+1)

theorem source_budget_le {n length : ℕ} (dimension : n ≤ length) :
    MeasuredRescaleWire.unpackBudget n length + budget n (length+1) ≤ sourcePolynomial.eval length := by
  have column (n width : ℕ) : CachedDistanceTable.columnWork n width =
      n*(n*((n+1)*(2+4096*(n*(width+2)+1+width+3)^2+64)+17)+1+6)+8 +
      n*((n+1)*(2048*(n*(width+2)+2)^2+12)+1)+n+1 := rfl
  simp only [sourcePolynomial, Polynomial.eval_add, demandEnvelope_eval, Polynomial.eval_X, Polynomial.eval_one,
    CertifiedPaidCorridorWire.sourceShortcutPolynomial_eval]
  calc
    MeasuredRescaleWire.unpackBudget n length + budget n (length+1) =
        CertifiedPaidCorridorWire.shortcutBudget n length (length+1) + demandEnvelope n (length+1) := by
      unfold budget MeasuredOriginalDemandPaidSingleton.budget CertifiedPaidCorridorWire.shortcutBudget demandEnvelope
      rw [column]
      ring
    _ ≤ _ := Nat.add_le_add (CertifiedPaidCorridorWire.shortcutBudget_mono dimension length (length+1))
      (demandEnvelope_mono dimension)

theorem drawSource_polynomial (source tape : Bits) :
    ResidualClusterSourcePolynomial.recordedTotal (drawSource source tape) ≤ sourcePolynomial.eval source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    obtain ⟨stopped, parsed⟩ := drawSource_invalid decoded tape
    simp only [ResidualClusterSourcePolynomial.recordedTotal, stopped, Option.map_none, Option.getD_none,
      Nat.add_zero]
    exact parsed.trans ((Nat.le_add_right _ _).trans (source_budget_le (Nat.zero_le _)))
  | some data =>
    obtain ⟨n,A,w⟩ := data
    exact (drawSource_recorded decoded tape).trans (source_budget_le (MeasuredRescaleWire.unpack_fields decoded).1)

end DirectedFlowCutGap.MeasuredOriginalDemandPaidSingletonWire
