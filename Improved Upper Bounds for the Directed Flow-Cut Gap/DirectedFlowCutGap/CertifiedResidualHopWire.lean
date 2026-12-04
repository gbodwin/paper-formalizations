import DirectedFlowCutGap.CertifiedResidualHopGuard
import DirectedFlowCutGap.MeasuredResidualClusterWire
import DirectedFlowCutGap.ResidualClusterSourcePolynomial

/-! Original-order output for the checked residual hop shortcut. -/
namespace DirectedFlowCutGap.CertifiedResidualHopWire

open scoped NNReal ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open StoredCorridorCutMask (Mask toCut)
open StoredCorridorMaskBitDraw (Output)
open ExactFlowCutGap (efg)

/-- Emit an original-order mask after a reached check. A refusal keeps the reached fee. -/
def emit {n : ℕ} (reached : Option (Adjacency n) × ℕ) (tape : Bits) : Option Output × ℕ :=
  match reached.1 with
  | none => (none, reached.2)
  | some paid =>
    let flat := MeasuredResidualClusterWire.flatten paid
    let wrote := (MeasuredCorridorMaskOutput.write flat.1).map fun (bits, fee) =>
      ⟨some bits, 0, fee, (tape, 0)⟩
    (wrote, reached.2 + flat.2)

theorem emit_value {n : ℕ} {a b : Option (Adjacency n) × ℕ} (same : a.1 = b.1) (tape : Bits) :
    (emit a tape).1 = (emit b tape).1 := by
  unfold emit
  rw [same]
  cases b.1 <;> rfl

theorem emit_accepted {n : ℕ} {reached : Option (Adjacency n) × ℕ} {paid : Adjacency n}
    (selected : reached.1 = some paid) (tape : Bits) :
    let flat := MeasuredResidualClusterWire.flatten paid
    ∃ written ≤ MeasuredCorridorMaskOutput.budget n,
      emit reached tape = (some ⟨some flat.1.toList, 0, written, (tape, 0)⟩, reached.2 + flat.2) := by
  obtain ⟨fee, bound, output⟩ := MeasuredCorridorMaskOutput.write_spec (MeasuredResidualClusterWire.flatten paid).1
  exact ⟨fee, bound, by simp only [emit, selected, output, Option.map_some]⟩

/-- The optional shortcut leaves the tape alone and writes a mask only on acceptance. -/
def draw {n : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits) : Option Output × ℕ :=
  emit (CertifiedResidualHopGuard.tryMaskWithWork A w) tape

def budget (n width : ℕ) : ℕ :=
  CertifiedResidualHopGuard.budget n width + (n*n*14 + EncodedRoundingInput.arrayBound (n*n)) +
    MeasuredCorridorMaskOutput.budget n

theorem draw_accepted {n width : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits)
    (positive : 1 ≤ width) (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width)
    {paid : Adjacency n} (accepted : (CertifiedResidualHopGuard.tryMaskWithWork A w).1 = some paid) :
    ∃ mask : Mask n, ∃ written,
      (draw A w tape).1 = some ⟨some mask.toList, 0, written, (tape, 0)⟩ ∧
      (draw A w tape).2 + written ≤ budget n width ∧
      Good A w (toCut mask) ∧ ∀ e ∈ toCut mask, (1 : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let mask := (MeasuredResidualClusterWire.flatten paid).1
  obtain ⟨valid, marginal⟩ := CertifiedResidualHopGuard.tryMaskWithWork_sound A w fits accepted
  obtain ⟨written, within, wrote⟩ := emit_accepted accepted tape
  refine ⟨mask, written, ?_, ?_, ?_⟩
  · simp only [draw, wrote, mask]
  · simp only [draw, wrote]
    exact Nat.add_le_add (Nat.add_le_add (CertifiedResidualHopGuard.tryMaskWithWork_paid A w positive fits)
      (MeasuredResidualClusterWire.flatten_paid paid)) within
  · rw [show toCut mask = _ from MeasuredResidualClusterWire.flatten_value paid]
    exact ⟨valid, marginal⟩

def drawSource (source tape : Bits) : Option (Σ _ : ℕ, Option Output × ℕ) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n,A,w⟩ => ⟨n,draw A w tape⟩), parsed.2)

theorem drawSource_accepted {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits)
    {paid : Adjacency n} (accepted : (CertifiedResidualHopGuard.tryMaskWithWork A w).1 = some paid) :
    ∃ mask : Mask n, ∃ written prep,
      (drawSource source tape).1 = some ⟨n, (some ⟨some mask.toList, 0, written, (tape, 0)⟩, prep)⟩ ∧
      (drawSource source tape).2 + prep + written ≤ MeasuredRescaleWire.unpackBudget n source.length +
        budget n (source.length+1) ∧
      Good A w (toCut mask) ∧ ∀ e ∈ toCut mask, (1 : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have fit (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 s t) (Nat.le_succ _)
  obtain ⟨mask,written,out,work,valid,marginal⟩ := draw_accepted A w tape (by omega) fit accepted
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  simp only [MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, Option.getD_some] at parser
  refine ⟨mask,written,(draw A w tape).2,?_,?_,valid,marginal⟩
  · simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some]
    rw [← Prod.eta (draw A w tape), out]
  · change (MeasuredRescaleWire.unpackPaid source).2 + (draw A w tape).2 + written ≤ _
    rw [Nat.add_assoc]
    exact Nat.add_le_add parser work

theorem drawSource_refused {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits)
    (refused : (CertifiedResidualHopGuard.tryMaskWithWork A w).1 = none) :
    (drawSource source tape).1 = some ⟨n, (none, (CertifiedResidualHopGuard.tryMaskWithWork A w).2)⟩ := by
  simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, draw, emit, refused]

theorem drawSource_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none) (tape : Bits) :
    (drawSource source tape).1 = none ∧
      (drawSource source tape).2 ≤ MeasuredRescaleWire.unpackBudget 0 source.length := by
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  simp only [MeasuredRescaleWire.unpackPaid_value, invalid, Option.map_none, Option.getD_none] at parser
  exact ⟨by simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, invalid, Option.map_none], parser⟩

/-- A polynomial for the recorded parser, paid scan, hop guard and output fees. -/
noncomputable def sourcePolynomial : Polynomial ℕ :=
  CertifiedPaidCorridorWire.sourceShortcutPolynomial +
    Polynomial.X * (Polynomial.X + Polynomial.X * Polynomial.X * (3 * Polynomial.X + 2) +
      Polynomial.X * (2 * Polynomial.X + 3) + 4) + 5

theorem source_budget_le {n length : ℕ} (dimension : n ≤ length) :
    MeasuredRescaleWire.unpackBudget n length + budget n (length+1) ≤ sourcePolynomial.eval length := by
  have hopBound : n * CertifiedResidualHopGuard.targetBudget n ≤
      length * CertifiedResidualHopGuard.targetBudget length := by
    unfold CertifiedResidualHopGuard.targetBudget
    gcongr
  simp only [sourcePolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
    CertifiedPaidCorridorWire.sourceShortcutPolynomial_eval]
  calc
    MeasuredRescaleWire.unpackBudget n length + budget n (length+1) =
      CertifiedPaidCorridorWire.shortcutBudget n length (length+1) + n * CertifiedResidualHopGuard.targetBudget n + 5 := by
      unfold budget CertifiedResidualHopGuard.budget CertifiedPaidCorridorWire.shortcutBudget
      ring
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add
      (CertifiedPaidCorridorWire.shortcutBudget_mono dimension length (length+1)) hopBound) 5

/-- The source polynomial applies to acceptance, structural refusal and a malformed frame. -/
theorem drawSource_total_polynomial (source tape : Bits) :
    ResidualClusterSourcePolynomial.recordedTotal (drawSource source tape) ≤ sourcePolynomial.eval source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    obtain ⟨stopped, parsed⟩ := drawSource_invalid decoded tape
    simp only [ResidualClusterSourcePolynomial.recordedTotal, stopped, Option.map_none, Option.getD_none,
      Nat.add_zero]
    exact parsed.trans ((Nat.le_add_right _ _).trans (source_budget_le (Nat.zero_le _)))
  | some data =>
    obtain ⟨n,A,w⟩ := data
    have dimension := (MeasuredRescaleWire.unpack_fields decoded).1
    cases selected : (CertifiedResidualHopGuard.tryMaskWithWork A w).1 with
    | none =>
      have output := drawSource_refused decoded tape selected
      have parsed := MeasuredRescaleWire.unpackPaid_paid source
      simp only [MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, Option.getD_some] at parsed
      have fit (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (source.length+1) :=
        BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 s t) (Nat.le_succ _)
      have preparation := CertifiedResidualHopGuard.tryMaskWithWork_paid A w (by omega) fit
      have prepBound : (CertifiedResidualHopGuard.tryMaskWithWork A w).2 ≤ budget n (source.length+1) :=
        preparation.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      simp only [ResidualClusterSourcePolynomial.recordedTotal, output, Option.map_some, Option.getD_some,
        Option.map_none, Option.getD_none, Nat.add_zero]
      exact (Nat.add_le_add parsed prepBound).trans (source_budget_le dimension)
    | some paid =>
      obtain ⟨_, _, _, output, work, _, _⟩ := drawSource_accepted decoded tape selected
      simp only [ResidualClusterSourcePolynomial.recordedTotal, output, Option.map_some, Option.getD_some]
      rw [← Nat.add_assoc]
      exact work.trans (source_budget_le dimension)

end DirectedFlowCutGap.CertifiedResidualHopWire
