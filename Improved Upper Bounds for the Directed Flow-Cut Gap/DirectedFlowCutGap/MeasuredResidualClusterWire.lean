import DirectedFlowCutGap.MeasuredResidualClusterCertificate
import DirectedFlowCutGap.CertifiedPaidCorridorWire

/-! Produce the paid singleton's original-order bits after automatic
residual classification, recording the reached preparation and check. -/
namespace DirectedFlowCutGap.MeasuredResidualClusterWire

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask toCut)
open StoredCorridorMaskBitDraw (Output)
open ExactFlowCutGap (efg)

def prepare {n : ℕ} (A : Adjacency n) (w : Weights n) : (Adjacency n × Bool) × ℕ :=
  let classified := MeasuredCertifiedPaidFactor.prepare A w
  let factor := classified.1.1
  let scan := RationalFactorTunedResidual.paidMaskWork A w factor
  let paid := scan.1.1
  let residual := MeasuredResidualClusterPreparation.residualWork A paid
  let groups := AutomaticWeakLabels.derive residual.1
  let certificate := MeasuredResidualClusterCertificate.checkRetained residual.1 groups.1 (8*factor)
  ((paid, decide (0 < factor) && certificate.1),
    classified.2 + scan.2 + residual.2 + groups.2 + certificate.2 + 3)

def prepareBudget (n width limit : ℕ) : ℕ :=
  MeasuredCertifiedPaidFactor.budget n width + RationalFactorTunedResidual.paidMaskWorkBudget n width +
    MeasuredResidualClusterPreparation.residualBudget n + AutomaticWeakLabels.budget n +
    MeasuredResidualClusterCertificate.budget n limit + 3

theorem prepare_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (prepare A w).2 ≤ prepareBudget n width
      (8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) := by
  let factor := (MeasuredCertifiedPaidFactor.prepare A w).1.1
  let paid := (RationalFactorTunedResidual.paidMaskWork A w factor).1.1
  let residual := (MeasuredResidualClusterPreparation.residualWork A paid).1
  have exactFactor : factor = RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w) := by
    simp only [factor, MeasuredCertifiedPaidFactor.prepare_value]
  have factorFits : factor ≤ n := by
    rw [exactFactor]
    exact (RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)).trans
      ((ExactFlowCutGap.efg_le_path_length n (originalTotal A w : ℝ≥0)).trans (Nat.sub_le n 1))
  have classified := MeasuredCertifiedPaidFactor.prepare_paid A w positive fits
  have scan := (RationalFactorTunedResidual.paidMaskWork_spec A w factorFits fits).2.2
  have layout := MeasuredResidualClusterPreparation.residualWork_paid A paid
  have grouping := AutomaticWeakLabels.derive_paid residual
  have certificate := MeasuredResidualClusterCertificate.checkRetained_paid residual
    (AutomaticWeakLabels.derive residual).1 (8*factor)
  rw [← exactFactor]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add classified scan) layout) grouping) certificate) 3

private def visible {n : ℕ} (prepared : (Adjacency n × Bool) × ℕ) : Option (Finset (Edge n)) :=
  if prepared.1.2 then some (MeasuredCommonArcs.maskSupport prepared.1.1) else none

theorem prepare_refines {n : ℕ} (A : Adjacency n) (w : Weights n) :
    visible (prepare A w) = AutomaticCertifiedResidualCluster.tryCut A w := by
  simp only [visible, prepare, MeasuredResidualClusterPreparation.residualWork_value,
    MeasuredResidualClusterCertificate.checkRetained_refines, AutomaticCertifiedResidualCluster.tryCut,
    AutomaticCertifiedResidualCluster.grouping, Bool.and_eq_true, decide_eq_true_eq]
  rfl

private def flatten {n : ℕ} (paid : Adjacency n) : Mask n × ℕ :=
  EncodedRoundingInput.tabulate fun j =>
    let e := (finProdFinEquiv : Edge n ≃ Fin (n*n)).symm j
    let row := EncodedArrayStorage.readCallback paid e.1
    let cell := EncodedArrayStorage.readCallback row.1 e.2
    (cell.1, row.2 + cell.2)

private theorem flatten_value {n : ℕ} (paid : Adjacency n) :
    toCut (flatten paid).1 = MeasuredCommonArcs.maskSupport paid := by
  ext e
  simp only [StoredCorridorCutMask.mem_toCut, MeasuredCommonArcs.mem_maskSupport,
    StoredCorridorCutMask.read, EncodedArrayStorage.readCallback, flatten, EncodedRoundingInput.tabulate_get]
  let peek (e : Edge n) := (paid.get e.1).get e.2
  change peek ((finProdFinEquiv : Edge n ≃ Fin (n*n)).symm (finProdFinEquiv e)) = true ↔ peek e = true
  rw [Equiv.symm_apply_apply]

private theorem flatten_paid {n : ℕ} (paid : Adjacency n) :
    (flatten paid).2 ≤ n*n*14 + EncodedRoundingInput.arrayBound (n*n) :=
  EncodedRoundingInput.tabulate_bound _ 14 (fun _ => le_rfl)

def draw {n : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits) : Option Output × ℕ :=
  let reached := prepare A w
  if reached.1.2 then
    let flat := flatten reached.1.1
    let wrote := (MeasuredCorridorMaskOutput.write flat.1).map fun (bits,fee) =>
      ⟨some bits, 0, fee, (tape, 0)⟩
    (wrote, reached.2 + flat.2)
  else (none, reached.2)

def budget (n width limit : ℕ) : ℕ :=
  prepareBudget n width limit + (n*n*14 + EncodedRoundingInput.arrayBound (n*n)) +
    MeasuredCorridorMaskOutput.budget n

theorem draw_refused {n : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits)
    (refused : (prepare A w).1.2 = false) : draw A w tape = (none, (prepare A w).2) := by
  simp only [draw, refused, Bool.false_eq_true, ite_false]

theorem draw_accepted {n width : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits)
    (accepted : (prepare A w).1.2 = true) (positive : 1 ≤ width)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    ∃ mask : Mask n, ∃ written,
      (draw A w tape).1 = some ⟨some mask.toList, 0, written, (tape, 0)⟩ ∧
      (draw A w tape).2 + written ≤ budget n width
        (8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) ∧
      Good A w (toCut mask) ∧ ∀ e ∈ toCut mask, (1 : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let paid := (prepare A w).1.1
  let mask := (flatten paid).1
  have reference : AutomaticCertifiedResidualCluster.tryCut A w =
      some (MeasuredCommonArcs.maskSupport paid) := by
    rw [← prepare_refines A w]
    simp only [visible, accepted, ite_true, paid]
  obtain ⟨valid, marginal⟩ := AutomaticCertifiedResidualCluster.tryCut_sound A w reference
  obtain ⟨written, within, wrote⟩ := MeasuredCorridorMaskOutput.write_spec mask
  refine ⟨mask, written, ?_, ?_, ?_⟩
  · simp only [draw, accepted, ite_true]
    change (MeasuredCorridorMaskOutput.write mask).map _ = _
    simp only [wrote, Option.map_some]
  · simp only [draw, accepted, ite_true]
    exact Nat.add_le_add (Nat.add_le_add (prepare_paid A w positive fits) (flatten_paid paid)) within
  · rw [show toCut mask = _ from flatten_value paid]
    exact ⟨valid,marginal⟩

def drawSource (source tape : Bits) : Option (Σ _ : ℕ, Option Output × ℕ) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n,A,w⟩ => ⟨n,draw A w tape⟩), parsed.2)

theorem drawSource_accepted {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits)
    (accepted : (prepare A w).1.2 = true) :
    ∃ mask : Mask n, ∃ written prep,
      (drawSource source tape).1 = some ⟨n, (some ⟨some mask.toList, 0, written, (tape, 0)⟩, prep)⟩ ∧
      (drawSource source tape).2 + prep + written ≤ MeasuredRescaleWire.unpackBudget n source.length +
        budget n (source.length+1) (8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) ∧
      Good A w (toCut mask) ∧ ∀ e ∈ toCut mask, (1 : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have fit (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 s t) (Nat.le_succ _)
  obtain ⟨mask,written,out,work,valid,marginal⟩ := draw_accepted A w tape accepted (by omega) fit
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  simp only [MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, Option.getD_some] at parser
  refine ⟨mask,written,(draw A w tape).2,?_,?_,valid,marginal⟩
  · simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some]
    rw [← Prod.eta (draw A w tape), out]
  · change (MeasuredRescaleWire.unpackPaid source).2 + (draw A w tape).2 + written ≤ _
    rw [Nat.add_assoc]
    exact Nat.add_le_add parser work

end DirectedFlowCutGap.MeasuredResidualClusterWire
