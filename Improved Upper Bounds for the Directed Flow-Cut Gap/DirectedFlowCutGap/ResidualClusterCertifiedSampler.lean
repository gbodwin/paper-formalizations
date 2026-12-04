import DirectedFlowCutGap.ResidualClusterSourcePolynomial
import DirectedFlowCutGap.CertifiedCorridorBitOutput

/-! Run the deterministic residual singleton first, and retain the verified
original-weight sampler when the structural test refuses. -/
namespace DirectedFlowCutGap.ResidualClusterCertifiedSampler

open scoped NNReal ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open StoredCorridorMaskBitDraw (Output observe)
open StoredCorridorCutMask (Mask toCut)
open ExactFlowCutGap (efg)

structure Outcome where
  output : Option Output
  residualWork : ℕ
  samplerWork : ℕ
  certificateWork : ℕ

def draw {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) (tape : Bits) : Outcome :=
  let shortcut := MeasuredResidualClusterWire.draw A w tape
  match shortcut.1 with
  | some output => ⟨some output, shortcut.2, 0, 0⟩
  | none =>
    let general := CertifiedCorridorBitOutput.drawOnGraph A w k slots trials tape
    ⟨general.1.1, shortcut.2, general.1.2, general.2⟩

theorem draw_fallback {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) (tape : Bits)
    (refused : (MeasuredResidualClusterWire.prepare A w).1.2 = false) :
    let fallback := CertifiedCorridorBitOutput.drawOnGraph A w k slots trials tape
    draw A w k slots trials tape =
      ⟨fallback.1.1, (MeasuredResidualClusterWire.prepare A w).2, fallback.1.2, fallback.2⟩ := by
  simp only [draw, MeasuredResidualClusterWire.draw_refused A w tape refused]

theorem draw_shortcut {n width : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) (tape : Bits)
    (accepted : (MeasuredResidualClusterWire.prepare A w).1.2 = true) (positive : 1 ≤ width)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    ∃ cut : Finset (Edge n), ∃ output : Output,
      draw A w k slots trials tape = ⟨some output, (MeasuredResidualClusterWire.draw A w tape).2, 0, 0⟩ ∧
      (observe n output).1.1 = some cut ∧ output.remaining = (tape,0) ∧ Good A w cut ∧
      ∀ e ∈ cut, (1 : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  obtain ⟨mask, written, returned, _, valid, marginal⟩ :=
    MeasuredResidualClusterWire.draw_accepted A w tape accepted positive fits
  let output : Output := ⟨some mask.toList, 0, written, (tape,0)⟩
  obtain ⟨fee, _, wrote⟩ := MeasuredCorridorMaskOutput.write_spec mask
  have decoded := MeasuredCorridorMaskOutput.read_write mask _ _ wrote
  refine ⟨toCut mask, output, ?_, ?_, rfl, valid, marginal⟩
  · simp only [draw, returned, output]
  · simp only [observe, output, Option.bind_some, decoded, Option.map_some]

theorem draw_valid {n width : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) (tape : Bits)
    (positive : 1 ≤ width) (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width)
    {output : Output} (emitted : (draw A w k slots trials tape).output = some output)
    {cut : Finset (Edge n)} (decoded : (observe n output).1.1 = some cut) : Good A w cut := by
  cases accepted : (MeasuredResidualClusterWire.prepare A w).1.2 with
  | false =>
    rw [draw_fallback A w k slots trials tape accepted] at emitted
    exact CertifiedCorridorBitOutput.draw_valid A w k slots trials tape emitted decoded
  | true =>
    obtain ⟨cut', output', selection, observed, _, valid, _⟩ :=
      draw_shortcut A w k slots trials tape accepted positive fits
    rw [selection] at emitted
    cases emitted
    rw [observed] at decoded
    cases decoded
    exact valid

def drawSource (k slots trials : ℕ) (source tape : Bits) : Option (Σ _ : ℕ, Outcome) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n,A,w⟩ => ⟨n,draw A w k slots trials tape⟩), parsed.2)

theorem drawSource_valid {source tape : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (k slots trials : ℕ)
    {outcome : Outcome} (returned : (drawSource k slots trials source tape).1 = some ⟨n,outcome⟩)
    {output : Output} (emitted : outcome.output = some output)
    {cut : Finset (Edge n)} (observed : (observe n output).1.1 = some cut) : Good A w cut := by
  have typed : (drawSource k slots trials source tape).1 = some ⟨n,draw A w k slots trials tape⟩ := by
    simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some]
  have same := congrArg (fun result : Option (Σ _ : ℕ, Outcome) => result.map Sigma.snd) (typed.symm.trans returned)
  have equal : draw A w k slots trials tape = outcome := by
    simpa only [Option.map_some, Option.some.injEq] using same
  rw [← equal] at emitted
  have fit (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 s t) (Nat.le_succ _)
  exact draw_valid A w k slots trials tape (by omega) fit emitted observed

/-- Only the fallback uses the fair tape. The structural guard depends
on the decoded graph before any random bit is read. -/
def sampleBits {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) : ℕ :=
  if (MeasuredResidualClusterWire.prepare A w).1.2 then 0
  else trials * FairBitWords.width (CertifiedCorridorBitOutput.family A w k slots).length

private def observedCut {n : ℕ} (output : Option Output) : Option (Finset (Edge n)) :=
  (output.map (fun row => (observe n row).1.1)).join

noncomputable def law {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) :
    PMF (Option (Finset (Edge n))) :=
  (EncodedSolverBits.fairTape (sampleBits A w k slots trials)).map
    (fun tape => observedCut (draw A w k slots trials tape).output)

noncomputable def failureProbability {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) : ℝ≥0∞ :=
  if (MeasuredResidualClusterWire.prepare A w).1.2 then 0
  else BoundedBitRejection.law (CertifiedCorridorBitOutput.family A w k slots).length trials none

theorem draw_law {n width : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ)
    (positive : 1 ≤ width) (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    law A w k slots trials none = failureProbability A w k slots trials ∧
      ∀ e, FiniteAmplification.probability (law A w k slots trials) (fun o => ∃ X ∈ o, e ∈ X) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  classical
  cases accepted : (MeasuredResidualClusterWire.prepare A w).1.2 with
  | false =>
    simpa only [law, sampleBits, failureProbability, accepted, Bool.false_eq_true, ite_false,
      draw_fallback A w k slots trials _ accepted, observedCut, Option.map_map, Function.comp_def] using
        CertifiedCorridorBitOutput.draw_law A w k slots trials
  | true =>
    obtain ⟨cut, output, selected, decoded, _, _, marginal⟩ :=
      draw_shortcut A w k slots trials [] accepted positive fits
    have pure : law A w k slots trials = PMF.pure (some cut) := by
      simp only [law, sampleBits, accepted, ite_true, EncodedSolverBits.fairTape, PMF.pure_map,
        selected, observedCut, Option.map_some, decoded, Option.join_some]
    rw [pure]
    refine ⟨by simp [failureProbability, accepted, PMF.pure_apply], fun e => ?_⟩
    have atom : FiniteAmplification.probability (PMF.pure (some cut)) (fun o => ∃ X ∈ o, e ∈ X) =
        if e ∈ cut then 1 else 0 := by
      rw [FiniteAmplification.probability_eq_sum, Finset.sum_eq_single (some cut)]
      · simp
      · intro other _ different
        simp [PMF.pure_apply, different]
      · simp
    rw [atom]
    by_cases member : e ∈ cut
    · rw [ite_eq_left member]
      refine (marginal e member).trans ?_
      gcongr
      norm_num
    · rw [ite_eq_right member]
      positivity

theorem drawSource_tape {source tape : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (k slots trials : ℕ)
    (enough : sampleBits A w k slots trials ≤ tape.length) :
    ∃ result output used, (drawSource k slots trials source tape).1 = some ⟨n,result⟩ ∧
      result.output = some output ∧ output.remaining = (tape.drop used, used) ∧
      used ≤ sampleBits A w k slots trials := by
  have observed : (drawSource k slots trials source tape).1 =
      some ⟨n,draw A w k slots trials tape⟩ := by
    simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some]
  cases accepted : (MeasuredResidualClusterWire.prepare A w).1.2 with
  | false =>
    have available : trials * FairBitWords.width (CertifiedCorridorBitOutput.family A w k slots).length ≤ tape.length := by
      simpa only [sampleBits, accepted, Bool.false_eq_true, ite_false] using enough
    obtain ⟨output,sampler,certificate,used,outputSource,suffix,count⟩ :=
      CertifiedCorridorBitOutput.drawOnSource_used decoded k slots trials tape available
    rw [CertifiedCorridorBitOutput.drawOnSource_decoded decoded] at outputSource
    have same : CertifiedCorridorBitOutput.drawOnGraph A w k slots trials tape =
        ((some output, sampler),certificate) := by simpa using outputSource
    refine ⟨draw A w k slots trials tape,output,used,observed,?_,suffix,?_⟩
    · simp only [draw_fallback A w k slots trials tape accepted, same]
    · simpa only [sampleBits, accepted, Bool.false_eq_true, ite_false] using count
  | true =>
    have fits (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (source.length+1) :=
      BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 s t) (Nat.le_succ _)
    obtain ⟨_,output,selected,_,suffix,_,_⟩ :=
      draw_shortcut A w k slots trials tape accepted (by omega) fits
    refine ⟨draw A w k slots trials tape,output,0,observed,?_,?_,Nat.zero_le _⟩
    · rw [selected]
    · simpa only [List.drop_zero] using suffix

/-- The original-arc observation of the actual literal entry. -/
def observeSource (n : ℕ) (result : Option (Σ _ : ℕ, Outcome)) : Option (Finset (Edge n)) :=
  result.bind fun frame => if frame.1 = n then observedCut frame.2.output else none

noncomputable def sourceLaw (n k slots trials bits : ℕ) (source : Bits) : PMF (Option (Finset (Edge n))) :=
  (EncodedSolverBits.fairTape bits).map fun tape => observeSource n (drawSource k slots trials source tape).1

theorem drawSource_law {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (k slots trials : ℕ) :
    let distribution := sourceLaw n k slots trials (sampleBits A w k slots trials) source
    distribution none = failureProbability A w k slots trials ∧
      ∀ e, FiniteAmplification.probability distribution (fun o => ∃ X ∈ o, e ∈ X) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have fit (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 s t) (Nat.le_succ _)
  have equal (tape : Bits) : observeSource n (drawSource k slots trials source tape).1 =
      observedCut (draw A w k slots trials tape).output := by
    simp only [observeSource, drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some,
      Option.bind_some, ite_true]
  have same : sourceLaw n k slots trials (sampleBits A w k slots trials) source = law A w k slots trials := by
    simp only [sourceLaw, law, equal]
  simpa only [same] using draw_law A w k slots trials (by omega) fit

theorem drawSource_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none)
    (k slots trials : ℕ) (tape : Bits) :
    (drawSource k slots trials source tape).1 = none ∧
      (drawSource k slots trials source tape).2 ≤ MeasuredRescaleWire.unpackBudget 0 source.length := by
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  simp only [MeasuredRescaleWire.unpackPaid_value, invalid, Option.map_none, Option.getD_none] at parser
  exact ⟨by simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, invalid, Option.map_none], parser⟩

theorem drawSource_shortcut_polynomial {source tape : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (k slots trials : ℕ)
    (accepted : (MeasuredResidualClusterWire.prepare A w).1.2 = true) :
    ∃ mask : Mask n, ∃ written prep,
      (drawSource k slots trials source tape).1 =
        some ⟨n, (⟨some ⟨some mask.toList, 0, written, (tape,0)⟩, prep, 0, 0⟩ : Outcome)⟩ ∧
      (drawSource k slots trials source tape).2 + prep + written ≤
        ResidualClusterSourcePolynomial.sourcePolynomial.eval source.length ∧
      Good A w (toCut mask) ∧ ∀ e ∈ toCut mask, (1 : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  obtain ⟨mask,written,prep,out,fee,valid,marginal⟩ :=
    ResidualClusterSourcePolynomial.drawSource_polynomial decoded tape accepted
  have selected : MeasuredResidualClusterWire.draw A w tape =
      (some ⟨some mask.toList, 0, written, (tape,0)⟩, prep) := by
    simp only [MeasuredResidualClusterWire.drawSource, MeasuredRescaleWire.unpackPaid_value,
      decoded, Option.map_some] at out
    simpa using out
  refine ⟨mask,written,prep,?_,fee,valid,marginal⟩
  simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, draw, selected]

end DirectedFlowCutGap.ResidualClusterCertifiedSampler
