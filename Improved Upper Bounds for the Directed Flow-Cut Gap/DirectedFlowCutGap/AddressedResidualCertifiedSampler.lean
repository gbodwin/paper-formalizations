import DirectedFlowCutGap.AddressedResidualHopWire
import DirectedFlowCutGap.AddressedResidualHopSourcePolynomial
import DirectedFlowCutGap.ResidualClusterCertifiedSampler

/-! Compose the addressed deterministic shortcut with the certified sampler
on the original graph and unchanged tape. -/
namespace DirectedFlowCutGap.AddressedResidualCertifiedSampler

open scoped NNReal ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open StoredCorridorMaskBitDraw (Output observe)
open StoredCorridorCutMask (Mask toCut)
open ExactFlowCutGap (efg)

abbrev Outcome := ResidualClusterCertifiedSampler.Outcome

/-- The separate first-stage fee records the addressed check and its mask preparation. -/
def draw {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) (tape : Bits) : Outcome × ℕ :=
  let addressed := AddressedResidualHopWire.draw A w tape
  let chosen := match addressed.1 with
    | some output => (⟨some output, 0, 0, 0⟩ : Outcome)
    | none => ResidualClusterCertifiedSampler.draw A w k slots trials tape
  (chosen, addressed.2)

theorem draw_refused {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) (tape : Bits)
    (refused : (AddressedPaidResidualHop.prepare A w).1 = none) :
    draw A w k slots trials tape =
      (ResidualClusterCertifiedSampler.draw A w k slots trials tape, (AddressedPaidResidualHop.prepare A w).2) := by
  simp only [draw, AddressedResidualHopWire.draw, CertifiedResidualHopWire.emit, refused]

def drawSource (k slots trials : ℕ) (source tape : Bits) : Option (Σ _ : ℕ, Outcome × ℕ) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n,A,w⟩ => ⟨n,draw A w k slots trials tape⟩), parsed.2)

/-- The fair tape length is chosen before the program reads any random bits. -/
def sampleBits {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) : ℕ :=
  if (AddressedPaidResidualHop.prepare A w).1.isSome then 0
  else ResidualClusterCertifiedSampler.sampleBits A w k slots trials

noncomputable def failureProbability {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) : ℝ≥0∞ :=
  if (AddressedPaidResidualHop.prepare A w).1.isSome then 0
  else ResidualClusterCertifiedSampler.failureProbability A w k slots trials

def observeSource (n : ℕ) (frame : Option (Σ _ : ℕ, Outcome × ℕ)) : Option (Finset (Edge n)) :=
  ResidualClusterCertifiedSampler.observeSource n (frame.map fun ⟨dim, data⟩ => ⟨dim, data.1⟩)

noncomputable def sourceLaw (n k slots trials bits : ℕ) (source : Bits) : PMF (Option (Finset (Edge n))) :=
  (EncodedSolverBits.fairTape bits).map fun tape => observeSource n (drawSource k slots trials source tape).1

private theorem drawSource_decoded {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (k slots trials : ℕ) (tape : Bits) :
    (drawSource k slots trials source tape).1 = some ⟨n,draw A w k slots trials tape⟩ := by
  simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some]

private theorem fit_fields {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (s t : Fin n) :
    BinaryRational.StoredBounded w[s.val][t.val] (source.length+1) :=
  BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 s t) (Nat.le_succ _)

private theorem chosen_observation {n : ℕ} (mask : Mask n) (fee : ℕ) (tape : Bits) :
    (observe n ⟨some mask.toList, 0, fee, (tape,0)⟩).1.1 = some (toCut mask) := by
  obtain ⟨paid,_,written⟩ := MeasuredCorridorMaskOutput.write_spec mask
  have decoded := MeasuredCorridorMaskOutput.read_write mask _ _ written
  simp only [observe, Option.bind_some, decoded, Option.map_some]

theorem drawSource_valid {source tape : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (k slots trials : ℕ)
    {result : Outcome} {fee : ℕ} (returned : (drawSource k slots trials source tape).1 = some ⟨n,(result,fee)⟩)
    {output : Output} (emitted : result.output = some output)
    {cut : Finset (Edge n)} (observed : (observe n output).1.1 = some cut) : Good A w cut := by
  have actual := (drawSource_decoded decoded k slots trials tape).symm.trans returned
  have data : (draw A w k slots trials tape).1 = result := by
    let select : Option (Σ _ : ℕ, Outcome × ℕ) → Option Outcome := fun frame =>
      frame.map (fun entry => entry.2.1)
    exact Option.some.inj (congrArg select actual)
  cases selected : (AddressedPaidResidualHop.prepare A w).1 with
  | none =>
    rw [draw_refused A w k slots trials tape selected] at data
    change ResidualClusterCertifiedSampler.draw A w k slots trials tape = result at data
    have prior : (ResidualClusterCertifiedSampler.drawSource k slots trials source tape).1 = some ⟨n,result⟩ := by
      simp only [ResidualClusterCertifiedSampler.drawSource, MeasuredRescaleWire.unpackPaid_value, decoded,
        Option.map_some, data]
    exact ResidualClusterCertifiedSampler.drawSource_valid decoded k slots trials prior emitted observed
  | some paid =>
    obtain ⟨mask, written, addressed, _, valid, _⟩ :=
      AddressedResidualHopWire.draw_accepted A w tape (by omega) (fit_fields decoded) selected
    simp only [draw, addressed] at data
    rw [← data] at emitted
    cases emitted
    rw [chosen_observation] at observed
    cases observed
    exact valid

theorem drawSource_law {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (k slots trials : ℕ) :
    let distribution := sourceLaw n k slots trials (sampleBits A w k slots trials) source
    distribution none = failureProbability A w k slots trials ∧
      ∀ e, FiniteAmplification.probability distribution (fun o => ∃ X ∈ o, e ∈ X) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  classical
  cases selected : (AddressedPaidResidualHop.prepare A w).1 with
  | none =>
    have point (tape : Bits) : observeSource n (drawSource k slots trials source tape).1 =
        ResidualClusterCertifiedSampler.observeSource n
          (ResidualClusterCertifiedSampler.drawSource k slots trials source tape).1 := by
      rw [drawSource_decoded decoded, draw_refused A w k slots trials tape selected]
      simp only [observeSource, ResidualClusterCertifiedSampler.drawSource, MeasuredRescaleWire.unpackPaid_value,
        decoded, Option.map_some]
    have agreed : sourceLaw n k slots trials (sampleBits A w k slots trials) source =
        ResidualClusterCertifiedSampler.sourceLaw n k slots trials
          (ResidualClusterCertifiedSampler.sampleBits A w k slots trials) source := by
      simp only [sourceLaw, sampleBits, selected, Option.isSome_none, Bool.false_eq_true, ite_false, point,
        ResidualClusterCertifiedSampler.sourceLaw]
    simpa only [agreed, failureProbability, selected, Option.isSome_none, Bool.false_eq_true, ite_false] using
      ResidualClusterCertifiedSampler.drawSource_law decoded k slots trials
  | some paid =>
    obtain ⟨mask, fee, output, _, _, marginal⟩ :=
      AddressedResidualHopWire.draw_accepted A w [] (by omega) (fit_fields decoded) selected
    have point : observeSource n (drawSource k slots trials source []).1 = some (toCut mask) := by
      rw [drawSource_decoded decoded]
      simp only [draw, output, observeSource, Option.map_some, ResidualClusterCertifiedSampler.observeSource,
        Option.bind_some, ite_true]
      exact chosen_observation mask fee []
    have pure : sourceLaw n k slots trials (sampleBits A w k slots trials) source = PMF.pure (some (toCut mask)) := by
      simp only [sourceLaw, sampleBits, selected, Option.isSome_some, ite_true,
        EncodedSolverBits.fairTape, PMF.pure_map, point]
    simp only [pure]
    refine ⟨by simp [failureProbability, selected, PMF.pure_apply], fun e => ?_⟩
    have atom : FiniteAmplification.probability (PMF.pure (some (toCut mask)))
        (fun o => ∃ X ∈ o, e ∈ X) = if e ∈ toCut mask then 1 else 0 := by
      rw [FiniteAmplification.probability_eq_sum, Finset.sum_eq_single (some (toCut mask))]
      · simp
      · intro other _ different
        simp [PMF.pure_apply, different]
      · simp
    rw [atom]
    by_cases member : e ∈ toCut mask
    · rw [ite_eq_left member]
      refine (marginal e member).trans ?_
      gcongr
      norm_num
    · rw [ite_eq_right member]
      positivity

theorem drawSource_tape {source tape : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (k slots trials : ℕ)
    (enough : sampleBits A w k slots trials ≤ tape.length) :
    ∃ result fee output used, (drawSource k slots trials source tape).1 = some ⟨n,(result,fee)⟩ ∧
      result.output = some output ∧ output.remaining = (tape.drop used, used) ∧
      used ≤ sampleBits A w k slots trials := by
  rw [drawSource_decoded decoded]
  cases selected : (AddressedPaidResidualHop.prepare A w).1 with
  | none =>
    have oldEnough : ResidualClusterCertifiedSampler.sampleBits A w k slots trials ≤ tape.length := by
      simpa only [sampleBits, selected, Option.isSome_none, Bool.false_eq_true, ite_false] using enough
    obtain ⟨result, output, used, prev, returned, suffix, charged⟩ :=
      ResidualClusterCertifiedSampler.drawSource_tape decoded k slots trials oldEnough
    have prior : (ResidualClusterCertifiedSampler.drawSource k slots trials source tape).1 =
        some ⟨n,ResidualClusterCertifiedSampler.draw A w k slots trials tape⟩ := by
      simp only [ResidualClusterCertifiedSampler.drawSource, MeasuredRescaleWire.unpackPaid_value, decoded,
        Option.map_some]
    have same := congrArg (fun frame : Option (Σ _ : ℕ, Outcome) => frame.map Sigma.snd) (prior.symm.trans prev)
    have resultValue : ResidualClusterCertifiedSampler.draw A w k slots trials tape = result :=
      Option.some.inj same
    rw [draw_refused A w k slots trials tape selected, resultValue]
    refine ⟨result,_,output,used,rfl,returned,suffix,?_⟩
    simpa only [sampleBits, selected, Option.isSome_none, Bool.false_eq_true, ite_false] using charged
  | some paid =>
    obtain ⟨mask, written, out, _, _, _⟩ :=
      AddressedResidualHopWire.draw_accepted A w tape (by omega) (fit_fields decoded) selected
    let output : Output := ⟨some mask.toList,0,written,(tape,0)⟩
    refine ⟨⟨some output,0,0,0⟩,(AddressedResidualHopWire.draw A w tape).2,output,0,?_,rfl,
      by simp [output],Nat.zero_le _⟩
    simp only [draw, out, output]

theorem drawSource_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none)
    (k slots trials : ℕ) (tape : Bits) :
    (drawSource k slots trials source tape).1 = none ∧
      (drawSource k slots trials source tape).2 ≤ MeasuredRescaleWire.unpackBudget 0 source.length := by
  have paid := MeasuredRescaleWire.unpackPaid_paid source
  simp only [MeasuredRescaleWire.unpackPaid_value, invalid, Option.map_none, Option.getD_none] at paid
  exact ⟨by simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, invalid, Option.map_none], paid⟩

/-- Record each reached fee once, including the addressed preparation before any fallback. -/
def recordedTotal (result : Option (Σ _ : ℕ, Outcome × ℕ) × ℕ) : ℕ :=
  result.2 + (result.1.map fun frame =>
    let outcome := frame.2.1
    frame.2.2 + outcome.residualWork + outcome.samplerWork + outcome.certificateWork +
      (outcome.output.map Output.writeUnits).getD 0).getD 0

/-- The extra recorded addressed work is polynomial in the literal source length.
     The original sampler retains its own recorded budget. -/
theorem recorded_bounded (k slots trials : ℕ) (source tape : Bits) :
    recordedTotal (drawSource k slots trials source tape) ≤
      AddressedResidualHopSourcePolynomial.sourcePolynomial.eval source.length +
        ResidualClusterCertifiedSampler.recordedTotal
          (ResidualClusterCertifiedSampler.drawSource k slots trials source tape) := by
  calc
    recordedTotal (drawSource k slots trials source tape) ≤
        ResidualClusterSourcePolynomial.recordedTotal (AddressedResidualHopWire.drawSource source tape) +
          ResidualClusterCertifiedSampler.recordedTotal
            (ResidualClusterCertifiedSampler.drawSource k slots trials source tape) := by
      unfold recordedTotal ResidualClusterSourcePolynomial.recordedTotal ResidualClusterCertifiedSampler.recordedTotal
        drawSource AddressedResidualHopWire.drawSource ResidualClusterCertifiedSampler.drawSource
      cases parsed : (MeasuredRescaleWire.unpackPaid source).1 with
      | none =>
        simp only [parsed, Option.map_none, Option.getD_none, Nat.add_zero]
        exact Nat.le_add_right _ _
      | some frame =>
        obtain ⟨n,A,w⟩ := frame
        simp only [parsed, Option.map_some, Option.getD_some]
        unfold draw
        cases reached : (AddressedResidualHopWire.draw A w tape).1 <;> simp only [reached,
          Option.map_none, Option.getD_none, Option.map_some, Option.getD_some] <;> omega
    _ ≤ _ := Nat.add_le_add_right (AddressedResidualHopSourcePolynomial.drawSource_total_polynomial source tape) _

end DirectedFlowCutGap.AddressedResidualCertifiedSampler
