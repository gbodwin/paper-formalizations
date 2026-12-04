import DirectedFlowCutGap.AddressedResidualDefaultSampler

/-! Recover the exact sampled cut and its law from the emitted frame. -/
namespace DirectedFlowCutGap.AddressedResidualDefaultReadback

open scoped NNReal ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (toCut)
open RationalOriginalEdgeDefaultDraw (cutOutput)
open AddressedResidualDefaultSampler (BitFrame draw drawBits sampleBits sourceLaw)
open ExactFlowCutGap (efg)

def decode (n : ℕ) (result : Option (Σ _ : ℕ, Option BitFrame)) : Option (Finset (Edge n)) :=
  match result with
  | none => none
  | some ⟨m, frame⟩ =>
    if m = n then frame.bind fun output => (MeasuredCorridorMaskOutput.read n output.bits).map toCut
    else none

theorem decode_drawBits (n : ℕ) (source tape : Bits) :
    decode n (drawBits source tape) = cutOutput n (draw source tape) := by
  cases sampled : draw source tape with
  | none => simp only [drawBits, sampled, Option.map_none, decode, cutOutput]
  | some result =>
    obtain ⟨m, picked⟩ := result
    by_cases same : m = n
    · subst m
      cases picked with
      | none => simp [drawBits, sampled, decode, cutOutput]
      | some reached =>
        obtain ⟨⟨cut, defaulted⟩, remaining⟩ := reached
        let mask := StoredCorridorMaskBitDraw.encodeCut cut
        obtain ⟨fee, _, wrote⟩ := MeasuredCorridorMaskOutput.write_spec mask
        have written : MeasuredCorridorMaskOutput.write (StoredCorridorMaskBitDraw.encodeCut cut) =
            some (mask.toList, fee) := wrote
        have readback := MeasuredCorridorMaskOutput.read_write mask _ _ wrote
        simp [drawBits, sampled, decode, cutOutput, written, readback, mask,
          StoredCorridorMaskBitDraw.encodeCut_value]
    · simp [drawBits, sampled, decode, cutOutput, same]

noncomputable def literalLaw (n bits : ℕ) (source : Bits) : PMF (Option (Finset (Edge n))) :=
  (EncodedSolverBits.fairTape bits).map fun tape => decode n (drawBits source tape)

theorem literalLaw_eq (n bits : ℕ) (source : Bits) : literalLaw n bits source = sourceLaw n bits source := by
  simp only [literalLaw, sourceLaw, decode_drawBits]

theorem literal_cut_valid {source tape : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) {cut : Finset (Edge n)}
    (selected : decode n (drawBits source tape) = some cut) : Good A w cut := by
  rw [decode_drawBits] at selected
  exact AddressedResidualDefaultSampler.draw_valid decoded selected

theorem literalLaw_support_good {source : Bits} {n bits : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) {cut : Finset (Edge n)}
    (supported : some cut ∈ (literalLaw n bits source).support) : Good A w cut := by
  obtain ⟨_, _, selected⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  exact literal_cut_valid decoded selected

theorem literalLaw_valid {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    let law := literalLaw n (sampleBits A w) source
    law none = 0 ∧ ∀ e, FiniteAmplification.probability law
      (fun out => out.elim False (fun cut => e ∈ cut)) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  simp only [literalLaw_eq]
  exact ⟨AddressedResidualDefaultSampler.sourceLaw_no_failure decoded,
    AddressedResidualDefaultSampler.draw_law decoded⟩

end DirectedFlowCutGap.AddressedResidualDefaultReadback
