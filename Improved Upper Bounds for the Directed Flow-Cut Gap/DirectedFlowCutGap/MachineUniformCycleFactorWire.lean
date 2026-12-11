import DirectedFlowCutGap.MachineUniformCycleFactor
import DirectedFlowCutGap.MeasuredRescaleWire

/-! The checked literal cycle route invokes the addressed scalar evaluator
after host parsing and graph recognition. Its charge starts at that boundary. -/
namespace DirectedFlowCutGap.MachineUniformCycleFactorWire

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open UniformRationalCycleFactor (certificate)

def evaluate (source : Bits) : Option (ℕ × ℕ) :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ =>
    (certificate n A w).map fun fraction =>
      MachineUniformCycleFactor.evaluate n.bits fraction.num fraction.den

theorem evaluate_sound {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n} {result : ℕ × ℕ}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (found : evaluate source = some result) :
    result.1 = RationalInstanceEdgeFactor.least A w ∧ result.2 ≤ 10^14*(source.length+2)^6 := by
  unfold evaluate at found
  rw [parsed,Option.bind_some] at found
  cases certified : certificate n A w with
  | none => simp [certified] at found
  | some fraction =>
    simp only [certified,Option.map_some,Option.some.injEq] at found
    subst result
    have bounds := MeasuredRescaleWire.unpack_fields parsed
    obtain ⟨numFit,denFit⟩ := UniformRationalCycleFactor.certificate_width certified (fun s t => bounds.2 s t)
    have indexFit : n.bits.length ≤ source.length := by
      rw [Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans bounds.1
    obtain ⟨value,paid⟩ := MachineUniformCycleFactor.evaluate_spec indexFit numFit denFit
    rw [BinaryArithmetic.value_bits] at value
    exact ⟨value.trans (UniformRationalCycleFactor.certificate_sound A w certified),
      paid.trans (MachineUniformCycleFactor.budget_polynomial source.length)⟩

theorem evaluate_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    evaluate source = none := by simp [evaluate,invalid]

end DirectedFlowCutGap.MachineUniformCycleFactorWire
