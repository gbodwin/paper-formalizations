import DirectedFlowCutGap.MeasuredUniformCycleFactor
import DirectedFlowCutGap.MeasuredRescaleWire

/-! The graph-only literal input selects the checked uniform-cycle scalar
calculation. Its returned charge covers scalar operations after parsing and
the shape and weight checks. -/
namespace DirectedFlowCutGap.UniformCycleFactorWire

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open UniformRationalCycleFactor (certificate)

def evaluate (source : Bits) : Option (ℕ × ℕ) :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ =>
    (certificate n A w).map fun fraction =>
      MeasuredUniformCycleFactor.evaluate n.bits fraction.num fraction.den

theorem evaluate_sound {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n} {result : ℕ × ℕ}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (found : evaluate source = some result) :
    result.1 = RationalInstanceEdgeFactor.least A w ∧ result.2 ≤ 4000*(source.length+2)^2 := by
  unfold evaluate at found
  rw [parsed,Option.bind_some] at found
  change (certificate n A w).map (fun f => MeasuredUniformCycleFactor.evaluate n.bits f.num f.den) = some result at found
  cases certified : certificate n A w with
  | none => simp [certified] at found
  | some f =>
    simp only [certified,Option.map_some,Option.some.injEq] at found
    subst result
    have bounds := MeasuredRescaleWire.unpack_fields parsed
    obtain ⟨numFit,denFit⟩ := UniformRationalCycleFactor.certificate_width certified (fun s t => bounds.2 s t)
    have indexFit : n.bits.length ≤ source.length := by
      rw [Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans bounds.1
    refine ⟨?_,MeasuredUniformCycleFactor.evaluate_paid indexFit numFit denFit⟩
    rw [MeasuredUniformCycleFactor.evaluate_value,BinaryArithmetic.value_bits]
    exact UniformRationalCycleFactor.certificate_sound A w certified

theorem evaluate_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    evaluate source = none := by simp [evaluate,invalid]

end DirectedFlowCutGap.UniformCycleFactorWire
