import DirectedFlowCutGap.ActualGroupedMarginal
import DirectedFlowCutGap.MeasuredGroupedSerializedWire

/-! Interpret the literal output frame under the actual grouped marginal
certificate for the graph parsed from the source. -/
namespace DirectedFlowCutGap.SerializedGroupedOriginalFactor

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open MeasuredGroupedSerializedWire (run decode)

/-- Read the chosen cut from a decoded frame at the expected graph dimension. -/
def selectedFor (n : Nat) (ready : Option (Σ k, GroupedEdgeFairTape.Draw k)) :
    Option (Finset (Fin n × Fin n)) :=
  ready.bind fun ⟨k,draw⟩ =>
    if same : k = n then same ▸ (draw.map fun result => result.1.1).join else none

theorem decoded_result {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (trials : Nat) (tape : Bits) :
    (run source trials tape).1.bind decode = some ⟨n,(GroupedEdgeFairTape.draw A w trials tape).1⟩ := by
  rw [MeasuredGroupedSerializedWire.run_value,MeasuredOrientedFamilyWire.drawOnSource_value,parsed]
  rfl

theorem decoded_cut_valid {source tape rest : Bits} {n trials fee used : Nat}
    {A : Adjacency n} {w : Weights n} {cut : Finset (Fin n × Fin n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (result : (run source trials tape).1.bind decode = some ⟨n,some ((some cut,fee),(rest,used))⟩) :
    cut ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) cut (edgeThresholdDemands (graph A) (weights w)) := by
  rw [decoded_result parsed trials tape] at result
  have same : (GroupedEdgeFairTape.draw A w trials tape).1 = some ((some cut,fee),(rest,used)) := by
    simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using Option.some.inj result
  exact GroupedEdgeFairTape.draw_valid A w same

theorem decoded_fair_law {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (trials : Nat)
    (fits : ActualGroupedMarginal.allowance A w ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) :
    let cuts := TwoSidedGroupedDistanceCover.family A w
    let q := trials*FairBitWords.width cuts.length
    let law := (EncodedSolverBits.fairTape q).map fun tape => selectedFor n ((run source trials tape).1.bind decode)
    law none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability law (fun o => ∃ cut ∈ o, e ∈ cut) ≤
        (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * weights w e := by
  have same (tape : Bits) : selectedFor n ((run source trials tape).1.bind decode) =
      (((GroupedEdgeFairTape.draw A w trials tape).1.map fun result => result.1.1).join) := by
    rw [decoded_result parsed trials tape]
    simp [selectedFor]
  simp only [same]
  exact ActualGroupedMarginal.draw_law_original_factor A w trials fits

end DirectedFlowCutGap.SerializedGroupedOriginalFactor
