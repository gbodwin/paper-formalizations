import DirectedFlowCutGap.RationalComputedPotential
import DirectedFlowCutGap.MeasuredRescaleWire
import DirectedFlowCutGap.MeasuredPairedCutSearch

/-! The graph-only bitstring entry reconstructs a potential from the
original arc lengths, then writes a cut frame with the exact unread tape. -/
namespace DirectedFlowCutGap.ComputedPotentialWire

open scoped NNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalComputedPotential (Conservative period)
open FiniteAmplification (probability)
variable {n : Nat}

def factor (source : Bits) : Option Nat :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨_,A,w⟩ => RationalComputedPotential.exactFactor A w

theorem factor_complete {source : Bits} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (explained : Conservative A w) :
    factor source = some (RationalInstanceEdgeFactor.least A w) := by
  simp only [factor,parsed,Option.bind_some,RationalComputedPotential.exactFactor_complete explained]

theorem factor_sound {source : Bits} {A : Adjacency n} {w : Weights n} {k : Nat}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (returned : factor source = some k) :
    k = RationalInstanceEdgeFactor.least A w := by
  simp only [factor,parsed,Option.bind_some] at returned
  exact RationalComputedPotential.exactFactor_spec returned

private def frame {n : Nat} (answer : PotentialBandCut.Result n) : Bits :=
  (MeasuredPairedOutputCodec.edge ⟨n,.cut (DirectDemandWire.mask answer.1.1),answer.2.1⟩).1

def draw (source tape : Bits) : Option Bits :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨_,A,w⟩ =>
    (RationalComputedPotential.draw A w tape).map frame

theorem draw_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none) (tape : Bits) :
    draw source tape = none := by simp [draw,invalid]

theorem tape_budget {source : Bits} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    DefaultFamilySampler.tapeBudget (period w) ≤ (source.length^3+1)^2 := by
  obtain ⟨dimension,fields⟩ := MeasuredRescaleWire.unpack_fields parsed
  have sizing := RationalComputedPotential.period_width w
  have counted : (∑ e : Fin n × Fin n, w[e.1.val][e.2.val].den.length) ≤ n*n*source.length := by
    calc
      _ ≤ ∑ _ : Fin n × Fin n, source.length := Finset.sum_le_sum fun e _ => (fields e.1 e.2).2
      _ = _ := by simp [Finset.sum_const]
  have width := BinaryBoundedSampler.size_eq_width (RationalComputedPotential.period_positive w)
  have bound : FairBitWords.width (period w) ≤ source.length^3+1 := by
    rw [← width]
    apply sizing.trans (Nat.add_le_add_right (counted.trans ?_) 1)
    rw [show source.length^3 = source.length*source.length*source.length by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul dimension dimension)
  unfold DefaultFamilySampler.tapeBudget
  rw [pow_two]
  exact Nat.mul_le_mul bound bound

theorem draw_enough {source : Bits} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (explained : Conservative A w) (tape : Bits)
    (enough : DefaultFamilySampler.tapeBudget (period w) ≤ tape.length) :
    ∃ X encoded consumed, draw source tape = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded = some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ DefaultFamilySampler.tapeBudget (period w) ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  obtain ⟨X,defaulted,used,returned,tapeBound,arcs,valid⟩ :=
    RationalComputedPotential.draw_enough explained tape enough
  refine ⟨X,frame ((X,defaulted),(tape.drop used,used)),used,?_,?_,tapeBound,arcs,valid⟩
  · simp only [draw,parsed,Option.bind_some,returned,Option.map_some]
  · exact MeasuredPairedOutputCodec.edge_spec _

def selectedEdges (n : Nat) (out : Option Bits) : Option (Finset (Fin n × Fin n)) :=
  ((out.bind MeasuredPairedOutputCodec.readEdge).bind (MeasuredPairedCutSearch.unpack n)).bind fun (result,_) =>
    match result with
    | .cut mask => some (EncodedEdgeRounding.selectedEdges mask)
    | _ => none

theorem selectedEdges_draw {source : Bits} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits) :
    selectedEdges n (draw source tape) = (RationalComputedPotential.draw A w tape).map (fun out => out.1.1) := by
  unfold draw
  rw [parsed,Option.bind_some]
  change selectedEdges n ((RationalComputedPotential.draw A w tape).map frame) = _
  cases returned : RationalComputedPotential.draw A w tape with
  | none => rfl
  | some reached =>
    obtain ⟨⟨X,defaulted⟩,suffix,used⟩ := reached
    simp only [selectedEdges,Option.map_some,frame,Option.bind_some,
      MeasuredPairedOutputCodec.edge_spec,MeasuredPairedCutSearch.unpack_tag,DirectDemandWire.mask_edges]

theorem draw_fair_original_factor {source : Bits} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (explained : Conservative A w) (vertices : 4 ≤ n)
    (large : 1 < totalEdgeWeight (graph A) (weights w))
    (e : Fin n × Fin n) (actual : e ∈ graphEdges (graph A)) :
    probability ((EncodedSolverBits.fairTape (DefaultFamilySampler.tapeBudget (period w))).map
      (fun tape => selectedEdges n (draw source tape))) (fun out => out.elim False (fun X => e ∈ X)) ≤
      (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*weights w e := by
  simp only [selectedEdges_draw parsed]
  exact RationalComputedPotential.draw_fair_original_factor explained vertices large e actual

end DirectedFlowCutGap.ComputedPotentialWire
