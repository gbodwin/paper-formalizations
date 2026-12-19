import DirectedFlowCutGap.CompactFreshBudget

/-! A binary request followed by a finite number of independent bit
requests and the packed solver. Each model has its own success event.
The price test compares the actual returned frame with every feasible
fractional comparator on that same run. -/
namespace DirectedFlowCutGap.CompactFreshGuarantee
open BinaryArithmetic (Bits value)
open CompactFreshBits (vertex edge support event)
open CompactFairWord (coin)
open CompactPriceLaw (limit)
open FiniteAmplification (probability)
open scoped NNReal

def GoodV {n : ℕ} (ε C : ℝ) (k : Bits) (D : BinaryFractionalGuesses.Input n)
    (tape : Bits) (answer : Option Bits) : Prop :=
  let G := BinaryFractionalGuesses.decodeInput D
  ∃ frame used mask, answer = some frame ∧
    MeasuredPairedOutputCodec.readVertex frame = some ⟨n,.cut mask,tape.drop used⟩ ∧
    used ≤ PhysicalPairedVertex.tapeBudget (value k) D ∧
    IsIntegralCut G.graph (EncodedUnitCostReplication.selectedSet mask) {d | d ∈ G.demands} ∧
    ∀ w, IsFractionalCut G.graph w {d | d ∈ G.demands} →
      (cutCost (EncodedVertexSolver.capacity G) (EncodedUnitCostReplication.selectedSet mask) : ℝ) ≤
        limit n ε C (totalWeight w) (weightedCost (EncodedVertexSolver.capacity G) w)

def GoodE {n : ℕ} (ε C : ℝ) (k : Bits) (D : EncodedEdgeInput.Input n)
    (tape : Bits) (answer : Option Bits) : Prop :=
  let G := EncodedEdgeInput.decodeInput D
  ∃ frame used mask, answer = some frame ∧
    MeasuredPairedOutputCodec.readEdge frame = some ⟨n,.cut mask,tape.drop used⟩ ∧
    used ≤ PhysicalPairedEdge.tapeBudget (value k) G ∧
    EncodedEdgeRounding.selectedEdges mask ⊆ graphEdges G.graph ∧
    IsIntegralEdgeCut G.graph (EncodedEdgeRounding.selectedEdges mask) {d | d ∈ G.demands} ∧
    ∀ w, IsFractionalEdgeCut G.graph w {d | d ∈ G.demands} →
      (edgeCutCost G.graph G.cost (EncodedEdgeRounding.selectedEdges mask) : ℝ) ≤
        limit n ε C (totalEdgeWeight G.graph w) (weightedEdgeCost G.graph G.cost w)


theorem valid (s k : Bits) :
    (∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n), EncodedVertexInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (vertex coin s k).support, ∃ f a u, r.frame = some f ∧
        MeasuredPairedOutputCodec.readVertex f = some ⟨n,a,r.tape.drop u⟩ ∧
        u ≤ r.tape.length ∧ EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) a) ∧
    (∀ {n : ℕ} (D : EncodedEdgeInput.Input n), EncodedEdgeInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (edge coin s k).support, ∃ f a u, r.frame = some f ∧
        MeasuredPairedOutputCodec.readEdge f = some ⟨n,a,r.tape.drop u⟩ ∧
        u ≤ r.tape.length ∧ EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) a) := by
  constructor
  · intro n D parsed r mem
    obtain ⟨len,out,_⟩ := support CompactBinarySolver.vertex s k mem
    rw [len,out]
    exact (CompactBinaryGuarantee.valid s k r.tape len.ge).1 D parsed
  · intro n D parsed r mem
    obtain ⟨len,out,_⟩ := support CompactBinarySolver.edge s k mem
    rw [len,out]
    exact (CompactBinaryGuarantee.valid s k r.tape len.ge).2 D parsed

theorem paired (ε : ℝ) (positive : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    (∀ {n : ℕ} (k : Bits) (D : BinaryFractionalGuesses.Input n) (src : Bits),
      EncodedVertexInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
        {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands}) →
      probability (vertex coin src k) (fun r => ¬ GoodV ε C k D r.tape r.frame) ≤
        ((max 1 n : ℕ) : ℝ)^(-(value k : ℝ))) ∧
    (∀ {n : ℕ} (k : Bits) (D : EncodedEdgeInput.Input n) (src : Bits),
      EncodedEdgeInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
        {d | d ∈ (EncodedEdgeInput.decodeInput D).demands}) →
      probability (edge coin src k)
        (fun r => ¬ GoodE ε C k D r.tape r.frame) ≤ ((max 1 n : ℕ) : ℝ)^(-(value k : ℝ))) := by
  obtain ⟨C,h,v,e⟩ := CompactBinaryGuarantee.paired ε positive
  refine ⟨C,h,?_,?_⟩
  · intro n k D src parsed feasible
    rw [vertex,event CompactBinarySolver.vertex src k (fun t a => ¬ GoodV ε C k D t a)]
    exact v k D src parsed feasible
  · intro n k D src parsed feasible
    rw [edge,event CompactBinarySolver.edge src k (fun t a => ¬ GoodE ε C k D t a)]
    exact e k D src parsed feasible

end DirectedFlowCutGap.CompactFreshGuarantee
