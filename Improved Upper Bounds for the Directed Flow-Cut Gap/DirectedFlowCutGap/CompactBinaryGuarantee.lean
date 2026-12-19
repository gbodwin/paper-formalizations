import DirectedFlowCutGap.CompactBinarySolver

/-! A single guarantee for the binary confidence interface. Each model
uses its own uniform tape. The price bound holds simultaneously for
all feasible fractional comparators on the successful draw. -/
namespace DirectedFlowCutGap.CompactBinaryGuarantee
open BinaryArithmetic (Bits value)
open CompactBinarySolver (length vertex edge outputs charge)
open CompactPriceLaw (limit)
open EncodedSolverBits (fairTape)
open FiniteAmplification (probability)
open scoped NNReal

def GoodV {n : ℕ} (ε C : ℝ) (k : Bits) (D : BinaryFractionalGuesses.Input n)
    (src tape : Bits) : Prop :=
  let G := BinaryFractionalGuesses.decodeInput D
  ∃ frame used mask, (vertex src k tape).1 = some frame ∧
    MeasuredPairedOutputCodec.readVertex frame = some ⟨n,.cut mask,tape.drop used⟩ ∧
    used ≤ PhysicalPairedVertex.tapeBudget (value k) D ∧
    IsIntegralCut G.graph (EncodedUnitCostReplication.selectedSet mask) {d | d ∈ G.demands} ∧
    ∀ w, IsFractionalCut G.graph w {d | d ∈ G.demands} →
      (cutCost (EncodedVertexSolver.capacity G) (EncodedUnitCostReplication.selectedSet mask) : ℝ) ≤
        limit n ε C (totalWeight w) (weightedCost (EncodedVertexSolver.capacity G) w)

def GoodE {n : ℕ} (ε C : ℝ) (k : Bits) (D : EncodedEdgeInput.Input n)
    (src tape : Bits) : Prop :=
  let G := EncodedEdgeInput.decodeInput D
  ∃ frame used mask, (edge src k tape).1 = some frame ∧
    MeasuredPairedOutputCodec.readEdge frame = some ⟨n,.cut mask,tape.drop used⟩ ∧
    used ≤ PhysicalPairedEdge.tapeBudget (value k) G ∧
    EncodedEdgeRounding.selectedEdges mask ⊆ graphEdges G.graph ∧
    IsIntegralEdgeCut G.graph (EncodedEdgeRounding.selectedEdges mask) {d | d ∈ G.demands} ∧
    ∀ w, IsFractionalEdgeCut G.graph w {d | d ∈ G.demands} →
      (edgeCutCost G.graph G.cost (EncodedEdgeRounding.selectedEdges mask) : ℝ) ≤
        limit n ε C (totalEdgeWeight G.graph w) (weightedEdgeCost G.graph G.cost w)


theorem valid (s k t : Bits) (ht : length s k ≤ t.length) :
    (∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n),
      EncodedVertexInput.parse s = some ⟨n,D⟩ →
      ∃ f a u, (vertex s k t).1 = some f ∧
        MeasuredPairedOutputCodec.readVertex f = some ⟨n,a,t.drop u⟩ ∧
        u ≤ length s k ∧ EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) a) ∧
    (∀ {n : ℕ} (D : EncodedEdgeInput.Input n),
      EncodedEdgeInput.parse s = some ⟨n,D⟩ →
      ∃ f a u, (edge s k t).1 = some f ∧
        MeasuredPairedOutputCodec.readEdge f = some ⟨n,a,t.drop u⟩ ∧
        u ≤ length s k ∧ EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) a) := by
  rw [CompactBinarySolver.length_eq] at ht
  simp only [(outputs s k t).1,(outputs s k t).2,CompactBinarySolver.length_eq]
  constructor
  · intro n D parsed
    have le := CompactTapeBudget.vertex (value k) D s parsed
    obtain ⟨f,a,u,ret,read,ok,good⟩ :=
      CompactOutputValidity.valid.1 (value k) D s t parsed (le.trans ht)
    exact ⟨f,a,u,ret,read,ok.trans le,good⟩
  · intro n D parsed
    have le := CompactTapeBudget.edge (value k) D s parsed
    obtain ⟨f,a,u,ret,read,ok,good⟩ :=
      CompactOutputValidity.valid.2 (value k) D s t parsed (le.trans ht)
    exact ⟨f,a,u,ret,read,ok.trans le,good⟩

theorem paired (ε : ℝ) (positive : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    (∀ {n : ℕ} (k : Bits) (D : BinaryFractionalGuesses.Input n) (src : Bits),
      EncodedVertexInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
        {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands}) →
      probability (fairTape (length src k)) (fun t => ¬ GoodV ε C k D src t) ≤
        ((max 1 n : ℕ) : ℝ)^(-(value k : ℝ))) ∧
    (∀ {n : ℕ} (k : Bits) (D : EncodedEdgeInput.Input n) (src : Bits),
      EncodedEdgeInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
        {d | d ∈ (EncodedEdgeInput.decodeInput D).demands}) →
      probability (fairTape (length src k))
        (fun t => ¬ GoodE ε C k D src t) ≤ ((max 1 n : ℕ) : ℝ)^(-(value k : ℝ))) := by
  obtain ⟨C,h,v,e⟩ := CompactUniformTape.paired ε positive
  refine ⟨C,h,?_,?_⟩
  · intro n k D s parsed feasible
    have same : GoodV ε C k D s = CompactFairCut.GoodV ε C (value k) D s := by
      funext t
      simp only [GoodV,CompactFairCut.GoodV,(outputs s k t).1]
    rw [same,CompactBinarySolver.length_eq]
    exact v (value k) D s parsed feasible
  · intro n k D s parsed feasible
    have same : GoodE ε C k D s = CompactFairCut.GoodE ε C (value k) D s := by
      funext t
      simp only [GoodE,CompactFairCut.GoodE,(outputs s k t).2]
    rw [same,CompactBinarySolver.length_eq]
    exact e (value k) D s parsed feasible

end DirectedFlowCutGap.CompactBinaryGuarantee
