import DirectedFlowCutGap.SimultaneousPrice

/-! A common constant for the compact vertex and edge solvers. On a
single draw for either model, every feasible fractional comparator is
covered simultaneously except on an event of probability at most max(1,n)^(-κ). -/
namespace DirectedFlowCutGap.CompactPriceLaw
open FiniteAmplification
open BinaryArithmetic (Bits)
open MeasuredPairedCutSearch (unpack)
open CompactPaidFrame (vertex edge)
open scoped NNReal

def vertexTrial (n κ : ℕ) (source tape : Bits) : Option (EncodedVertexSolver.Output n) :=
  (((vertex κ source tape).1.bind MeasuredPairedOutputCodec.readVertex).bind (unpack n)).map Prod.fst

def edgeTrial (n κ : ℕ) (source tape : Bits) : Option (EncodedEdgeSolver.Output n) :=
  (((edge κ source tape).1.bind MeasuredPairedOutputCodec.readEdge).bind (unpack n)).map Prod.fst

theorem vertex_eq (n κ : ℕ) (source : Bits) :
    vertexTrial n κ source = AddressedPairedVertex.tapeOutput n κ source := by
  funext tape
  simp only [vertexTrial,(CompactPaidFrame.outcomes κ source tape).1,AddressedPairedVertex.tapeOutput]

theorem edge_eq (n κ : ℕ) (source : Bits) :
    edgeTrial n κ source = AddressedPairedEdge.tapeOutput n κ source := by
  funext tape
  simp only [edgeTrial,(CompactPaidFrame.outcomes κ source tape).2,AddressedPairedEdge.tapeOutput]

noncomputable def limit (n : ℕ) (ε C : ℝ) (mass cost : ℝ≥0) : ℝ :=
  C*min ((n : ℝ)^ε*(mass : ℝ)^(1/2 : ℝ)) ((n : ℝ)^(1/3+ε))*(cost : ℝ)

theorem limit_mono (n : ℕ) (ε : ℝ) {c C : ℝ} (le : c ≤ C) (mass cost : ℝ≥0) :
    limit n ε c mass cost ≤ limit n ε C mass cost := by
  unfold limit
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (by positivity)) (by positivity)

def VertexBound (ε C : ℝ) : Prop :=
  ∀ (n κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source : Bits),
    EncodedVertexInput.parse source = some ⟨n,D⟩ →
    let G := BinaryFractionalGuesses.decodeInput D
    probability ((EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map (vertexTrial n κ source))
      (fun out => out.elim False (fun a =>
        ∃ w : Fin n → ℝ≥0, IsFractionalCut G.graph w {d | d ∈ G.demands} ∧
          limit n ε C (totalWeight w) (weightedCost (EncodedVertexSolver.capacity G) w) <
            EncodedVertexSolver.outputPrice G a)) ≤ ((max 1 n : ℕ) : ℝ)^(-(κ : ℝ))

def EdgeBound (ε C : ℝ) : Prop :=
  ∀ (n κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits),
    EncodedEdgeInput.parse source = some ⟨n,D⟩ →
    let G := EncodedEdgeInput.decodeInput D
    probability ((EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ G)).map (edgeTrial n κ source))
      (fun out => out.elim False (fun a =>
        ∃ w : EncodedEdgeGadget.Pair n → ℝ≥0, IsFractionalEdgeCut G.graph w {d | d ∈ G.demands} ∧
          limit n ε C (totalEdgeWeight G.graph w) (weightedEdgeCost G.graph G.cost w) <
            EncodedEdgeSolver.outputPrice G a)) ≤ ((max 1 n : ℕ) : ℝ)^(-(κ : ℝ))

theorem simultaneous (ε : ℝ) (positive : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ VertexBound ε C ∧ EdgeBound ε C := by
  obtain ⟨v,hv,vs⟩ := AddressedPairedVertex.approximation_uniform ε positive
  obtain ⟨e,_,es⟩ := AddressedPairedEdge.approximation_uniform ε positive
  refine ⟨max v e,hv.trans_le (le_max_left ..),?_,?_⟩
  · intro n κ D source parsed
    let G := BinaryFractionalGuesses.decodeInput D
    let := SimultaneousPrice.finiteV n
    dsimp only
    rw [vertex_eq]
    refine SimultaneousPrice.uniform _ (EncodedVertexSolver.outputPrice G)
      (fun w => IsFractionalCut G.graph w {d | d ∈ G.demands})
      (fun w => limit n ε v (totalWeight w) (weightedCost (EncodedVertexSolver.capacity G) w))
      (fun w => limit n ε (max v e) (totalWeight w) (weightedCost (EncodedVertexSolver.capacity G) w))
      (fun _ => limit_mono _ _ (le_max_left ..) _ _) (by positivity) ?_
    exact fun w ok => vs n κ D source w parsed ok
  · intro n κ D source parsed
    let G := EncodedEdgeInput.decodeInput D
    let := SimultaneousPrice.finiteE n
    dsimp only
    rw [edge_eq]
    refine SimultaneousPrice.uniform _ (EncodedEdgeSolver.outputPrice G)
      (fun w => IsFractionalEdgeCut G.graph w {d | d ∈ G.demands})
      (fun w => limit n ε e (totalEdgeWeight G.graph w) (weightedEdgeCost G.graph G.cost w))
      (fun w => limit n ε (max v e) (totalEdgeWeight G.graph w) (weightedEdgeCost G.graph G.cost w))
      (fun _ => limit_mono _ _ (le_max_right ..) _ _) (by positivity) ?_
    exact fun w ok => es n κ D source w parsed ok

end DirectedFlowCutGap.CompactPriceLaw
