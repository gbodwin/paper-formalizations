import DirectedFlowCutGap.AddressedFractionalPlan
import DirectedFlowCutGap.PaidFramedVertexCost
import DirectedFlowCutGap.PaidFramedEdgeCost

/-! Start the fractional phase from an original source. For the edge entry
reuse the checked price and line-graph preparation before dispatch. -/
namespace DirectedFlowCutGap.AddressedFractionalEntry

open BinaryArithmetic BinaryRational EncodedEdgeLineInput Polynomial
open PhysicalCoverAccess (Read)
open PhysicalCoverReader (Plan)
open PhysicalEdgeSolver (binaryLineInput)
open PhysicalIntegerRoundingCost (eval_mono)

abbrev VertexData (n : ℕ) := BinaryFractionalGuesses.Input n × Plan n
abbrev EdgeData (n : ℕ) := Input n × BinaryFractionalGuesses.Input (lineSize n) × Plan (lineSize n)

abbrev Runner := {n : ℕ} → BinaryFractionalGuesses.Input n → Read (Plan n)

private def vertexPlan (cover : Runner) {n : ℕ} (D : BinaryFractionalGuesses.Input n) : Read (VertexData n) :=
  let plan := cover D
  (plan.1.map (D, ·),plan.2+8)

def vertexWithReader (validate : Bits → Read EncodedVertexInput.Input) (cover : Runner) (source : Bits) : Read (Σ n, VertexData n) := do
  let ⟨n,D⟩ ← validate source
  let prepared := vertexPlan cover D
  (prepared.1.map (fun p => ⟨n,p⟩),prepared.2)

private def edgePlan (cover : Runner) {n : ℕ} (D : EncodedEdgeInput.Input n) : Read (EdgeData n) :=
  let prices := PhysicalBinaryEdgeWire.decodeWithControl D
  let line := PhysicalAmplifiedBinaryEdge.lineWithControl prices.1.1
  let plan := cover line.1.1
  (plan.1.map (fun p => (prices.1.1,line.1.1,p)),(prices.1.2+prices.2)+(line.1.2+line.2)+plan.2+8)

def edgeWithReader (validate : Bits → Read (Σ n, EncodedEdgeInput.Input n)) (cover : Runner) (source : Bits) : Read (Σ n, EdgeData n) := do
  let ⟨n,D⟩ ← validate source
  let prepared := edgePlan cover D
  (prepared.1.map (fun p => ⟨n,p⟩),prepared.2)

def vertex (source : Bits) : Read (Σ n, VertexData n) :=
  vertexWithReader AddressedCachedSourceInput.vertex AddressedFractionalPlan.run source

def edge (source : Bits) : Read (Σ n, EdgeData n) :=
  edgeWithReader AddressedCachedSourceInput.edge AddressedFractionalPlan.run source

def vertexSpec (original : EncodedVertexInput.Input) : Σ n, VertexData n :=
  ⟨original.1,original.2,PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput original.2).1⟩

def edgeSpec (original : Σ n, EncodedEdgeInput.Input n) : Σ n, EdgeData n :=
  let prices := EncodedEdgeInput.decodeInput original.2
  let line := binaryLineInput prices
  ⟨original.1,prices,line,PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1⟩

theorem vertexWithReader_value (validate : Bits → Read EncodedVertexInput.Input)
    (valid : ∀ source, (validate source).1=EncodedVertexInput.parse source) (cover : Runner)
    (sound : ∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n),
      (cover D).1=some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1)) (source : Bits) :
    (vertexWithReader validate cover source).1 = (EncodedVertexInput.parse source).map vertexSpec := by
  simp only [vertexWithReader,Read.bind_value,valid,vertexPlan]
  cases (EncodedVertexInput.parse source) with
  | none => rfl
  | some D =>
    simp only [Option.bind_some,Option.map_some,sound D.2,vertexSpec]

theorem edgeWithReader_value (validate : Bits → Read (Σ n, EncodedEdgeInput.Input n))
    (valid : ∀ source, (validate source).1=EncodedEdgeInput.parse source) (cover : Runner)
    (sound : ∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n),
      (cover D).1=some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1)) (source : Bits) :
    (edgeWithReader validate cover source).1 = (EncodedEdgeInput.parse source).map edgeSpec := by
  simp only [edgeWithReader,Read.bind_value,valid,edgePlan]
  cases (EncodedEdgeInput.parse source) with
  | none => rfl
  | some D =>
    have prices : (PhysicalBinaryEdgeWire.decodeWithControl D.2).1.1=EncodedEdgeInput.decodeInput D.2 :=
      PhysicalBinaryEdgeWire.decode_value D.2
    have line (data : Input D.1) : (PhysicalAmplifiedBinaryEdge.lineWithControl data).1.1=binaryLineInput data :=
      PhysicalAmplifiedBinaryEdge.line_value data
    simp only [Option.bind_some,Option.map_some,prices,line,edgeSpec,
      sound (binaryLineInput (EncodedEdgeInput.decodeInput D.2))]

theorem vertex_value (source : Bits) :
    (vertex source).1 = (EncodedVertexInput.parse source).map vertexSpec :=
  vertexWithReader_value AddressedCachedSourceInput.vertex AddressedCachedSourceInput.vertex_value
    AddressedFractionalPlan.run (fun D => (AddressedFractionalPlan.run_spec D).1) source

theorem edge_value (source : Bits) :
    (edge source).1 = (EncodedEdgeInput.parse source).map edgeSpec :=
  edgeWithReader_value AddressedCachedSourceInput.edge AddressedCachedSourceInput.edge_value
    AddressedFractionalPlan.run (fun D => (AddressedFractionalPlan.run_spec D).1) source

set_option maxHeartbeats 650000 in
theorem vertexWithReader_polynomial (validate : Bits → Read EncodedVertexInput.Input)
    (valid : ∀ source, (validate source).1=EncodedVertexInput.parse source)
    (parser : Polynomial ℕ) (parser_paid : ∀ source, (validate source).2 ≤ parser.eval source.length)
    (runner : Runner)
    (metered : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n),
      (runner D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length) :
    ∃ p : Polynomial ℕ, ∀ source : Bits, (vertexWithReader validate runner source).2 ≤ p.eval source.length := by
  obtain ⟨cover,cover_paid⟩ := metered
  let wire := PaidFramedVertexWire.serializedLengthBound
  refine ⟨parser+(cover.comp wire+8),fun source => ?_⟩
  simp only [eval_add,eval_comp,eval_ofNat]
  unfold vertexWithReader
  apply Read.bind_bound (parser_paid source)
  rintro ⟨n,D⟩ stored
  have accepted : (PhysicalSourceInputJoin.vertex source).1 = some ⟨n,D⟩ :=
    (PhysicalSourceInputJoin.vertex_value source).trans ((valid source).symm.trans stored)
  have length := PaidFramedVertexWire.serialized_length_le accepted
  exact Nat.add_le_add_right ((cover_paid D).trans (eval_mono cover length)) 8

private def edgePreparation {R : Type*} [Semiring R] (x : R) : R :=
  (PhysicalBinaryEdgeWire.decodeBudget x x+PhysicalBinaryEdgeWire.decodeControlBudget x x)+
    (PhysicalAmplifiedBinaryEdge.lineBudget (x*2+x*x) x (x+1)+
      PhysicalAmplifiedBinaryEdge.lineControlBudget (x*2+x*x) (x+1))

private theorem edgePreparation_eval (x : ℕ) : (edgePreparation (X : Polynomial ℕ)).eval x = edgePreparation x := by
  simp only [edgePreparation,PhysicalBinaryEdgeWire.decodeBudget,BinaryEdgeProjection.readbackBudget,
    PhysicalAmplifiedBinaryEdge.lineBudget,BinaryLineLabels.budget,BinaryLineLabels.demandBudget,BinaryLineLabels.assemblyBudget,
    PhysicalBinaryEdgeWire.decodeControlBudget_eval,PhysicalAmplifiedBinaryEdge.lineControlBudget_eval,
    eval_add,eval_mul,eval_pow,eval_ofNat,eval_one,eval_X]

private theorem prepare_paid {n : ℕ} (D : EncodedEdgeInput.Input n) (width : ℕ)
    (nodes : n ≤ width) (demands : D.demands.length ≤ width)
    (fields : ∀ q ∈ D.costs.toList, StoredBounded q width) :
    let prices := PhysicalBinaryEdgeWire.decodeWithControl D
    let line := PhysicalAmplifiedBinaryEdge.lineWithControl prices.1.1
    (prices.1.2+prices.2)+(line.1.2+line.2) ≤ edgePreparation width := by
  dsimp only
  have prices (i : Fin (n*n)) : StoredBounded (BinaryFractionalRows.get D.costs i) width :=
    fields _ (PaidDirectEdgeWire.stored_price_member D i)
  let data := (PhysicalBinaryEdgeWire.decodeWithCost D).1
  have decimal := PaidDirectEdgeWire.decoded_price_widths D fields
  have decoded := Nat.add_le_add (PhysicalBinaryEdgeWire.decode_paid D prices) (PhysicalBinaryEdgeWire.decode_control_paid D prices)
  have line := Nat.add_le_add (PhysicalAmplifiedBinaryEdge.line_paid data (Nat.succ_pos width) decimal)
    (PhysicalAmplifiedBinaryEdge.line_control_paid data (Nat.succ_pos width) decimal)
  have fee := Nat.add_le_add decoded line
  refine fee.trans ?_
  change (PhysicalBinaryEdgeWire.decodeBudget n width+PhysicalBinaryEdgeWire.decodeControlBudget n width)+
    (PhysicalAmplifiedBinaryEdge.lineBudget (lineSize n) D.demands.length (width+1)+
      PhysicalAmplifiedBinaryEdge.lineControlBudget (lineSize n) (width+1)) ≤ _
  unfold edgePreparation PhysicalBinaryEdgeWire.decodeBudget BinaryEdgeProjection.readbackBudget
    PhysicalAmplifiedBinaryEdge.lineBudget lineSize BinaryLineLabels.budget BinaryLineLabels.demandBudget
    BinaryLineLabels.assemblyBudget PhysicalBinaryEdgeWire.decodeControlBudget PhysicalAmplifiedBinaryEdge.lineControlBudget
    BinaryEdgeProjection.gridControlBudget BinaryLineLabels.controlBudget BinaryArrayBatch.childCeiling BinaryVectorAccess.budget
  dsimp only
  gcongr

set_option maxHeartbeats 900000 in
theorem edgeWithReader_polynomial (validate : Bits → Read (Σ n, EncodedEdgeInput.Input n))
    (valid : ∀ source, (validate source).1=EncodedEdgeInput.parse source)
    (parser : Polynomial ℕ) (parser_paid : ∀ source, (validate source).2 ≤ parser.eval source.length)
    (runner : Runner)
    (metered : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n),
      (runner D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length) :
    ∃ p : Polynomial ℕ, ∀ source : Bits, (edgeWithReader validate runner source).2 ≤ p.eval source.length := by
  obtain ⟨cover,cover_paid⟩ := metered
  obtain ⟨wire,wire_bound⟩ := PaidDirectEdgeWire.serialized_line_length
  refine ⟨parser+(edgePreparation X+cover.comp wire+8),fun source => ?_⟩
  simp only [eval_add,eval_comp,eval_ofNat,edgePreparation_eval]
  unfold edgeWithReader
  apply Read.bind_bound (parser_paid source)
  rintro ⟨n,D⟩ stored
  have accepted : (PhysicalSourceInputJoin.edge source).1 = some ⟨n,D⟩ :=
    (PhysicalSourceInputJoin.edge_value source).trans ((valid source).symm.trans stored)
  have sourceFields : (ChargedSourceAssembly.edge source).1 = some ⟨n,D⟩ :=
    (ChargedSourceAssembly.edge_value source).trans ((PhysicalSourceInputJoin.edge_value source).symm.trans accepted)
  obtain ⟨nodes,demands,fields⟩ := ChargedSourceAssembly.edge_dimensions sourceFields
  let prices := PhysicalBinaryEdgeWire.decodeWithControl D
  let line := PhysicalAmplifiedBinaryEdge.lineWithControl prices.1.1
  have length : (PhysicalSourceDispatch.input line.1.1).length ≤ wire.eval source.length := by
    change (PhysicalSourceDispatch.input (PhysicalAmplifiedBinaryEdge.lineWithCost
      (PhysicalBinaryEdgeWire.decodeWithCost D).1).1).length ≤ wire.eval source.length
    simpa only [BinarySourceSerialization.run_value] using wire_bound accepted
  have prepared := prepare_paid D source.length nodes demands fields
  exact Nat.add_le_add_right (Nat.add_le_add prepared ((cover_paid line.1.1).trans (eval_mono cover length))) 8

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ source : Bits, (vertex source).2 ≤ p.eval source.length := by
  obtain ⟨parser,same⟩ := AddressedSourcePolynomial.validation_work
  exact vertexWithReader_polynomial AddressedCachedSourceInput.vertex AddressedCachedSourceInput.vertex_value parser
    (fun source => (AddressedCachedSourceInput.vertex_paid source).trans_eq (same source.length).symm)
    AddressedFractionalPlan.run AddressedFractionalPlan.run_polynomial

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ source : Bits, (edge source).2 ≤ p.eval source.length := by
  obtain ⟨parser,same⟩ := AddressedSourcePolynomial.validation_work
  exact edgeWithReader_polynomial AddressedCachedSourceInput.edge AddressedCachedSourceInput.edge_value parser
    (fun source => (AddressedCachedSourceInput.edge_paid source).trans_eq (same source.length).symm)
    AddressedFractionalPlan.run AddressedFractionalPlan.run_polynomial

end DirectedFlowCutGap.AddressedFractionalEntry
