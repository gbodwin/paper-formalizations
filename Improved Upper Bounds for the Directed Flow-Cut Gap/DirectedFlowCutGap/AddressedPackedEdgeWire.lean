import DirectedFlowCutGap.AddressedFractionalWires
import DirectedFlowCutGap.AddressedEdgeAmplification
import DirectedFlowCutGap.PaidFramedEdgeCost

/-! Start with the original edge wire, read its addressed fractional plan,
and use the addressed cutoff through the edge gadget and amplification. -/
namespace DirectedFlowCutGap.AddressedPackedEdgeWire

open BinaryArithmetic Polynomial
open PhysicalCoverAccess (Read)
open AddressedVertexRounding (Runner)
open PhysicalAmplifiedEdgeSolver (EdgeResult)
open AddressedFractionalWires (EdgeOutput observeEdge)
open PhysicalIntegerRoundingCost (eval_mono)

private def finishUsing (round : Runner) (κ : ℕ) (mode : ChargedVertexModes.Mode) (tape : Bits)
    (prepared : Σ n, AddressedFractionalEntry.EdgeData n) : Read EdgeOutput :=
  let ran := AddressedEdgeAmplification.edgeWithRounding round κ prepared.2.1 mode prepared.2.2.1 prepared.2.2.2 tape
  (ran.1.map (fun result => ⟨prepared.1,result.observe⟩),ran.2)

def edgeUsing (round : Runner) (prepare : Bits → Read (Σ n, AddressedFractionalEntry.EdgeData n))
    (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read EdgeOutput :=
  prepare source >>= finishUsing round κ mode tape

def edgeWith (prepare : Bits → Read (Σ n, AddressedFractionalEntry.EdgeData n))
    (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read EdgeOutput :=
  edgeUsing AddressedVertexRounding.run prepare κ mode source tape

def edge (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read EdgeOutput :=
  edgeWith AddressedFractionalEntry.edge κ mode source tape

theorem edgeUsing_value (round : Runner) (roundSound : Runner.Sound round)
    (prepare : Bits → Read (Σ n, AddressedFractionalEntry.EdgeData n))
    (sound : ∀ source, (prepare source).1 = (EncodedEdgeInput.parse source).map AddressedFractionalEntry.edgeSpec)
    (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeUsing round prepare κ mode source tape).1 = (AddressedOriginalWires.edge κ mode source tape).1.map observeEdge := by
  simp only [edgeUsing,AddressedOriginalWires.edge,Read.bind_value,sound,
    AddressedCachedSourceInput.edge_value]
  cases original : EncodedEdgeInput.parse source with
  | none => rfl
  | some x =>
    have same := AddressedEdgeAmplification.edgeWithRounding_observe round roundSound κ (EncodedEdgeInput.decodeInput x.2) mode tape
    dsimp only at same
    rw [PhysicalAmplifiedBinaryEdge.line_value] at same
    have lifted := congrArg (Option.map (fun value : EncodedEdgeSolver.Output x.1 × Bits =>
      (⟨x.1,value⟩ : EdgeOutput))) same
    simpa only [Option.map_some,Option.bind_some,Option.map_map,Function.comp_def,observeEdge,
      AddressedFractionalEntry.edgeSpec,finishUsing,PaidDirectEdgeWire.runOn_reference,
      PhysicalBinaryEdgeWire.decode_value,EdgeResult.observe] using lifted

theorem edgeWith_value (prepare : Bits → Read (Σ n, AddressedFractionalEntry.EdgeData n))
    (sound : ∀ source, (prepare source).1 = (EncodedEdgeInput.parse source).map AddressedFractionalEntry.edgeSpec)
    (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWith prepare κ mode source tape).1 = (AddressedOriginalWires.edge κ mode source tape).1.map observeEdge :=
  edgeUsing_value AddressedVertexRounding.run AddressedVertexRounding.run_observe prepare sound κ mode source tape

theorem edge_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edge κ mode source tape).1 = (AddressedOriginalWires.edge κ mode source tape).1.map observeEdge :=
  edgeWith_value AddressedFractionalEntry.edge AddressedFractionalEntry.edge_value κ mode source tape

theorem edgeUsing_polynomial (round : Runner) (roundAccounted : Runner.Accounted round)
    (roundBounded : Runner.PolynomialWork round) (entry : Bits → Read (Σ n, AddressedFractionalEntry.EdgeData n))
    (sound : ∀ source, (entry source).1 = (EncodedEdgeInput.parse source).map AddressedFractionalEntry.edgeSpec)
    (metered : ∃ p : Polynomial ℕ, ∀ source : Bits, (entry source).2 ≤ p.eval source.length) :
    ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
      (edgeUsing round entry κ mode source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨prepare,preparePaid⟩ := metered
  obtain ⟨roundWork,roundPaid⟩ := AddressedEdgeAmplification.edgeWithRounding_paid round roundAccounted roundBounded
  let pad : Polynomial ℕ := 3*X+1
  refine ⟨prepare+roundWork.comp pad,fun κ mode source tape => ?_⟩
  simp only [eval_add,eval_comp]
  unfold edgeUsing
  apply Read.bind_bound ((preparePaid source).trans (eval_mono _ (Nat.le_add_right _ κ)))
  intro packet stored
  rw [sound] at stored
  cases accepted : EncodedEdgeInput.parse source with
  | none => simp only [accepted,Option.map_none,reduceCtorEq] at stored
  | some x =>
    obtain ⟨n,D⟩ := x
    rw [accepted,Option.map_some] at stored
    obtain rfl := Option.some.inj stored
    have found : (ChargedSourceAssembly.edge source).1=some ⟨n,D⟩ := by
      rwa [ChargedSourceAssembly.edge_value]
    obtain ⟨dim,demands,fields⟩ := ChargedSourceAssembly.edge_dimensions found
    let prices := EncodedEdgeInput.decodeInput D
    let width := source.length+1
    have fits (u v : Fin n) : prices.costs[u.val][v.val].num.size ≤ width ∧ prices.costs[u.val][v.val].den.size ≤ width := by
      simpa only [PhysicalBinaryEdgeWire.decode_value] using PaidDirectEdgeWire.decoded_price_widths D fields u v
    have cap : n+prices.demands.length+width+κ ≤ pad.eval (source.length+κ) := by
      change n+D.demands.length+(source.length+1)+κ ≤ _
      simp only [pad,eval_add,eval_mul,eval_ofNat,eval_one,eval_X]
      omega
    have paid := roundPaid κ prices mode tape (show 1≤width by exact Nat.le_add_left _ _) fits
    dsimp only at paid
    rw [PhysicalAmplifiedBinaryEdge.line_value] at paid
    exact paid.trans (eval_mono _ cap)

theorem edgeWith_polynomial (entry : Bits → Read (Σ n, AddressedFractionalEntry.EdgeData n))
    (sound : ∀ source, (entry source).1 = (EncodedEdgeInput.parse source).map AddressedFractionalEntry.edgeSpec)
    (metered : ∃ p : Polynomial ℕ, ∀ source : Bits, (entry source).2 ≤ p.eval source.length) :
    ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
      (edgeWith entry κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  edgeUsing_polynomial AddressedVertexRounding.run AddressedVertexRounding.result_paid AddressedVertexRounding.polynomial_bound
    entry sound metered

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (edge κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  edgeWith_polynomial AddressedFractionalEntry.edge AddressedFractionalEntry.edge_value
    AddressedFractionalEntry.edge_polynomial

theorem edge_complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (source tape : Bits) (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩)
    (enough : EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length) :
    ∃ out used, (edge κ mode source tape).1 = some ⟨n,out,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) out := by
  obtain ⟨r,used,reached,rest,within,valid⟩ := AddressedOriginalWires.edge_complete κ mode D source tape parsed enough
  refine ⟨r.output,used,?_,within,valid⟩
  rw [edge_value,reached]
  simp only [Option.map_some,observeEdge,EdgeResult.observe,rest]

end DirectedFlowCutGap.AddressedPackedEdgeWire
