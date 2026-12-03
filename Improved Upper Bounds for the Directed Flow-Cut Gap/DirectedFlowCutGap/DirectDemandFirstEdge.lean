import DirectedFlowCutGap.MeasuredDirectDemandWire
import DirectedFlowCutGap.SerializedOriginalOutput

/-! A direct-demand cut is returned when the addressed shortcut succeeds.
Otherwise the binary-plan solver starts from the complete original tape. -/
namespace DirectedFlowCutGap.DirectDemandFirstEdge

open scoped NNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (graph)
open PhysicalCoverAccess (Read)
open RationalExactEdgeOracle (Edge)
open Polynomial FiniteDrawTrees FiniteAmplification
open PhysicalIntegerRoundingCost (eval_mono)

def run (confidence : Nat) (source tape : Bits) : Read Bits :=
  let direct := MeasuredDirectDemandWire.packedRun source tape
  match direct.1 with
  | some frame => (some frame,direct.2+4)
  | none =>
    let fallback := SerializedOriginalOutput.edgeBinaryPlan confidence source tape
    (fallback.1,direct.2+fallback.2+4)

theorem run_value (confidence : Nat) (source tape : Bits) :
    (run confidence source tape).1 = (DirectDemandWire.run source tape).orElse
      (fun _ => (SerializedOriginalOutput.edgeBinaryPlan confidence source tape).1) := by
  unfold run
  dsimp only
  rw [MeasuredDirectDemandWire.packedRun_value]
  cases DirectDemandWire.run source tape <;> rfl

theorem declined {n : Nat} {D : EncodedEdgeInput.Input n} {source : Bits}
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩)
    (rejected : DirectDemandCut.select D.adjacency D.demands = none)
    (confidence : Nat) (tape : Bits) :
    (run confidence source tape).1 =
      (SerializedOriginalOutput.edgeBinaryPlan confidence source tape).1 := by
  have noFrame : DirectDemandWire.run source tape = none := by
    unfold DirectDemandWire.run
    rw [parsed]
    change (DirectDemandCut.select D.adjacency D.demands).bind _ = none
    rw [rejected]
    rfl
  rw [run_value,noFrame]
  rfl

theorem accepted {n : Nat} {D : EncodedEdgeInput.Input n} {source : Bits}
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩)
    {X : Finset (Edge n)} (selected : DirectDemandCut.select D.adjacency D.demands = some X)
    (confidence : Nat) (tape : Bits) :
    (run confidence source tape).1 =
      some (MeasuredPairedOutputCodec.edge ⟨n,.cut (DirectDemandWire.mask X),tape⟩).1 := by
  have found : DirectDemandWire.run source tape =
      some (MeasuredPairedOutputCodec.edge ⟨n,.cut (DirectDemandWire.mask X),tape⟩).1 := by
    unfold DirectDemandWire.run
    rw [parsed]
    change (DirectDemandCut.select D.adjacency D.demands).bind _ = _
    rw [selected]
    rfl
  rw [run_value,found]
  rfl

theorem run_paid :
    ∃ p : Polynomial Nat, ∀ confidence source tape,
      (run confidence source tape).2 ≤ p.eval (source.length+confidence) := by
  obtain ⟨p,paid⟩ := SerializedOriginalOutput.edgeBinaryPlan_paid
  let direct := ChargedSourceAssembly.parsePolynomial+MeasuredDirectDemandWire.packedBudgetForInput X
  refine ⟨direct+p+4,?_⟩
  intro confidence source tape
  have tried := (MeasuredDirectDemandWire.packedRun_paid source tape).trans
    (eval_mono direct (Nat.le_add_right _ _ : source.length ≤ source.length+confidence))
  have fallback := paid confidence source tape
  simp only [eval_add,eval_ofNat]
  change _ ≤ direct.eval (source.length+confidence)+p.eval (source.length+confidence)+4
  unfold run
  dsimp only
  split <;> dsimp only <;> omega

theorem accepted_paid {source tape frame : Bits}
    (selected : (MeasuredDirectDemandWire.packedRun source tape).1 = some frame) (confidence : Nat) :
    (run confidence source tape).2 ≤
      (ChargedSourceAssembly.parsePolynomial+MeasuredDirectDemandWire.packedBudgetForInput X+4).eval
        source.length := by
  rw [eval_add,eval_ofNat]
  simp only [run,selected]
  exact Nat.add_le_add_right (MeasuredDirectDemandWire.packedRun_paid source tape) _

private theorem decoded_fallback (confidence : Nat) (source tape : Bits) :
    (SerializedOriginalOutput.edgeBinaryPlan confidence source tape).1.bind
        MeasuredPairedOutputCodec.readEdge = (AddressedPairedEdge.run confidence source tape).1 := by
  rw [SerializedOriginalOutput.edgeBinaryPlan_value]
  exact (((ValidatedOriginalWires.edgeWithWrittenInstructionRom_refines confidence source tape).1.trans
      (ValidatedOriginalWires.edgeWithInstructionRom_refines confidence source tape).1).trans
    (ValidatedOriginalWires.edgeWithMachineRows_value confidence source tape)).trans
      ((CheckedOriginalWires.edge_value confidence source tape).trans
        (AddressedSharedPairedWires.edge_refines confidence source tape).1)

private theorem parsedGraph {n : Nat} (D : EncodedEdgeInput.Input n) :
    (EncodedEdgeInput.decodeInput D).graph = graph D.adjacency := by
  ext s t
  rfl

theorem complete {n : Nat} (confidence : Nat) (D : EncodedEdgeInput.Input n) (source tape : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩)
    (enough : PhysicalPairedEdge.tapeBudget confidence (EncodedEdgeInput.decodeInput D) ≤ tape.length) :
    ∃ frame out used, (run confidence source tape).1 = some frame ∧
      MeasuredPairedOutputCodec.readEdge frame = some ⟨n,out,tape.drop used⟩ ∧
      used ≤ PhysicalPairedEdge.tapeBudget confidence (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) out := by
  cases search : DirectDemandCut.select D.adjacency D.demands with
  | none =>
    obtain ⟨out,used,found,bounded,valid⟩ := AddressedPairedEdge.complete confidence D source tape parsed enough
    have decoded := (decoded_fallback confidence source tape).trans found
    obtain ⟨frame,returned,correct⟩ := Option.bind_eq_some_iff.mp decoded
    exact ⟨frame,out,used,(declined parsed search confidence tape).trans returned,correct,bounded,valid⟩
  | some X =>
    let out : EncodedEdgeSolver.Output n := .cut (DirectDemandWire.mask X)
    let pair : AddressedFractionalWires.EdgeOutput := ⟨n,out,tape⟩
    refine ⟨(MeasuredPairedOutputCodec.edge pair).1,out,0,accepted parsed search confidence tape,
      MeasuredPairedOutputCodec.edge_spec pair,Nat.zero_le _,?_⟩
    obtain ⟨actual,valid,_⟩ := DirectDemandCut.select_optimal search
    change EncodedEdgeRounding.selectedEdges (DirectDemandWire.mask X) ⊆
      graphEdges (EncodedEdgeInput.decodeInput D).graph ∧
      IsIntegralEdgeCut (EncodedEdgeInput.decodeInput D).graph
        (EncodedEdgeRounding.selectedEdges (DirectDemandWire.mask X)) {d | d ∈ D.demands}
    rw [DirectDemandWire.mask_edges,parsedGraph]
    exact ⟨actual,valid⟩

def tapeOutput (n confidence : Nat) (source tape : Bits) : Option (EncodedEdgeSolver.Output n) :=
  (((run confidence source tape).1.bind MeasuredPairedOutputCodec.readEdge).bind
    (MeasuredPairedCutSearch.unpack n)).map Prod.fst

theorem fairTape {n : Nat} (confidence : Nat) (D : EncodedEdgeInput.Input n)
    (source : Bits) (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    let G := EncodedEdgeInput.decodeInput D
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget confidence G)).map
      (tapeOutput n confidence source) =
        match DirectDemandCut.select D.adjacency D.demands with
        | none => (ideal (PhysicalPairedEdge.tree confidence G)).map some
        | some X => PMF.pure (some (.cut (DirectDemandWire.mask X))) := by
  dsimp only
  cases search : DirectDemandCut.select D.adjacency D.demands with
  | none =>
    have same : tapeOutput n confidence source = AddressedPairedEdge.tapeOutput n confidence source := by
      funext tape
      rw [tapeOutput,declined parsed search,decoded_fallback]
      rfl
    rw [same]
    exact AddressedPairedEdge.fairTape confidence D source parsed
  | some X =>
    have fixed : tapeOutput n confidence source =
        Function.const Bits (some (.cut (DirectDemandWire.mask X))) := by
      funext tape
      simp only [tapeOutput,accepted parsed search,Option.bind_some,MeasuredPairedOutputCodec.edge_spec,
        MeasuredPairedCutSearch.unpack_tag,Option.map_some,Function.const_apply]
    rw [fixed,PMF.map_const]

theorem probability_le {n : Nat} (confidence : Nat) (D : EncodedEdgeInput.Input n)
    (source : Bits) (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) (target : ℝ)
    (feasible : ∃ w : Edge n → ℝ≥0, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
      {d | d ∈ (EncodedEdgeInput.decodeInput D).demands}) :
    let G := EncodedEdgeInput.decodeInput D
    let fair := EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget confidence G)
    let costly := fun out : Option (EncodedEdgeSolver.Output n) =>
      out.elim False (fun cut => target < EncodedEdgeSolver.outputPrice G cut)
    probability (fair.map (tapeOutput n confidence source)) costly ≤
      probability (fair.map (AddressedPairedEdge.tapeOutput n confidence source)) costly := by
  dsimp only
  rw [fairTape confidence D source parsed,AddressedPairedEdge.fairTape confidence D source parsed]
  cases search : DirectDemandCut.select D.adjacency D.demands with
  | none => exact le_rfl
  | some X =>
    let G := EncodedEdgeInput.decodeInput D
    let idealLaw := ideal (PhysicalPairedEdge.tree confidence G)
    let direct : EncodedEdgeSolver.Output n := .cut (DirectDemandWire.mask X)
    let costly := {out : Option (EncodedEdgeSolver.Output n) |
      out.elim False (fun cut => target < EncodedEdgeSolver.outputPrice G cut)}
    let fixed := Function.const (EncodedEdgeSolver.Output n) (some direct)
    have pure_map : idealLaw.map fixed = PMF.pure (some direct) := PMF.map_const _ _
    change ((PMF.pure (some direct)).toOuterMeasure costly).toReal ≤
      ((idealLaw.map some).toOuterMeasure costly).toReal
    rw [← pure_map,PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
    apply ENNReal.toReal_mono
    · rw [PMF.toOuterMeasure_apply]
      exact PMF.tsum_coe_indicator_ne_top _ _
    apply PMF.toOuterMeasure_mono
    intro out selected
    have expensive : target < EncodedEdgeSolver.outputPrice G direct := selected.1
    have valid := PhysicalPairedEdge.support_valid confidence G selected.2
    cases out with
    | invalid => exact valid.elim
    | infeasible _ => exact (valid feasible).elim
    | cut mask =>
      have cut : IsIntegralEdgeCut (graph D.adjacency) (EncodedEdgeRounding.selectedEdges mask)
          {d | d ∈ D.demands} := by
        rw [← parsedGraph D]
        exact valid.2
      have minimum := (DirectDemandCut.select_optimal search).2.2 G.cost _ cut
      have cheaper : EncodedEdgeSolver.outputPrice G direct ≤
          EncodedEdgeSolver.outputPrice G (.cut mask) := by
        unfold EncodedEdgeSolver.outputPrice direct
        simp only [EncodedEdgeSolver.outputEdges,DirectDemandWire.mask_edges]
        rw [parsedGraph D]
        exact_mod_cast minimum
      exact expensive.trans_le cheaper

theorem approximation_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (n confidence : Nat) (D : EncodedEdgeInput.Input n) (source : Bits) (w : Edge n → ℝ≥0),
        EncodedEdgeInput.parse source = some ⟨n,D⟩ →
        let G := EncodedEdgeInput.decodeInput D
        IsFractionalEdgeCut G.graph w {d | d ∈ G.demands} →
        probability ((EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget confidence G)).map
          (tapeOutput n confidence source))
          (fun out => out.elim False (fun cut =>
            C*min ((n : ℝ)^ε*(totalEdgeWeight G.graph w : ℝ)^(1/2 : ℝ)) ((n : ℝ)^(1/3+ε))*
              (weightedEdgeCost G.graph G.cost w : ℝ) < EncodedEdgeSolver.outputPrice G cut)) ≤
          ((max 1 n : Nat) : ℝ)^(-(confidence : ℝ)) := by
  intro ε positive
  obtain ⟨C,cp,bound⟩ := AddressedPairedEdge.approximation_uniform ε positive
  refine ⟨C,cp,?_⟩
  intro n confidence D source w parsed G feasible
  exact (probability_le confidence D source parsed _ ⟨w,feasible⟩).trans
    (bound n confidence D source w parsed feasible)

end DirectedFlowCutGap.DirectDemandFirstEdge
