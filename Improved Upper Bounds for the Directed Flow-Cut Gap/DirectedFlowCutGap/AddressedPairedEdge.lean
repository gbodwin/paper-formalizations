import DirectedFlowCutGap.AddressedClosedChainWires
import DirectedFlowCutGap.MeasuredPairedCutSearch
import DirectedFlowCutGap.PhysicalPairedEdge

/-! Run both compact original edge entries on one literal tape, with the
original-arc cost comparison and the exact finite fair-tape law. -/
namespace DirectedFlowCutGap.AddressedPairedEdge

open BinaryArithmetic BinaryRational FiniteDrawTrees FiniteAmplification Polynomial
open PhysicalCoverAccess (Read)
open AddressedFractionalWires (EdgeOutput observeEdge)
open MeasuredPairedCutSearch (unpack unpack_map)
open PhysicalIntegerRoundingCost (eval_mono)
open PhysicalAmplifiedBinaryEdge (lineWithCost lineBudget line_paid)
open EncodedEdgeLineInput (lineSize)
open scoped NNReal

private def one (n κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    Read (EncodedEdgeSolver.Output n × Bits) :=
  let out := AddressedClosedChainWires.edge κ mode source tape
  (out.1.bind (unpack n),out.2+4)

attribute [local irreducible] DirectBinaryEdgeWire.runOn EncodedEdgeSolver.bitTree in
set_option maxHeartbeats 750000 in
private theorem one_observe {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (source tape : Bits) (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩) :
    (one n κ mode source tape).1=PairedCutSearch.observeTape
      (EncodedEdgeSolver.bitTree κ (EncodedEdgeInput.decodeInput D) (PhysicalAmplifiedEdgeSolver.model mode)) tape := by
  simp only [one,AddressedClosedChainWires.edge_value,AddressedCompactFramedWires.edge_value,
    AddressedCompactFullWires.edge_value,AddressedCompactOriginalWires.edge_value,AddressedPackedEdgeWire.edge_value,
    AddressedOriginalWires.edge_value,PaidDirectEdgeWire.edgeWithCost,Read.bind_value,
    PhysicalSourceInputJoin.edge_value,parsed,Option.bind_some,PaidDirectEdgeWire.runOn_value,
    Option.map_map,Function.comp_def,observeEdge]
  let convert (x : EncodedEdgeSolver.Output n × Bits) : EdgeOutput := ⟨n,x⟩
  have combine : (((DirectBinaryEdgeWire.runOn κ mode D tape).map PhysicalAmplifiedEdgeSolver.EdgeResult.observe).map convert)=
      (DirectBinaryEdgeWire.runOn κ mode D tape).map (fun r => (⟨n,r.observe⟩ : EdgeOutput)) := by
    simp only [Option.map_map,Function.comp_def,convert]
  rw [← combine]
  rw [unpack_map]
  unfold PairedCutSearch.observeTape
  exact DirectBinaryEdgeWire.runOn_observe κ mode D tape

private def runOn {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source tape : Bits) :
    Read (EncodedEdgeSolver.Output n × Bits) :=
  let input := PhysicalBinaryEdgeWire.decodeWithCost D
  let line := lineWithCost input.1
  let result := MeasuredPairedCutSearch.run (PhysicalPairedEdge.score line.1.costs)
    (one n κ .mass source) (one n κ .size source) tape
  (result.1,input.2+line.2+result.2)

private theorem runOn_observe {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source tape : Bits)
    (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩) :
    (runOn κ D source tape).1=PairedCutSearch.observeTape (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D)) tape := by
  simp only [runOn,PhysicalBinaryEdgeWire.decode_value]
  exact MeasuredPairedCutSearch.run_observe _ _ _ _ _
    (fun t => one_observe κ .mass D source t parsed) (fun t => one_observe κ .size D source t parsed) tape

def run (κ : ℕ) (source tape : Bits) : Read EdgeOutput := do
  let ⟨n,D⟩ ← AddressedCompactSourceInput.edge source
  let out := runOn κ D source tape
  (out.1.map (fun value => ⟨n,value⟩),out.2+6)

private theorem run_parsed {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source tape : Bits)
    (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩) :
    (run κ source tape).1=(runOn κ D source tape).1.map (fun value => ⟨n,value⟩) := by
  simp only [run,Read.bind_value,AddressedCompactSourceInput.edge_value,parsed,Option.bind_some]

theorem run_observe {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source tape : Bits)
    (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩) :
    (run κ source tape).1=
      (PairedCutSearch.observeTape (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D)) tape).map
        (fun value => ⟨n,value⟩) := by
  rw [run_parsed κ D source tape parsed,runOn_observe κ D source tape parsed]

theorem complete {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source tape : Bits)
    (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩)
    (enough : PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length) :
    ∃ out used, (run κ source tape).1=some ⟨n,out,tape.drop used⟩ ∧
      used ≤ PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) out := by
  let G := EncodedEdgeInput.decodeInput D
  obtain ⟨out,used,found,length,valid⟩ := MeasuredPairedCutSearch.complete (runOn κ D source)
    (PhysicalPairedEdge.tree κ G) (fun bits => runOn_observe κ D source bits parsed)
    (PhysicalPairedEdge.tree_within κ G) (PhysicalPairedEdge.tree_binary κ G)
    (fun _ => PhysicalPairedEdge.support_valid κ G) tape enough
  refine ⟨out,used,?_,length,valid⟩
  rw [run_parsed κ D source tape parsed,found,Option.map_some]

theorem cut {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source tape : Bits)
    (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩)
    (enough : PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length)
    (feasible : ∃ w : EncodedEdgeGadget.Pair n → ℝ≥0, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
      {d | d ∈ (EncodedEdgeInput.decodeInput D).demands}) :
    ∃ used mask, (run κ source tape).1=some ⟨n,.cut mask,tape.drop used⟩ ∧
      used ≤ PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeRounding.selectedEdges mask ⊆ graphEdges (EncodedEdgeInput.decodeInput D).graph ∧
      IsIntegralEdgeCut (EncodedEdgeInput.decodeInput D).graph (EncodedEdgeRounding.selectedEdges mask)
        {d | d ∈ (EncodedEdgeInput.decodeInput D).demands} := by
  obtain ⟨out,used,found,bounded,valid⟩ := complete κ D source tape parsed enough
  cases out with
  | infeasible _ => exact (valid feasible).elim
  | invalid => exact valid.elim
  | cut mask => exact ⟨used,mask,found,bounded,valid⟩

def tapeOutput (n κ : ℕ) (source tape : Bits) : Option (EncodedEdgeSolver.Output n) :=
  ((run κ source tape).1.bind (unpack n)).map Prod.fst

theorem fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
        (tapeOutput n κ source)=(ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  let G := EncodedEdgeInput.decodeInput D
  have output (tape : Bits) : tapeOutput n κ source tape=(runOn κ D source tape).1.map Prod.fst := by
    unfold tapeOutput
    rw [run_parsed κ D source tape parsed,unpack_map]
  simp only [show tapeOutput n κ source=(fun tape => (runOn κ D source tape).1.map Prod.fst) from funext output]
  exact MeasuredPairedCutSearch.fairTape _ _ (fun bits => runOn_observe κ D source bits parsed)
    (PhysicalPairedEdge.tree_within κ G) (PhysicalPairedEdge.tree_binary κ G)

theorem approximation_uniform :
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧
      ∀ (n κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits) (w : EncodedEdgeGadget.Pair n → ℝ≥0),
        EncodedEdgeInput.parse source=some ⟨n,D⟩ →
        let G := EncodedEdgeInput.decodeInput D
        IsFractionalEdgeCut G.graph w {d | d ∈ G.demands} →
        probability ((EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ G)).map (tapeOutput n κ source))
          (fun out => out.elim False (fun a =>
            C*min ((n : ℝ)^ε*(totalEdgeWeight G.graph w : ℝ)^(1/2 : ℝ)) ((n : ℝ)^(1/3+ε))*
              (weightedEdgeCost G.graph G.cost w : ℝ) < EncodedEdgeSolver.outputPrice G a)) ≤
          ((max 1 n : ℕ) : ℝ)^(-(κ : ℝ)) := by
  intro ε positive
  obtain ⟨C,Cpositive,bound⟩ := PhysicalPairedEdge.approximation_uniform ε positive
  refine ⟨C,Cpositive,?_⟩
  intro n κ D source w parsed G feasible
  rw [fairTape κ D source parsed,MeasuredPairedCutSearch.optional_probability]
  exact bound n κ G w feasible

private def lineCeiling {R : Type*} [Semiring R] (B : R) : R := 2*B+B^2

private def pairedBudget {R : Type*} [Semiring R] (B : R) : R :=
  PhysicalBinaryEdgeWire.decodeBudget B B+lineBudget (lineCeiling B) B (B+1)+
    PhysicalPairedEdge.selectionBudget B (lineCeiling B) (B+1)

private theorem pairedBudget_eval (B : Polynomial ℕ) (x : ℕ) :
    (pairedBudget B).eval x=pairedBudget (B.eval x) := by
  simp only [pairedBudget,lineCeiling,PhysicalPairedEdge.selectionBudget_eval,PhysicalBinaryEdgeWire.decodeBudget,
    BinaryEdgeProjection.readbackBudget,lineBudget,BinaryLineLabels.budget_eval,BinaryLineLabels.assemblyBudget_eval,
    BinaryLineLabels.demandBudget_eval,eval_mul,eval_add,eval_pow,eval_ofNat,eval_one]

set_option maxHeartbeats 850000 in
private theorem runOn_paid {n K H : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source tape : Bits)
    (size : n≤H) (demands : D.demands.length≤H) (fields : ∀ q ∈ D.costs.toList, StoredBounded q H)
    (modePaid : ∀ mode bits, (one n κ mode source bits).2≤K) :
    (runOn κ D source tape).2 ≤ pairedBudget H+K+K+8 := by
  let input := PhysicalBinaryEdgeWire.decodeWithCost D
  let G := input.1
  have stored (i : Fin (n*n)) : StoredBounded (BinaryFractionalRows.get D.costs i) H := by
    apply fields
    change D.costs[i.val] ∈ D.costs.toList
    have hi : i.val < D.costs.toList.length := by simp only [Vector.length_toList,i.isLt]
    simpa only [Vector.getElem_toList] using List.getElem_mem hi
  have widths (u v : Fin n) : G.costs[u.val][v.val].num.size ≤ H+1 ∧ G.costs[u.val][v.val].den.size ≤ H+1 := by
    let i := finProdFinEquiv (u,v)
    let f := BinaryFractionalRows.get D.costs i
    obtain ⟨a,b⟩ := stored i
    simp only [G,input,PhysicalBinaryEdgeWire.decode_value,EncodedEdgeInput.decodeInput,Vector.getElem_ofFn,
      BinaryFractionalRows.decode_get]
    change (value f.num).size ≤ _ ∧ (value f.den).size ≤ _
    exact ⟨((Nat.size_le.mpr (value_lt f.num)).trans a).trans (Nat.le_succ _),
      ((Nat.size_le.mpr (value_lt f.den)).trans b).trans (Nat.le_succ _)⟩
  have decode : input.2≤PhysicalBinaryEdgeWire.decodeBudget H H :=
    (PhysicalBinaryEdgeWire.decode_paid D stored).trans (by
      unfold PhysicalBinaryEdgeWire.decodeBudget BinaryEdgeProjection.readbackBudget
      gcongr)
  have dimension : lineSize n≤lineCeiling H := by
    unfold lineSize lineCeiling
    rw [pow_two,mul_comm 2 H]
    gcongr
  have build : (lineWithCost G).2≤lineBudget (lineCeiling H) H (H+1) := by
    apply (line_paid G (Nat.le_add_left 1 H) widths).trans
    have length : G.demands.length≤H := by
      simpa only [G,input,PhysicalBinaryEdgeWire.decode_value,EncodedEdgeInput.decodeInput] using demands
    unfold lineBudget BinaryLineLabels.budget BinaryLineLabels.demandBudget BinaryLineLabels.assemblyBudget
    gcongr
  have select := MeasuredPairedCutSearch.run_paid (PhysicalPairedEdge.score (lineWithCost G).1.costs)
    (one n κ .mass source) (one n κ .size source) (modePaid .mass) (modePaid .size)
    (fun a b => (PhysicalPairedEdge.select_paid G (Nat.le_add_left 1 H) widths a b).trans
      (PhysicalPairedEdge.selectionBudget_mono size dimension le_rfl)) tape
  unfold pairedBudget
  change input.2+(lineWithCost G).2+
    (MeasuredPairedCutSearch.run (PhysicalPairedEdge.score (lineWithCost G).1.costs)
      (one n κ .mass source) (one n κ .size source) tape).2 ≤ _
  omega

set_option maxHeartbeats 650000 in
theorem work_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (run κ source tape).2≤p.eval (source.length+κ) := by
  obtain ⟨single,singlePaid⟩ := AddressedClosedChainWires.edge_polynomial
  refine ⟨AddressedCompactSourceInput.validationPolynomial+single+single+pairedBudget X+22,?_⟩
  intro κ source tape
  let x := source.length+κ
  have sourceLe : source.length≤x := Nat.le_add_right _ _
  have parse := (AddressedCompactSourceInput.edge_paid source).trans_eq
    (AddressedCompactSourceInput.validationPolynomial_eval source.length).symm
  have prepare := parse.trans (eval_mono AddressedCompactSourceInput.validationPolynomial sourceLe)
  have each (n : ℕ) (mode : ChargedVertexModes.Mode) (tape : Bits) :
      (one n κ mode source tape).2 ≤ single.eval x+4 := Nat.add_le_add_right (singlePaid κ mode source tape) 4
  have work {n : ℕ} (D : EncodedEdgeInput.Input n) (parsed : (AddressedCompactSourceInput.edge source).1=some ⟨n,D⟩) :
      (runOn κ D source tape).2 ≤ pairedBudget x+(single.eval x+4)+(single.eval x+4)+8 := by
    have known : (ChargedSourceAssembly.edge source).1=some ⟨n,D⟩ := by
      rw [AddressedCompactSourceInput.edge_value] at parsed
      simpa only [ChargedSourceAssembly.edge_value] using parsed
    obtain ⟨size,demands,fields⟩ := ChargedSourceAssembly.edge_dimensions known
    have fields' (q) (present : q ∈ D.costs.toList) : StoredBounded q x :=
      ⟨(fields q present).1.trans sourceLe,(fields q present).2.trans sourceLe⟩
    exact runOn_paid κ D source tape (size.trans sourceLe) (demands.trans sourceLe) fields' (each n)
  change (run κ source tape).2 ≤ (AddressedCompactSourceInput.validationPolynomial+single+single+pairedBudget X+22).eval x
  simp only [eval_add,pairedBudget_eval,eval_X,eval_ofNat]
  apply (Read.bind_bound prepare (fun ⟨n,D⟩ parsed => Nat.add_le_add_right (work D parsed) 6)).trans
  omega

end DirectedFlowCutGap.AddressedPairedEdge
