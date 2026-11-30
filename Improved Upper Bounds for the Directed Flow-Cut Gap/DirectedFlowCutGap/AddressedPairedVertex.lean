import DirectedFlowCutGap.AddressedClosedChainWires
import DirectedFlowCutGap.MeasuredPairedCutSearch
import DirectedFlowCutGap.PhysicalPairedVertex

/-! Run both compact original vertex entries on one literal tape, with a
paid choice at the original costs and the exact finite fair-tape law. -/
namespace DirectedFlowCutGap.AddressedPairedVertex

open BinaryArithmetic BinaryRational FiniteDrawTrees FiniteAmplification Polynomial
open PhysicalCoverAccess (Read)
open AddressedFractionalWires (VertexOutput observeVertex)
open MeasuredPairedCutSearch (unpack unpack_map)
open PhysicalIntegerRoundingCost (eval_mono)
open scoped NNReal

private def one (n κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    Read (EncodedVertexSolver.Output n × Bits) :=
  let out := AddressedClosedChainWires.vertex κ mode source tape
  (out.1.bind (unpack n),out.2+4)

attribute [local irreducible] PhysicalAmplifiedBinaryVertex.vertex PhysicalAmplifiedVertexSolver.vertex
  EncodedVertexAmplification.polynomialBitTree in
set_option maxHeartbeats 650000 in
private theorem one_observe {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (source tape : Bits) (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩) :
    (one n κ mode source tape).1=PairedCutSearch.observeTape
      (EncodedVertexAmplification.polynomialBitTree κ (BinaryFractionalGuesses.decodeInput D)
        (ChargedVertexModes.round n mode)) tape := by
  simp only [one,AddressedClosedChainWires.vertex_value,AddressedCompactFramedWires.vertex_value,
    AddressedCompactFullWires.vertex_value,AddressedCompactOriginalWires.vertex_value,AddressedPackedVertexWire.vertex_value,
    AddressedOriginalWires.vertex_value,PaidFramedVertexWire.vertex_value,PhysicalAmplifiedBinaryVertex.vertexWithCost,
    ChargedSourceAssembly.vertex_value,parsed,PhysicalVertexSolver.prepareOn,Option.bind_some,Option.map_map,
    Function.comp_def,observeVertex]
  let convert (x : EncodedVertexSolver.Output n × Bits) : VertexOutput := ⟨n,x⟩
  have combine : (((PhysicalAmplifiedBinaryVertex.vertex κ mode D tape).map PhysicalAmplifiedVertexSolver.Result.observe).map convert)=
      (PhysicalAmplifiedBinaryVertex.vertex κ mode D tape).map (fun r => (⟨n,r.observe⟩ : VertexOutput)) := by
    simp only [Option.map_map,Function.comp_def,convert]
  rw [← combine]
  rw [unpack_map,PhysicalAmplifiedBinaryVertex.vertex_observe]
  unfold PairedCutSearch.observeTape
  exact PhysicalAmplifiedVertexSolver.vertex_observe κ mode D tape

private def runOn {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source tape : Bits) :
    Read (EncodedVertexSolver.Output n × Bits) :=
  MeasuredPairedCutSearch.run (BinaryCutPriceSelection.cutScore D.costs)
    (one n κ .mass source) (one n κ .size source) tape

private theorem runOn_observe {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source tape : Bits)
    (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩) :
    (runOn κ D source tape).1=PairedCutSearch.observeTape (PhysicalPairedVertex.tree κ D) tape :=
  MeasuredPairedCutSearch.run_observe _ _ _ _ _
    (fun t => one_observe κ .mass D source t parsed) (fun t => one_observe κ .size D source t parsed) tape

def run (κ : ℕ) (source tape : Bits) : Read VertexOutput := do
  let ⟨n,D⟩ ← AddressedCompactSourceInput.vertex source
  let out := runOn κ D source tape
  (out.1.map (fun value => ⟨n,value⟩),out.2+6)

private theorem run_parsed {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source tape : Bits)
    (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩) :
    (run κ source tape).1=(runOn κ D source tape).1.map (fun value => ⟨n,value⟩) := by
  simp only [run,Read.bind_value,AddressedCompactSourceInput.vertex_value,parsed,Option.bind_some]

theorem run_observe {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source tape : Bits)
    (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩) :
    (run κ source tape).1=(PairedCutSearch.observeTape (PhysicalPairedVertex.tree κ D) tape).map
      (fun value => ⟨n,value⟩) := by
  rw [run_parsed κ D source tape parsed,runOn_observe κ D source tape parsed]

theorem complete {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source tape : Bits)
    (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩) (enough : PhysicalPairedVertex.tapeBudget κ D≤tape.length) :
    ∃ out used, (run κ source tape).1=some ⟨n,out,tape.drop used⟩ ∧
      used≤PhysicalPairedVertex.tapeBudget κ D ∧ EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) out := by
  obtain ⟨out,used,found,length,valid⟩ := MeasuredPairedCutSearch.complete (runOn κ D source)
    (PhysicalPairedVertex.tree κ D) (fun bits => runOn_observe κ D source bits parsed)
    (PhysicalPairedVertex.tree_within κ D) (PhysicalPairedVertex.tree_binary κ D)
    (fun _ => PhysicalPairedVertex.support_valid κ D) tape enough
  refine ⟨out,used,?_,length,valid⟩
  rw [run_parsed κ D source tape parsed,found,Option.map_some]

theorem cut {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source tape : Bits)
    (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩) (enough : PhysicalPairedVertex.tapeBudget κ D≤tape.length)
    (feasible : ∃ w : Fin n → ℝ≥0, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
      {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands}) :
    ∃ used mask, (run κ source tape).1=some ⟨n,.cut mask,tape.drop used⟩ ∧
      used ≤ PhysicalPairedVertex.tapeBudget κ D ∧
      IsIntegralCut (BinaryFractionalGuesses.decodeInput D).graph (EncodedUnitCostReplication.selectedSet mask)
        {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands} := by
  obtain ⟨out,used,found,bounded,valid⟩ := complete κ D source tape parsed enough
  cases out with
  | infeasible _ => exact (valid feasible).elim
  | invalid => exact valid.elim
  | cut mask => exact ⟨used,mask,found,bounded,valid⟩

def tapeOutput (n κ : ℕ) (source tape : Bits) : Option (EncodedVertexSolver.Output n) :=
  ((run κ source tape).1.bind (unpack n)).map Prod.fst

theorem fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source : Bits)
    (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map (tapeOutput n κ source)=
      (ideal (PhysicalPairedVertex.tree κ D)).map some := by
  have output (tape : Bits) : tapeOutput n κ source tape=(runOn κ D source tape).1.map Prod.fst := by
    unfold tapeOutput
    rw [run_parsed κ D source tape parsed,unpack_map]
  simp only [show tapeOutput n κ source=(fun tape => (runOn κ D source tape).1.map Prod.fst) from funext output]
  exact MeasuredPairedCutSearch.fairTape _ _ (fun bits => runOn_observe κ D source bits parsed)
    (PhysicalPairedVertex.tree_within κ D) (PhysicalPairedVertex.tree_binary κ D)

theorem approximation_uniform :
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧
      ∀ (n κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source : Bits) (w : Fin n → ℝ≥0),
        EncodedVertexInput.parse source=some ⟨n,D⟩ →
        let G := BinaryFractionalGuesses.decodeInput D
        IsFractionalCut G.graph w {d | d ∈ G.demands} →
        probability ((EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map (tapeOutput n κ source))
          (fun out => out.elim False (fun a =>
            C*min ((n : ℝ)^ε*(totalWeight w : ℝ)^(1/2 : ℝ)) ((n : ℝ)^(1/3+ε))*
              (weightedCost (EncodedVertexSolver.capacity G) w : ℝ) < EncodedVertexSolver.outputPrice G a)) ≤
          ((max 1 n : ℕ) : ℝ)^(-(κ : ℝ)) := by
  intro ε positive
  obtain ⟨C,Cpositive,bound⟩ := PhysicalPairedVertex.approximation_uniform ε positive
  refine ⟨C,Cpositive,?_⟩
  intro n κ D source w parsed G feasible
  rw [fairTape κ D source parsed,MeasuredPairedCutSearch.optional_probability]
  exact bound n κ D w feasible

private def choiceBudget {R : Type*} [Semiring R] (B : R) : R :=
  2*(B*(2048*((B+1)*(B+2)+1)^2+4)+1)+2048*(B*(B+2)+2)^2+8

private theorem choiceBudget_eval (B : Polynomial ℕ) (x : ℕ) :
    (choiceBudget B).eval x=choiceBudget (B.eval x) := by
  simp only [choiceBudget,eval_mul,eval_add,eval_pow,eval_ofNat,eval_one]

private theorem choice_paid {n H : ℕ} (D : BinaryFractionalGuesses.Input n) (size : n≤H)
    (fields : ∀ q ∈ D.costs.toList, StoredBounded q H) (a b : EncodedVertexSolver.Output n) :
    (PairedCutSearch.select (BinaryCutPriceSelection.cutScore D.costs) a b).2≤choiceBudget H := by
  have fits (i : Fin n) : StoredBounded (BinaryFractionalRows.get D.costs i) (H+1) := by
    have occurs : BinaryFractionalRows.get D.costs i ∈ D.costs.toList := by
      unfold BinaryFractionalRows.get
      rw [← Vector.getElem_toList]
      exact List.getElem_mem (l:=D.costs.toList) (by simp only [Vector.length_toList,i.isLt])
    exact ⟨(fields _ occurs).1.trans (Nat.le_succ _),(fields _ occurs).2.trans (Nat.le_succ _)⟩
  have localCost := PairedCutSearch.select_paid _
    (fun value => BinaryCutPriceSelection.cutScore_charge D.costs value (Nat.le_add_left 1 H) fits) a b
  have wordBound : n*(H+1+1)+1+1 ≤ H*(H+2)+2 := by
    change n*(H+2)+2 ≤ H*(H+2)+2
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ size) 2
  have sumBound : BinaryFractionalRows.sumBound n (H+1) ≤ BinaryFractionalRows.sumBound H (H+1) := by
    unfold BinaryFractionalRows.sumBound
    gcongr
  exact localCost.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 sumBound)
    (Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left wordBound 2))) 8)

set_option maxHeartbeats 650000 in
theorem work_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (run κ source tape).2≤p.eval (source.length+κ) := by
  obtain ⟨single,singlePaid⟩ := AddressedClosedChainWires.vertex_polynomial
  refine ⟨AddressedCompactSourceInput.validationPolynomial+single+single+choiceBudget X+22,?_⟩
  intro κ source tape
  let x := source.length+κ
  have sourceLe : source.length≤x := Nat.le_add_right _ _
  have parse := (AddressedCompactSourceInput.vertex_paid source).trans_eq
    (AddressedCompactSourceInput.validationPolynomial_eval source.length).symm
  have prepare := parse.trans (eval_mono AddressedCompactSourceInput.validationPolynomial sourceLe)
  have each (n : ℕ) (mode : ChargedVertexModes.Mode) (tape : Bits) :
      (one n κ mode source tape).2 ≤ single.eval x+4 :=
    Nat.add_le_add_right (singlePaid κ mode source tape) 4
  have work {n : ℕ} (D : BinaryFractionalGuesses.Input n)
      (parsed : (AddressedCompactSourceInput.vertex source).1=some ⟨n,D⟩) :
      (runOn κ D source tape).2 ≤ single.eval x+4+(single.eval x+4)+choiceBudget x+8 := by
    have known : (ChargedSourceAssembly.vertex source).1=some ⟨n,D⟩ := by
      rw [AddressedCompactSourceInput.vertex_value] at parsed
      simpa only [ChargedSourceAssembly.vertex_value] using parsed
    obtain ⟨size,_,fields⟩ := ChargedSourceAssembly.vertex_dimensions known
    have fields' (q) (present : q ∈ D.costs.toList) : StoredBounded q x :=
      ⟨(fields q present).1.trans sourceLe,(fields q present).2.trans sourceLe⟩
    exact MeasuredPairedCutSearch.run_paid _ _ _ (each n .mass) (each n .size)
      (choice_paid D (size.trans sourceLe) fields') tape
  change (run κ source tape).2 ≤ (AddressedCompactSourceInput.validationPolynomial+single+single+choiceBudget X+22).eval x
  simp only [eval_add,choiceBudget_eval,eval_X,eval_ofNat]
  apply (Read.bind_bound prepare (fun ⟨n,D⟩ parsed =>
    Nat.add_le_add_right (work D parsed) 6)).trans
  omega

end DirectedFlowCutGap.AddressedPairedVertex
