import DirectedFlowCutGap.MachineSolverClampedControls
import DirectedFlowCutGap.AddressedRowFramePairedWires
import DirectedFlowCutGap.AddressedPairedScore
import DirectedFlowCutGap.AddressedPairedPriceRows
import DirectedFlowCutGap.AddressedCompactFramedWires
import DirectedFlowCutGap.AddressedArithmeticRoundObservation
import DirectedFlowCutGap.AddressedArithmeticRecordedWork
import DirectedFlowCutGap.AddressedShortcutProjectionRounding
import DirectedFlowCutGap.AddressedSourceComparisonControls

/-! The original paired entries can use addressed storage for the samples
as well as for their cover rows. -/
namespace DirectedFlowCutGap.AddressedSampleFramePairedWires

open BinaryArithmetic BinaryRational Polynomial
open PhysicalCoverAccess (Read)
open AddressedFractionalEntry (VertexData EdgeData)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open AddressedRowClosurePairedWires (run run_accounted run_polynomial)
open PhysicalIntegerRoundingCost (eval_mono)

private abbrev ModeRun (Data Out : ℕ → Type) :=
  ∀ {n : ℕ}, ChargedVertexModes.Mode → Data n → Bits → Read (Out n × Bits)

private abbrev Price (Data Out : ℕ → Type) :=
  ∀ {n : ℕ}, Data n → Out n → Fraction × ℕ

private def paired {Data Out : ℕ → Type} (entry : Read (Σ n, Data n))
    (score : Price Data Out) (mode : ModeRun Data Out) (tape : Bits) : Read (Σ n, Out n × Bits) :=
  entry >>= fun ⟨n,data⟩ =>
    let result := MeasuredPairedCutSearch.run (score data) (mode .mass data) (mode .size data) tape
    (result.1.map (fun out => ⟨n,out⟩),result.2+6)

private theorem paired_refines {Data Out : ℕ → Type} (entry : Read (Σ n, Data n))
    (score : Price Data Out) (before after : ModeRun Data Out) (fee : ℕ) (tape : Bits)
    (each : ∀ (packet : Σ n, Data n), entry.1 = some packet → ∀ (mode : ChargedVertexModes.Mode) bits,
      (after mode packet.2 bits).1 = (before mode packet.2 bits).1 ∧
      (after mode packet.2 bits).2 ≤ (before mode packet.2 bits).2+fee) :
    (paired entry score after tape).1 = (paired entry score before tape).1 ∧
    (paired entry score after tape).2 ≤ (paired entry score before tape).2+fee+fee := by
  unfold paired
  change (Read.bind entry _).1 = (Read.bind entry _).1 ∧
    (Read.bind entry _).2 ≤ (Read.bind entry _).2+fee+fee
  cases found : entry.1 with
  | none =>
    simp only [Read.bind,found,true_and]
    omega
  | some packet =>
    obtain ⟨n,data⟩ := packet
    have metered := MeasuredPairedCutSearch.run_refines_with_work (score data)
      _ _ _ _ (P := fee) (Q := fee) (each ⟨n,data⟩ found .mass) (each ⟨n,data⟩ found .size) tape
    dsimp only at metered
    simp only [Read.bind,found]
    exact ⟨congrArg (Option.map _) metered.1,by omega⟩

private abbrev VertexAmplifier :=
  ∀ {n : ℕ}, ℕ → ChargedVertexModes.Mode → BinaryFractionalGuesses.Input n →
    PhysicalCoverReader.Plan n → Bits → Read (PhysicalAmplifiedVertexSolver.Result n)

private def vertexMode (amplify : VertexAmplifier) (κ : ℕ) : ModeRun VertexData EncodedVertexSolver.Output :=
  fun mode data tape =>
    let result := amplify κ mode data.1 data.2 tape
    (result.1.map PhysicalAmplifiedVertexSolver.Result.observe,result.2)

private def vertexPrice : Price VertexData EncodedVertexSolver.Output :=
  fun data => BinaryCutPriceSelection.cutScore data.1.costs

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  paired (AddressedBinaryPlanWires.vertexEntry source) vertexPrice
    (vertexMode (AddressedPlanAmplification.vertexWithAddressedSampleFrames run) κ) tape

set_option maxHeartbeats 1000000 in
theorem vertex_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertex κ source tape).1 = (AddressedRowFramePairedWires.vertex κ source tape).1 ∧
    (vertex κ source tape).2 ≤ (AddressedRowFramePairedWires.vertex κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q, works⟩ := AddressedPlanAmplification.vertexWithAddressedSampleFrames_refines
    run run_accounted run_polynomial
  refine ⟨q.comp PaidFramedVertexWire.vertexMeasureBound, ?_⟩
  intro κ source tape
  simp only [eval_comp]
  refine paired_refines (AddressedBinaryPlanWires.vertexEntry source) vertexPrice
    (vertexMode (AddressedPlanAmplification.vertexWithAddressedFrames run) κ)
    (vertexMode (AddressedPlanAmplification.vertexWithAddressedSampleFrames run) κ) _ tape ?_
  intro packet accepted mode bits
  rw [AddressedBinaryPlanWires.vertexEntry_value] at accepted
  cases parsed : EncodedVertexInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have bound := (works κ mode input.2 bits).2.trans (Nat.add_le_add_left
      (eval_mono q (PaidFramedVertexWire.vertexMeasure_le parsed κ)) _)
    exact ⟨congrArg (Option.map PhysicalAmplifiedVertexSolver.Result.observe) (works κ mode input.2 bits).1,bound⟩

open EncodedEdgeLineInput (Input lineSize)

private abbrev EdgeAmplifier :=
  ∀ {n : ℕ}, ℕ → Input n → ChargedVertexModes.Mode → BinaryFractionalGuesses.Input (lineSize n) →
    PhysicalCoverReader.Plan (lineSize n) → Bits → Read (PhysicalAmplifiedEdgeSolver.EdgeResult n)

private def edgeMode (amplify : EdgeAmplifier) (κ : ℕ) : ModeRun EdgeData EncodedEdgeSolver.Output :=
  fun mode data tape =>
    let result := amplify κ data.1 mode data.2.1 data.2.2 tape
    (result.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe,result.2)

private def edgePrice : Price EdgeData EncodedEdgeSolver.Output :=
  fun data => PhysicalPairedEdge.score data.2.1.costs

def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  paired (AddressedBinaryPlanWires.edgeEntry source) edgePrice
    (edgeMode (AddressedEdgeAmplification.edgeWithAddressedSampleFrames run) κ) tape

set_option maxHeartbeats 1000000 in
theorem edge_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edge κ source tape).1 = (AddressedRowFramePairedWires.edge κ source tape).1 ∧
    (edge κ source tape).2 ≤ (AddressedRowFramePairedWires.edge κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q, works⟩ := AddressedEdgeAmplification.edgeWithAddressedSampleFrames_refines
    run run_accounted run_polynomial
  let pad : Polynomial ℕ := 3*X+1
  refine ⟨q.comp pad, ?_⟩
  intro κ source tape
  simp only [eval_comp]
  refine paired_refines (AddressedBinaryPlanWires.edgeEntry source) edgePrice
    (edgeMode (AddressedEdgeAmplification.edgeWithAddressedFrames run) κ)
    (edgeMode (AddressedEdgeAmplification.edgeWithAddressedSampleFrames run) κ) _ tape ?_
  intro packet accepted mode bits
  rw [AddressedBinaryPlanWires.edgeEntry_value] at accepted
  cases parsed : EncodedEdgeInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    obtain ⟨m,D⟩ := input
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have found : (ChargedSourceAssembly.edge source).1 = some ⟨m,D⟩ := by
      rwa [ChargedSourceAssembly.edge_value]
    obtain ⟨dimension,demands,fields⟩ := ChargedSourceAssembly.edge_dimensions found
    let prices := EncodedEdgeInput.decodeInput D
    let width := source.length+1
    have fits (u v : Fin m) : prices.costs[u.val][v.val].num.size ≤ width ∧
        prices.costs[u.val][v.val].den.size ≤ width := by
      simpa only [PhysicalBinaryEdgeWire.decode_value] using PaidDirectEdgeWire.decoded_price_widths D fields u v
    have allowance : m+prices.demands.length+width+κ ≤ pad.eval (source.length+κ) := by
      change m+D.demands.length+(source.length+1)+κ ≤ _
      simp only [pad,eval_add,eval_mul,eval_ofNat,eval_one,eval_X]
      omega
    have result := works κ prices mode bits (show 1 ≤ width by exact Nat.le_add_left _ _) fits
    dsimp only at result
    rw [PhysicalAmplifiedBinaryEdge.line_value] at result
    exact ⟨congrArg (Option.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe) result.1,
      result.2.trans (Nat.add_le_add_left (eval_mono q allowance) _)⟩

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertex κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p, old⟩ := AddressedRowFramePairedWires.vertex_polynomial
  obtain ⟨q, new⟩ := vertex_refines
  refine ⟨p+q+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  have before := old κ source tape
  have after := (new κ source tape).2
  omega

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edge κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p, old⟩ := AddressedRowFramePairedWires.edge_polynomial
  obtain ⟨q, new⟩ := edge_refines
  refine ⟨p+q+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  have before := old κ source tape
  have after := (new κ source tape).2
  omega


open AddressedBinaryPlanWires (vertexEntry edgeEntry vertexEntry_value edgeEntry_value)
open EncodedEdgeLineInput (lineInput lineInput_cost_width)

private def vertexBudget {R : Type*} [Semiring R] (length : R) : R :=
  AddressedCutPrices.budget length length

private def edgeBudget {R : Type*} [Semiring R] (length : R) : R :=
  AddressedCutPrices.budget (length*2+length*length) (length+1)

private theorem vertexFields {n : ℕ} (data : VertexData n) (source : Bits)
    (found : (vertexEntry source).1 = some ⟨n, data⟩) :
    n ≤ source.length ∧ ∀ i, StoredBounded (BinaryFractionalRows.get data.1.costs i) source.length := by
  rw [vertexEntry_value] at found
  obtain ⟨⟨m, input⟩, parsed, matched⟩ := Option.map_eq_some_iff.mp found
  change (⟨m, input, PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput input).1⟩ :
    Σ a, VertexData a) = ⟨n, data⟩ at matched
  cases matched
  have read : (ChargedSourceAssembly.vertex source).1 = some ⟨n, input⟩ :=
    (ChargedSourceAssembly.vertex_value source).trans parsed
  obtain ⟨size, _, fields⟩ := ChargedSourceAssembly.vertex_dimensions read
  refine ⟨size, fun i => fields _ ?_⟩
  change input.costs[i.val] ∈ input.costs.toList
  have fit : i.val < input.costs.toList.length := by simp only [Vector.length_toList, i.isLt]
  simpa only [Vector.getElem_toList] using List.getElem_mem fit

private theorem edgeFields {n : ℕ} (data : EdgeData n) (source : Bits)
    (found : (edgeEntry source).1 = some ⟨n, data⟩) :
    n ≤ source.length ∧ ∀ i, StoredBounded (BinaryFractionalRows.get data.2.1.costs i) (source.length+1) := by
  rw [edgeEntry_value] at found
  obtain ⟨⟨m, input⟩, parsed, matched⟩ := Option.map_eq_some_iff.mp found
  let raw := EncodedEdgeInput.decodeInput input
  let line := PhysicalEdgeSolver.binaryLineInput raw
  change (⟨m, raw, line, PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1⟩ :
    Σ a, EdgeData a) = ⟨n, data⟩ at matched
  cases matched
  have read : (ChargedSourceAssembly.edge source).1 = some ⟨n, input⟩ :=
    (ChargedSourceAssembly.edge_value source).trans parsed
  obtain ⟨size, _, fields⟩ := ChargedSourceAssembly.edge_dimensions read
  have widths (u v : Fin n) : raw.costs[u.val][v.val].num.size ≤ source.length+1 ∧
      raw.costs[u.val][v.val].den.size ≤ source.length+1 := by
    simpa only [raw, PhysicalBinaryEdgeWire.decode_value] using
      PaidDirectEdgeWire.decoded_price_widths input fields u v
  refine ⟨size, fun i => ?_⟩
  simp only [line, PhysicalEdgeSolver.binaryLineInput, BinaryFractionalRows.get, Vector.getElem_map]
  let price := (lineInput raw).costs[i.val]
  change price.num.bits.length ≤ _ ∧ price.den.bits.length ≤ _
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact lineInput_cost_width raw (by omega) widths i

private theorem paired_score_refines {Data Out : ℕ → Type} (entry : Read (Σ n, Data n))
    (prior next : Price Data Out) (round : ModeRun Data Out) (fee : ℕ) (tape : Bits)
    (each : ∀ (packet : Σ n, Data n), entry.1 = some packet → ∀ out,
      (next packet.2 out).1 = (prior packet.2 out).1 ∧
      (next packet.2 out).2 ≤ (prior packet.2 out).2 + fee) :
    (paired entry next round tape).1 = (paired entry prior round tape).1 ∧
    (paired entry next round tape).2 ≤ (paired entry prior round tape).2 + fee + fee := by
  unfold paired
  change (Read.bind entry _).1 = (Read.bind entry _).1 ∧
    (Read.bind entry _).2 ≤ (Read.bind entry _).2 + fee + fee
  cases found : entry.1 with
  | none =>
    simp only [Read.bind,found,true_and]
    omega
  | some packet =>
    obtain ⟨n,data⟩ := packet
    have compared := AddressedPairedScore.run_refines (next data) (prior data) fee
      (fun out => (each ⟨n,data⟩ found out).1) (fun out => (each ⟨n,data⟩ found out).2)
      (round .mass data) (round .size data) tape
    simp only [Read.bind,found]
    exact ⟨congrArg (Option.map _) compared.1, by omega⟩

def vertexWithAddressedScore (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  paired (vertexEntry source) (fun data => AddressedPairedScore.vertexScore data.1.costs)
    (vertexMode (AddressedPlanAmplification.vertexWithAddressedSampleFrames run) κ) tape

def edgeWithAddressedScore (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  paired (edgeEntry source) (fun data => AddressedPairedScore.edgeScore data.2.1.costs)
    (edgeMode (AddressedEdgeAmplification.edgeWithAddressedSampleFrames run) κ) tape

theorem vertexWithAddressedScore_refines (κ : ℕ) (source tape : Bits) :
    (vertexWithAddressedScore κ source tape).1 = (vertex κ source tape).1 ∧
    (vertexWithAddressedScore κ source tape).2 ≤ (vertex κ source tape).2 +
      vertexBudget source.length + vertexBudget source.length := by
  refine paired_score_refines (vertexEntry source) vertexPrice _ _ _ tape ?_
  intro ⟨n,data⟩ found out
  obtain ⟨size,fields⟩ := vertexFields data source found
  obtain ⟨same,paid⟩ := AddressedPairedScore.vertexScore_refines data.1.costs out fields
  exact ⟨same, paid.trans (Nat.add_le_add_left (AddressedCutPrices.budget_mono size le_rfl) _)⟩

theorem edgeWithAddressedScore_refines (κ : ℕ) (source tape : Bits) :
    (edgeWithAddressedScore κ source tape).1 = (edge κ source tape).1 ∧
    (edgeWithAddressedScore κ source tape).2 ≤ (edge κ source tape).2 +
      edgeBudget source.length + edgeBudget source.length := by
  refine paired_score_refines (edgeEntry source) edgePrice _ _ _ tape ?_
  intro ⟨n,data⟩ found out
  obtain ⟨size,fields⟩ := edgeFields data source found
  obtain ⟨same,paid⟩ := AddressedPairedScore.edgeScore_refines data.2.1.costs out fields
  have lineSize_le : lineSize n ≤ source.length*2+source.length*source.length :=
    Nat.add_le_add (Nat.mul_le_mul_right 2 size) (Nat.mul_le_mul size size)
  exact ⟨same, paid.trans (Nat.add_le_add_left (AddressedCutPrices.budget_mono lineSize_le le_rfl) _)⟩

private theorem recordedWork {solver prior : ℕ → Bits → Bits → ℕ} (cap : Polynomial ℕ)
    (bounds : ∀ κ source tape, solver κ source tape ≤
      prior κ source tape + cap.eval source.length + cap.eval source.length)
    (previous : ∃ p : Polynomial ℕ, ∀ κ source tape, prior κ source tape ≤ p.eval (source.length+κ)) :
    ∃ p : Polynomial ℕ, ∀ κ source tape, solver κ source tape ≤ p.eval (source.length+κ) := by
  obtain ⟨p,paid⟩ := previous
  refine ⟨p+cap+cap, fun κ source tape => ?_⟩
  simp only [eval_add]
  have fee := eval_mono cap (Nat.le_add_right source.length κ)
  exact (bounds κ source tape).trans (Nat.add_le_add (Nat.add_le_add (paid κ source tape) fee) fee)

theorem vertexWithAddressedScore_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithAddressedScore κ source tape).2 ≤ p.eval (source.length+κ) := by
  apply recordedWork (vertexBudget X) _ vertex_polynomial
  intro κ source tape
  simpa only [vertexBudget, AddressedCutPrices.budget_eval, eval_X]
    using (vertexWithAddressedScore_refines κ source tape).2

theorem edgeWithAddressedScore_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithAddressedScore κ source tape).2 ≤ p.eval (source.length+κ) := by
  apply recordedWork (edgeBudget X) _ edge_polynomial
  intro κ source tape
  simpa only [edgeBudget, AddressedCutPrices.budget_eval, eval_X, eval_mul, eval_add, eval_one, eval_ofNat]
    using (edgeWithAddressedScore_refines κ source tape).2

theorem vertexWithAddressedScore_value (κ : ℕ) (source tape : Bits) :
    (vertexWithAddressedScore κ source tape).1 = (AddressedBinaryPairedWires.vertex κ source tape).1 := by
  obtain ⟨_,sample⟩ := vertex_refines
  calc
    _ = (vertex κ source tape).1 := (vertexWithAddressedScore_refines κ source tape).1
    _ = (AddressedRowFramePairedWires.vertex κ source tape).1 := (sample κ source tape).1
    _ = (AddressedRowClosurePairedWires.vertex κ source tape).1 :=
      AddressedRowFramePairedWires.vertex_value κ source tape
    _ = (AddressedSurvivorPairedWires.vertex κ source tape).1 :=
      AddressedReplicaPairedWires.vertexUsing_value run AddressedRowClosurePairedWires.run_observe
        run_accounted run_polynomial κ source tape
    _ = _ := AddressedSurvivorPairedWires.vertex_value κ source tape

theorem edgeWithAddressedScore_value (κ : ℕ) (source tape : Bits) :
    (edgeWithAddressedScore κ source tape).1 = (AddressedBinaryPairedWires.edge κ source tape).1 := by
  obtain ⟨_,sample⟩ := edge_refines
  calc
    _ = (edge κ source tape).1 := (edgeWithAddressedScore_refines κ source tape).1
    _ = (AddressedRowFramePairedWires.edge κ source tape).1 := (sample κ source tape).1
    _ = (AddressedRowClosurePairedWires.edge κ source tape).1 :=
      AddressedRowFramePairedWires.edge_value κ source tape
    _ = (AddressedSurvivorPairedWires.edge κ source tape).1 :=
      AddressedReplicaPairedWires.edgeUsing_value run AddressedRowClosurePairedWires.run_observe
        run_accounted run_polynomial κ source tape
    _ = _ := AddressedSurvivorPairedWires.edge_value κ source tape

theorem vertexWithAddressedScore_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithAddressedScore κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  simpa only [vertexWithAddressedScore_value] using AddressedBinaryPairedWires.vertex_fairTape κ D source parsed

theorem edgeWithAddressedScore_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithAddressedScore κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  simpa only [edgeWithAddressedScore_value] using AddressedBinaryPairedWires.edge_fairTape κ D source parsed

def vertexWithDirectSampleStorage (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  paired (vertexEntry source) (fun data => AddressedPairedScore.vertexScore data.1.costs)
    (vertexMode (AddressedPlanAmplification.vertexWithDirectSampleStorage run) κ) tape

set_option maxHeartbeats 1000000 in
theorem vertexWithDirectSampleStorage_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithDirectSampleStorage κ source tape).1 = (vertexWithAddressedScore κ source tape).1 ∧
    (vertexWithDirectSampleStorage κ source tape).2 ≤ (vertexWithAddressedScore κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q, works⟩ := AddressedPlanAmplification.vertexWithDirectSampleStorage_refines
    run run_accounted run_polynomial
  refine ⟨q.comp PaidFramedVertexWire.vertexMeasureBound, ?_⟩
  intro κ source tape
  simp only [eval_comp]
  refine paired_refines (AddressedBinaryPlanWires.vertexEntry source) (fun data => AddressedPairedScore.vertexScore data.1.costs)
    (vertexMode (AddressedPlanAmplification.vertexWithAddressedSampleFrames run) κ)
    (vertexMode (AddressedPlanAmplification.vertexWithDirectSampleStorage run) κ) _ tape ?_
  intro packet accepted mode bits
  rw [AddressedBinaryPlanWires.vertexEntry_value] at accepted
  cases parsed : EncodedVertexInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have bound := (works κ mode input.2 bits).2.trans (Nat.add_le_add_left
      (eval_mono q (PaidFramedVertexWire.vertexMeasure_le parsed κ)) _)
    exact ⟨congrArg (Option.map PhysicalAmplifiedVertexSolver.Result.observe) (works κ mode input.2 bits).1,bound⟩

theorem vertexWithDirectSampleStorage_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithDirectSampleStorage κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p, old⟩ := vertexWithAddressedScore_polynomial
  obtain ⟨q, new⟩ := vertexWithDirectSampleStorage_refines
  refine ⟨p+q+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  have before := old κ source tape
  have after := (new κ source tape).2
  omega

theorem vertexWithDirectSampleStorage_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithDirectSampleStorage κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  obtain ⟨_, compared⟩ := vertexWithDirectSampleStorage_refines
  have equal (bits : Bits) := (compared κ source bits).1
  simpa only [equal] using vertexWithAddressedScore_fairTape κ D source parsed

def edgeWithDirectSampleStorage (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  paired (edgeEntry source) (fun data => AddressedPairedScore.edgeScore data.2.1.costs)
    (edgeMode (AddressedEdgeAmplification.edgeWithDirectSampleStorage run) κ) tape

set_option maxHeartbeats 1000000 in
theorem edgeWithDirectSampleStorage_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithDirectSampleStorage κ source tape).1 = (edgeWithAddressedScore κ source tape).1 ∧
    (edgeWithDirectSampleStorage κ source tape).2 ≤ (edgeWithAddressedScore κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q, works⟩ := AddressedEdgeAmplification.edgeWithDirectSampleStorage_refines
    run run_accounted run_polynomial
  let pad : Polynomial ℕ := 3*X+1
  refine ⟨q.comp pad, ?_⟩
  intro κ source tape
  simp only [eval_comp]
  refine paired_refines (AddressedBinaryPlanWires.edgeEntry source) (fun data => AddressedPairedScore.edgeScore data.2.1.costs)
    (edgeMode (AddressedEdgeAmplification.edgeWithAddressedSampleFrames run) κ)
    (edgeMode (AddressedEdgeAmplification.edgeWithDirectSampleStorage run) κ) _ tape ?_
  intro packet accepted mode bits
  rw [AddressedBinaryPlanWires.edgeEntry_value] at accepted
  cases parsed : EncodedEdgeInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    obtain ⟨m,D⟩ := input
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have found : (ChargedSourceAssembly.edge source).1 = some ⟨m,D⟩ := by
      rwa [ChargedSourceAssembly.edge_value]
    obtain ⟨dimension,demands,fields⟩ := ChargedSourceAssembly.edge_dimensions found
    let prices := EncodedEdgeInput.decodeInput D
    let width := source.length+1
    have fits (u v : Fin m) : prices.costs[u.val][v.val].num.size ≤ width ∧
        prices.costs[u.val][v.val].den.size ≤ width := by
      simpa only [PhysicalBinaryEdgeWire.decode_value] using PaidDirectEdgeWire.decoded_price_widths D fields u v
    have allowance : m+prices.demands.length+width+κ ≤ pad.eval (source.length+κ) := by
      change m+D.demands.length+(source.length+1)+κ ≤ _
      simp only [pad,eval_add,eval_mul,eval_ofNat,eval_one,eval_X]
      omega
    have result := works κ prices mode bits (show 1 ≤ width by exact Nat.le_add_left _ _) fits
    dsimp only at result
    rw [PhysicalAmplifiedBinaryEdge.line_value] at result
    exact ⟨congrArg (Option.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe) result.1,
      result.2.trans (Nat.add_le_add_left (eval_mono q allowance) _)⟩

theorem edgeWithDirectSampleStorage_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithDirectSampleStorage κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p, old⟩ := edgeWithAddressedScore_polynomial
  obtain ⟨q, new⟩ := edgeWithDirectSampleStorage_refines
  refine ⟨p+q+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  have before := old κ source tape
  have after := (new κ source tape).2
  omega

theorem edgeWithDirectSampleStorage_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithDirectSampleStorage κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  obtain ⟨_, compared⟩ := edgeWithDirectSampleStorage_refines
  have equal (bits : Bits) := (compared κ source bits).1
  simpa only [equal] using edgeWithAddressedScore_fairTape κ D source parsed

def vertexWithLiveSampleStorage (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  paired (vertexEntry source) (fun data => AddressedPairedScore.vertexScore data.1.costs)
    (vertexMode (AddressedPlanAmplification.vertexWithLiveSampleStorage run) κ) tape

set_option maxHeartbeats 1000000 in
theorem vertexWithLiveSampleStorage_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithLiveSampleStorage κ source tape).1 = (vertexWithAddressedScore κ source tape).1 ∧
    (vertexWithLiveSampleStorage κ source tape).2 ≤ (vertexWithAddressedScore κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q, works⟩ := AddressedPlanAmplification.vertexWithLiveSampleStorage_refines
    run run_accounted run_polynomial
  refine ⟨q.comp PaidFramedVertexWire.vertexMeasureBound, ?_⟩
  intro κ source tape
  simp only [eval_comp]
  refine paired_refines (AddressedBinaryPlanWires.vertexEntry source) (fun data => AddressedPairedScore.vertexScore data.1.costs)
    (vertexMode (AddressedPlanAmplification.vertexWithAddressedSampleFrames run) κ)
    (vertexMode (AddressedPlanAmplification.vertexWithLiveSampleStorage run) κ) _ tape ?_
  intro packet accepted mode bits
  rw [AddressedBinaryPlanWires.vertexEntry_value] at accepted
  cases parsed : EncodedVertexInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have bound := (works κ mode input.2 bits).2.trans (Nat.add_le_add_left
      (eval_mono q (PaidFramedVertexWire.vertexMeasure_le parsed κ)) _)
    exact ⟨congrArg (Option.map PhysicalAmplifiedVertexSolver.Result.observe) (works κ mode input.2 bits).1,bound⟩

theorem vertexWithLiveSampleStorage_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithLiveSampleStorage κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p, old⟩ := vertexWithAddressedScore_polynomial
  obtain ⟨q, new⟩ := vertexWithLiveSampleStorage_refines
  refine ⟨p+q+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  have before := old κ source tape
  have after := (new κ source tape).2
  omega

theorem vertexWithLiveSampleStorage_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithLiveSampleStorage κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  obtain ⟨_, compared⟩ := vertexWithLiveSampleStorage_refines
  have equal (bits : Bits) := (compared κ source bits).1
  simpa only [equal] using vertexWithAddressedScore_fairTape κ D source parsed

def edgeWithLiveSampleStorage (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  paired (edgeEntry source) (fun data => AddressedPairedScore.edgeScore data.2.1.costs)
    (edgeMode (AddressedEdgeAmplification.edgeWithLiveSampleStorage run) κ) tape

set_option maxHeartbeats 1000000 in
theorem edgeWithLiveSampleStorage_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithLiveSampleStorage κ source tape).1 = (edgeWithAddressedScore κ source tape).1 ∧
    (edgeWithLiveSampleStorage κ source tape).2 ≤ (edgeWithAddressedScore κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q, works⟩ := AddressedEdgeAmplification.edgeWithLiveSampleStorage_refines
    run run_accounted run_polynomial
  let pad : Polynomial ℕ := 3*X+1
  refine ⟨q.comp pad, ?_⟩
  intro κ source tape
  simp only [eval_comp]
  refine paired_refines (AddressedBinaryPlanWires.edgeEntry source) (fun data => AddressedPairedScore.edgeScore data.2.1.costs)
    (edgeMode (AddressedEdgeAmplification.edgeWithAddressedSampleFrames run) κ)
    (edgeMode (AddressedEdgeAmplification.edgeWithLiveSampleStorage run) κ) _ tape ?_
  intro packet accepted mode bits
  rw [AddressedBinaryPlanWires.edgeEntry_value] at accepted
  cases parsed : EncodedEdgeInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    obtain ⟨m,D⟩ := input
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have found : (ChargedSourceAssembly.edge source).1 = some ⟨m,D⟩ := by
      rwa [ChargedSourceAssembly.edge_value]
    obtain ⟨dimension,demands,fields⟩ := ChargedSourceAssembly.edge_dimensions found
    let prices := EncodedEdgeInput.decodeInput D
    let width := source.length+1
    have fits (u v : Fin m) : prices.costs[u.val][v.val].num.size ≤ width ∧
        prices.costs[u.val][v.val].den.size ≤ width := by
      simpa only [PhysicalBinaryEdgeWire.decode_value] using PaidDirectEdgeWire.decoded_price_widths D fields u v
    have allowance : m+prices.demands.length+width+κ ≤ pad.eval (source.length+κ) := by
      change m+D.demands.length+(source.length+1)+κ ≤ _
      simp only [pad,eval_add,eval_mul,eval_ofNat,eval_one,eval_X]
      omega
    have result := works κ prices mode bits (show 1 ≤ width by exact Nat.le_add_left _ _) fits
    dsimp only at result
    rw [PhysicalAmplifiedBinaryEdge.line_value] at result
    exact ⟨congrArg (Option.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe) result.1,
      result.2.trans (Nat.add_le_add_left (eval_mono q allowance) _)⟩

theorem edgeWithLiveSampleStorage_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithLiveSampleStorage κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p, old⟩ := edgeWithAddressedScore_polynomial
  obtain ⟨q, new⟩ := edgeWithLiveSampleStorage_refines
  refine ⟨p+q+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  have before := old κ source tape
  have after := (new κ source tape).2
  omega

theorem edgeWithLiveSampleStorage_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithLiveSampleStorage κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  obtain ⟨_, compared⟩ := edgeWithLiveSampleStorage_refines
  have equal (bits : Bits) := (compared κ source bits).1
  simpa only [equal] using edgeWithAddressedScore_fairTape κ D source parsed

def vertexWithSharedLiveStorage (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  paired (vertexEntry source) (fun data => AddressedPairedScore.vertexScore data.1.costs)
    (vertexMode (AddressedPlanAmplification.vertexWithSharedLiveStorage run) κ) tape

set_option maxHeartbeats 1000000 in
theorem vertexWithSharedLiveStorage_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithSharedLiveStorage κ source tape).1 = (vertexWithLiveSampleStorage κ source tape).1 ∧
    (vertexWithSharedLiveStorage κ source tape).2 ≤ (vertexWithLiveSampleStorage κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q, works⟩ := AddressedPlanAmplification.vertexWithSharedLiveStorage_refines
    run run_accounted run_polynomial
  refine ⟨q.comp PaidFramedVertexWire.vertexMeasureBound, ?_⟩
  intro κ source tape
  simp only [eval_comp]
  refine paired_refines (AddressedBinaryPlanWires.vertexEntry source) (fun data => AddressedPairedScore.vertexScore data.1.costs)
    (vertexMode (AddressedPlanAmplification.vertexWithLiveSampleStorage run) κ)
    (vertexMode (AddressedPlanAmplification.vertexWithSharedLiveStorage run) κ) _ tape ?_
  intro packet accepted mode bits
  rw [AddressedBinaryPlanWires.vertexEntry_value] at accepted
  cases parsed : EncodedVertexInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have bound := (works κ mode input.2 bits).2.trans (Nat.add_le_add_left
      (eval_mono q (PaidFramedVertexWire.vertexMeasure_le parsed κ)) _)
    exact ⟨congrArg (Option.map PhysicalAmplifiedVertexSolver.Result.observe) (works κ mode input.2 bits).1,bound⟩

theorem vertexWithSharedLiveStorage_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithSharedLiveStorage κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p, old⟩ := vertexWithLiveSampleStorage_polynomial
  obtain ⟨q, new⟩ := vertexWithSharedLiveStorage_refines
  refine ⟨p+q+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  have before := old κ source tape
  have after := (new κ source tape).2
  omega

theorem vertexWithSharedLiveStorage_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithSharedLiveStorage κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  obtain ⟨_, compared⟩ := vertexWithSharedLiveStorage_refines
  have equal (bits : Bits) := (compared κ source bits).1
  simpa only [equal] using vertexWithLiveSampleStorage_fairTape κ D source parsed

def edgeWithSharedLiveStorage (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  paired (edgeEntry source) (fun data => AddressedPairedScore.edgeScore data.2.1.costs)
    (edgeMode (AddressedEdgeAmplification.edgeWithSharedLiveStorage run) κ) tape

set_option maxHeartbeats 1000000 in
theorem edgeWithSharedLiveStorage_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithSharedLiveStorage κ source tape).1 = (edgeWithLiveSampleStorage κ source tape).1 ∧
    (edgeWithSharedLiveStorage κ source tape).2 ≤ (edgeWithLiveSampleStorage κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q, works⟩ := AddressedEdgeAmplification.edgeWithSharedLiveStorage_refines
    run run_accounted run_polynomial
  let pad : Polynomial ℕ := 3*X+1
  refine ⟨q.comp pad, ?_⟩
  intro κ source tape
  simp only [eval_comp]
  refine paired_refines (AddressedBinaryPlanWires.edgeEntry source) (fun data => AddressedPairedScore.edgeScore data.2.1.costs)
    (edgeMode (AddressedEdgeAmplification.edgeWithLiveSampleStorage run) κ)
    (edgeMode (AddressedEdgeAmplification.edgeWithSharedLiveStorage run) κ) _ tape ?_
  intro packet accepted mode bits
  rw [AddressedBinaryPlanWires.edgeEntry_value] at accepted
  cases parsed : EncodedEdgeInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    obtain ⟨m,D⟩ := input
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have found : (ChargedSourceAssembly.edge source).1 = some ⟨m,D⟩ := by
      rwa [ChargedSourceAssembly.edge_value]
    obtain ⟨dimension,demands,fields⟩ := ChargedSourceAssembly.edge_dimensions found
    let prices := EncodedEdgeInput.decodeInput D
    let width := source.length+1
    have fits (u v : Fin m) : prices.costs[u.val][v.val].num.size ≤ width ∧
        prices.costs[u.val][v.val].den.size ≤ width := by
      simpa only [PhysicalBinaryEdgeWire.decode_value] using PaidDirectEdgeWire.decoded_price_widths D fields u v
    have allowance : m+prices.demands.length+width+κ ≤ pad.eval (source.length+κ) := by
      change m+D.demands.length+(source.length+1)+κ ≤ _
      simp only [pad,eval_add,eval_mul,eval_ofNat,eval_one,eval_X]
      omega
    have result := works κ prices mode bits (show 1 ≤ width by exact Nat.le_add_left _ _) fits
    dsimp only at result
    rw [PhysicalAmplifiedBinaryEdge.line_value] at result
    exact ⟨congrArg (Option.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe) result.1,
      result.2.trans (Nat.add_le_add_left (eval_mono q allowance) _)⟩

theorem edgeWithSharedLiveStorage_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithSharedLiveStorage κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p, old⟩ := edgeWithLiveSampleStorage_polynomial
  obtain ⟨q, new⟩ := edgeWithSharedLiveStorage_refines
  refine ⟨p+q+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  have before := old κ source tape
  have after := (new κ source tape).2
  omega

theorem edgeWithSharedLiveStorage_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithSharedLiveStorage κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  obtain ⟨_, compared⟩ := edgeWithSharedLiveStorage_refines
  have equal (bits : Bits) := (compared κ source bits).1
  simpa only [equal] using edgeWithLiveSampleStorage_fairTape κ D source parsed

def vertexWithChargedSampleReadback (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  paired (vertexEntry source) (fun data => AddressedPairedScore.vertexScore data.1.costs)
    (vertexMode (AddressedPlanAmplification.vertexWithChargedSampleReadback run) κ) tape

set_option maxHeartbeats 1000000 in
theorem vertexWithChargedSampleReadback_refines (κ : ℕ) (source tape : Bits) :
    let fee := AddressedPlanAmplification.sampleReadbackEnvelope.eval (source.length+κ)
    (vertexWithChargedSampleReadback κ source tape).1 = (vertexWithSharedLiveStorage κ source tape).1 ∧
    (vertexWithChargedSampleReadback κ source tape).2 ≤ (vertexWithSharedLiveStorage κ source tape).2+fee+fee := by
  refine paired_refines (AddressedBinaryPlanWires.vertexEntry source)
    (fun data => AddressedPairedScore.vertexScore data.1.costs)
    (vertexMode (AddressedPlanAmplification.vertexWithSharedLiveStorage run) κ)
    (vertexMode (AddressedPlanAmplification.vertexWithChargedSampleReadback run) κ) _ tape ?_
  intro packet accepted mode bits
  rw [AddressedBinaryPlanWires.vertexEntry_value] at accepted
  cases parsed : EncodedVertexInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    obtain ⟨n,D⟩ := input
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have found : (ChargedSourceAssembly.vertex source).1 = some ⟨n,D⟩ := by
      rwa [ChargedSourceAssembly.vertex_value]
    have dimension := (ChargedSourceAssembly.vertex_dimensions found).1
    have allowance : n+κ ≤ source.length+κ := Nat.add_le_add_right dimension κ
    have exactRun := AddressedPlanAmplification.vertexWithChargedSampleReadback_refines run κ mode D
      (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) bits
    exact ⟨congrArg (Option.map PhysicalAmplifiedVertexSolver.Result.observe) exactRun.1,
      exactRun.2.trans (Nat.add_le_add_left (eval_mono _ allowance) _)⟩

theorem vertexWithChargedSampleReadback_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithChargedSampleReadback κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p, old⟩ := vertexWithSharedLiveStorage_polynomial
  let q := AddressedPlanAmplification.sampleReadbackEnvelope
  refine ⟨p+q+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  exact (vertexWithChargedSampleReadback_refines κ source tape).2.trans
    (Nat.add_le_add_right (Nat.add_le_add_right (old κ source tape) _) _)

theorem vertexWithChargedSampleReadback_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithChargedSampleReadback κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  have equal (bits : Bits) := (vertexWithChargedSampleReadback_refines κ source bits).1
  simpa only [equal] using vertexWithSharedLiveStorage_fairTape κ D source parsed

def edgeWithChargedSampleReadback (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  paired (edgeEntry source) (fun data => AddressedPairedScore.edgeScore data.2.1.costs)
    (edgeMode (AddressedEdgeAmplification.edgeWithChargedSampleReadback run) κ) tape

set_option maxHeartbeats 1000000 in
theorem edgeWithChargedSampleReadback_refines (κ : ℕ) (source tape : Bits) :
    let fee := AddressedPlanAmplification.sampleReadbackEnvelope.eval (source.length+κ)
    (edgeWithChargedSampleReadback κ source tape).1 = (edgeWithSharedLiveStorage κ source tape).1 ∧
    (edgeWithChargedSampleReadback κ source tape).2 ≤ (edgeWithSharedLiveStorage κ source tape).2+fee+fee := by
  refine paired_refines (AddressedBinaryPlanWires.edgeEntry source)
    (fun data => AddressedPairedScore.edgeScore data.2.1.costs)
    (edgeMode (AddressedEdgeAmplification.edgeWithSharedLiveStorage run) κ)
    (edgeMode (AddressedEdgeAmplification.edgeWithChargedSampleReadback run) κ) _ tape ?_
  intro packet accepted mode bits
  rw [AddressedBinaryPlanWires.edgeEntry_value] at accepted
  cases parsed : EncodedEdgeInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    obtain ⟨n,D⟩ := input
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have found : (ChargedSourceAssembly.edge source).1 = some ⟨n,D⟩ := by
      rwa [ChargedSourceAssembly.edge_value]
    have dimension := (ChargedSourceAssembly.edge_dimensions found).1
    have allowance : n+κ ≤ source.length+κ := Nat.add_le_add_right dimension κ
    let prices := EncodedEdgeInput.decodeInput D
    let line := (PhysicalAmplifiedBinaryEdge.lineWithCost prices).1
    have exactRun := AddressedEdgeAmplification.edgeWithChargedSampleReadback_refines run κ prices mode line
      (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1) bits
    dsimp only [line] at exactRun
    rw [PhysicalAmplifiedBinaryEdge.line_value] at exactRun
    exact ⟨congrArg (Option.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe) exactRun.1,
      exactRun.2.trans (Nat.add_le_add_left (eval_mono _ allowance) _)⟩

theorem edgeWithChargedSampleReadback_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithChargedSampleReadback κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p, old⟩ := edgeWithSharedLiveStorage_polynomial
  let q := AddressedPlanAmplification.sampleReadbackEnvelope
  refine ⟨p+q+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  exact (edgeWithChargedSampleReadback_refines κ source tape).2.trans
    (Nat.add_le_add_right (Nat.add_le_add_right (old κ source tape) _) _)

theorem edgeWithChargedSampleReadback_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithChargedSampleReadback κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  have equal (bits : Bits) := (edgeWithChargedSampleReadback_refines κ source bits).1
  simpa only [equal] using edgeWithSharedLiveStorage_fairTape κ D source parsed

def vertexWithFixedSampleLookup (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  paired (vertexEntry source) (fun data => AddressedPairedScore.vertexScore data.1.costs)
    (vertexMode (AddressedPlanAmplification.vertexWithFixedSampleLookup run) κ) tape

set_option maxHeartbeats 1000000 in
theorem vertexWithFixedSampleLookup_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithFixedSampleLookup κ source tape).1 = (vertexWithChargedSampleReadback κ source tape).1 ∧
    (vertexWithFixedSampleLookup κ source tape).2 ≤ (vertexWithChargedSampleReadback κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q, works⟩ := AddressedPlanAmplification.vertexWithFixedSampleLookup_refines
    run run_accounted run_polynomial
  refine ⟨q.comp PaidFramedVertexWire.vertexMeasureBound, ?_⟩
  intro κ source tape
  simp only [eval_comp]
  refine paired_refines (AddressedBinaryPlanWires.vertexEntry source) (fun data => AddressedPairedScore.vertexScore data.1.costs)
    (vertexMode (AddressedPlanAmplification.vertexWithChargedSampleReadback run) κ)
    (vertexMode (AddressedPlanAmplification.vertexWithFixedSampleLookup run) κ) _ tape ?_
  intro packet accepted mode bits
  rw [AddressedBinaryPlanWires.vertexEntry_value] at accepted
  cases parsed : EncodedVertexInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have bound := (works κ mode input.2 bits).2.trans (Nat.add_le_add_left
      (eval_mono q (PaidFramedVertexWire.vertexMeasure_le parsed κ)) _)
    exact ⟨congrArg (Option.map PhysicalAmplifiedVertexSolver.Result.observe) (works κ mode input.2 bits).1,bound⟩

theorem vertexWithFixedSampleLookup_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithFixedSampleLookup κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p, old⟩ := vertexWithChargedSampleReadback_polynomial
  obtain ⟨q, new⟩ := vertexWithFixedSampleLookup_refines
  refine ⟨p+q+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  have before := old κ source tape
  have after := (new κ source tape).2
  omega

theorem vertexWithFixedSampleLookup_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithFixedSampleLookup κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  obtain ⟨_, compared⟩ := vertexWithFixedSampleLookup_refines
  have equal (bits : Bits) := (compared κ source bits).1
  simpa only [equal] using vertexWithChargedSampleReadback_fairTape κ D source parsed

def edgeWithFixedSampleLookup (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  paired (edgeEntry source) (fun data => AddressedPairedScore.edgeScore data.2.1.costs)
    (edgeMode (AddressedEdgeAmplification.edgeWithFixedSampleLookup run) κ) tape

set_option maxHeartbeats 1000000 in
theorem edgeWithFixedSampleLookup_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithFixedSampleLookup κ source tape).1 = (edgeWithChargedSampleReadback κ source tape).1 ∧
    (edgeWithFixedSampleLookup κ source tape).2 ≤ (edgeWithChargedSampleReadback κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q, works⟩ := AddressedEdgeAmplification.edgeWithFixedSampleLookup_refines
    run run_accounted run_polynomial
  let pad : Polynomial ℕ := 3*X+1
  refine ⟨q.comp pad, ?_⟩
  intro κ source tape
  simp only [eval_comp]
  refine paired_refines (AddressedBinaryPlanWires.edgeEntry source) (fun data => AddressedPairedScore.edgeScore data.2.1.costs)
    (edgeMode (AddressedEdgeAmplification.edgeWithChargedSampleReadback run) κ)
    (edgeMode (AddressedEdgeAmplification.edgeWithFixedSampleLookup run) κ) _ tape ?_
  intro packet accepted mode bits
  rw [AddressedBinaryPlanWires.edgeEntry_value] at accepted
  cases parsed : EncodedEdgeInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    obtain ⟨m,D⟩ := input
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have found : (ChargedSourceAssembly.edge source).1 = some ⟨m,D⟩ := by
      rwa [ChargedSourceAssembly.edge_value]
    obtain ⟨dimension,demands,fields⟩ := ChargedSourceAssembly.edge_dimensions found
    let prices := EncodedEdgeInput.decodeInput D
    let width := source.length+1
    have fits (u v : Fin m) : prices.costs[u.val][v.val].num.size ≤ width ∧
        prices.costs[u.val][v.val].den.size ≤ width := by
      simpa only [PhysicalBinaryEdgeWire.decode_value] using PaidDirectEdgeWire.decoded_price_widths D fields u v
    have allowance : m+prices.demands.length+width+κ ≤ pad.eval (source.length+κ) := by
      change m+D.demands.length+(source.length+1)+κ ≤ _
      simp only [pad,eval_add,eval_mul,eval_ofNat,eval_one,eval_X]
      omega
    have result := works κ prices mode bits (show 1 ≤ width by exact Nat.le_add_left _ _) fits
    dsimp only at result
    rw [PhysicalAmplifiedBinaryEdge.line_value] at result
    exact ⟨congrArg (Option.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe) result.1,
      result.2.trans (Nat.add_le_add_left (eval_mono q allowance) _)⟩

theorem edgeWithFixedSampleLookup_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithFixedSampleLookup κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p, old⟩ := edgeWithChargedSampleReadback_polynomial
  obtain ⟨q, new⟩ := edgeWithFixedSampleLookup_refines
  refine ⟨p+q+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  have before := old κ source tape
  have after := (new κ source tape).2
  omega

theorem edgeWithFixedSampleLookup_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithFixedSampleLookup κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  obtain ⟨_, compared⟩ := edgeWithFixedSampleLookup_refines
  have equal (bits : Bits) := (compared κ source bits).1
  simpa only [equal] using edgeWithChargedSampleReadback_fairTape κ D source parsed

def vertexWithStreamedSampleRestoration (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  paired (vertexEntry source) (fun data => AddressedPairedScore.vertexScore data.1.costs)
    (vertexMode (AddressedPlanAmplification.vertexWithStreamedSampleRestoration run) κ) tape

set_option maxHeartbeats 1000000 in
theorem vertexWithStreamedSampleRestoration_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithStreamedSampleRestoration κ source tape).1 = (vertexWithChargedSampleReadback κ source tape).1 ∧
    (vertexWithStreamedSampleRestoration κ source tape).2 ≤ (vertexWithChargedSampleReadback κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q, works⟩ := AddressedPlanAmplification.vertexWithStreamedSampleRestoration_refines
    run run_accounted run_polynomial
  refine ⟨q.comp PaidFramedVertexWire.vertexMeasureBound, ?_⟩
  intro κ source tape
  simp only [eval_comp]
  refine paired_refines (AddressedBinaryPlanWires.vertexEntry source) (fun data => AddressedPairedScore.vertexScore data.1.costs)
    (vertexMode (AddressedPlanAmplification.vertexWithChargedSampleReadback run) κ)
    (vertexMode (AddressedPlanAmplification.vertexWithStreamedSampleRestoration run) κ) _ tape ?_
  intro packet accepted mode bits
  rw [AddressedBinaryPlanWires.vertexEntry_value] at accepted
  cases parsed : EncodedVertexInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have bound := (works κ mode input.2 bits).2.trans (Nat.add_le_add_left
      (eval_mono q (PaidFramedVertexWire.vertexMeasure_le parsed κ)) _)
    exact ⟨congrArg (Option.map PhysicalAmplifiedVertexSolver.Result.observe) (works κ mode input.2 bits).1,bound⟩

theorem vertexWithStreamedSampleRestoration_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithStreamedSampleRestoration κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p, old⟩ := vertexWithChargedSampleReadback_polynomial
  obtain ⟨q, new⟩ := vertexWithStreamedSampleRestoration_refines
  refine ⟨p+q+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  have before := old κ source tape
  have after := (new κ source tape).2
  omega

theorem vertexWithStreamedSampleRestoration_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithStreamedSampleRestoration κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  obtain ⟨_, compared⟩ := vertexWithStreamedSampleRestoration_refines
  have equal (bits : Bits) := (compared κ source bits).1
  simpa only [equal] using vertexWithChargedSampleReadback_fairTape κ D source parsed

def edgeWithStreamedSampleRestoration (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  paired (edgeEntry source) (fun data => AddressedPairedScore.edgeScore data.2.1.costs)
    (edgeMode (AddressedEdgeAmplification.edgeWithStreamedSampleRestoration run) κ) tape

set_option maxHeartbeats 1000000 in
theorem edgeWithStreamedSampleRestoration_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithStreamedSampleRestoration κ source tape).1 = (edgeWithChargedSampleReadback κ source tape).1 ∧
    (edgeWithStreamedSampleRestoration κ source tape).2 ≤ (edgeWithChargedSampleReadback κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q, works⟩ := AddressedEdgeAmplification.edgeWithStreamedSampleRestoration_refines
    run run_accounted run_polynomial
  let pad : Polynomial ℕ := 3*X+1
  refine ⟨q.comp pad, ?_⟩
  intro κ source tape
  simp only [eval_comp]
  refine paired_refines (AddressedBinaryPlanWires.edgeEntry source) (fun data => AddressedPairedScore.edgeScore data.2.1.costs)
    (edgeMode (AddressedEdgeAmplification.edgeWithChargedSampleReadback run) κ)
    (edgeMode (AddressedEdgeAmplification.edgeWithStreamedSampleRestoration run) κ) _ tape ?_
  intro packet accepted mode bits
  rw [AddressedBinaryPlanWires.edgeEntry_value] at accepted
  cases parsed : EncodedEdgeInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    obtain ⟨m,D⟩ := input
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have found : (ChargedSourceAssembly.edge source).1 = some ⟨m,D⟩ := by
      rwa [ChargedSourceAssembly.edge_value]
    obtain ⟨dimension,demands,fields⟩ := ChargedSourceAssembly.edge_dimensions found
    let prices := EncodedEdgeInput.decodeInput D
    let width := source.length+1
    have fits (u v : Fin m) : prices.costs[u.val][v.val].num.size ≤ width ∧
        prices.costs[u.val][v.val].den.size ≤ width := by
      simpa only [PhysicalBinaryEdgeWire.decode_value] using PaidDirectEdgeWire.decoded_price_widths D fields u v
    have allowance : m+prices.demands.length+width+κ ≤ pad.eval (source.length+κ) := by
      change m+D.demands.length+(source.length+1)+κ ≤ _
      simp only [pad,eval_add,eval_mul,eval_ofNat,eval_one,eval_X]
      omega
    have result := works κ prices mode bits (show 1 ≤ width by exact Nat.le_add_left _ _) fits
    dsimp only at result
    rw [PhysicalAmplifiedBinaryEdge.line_value] at result
    exact ⟨congrArg (Option.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe) result.1,
      result.2.trans (Nat.add_le_add_left (eval_mono q allowance) _)⟩

theorem edgeWithStreamedSampleRestoration_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithStreamedSampleRestoration κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p, old⟩ := edgeWithChargedSampleReadback_polynomial
  obtain ⟨q, new⟩ := edgeWithStreamedSampleRestoration_refines
  refine ⟨p+q+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  have before := old κ source tape
  have after := (new κ source tape).2
  omega

theorem edgeWithStreamedSampleRestoration_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithStreamedSampleRestoration κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  obtain ⟨_, compared⟩ := edgeWithStreamedSampleRestoration_refines
  have equal (bits : Bits) := (compared κ source bits).1
  simpa only [equal] using edgeWithChargedSampleReadback_fairTape κ D source parsed

private abbrev Rows (Data Out : ℕ → Type) :=
  ∀ {n : ℕ}, Data n → MachinePairedRowSearch.Reader (Out n)

private def controls {R : Type*} [Semiring R] (length : R) : R :=
  32*(length+1)^3

private def rowComparisonFee {R : Type*} [Semiring R] (count length : R) : R :=
  4+4+MachinePairedRowSearch.budget count (length+1)+controls length

private def pairedWithRows {Data Out : ℕ → Type} (entry : Read (Σ n, Data n))
    (rows : Rows Data Out) (mode : ModeRun Data Out) (count : ℕ → ℕ) (source tape : Bits) :
    Read (Σ n, Out n × Bits) :=
  entry >>= fun ⟨n,data⟩ =>
    let length := source.length
    let result := MachinePairedRowSearch.run (rows data) (count length) (length+1)
      (mode .mass data) (mode .size data) tape
    (result.1.map (fun out => ⟨n,out⟩),result.2+6+controls length)

private theorem pairedWithRows_refines {Data Out : ℕ → Type} (entry : Read (Σ n, Data n))
    (prior : Price Data Out) (rows : Rows Data Out) (mode : ModeRun Data Out)
    (count : ℕ → ℕ) (source tape : Bits)
    (fits : ∀ (packet : Σ n, Data n), entry.1 = some packet →
      MachinePairedRowSearch.Fits (rows packet.2) (prior packet.2) (count source.length) (source.length+1) 4) :
    (pairedWithRows entry rows mode count source tape).1 = (paired entry prior mode tape).1 ∧
      (pairedWithRows entry rows mode count source tape).2 ≤
        (paired entry prior mode tape).2+rowComparisonFee (count source.length) source.length := by
  unfold pairedWithRows paired
  change (Read.bind entry _).1 = (Read.bind entry _).1 ∧
    (Read.bind entry _).2 ≤ (Read.bind entry _).2+_
  cases found : entry.1 with
  | none =>
    simp only [Read.bind,found,true_and]
    exact Nat.le_add_right _ _
  | some packet =>
    obtain ⟨n,data⟩ := packet
    have refined := MachinePairedRowSearch.run_refines (rows data) (prior data) (fits ⟨n,data⟩ found)
      (mode .mass data) (mode .size data) tape
    simp only [Read.bind,found]
    refine ⟨congrArg (Option.map _) refined.1,?_⟩
    unfold rowComparisonFee
    omega

private theorem extendCount {A : Type} {read : MachinePairedRowSearch.Reader A}
    {prior : A → Fraction × ℕ} {n m width fee : ℕ}
    (fits : MachinePairedRowSearch.Fits read prior n width fee) (less : n ≤ m) :
    MachinePairedRowSearch.Fits read prior m width fee := by
  intro out
  obtain ⟨fields,found,exactScore,paid,size,widths⟩ := fits out
  exact ⟨fields,found,exactScore,paid,size.trans less,widths⟩

private abbrev lineCount {R : Type*} [Semiring R] (length : R) : R :=
  length*2+length*length

def vertexWithMachineRowScoring (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  pairedWithRows (vertexEntry source) (fun data => AddressedPairedPriceRows.vertex data.1.costs)
    (vertexMode (AddressedPlanAmplification.vertexWithStreamedSampleRestoration run) κ) id source tape

def edgeWithMachineRowScoring (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  pairedWithRows (edgeEntry source) (fun data => AddressedPairedPriceRows.edge data.2.1.costs)
    (edgeMode (AddressedEdgeAmplification.edgeWithStreamedSampleRestoration run) κ) lineCount source tape

theorem vertexWithMachineRowScoring_refines (κ : ℕ) (source tape : Bits) :
    (vertexWithMachineRowScoring κ source tape).1 = (vertexWithStreamedSampleRestoration κ source tape).1 ∧
    (vertexWithMachineRowScoring κ source tape).2 ≤ (vertexWithStreamedSampleRestoration κ source tape).2+
      rowComparisonFee source.length source.length := by
  apply pairedWithRows_refines
  intro ⟨n,data⟩ found
  obtain ⟨size,fields⟩ := vertexFields data source found
  have fits i : StoredBounded (BinaryFractionalRows.get data.1.costs i) (source.length+1) :=
    ⟨(fields i).1.trans (Nat.le_succ _),(fields i).2.trans (Nat.le_succ _)⟩
  exact extendCount (AddressedPairedPriceRows.vertex_fits data.1.costs (Nat.succ_pos _) fits) size

theorem edgeWithMachineRowScoring_refines (κ : ℕ) (source tape : Bits) :
    (edgeWithMachineRowScoring κ source tape).1 = (edgeWithStreamedSampleRestoration κ source tape).1 ∧
    (edgeWithMachineRowScoring κ source tape).2 ≤ (edgeWithStreamedSampleRestoration κ source tape).2+
      rowComparisonFee (lineCount source.length) source.length := by
  apply pairedWithRows_refines
  intro ⟨n,data⟩ found
  obtain ⟨size,fields⟩ := edgeFields data source found
  have bound : lineSize n ≤ lineCount source.length :=
    Nat.add_le_add (Nat.mul_le_mul_right 2 size) (Nat.mul_le_mul size size)
  exact extendCount (AddressedPairedPriceRows.edge_fits data.2.1.costs (Nat.succ_pos _) fields) bound

private theorem rowComparisonFee_eval (count length : Polynomial ℕ) (x : ℕ) :
    (rowComparisonFee count length).eval x = rowComparisonFee (count.eval x) (length.eval x) := by
  simp only [rowComparisonFee,controls,MachinePairedRowSearch.budget_eval,eval_add,eval_mul,
    eval_pow,eval_ofNat,eval_one]

private theorem scoringWork {new previous : ℕ → Bits → Bits → ℕ} (cap : Polynomial ℕ)
    (fee : ∀ κ source tape, new κ source tape ≤ previous κ source tape+cap.eval source.length)
    (old : ∃ p : Polynomial ℕ, ∀ κ source tape, previous κ source tape ≤ p.eval (source.length+κ)) :
    ∃ p : Polynomial ℕ, ∀ κ source tape, new κ source tape ≤ p.eval (source.length+κ) := by
  obtain ⟨p,paid⟩ := old
  exact ⟨p+cap, fun κ source tape => by
    rw [eval_add]
    exact (fee κ source tape).trans
      (Nat.add_le_add (paid κ source tape) (eval_mono cap (Nat.le_add_right source.length κ)))⟩

theorem vertexWithMachineRowScoring_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithMachineRowScoring κ source tape).2 ≤ p.eval (source.length+κ) := by
  apply scoringWork (rowComparisonFee X X) _ vertexWithStreamedSampleRestoration_polynomial
  intro κ source tape
  simpa only [rowComparisonFee_eval,eval_X] using (vertexWithMachineRowScoring_refines κ source tape).2

theorem edgeWithMachineRowScoring_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithMachineRowScoring κ source tape).2 ≤ p.eval (source.length+κ) := by
  apply scoringWork (rowComparisonFee (lineCount X) X) _ edgeWithStreamedSampleRestoration_polynomial
  intro κ source tape
  simpa only [rowComparisonFee_eval,lineCount,eval_add,eval_X,eval_mul,eval_ofNat]
    using (edgeWithMachineRowScoring_refines κ source tape).2

theorem vertexWithMachineRowScoring_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithMachineRowScoring κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  simpa only [(vertexWithMachineRowScoring_refines κ source _).1]
    using vertexWithStreamedSampleRestoration_fairTape κ D source parsed

theorem edgeWithMachineRowScoring_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithMachineRowScoring κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  simpa only [(edgeWithMachineRowScoring_refines κ source _).1]
    using edgeWithStreamedSampleRestoration_fairTape κ D source parsed

private theorem pairedWithRows_modes_refine_with_allowance {Data Out : ℕ → Type} (entry : Read (Σ n, Data n))
    (rows : Rows Data Out) (next old : ModeRun Data Out) (count : ℕ → ℕ) (source tape : Bits)
    (fee : ℕ → ℕ) (monotone : Monotone fee)
    (each : ∀ (packet : Σ n, Data n), entry.1 = some packet → ∀ mode bits,
      (next mode packet.2 bits).1 = (old mode packet.2 bits).1 ∧
      (next mode packet.2 bits).2 ≤ (old mode packet.2 bits).2+fee (old mode packet.2 bits).2) :
    let prior := pairedWithRows entry rows old count source tape
    let after := pairedWithRows entry rows next count source tape
    after.1 = prior.1 ∧ after.2 ≤ prior.2+fee prior.2+fee prior.2 := by
  unfold pairedWithRows
  change (Read.bind entry _).1 = (Read.bind entry _).1 ∧
    (Read.bind entry _).2 ≤ (Read.bind entry _).2+fee (Read.bind entry _).2+fee (Read.bind entry _).2
  cases found : entry.1 with
  | none =>
    simp only [Read.bind,found,true_and]
    omega
  | some packet =>
    obtain ⟨n,data⟩ := packet
    have identical := MachinePairedRowSearch.run_values (rows data) (count source.length) (source.length+1)
      (next .mass data) (next .size data) (old .mass data) (old .size data) tape
      (fun bits => (each ⟨n,data⟩ found .mass bits).1) (fun bits => (each ⟨n,data⟩ found .size bits).1)
    have paid := MachinePairedRowSearch.run_work_le_with_allowance (rows data) (count source.length) (source.length+1)
      (next .mass data) (next .size data) (old .mass data) (old .size data) tape
      monotone monotone (each ⟨n,data⟩ found .mass) (each ⟨n,data⟩ found .size)
    let prior := (MachinePairedRowSearch.run (rows data) (count source.length) (source.length+1)
      (old .mass data) (old .size data) tape).2
    have bound : prior ≤ entry.2+(prior+6+controls source.length) := by omega
    have allowance := monotone bound
    simp only [Read.bind,found]
    exact ⟨congrArg (Option.map _) identical,by dsimp only [prior] at paid allowance; omega⟩

private theorem pairedWithRows_modes_refine {Data Out : ℕ → Type} (entry : Read (Σ n, Data n))
    (rows : Rows Data Out) (next old : ModeRun Data Out) (count : ℕ → ℕ) (source tape : Bits) (fee : ℕ)
    (each : ∀ (packet : Σ n, Data n), entry.1 = some packet → ∀ mode bits,
      (next mode packet.2 bits).1 = (old mode packet.2 bits).1 ∧
      (next mode packet.2 bits).2 ≤ (old mode packet.2 bits).2+fee) :
    (pairedWithRows entry rows next count source tape).1 = (pairedWithRows entry rows old count source tape).1 ∧
    (pairedWithRows entry rows next count source tape).2 ≤ (pairedWithRows entry rows old count source tape).2+fee+fee :=
  pairedWithRows_modes_refine_with_allowance entry rows next old count source tape (fun _ => fee) (fun _ _ _ => le_rfl) each

private def vertexSampleMode (κ width : ℕ) : ModeRun VertexData EncodedVertexSolver.Output :=
  vertexMode (fun _ mode D plan => AddressedPlanAmplification.vertexWithMachinePriceSums
    run κ mode D width plan) κ

private def edgeSampleMode (κ width : ℕ) : ModeRun EdgeData EncodedEdgeSolver.Output :=
  edgeMode (fun _ D mode line plan => AddressedEdgeAmplification.edgeWithMachinePriceSums
    run κ D mode line width plan) κ

def vertexWithMachineSampleScoring (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  pairedWithRows (vertexEntry source) (fun data => AddressedPairedPriceRows.vertex data.1.costs)
    (vertexSampleMode κ (source.length+1)) id source tape

def edgeWithMachineSampleScoring (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  pairedWithRows (edgeEntry source) (fun data => AddressedPairedPriceRows.edge data.2.1.costs)
    (edgeSampleMode κ (source.length+1)) lineCount source tape

set_option maxHeartbeats 1600000 in
theorem vertexWithMachineSampleScoring_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithMachineSampleScoring κ source tape).1 = (vertexWithMachineRowScoring κ source tape).1 ∧
    (vertexWithMachineSampleScoring κ source tape).2 ≤ (vertexWithMachineRowScoring κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q,works⟩ := AddressedPlanAmplification.vertexWithMachinePriceSums_work_le run run_accounted run_polynomial
  let pad : Polynomial ℕ := PaidFramedVertexWire.vertexMeasureBound+X+1
  refine ⟨q.comp pad,?_⟩
  intro κ source tape
  simp only [eval_comp]
  apply pairedWithRows_modes_refine
  intro packet accepted mode bits
  rw [vertexEntry_value] at accepted
  cases parsed : EncodedVertexInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    let D := input.2
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    let width := source.length+1
    have reached : (vertexEntry source).1 = some ⟨input.1,D,plan⟩ := by
      simp only [vertexEntry_value,parsed,Option.map_some,AddressedFractionalEntry.vertexSpec,D,plan]
    obtain ⟨_,fields⟩ := vertexFields (D,plan) source reached
    have fits i : StoredBounded (BinaryFractionalRows.get D.costs i) width :=
      ⟨(fields i).1.trans (Nat.le_succ _),(fields i).2.trans (Nat.le_succ _)⟩
    have measure : PhysicalSolverCostEnvelope.vertexSize D κ+width ≤ pad.eval (source.length+κ) := by
      have size : PhysicalSolverCostEnvelope.vertexSize D κ ≤
          PaidFramedVertexWire.vertexMeasureBound.eval (source.length+κ) :=
        PaidFramedVertexWire.vertexMeasure_le parsed κ
      simp only [pad,eval_add,eval_X,eval_one,width]
      omega
    have value := AddressedPlanAmplification.vertexWithMachinePriceSums_observe run κ mode D plan bits (Nat.succ_pos _) fits
    have paid := works κ mode D width bits (Nat.succ_pos _) fits
    exact ⟨value,paid.trans (Nat.add_le_add_left (eval_mono q measure) _)⟩

set_option maxHeartbeats 1600000 in
theorem edgeWithMachineSampleScoring_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithMachineSampleScoring κ source tape).1 = (edgeWithMachineRowScoring κ source tape).1 ∧
    (edgeWithMachineSampleScoring κ source tape).2 ≤ (edgeWithMachineRowScoring κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q,works⟩ := AddressedEdgeAmplification.edgeWithMachinePriceSums_work_le run run_accounted run_polynomial
  let pad : Polynomial ℕ := 3*X+1
  refine ⟨q.comp pad,?_⟩
  intro κ source tape
  simp only [eval_comp]
  apply pairedWithRows_modes_refine
  intro packet accepted mode bits
  rw [edgeEntry_value] at accepted
  cases parsed : EncodedEdgeInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at accepted
  | some input =>
    obtain ⟨m,D⟩ := input
    rw [parsed,Option.map_some] at accepted
    obtain rfl := Option.some.inj accepted
    have found : (ChargedSourceAssembly.edge source).1 = some ⟨m,D⟩ := by
      rwa [ChargedSourceAssembly.edge_value]
    obtain ⟨dimension,demands,fields⟩ := ChargedSourceAssembly.edge_dimensions found
    let prices := EncodedEdgeInput.decodeInput D
    let line := PhysicalEdgeSolver.binaryLineInput prices
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
    let width := source.length+1
    have reached : (edgeEntry source).1 = some ⟨m,prices,line,plan⟩ := by
      simp only [edgeEntry_value,parsed,Option.map_some,AddressedFractionalEntry.edgeSpec,prices,line,plan]
    obtain ⟨_,lineFields⟩ := edgeFields (prices,line,plan) source reached
    have fitted (u v : Fin m) : prices.costs[u.val][v.val].num.size ≤ width ∧
        prices.costs[u.val][v.val].den.size ≤ width := by
      simpa only [PhysicalBinaryEdgeWire.decode_value] using PaidDirectEdgeWire.decoded_price_widths D fields u v
    have stored : ∀ i, StoredBounded (BinaryFractionalRows.get (PhysicalAmplifiedBinaryEdge.lineWithCost prices).1.costs i) width := by
      rw [PhysicalAmplifiedBinaryEdge.line_value]
      exact lineFields
    have measure : m+prices.demands.length+width+κ ≤ pad.eval (source.length+κ) := by
      change m+D.demands.length+(source.length+1)+κ ≤ _
      simp only [pad,eval_add,eval_mul,eval_ofNat,eval_one,eval_X]
      omega
    have value := AddressedEdgeAmplification.edgeWithMachinePriceSums_observe run κ prices mode line plan bits
      (Nat.succ_pos _) lineFields
    have paid := works κ prices mode bits (show 1 ≤ width by exact Nat.succ_pos _) fitted stored
    rw [PhysicalAmplifiedBinaryEdge.line_value] at paid
    exact ⟨value,paid.trans (Nat.add_le_add_left (eval_mono q measure) _)⟩

theorem vertexWithMachineSampleScoring_value (κ : ℕ) (source tape : Bits) :
    (vertexWithMachineSampleScoring κ source tape).1 = (vertexWithMachineRowScoring κ source tape).1 := by
  obtain ⟨_,refines⟩ := vertexWithMachineSampleScoring_refines
  exact (refines κ source tape).1

theorem edgeWithMachineSampleScoring_value (κ : ℕ) (source tape : Bits) :
    (edgeWithMachineSampleScoring κ source tape).1 = (edgeWithMachineRowScoring κ source tape).1 := by
  obtain ⟨_,refines⟩ := edgeWithMachineSampleScoring_refines
  exact (refines κ source tape).1

theorem vertexWithMachineSampleScoring_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithMachineSampleScoring κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p,old⟩ := vertexWithMachineRowScoring_polynomial
  obtain ⟨q,new⟩ := vertexWithMachineSampleScoring_refines
  refine ⟨p+q+q,fun κ source tape => ?_⟩
  simp only [eval_add]
  have before := old κ source tape
  have after := (new κ source tape).2
  omega

theorem edgeWithMachineSampleScoring_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithMachineSampleScoring κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p,old⟩ := edgeWithMachineRowScoring_polynomial
  obtain ⟨q,new⟩ := edgeWithMachineSampleScoring_refines
  refine ⟨p+q+q,fun κ source tape => ?_⟩
  simp only [eval_add]
  have before := old κ source tape
  have after := (new κ source tape).2
  omega

theorem vertexWithMachineSampleScoring_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithMachineSampleScoring κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  simpa only [vertexWithMachineSampleScoring_value] using vertexWithMachineRowScoring_fairTape κ D source parsed

theorem edgeWithMachineSampleScoring_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithMachineSampleScoring κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  simpa only [edgeWithMachineSampleScoring_value] using edgeWithMachineRowScoring_fairTape κ D source parsed

open PaidVertexAmplification (machineSampleComparisonBudget machineSampleComparisonBudget_eval machineSampleComparisonBudget_mono)

def vertexWithMachineSampleComparisons (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  pairedWithRows (vertexEntry source) (fun data => AddressedPairedPriceRows.vertex data.1.costs)
    (vertexMode (fun _ mode D plan => AddressedPlanAmplification.vertexWithMachineSampleOrder
      run κ mode D (source.length+1) plan) κ) id source tape

def edgeWithMachineSampleComparisons (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  pairedWithRows (edgeEntry source) (fun data => AddressedPairedPriceRows.edge data.2.1.costs)
    (edgeMode (fun _ D mode line plan => PaidDirectEdgeWire.continueWithPlanWithMachineSampleOrder
      run κ D mode line (source.length+1) plan) κ) lineCount source tape

private theorem sampleExponent_le {n κ size : ℕ} (dimension : n ≤ size) (confidence : κ ≤ size) :
    EncodedVertexAmplification.confidenceExponent n κ ≤ (size+2)*size :=
  (PhysicalSolverCostEnvelope.exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right dimension 2) confidence)

set_option maxHeartbeats 1400000 in
theorem vertexWithMachineSampleComparisons_refines (κ : ℕ) (source tape : Bits) :
    let before := vertexWithMachineSampleScoring κ source tape
    let after := vertexWithMachineSampleComparisons κ source tape
    let size := source.length+κ
    let budget := machineSampleComparisonBudget size (size+1) ((size+2)*size) before.2
    after.1 = before.1 ∧ after.2 ≤ before.2+budget+budget := by
  let size := source.length+κ
  apply pairedWithRows_modes_refine_with_allowance
    (fee := machineSampleComparisonBudget size (size+1) ((size+2)*size))
  · intro a b h
    exact machineSampleComparisonBudget_mono le_rfl le_rfl le_rfl h
  · intro ⟨n,data⟩ accepted mode bits
    obtain ⟨dimension,fields⟩ := vertexFields data source accepted
    have fits i : StoredBounded (BinaryFractionalRows.get data.1.costs i) (source.length+1) :=
      ⟨(fields i).1.trans (Nat.le_succ _),(fields i).2.trans (Nat.le_succ _)⟩
    have refined := AddressedPlanAmplification.vertexWithMachineSampleOrder_refines run κ mode
      data.1 data.2 bits (Nat.succ_pos _) fits
    have sizeBound : source.length ≤ size := Nat.le_add_right _ _
    have dimensionBound := dimension.trans sizeBound
    have extra : (BinarySolverOuterControls.vertex n κ).extra ≤ (size+2)*size := by
      rw [BinarySolverOuterControls.vertex_extra]
      exact sampleExponent_le dimensionBound (Nat.le_add_left κ source.length)
    let prior := (AddressedPlanAmplification.vertexWithMachinePriceSums run κ mode
      data.1 (source.length+1) data.2 bits).2
    have allowance := machineSampleComparisonBudget_mono dimensionBound (Nat.add_le_add_right sizeBound 1) extra
      (le_rfl : prior ≤ prior)
    exact ⟨refined.1,refined.2.trans (Nat.add_le_add_left allowance _)⟩

set_option maxHeartbeats 1400000 in
theorem edgeWithMachineSampleComparisons_refines (κ : ℕ) (source tape : Bits) :
    let before := edgeWithMachineSampleScoring κ source tape
    let after := edgeWithMachineSampleComparisons κ source tape
    let size := source.length+κ
    let budget := machineSampleComparisonBudget (lineCount size) (size+1) ((size+2)*size) before.2
    after.1 = before.1 ∧ after.2 ≤ before.2+budget+budget := by
  let size := source.length+κ
  apply pairedWithRows_modes_refine_with_allowance
    (fee := machineSampleComparisonBudget (lineCount size) (size+1) ((size+2)*size))
  · intro a b h
    exact machineSampleComparisonBudget_mono le_rfl le_rfl le_rfl h
  · intro ⟨n,data⟩ accepted mode bits
    obtain ⟨dimension,fields⟩ := edgeFields data source accepted
    have refined := PaidDirectEdgeWire.continueWithPlanWithMachineSampleOrder_refines run κ data.1 mode
      data.2.1 data.2.2 bits (Nat.succ_pos _) fields
    have sizeBound : source.length ≤ size := Nat.le_add_right _ _
    have dimensionBound := dimension.trans sizeBound
    have lineBound : lineSize n ≤ lineCount size :=
      Nat.add_le_add (Nat.mul_le_mul_right 2 dimensionBound) (Nat.mul_le_mul dimensionBound dimensionBound)
    have extra : (BinarySolverOuterControls.edge n κ).extra ≤ (size+2)*size := by
      rw [BinarySolverOuterControls.edge_extra]
      exact sampleExponent_le dimensionBound (Nat.le_add_left κ source.length)
    let prior := (PaidDirectEdgeWire.continueWithPlanWithMachinePriceSums run κ data.1 mode
      data.2.1 (source.length+1) data.2.2 bits).2
    have allowance := machineSampleComparisonBudget_mono lineBound (Nat.add_le_add_right sizeBound 1) extra
      (le_rfl : prior ≤ prior)
    exact ⟨refined.1,refined.2.trans (Nat.add_le_add_left allowance _)⟩

theorem vertexWithMachineSampleComparisons_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithMachineSampleComparisons κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p,old⟩ := vertexWithMachineSampleScoring_polynomial
  let q := machineSampleComparisonBudget X (X+1) ((X+2)*X) p
  refine ⟨p+q+q,fun κ source tape => ?_⟩
  let size := source.length+κ
  have before := old κ source tape
  have after := (vertexWithMachineSampleComparisons_refines κ source tape).2
  have enlarged := machineSampleComparisonBudget_mono (le_rfl : size ≤ size)
    (le_rfl : size+1 ≤ size+1) (le_rfl : (size+2)*size ≤ (size+2)*size) before
  simp only [eval_add,q,machineSampleComparisonBudget_eval,eval_X,eval_one,eval_mul,eval_ofNat]
  exact after.trans (Nat.add_le_add (Nat.add_le_add before enlarged) enlarged)

theorem edgeWithMachineSampleComparisons_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithMachineSampleComparisons κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p,old⟩ := edgeWithMachineSampleScoring_polynomial
  let q := machineSampleComparisonBudget (lineCount X) (X+1) ((X+2)*X) p
  refine ⟨p+q+q,fun κ source tape => ?_⟩
  let size := source.length+κ
  have before := old κ source tape
  have after := (edgeWithMachineSampleComparisons_refines κ source tape).2
  have enlarged := machineSampleComparisonBudget_mono (le_rfl : lineCount size ≤ lineCount size)
    (le_rfl : size+1 ≤ size+1) (le_rfl : (size+2)*size ≤ (size+2)*size) before
  simp only [eval_add,q,machineSampleComparisonBudget_eval,eval_X,eval_one,eval_mul,eval_ofNat,lineCount]
  exact after.trans (Nat.add_le_add (Nat.add_le_add before enlarged) enlarged)

theorem vertexWithMachineSampleComparisons_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithMachineSampleComparisons κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  have same (tape : Bits) := (vertexWithMachineSampleComparisons_refines κ source tape).1
  simpa only [same] using vertexWithMachineSampleScoring_fairTape κ D source parsed

theorem edgeWithMachineSampleComparisons_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithMachineSampleComparisons κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  have same (tape : Bits) := (edgeWithMachineSampleComparisons_refines κ source tape).1
  simpa only [same] using edgeWithMachineSampleScoring_fairTape κ D source parsed

private abbrev AcceptedPacket {Data : ℕ → Type} (entry : Read (Σ n, Data n)) (n : ℕ) :=
  {data : Data n // entry.1 = some (⟨n,data⟩ : Σ m, Data m)}

private def certifyEntry {Data : ℕ → Type} (entry : Read (Σ n, Data n)) :
    Read (Σ n, AcceptedPacket entry n) :=
  let result : Option (Σ n, AcceptedPacket entry n) := match found : entry.1 with
    | none => none
    | some ⟨n,data⟩ => some ⟨n,⟨data,found⟩⟩
  (result,entry.2)

private theorem pairedWithRows_certify {Data Out : ℕ → Type} (entry : Read (Σ n, Data n))
    (rows : Rows Data Out) (mode : ModeRun Data Out) (count : ℕ → ℕ) (source tape : Bits) :
    pairedWithRows (certifyEntry entry) (fun data => rows data.1)
      (fun selected data bits => mode selected data.1 bits) count source tape =
      pairedWithRows entry rows mode count source tape := by
  obtain ⟨parsed,work⟩ := entry
  cases parsed with
  | none => rfl
  | some packet =>
    obtain ⟨n,data⟩ := packet
    rfl

private theorem vertexRowPrices (source : Bits) {n : ℕ} (data : VertexData n)
    (accepted : (vertexEntry source).1 = some ⟨n,data⟩) :
    ∀ i, StoredBounded (BinaryFractionalRows.get data.1.costs i) (source.length+1) := by
  have fields := (vertexFields data source accepted).2
  intro i
  exact ⟨(fields i).1.trans (Nat.le_succ _),(fields i).2.trans (Nat.le_succ _)⟩

private def vertexMachineRowsMode (κ : ℕ) (source : Bits) :
    ModeRun (AcceptedPacket (vertexEntry source)) EncodedVertexSolver.Output :=
  fun mode packet tape =>
    let data := packet.1
    let chosen := AddressedPlanAmplification.vertexWithMachineCoverRows run κ mode data.1 data.2 tape
      (Nat.succ_pos source.length) (vertexRowPrices source data packet.2)
    (chosen.1.map PhysicalAmplifiedVertexSolver.Result.observe,chosen.2)

private def edgeMachineRowsMode (κ : ℕ) (source : Bits) :
    ModeRun (AcceptedPacket (edgeEntry source)) EncodedEdgeSolver.Output :=
  fun mode packet tape =>
    let data := packet.1
    let chosen := PaidDirectEdgeWire.continueWithPlanWithMachineCoverRows run κ data.1 mode data.2.1 data.2.2 tape
      (Nat.succ_pos source.length) (edgeFields data source packet.2).2
    (chosen.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe,chosen.2)

/-- Original vertex input, retaining the accepted widths for framed cover-row comparisons. -/
def vertexWithMachineCoverRows (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  pairedWithRows (certifyEntry (vertexEntry source)) (fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs)
    (vertexMachineRowsMode κ source) id source tape

/-- Original edge input, comparing the rows of its retained line cover with the same framed machine. -/
def edgeWithMachineCoverRows (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  pairedWithRows (certifyEntry (edgeEntry source)) (fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs)
    (edgeMachineRowsMode κ source) lineCount source tape

open PaidVertexAmplification (machineCoverRowsAndComparisonsBudget machineCoverRowsAndComparisonsBudget_eval
  machineCoverRowsAndComparisonsBudget_mono)
open PhysicalSolverCostEnvelope (rowEnvelope rowLimit_le)

private theorem coverRowCount_le {n width N W : ℕ} (D : BinaryFractionalGuesses.Input n)
    (dimension : n ≤ N) (bitWidth : width ≤ W)
    (fits : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width) :
    ChargedPhysicalVertexSolver.rowsCount (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) ≤
      2*W+2*N+3 := by
  apply (ChargedPhysicalVertexSolver.rowsCount_le D).trans
  apply (rowLimit_le D fits).trans
  unfold rowEnvelope
  gcongr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
theorem vertexWithMachineCoverRows_refines : ∃ q : Polynomial ℕ, ∀ κ source tape,
    let before := vertexWithMachineSampleComparisons κ source tape
    let after := vertexWithMachineCoverRows κ source tape
    after.1 = before.1 ∧ after.2 ≤ before.2+q.eval (source.length+κ)+q.eval (source.length+κ) := by
  obtain ⟨p,prior⟩ := AddressedPlanAmplification.vertexWithAddressedFrames_polynomial run run_accounted run_polynomial
  let q := machineCoverRowsAndComparisonsBudget X (X+1) (2*(X+1)+2*X+3) ((X+2)*X+1)
    (p.comp PaidFramedVertexWire.vertexMeasureBound)
  refine ⟨q,?_⟩
  intro κ source tape
  let size := source.length+κ
  let rows : Rows VertexData EncodedVertexSolver.Output := fun data => AddressedPairedPriceRows.vertex data.1.costs
  let old : ModeRun VertexData EncodedVertexSolver.Output :=
    vertexMode (fun _ mode D plan => AddressedPlanAmplification.vertexWithMachineSampleOrder
      run κ mode D (source.length+1) plan) κ
  change (pairedWithRows (certifyEntry (vertexEntry source)) (fun data => rows data.1)
        (vertexMachineRowsMode κ source) id source tape).1 = (pairedWithRows (vertexEntry source) rows old id source tape).1 ∧
    (pairedWithRows (certifyEntry (vertexEntry source)) (fun data => rows data.1)
        (vertexMachineRowsMode κ source) id source tape).2 ≤
      (pairedWithRows (vertexEntry source) rows old id source tape).2+q.eval size+q.eval size
  rw [← pairedWithRows_certify (vertexEntry source) rows old id source tape]
  apply pairedWithRows_modes_refine
  intro ⟨n,data,accepted⟩ _ mode bits
  have stated := accepted
  rw [vertexEntry_value] at stated
  cases parsed : EncodedVertexInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at stated
  | some packet =>
    obtain ⟨m,input⟩ := packet
    rw [parsed,Option.map_some] at stated
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput input).1
    have matched := Option.some.inj stated
    change (⟨m,input,plan⟩ : Σ a, VertexData a) = ⟨n,data⟩ at matched
    cases matched
    let cap := p.eval (PaidFramedVertexWire.vertexMeasureBound.eval size)
    have fields := vertexRowPrices source (input,plan) accepted
    have priorPaid (tape : Bits) : (AddressedPlanAmplification.vertexWithAddressedFrames run κ mode input plan tape).2 ≤ cap :=
      (prior κ mode input tape).trans (eval_mono p (PaidFramedVertexWire.vertexMeasure_le parsed κ))
    have result := AddressedPlanAmplification.vertexWithMachineCoverRows_refines run κ mode input plan bits
      (Nat.succ_pos source.length) fields run_accounted priorPaid
    have dimension := (vertexFields (input,plan) source accepted).1.trans (Nat.le_add_right source.length κ)
    have width := Nat.add_le_add_right (Nat.le_add_right source.length κ) 1
    have count := coverRowCount_le input dimension width fields
    have samples : (BinarySolverOuterControls.vertex n κ).extra+1 ≤ (size+2)*size+1 := by
      rw [BinarySolverOuterControls.vertex_extra]
      exact Nat.add_le_add_right (sampleExponent_le dimension (Nat.le_add_left κ source.length)) _
    have allowance : machineCoverRowsAndComparisonsBudget n (source.length+1)
        (ChargedPhysicalVertexSolver.rowsCount plan) ((BinarySolverOuterControls.vertex n κ).extra+1) cap ≤ q.eval size := by
      simp only [q,machineCoverRowsAndComparisonsBudget_eval,eval_X,eval_mul,eval_add,eval_ofNat,eval_one,eval_comp]
      exact machineCoverRowsAndComparisonsBudget_mono dimension width count samples le_rfl
    let before := AddressedPlanAmplification.vertexWithMachineSampleOrder run κ mode input (source.length+1) plan bits
    let after := AddressedPlanAmplification.vertexWithMachineCoverRows run κ mode input plan bits (Nat.succ_pos source.length) fields
    change after.1.map PhysicalAmplifiedVertexSolver.Result.observe =
      before.1.map PhysicalAmplifiedVertexSolver.Result.observe ∧ after.2 ≤ before.2+q.eval size
    exact ⟨result.1,result.2.trans (Nat.add_le_add_left allowance before.2)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
theorem edgeWithMachineCoverRows_refines : ∃ q : Polynomial ℕ, ∀ κ source tape,
    let before := edgeWithMachineSampleComparisons κ source tape
    let after := edgeWithMachineCoverRows κ source tape
    after.1 = before.1 ∧ after.2 ≤ before.2+q.eval (source.length+κ)+q.eval (source.length+κ) := by
  obtain ⟨p,prior⟩ := AddressedEdgeAmplification.edgeWithAddressedFrames_polynomial run run_accounted run_polynomial
  let pad : Polynomial ℕ := 3*X+1
  let q := machineCoverRowsAndComparisonsBudget (lineCount X) (X+1)
    (2*(X+1)+2*lineCount X+3) ((X+2)*X+1) (p.comp pad)
  refine ⟨q,?_⟩
  intro κ source tape
  let size := source.length+κ
  let rows : Rows EdgeData EncodedEdgeSolver.Output := fun data => AddressedPairedPriceRows.edge data.2.1.costs
  let old : ModeRun EdgeData EncodedEdgeSolver.Output :=
    edgeMode (fun _ D mode line plan => PaidDirectEdgeWire.continueWithPlanWithMachineSampleOrder
      run κ D mode line (source.length+1) plan) κ
  change (pairedWithRows (certifyEntry (edgeEntry source)) (fun data => rows data.1)
        (edgeMachineRowsMode κ source) lineCount source tape).1 =
      (pairedWithRows (edgeEntry source) rows old lineCount source tape).1 ∧
    (pairedWithRows (certifyEntry (edgeEntry source)) (fun data => rows data.1)
        (edgeMachineRowsMode κ source) lineCount source tape).2 ≤
      (pairedWithRows (edgeEntry source) rows old lineCount source tape).2+q.eval size+q.eval size
  rw [← pairedWithRows_certify (edgeEntry source) rows old lineCount source tape]
  apply pairedWithRows_modes_refine
  intro ⟨n,data,accepted⟩ _ mode bits
  have stated := accepted
  rw [edgeEntry_value] at stated
  cases parsed : EncodedEdgeInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at stated
  | some packet =>
    obtain ⟨m,input⟩ := packet
    rw [parsed,Option.map_some] at stated
    let raw := EncodedEdgeInput.decodeInput input
    let line := PhysicalEdgeSolver.binaryLineInput raw
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
    have matched := Option.some.inj stated
    change (⟨m,raw,line,plan⟩ : Σ a, EdgeData a) = ⟨n,data⟩ at matched
    cases matched
    let cap := p.eval (pad.eval size)
    have read : (ChargedSourceAssembly.edge source).1 = some ⟨n,input⟩ := by
      rwa [ChargedSourceAssembly.edge_value]
    obtain ⟨dimension,demands,encodedFields⟩ := ChargedSourceAssembly.edge_dimensions read
    have fits (u v : Fin n) : raw.costs[u.val][v.val].num.size ≤ source.length+1 ∧
        raw.costs[u.val][v.val].den.size ≤ source.length+1 := by
      simpa only [raw,PhysicalBinaryEdgeWire.decode_value] using PaidDirectEdgeWire.decoded_price_widths input encodedFields u v
    have earlierSize : n+raw.demands.length+(source.length+1)+κ ≤ pad.eval size := by
      change n+input.demands.length+(source.length+1)+κ ≤ _
      simp only [pad,size,eval_add,eval_ofNat,eval_mul,eval_X,eval_one]
      omega
    have priorPaid (tape : Bits) :
        (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames run κ raw mode line plan tape).2 ≤ cap := by
      have measured := prior κ raw mode tape (Nat.succ_pos source.length) fits
      dsimp only at measured
      rw [PhysicalAmplifiedBinaryEdge.line_value] at measured
      exact measured.trans (eval_mono p earlierSize)
    have fields := (edgeFields (raw,line,plan) source accepted).2
    have result := PaidDirectEdgeWire.continueWithPlanWithMachineCoverRows_refines run κ raw mode line plan bits
      (Nat.succ_pos source.length) fields (fun selected T roundInput tape _ seen => run_accounted selected T roundInput tape seen)
      priorPaid
    have dimensionBound := dimension.trans (Nat.le_add_right source.length κ)
    have lineBound : lineSize n ≤ lineCount size :=
      Nat.add_le_add (Nat.mul_le_mul_right 2 dimensionBound) (Nat.mul_le_mul dimensionBound dimensionBound)
    have width := Nat.add_le_add_right (Nat.le_add_right source.length κ) 1
    have count := coverRowCount_le line lineBound width fields
    have samples : (BinarySolverOuterControls.edge n κ).extra+1 ≤ (size+2)*size+1 := by
      rw [BinarySolverOuterControls.edge_extra]
      exact Nat.add_le_add_right (sampleExponent_le dimensionBound (Nat.le_add_left κ source.length)) _
    have allowance : machineCoverRowsAndComparisonsBudget (lineSize n) (source.length+1)
        (ChargedPhysicalVertexSolver.rowsCount plan) ((BinarySolverOuterControls.edge n κ).extra+1) cap ≤ q.eval size := by
      simp only [q,machineCoverRowsAndComparisonsBudget_eval,eval_X,eval_mul,eval_add,eval_ofNat,eval_one,eval_comp,lineCount]
      exact machineCoverRowsAndComparisonsBudget_mono lineBound width count samples le_rfl
    let before := PaidDirectEdgeWire.continueWithPlanWithMachineSampleOrder run κ raw mode line (source.length+1) plan bits
    let after := PaidDirectEdgeWire.continueWithPlanWithMachineCoverRows run κ raw mode line plan bits
      (Nat.succ_pos source.length) fields
    change after.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
      before.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe ∧ after.2 ≤ before.2+q.eval size
    exact ⟨result.1,result.2.trans (Nat.add_le_add_left allowance before.2)⟩

theorem vertexWithMachineCoverRows_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithMachineCoverRows κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p,earlier⟩ := vertexWithMachineSampleComparisons_polynomial
  obtain ⟨q,refines⟩ := vertexWithMachineCoverRows_refines
  refine ⟨p+q+q,?_⟩
  intro κ source tape
  simp only [eval_add]
  exact (refines κ source tape).2.trans (Nat.add_le_add_right (Nat.add_le_add_right (earlier κ source tape) _) _)

theorem edgeWithMachineCoverRows_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithMachineCoverRows κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p,earlier⟩ := edgeWithMachineSampleComparisons_polynomial
  obtain ⟨q,refines⟩ := edgeWithMachineCoverRows_refines
  refine ⟨p+q+q,?_⟩
  intro κ source tape
  simp only [eval_add]
  exact (refines κ source tape).2.trans (Nat.add_le_add_right (Nat.add_le_add_right (earlier κ source tape) _) _)

theorem vertexWithMachineCoverRows_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithMachineCoverRows κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  obtain ⟨_,refines⟩ := vertexWithMachineCoverRows_refines
  simpa only [(refines κ source _).1] using vertexWithMachineSampleComparisons_fairTape κ D source parsed

theorem edgeWithMachineCoverRows_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n)
    (source : Bits) (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithMachineCoverRows κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  obtain ⟨_,refines⟩ := edgeWithMachineCoverRows_refines
  simpa only [(refines κ source _).1] using edgeWithMachineSampleComparisons_fairTape κ D source parsed

private def vertexMachineDrawsMode (κ : ℕ) (source : Bits) :
    ModeRun (AcceptedPacket (vertexEntry source)) EncodedVertexSolver.Output :=
  fun mode packet tape =>
    let data := packet.1
    let chosen := AddressedPlanAmplification.vertexWithMachineCoverDraws run κ mode data.1 data.2 tape
      (Nat.succ_pos source.length) (vertexRowPrices source data packet.2)
    (chosen.1.map PhysicalAmplifiedVertexSolver.Result.observe,chosen.2)

private def edgeMachineDrawsMode (κ : ℕ) (source : Bits) :
    ModeRun (AcceptedPacket (edgeEntry source)) EncodedEdgeSolver.Output :=
  fun mode packet tape =>
    let data := packet.1
    let chosen := PaidDirectEdgeWire.continueWithPlanWithMachineCoverDraws run κ data.1 mode data.2.1 data.2.2 tape
      (Nat.succ_pos source.length) (edgeFields data source packet.2).2
    (chosen.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe,chosen.2)

def vertexWithMachineCoverDraws (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  pairedWithRows (certifyEntry (vertexEntry source)) (fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs)
    (vertexMachineDrawsMode κ source) id source tape

def edgeWithMachineCoverDraws (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  pairedWithRows (certifyEntry (edgeEntry source)) (fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs)
    (edgeMachineDrawsMode κ source) lineCount source tape

open BinarySolverOuterControls (machineDrawsExtra machineDrawsExtra_eval machineDrawsExtra_mono)

attribute [local irreducible] AddressedPlanAmplification.vertexWithMachineCoverRows
  AddressedPlanAmplification.vertexWithMachineCoverDraws PaidDirectEdgeWire.continueWithPlanWithMachineCoverRows
  PaidDirectEdgeWire.continueWithPlanWithMachineCoverDraws BinarySolverOuterControls.machineDrawsExtra

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem vertexWithMachineCoverDraws_refines (κ : ℕ) (source tape : Bits) :
    let prior := vertexWithMachineCoverRows κ source tape
    let actual := vertexWithMachineCoverDraws κ source tape
    let budget := machineDrawsExtra source.length
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+budget+budget := by
  unfold vertexWithMachineCoverRows vertexWithMachineCoverDraws
  refine pairedWithRows_modes_refine (certifyEntry (vertexEntry source))
    (fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs)
    (vertexMachineDrawsMode κ source) (vertexMachineRowsMode κ source) id source tape (machineDrawsExtra source.length) ?_
  intro ⟨n,data,accepted⟩ _ mode bits
  have fields := vertexRowPrices source data accepted
  have fit := (vertexFields data source accepted).1
  have newer := AddressedPlanAmplification.vertexWithMachineCoverDraws_refines run κ mode data.1 data.2 bits
    (Nat.succ_pos source.length) fields
  let prior := AddressedPlanAmplification.vertexWithMachineCoverRows run κ mode data.1 data.2 bits
    (Nat.succ_pos source.length) fields
  let actual := AddressedPlanAmplification.vertexWithMachineCoverDraws run κ mode data.1 data.2 bits
    (Nat.succ_pos source.length) fields
  change actual.1.map PhysicalAmplifiedVertexSolver.Result.observe =
    prior.1.map PhysicalAmplifiedVertexSolver.Result.observe ∧ actual.2 ≤ prior.2+machineDrawsExtra source.length
  exact ⟨congrArg (Option.map PhysicalAmplifiedVertexSolver.Result.observe) newer.1,
    newer.2.trans (Nat.add_le_add_left (machineDrawsExtra_mono fit) prior.2)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem edgeWithMachineCoverDraws_refines (κ : ℕ) (source tape : Bits) :
    let prior := edgeWithMachineCoverRows κ source tape
    let actual := edgeWithMachineCoverDraws κ source tape
    let budget := machineDrawsExtra source.length
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+budget+budget := by
  unfold edgeWithMachineCoverRows edgeWithMachineCoverDraws
  refine pairedWithRows_modes_refine (certifyEntry (edgeEntry source))
    (fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs)
    (edgeMachineDrawsMode κ source) (edgeMachineRowsMode κ source) lineCount source tape (machineDrawsExtra source.length) ?_
  intro ⟨n,data,accepted⟩ _ mode bits
  obtain ⟨fit,fields⟩ := edgeFields data source accepted
  have newer := PaidDirectEdgeWire.continueWithPlanWithMachineCoverDraws_refines run κ data.1 mode data.2.1 data.2.2 bits
    (Nat.succ_pos source.length) fields
  let prior := PaidDirectEdgeWire.continueWithPlanWithMachineCoverRows run κ data.1 mode data.2.1 data.2.2 bits
    (Nat.succ_pos source.length) fields
  let actual := PaidDirectEdgeWire.continueWithPlanWithMachineCoverDraws run κ data.1 mode data.2.1 data.2.2 bits
    (Nat.succ_pos source.length) fields
  change actual.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
    prior.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe ∧ actual.2 ≤ prior.2+machineDrawsExtra source.length
  exact ⟨newer.1,newer.2.trans (Nat.add_le_add_left (machineDrawsExtra_mono fit) prior.2)⟩

private theorem drawPolynomial (baseline alternative : ℕ → Bits → Bits → ℕ)
    (old : ∃ p : Polynomial ℕ, ∀ κ source tape, baseline κ source tape ≤ p.eval (source.length+κ))
    (new : ∀ κ source tape, alternative κ source tape ≤
      baseline κ source tape+machineDrawsExtra source.length+machineDrawsExtra source.length) :
    ∃ p : Polynomial ℕ, ∀ κ source tape, alternative κ source tape ≤ p.eval (source.length+κ) := by
  obtain ⟨p,paid⟩ := old
  refine ⟨p+machineDrawsExtra X+machineDrawsExtra X,?_⟩
  intro κ source tape
  simp only [eval_add,machineDrawsExtra_eval,eval_X]
  have bound := machineDrawsExtra_mono (Nat.le_add_right source.length κ)
  exact (new κ source tape).trans (Nat.add_le_add (Nat.add_le_add (paid κ source tape) bound) bound)

theorem vertexWithMachineCoverDraws_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithMachineCoverDraws κ source tape).2 ≤ p.eval (source.length+κ) :=
  drawPolynomial _ _ vertexWithMachineCoverRows_polynomial (fun κ source tape => (vertexWithMachineCoverDraws_refines κ source tape).2)

theorem edgeWithMachineCoverDraws_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithMachineCoverDraws κ source tape).2 ≤ p.eval (source.length+κ) :=
  drawPolynomial _ _ edgeWithMachineCoverRows_polynomial (fun κ source tape => (edgeWithMachineCoverDraws_refines κ source tape).2)

theorem vertexWithMachineCoverDraws_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithMachineCoverDraws κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  simpa only [(vertexWithMachineCoverDraws_refines κ source _).1] using vertexWithMachineCoverRows_fairTape κ D source parsed

theorem edgeWithMachineCoverDraws_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n)
    (source : Bits) (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithMachineCoverDraws κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  simpa only [(edgeWithMachineCoverDraws_refines κ source _).1] using edgeWithMachineCoverRows_fairTape κ D source parsed

private def vertexMachineArithmeticMode (κ : ℕ) (source : Bits) :
    ModeRun (AcceptedPacket (vertexEntry source)) EncodedVertexSolver.Output :=
  fun mode packet tape =>
    let data := packet.1
    let chosen := AddressedPlanAmplification.vertexWithMachineCoverArithmetic run κ mode data.1 data.2 tape
      (Nat.succ_pos source.length) (vertexRowPrices source data packet.2)
    (chosen.1.map PhysicalAmplifiedVertexSolver.Result.observe,chosen.2)

private def edgeMachineArithmeticMode (κ : ℕ) (source : Bits) :
    ModeRun (AcceptedPacket (edgeEntry source)) EncodedEdgeSolver.Output :=
  fun mode packet tape =>
    let data := packet.1
    let chosen := PaidDirectEdgeWire.continueWithPlanWithMachineCoverArithmetic run κ data.1 mode data.2.1 data.2.2 tape
      (Nat.succ_pos source.length) (edgeFields data source packet.2).2
    (chosen.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe,chosen.2)

def vertexWithMachineCoverArithmetic (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  pairedWithRows (certifyEntry (vertexEntry source)) (fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs)
    (vertexMachineArithmeticMode κ source) id source tape

def edgeWithMachineCoverArithmetic (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  pairedWithRows (certifyEntry (edgeEntry source)) (fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs)
    (edgeMachineArithmeticMode κ source) lineCount source tape

open BinarySolverOuterControls (machineArithmeticExtra machineArithmeticExtra_eval machineArithmeticExtra_mono)

attribute [local irreducible] AddressedPlanAmplification.vertexWithMachineCoverArithmetic
  PaidDirectEdgeWire.continueWithPlanWithMachineCoverArithmetic BinarySolverOuterControls.machineArithmeticExtra

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem vertexWithMachineCoverArithmetic_refines (κ : ℕ) (source tape : Bits) :
    let previous := vertexWithMachineCoverDraws κ source tape
    let current := vertexWithMachineCoverArithmetic κ source tape
    let budget := machineArithmeticExtra source.length κ
    current.1 = previous.1 ∧ current.2 ≤ previous.2+budget+budget := by
  unfold vertexWithMachineCoverDraws vertexWithMachineCoverArithmetic
  refine pairedWithRows_modes_refine (certifyEntry (vertexEntry source))
    (fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs)
    (vertexMachineArithmeticMode κ source) (vertexMachineDrawsMode κ source) id source tape
    (machineArithmeticExtra source.length κ) ?_
  intro ⟨n,data,accepted⟩ _ mode bits
  have fields := vertexRowPrices source data accepted
  have fit := (vertexFields data source accepted).1
  have comparison := AddressedPlanAmplification.vertexWithMachineCoverArithmetic_refines run κ mode data.1 data.2 bits
    (Nat.succ_pos source.length) fields
  let previous := AddressedPlanAmplification.vertexWithMachineCoverDraws run κ mode data.1 data.2 bits
    (Nat.succ_pos source.length) fields
  let current := AddressedPlanAmplification.vertexWithMachineCoverArithmetic run κ mode data.1 data.2 bits
    (Nat.succ_pos source.length) fields
  change current.1.map PhysicalAmplifiedVertexSolver.Result.observe =
    previous.1.map PhysicalAmplifiedVertexSolver.Result.observe ∧ current.2 ≤ previous.2+machineArithmeticExtra source.length κ
  exact ⟨congrArg (Option.map PhysicalAmplifiedVertexSolver.Result.observe) comparison.1,
    comparison.2.trans (Nat.add_le_add_left (machineArithmeticExtra_mono fit le_rfl) previous.2)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem edgeWithMachineCoverArithmetic_refines (κ : ℕ) (source tape : Bits) :
    let previous := edgeWithMachineCoverDraws κ source tape
    let current := edgeWithMachineCoverArithmetic κ source tape
    let budget := machineArithmeticExtra source.length κ
    current.1 = previous.1 ∧ current.2 ≤ previous.2+budget+budget := by
  unfold edgeWithMachineCoverDraws edgeWithMachineCoverArithmetic
  refine pairedWithRows_modes_refine (certifyEntry (edgeEntry source))
    (fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs)
    (edgeMachineArithmeticMode κ source) (edgeMachineDrawsMode κ source) lineCount source tape
    (machineArithmeticExtra source.length κ) ?_
  intro ⟨n,data,accepted⟩ _ mode bits
  obtain ⟨fit,fields⟩ := edgeFields data source accepted
  have comparison := PaidDirectEdgeWire.continueWithPlanWithMachineCoverArithmetic_refines run κ data.1 mode data.2.1 data.2.2 bits
    (Nat.succ_pos source.length) fields
  let previous := PaidDirectEdgeWire.continueWithPlanWithMachineCoverDraws run κ data.1 mode data.2.1 data.2.2 bits
    (Nat.succ_pos source.length) fields
  let current := PaidDirectEdgeWire.continueWithPlanWithMachineCoverArithmetic run κ data.1 mode data.2.1 data.2.2 bits
    (Nat.succ_pos source.length) fields
  change current.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
    previous.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe ∧ current.2 ≤ previous.2+machineArithmeticExtra source.length κ
  exact ⟨comparison.1,comparison.2.trans (Nat.add_le_add_left (machineArithmeticExtra_mono fit le_rfl) previous.2)⟩

private theorem arithmeticPolynomial (baseline alternative : ℕ → Bits → Bits → ℕ)
    (old : ∃ p : Polynomial ℕ, ∀ κ source tape, baseline κ source tape ≤ p.eval (source.length+κ))
    (new : ∀ κ source tape, alternative κ source tape ≤
      baseline κ source tape+machineArithmeticExtra source.length κ+machineArithmeticExtra source.length κ) :
    ∃ p : Polynomial ℕ, ∀ κ source tape, alternative κ source tape ≤ p.eval (source.length+κ) := by
  obtain ⟨p,paid⟩ := old
  refine ⟨p+machineArithmeticExtra X X+machineArithmeticExtra X X,?_⟩
  intro κ source tape
  simp only [eval_add,machineArithmeticExtra_eval,eval_X]
  have allowance := machineArithmeticExtra_mono (Nat.le_add_right source.length κ) (Nat.le_add_left κ source.length)
  exact (new κ source tape).trans (Nat.add_le_add (Nat.add_le_add (paid κ source tape) allowance) allowance)

theorem vertexWithMachineCoverArithmetic_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithMachineCoverArithmetic κ source tape).2 ≤ p.eval (source.length+κ) :=
  arithmeticPolynomial _ _ vertexWithMachineCoverDraws_polynomial
    (fun κ source tape => (vertexWithMachineCoverArithmetic_refines κ source tape).2)

theorem edgeWithMachineCoverArithmetic_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithMachineCoverArithmetic κ source tape).2 ≤ p.eval (source.length+κ) :=
  arithmeticPolynomial _ _ edgeWithMachineCoverDraws_polynomial
    (fun κ source tape => (edgeWithMachineCoverArithmetic_refines κ source tape).2)

theorem vertexWithMachineCoverArithmetic_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithMachineCoverArithmetic κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  simpa only [(vertexWithMachineCoverArithmetic_refines κ source _).1] using vertexWithMachineCoverDraws_fairTape κ D source parsed

theorem edgeWithMachineCoverArithmetic_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n)
    (source : Bits) (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithMachineCoverArithmetic κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  simpa only [(edgeWithMachineCoverArithmetic_refines κ source _).1] using edgeWithMachineCoverDraws_fairTape κ D source parsed

private def certifyFrom {Data : ℕ → Type} (current model : Read (Σ n, Data n))
    (equal : current.1 = model.1) : Read (Σ n, AcceptedPacket model n) :=
  let result : Option (Σ n, AcceptedPacket model n) := match parsed : current.1 with
    | none => none
    | some ⟨n,data⟩ => some ⟨n,⟨data,equal.symm.trans parsed⟩⟩
  (result,current.2)

private theorem certifyFrom_value {Data : ℕ → Type} (current model : Read (Σ n, Data n))
    (equal : current.1 = model.1) : (certifyFrom current model equal).1 = (certifyEntry model).1 := by
  obtain ⟨found,currentPaid⟩ := current
  obtain ⟨prior,modelPaid⟩ := model
  change found = prior at equal
  subst prior
  cases found with
  | none => rfl
  | some packet => cases packet; rfl

private theorem pairedWithRows_replace_entry {Data Out : ℕ → Type} (current model : Read (Σ n, Data n))
    (equal : current.1 = model.1) (rows : Rows (AcceptedPacket model) Out) (mode : ModeRun (AcceptedPacket model) Out)
    (count : ℕ → ℕ) (source tape : Bits) :
    let before := pairedWithRows (certifyEntry model) rows mode count source tape
    let after := pairedWithRows (certifyFrom current model equal) rows mode count source tape
    after.1 = before.1 ∧ after.2+model.2 = before.2+current.2 := by
  have newPaid : (certifyFrom current model equal).2 = current.2 := rfl
  have oldPaid : (certifyEntry model).2 = model.2 := rfl
  unfold pairedWithRows
  change (Read.bind (certifyFrom current model equal) _).1 = (Read.bind (certifyEntry model) _).1 ∧
    (Read.bind (certifyFrom current model equal) _).2+model.2 =
      (Read.bind (certifyEntry model) _).2+current.2
  simp only [Read.bind,certifyFrom_value current model equal,newPaid,oldPaid]
  cases (certifyEntry model).1 <;> simp only [true_and]
  all_goals omega

private theorem compactVertexEntry_same (source : Bits) :
    (AddressedCompactFramedWires.vertexEntry source).1 = (vertexEntry source).1 :=
  (AddressedCompactFramedWires.vertexEntry_value source).trans (vertexEntry_value source).symm

private theorem compactEdgeEntry_same (source : Bits) :
    (AddressedCompactFramedWires.edgeEntry source).1 = (edgeEntry source).1 :=
  (AddressedCompactFramedWires.edgeEntry_value source).trans (edgeEntry_value source).symm

def vertexWithCompactMachineCoverArithmetic (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  let entry := certifyFrom (AddressedCompactFramedWires.vertexEntry source) (vertexEntry source) (compactVertexEntry_same source)
  pairedWithRows entry (fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs)
    (vertexMachineArithmeticMode κ source) id source tape

def edgeWithCompactMachineCoverArithmetic (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  let entry := certifyFrom (AddressedCompactFramedWires.edgeEntry source) (edgeEntry source) (compactEdgeEntry_same source)
  pairedWithRows entry (fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs)
    (edgeMachineArithmeticMode κ source) lineCount source tape

theorem vertexWithCompactMachineCoverArithmetic_refines (κ : ℕ) (source tape : Bits) :
    let prior := vertexWithMachineCoverArithmetic κ source tape
    let actual := vertexWithCompactMachineCoverArithmetic κ source tape
    actual.1 = prior.1 ∧ actual.2+(vertexEntry source).2 =
      prior.2+(AddressedCompactFramedWires.vertexEntry source).2 :=
  pairedWithRows_replace_entry (AddressedCompactFramedWires.vertexEntry source) (vertexEntry source)
    (compactVertexEntry_same source) (fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs)
    (vertexMachineArithmeticMode κ source) id source tape

theorem edgeWithCompactMachineCoverArithmetic_refines (κ : ℕ) (source tape : Bits) :
    let prior := edgeWithMachineCoverArithmetic κ source tape
    let actual := edgeWithCompactMachineCoverArithmetic κ source tape
    actual.1 = prior.1 ∧ actual.2+(edgeEntry source).2 =
      prior.2+(AddressedCompactFramedWires.edgeEntry source).2 :=
  pairedWithRows_replace_entry (AddressedCompactFramedWires.edgeEntry source) (edgeEntry source)
    (compactEdgeEntry_same source) (fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs)
    (edgeMachineArithmeticMode κ source) lineCount source tape

private theorem compactVertexEntry_polynomial :
    ∃ p : Polynomial ℕ, ∀ source, (AddressedCompactFramedWires.vertexEntry source).2 ≤ p.eval source.length := by
  open AddressedCompactSourceInput (validationPolynomial validationPolynomial_eval) in
  exact AddressedFractionalEntry.vertexWithReader_polynomial AddressedCompactSourceInput.vertex
    AddressedCompactSourceInput.vertex_value validationPolynomial
    (fun source => (AddressedCompactSourceInput.vertex_paid source).trans_eq (validationPolynomial_eval source.length).symm)
    AddressedCompactFractional.run AddressedCompactFractional.run_polynomial

private theorem compactEdgeEntry_polynomial :
    ∃ p : Polynomial ℕ, ∀ source, (AddressedCompactFramedWires.edgeEntry source).2 ≤ p.eval source.length := by
  open AddressedCompactSourceInput (validationPolynomial validationPolynomial_eval) in
  exact AddressedFractionalEntry.edgeWithReader_polynomial AddressedCompactSourceInput.edge
    AddressedCompactSourceInput.edge_value validationPolynomial
    (fun source => (AddressedCompactSourceInput.edge_paid source).trans_eq (validationPolynomial_eval source.length).symm)
    AddressedCompactFractional.run AddressedCompactFractional.run_polynomial

theorem vertexWithCompactMachineCoverArithmetic_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithCompactMachineCoverArithmetic κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨q,cap⟩ := compactVertexEntry_polynomial
  refine scoringWork q (fun κ source tape => ?_) vertexWithMachineCoverArithmetic_polynomial
  have replace := (vertexWithCompactMachineCoverArithmetic_refines κ source tape).2
  have entry := cap source
  omega

theorem edgeWithCompactMachineCoverArithmetic_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithCompactMachineCoverArithmetic κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨q,cap⟩ := compactEdgeEntry_polynomial
  refine scoringWork q (fun κ source tape => ?_) edgeWithMachineCoverArithmetic_polynomial
  have replace := (edgeWithCompactMachineCoverArithmetic_refines κ source tape).2
  have entry := cap source
  omega

theorem vertexWithCompactMachineCoverArithmetic_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithCompactMachineCoverArithmetic κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  simpa only [(vertexWithCompactMachineCoverArithmetic_refines κ source _).1] using
    vertexWithMachineCoverArithmetic_fairTape κ D source parsed

theorem edgeWithCompactMachineCoverArithmetic_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n)
    (source : Bits) (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithCompactMachineCoverArithmetic κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  simpa only [(edgeWithCompactMachineCoverArithmetic_refines κ source _).1] using
    edgeWithMachineCoverArithmetic_fairTape κ D source parsed

private def vertexProjectionArithmeticMode (κ : ℕ) (source : Bits) :
    ModeRun (AcceptedPacket (vertexEntry source)) EncodedVertexSolver.Output :=
  fun mode packet tape =>
    let data := packet.1
    let chosen := AddressedPlanAmplification.vertexWithMachineCoverArithmetic
      AddressedShortcutProjectionRounding.run κ mode data.1 data.2 tape (Nat.succ_pos source.length)
      (vertexRowPrices source data packet.2)
    (chosen.1.map PhysicalAmplifiedVertexSolver.Result.observe,chosen.2)

private def edgeProjectionArithmeticMode (κ : ℕ) (source : Bits) :
    ModeRun (AcceptedPacket (edgeEntry source)) EncodedEdgeSolver.Output :=
  fun mode packet tape =>
    let data := packet.1
    let chosen := PaidDirectEdgeWire.continueWithPlanWithMachineCoverArithmetic
      AddressedShortcutProjectionRounding.run κ data.1 mode data.2.1 data.2.2 tape (Nat.succ_pos source.length)
      (edgeFields data source packet.2).2
    (chosen.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe,chosen.2)

def vertexWithCompactProjectionArithmetic (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  let entry := certifyFrom (AddressedCompactFramedWires.vertexEntry source) (vertexEntry source) (compactVertexEntry_same source)
  pairedWithRows entry (fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs)
    (vertexProjectionArithmeticMode κ source) id source tape

def edgeWithCompactProjectionArithmetic (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  let entry := certifyFrom (AddressedCompactFramedWires.edgeEntry source) (edgeEntry source) (compactEdgeEntry_same source)
  pairedWithRows entry (fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs)
    (edgeProjectionArithmeticMode κ source) lineCount source tape

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
theorem vertexWithCompactProjectionArithmetic_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    let actual := vertexWithCompactProjectionArithmetic κ source tape
    let prior := vertexWithCompactMachineCoverArithmetic κ source tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q,work⟩ := AddressedArithmeticRecordedWork.vertex AddressedShortcutProjectionRounding.run
    AddressedShortcutProjectionRounding.run_accounted AddressedShortcutProjectionRounding.run_polynomial
  let pad : Polynomial ℕ := PaidFramedVertexWire.vertexMeasureBound+X+1
  refine ⟨q.comp pad,?_⟩
  intro κ source tape
  simp only [eval_comp]
  unfold vertexWithCompactProjectionArithmetic vertexWithCompactMachineCoverArithmetic
  apply pairedWithRows_modes_refine
  intro ⟨n,data,accepted⟩ _ mode bits
  have stated := accepted
  rw [vertexEntry_value] at stated
  cases parsed : EncodedVertexInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at stated
  | some packet =>
    obtain ⟨m,D⟩ := packet
    rw [parsed,Option.map_some] at stated
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    have matched := Option.some.inj stated
    change (⟨m,D,plan⟩ : Σ j, VertexData j) = ⟨n,data⟩ at matched
    cases matched
    have fields := vertexRowPrices source (D,plan) accepted
    have next := AddressedArithmeticRoundObservation.vertex AddressedShortcutProjectionRounding.run
      AddressedShortcutProjectionRounding.run_observe AddressedShortcutProjectionRounding.run_accounted
      AddressedShortcutProjectionRounding.run_polynomial κ mode D bits (Nat.succ_pos source.length) fields
    have before := AddressedArithmeticRoundObservation.vertex run AddressedRowClosurePairedWires.run_observe
      run_accounted run_polynomial κ mode D bits (Nat.succ_pos source.length) fields
    have measured := PaidFramedVertexWire.vertexMeasure_le parsed κ
    have measure : PhysicalSolverCostEnvelope.vertexSize D κ+(source.length+1) ≤ pad.eval (source.length+κ) := by
      simp only [pad,eval_add,eval_X,eval_one]
      omega
    have paid := (work κ mode D bits (Nat.succ_pos source.length) fields).trans (eval_mono q measure)
    exact ⟨next.trans before.symm,paid.trans (Nat.le_add_left _ _)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem edgeWithCompactProjectionArithmetic_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    let actual := edgeWithCompactProjectionArithmetic κ source tape
    let prior := edgeWithCompactMachineCoverArithmetic κ source tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨q,work⟩ := AddressedArithmeticRecordedWork.edge AddressedShortcutProjectionRounding.run
    AddressedShortcutProjectionRounding.run_accounted AddressedShortcutProjectionRounding.run_polynomial
  let pad : Polynomial ℕ := 3*X+1
  refine ⟨q.comp pad,?_⟩
  intro κ source tape
  simp only [eval_comp]
  unfold edgeWithCompactProjectionArithmetic edgeWithCompactMachineCoverArithmetic
  apply pairedWithRows_modes_refine
  intro ⟨n,data,accepted⟩ _ mode bits
  have stated := accepted
  rw [edgeEntry_value] at stated
  cases parsed : EncodedEdgeInput.parse source with
  | none => simp only [parsed,Option.map_none,reduceCtorEq] at stated
  | some packet =>
    obtain ⟨m,input⟩ := packet
    rw [parsed,Option.map_some] at stated
    let raw := EncodedEdgeInput.decodeInput input
    let line := PhysicalEdgeSolver.binaryLineInput raw
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
    have matched := Option.some.inj stated
    change (⟨m,raw,line,plan⟩ : Σ j, EdgeData j) = ⟨n,data⟩ at matched
    cases matched
    have reader : (ChargedSourceAssembly.edge source).1 = some ⟨n,input⟩ := by
      rwa [ChargedSourceAssembly.edge_value]
    obtain ⟨dimension,demands,encoded⟩ := ChargedSourceAssembly.edge_dimensions reader
    have prices (u v : Fin n) : raw.costs[u.val][v.val].num.size ≤ source.length+1 ∧
        raw.costs[u.val][v.val].den.size ≤ source.length+1 := by
      simpa only [raw,PhysicalBinaryEdgeWire.decode_value] using PaidDirectEdgeWire.decoded_price_widths input encoded u v
    have fields := (edgeFields (raw,line,plan) source accepted).2
    have lineFields : ∀ i, StoredBounded
        (BinaryFractionalRows.get (PhysicalAmplifiedBinaryEdge.lineWithCost raw).1.costs i) (source.length+1) := by
      simpa only [PhysicalAmplifiedBinaryEdge.line_value] using fields
    have next := AddressedArithmeticRoundObservation.edge AddressedShortcutProjectionRounding.run
      AddressedShortcutProjectionRounding.run_observe AddressedShortcutProjectionRounding.run_accounted
      AddressedShortcutProjectionRounding.run_polynomial κ raw mode bits (Nat.succ_pos source.length) prices lineFields
    have before := AddressedArithmeticRoundObservation.edge run AddressedRowClosurePairedWires.run_observe
      run_accounted run_polynomial κ raw mode bits (Nat.succ_pos source.length) prices lineFields
    have measure : n+raw.demands.length+(source.length+1)+κ ≤ pad.eval (source.length+κ) := by
      change n+input.demands.length+(source.length+1)+κ ≤ _
      simp only [pad,eval_add,eval_ofNat,eval_mul,eval_X,eval_one]
      omega
    have paid := (work κ raw mode bits (Nat.succ_pos source.length) prices lineFields).trans (eval_mono q measure)
    refine ⟨?_,?_⟩
    · simpa only [PhysicalAmplifiedBinaryEdge.line_value, edgeProjectionArithmeticMode, edgeMachineArithmeticMode,
        line, plan] using next.trans before.symm
    · have actual : (edgeProjectionArithmeticMode κ source mode ⟨(raw,line,plan),accepted⟩ bits).2 ≤
          q.eval (pad.eval (source.length+κ)) := by
        simpa only [PhysicalAmplifiedBinaryEdge.line_value,edgeProjectionArithmeticMode,line,plan] using paid
      exact actual.trans (Nat.le_add_left _ _)

theorem vertexWithCompactProjectionArithmetic_value (κ : ℕ) (source tape : Bits) :
    (vertexWithCompactProjectionArithmetic κ source tape).1 = (vertexWithCompactMachineCoverArithmetic κ source tape).1 := by
  obtain ⟨_,refines⟩ := vertexWithCompactProjectionArithmetic_refines
  exact (refines κ source tape).1

theorem edgeWithCompactProjectionArithmetic_value (κ : ℕ) (source tape : Bits) :
    (edgeWithCompactProjectionArithmetic κ source tape).1 = (edgeWithCompactMachineCoverArithmetic κ source tape).1 := by
  obtain ⟨_,refines⟩ := edgeWithCompactProjectionArithmetic_refines
  exact (refines κ source tape).1

theorem vertexWithCompactProjectionArithmetic_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithCompactProjectionArithmetic κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨q,extra⟩ := vertexWithCompactProjectionArithmetic_refines
  obtain ⟨p,prior⟩ := vertexWithCompactMachineCoverArithmetic_polynomial
  refine ⟨p+q+q,fun κ source tape => ?_⟩
  simp only [eval_add]
  exact (extra κ source tape).2.trans (Nat.add_le_add_right (Nat.add_le_add_right (prior κ source tape) _) _)

theorem edgeWithCompactProjectionArithmetic_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithCompactProjectionArithmetic κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨q,extra⟩ := edgeWithCompactProjectionArithmetic_refines
  obtain ⟨p,prior⟩ := edgeWithCompactMachineCoverArithmetic_polynomial
  refine ⟨p+q+q,fun κ source tape => ?_⟩
  simp only [eval_add]
  exact (extra κ source tape).2.trans (Nat.add_le_add_right (Nat.add_le_add_right (prior κ source tape) _) _)

theorem vertexWithCompactProjectionArithmetic_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithCompactProjectionArithmetic κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  simpa only [vertexWithCompactProjectionArithmetic_value] using
    vertexWithCompactMachineCoverArithmetic_fairTape κ D source parsed

theorem edgeWithCompactProjectionArithmetic_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n)
    (source : Bits) (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithCompactProjectionArithmetic κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  simpa only [edgeWithCompactProjectionArithmetic_value] using
    edgeWithCompactMachineCoverArithmetic_fairTape κ D source parsed

private def comparisonCount (line : Bool) (length : ℕ) : ℕ :=
  if line then lineCount length else length

private def pairedWithSourceControls {Data Out : ℕ → Type} (entry : Read (Σ n, Data n))
    (rows : Rows Data Out) (mode : ModeRun Data Out) (line : Bool) (source tape : Bits) : Read (Σ n, Out n × Bits) :=
  entry >>= fun ⟨n,data⟩ =>
    let shape := AddressedSourceComparisonControls.prepare line source
    let result := MachinePairedRowSearch.run (rows data) shape.rowCount shape.fieldWidth
      (mode .mass data) (mode .size data) tape
    (result.1.map (fun out => ⟨n,out⟩),result.2+6+shape.paid)

private theorem pairedWithSourceControls_refines {Data Out : ℕ → Type} (entry : Read (Σ n, Data n))
    (rows : Rows Data Out) (mode : ModeRun Data Out) (line : Bool) (source tape : Bits) :
    let prior := pairedWithRows entry rows mode (comparisonCount line) source tape
    let actual := pairedWithSourceControls entry rows mode line source tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+AddressedSourceComparisonControls.budget source.length := by
  let shape := AddressedSourceComparisonControls.prepare line source
  obtain ⟨count,width,work⟩ := AddressedSourceComparisonControls.prepare_spec line source
  change (AddressedSourceComparisonControls.prepare line source).rowCount = comparisonCount line source.length at count
  change (AddressedSourceComparisonControls.prepare line source).fieldWidth = source.length+1 at width
  change shape.paid ≤ AddressedSourceComparisonControls.budget source.length at work
  unfold pairedWithSourceControls pairedWithRows
  change (Read.bind entry _).1 = (Read.bind entry _).1 ∧ (Read.bind entry _).2 ≤ (Read.bind entry _).2+_
  cases found : entry.1 with
  | none => simp only [Read.bind,found,true_and,Nat.le_add_right]
  | some packet =>
    obtain ⟨n,data⟩ := packet
    let reached := MachinePairedRowSearch.run (rows data) (comparisonCount line source.length) (source.length+1)
      (mode .mass data) (mode .size data) tape
    simp only [Read.bind,found,count,width,true_and]
    change entry.2+(reached.2+6+shape.paid) ≤
      entry.2+(reached.2+6+controls source.length)+AddressedSourceComparisonControls.budget source.length
    omega

def vertexWithProjectionSourceControls (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  pairedWithSourceControls (certifyEntry (vertexEntry source)) (fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs)
    (vertexProjectionArithmeticMode κ source) false source tape

def edgeWithProjectionSourceControls (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  pairedWithSourceControls (certifyEntry (edgeEntry source)) (fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs)
    (edgeProjectionArithmeticMode κ source) true source tape

theorem vertexWithProjectionSourceControls_refines (κ : ℕ) (source tape : Bits) :
    let prior := vertexWithCompactProjectionArithmetic κ source tape
    let actual := vertexWithProjectionSourceControls κ source tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+(vertexEntry source).2+AddressedSourceComparisonControls.budget source.length := by
  let rows : Rows (AcceptedPacket (vertexEntry source)) EncodedVertexSolver.Output :=
    fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs
  let mode : ModeRun (AcceptedPacket (vertexEntry source)) EncodedVertexSolver.Output :=
    @vertexProjectionArithmeticMode κ source
  let plain := pairedWithRows (certifyEntry (vertexEntry source)) rows mode id source tape
  have shape := pairedWithSourceControls_refines (certifyEntry (vertexEntry source)) rows mode false source tape
  have entry := pairedWithRows_replace_entry (AddressedCompactFramedWires.vertexEntry source) (vertexEntry source)
    (compactVertexEntry_same source) rows mode id source tape
  change (vertexWithProjectionSourceControls κ source tape).1 = plain.1 ∧
    (vertexWithProjectionSourceControls κ source tape).2 ≤ plain.2+AddressedSourceComparisonControls.budget source.length at shape
  change (vertexWithCompactProjectionArithmetic κ source tape).1 = plain.1 ∧
    (vertexWithCompactProjectionArithmetic κ source tape).2+(vertexEntry source).2 =
      plain.2+(AddressedCompactFramedWires.vertexEntry source).2 at entry
  exact ⟨shape.1.trans entry.1.symm, by have bound := shape.2; have work := entry.2; omega⟩

theorem edgeWithProjectionSourceControls_refines (κ : ℕ) (source tape : Bits) :
    let prior := edgeWithCompactProjectionArithmetic κ source tape
    let actual := edgeWithProjectionSourceControls κ source tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+(edgeEntry source).2+AddressedSourceComparisonControls.budget source.length := by
  let rows : Rows (AcceptedPacket (edgeEntry source)) EncodedEdgeSolver.Output :=
    fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs
  let mode : ModeRun (AcceptedPacket (edgeEntry source)) EncodedEdgeSolver.Output :=
    @edgeProjectionArithmeticMode κ source
  let plain := pairedWithRows (certifyEntry (edgeEntry source)) rows mode lineCount source tape
  have shape := pairedWithSourceControls_refines (certifyEntry (edgeEntry source)) rows mode true source tape
  have entry := pairedWithRows_replace_entry (AddressedCompactFramedWires.edgeEntry source) (edgeEntry source)
    (compactEdgeEntry_same source) rows mode lineCount source tape
  change (edgeWithProjectionSourceControls κ source tape).1 = plain.1 ∧
    (edgeWithProjectionSourceControls κ source tape).2 ≤ plain.2+AddressedSourceComparisonControls.budget source.length at shape
  change (edgeWithCompactProjectionArithmetic κ source tape).1 = plain.1 ∧
    (edgeWithCompactProjectionArithmetic κ source tape).2+(edgeEntry source).2 =
      plain.2+(AddressedCompactFramedWires.edgeEntry source).2 at entry
  exact ⟨shape.1.trans entry.1.symm, by have bound := shape.2; have work := entry.2; omega⟩

theorem vertexWithProjectionSourceControls_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithProjectionSourceControls κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨q,paid⟩ := AddressedBinaryPlanWires.vertexEntry_polynomial
  refine scoringWork (q+AddressedSourceComparisonControls.budget X) (fun κ source tape => ?_)
    vertexWithCompactProjectionArithmetic_polynomial
  have bounds := (vertexWithProjectionSourceControls_refines κ source tape).2
  have entry := paid source
  simp only [eval_add,AddressedSourceComparisonControls.budget_eval,eval_X]
  omega

theorem edgeWithProjectionSourceControls_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithProjectionSourceControls κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨q,paid⟩ := AddressedBinaryPlanWires.edgeEntry_polynomial
  refine scoringWork (q+AddressedSourceComparisonControls.budget X) (fun κ source tape => ?_)
    edgeWithCompactProjectionArithmetic_polynomial
  have bounds := (edgeWithProjectionSourceControls_refines κ source tape).2
  have entry := paid source
  simp only [eval_add,AddressedSourceComparisonControls.budget_eval,eval_X]
  omega

theorem vertexWithProjectionSourceControls_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithProjectionSourceControls κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  simpa only [(vertexWithProjectionSourceControls_refines κ source _).1] using
    vertexWithCompactProjectionArithmetic_fairTape κ D source parsed

theorem edgeWithProjectionSourceControls_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n)
    (source : Bits) (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithProjectionSourceControls κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  simpa only [(edgeWithProjectionSourceControls_refines κ source _).1] using
    edgeWithCompactProjectionArithmetic_fairTape κ D source parsed

private def pairedWithSharedSourceControls {Data Out : ℕ → Type} (entry : Read (Σ n, Data n))
    (rows : Rows Data Out) (line : Bool) (source : Bits)
    (mode : (width : ℕ) → width=source.length+1 → ModeRun Data Out) (tape : Bits) :
    Read (Σ n, Out n × Bits) :=
  entry >>= fun ⟨n,data⟩ =>
    let shape := AddressedSourceComparisonControls.prepare line source
    let width : shape.fieldWidth=source.length+1 :=
      (AddressedSourceComparisonControls.prepare_spec line source).2.1
    let solver := mode shape.fieldWidth width
    let result := MachinePairedRowSearch.run (rows data) shape.rowCount shape.fieldWidth
      (solver .mass data) (solver .size data) tape
    (result.1.map (fun out => ⟨n,out⟩),result.2+6+shape.paid)

private theorem modeAtWidth_eq {T : Type} {width expected : ℕ}
    (mode : (w : ℕ) → w=expected → T) (same : width=expected) :
    mode width same=mode expected rfl := by
  cases same
  rfl

private theorem pairedWithSharedSourceControls_eq {Data Out : ℕ → Type} (entry : Read (Σ n, Data n))
    (rows : Rows Data Out) (line : Bool) (source : Bits)
    (mode : (width : ℕ) → width=source.length+1 → ModeRun Data Out) (tape : Bits) :
    pairedWithSharedSourceControls entry rows line source mode tape=
      pairedWithSourceControls entry rows (mode (source.length+1) rfl) line source tape := by
  have same := modeAtWidth_eq mode (AddressedSourceComparisonControls.prepare_spec line source).2.1
  simp only [pairedWithSharedSourceControls,pairedWithSourceControls,same]

private def vertexProjectionModeAtWidth (κ : ℕ) (source : Bits) (width : ℕ) (same : width=source.length+1) :
    ModeRun (AcceptedPacket (vertexEntry source)) EncodedVertexSolver.Output :=
  fun mode packet tape =>
    let data := packet.1
    let chosen := AddressedPlanAmplification.vertexWithMachineCoverArithmetic (width:=width)
      AddressedShortcutProjectionRounding.run κ mode data.1 data.2 tape
      (by rw [same]; exact Nat.succ_pos _) (by rw [same]; exact vertexRowPrices source data packet.2)
    (chosen.1.map PhysicalAmplifiedVertexSolver.Result.observe,chosen.2)

private def edgeProjectionModeAtWidth (κ : ℕ) (source : Bits) (width : ℕ) (same : width=source.length+1) :
    ModeRun (AcceptedPacket (edgeEntry source)) EncodedEdgeSolver.Output :=
  fun mode packet tape =>
    let data := packet.1
    let chosen := PaidDirectEdgeWire.continueWithPlanWithMachineCoverArithmetic (width:=width)
      AddressedShortcutProjectionRounding.run κ data.1 mode data.2.1 data.2.2 tape
      (by rw [same]; exact Nat.succ_pos _) (by rw [same]; exact (edgeFields data source packet.2).2)
    (chosen.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe,chosen.2)

/-- Both reached modes and the final comparison use the same computed field
width. Frame and fractional-plan failures occur before this computation. -/
def vertexWithSharedProjectionControls (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  pairedWithSharedSourceControls (certifyEntry (vertexEntry source))
    (fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs) false source
    (vertexProjectionModeAtWidth κ source) tape

def edgeWithSharedProjectionControls (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  pairedWithSharedSourceControls (certifyEntry (edgeEntry source))
    (fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs) true source
    (edgeProjectionModeAtWidth κ source) tape

theorem vertexWithSharedProjectionControls_eq (κ : ℕ) (source tape : Bits) :
    vertexWithSharedProjectionControls κ source tape=vertexWithProjectionSourceControls κ source tape := by
  unfold vertexWithSharedProjectionControls vertexWithProjectionSourceControls
  rw [pairedWithSharedSourceControls_eq]; rfl

theorem edgeWithSharedProjectionControls_eq (κ : ℕ) (source tape : Bits) :
    edgeWithSharedProjectionControls κ source tape=edgeWithProjectionSourceControls κ source tape := by
  unfold edgeWithSharedProjectionControls edgeWithProjectionSourceControls
  rw [pairedWithSharedSourceControls_eq]; rfl

theorem vertexWithSharedProjectionControls_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithSharedProjectionControls κ source tape).2 ≤ p.eval (source.length+κ) := by
  simpa only [vertexWithSharedProjectionControls_eq] using vertexWithProjectionSourceControls_polynomial

theorem edgeWithSharedProjectionControls_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithSharedProjectionControls κ source tape).2 ≤ p.eval (source.length+κ) := by
  simpa only [edgeWithSharedProjectionControls_eq] using edgeWithProjectionSourceControls_polynomial

private theorem pairedWithSharedSourceControls_replace_entry {Data Out : ℕ → Type}
    (current model : Read (Σ n, Data n)) (equal : current.1 = model.1)
    (rows : Rows (AcceptedPacket model) Out) (line : Bool) (source : Bits)
    (mode : (width : ℕ) → width = source.length + 1 → ModeRun (AcceptedPacket model) Out)
    (tape : Bits) :
    let before := pairedWithSharedSourceControls (certifyEntry model) rows line source mode tape
    let after := pairedWithSharedSourceControls (certifyFrom current model equal) rows line source mode tape
    after.1 = before.1 ∧ after.2 + model.2 = before.2 + current.2 := by
  have currentPaid : (certifyFrom current model equal).2 = current.2 := rfl
  have modelPaid : (certifyEntry model).2 = model.2 := rfl
  unfold pairedWithSharedSourceControls
  change (Read.bind (certifyFrom current model equal) _).1 = (Read.bind (certifyEntry model) _).1 ∧
    (Read.bind (certifyFrom current model equal) _).2 + model.2 =
      (Read.bind (certifyEntry model) _).2 + current.2
  simp only [Read.bind, certifyFrom_value current model equal, currentPaid, modelPaid]
  cases (certifyEntry model).1 <;> simp only [true_and]
  all_goals omega

/-- Supply a different fractional solver while sharing the actual source
controls across both modes and the final machine comparison. -/
def vertexUsingSharedProjection (entry : Bits → Read (Σ n, VertexData n))
    (sound : ∀ source, (entry source).1 = (vertexEntry source).1)
    (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  pairedWithSharedSourceControls (certifyFrom (entry source) (vertexEntry source) (sound source))
    (fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs) false source
    (vertexProjectionModeAtWidth κ source) tape

def edgeUsingSharedProjection (entry : Bits → Read (Σ n, EdgeData n))
    (sound : ∀ source, (entry source).1 = (edgeEntry source).1)
    (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  pairedWithSharedSourceControls (certifyFrom (entry source) (edgeEntry source) (sound source))
    (fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs) true source
    (edgeProjectionModeAtWidth κ source) tape

theorem vertexUsingSharedProjection_refines (entry : Bits → Read (Σ n, VertexData n))
    (sound : ∀ source, (entry source).1 = (vertexEntry source).1) (κ : ℕ) (source tape : Bits) :
    let model := vertexWithSharedProjectionControls κ source tape
    let actual := vertexUsingSharedProjection entry sound κ source tape
    actual.1 = model.1 ∧ actual.2 + (vertexEntry source).2 = model.2 + (entry source).2 :=
  pairedWithSharedSourceControls_replace_entry (entry source) (vertexEntry source) (sound source)
    (fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs) false source
    (vertexProjectionModeAtWidth κ source) tape

theorem edgeUsingSharedProjection_refines (entry : Bits → Read (Σ n, EdgeData n))
    (sound : ∀ source, (entry source).1 = (edgeEntry source).1) (κ : ℕ) (source tape : Bits) :
    let model := edgeWithSharedProjectionControls κ source tape
    let actual := edgeUsingSharedProjection entry sound κ source tape
    actual.1 = model.1 ∧ actual.2 + (edgeEntry source).2 = model.2 + (entry source).2 :=
  pairedWithSharedSourceControls_replace_entry (entry source) (edgeEntry source) (sound source)
    (fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs) true source
    (edgeProjectionModeAtWidth κ source) tape

theorem vertexUsingSharedProjection_polynomial (entry : Bits → Read (Σ n, VertexData n))
    (sound : ∀ source, (entry source).1 = (vertexEntry source).1)
    (bounded : ∃ p : Polynomial ℕ, ∀ source, (entry source).2 ≤ p.eval source.length) :
    ∃ p : Polynomial ℕ, ∀ κ source tape,
      (vertexUsingSharedProjection entry sound κ source tape).2 ≤ p.eval (source.length + κ) := by
  obtain ⟨q, paid⟩ := bounded
  refine scoringWork q (fun κ source tape => ?_) vertexWithSharedProjectionControls_polynomial
  have sameFee := (vertexUsingSharedProjection_refines entry sound κ source tape).2
  have limit := paid source
  omega

theorem edgeUsingSharedProjection_polynomial (entry : Bits → Read (Σ n, EdgeData n))
    (sound : ∀ source, (entry source).1 = (edgeEntry source).1)
    (bounded : ∃ p : Polynomial ℕ, ∀ source, (entry source).2 ≤ p.eval source.length) :
    ∃ p : Polynomial ℕ, ∀ κ source tape,
      (edgeUsingSharedProjection entry sound κ source tape).2 ≤ p.eval (source.length + κ) := by
  obtain ⟨q, paid⟩ := bounded
  refine scoringWork q (fun κ source tape => ?_) edgeWithSharedProjectionControls_polynomial
  have sameFee := (edgeUsingSharedProjection_refines entry sound κ source tape).2
  have limit := paid source
  omega

theorem vertexWithSharedProjectionControls_value (κ : ℕ) (source tape : Bits) :
    (vertexWithSharedProjectionControls κ source tape).1 = (AddressedPairedVertex.run κ source tape).1 := by
  obtain ⟨_,coverRows⟩ := vertexWithMachineCoverRows_refines
  obtain ⟨_,restored⟩ := vertexWithStreamedSampleRestoration_refines
  obtain ⟨_,shared⟩ := vertexWithSharedLiveStorage_refines
  obtain ⟨_,live⟩ := vertexWithLiveSampleStorage_refines
  rw [vertexWithSharedProjectionControls_eq, (vertexWithProjectionSourceControls_refines κ source tape).1,
    vertexWithCompactProjectionArithmetic_value, (vertexWithCompactMachineCoverArithmetic_refines κ source tape).1,
    (vertexWithMachineCoverArithmetic_refines κ source tape).1, (vertexWithMachineCoverDraws_refines κ source tape).1,
    (coverRows κ source tape).1, (vertexWithMachineSampleComparisons_refines κ source tape).1,
    vertexWithMachineSampleScoring_value, (vertexWithMachineRowScoring_refines κ source tape).1,
    (restored κ source tape).1, (vertexWithChargedSampleReadback_refines κ source tape).1,
    (shared κ source tape).1, (live κ source tape).1, vertexWithAddressedScore_value,
    AddressedBinaryPairedWires.vertex_value]

theorem edgeWithSharedProjectionControls_value (κ : ℕ) (source tape : Bits) :
    (edgeWithSharedProjectionControls κ source tape).1 = (AddressedPairedEdge.run κ source tape).1 := by
  obtain ⟨_,coverRows⟩ := edgeWithMachineCoverRows_refines
  obtain ⟨_,restored⟩ := edgeWithStreamedSampleRestoration_refines
  obtain ⟨_,shared⟩ := edgeWithSharedLiveStorage_refines
  obtain ⟨_,live⟩ := edgeWithLiveSampleStorage_refines
  rw [edgeWithSharedProjectionControls_eq, (edgeWithProjectionSourceControls_refines κ source tape).1,
    edgeWithCompactProjectionArithmetic_value, (edgeWithCompactMachineCoverArithmetic_refines κ source tape).1,
    (edgeWithMachineCoverArithmetic_refines κ source tape).1, (edgeWithMachineCoverDraws_refines κ source tape).1,
    (coverRows κ source tape).1, (edgeWithMachineSampleComparisons_refines κ source tape).1,
    edgeWithMachineSampleScoring_value, (edgeWithMachineRowScoring_refines κ source tape).1,
    (restored κ source tape).1, (edgeWithChargedSampleReadback_refines κ source tape).1,
    (shared κ source tape).1, (live κ source tape).1, edgeWithAddressedScore_value,
    AddressedBinaryPairedWires.edge_value]

private def clampedSetupFee (n : ℕ) : ℕ := (MachineNaturalMaximum.runNat 1 (MachineNaturalSize.runNat n).1).2

private def vertexClampedMode (κ : ℕ) (source : Bits) :
    ModeRun (AcceptedPacket (vertexEntry source)) EncodedVertexSolver.Output :=
  fun mode packet tape =>
    let data := packet.1
    let chosen := AddressedPlanAmplification.vertexWithClampedSetup run κ mode data.1 data.2 tape
      (Nat.succ_pos source.length) (vertexRowPrices source data packet.2)
    (chosen.1.map PhysicalAmplifiedVertexSolver.Result.observe,chosen.2)

private def edgeClampedMode (κ : ℕ) (source : Bits) :
    ModeRun (AcceptedPacket (edgeEntry source)) EncodedEdgeSolver.Output :=
  fun mode packet tape =>
    let data := packet.1
    let chosen := PaidDirectEdgeWire.continueWithPlanWithClampedSetup run κ data.1 mode data.2.1 data.2.2 tape
      (Nat.succ_pos source.length) (edgeFields data source packet.2).2
    (chosen.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe,chosen.2)

/-- Use the fixed addressed width clamp in the original vertex-to-cut
entry, with the same framing, fractional plan and paired rounding. -/
def vertexWithClampedMachineSetup (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  pairedWithRows (certifyEntry (vertexEntry source)) (fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs)
    (vertexClampedMode κ source) id source tape

/-- Use the fixed addressed width clamp in the original edge-to-cut
entry, before the existing dyadic line-graph projection. -/
def edgeWithClampedMachineSetup (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  pairedWithRows (certifyEntry (edgeEntry source)) (fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs)
    (edgeClampedMode κ source) lineCount source tape

private def clampBudget {R : Type*} [Semiring R] (length : R) : R :=
  MachineNaturalMaximum.naturalBudget (1+length)

private theorem clampFee_paid {n length : ℕ} (fit : n ≤ length) :
    clampedSetupFee n ≤ clampBudget length := by
  unfold clampedSetupFee clampBudget
  apply (MachineNaturalMaximum.runNat_spec 1 _).2.trans
  apply MachineNaturalMaximum.naturalBudget_mono
  rw [(MachineNaturalSize.runNat_spec n).1]
  have inner := BinaryNaturalOperations.size_le_self n.size
  have outer := BinaryNaturalOperations.size_le_self n
  change 1 + n.size.size ≤ 1 + length
  omega

attribute [local irreducible] AddressedPlanAmplification.vertexWithClampedSetup PaidDirectEdgeWire.continueWithPlanWithClampedSetup
  clampedSetupFee clampBudget

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem vertexWithClampedMachineSetup_refines (κ : ℕ) (source tape : Bits) :
    let old := vertexWithMachineCoverArithmetic κ source tape
    let reached := vertexWithClampedMachineSetup κ source tape
    reached.1 = old.1 ∧ reached.2 ≤ old.2+clampBudget source.length+clampBudget source.length := by
  unfold vertexWithClampedMachineSetup vertexWithMachineCoverArithmetic
  refine pairedWithRows_modes_refine (certifyEntry (vertexEntry source))
    (fun packet => AddressedPairedPriceRows.vertex packet.1.1.costs)
    (vertexClampedMode κ source) (vertexMachineArithmeticMode κ source) id source tape
    (clampBudget source.length) ?_
  intro ⟨n,data,accepted⟩ _ mode bits
  have fields := vertexRowPrices source data accepted
  let old := AddressedPlanAmplification.vertexWithMachineCoverArithmetic run κ mode data.1 data.2 bits
    (Nat.succ_pos source.length) fields
  let reached := AddressedPlanAmplification.vertexWithClampedSetup run κ mode data.1 data.2 bits
    (Nat.succ_pos source.length) fields
  change reached.1.map PhysicalAmplifiedVertexSolver.Result.observe =
    old.1.map PhysicalAmplifiedVertexSolver.Result.observe ∧ reached.2 ≤ old.2+clampBudget source.length
  have checked : reached.1 = old.1 ∧ reached.2 = old.2+clampedSetupFee n := by
    simpa only [clampedSetupFee] using
      AddressedPlanAmplification.vertexWithClampedSetup_spec run κ mode data.1 data.2 bits
        (Nat.succ_pos source.length) fields
  refine ⟨congrArg (Option.map PhysicalAmplifiedVertexSolver.Result.observe) checked.1,?_⟩
  rw [checked.2]
  exact Nat.add_le_add_left (clampFee_paid (vertexFields data source accepted).1) old.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem edgeWithClampedMachineSetup_refines (κ : ℕ) (source tape : Bits) :
    let old := edgeWithMachineCoverArithmetic κ source tape
    let reached := edgeWithClampedMachineSetup κ source tape
    reached.1 = old.1 ∧ reached.2 ≤ old.2+clampBudget source.length+clampBudget source.length := by
  unfold edgeWithClampedMachineSetup edgeWithMachineCoverArithmetic
  refine pairedWithRows_modes_refine (certifyEntry (edgeEntry source))
    (fun packet => AddressedPairedPriceRows.edge packet.1.2.1.costs)
    (edgeClampedMode κ source) (edgeMachineArithmeticMode κ source) lineCount source tape
    (clampBudget source.length) ?_
  intro ⟨n,data,accepted⟩ _ mode bits
  obtain ⟨fit,fields⟩ := edgeFields data source accepted
  let old := PaidDirectEdgeWire.continueWithPlanWithMachineCoverArithmetic run κ data.1 mode data.2.1 data.2.2 bits
    (Nat.succ_pos source.length) fields
  let reached := PaidDirectEdgeWire.continueWithPlanWithClampedSetup run κ data.1 mode data.2.1 data.2.2 bits
    (Nat.succ_pos source.length) fields
  change reached.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
    old.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe ∧ reached.2 ≤ old.2+clampBudget source.length
  have checked : reached.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
      old.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe ∧ reached.2 ≤ old.2+clampedSetupFee n := by
    simpa only [clampedSetupFee] using
      PaidDirectEdgeWire.continueWithPlanWithClampedSetup_spec run κ data.1 mode data.2.1 data.2.2 bits
        (Nat.succ_pos source.length) fields
  exact ⟨checked.1,checked.2.trans (Nat.add_le_add_left (clampFee_paid fit) old.2)⟩

private theorem clampedSetupPolynomial (baseline alternative : ℕ → Bits → Bits → ℕ)
    (old : ∃ p : Polynomial ℕ, ∀ κ source tape, baseline κ source tape ≤ p.eval (source.length+κ))
    (new : ∀ κ source tape, alternative κ source tape ≤
      baseline κ source tape+clampBudget source.length+clampBudget source.length) :
    ∃ p : Polynomial ℕ, ∀ κ source tape, alternative κ source tape ≤ p.eval (source.length+κ) := by
  obtain ⟨p,paid⟩ := old
  refine ⟨p+clampBudget X+clampBudget X,?_⟩
  intro κ source tape
  simp only [eval_add,clampBudget,MachineNaturalMaximum.naturalBudget_eval,eval_one,eval_X]
  have fee : clampBudget source.length ≤ MachineNaturalMaximum.naturalBudget (1+(source.length+κ)) := by
    unfold clampBudget
    exact MachineNaturalMaximum.naturalBudget_mono (Nat.add_le_add_left (Nat.le_add_right source.length κ) 1)
  exact (new κ source tape).trans (Nat.add_le_add (Nat.add_le_add (paid κ source tape) fee) fee)

theorem vertexWithClampedMachineSetup_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithClampedMachineSetup κ source tape).2 ≤ p.eval (source.length+κ) :=
  clampedSetupPolynomial _ _ vertexWithMachineCoverArithmetic_polynomial
    (fun κ source tape => (vertexWithClampedMachineSetup_refines κ source tape).2)

theorem edgeWithClampedMachineSetup_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithClampedMachineSetup κ source tape).2 ≤ p.eval (source.length+κ) :=
  clampedSetupPolynomial _ _ edgeWithMachineCoverArithmetic_polynomial
    (fun κ source tape => (edgeWithClampedMachineSetup_refines κ source tape).2)

theorem vertexWithClampedMachineSetup_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (source : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertexWithClampedMachineSetup κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  simpa only [(vertexWithClampedMachineSetup_refines κ source _).1] using
    vertexWithMachineCoverArithmetic_fairTape κ D source parsed

theorem edgeWithClampedMachineSetup_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n)
    (source : Bits) (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edgeWithClampedMachineSetup κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  simpa only [(edgeWithClampedMachineSetup_refines κ source _).1] using
    edgeWithMachineCoverArithmetic_fairTape κ D source parsed

end DirectedFlowCutGap.AddressedSampleFramePairedWires
