import DirectedFlowCutGap.CheckedCompactFairTape
import DirectedFlowCutGap.MeasuredDistinctCutSupport
import DirectedFlowCutGap.MeasuredOrientedFamilyWire
import DirectedFlowCutGap.SerializedGroupedOriginalFactor
import DirectedFlowCutGap.MeasuredGroupedDrawFrame

/-! Use the original retained cut rows to check, compact and draw from a
literal graph frame. -/
namespace DirectedFlowCutGap.CheckedCompactFairTapeWire

open scoped NNReal
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open MeasuredOrientedFamilyWire (familyWithGraphOnSource familyWithGraphOnSource_none
  familyWithGraphOnSource_some)
open CheckedCompactGroupedSupport (checkedFromCuts checkedFromCuts_eq)

@[inline] private def drawWhen (eligible : (n : Nat) → List (GroupedCutRows n) → Bool)
    (source bound : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, GroupedEdgeFairTape.Draw n) :=
  (familyWithGraphOnSource source).1.bind fun ⟨n,A,w,rows⟩ =>
    if eligible n rows then
      let cuts := rows.map GroupedCutRows.edges
      if positive : 0 < cuts.length then
        (checkedFromCuts A w cuts positive bound).map fun compact =>
          ⟨n,(MeasuredFamilySampler.draw compact trials tape).1⟩
      else none
    else none

def draw (source bound : Bits) (trials : Nat) (tape : Bits) :
    Option (Σ n, GroupedEdgeFairTape.Draw n) :=
  drawWhen (fun _ _ => true) source bound trials tape

def drawLinear (source bound : Bits) (trials : Nat) (tape : Bits) :
    Option (Σ n, GroupedEdgeFairTape.Draw n) :=
  drawWhen (fun n rows => decide ((MeasuredDistinctCutSupport.run rows).1 ≤ n)) source bound trials tape

private def maskDraw {n : Nat} (result : GroupedEdgeFairTape.Draw n) :
    MeasuredGroupedDrawFrame.Outcome n :=
  result.map fun ((cut,fee),tape) => ((cut.map DirectDemandWire.mask,fee),tape)

private def frameOf (observed : Option (Σ n, GroupedEdgeFairTape.Draw n)) : Option Bits :=
  observed.map fun ⟨n,result⟩ =>
    (MeasuredGroupedDrawFrame.encode ⟨n,maskDraw result⟩).1

private theorem frameOf_value (observed : Option (Σ n, GroupedEdgeFairTape.Draw n)) :
    (frameOf observed).bind MeasuredGroupedSerializedWire.decode = observed := by
  unfold frameOf
  cases observed with
  | none => rfl
  | some reached =>
    obtain ⟨n,result⟩ := reached
    change MeasuredGroupedSerializedWire.decode
      (MeasuredGroupedDrawFrame.encode ⟨n,maskDraw result⟩).1 = some ⟨n,result⟩
    rw [MeasuredGroupedSerializedWire.decode,MeasuredGroupedDrawFrame.decode_encode]
    apply congrArg (fun payload => some (⟨n,payload⟩ : Σ k, GroupedEdgeFairTape.Draw k))
    change ((maskDraw result).map fun ((cut,fee),suffix) =>
      ((cut.map EncodedEdgeRounding.selectedEdges,fee),suffix)) = result
    cases result with
    | none => rfl
    | some out =>
      obtain ⟨⟨cut,fee⟩,suffix⟩ := out
      cases cut with
      | none => rfl
      | some cut => simp [maskDraw,DirectDemandWire.mask_edges]

def frame (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits :=
  frameOf (draw source bound trials tape)

def frameLinear (source bound : Bits) (trials : Nat) (tape : Bits) : Option Bits :=
  frameOf (drawLinear source bound trials tape)

theorem frame_decodes (source bound : Bits) (trials : Nat) (tape : Bits) :
    (frame source bound trials tape).bind MeasuredGroupedSerializedWire.decode = draw source bound trials tape :=
  frameOf_value _

theorem frameLinear_decodes (source bound : Bits) (trials : Nat) (tape : Bits) :
    (frameLinear source bound trials tape).bind MeasuredGroupedSerializedWire.decode = drawLinear source bound trials tape :=
  frameOf_value _

private theorem drawWhen_value
    (eligible : (n : Nat) → List (GroupedCutRows n) → Bool)
    (criterion : (n : Nat) → Adjacency n → Weights n → Bool)
    (source bound : Bits) (trials : Nat) (tape : Bits)
    (policy : ∀ n A w rows, rows.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w →
      eligible n rows = criterion n A w) :
    drawWhen eligible source bound trials tape = (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ =>
      if criterion n A w then
        (CheckedCompactFairTape.draw A w bound trials tape).map fun result => ⟨n,result⟩
      else none := by
  cases parsed : MeasuredRescaleWire.unpack source with
  | none => simp [drawWhen,familyWithGraphOnSource_none parsed]
  | some data =>
    obtain ⟨n,A,w⟩ := data
    obtain ⟨rows,ready,same⟩ := familyWithGraphOnSource_some parsed
    have positive : 0 < (rows.map GroupedCutRows.edges).length :=
      same ▸ (TwoSidedGroupedDistanceCover.family_spec A w).1
    have checkEq := checkedFromCuts_eq A w _ positive bound same
    have active : 0 < rows.length := by simpa only [List.length_map] using positive
    simp [drawWhen,ready,active,checkEq,CheckedCompactFairTape.draw,Function.comp_def,policy n A w rows same]

theorem draw_value (source bound : Bits) (trials : Nat) (tape : Bits) :
    draw source bound trials tape = (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ =>
      (CheckedCompactFairTape.draw A w bound trials tape).map fun result => ⟨n,result⟩ := by
  simpa [draw] using drawWhen_value (fun _ _ => true) (fun _ _ _ => true) source bound trials tape
    (fun _ _ _ _ _ => rfl)

theorem drawLinear_value (source bound : Bits) (trials : Nat) (tape : Bits) :
    drawLinear source bound trials tape = (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ =>
      if (TwoSidedGroupedDistanceCover.family A w).dedup.length ≤ n then
        (CheckedCompactFairTape.draw A w bound trials tape).map fun result => ⟨n,result⟩
      else none := by
  have value := drawWhen_value (fun n rows => decide ((MeasuredDistinctCutSupport.run rows).1 ≤ n))
    (fun n A w => decide ((TwoSidedGroupedDistanceCover.family A w).dedup.length ≤ n))
    source bound trials tape (fun _ _ _ rows same => by rw [MeasuredDistinctCutSupport.run_value,same])
  simpa [drawLinear] using value

theorem drawLinear_family {source bound tape : Bits} {trials n : Nat} {A : Adjacency n}
    {w : Weights n} {result : GroupedEdgeFairTape.Draw n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (returned : drawLinear source bound trials tape = some ⟨n,result⟩) :
    ∃ cuts : List (Finset (Fin n × Fin n)),
      CheckedCompactGroupedSupport.checked A w bound = some cuts ∧ 0 < cuts.length ∧ cuts.length ≤ 2*n := by
  rw [drawLinear_value,parsed] at returned
  have short : (TwoSidedGroupedDistanceCover.family A w).dedup.length ≤ n := by
    by_contra outside
    simp [outside] at returned
  cases ready : CheckedCompactGroupedSupport.checked A w bound with
  | none => simp [short,CheckedCompactFairTape.draw,ready] at returned
  | some cuts =>
    obtain ⟨positive,size,_,_⟩ := CheckedCompactGroupedSupport.checked_spec A w bound ready
    exact ⟨cuts,rfl,positive,size.trans (Nat.mul_le_mul_left 2 short)⟩

theorem draw_valid {source bound tape rest : Bits} {trials n used fee : Nat} {A : Adjacency n}
    {w : Weights n} {cuts : List (Finset (Fin n × Fin n))} {cut : Finset (Fin n × Fin n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (ready : CheckedCompactGroupedSupport.checked A w bound = some cuts)
    (returned : draw source bound trials tape = some ⟨n,some ((some cut,fee),(rest,used))⟩) :
    cut ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) cut (edgeThresholdDemands (graph A) (weights w)) := by
  rw [draw_value,parsed] at returned
  cases seen : CheckedCompactFairTape.draw A w bound trials tape with
  | none => simp [seen] at returned
  | some result =>
    have eq : result = some ((some cut,fee),(rest,used)) := by
      simpa [seen] using returned
    rw [eq] at seen
    exact CheckedCompactFairTape.draw_valid A w bound ready seen


theorem draw_law_original_factor {source bound : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    {cuts : List (Finset (Fin n × Fin n))}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (ready : CheckedCompactGroupedSupport.checked A w bound = some cuts)
    (fits : value bound ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) (trials : Nat) :
    let q := trials*FairBitWords.width cuts.length
    let law := (EncodedSolverBits.fairTape q).map fun tape =>
      SerializedGroupedOriginalFactor.selectedFor n (draw source bound trials tape)
    law none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*weights w e := by
  have selected (tape : Bits) :
      SerializedGroupedOriginalFactor.selectedFor n (draw source bound trials tape) =
        ((CheckedCompactFairTape.draw A w bound trials tape).join.map (fun result => result.1.1)).join := by
    rw [draw_value,parsed]
    cases observed : CheckedCompactFairTape.draw A w bound trials tape <;>
      simp [observed,SerializedGroupedOriginalFactor.selectedFor]
  simp only [selected]
  exact CheckedCompactFairTape.draw_law_original_factor A w bound trials ready fits

theorem frameLinear_law_original_factor {source bound : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    {cuts : List (Finset (Fin n × Fin n))}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (ready : CheckedCompactGroupedSupport.checked A w bound = some cuts)
    (support : (TwoSidedGroupedDistanceCover.family A w).dedup.length ≤ n)
    (fits : value bound ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) (trials : Nat) :
    let q := trials*FairBitWords.width cuts.length
    let law := (EncodedSolverBits.fairTape q).map fun tape =>
      SerializedGroupedOriginalFactor.selectedFor n
        ((frameLinear source bound trials tape).bind MeasuredGroupedSerializedWire.decode)
    law none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*weights w e := by
  have same (tape : Bits) : (frameLinear source bound trials tape).bind MeasuredGroupedSerializedWire.decode =
      draw source bound trials tape := by
    rw [frameLinear_decodes,drawLinear_value,draw_value,parsed]
    simp [support]
  simp only [same]
  exact draw_law_original_factor parsed ready fits trials

end DirectedFlowCutGap.CheckedCompactFairTapeWire
