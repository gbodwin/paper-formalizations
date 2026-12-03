import DirectedFlowCutGap.PhysicalFamilyDraw
import DirectedFlowCutGap.MeasuredGroupedSerializedWire

/-! Store pre-encoded cut payloads at consecutive bit addresses. The
selected payload is read from the trie and finished with the draw's
original counters and unread tape. -/
namespace DirectedFlowCutGap.PhysicalCutSelection

open BinaryArithmetic (Bits)
open MeasuredGroupedSerializedWire (cutPayload cutPayload_spec cutPayloadBudget writePayloadDraw)

variable {n : Nat}

private def payloadWidth (n : Nat) : Nat := n*(2*n+3)+3

private def prepare (cuts : List (GroupedCutRows n)) : Vector Bits cuts.length × Nat :=
  let written := cuts.map cutPayload
  (⟨(written.map Prod.fst).toArray,by simp [written]⟩,
    (written.map Prod.snd).sum+4*cuts.length+4)

private theorem prepare_at (cuts : List (GroupedCutRows n)) (i : Fin cuts.length) :
    (prepare cuts).1[i.val] = (cutPayload cuts[i.val]).1 := by
  simp [prepare,Vector.getElem_mk,List.getElem_toArray,List.getElem_map]

private theorem words_fit (cuts : List (GroupedCutRows n)) (i : Fin cuts.length) :
    (prepare cuts).1[i.val].length ≤ payloadWidth n := by
  rw [prepare_at cuts i]
  exact (cutPayload_spec cuts[i.val]).1

def prepareBudget (n slots : Nat) : Nat :=
  slots*cutPayloadBudget n+4*slots+4

private theorem prepare_paid (cuts : List (GroupedCutRows n)) :
    (prepare cuts).2 ≤ prepareBudget n cuts.length := by
  let fees := (cuts.map cutPayload).map Prod.snd
  have each (fee : Nat) (present : fee ∈ fees) : fee ≤ cutPayloadBudget n := by
    obtain ⟨entry,listed,rfl⟩ := List.mem_map.mp present
    obtain ⟨cut,_,rfl⟩ := List.mem_map.mp listed
    exact (cutPayload_spec cut).2
  have count : fees.length = cuts.length := by simp [fees]
  have paid := List.sum_le_length_nsmul fees _ each
  rw [count,nsmul_eq_mul] at paid
  exact Nat.add_le_add_right (Nat.add_le_add_right paid _) _

private theorem selected_payload (cuts : List (GroupedCutRows n)) (trials : Nat) (tape : Bits) :
    (PhysicalFamilyDraw.run (prepare cuts).1 trials tape).1 =
      (MeasuredFamilySampler.draw cuts trials tape).1.map (fun received =>
        ((received.1.1.map fun row => (cutPayload row).1,received.1.2),received.2)) := by
  have exactDraw := MeasuredFamilySampler.draw_through_index cuts trials tape
  dsimp only at exactDraw
  rw [List.size_toArray] at exactDraw
  rw [(PhysicalFamilyDraw.run_spec (prepare cuts).1 trials tape (words_fit cuts)).1,exactDraw]
  simp only [Option.map_map,Function.comp_def]
  congr 1
  funext reached
  obtain ⟨⟨index,fee⟩,trace⟩ := reached
  cases index with
  | none => rfl
  | some i =>
    have inside : i.val < cuts.toArray.size := by simpa only [List.size_toArray] using i.isLt
    simp only [Option.map_some,Option.bind_some,prepare_at cuts i,Array.getElem?_eq_getElem inside,
      List.getElem_toArray]

def run (cuts : List (GroupedCutRows n)) (trials : Nat) (tape : Bits) : Bits × Nat :=
  let packed := prepare cuts
  let drawn := PhysicalFamilyDraw.run packed.1 trials tape
  let framed := writePayloadDraw n drawn.1
  (framed.1,packed.2+drawn.2+framed.2+4)

private def finishWithoutCut (n : Nat) (reached : MeasuredGroupedSerializedWire.PayloadDraw)
    (paid : Nat) : Bits × Nat :=
  let framed := writePayloadDraw n reached
  (framed.1,paid+4+framed.2+4)

/-- Prepare the serialized cut table only after an accepted index. Bounded
rejection and depletion still retain their original output frame. -/
def runLazy (cuts : List (GroupedCutRows n)) (trials : Nat) (tape : Bits) : Bits × Nat :=
  let reached := MeasuredFamilySampler.drawIndex cuts.length trials tape
  match reached.1 with
  | none => finishWithoutCut n none reached.2
  | some ((none,fee),trace) => finishWithoutCut n (some ((none,fee),trace)) reached.2
  | some ((some _,_),_) =>
    let packed := prepare cuts
    let drawn := PhysicalFamilyDraw.readSelected packed.1 reached
    let framed := writePayloadDraw n drawn.1
    (framed.1,packed.2+drawn.2+framed.2+4)

theorem runLazy_refines (cuts : List (GroupedCutRows n)) (trials : Nat) (tape : Bits) :
    (runLazy cuts trials tape).1 = (run cuts trials tape).1 ∧
      (runLazy cuts trials tape).2 ≤ (run cuts trials tape).2 := by
  cases checked : (MeasuredFamilySampler.drawIndex cuts.length trials tape).1 with
  | none =>
    simp only [runLazy,run,PhysicalFamilyDraw.run,PhysicalFamilyDraw.readSelected,checked,
      finishWithoutCut,true_and]
    omega
  | some record =>
    obtain ⟨⟨selected,fee⟩,trace⟩ := record
    cases selected with
    | none =>
      simp only [runLazy,run,PhysicalFamilyDraw.run,PhysicalFamilyDraw.readSelected,checked,
        finishWithoutCut,true_and]
      omega
    | some index =>
      simp [runLazy,run,PhysicalFamilyDraw.run,checked]

theorem runLazy_eq_of_selected (cuts : List (GroupedCutRows n)) (trials : Nat) (tape : Bits)
    {i : Fin cuts.length} {fee : Nat} {trace : EncodedSolverBits.Tape}
    (seen : (MeasuredFamilySampler.drawIndex cuts.length trials tape).1 = some ((some i,fee),trace)) :
    runLazy cuts trials tape = run cuts trials tape := by
  simp only [runLazy,run,PhysicalFamilyDraw.run,seen]

theorem run_value (cuts : List (GroupedCutRows n)) (trials : Nat) (tape : Bits) :
    (run cuts trials tape).1 =
      (MeasuredGroupedSerializedWire.writeRowDraw (MeasuredFamilySampler.draw cuts trials tape).1).1 := by
  simp only [run,selected_payload,MeasuredGroupedSerializedWire.writePayloadDraw_value]

def budget (n slots trialWidth tapeLength : Nat) : Nat :=
  prepareBudget n slots+PhysicalFamilyDraw.budget slots (payloadWidth n) trialWidth tapeLength+
    MeasuredGroupedSerializedWire.payloadDrawBudget n (payloadWidth n)
      (MeasuredFamilySampler.tapeBudget slots trialWidth tapeLength+tapeLength)+4

theorem run_paid (cuts : List (GroupedCutRows n)) (trials : Nat) (tape : Bits) :
    (run cuts trials tape).2 ≤ budget n cuts.length trials.size tape.length := by
  let packed := prepare cuts
  let drawn := PhysicalFamilyDraw.run packed.1 trials tape
  let prior := MeasuredFamilySampler.draw cuts trials tape
  let width := MeasuredFamilySampler.tapeBudget cuts.length trials.size tape.length+tape.length
  have fields (cut : Option Bits) (fee : Nat) (rest : Bits) (used : Nat)
      (seen : drawn.1 = some ((cut,fee),(rest,used))) :
      (∀ payload ∈ cut, payload.length ≤ payloadWidth n) ∧ fee.size ≤ width ∧ used.size ≤ width := by
    change (PhysicalFamilyDraw.run (prepare cuts).1 trials tape).1 = _ at seen
    rw [selected_payload] at seen
    cases sampled : prior.1 with
    | none => simp [prior,sampled] at seen
    | some original =>
      obtain ⟨⟨row,priorFee⟩,priorRest,priorUsed⟩ := original
      change (MeasuredFamilySampler.draw cuts trials tape).1 =
        some ((row,priorFee),(priorRest,priorUsed)) at sampled
      simp only [sampled,Option.map_some,Option.some.injEq,Prod.mk.injEq] at seen
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := seen
      have exactFee := MeasuredFamilySampler.draw_complete_fee cuts trials tape sampled
      have feeBound := exactFee ▸ MeasuredFamilySampler.draw_paid_by_tape cuts trials tape
      obtain ⟨_,usedBound⟩ := GroupedDrawTransfer.draw_trace cuts trials tape sampled
      refine ⟨?_,(BinaryNaturalOperations.size_le_self priorFee).trans (feeBound.trans (Nat.le_add_right _ _)),
        (BinaryNaturalOperations.size_le_self priorUsed).trans (usedBound.trans (Nat.le_add_left _ _))⟩
      intro payload member
      obtain ⟨cut,_,rfl⟩ := Option.mem_map.mp member
      exact (cutPayload_spec cut).1
  have framed := MeasuredGroupedSerializedWire.writePayloadDraw_paid (n := n) drawn.1 fields
  have paid := (PhysicalFamilyDraw.run_spec packed.1 trials tape (words_fit cuts)).2
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (prepare_paid cuts) paid) framed) 4

theorem budget_mono {n m l k : Nat} (dimension : n ≤ m) (slots : l ≤ k) (trialWidth tapeLength : Nat) :
    budget n l trialWidth tapeLength ≤ budget m k trialWidth tapeLength := by
  have packed := MeasuredGroupedSerializedWire.cutPayloadBudget_mono dimension
  have payload : payloadWidth n ≤ payloadWidth m := by
    unfold payloadWidth
    gcongr
  have read := PhysicalFamilyDraw.budget_mono slots payload trialWidth tapeLength
  have charged := MeasuredFamilySampler.tapeBudget_mono slots trialWidth tapeLength
  have output := MeasuredGroupedSerializedWire.payloadDrawBudget_mono dimension payload
    (Nat.add_le_add_right charged tapeLength)
  unfold budget prepareBudget
  gcongr

end DirectedFlowCutGap.PhysicalCutSelection
