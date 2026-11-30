import DirectedFlowCutGap.AddressedSampleLookupProgram

/-! Traverse the reached sample keys in reverse. Each decrement is computed
on bits and each frame is read by the fixed indexed lookup program. -/
namespace DirectedFlowCutGap.AddressedReverseSampleReadback

open BinaryArithmetic
open PhysicalCoverAccess (Read)
open AddressedLiveSampleStore (Arena)
open AddressedSampleFrameCodec (Frame writePayload)
open AddressedSampleLookupProgram (readFrame readFrame_spec_with_growth frameReadBudget frameReadBudget_mono)
open PackedWordPairTable (Extends)

def reverseFold {n : ℕ} {α : Type} (step : α → Frame n → α) (first source : Bits) :
    ℕ → Bits → Arena → α → ℕ → Read (α × Arena)
  | 0,_,arena,seen,paid => (some (seen,arena),paid)
  | count+1,cursor,arena,seen,paid =>
    let offset := predecessor cursor
    let found := readFrame n arena first offset.1 source
    let total := paid+offset.2+found.2+4
    match found.1 with
    | none => (none,total)
    | some (frame,next) => reverseFold step first source count offset.1 next (step seen frame) total

def stepBudget (n indexWidth heap payload fieldWidth : ℕ) : ℕ :=
  frameReadBudget n (2*indexWidth) heap payload fieldWidth+32*(indexWidth+1)+4

private theorem predecessor_width (word : Bits) : (predecessor word).1.length ≤ word.length := by
  rw [(predecessor_spec word).2.1]
  calc
    _ ≤ Nat.size (value word) := Nat.size_le_size (Nat.sub_le _ _)
    _ ≤ word.length := by rw [← trim_length]; exact (trim_spec word).2.2.1

set_option maxHeartbeats 1700000 in
theorem reverseFold_spec {n D H W B : ℕ} {α : Type} {arena : Arena} {store : BinaryPayloadTrie.Store}
    (step : α → Frame n → α) (first source cursor : Bits) (initial : α) (paid : ℕ)
    (expected : List (Frame n)) (represented : arena.Represents store)
    (counted : value cursor = expected.length) (firstWidth : first.length ≤ D) (cursorWidth : cursor.length ≤ D)
    (heapRoom : arena.memory.heap.length+expected.length*(10*D+6) ≤ H) (payloadRoom : arena.payloadTotal ≤ W)
    (available : ∀ j (inside : j < expected.length),
      (BinaryPayloadTrie.read store (value first+(expected.length-1-j)).bits).1 =
        some (writePayload expected[j]).1)
    (fits : ∀ frame ∈ expected, frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B) :
    let actual := reverseFold step first source expected.length cursor arena initial paid
    ∃ next : Arena, actual.1 = some (expected.foldl step initial,next) ∧ next.Represents store ∧
      Extends arena.memory.heap next.memory.heap ∧ next.payloadTotal = arena.payloadTotal ∧
      next.memory.heap.length ≤ arena.memory.heap.length+expected.length*(10*D+6) ∧
      actual.2 ≤ paid+expected.length*stepBudget n D H W B := by
  induction expected generalizing arena cursor initial paid with
  | nil =>
    exact ⟨arena,rfl,represented,Extends.refl _,rfl,by simp,by simp [reverseFold]⟩
  | cons frame rest ih =>
    let offset := predecessor cursor
    let read := readFrame n arena first offset.1 source
    let spent := paid+offset.2+read.2+4
    have priorCount : value offset.1 = rest.length := by
      rw [(predecessor_spec cursor).1,counted]
      simp
    have smaller : offset.1.length ≤ D := (predecessor_width cursor).trans cursorWidth
    have key : (BinaryPayloadTrie.read store (value first+value offset.1).bits).1 = some (writePayload frame).1 := by
      rw [priorCount]
      have item : (frame::rest)[0]'(by simp) = frame := rfl
      simpa only [List.length_cons,Nat.add_sub_cancel,Nat.sub_zero,item] using available 0 (by simp)
    have format := fits frame (List.mem_cons_self ..)
    obtain ⟨after,loaded,stays,physical,words,loadPaid,loadGrowth⟩ :=
      readFrame_spec_with_growth represented first offset.1 source frame key format
    have totalWidth : first.length+offset.1.length ≤ 2*D := by omega
    have grows : after.memory.heap.length ≤ arena.memory.heap.length+(10*D+6) := by omega
    have oldRoom : arena.memory.heap.length ≤ H :=
      (Nat.le_add_right _ _).trans heapRoom
    have feeBound : read.2 ≤ frameReadBudget n (2*D) H W B :=
      loadPaid.trans (frameReadBudget_mono totalWidth oldRoom payloadRoom)
    have decrement : offset.2 ≤ 32*(D+1) :=
      (predecessor_spec cursor).2.2.trans (by gcongr)
    have current : spent ≤ paid+stepBudget n D H W B := by
      change paid+offset.2+read.2+4 ≤ _
      unfold stepBudget
      omega
    have nextHeap : after.memory.heap.length+rest.length*(10*D+6) ≤ H := by
      rw [List.length_cons,Nat.succ_mul] at heapRoom
      omega
    have nextWords : after.payloadTotal ≤ W := by rwa [words]
    have laterAvailable (j : ℕ) (inside : j < rest.length) :
        (BinaryPayloadTrie.read store (value first+(rest.length-1-j)).bits).1 =
          some (writePayload rest[j]).1 := by
      have shift : (frame::rest).length-1-(j+1) = rest.length-1-j := by simp only [List.length_cons]; omega
      have reached : j+1 < (frame::rest).length := by simpa using Nat.succ_lt_succ inside
      have item : (frame::rest)[j+1]'reached = rest[j]'inside := rfl
      simpa only [shift,item] using available (j+1) reached
    have laterFits : ∀ f ∈ rest, f.selectedFee.size ≤ B ∧ f.sampleFee.size ≤ B ∧ f.measuredWork.size ≤ B :=
      fun f listed => fits f (List.mem_cons_of_mem _ listed)
    obtain ⟨final,result,tracks,extension,sameMass,space,tailWork⟩ := ih offset.1 (step initial frame) spent
      stays priorCount smaller nextHeap nextWords laterAvailable laterFits
    have shape : reverseFold step first source (frame::rest).length cursor arena initial paid =
        reverseFold step first source rest.length offset.1 after (step initial frame) spent := by
      simp only [List.length_cons,reverseFold]
      change (match read.1 with | none => _ | some (saved,next) => _) = _
      rw [loaded]
    rw [shape]
    refine ⟨final,result,tracks,physical.trans extension,sameMass.trans words,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul]
      omega
    · rw [List.length_cons,Nat.succ_mul]
      omega

end DirectedFlowCutGap.AddressedReverseSampleReadback
