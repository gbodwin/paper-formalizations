import DirectedFlowCutGap.AddressedReversePayloadProgram
import DirectedFlowCutGap.AddressedSampleFrameCodec

/-! Decode the literal concatenation emitted by the reverse machine, keeping
the physical arena and charging both the execution and codec passes. -/
namespace DirectedFlowCutGap.AddressedSavedFrameStream

open BinaryArithmetic ImmutableReferenceSimulation
open PhysicalCoverAccess (Read)
open AddressedLiveSampleStore (Arena)
open AddressedSampleFrameCodec (Frame writePayload readPayloadStream readPayloadStream_spec readPayloadStream_count payloadStreamBudget)
open AddressedReversePayloadProgram (afterExecution prepare executeBudget)
open PackedWordPairTable (Extends)

private def emitBit : Event → Option Bool
  | .emit bit => some bit
  | .request _ => none

private theorem emitted (word : Bits) : (word.map Event.emit).filterMap emitBit = word := by
  induction word with
  | nil => rfl
  | cons bit tail ih => simp [emitBit,ih]

private theorem emitted_words (words : List Bits) :
    (words.flatMap fun word => word.map Event.emit).filterMap emitBit = words.flatten := by
  induction words with
  | nil => rfl
  | cons word tail ih => simp only [List.flatMap_cons,List.filterMap_append,emitted,ih,List.flatten_cons]

private theorem trim_natural (n : ℕ) : (trim n.bits).1 = n.bits := by
  have eq := normal_bits (trim_spec n.bits).1
  rw [(trim_spec n.bits).2.1,value_bits] at eq
  exact eq.symm

def readFrames (n : ℕ) (arena : Arena) (cursor source : Bits) : Read (List (Frame n) × Arena) :=
  let initial := prepare arena cursor source
  let count := value cursor
  let fuel := 1+count*AddressedReversePayloadProgram.stepBound cursor.length arena.payloadTotal
  match AddressedExecutionReadback.execute AddressedReversePayloadProgram.program fuel initial.1 with
  | none => (none,initial.2+4)
  | some result =>
    let paid := initial.2+result.operations+4*result.events.length+8
    if result.state.pc = 86 then
      let decoded := readPayloadStream n count (result.events.filterMap emitBit)
      let observed := decoded.1.bind fun (frames,suffix) =>
        if suffix.isEmpty then some (frames,afterExecution arena result.state) else none
      (observed,paid+decoded.2)
    else (none,paid)

theorem readFrames_count {n : ℕ} {arena next : Arena} {cursor source : Bits} {frames : List (Frame n)}
    (found : (readFrames n arena cursor source).1 = some (frames,next)) : frames.length = value cursor := by
  cases ran : AddressedExecutionReadback.execute AddressedReversePayloadProgram.program
      (1+value cursor*AddressedReversePayloadProgram.stepBound cursor.length arena.payloadTotal)
      (prepare arena cursor source).1 with
  | none => simp only [readFrames,ran,reduceCtorEq] at found
  | some result =>
    by_cases stopped : result.state.pc = 86
    · simp only [readFrames,ran,stopped,ite_true,Option.bind_eq_some_iff] at found
      obtain ⟨⟨earlier,suffix⟩,decoded,arrived⟩ := found
      split at arrived
      · have same := congrArg Prod.fst (Option.some.inj arrived)
        change earlier = frames at same
        rw [← same]
        exact readPayloadStream_count decoded
      · contradiction
    · simp only [readFrames,ran,stopped,ite_false,reduceCtorEq] at found

def readFramesBudget (n width heap count payload fieldWidth : ℕ) : ℕ :=
  executeBudget heap width count payload+4*(count*payload)+8+payloadStreamBudget n count fieldWidth

theorem readFramesBudget_mono {n width heap count payload fieldWidth D H K W : ℕ}
    (bits : width ≤ D) (cells : heap ≤ H) (frames : count ≤ K) (words : payload ≤ W) :
    readFramesBudget n width heap count payload fieldWidth ≤ readFramesBudget n D H K W fieldWidth := by
  unfold readFramesBudget
  apply Nat.add_le_add _ (AddressedSampleFrameCodec.payloadStreamBudget_count_mono n fieldWidth frames)
  unfold executeBudget AddressedReversePayloadProgram.stepBound
    ImmutableReferenceTerminal.completeBound ImmutableReferenceSimulation.runBound ImmutableReferenceSimulation.stepBound
  dsimp only
  gcongr

set_option maxHeartbeats 1850000 in
theorem readFrames_spec {n B : ℕ} {arena : Arena} {store : BinaryPayloadTrie.Store}
    (represented : arena.Represents store) (cursor source : Bits) (expected : List (Frame n))
    (canonical : Normal cursor) (counted : value cursor = expected.length)
    (saved : ∀ j (inside : j < expected.length),
      (BinaryPayloadTrie.read store (expected.length-1-j).bits).1 = some (writePayload expected[j]).1)
    (fits : ∀ f ∈ expected, f.selectedFee.size ≤ B ∧ f.sampleFee.size ≤ B ∧ f.measuredWork.size ≤ B) :
    ∃ next, (readFrames n arena cursor source).1 = some (expected,next) ∧ next.Represents store ∧
      Extends arena.memory.heap next.memory.heap ∧ next.payloadTotal = arena.payloadTotal ∧
      next.memory.heap.length ≤ arena.memory.heap.length+2*cursor.length+1+expected.length*(3*cursor.length+4) ∧
      (readFrames n arena cursor source).2 ≤
        readFramesBudget n cursor.length arena.memory.heap.length expected.length arena.payloadTotal B := by
  let words := expected.map fun frame => (writePayload frame).1
  have count : value cursor = words.length := by simpa only [words,List.length_map] using counted
  have present (j : ℕ) (inside : j < words.length) :
      store.tree.lookup (words.length-1-j).bits = some words[j] := by
    have found : j < expected.length := by simpa only [words,List.length_map] using inside
    have entry := saved j found
    rw [BinaryPayloadTrie.read_key,trim_natural] at entry
    simpa only [words,List.length_map,List.getElem_map] using entry
  obtain ⟨run,execution,events,_,terminal,tracks,physical,growth,paid⟩ :=
    AddressedReversePayloadProgram.execute_spec represented cursor source words canonical count present
  have printed : run.events.filterMap emitBit = expected.flatMap (fun frame => (writePayload frame).1) := by
    rw [events,emitted_words]
    rfl
  have sizes (word : Bits) (mem : word ∈ words) : word.length ≤ arena.payloadTotal := by
    obtain ⟨j,inside,rfl⟩ := List.mem_iff_getElem.mp mem
    exact represented.2.2.2.2.2 _ _ (present j inside)
  have width : run.events.length ≤ expected.length*arena.payloadTotal := by
    rw [events]
    simpa only [words,List.length_map] using AddressedReversePayloadProgram.events_width words _ sizes
  let data := readPayloadStream n expected.length (expected.flatMap (fun frame => (writePayload frame).1))
  obtain ⟨decoded,decoderFee⟩ := readPayloadStream_spec expected [] fits
  have stored : data.1 = some (expected,[]) := by simpa only [data,List.append_nil] using decoded
  have decodePaid : data.2 ≤ payloadStreamBudget n expected.length B := by
    simpa only [data,List.append_nil] using decoderFee
  let next := afterExecution arena run.state
  have exactRead : readFrames n arena cursor source =
      (some (expected,next),(prepare arena cursor source).2+run.operations+4*run.events.length+8+data.2) := by
    simp only [readFrames]
    change (match AddressedReversePayloadProgram.execute arena cursor source with | none => _ | some result => _) = _
    rw [execution]
    dsimp only
    rw [ite_eq_left terminal,counted,printed]
    change (data.1.bind _,_) = _
    simp only [stored,Option.bind_some,List.isEmpty_nil,ite_true]
    rfl
  rw [exactRead]
  refine ⟨next,rfl,tracks,physical,rfl,?_,?_⟩
  · change run.state.heap.length ≤ _
    simpa only [words,List.length_map] using growth
  · simp only [words,List.length_map] at paid
    unfold readFramesBudget
    dsimp only
    omega

end DirectedFlowCutGap.AddressedSavedFrameStream
