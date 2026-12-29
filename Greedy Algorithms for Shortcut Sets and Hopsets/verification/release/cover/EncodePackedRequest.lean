import EncodePackedFields
import WordLimbWidth

namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM MinCostFlow

private def edgeFields (e : Edge) : List PackedField :=
  [.unsigned e.tail,.unsigned e.head,.signed e.lower,.signed e.upper,.signed e.cost]

/-- Logical description of the fixed records presented to the request encoder. -/
def requestFields (I : Instance) : List PackedField :=
  .unsigned I.n :: .unsigned I.m :: (I.edges.flatMap edgeFields ++ I.demand.map .signed)

theorem requestFields_magnitudes (I : Instance) :
    (requestFields I).map PackedField.magnitude = inputMagnitudes I := by
  simp only [requestFields,inputMagnitudes,List.map_cons,List.map_append,List.map_flatMap,List.map_map]
  rfl

theorem requestFields_length (I : Instance) : (requestFields I).length = (inputMagnitudes I).length := by
  rw [← requestFields_magnitudes,List.length_map]

/-- This is exactly the upstream input encoding, including its field order. -/
theorem requestFields_encode (I : Instance) :
    I.encode = I.limbWidth :: fieldsOutput I.limbWidth (requestFields I) := by
  simp [Instance.encode,fieldsOutput,requestFields,edgeFields,PackedField.outputWords,
    List.flatMap_assoc,List.flatMap_map]
  congr 1
  funext e
  simp [Edge.encode,List.append_assoc]

private def outputFieldsAddress : Expr := .bin .add (.reg 3) (.const 1)

/-- The arguments are the magnitude buffer, field tape, number of fields and
output address. Return the encoded length, as expected by the guest runner. -/
def encodePackedRequest (widthProc fieldsProc : ℕ) : Stmt :=
  .seq (.call 4 widthProc [.reg 0,.reg 2])
    (.seq (.store (.reg 3) (.reg 4))
      (.seq (.call 5 fieldsProc [.reg 1,outputFieldsAddress,.reg 2])
        (.ret (.bin .sub (.reg 5) (.reg 3)))))

/-- Starting from prepared magnitudes and fields, write the literal request
and preserve both inputs, all other memory, and the random bit position. -/
theorem encodePackedRequest_runs
    {w widthProc fieldsProc scanProc logProc fieldProc integerProc mags tape dest pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} (I : Instance)
    (hWidth : host.procs[widthProc]? = some (requestWidthBody scanProc logProc))
    (hFields : host.procs[fieldsProc]? = some (encodePackedFieldsBody fieldProc))
    (hScan : host.procs[scanProc]? = some (sumFieldBitsBody logProc))
    (hLog : host.procs[logProc]? = some log2Word)
    (hField : host.procs[fieldProc]? = some (encodePackedField integerProc))
    (hInt : host.procs[integerProc]? = some encodeIntWord)
    (hMags : ListAt mem mags (inputMagnitudes I))
    (hTape : ListAt mem tape (fieldsInput (requestFields I)))
    (hMagsBelow : mags+(inputMagnitudes I).length ≤ dest)
    (hTapeBelow : tape+3*(requestFields I).length ≤ dest)
    (hFit : dest+I.encode.length < 2^w) (hBits : I.bitLength < 2^w)
    (hWord : ∀ x ∈ inputMagnitudes I, x < 2^w ∧ x < 2^I.limbWidth) :
    ∃ finish cost,
      Runs w host bits (encodePackedRequest widthProc fieldsProc)
        (startState [mags,tape,(requestFields I).length,dest] mem pos)
        (.returned I.encode.length) finish cost ∧
      ListAt finish.mem dest I.encode ∧
      (∀ a, a < dest ∨ dest+I.encode.length ≤ a → finish.mem a = mem a) ∧
      finish.pos = pos ∧ (∀ a ∈ I.encode, a < 2^w) ∧
      cost ≤ fieldScanCost (inputMagnitudes I)+13*Nat.log 2 I.bitLength+
        53*(requestFields I).length+53 := by
  let fields := requestFields I
  let len := fields.length
  let payload := fieldsOutput I.limbWidth fields
  let initial := startState [mags,tape,len,dest] mem pos
  have hLen : len = (inputMagnitudes I).length := requestFields_length I
  have hTapeBound : tape+3*fields.length ≤ dest := hTapeBelow
  have hEncoding : I.encode = I.limbWidth :: payload := requestFields_encode I
  have hSize : I.encode.length = 1+payload.length := by simp [hEncoding,Nat.add_comm]
  have hDest1 : dest+1 < 2^w := by omega
  have hDestEnd : dest+1+payload.length < 2^w := by omega
  have hOne : 1 < 2^w := by omega
  have hTwo : 2 < 2^w := by
    have hHeader : 3 ≤ I.encode.length := by simp [Instance.encode]
    omega
  let widthStart := startState [mags,len] mem pos
  obtain ⟨scanned,hWidthRun,hScanMem,hScanPos⟩ := requestWidthBody_runs
    (host := host) (bits := bits) (st := widthStart) I hScan hLog hTwo
    (by simp [widthStart,startState]) (by simp [widthStart,startState,hLen])
    hMags (fun x hx => (hWord x hx).1) (by omega) hBits
  let headed := {scanned with regs := Function.update initial.regs 4 I.limbWidth}
  let widthCost := fieldScanCost (inputMagnitudes I)+13*Nat.log 2 I.bitLength+29
  have hWidthCall : Runs w host bits (.call 4 widthProc [.reg 0,.reg 2])
      initial .normal headed (widthCost+3) := by
    refine runs_call_iff.mpr ⟨[mags,len],_,.returned I.limbWidth,scanned,widthCost,
      by simp [initial,startState,evalArgs,Expr.eval],hWidth,hWidthRun,rfl,rfl,?_⟩
    simp [argsSize,Expr.size]
    omega
  let stored := {headed with mem := Function.update headed.mem dest I.limbWidth}
  have hStore : Runs w host bits (.store (.reg 3) (.reg 4)) headed .normal stored 3 :=
    runs_store_iff.mpr ⟨dest,I.limbWidth,by simp [headed,initial,startState,Expr.eval],
      by simp [headed,Expr.eval],rfl,rfl,rfl⟩
  have hStoredTape : ListAt stored.mem tape (fieldsInput fields) := by
    intro i hi
    rw [fieldsInput_length] at hi
    have hBelow : tape+i < dest := by omega
    have hPreserved : stored.mem (tape+i) = mem (tape+i) := by
      simp [stored,headed,hScanMem,widthStart,startState,Function.update_of_ne (ne_of_lt hBelow)]
    exact hPreserved.trans (hTape i (by rw [fieldsInput_length]; exact hi))
  have hFieldWords : ∀ f ∈ fields, f.magnitude < 2^w ∧ f.magnitude < 2^I.limbWidth := by
    intro f hf
    apply hWord
    rw [← requestFields_magnitudes]
    exact List.mem_map_of_mem hf
  let fieldsStart := startState [tape,dest+1,len] stored.mem stored.pos
  obtain ⟨emitted,emitCost,hEmitRun,hEmitWords,hEmitFrame,hEmitPos,hOutputWords,hEmitCost⟩ :=
    encodePackedFieldsBody_runs (host := host) (bits := bits) (width := I.limbWidth)
      fields hField hInt (st := fieldsStart) (src := tape) (dest := dest+1)
      (by simp [fieldsStart,startState]) (by simp [fieldsStart,startState])
      (by simp [fieldsStart,startState,len]) hStoredTape (hTapeBound.trans (Nat.le_succ _)) hDestEnd hFieldWords
  change ∀ a, a < dest+1 ∨ dest+1+payload.length ≤ a → emitted.mem a = stored.mem a at hEmitFrame
  let next := dest+1+payload.length
  let finish := {emitted with regs := Function.update stored.regs 5 next}
  have hEmitCall : Runs w host bits (.call 5 fieldsProc [.reg 1,outputFieldsAddress,.reg 2])
      stored .normal finish (emitCost+6) := by
    refine runs_call_iff.mpr ⟨[tape,dest+1,len],_,.returned next,emitted,emitCost,
      ?_,hFields,hEmitRun,rfl,rfl,?_⟩
    · simp [stored,headed,initial,startState,evalArgs,Expr.eval,outputFieldsAddress,BinOp.eval,
        hOne,hDest1]
    · simp [argsSize,Expr.size,outputFieldsAddress]
      omega
  have hReturn : Runs w host bits (.ret (.bin .sub (.reg 5) (.reg 3))) finish
      (.returned I.encode.length) finish 4 := by
    refine runs_ret_iff.mpr ⟨_,?_,rfl,rfl,rfl⟩
    have hSub : next-dest = I.encode.length := by dsimp [next]; omega
    have hSizeFit : I.encode.length < 2^w := by omega
    simp [finish,stored,headed,initial,startState,Expr.eval,BinOp.eval,hSub,hSizeFit]
  have hSuffix : Runs w host bits
      (.seq (.call 5 fieldsProc [.reg 1,outputFieldsAddress,.reg 2])
        (.ret (.bin .sub (.reg 5) (.reg 3)))) stored (.returned I.encode.length) finish (emitCost+11) :=
    runs_seq_iff.mpr (Or.inr ⟨finish,_,_,hEmitCall,hReturn,by omega⟩)
  have hMiddle : Runs w host bits
      (.seq (.store (.reg 3) (.reg 4))
        (.seq (.call 5 fieldsProc [.reg 1,outputFieldsAddress,.reg 2])
          (.ret (.bin .sub (.reg 5) (.reg 3))))) headed (.returned I.encode.length) finish
      (emitCost+15) := runs_seq_iff.mpr (Or.inr ⟨stored,_,_,hStore,hSuffix,by omega⟩)
  refine ⟨finish,widthCost+emitCost+19,?_,?_,?_,?_,?_,?_⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨headed,_,_,hWidthCall,hMiddle,by omega⟩)
  · rw [hEncoding,listAt_cons]
    refine ⟨?_,hEmitWords⟩
    change emitted.mem dest = I.limbWidth
    rw [hEmitFrame dest (Or.inl (by omega))]
    simp [stored]
  · intro a ha
    change emitted.mem a = mem a
    rw [hEmitFrame a (by omega)]
    have hNe : a ≠ dest := by omega
    simp [stored,headed,hScanMem,widthStart,startState,Function.update_of_ne hNe]
  · exact hEmitPos.trans hScanPos
  · intro a ha
    rw [hEncoding,List.mem_cons] at ha
    rcases ha with rfl | ha
    · by_cases hz : I.bitLength = 0
      · simp [Instance.limbWidth,hz,hOne]
      · have hLogSmall := Nat.log_lt_self 2 hz
        unfold Instance.limbWidth
        omega
    · exact hOutputWords a ha
  · change emitCost ≤ 53*len+5 at hEmitCost
    dsimp [widthCost,len,fields] at *
    omega

end GreedyShortcuts.ChainCoverFlow.WordCodec
