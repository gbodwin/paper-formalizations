import DirectedFlowCutGap.AddressedCompactReadback

/-! Append a cell in the compact cache using counters read from the live
physical trie. The three new logical addresses start at the old extent. -/
namespace DirectedFlowCutGap.AddressedCompactAllocation

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open AddressedCompactAppend (Result Represents plan run run_spec)
open AddressedCompactReadback (Operands Ready readOperands readOperands_spec operandBudget)

def append (state : BitState 244) (length : Bits) (cell : Cell Bits) : Option Result :=
  (readOperands state length).bind fun got =>
    (run got.state got.extent length got.payload got.address cell).map fun finished =>
      {finished with operations := got.operations+finished.operations+8}

def appendBudget (state : BitState 244) (extent length payload address : Bits) (cell : Cell Bits) : ℕ :=
  let script := plan extent length payload address cell
  let h := AddressedArrayContinuation.records state script
  let fuel := (AddressedCachedAllocation.fuelPlan extent script).1
  script.work+64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25+
    completeBound 244 h h fuel+32*(fuel+1)+12

set_option maxHeartbeats 1100000 in
theorem append_spec (prior : BitState 244) (typed : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store)
    (cache : CachedReferenceHeap.Store) (base : ℕ) (length : Bits) (cell : Cell Bits)
    (ready : Ready prior typed) (same : typed.Represents legacy)
    (rep : Represents cache legacy base) (size : value length=cache.cells.size) :
    ∃ (out : Result) (reference : BinaryPayloadStore.Store) (updated : BinaryPayloadTrie.Store)
      (readCells extra : Heap) (got : Operands),
      append prior length cell=some out ∧ readOperands prior length=some got ∧
      got.state.heap=prior.heap++readCells ∧ readCells.length ≤ 4*typed.next.length+2 ∧
      out.state.heap=prior.heap++(readCells++extra) ∧ out.state.source=prior.source ∧
      (eraseState out.state).stack=(eraseState prior).stack ∧ Ready out.state updated ∧
      updated.Represents reference ∧ Represents (CachedReferenceHeap.append cache cell).1 reference base ∧
      PayloadTrieReadProgram.Trie (eraseState out.state).heap (eraseState prior).registers.b typed.tree ∧
      value reference.next=value legacy.next+3 ∧
      (∀ q, q<value legacy.next ∨ value legacy.next+3≤q →
        BinaryPayloadStore.observe q reference.slots=BinaryPayloadStore.observe q legacy.slots) ∧
      (let script := plan got.extent length got.payload got.address cell
       extra.length ≤ AddressedArrayContinuation.cells script+
         PayloadTrieReserveCommandProgram.cellBudget typed script.commands script.count) ∧
      out.operations ≤ operandBudget prior.heap.length length.length+
        appendBudget got.state got.extent length got.payload got.address cell+8 := by
  obtain ⟨seen,prep,read,exactExtent,active,payload,address,memory,prepSize,registers,stack,tape,counterFee⟩ :=
    readOperands_spec prior typed legacy cache base length ready same rep size
  obtain ⟨finished,reference,updated,extra,t,done,fits,physical,suffix,frames,rep',same',tree,previous,extent',step,
    outside,space,time,writeFee⟩ := run_spec seen.state typed legacy cache base length seen.payload seen.address
      cell active.fits same active.extent active.trie rep size payload address
  let out : Result := {finished with operations := seen.operations+finished.operations+8}
  refine ⟨out,reference,updated,prep,extra,seen,?_,read,memory,prepSize,?_,suffix.trans tape,?_,
    ⟨fits,?_,tree⟩,same',rep',?_,step,outside,?_,?_⟩
  · simp only [append,read,Option.bind_some,exactExtent,done,Option.map_some,out]
  · rw [physical,memory,List.append_assoc]
  · exact frames.trans (congrArg (List.map (Frame.map value)) stack)
  · rw [same'.1]
    exact extent'
  · have keep : (eraseState seen.state).registers.b=(eraseState prior).registers.b :=
      congrArg (fun rs : Registers Bits => value rs.b) registers
    rw [← keep]
    exact previous
  · simpa only [exactExtent] using space
  · refine Nat.add_le_add_right (Nat.add_le_add counterFee (writeFee.trans ?_)) _
    rw [exactExtent]
    unfold appendBudget
    dsimp only
    let script := plan typed.next length seen.payload seen.address cell
    let h := AddressedArrayContinuation.records seen.state script
    let fuel := (AddressedCachedAllocation.fuelPlan typed.next script).1
    have each : t ≤ fuel := time
    have monotone : completeBound 244 h h t ≤ completeBound 244 h h fuel := by
      unfold completeBound ImmutableReferenceSimulation.stepBound runBound
      gcongr
    change script.work+64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25+
      completeBound 244 h h t+24*(fuel+1)+8*(t+1)+12 ≤
      script.work+64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25+
      completeBound 244 h h fuel+32*(fuel+1)+12
    omega

end DirectedFlowCutGap.AddressedCompactAllocation
