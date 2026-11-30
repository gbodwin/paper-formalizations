import DirectedFlowCutGap.AddressedCompactScriptResources

/-! The reached allocation space depends on operand widths and never on the
old physical heap size. The charged running time also uses that heap size. -/
namespace DirectedFlowCutGap.AddressedCompactAllocationResources

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open AddressedCompactAppend (Result Represents)
open AddressedCompactReadback (Ready operandBudget)
open AddressedCompactScriptResources (appendBudget layoutBudget physical_bounds)

def cells (width : ℕ) : ℕ := 4*width+2+layoutBudget width

def work (h records lengthWidth width : ℕ) : ℕ :=
  operandBudget h lengthWidth+appendBudget (records+4*width+2) width+8

theorem appendBudget_mono {h k w : ℕ} (grown : h ≤ k) : appendBudget h w ≤ appendBudget k w := by
  dsimp only [appendBudget,completeBound,ImmutableReferenceSimulation.stepBound,runBound]
  gcongr

set_option maxHeartbeats 1200000 in
theorem append_bounds (prior : BitState 244) (typed : BinaryPayloadTrie.Store)
    (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store) (base : ℕ)
    (length : Bits) (cell : Cell Bits) (width : ℕ)
    (ready : Ready prior typed) (same : typed.Represents legacy) (rep : Represents cache legacy base)
    (size : value length=cache.cells.size) (extent : typed.next.length ≤ width) (len : length.length ≤ width)
    (paid : (cache.cellPrefix[cache.cells.size]?.getD 0).size ≤ width)
    (counted : (cache.countPrefix[cache.cells.size]?.getD 0).size ≤ width) (cellFit : cell.Bounded width) :
    ∃ (out : Result) (reference : BinaryPayloadStore.Store) (updated : BinaryPayloadTrie.Store) (extra : Heap),
      AddressedCompactAllocation.append prior length cell=some out ∧
      Ready out.state updated ∧ updated.Represents reference ∧ Represents (CachedReferenceHeap.append cache cell).1 reference base ∧
      out.state.heap=prior.heap++extra ∧ extra.length ≤ cells width ∧
      out.state.stack.length=prior.stack.length ∧ out.state.source=prior.source ∧
      updated.next.length ≤ typed.next.length+3 ∧ out.operations ≤ work prior.heap.length prior.records length.length width := by
  obtain ⟨seen,added,read,stored,active,payload,address,memory,prepSize,_,stack,source,counterFee⟩ :=
    AddressedCompactReadback.readOperands_exact prior typed legacy cache base length ready same rep size
  let p := seen.payload
  let a := seen.address
  have pFits : p.length ≤ width := by
    rw [show p= _ from payload,Nat.size_eq_bits_len]
    exact paid
  have aFits : a.length ≤ width := by
    rw [show a= _ from address,Nat.size_eq_bits_len]
    exact counted
  have dp : value p=cache.cellPrefix[cache.cells.size]?.getD 0 := by rw [show p= _ from payload,value_bits]
  have da : value a=cache.countPrefix[cache.cells.size]?.getD 0 := by rw [show a= _ from address,value_bits]
  obtain ⟨done,reference,updated,allocated,t,ran,fits,physical,tape,frames,packed,related,tree,_,next,_,literal,_,
    space,steps,fee⟩ := AddressedCompactAppend.run_exact_spec seen.state typed legacy cache base length p a cell
      active.fits same active.extent active.trie rep size dp da
  obtain ⟨cellsBound,costBound⟩ := physical_bounds seen.state typed extent len pFits aFits cellFit
  let script := AddressedCompactAppend.plan typed.next length p a cell
  let h := AddressedArrayContinuation.records seen.state script
  let fuel := (AddressedCachedAllocation.fuelPlan typed.next script).1
  have allocatedSize : allocated.length ≤ layoutBudget width := space.trans cellsBound
  have totalSize : (added++allocated).length ≤ cells width := by
    rw [List.length_append]
    unfold cells
    omega
  have stackCount : done.state.stack.length=prior.stack.length := by
    have count := congrArg List.length frames
    simp only [eraseState,State.map,List.length_map] at count
    exact count.trans (congrArg List.length stack)
  have prepared : seen.state.records ≤ prior.records+4*width+2 := by
    unfold State.records
    rw [memory,List.length_append,stack]
    omega
  have keep : Ready done.state updated := by
    refine ⟨fits,?_,tree⟩
    rw [related.1]
    exact next
  have wider : updated.next.length ≤ typed.next.length+3 := by
    rw [related.1,literal,← same.1]
    have grow := AddressedCachedHeapOperands.sum_width typed.next [true,true]
    simpa only [List.length_cons,List.length_nil] using grow
  have complete : t ≤ fuel := steps
  have monotone : completeBound 244 h h t ≤ completeBound 244 h h fuel := by
    unfold completeBound ImmutableReferenceSimulation.stepBound runBound
    gcongr
  have runFee : done.operations ≤ AddressedCompactAllocation.appendBudget seen.state typed.next length p a cell := by
    change done.operations ≤ script.work+64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25+
      completeBound 244 h h fuel+32*(fuel+1)+12
    change done.operations ≤ script.work+64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25+
      completeBound 244 h h t+24*(fuel+1)+8*(t+1)+12 at fee
    omega
  have charged := runFee.trans (costBound.trans (appendBudget_mono prepared))
  let out : Result := {done with operations:=seen.operations+done.operations+8}
  refine ⟨out,reference,updated,added++allocated,?_,keep,related,packed,?_,totalSize,stackCount,tape.trans source,wider,?_⟩
  · simp only [AddressedCompactAllocation.append,read,Option.bind_some,stored,ran,Option.map_some,out,p,a]
  · rw [physical,memory,List.append_assoc]
  · exact Nat.add_le_add_right (Nat.add_le_add counterFee charged) 8

end DirectedFlowCutGap.AddressedCompactAllocationResources
