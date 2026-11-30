import DirectedFlowCutGap.AddressedSamplePayloadStore
import DirectedFlowCutGap.PayloadTrieCopyProgram
import DirectedFlowCutGap.ReusableAddressedHeap
import DirectedFlowCutGap.GuardedReferenceExecution
import DirectedFlowCutGap.BinaryNaturalOperations

/-! Use the fixed direct-write entry on a live sample heap. Initializing the
arena stores the logical extent once. A write allocates only its key and
payload, then returns an updated root in the same append-only memory. -/
namespace DirectedFlowCutGap.AddressedLiveSampleStore

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PackedWordPairTable (Prepared StateBound Extends allocate word word_spec)
open PayloadTrieReadProgram (Entry Trie)
open PhysicalCoverAccess (Read)
open AddressedSampleFrameCodec (Frame writePayload payloadWidth payloadBudget payload_spec)

structure Arena where
  memory : Prepared
  limit : Bits
  limitWidth : ℕ
  payloadTotal : ℕ

def Arena.Represents (arena : Arena) (logical : BinaryPayloadTrie.Store) : Prop :=
  StateBound arena.memory ∧ arena.limit.length ≤ arena.memory.heap.length ∧
    arena.limitWidth = logical.next.length ∧
    Trie (eraseHeap arena.memory.heap) (value arena.memory.root) logical.tree ∧
    BoolList (eraseHeap arena.memory.heap) (value arena.limit) logical.next ∧
    ∀ key bytes, logical.tree.lookup key = some bytes → bytes.length ≤ arena.payloadTotal

def start (extent : Bits) : Arena × ℕ :=
  let saved := word extent PackedWordPairTable.empty
  let empty := allocate .nil saved
  (⟨{empty with operations := 0},saved.root,extent.length,0⟩,empty.operations+extent.length+4)

theorem start_spec (extent : Bits) :
    let built := start extent
    built.1.Represents ⟨extent,.empty⟩ ∧ built.1.memory.heap.length = 2*extent.length+2 ∧
    built.2 ≤ 64*(2*extent.length+2)^3+extent.length+4 := by
  let saved := word extent PackedWordPairTable.empty
  let empty := allocate .nil saved
  have stored := word_spec extent PackedWordPairTable.empty_bound
  have bounded : StateBound empty := PackedWordPairTable.allocate_bound stored.bound trivial
  have appended := PackedWordPairTable.allocate_extends .nil saved
  have heapSize : empty.heap.length = 2*extent.length+2 := by
    rw [PackedWordPairTable.allocate_length,stored.length]
    simp only [PackedWordPairTable.empty,List.length_nil,Nat.zero_add]
    omega
  refine ⟨⟨⟨bounded.next_value,bounded.next_width,bounded.root_width,bounded.heap_bound,Nat.zero_le _⟩,
      stored.bound.root_width.trans appended.length_le,rfl,
      .empty (PackedWordPairTable.allocate_lookup stored.bound .nil),appended.word stored.representation,?_⟩,heapSize,?_⟩
  · intro key bytes found
    simp at found
  change empty.operations+extent.length+4 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add_right (by simpa only [heapSize] using bounded.charge) _) _

private theorem extendTrie {base out : Heap} (extension : Extends base out) {root : ℕ}
    {tree : BinaryPayloadTrie.Tree} (stored : Trie (eraseHeap base) root tree) : Trie (eraseHeap out) root tree := by
  obtain ⟨fresh,rfl⟩ := extension
  rw [PackedBooleanConstructor.eraseHeap_append]
  exact PayloadTrieWriteProgram.trie_extend stored (eraseHeap fresh)

private def writeInput (arena : Arena) (key payload tape : Bits) : BitState 103 × ℕ :=
  let address := trim key
  let path := word address.1 arena.memory
  let data := word payload path
  let entry := allocate (.pair data.root data.root) data
  (⟨entry.heap,entry.next,⟨entry.root,arena.memory.root,path.root,arena.limit⟩,[],1,tape⟩,
    entry.operations+address.2+12)

private theorem writeInput_spec {arena : Arena} {logical : BinaryPayloadTrie.Store}
    (represented : arena.Represents logical) (address payload tape : Bits) :
    let p := writeInput arena address payload tape
    ReusableAddressedHeap.Fits p.1 ∧ Extends arena.memory.heap p.1.heap ∧ p.1.source = tape ∧
    p.1.heap.length = arena.memory.heap.length+2*(trim address).1.length+2*payload.length+3 ∧
    Entry (eraseState p.1).heap (eraseState p.1).registers.a (some payload) ∧
    Trie (eraseState p.1).heap (eraseState p.1).registers.b logical.tree ∧
    BoolList (eraseState p.1).heap (eraseState p.1).registers.c (trim address).1 ∧
    BoolList (eraseState p.1).heap (eraseState p.1).registers.d logical.next ∧
    p.2 ≤ 64*p.1.heap.length^3+8*address.length+13 := by
  obtain ⟨base,limitWidth,_,trie,limit,_⟩ := represented
  let key := trim address
  let path := word key.1 arena.memory
  let data := word payload path
  let cell : Cell Bits := .pair data.root data.root
  let entry := allocate cell data
  have k := word_spec key.1 base
  have w := word_spec payload k.bound
  have bounded : StateBound entry := PackedWordPairTable.allocate_bound w.bound ⟨w.bound.root_width,w.bound.root_width⟩
  have alloc := PackedWordPairTable.allocate_extends cell data
  have fromPath := w.extension.trans alloc
  have fromBase := k.extension.trans fromPath
  have size : entry.heap.length = arena.memory.heap.length+2*key.1.length+2*payload.length+3 := by
    rw [PackedWordPairTable.allocate_length,w.length,k.length]
    omega
  have regs : (⟨entry.root,arena.memory.root,path.root,arena.limit⟩ : Registers Bits).All
      (fun a => a.length ≤ entry.heap.length) :=
    ⟨bounded.root_width,base.root_width.trans fromBase.length_le,k.bound.root_width.trans fromPath.length_le,
     limitWidth.trans fromBase.length_le⟩
  refine ⟨⟨bounded.next_value,le_rfl,bounded.next_width,bounded.heap_bound,regs,by simp [writeInput]⟩,
    fromBase,rfl,size,?_,extendTrie fromBase trie,fromPath.word k.representation,
    fromBase.word limit,?_⟩
  · exact .word (PackedWordPairTable.allocate_lookup w.bound cell) (alloc.word w.representation)
  · change entry.operations+key.2+12 ≤ 64*entry.heap.length^3+8*address.length+13
    have cost := (trim_spec address).2.2.2
    have paid := bounded.charge
    change key.2 = 8*address.length+1 at cost
    omega

private def writeFuel (arena : Arena) (address : Bits) : ℕ := 33*address.length+16*arena.limitWidth+37

def saveWord (arena : Arena) (address : Bits) (payload : Bits × ℕ) (tape : Bits) : Read Arena :=
  let made := writeInput arena address payload.1 tape
  match GuardedReferenceExecution.execute PayloadTrieCopyProgram.program (writeFuel arena address) made.1
      (payload.2+made.2) with
  | none => (none,payload.2+made.2+4)
  | some (out,paid) =>
    if out.pc = 102 then
      let tally := BinaryNaturalOperations.add arena.payloadTotal payload.1.length
      (some ⟨ReusableAddressedHeap.seed out .r3,arena.limit,arena.limitWidth,tally.1⟩,
        paid+4+payload.1.length+tally.2)
    else (none,paid+4)

private theorem guard_no_reads (source : Bits) : GuardedReferenceExecution.requestCount [] ≤ source.length :=
  Nat.zero_le _

theorem saveWord_spec {P D : ℕ} {arena : Arena} {logical : BinaryPayloadTrie.Store}
    (represented : arena.Represents logical) (address : Bits) (payload : Bits × ℕ) (tape : Bits)
    (inRange : value address < value logical.next) (extent : logical.next.length ≤ D) (index : address.length ≤ D)
    (width : payload.1.length ≤ P) :
    let h := arena.memory.heap.length+2*D+2*P+3
    let steps := 49*D+36
    ∃ (next : Arena) (logical' : BinaryPayloadTrie.Store),
      (saveWord arena address payload tape).1 = some next ∧ next.Represents logical' ∧
      (BinaryPayloadTrie.write logical address payload.1).1 = some logical' ∧
      Extends arena.memory.heap next.memory.heap ∧ next.memory.heap.length ≤ h+6*D+6 ∧
      next.payloadTotal ≤ arena.payloadTotal+P ∧
      (saveWord arena address payload tape).2 ≤ payload.2+64*h^3+8*D+17+
        completeBound 103 (h+1) h steps+(steps+1)*GuardedReferenceExecution.guardCost 103+
        P+BinaryRawRational.budget (arena.payloadTotal+P)+4 := by
  let p := writeInput arena address payload.1 tape
  let h := arena.memory.heap.length+2*D+2*P+3
  let steps := 49*D+36
  obtain ⟨ready,extension,_,size,entry,trie,key,limit,prepared⟩ := writeInput_spec represented address payload.1 tape
  have readyHeap : p.1.heap.length ≤ h := by
    have trimmed := (trim_spec address).2.2.1.trans index
    change p.1.heap.length = _ at size
    unfold h
    omega
  have readyRecords : p.1.records ≤ h+1 := by
    change p.1.heap.length+0+1 ≤ h+1
    omega
  have bounded := ready.2.mono readyRecords readyHeap
  have dense : (eraseState p.1).next = (eraseState p.1).heap.length := by
    simpa only [eraseState,State.map,List.length_map] using ready.1
  obtain ⟨t,charge,out,added,time,growth,ran,prefixEq,_,_,_,status,_,halt,paid⟩ :=
    PayloadTrieCopyProgram.direct_write_bit logical address payload.1 p.1 bounded rfl dense entry trie key limit
  have fuel : t < writeFuel arena address := by
    unfold writeFuel PayloadTrieCopyProgram.writeStepBudget at *
    rw [represented.2.2.1]
    omega
  have ht : t ≤ steps := by
    unfold steps PayloadTrieCopyProgram.writeStepBudget at *
    omega
  have accepted := PayloadTrieCopyProgram.direct_write_result status
  let logical' : BinaryPayloadTrie.Store := ⟨logical.next,logical.tree.insert (trim address).1 payload.1⟩
  have saved : (BinaryPayloadTrie.write logical address payload.1).1 = some logical' := by
    rw [BinaryPayloadTrie.write_value,ite_eq_left inRange]
  rw [saved] at accepted
  change out.pc = 102 ∧ Trie (eraseHeap out.heap) (value out.registers.d) logical'.tree at accepted
  have execution := GuardedReferenceExecution.execute_eq ran halt (writeFuel arena address) (payload.2+p.2) fuel
  rw [ite_eq_left (guard_no_reads p.1.source)] at execution
  let tally := BinaryNaturalOperations.add arena.payloadTotal payload.1.length
  let fresh : Arena := ⟨ReusableAddressedHeap.seed out .r3,arena.limit,arena.limitWidth,tally.1⟩
  have whole := extension.trans (show Extends p.1.heap out.heap from ⟨added,prefixEq⟩)
  have outputFit := ReusableAddressedHeap.run ran ready
  have observed : fresh.Represents logical' := by
    refine ⟨ReusableAddressedHeap.seed_spec outputFit .r3,represented.2.1.trans whole.length_le,represented.2.2.1,
      accepted.2,whole.word represented.2.2.2.2.1,?_⟩
    intro key bytes known
    change (logical.tree.insert (trim address).1 payload.1).lookup key = some bytes at known
    change bytes.length ≤ tally.1
    rw [BinaryPayloadTrie.Tree.lookup_insert] at known
    simp only [tally,BinaryNaturalOperations.add_value]
    split at known
    · obtain rfl := Option.some.inj known
      exact Nat.le_add_left _ _
    · exact (represented.2.2.2.2.2 key bytes known).trans (Nat.le_add_right _ _)
  have sizeBound : fresh.memory.heap.length ≤ h+6*D+6 := by
    change out.heap.length ≤ _
    rw [prefixEq,List.length_append]
    unfold PayloadTrieCopyProgram.cellBudget at growth
    omega
  have runCap : completeBound 103 (h+1) h t ≤ completeBound 103 (h+1) h steps := by
    unfold completeBound runBound stepBound
    gcongr
  have prepCap : p.2 ≤ 64*h^3+8*D+13 := by
    exact prepared.trans (by gcongr)
  have guard := Nat.mul_le_mul_right (GuardedReferenceExecution.guardCost 103) (Nat.add_le_add_right ht 1)
  let work := payload.2+p.2+charge+(attempt PayloadTrieCopyProgram.program out).operations+
    (t+1)*GuardedReferenceExecution.guardCost 103
  change GuardedReferenceExecution.execute PayloadTrieCopyProgram.program (writeFuel arena address)
    (writeInput arena address payload.1 tape).1
    (payload.2+(writeInput arena address payload.1 tape).2) = some (out,work) at execution
  have ranSave : saveWord arena address payload tape = (some fresh,work+4+payload.1.length+tally.2) := by
    simp only [saveWord]
    rw [execution]
    dsimp only
    rw [ite_eq_left accepted.1]
  have total : fresh.payloadTotal ≤ arena.payloadTotal+P := by
    simp only [fresh,tally,BinaryNaturalOperations.add_value]
    exact Nat.add_le_add_left width _
  have tallyPaid : tally.2 ≤ BinaryRawRational.budget (arena.payloadTotal+P)+4 :=
    BinaryNaturalOperations.add_paid ((BinaryNaturalOperations.size_le_self _).trans (Nat.le_add_right _ _))
      ((BinaryNaturalOperations.size_le_self _).trans (width.trans (Nat.le_add_left _ _)))
  refine ⟨fresh,logical',?_,observed,?_,whole,sizeBound,total,?_⟩
  · rw [ranSave]
  · exact saved
  · have capped := paid.trans runCap
    rw [ranSave]
    change work+4+payload.1.length+tally.2 ≤ payload.2+64*h^3+8*D+17+completeBound 103 (h+1) h steps+
      (steps+1)*GuardedReferenceExecution.guardCost 103+P+BinaryRawRational.budget (arena.payloadTotal+P)+4
    unfold work
    omega

def save {n : ℕ} (arena : Arena) (address : Bits) (frame : Frame n) (tape : Bits) : Read Arena :=
  saveWord arena address (writePayload frame) tape

theorem save_spec {n B D : ℕ} {arena : Arena} {logical : BinaryPayloadTrie.Store}
    (represented : arena.Represents logical) (address : Bits) (frame : Frame n) (tape : Bits)
    (inRange : value address < value logical.next) (extent : logical.next.length ≤ D) (index : address.length ≤ D)
    (fits : frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B) :
    let h := arena.memory.heap.length+2*D+2*payloadWidth n B+3
    let steps := 49*D+36
    ∃ (next : Arena) (logical' : BinaryPayloadTrie.Store),
      (save arena address frame tape).1 = some next ∧ next.Represents logical' ∧
      (AddressedSamplePayloadStore.save logical address frame).1 = some logical' ∧
      Extends arena.memory.heap next.memory.heap ∧ next.memory.heap.length ≤ h+6*D+6 ∧
      next.payloadTotal ≤ arena.payloadTotal+payloadWidth n B ∧
      (save arena address frame tape).2 ≤ payloadBudget n B+64*h^3+8*D+17+
        completeBound 103 (h+1) h steps+(steps+1)*GuardedReferenceExecution.guardCost 103+
        payloadWidth n B+BinaryRawRational.budget (arena.payloadTotal+payloadWidth n B)+4 := by
  obtain ⟨width,encoded,_,_⟩ := payload_spec frame fits
  obtain ⟨next,logical',saved,tracks,result,extension,cells,total,paid⟩ :=
    saveWord_spec represented address (writePayload frame) tape inRange extent index width
  refine ⟨next,logical',saved,tracks,result,extension,cells,total,paid.trans ?_⟩
  gcongr

end DirectedFlowCutGap.AddressedLiveSampleStore
