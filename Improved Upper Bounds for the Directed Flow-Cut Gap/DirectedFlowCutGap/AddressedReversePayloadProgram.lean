import DirectedFlowCutGap.AddressedExecutionReadback
import DirectedFlowCutGap.AddressedLiveSampleStore
import DirectedFlowCutGap.BinaryPredecessorExecution
import DirectedFlowCutGap.PayloadTrieEmitProgram
import DirectedFlowCutGap.PayloadTrieWriteProgram

/-! A fixed controller enumerates the saved keys below a canonical cursor.
The payloads are emitted literally in descending key order. -/
namespace DirectedFlowCutGap.AddressedReversePayloadProgram

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PayloadTrieReadProgram (Trie)

private def predecessorLabel (pc : Fin 64) : Fin 88 := ⟨pc.val,by omega⟩
private def payloadLabel (pc : Fin 19) : Fin 88 := ⟨pc.val+64,by omega⟩

def program : Program 88 := fun pc =>
  if pc.val = 63 then .move .r0 .r3 83
  else if h : pc.val < 64 then
    ReferenceProgramLabels.instruction predecessorLabel (BinaryPredecessorProgram.program ⟨pc.val,h⟩)
  else if pc.val = 81 then .ret .r3
  else if h : pc.val < 83 then
    ReferenceProgramLabels.instruction payloadLabel (PayloadTrieEmitProgram.program ⟨pc.val-64,by omega⟩)
  else match pc.val with
  | 83 => .move .r1 .r2 84
  | 84 => .call 64 85 .r3
  | 85 => .branch .r0 86 87 87 62
  | _ => .halt

private theorem predecessor_slots (pc : Fin 64) (live : BinaryPredecessorProgram.program pc ≠ .halt) :
    program (predecessorLabel pc) =
      ReferenceProgramLabels.instruction predecessorLabel (BinaryPredecessorProgram.program pc) := by
  by_cases last : pc.val = 63
  · have final : pc = 63 := Fin.ext last
    subst pc
    exact (live rfl).elim
  · simp [program,predecessorLabel,last,pc.isLt]

private theorem payload_slots (pc : Fin 19) (live : PayloadTrieEmitProgram.program pc ≠ .halt) :
    program (payloadLabel pc) =
      ReferenceProgramLabels.instruction payloadLabel (PayloadTrieEmitProgram.program pc) := by
  by_cases last : pc.val+64 = 81
  · have final : pc = 17 := Fin.ext (by omega)
    subst pc
    exact (live rfl).elim
  · simp [program,payloadLabel,last,show ¬pc.val+64=63 by omega,
      show ¬pc.val+64<64 by omega,show pc.val+64<83 by omega]

private def state (heap : NaturalHeap) (next a b c d : ℕ) (source : Bits) (pc : Fin 88)
    (stack : List (Frame ℕ 88) := []) : NaturalState 88 := ⟨heap,next,⟨a,b,c,d⟩,stack,pc,source⟩

private theorem join {s u v : NaturalState 88} {t k : ℕ} {events more : List Event}
    (first : NaturalRun program t s events u) (second : NaturalRun program k u more v) :
    NaturalRun program (t+k) s (events++more) v := by
  induction first with
  | done s => simpa using second
  | step head _ ih =>
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,List.append_assoc] using
      NaturalRun.step head (ih second)

private theorem nonempty_word {heap : NaturalHeap} {root : ℕ} {cursor : Bits}
    (stored : BoolList heap root cursor) (nonempty : cursor ≠ []) :
    ∃ bit tail, heap[root]? = some (.pair bit tail) := by
  cases stored with
  | nil _ => contradiction
  | cons cell _ _ => exact ⟨_,_,cell⟩

def stepBound (width payload : ℕ) : ℕ := 31*width+4*payload+43

set_option maxHeartbeats 1800000 in
private theorem sequence_high {D W : ℕ} (expected : List Bits) {tree : BinaryPayloadTrie.Tree}
    {heap : NaturalHeap} {next a b c d : ℕ} {cursor : Bits} (source : Bits)
    (storedCursor : BoolList heap a cursor) (trie : Trie heap c tree) (dense : next = heap.length)
    (canonical : Normal cursor) (counted : value cursor = expected.length) (width : cursor.length ≤ D)
    (saved : ∀ j (inside : j < expected.length), tree.lookup (expected.length-1-j).bits = some expected[j])
    (sizes : ∀ word ∈ expected, word.length ≤ W) :
    ∃ t out, t ≤ 1+expected.length*stepBound D W ∧
      NaturalRun program t (state heap next a b c d source 85)
        (expected.flatMap fun word => word.map Event.emit) out ∧
      out.source = source ∧ out.stack = [] ∧ out.pc = 86 ∧ out.next = out.heap.length ∧
      out.heap.length ≤ heap.length+expected.length*(3*D+4) := by
  induction expected generalizing heap next a b c d cursor with
  | nil =>
    have empty : cursor = [] := (normal_zero canonical).mp counted
    subst cursor
    cases storedCursor with
    | nil last =>
      have stop : tickNatural program (state heap next a b c d source 85) =
          some ⟨state heap next a b c d source 86,[],0⟩ := by
        simp [tickNatural,program,state,Registers.get,tagBranch,last]
      exact ⟨1,_,by simp,NaturalRun.step stop (NaturalRun.done _),rfl,rfl,rfl,dense,by simp [state]⟩
  | cons first rest ih =>
    have nonzero : cursor ≠ [] := by
      intro empty
      rw [empty] at counted
      simp [value] at counted
    obtain ⟨_,_,node⟩ := nonempty_word storedCursor nonzero
    have enter : tickNatural program (state heap next a b c d source 85) =
        some ⟨state heap next a b c d source 62,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,tagBranch,node]
    obtain ⟨added,offset,length,lowered,word⟩ := BinaryPredecessorProgram.pred storedCursor next b c d dense [] source
    let newHeap := heap++added
    let frontier := next+added.length
    let readRegs : Registers ℕ := ⟨offset,c,c,offset⟩
    let caller : Frame ℕ 88 := ⟨85,.r3,readRegs⟩
    let lookupStart : NaturalState 12 := ⟨newHeap,frontier,readRegs,[],0,source⟩
    have afterNormal : Normal (predecessor cursor).1 := by
      unfold predecessor
      dsimp only
      split
      · exact Normal.nil
      · exact (trim_spec (predCore cursor).1).1
    have firstAddress : (predecessor cursor).1 = rest.length.bits := by
      rw [← normal_bits afterNormal,(predecessor_spec cursor).1,counted]
      simp
    have smaller : (predecessor cursor).1.length ≤ D := by
      rw [(predecessor_spec cursor).2.1]
      have bound : Nat.size (value cursor) ≤ cursor.length := by
        rw [← trim_length]
        exact (trim_spec cursor).2.2.1
      exact (Nat.size_le_size (Nat.sub_le _ _)).trans (bound.trans width)
    have selected : tree.lookup (predecessor cursor).1 = some first := by
      rw [firstAddress]
      have item : (first::rest)[0]'(by simp) = first := rfl
      simpa only [List.length_cons,Nat.add_sub_cancel,Nat.sub_zero,item] using saved 0 (by simp)
    have nextTrie : Trie newHeap c tree := PayloadTrieWriteProgram.trie_extend trie added
    obtain ⟨looked,result,lookBudget,lookedUp,sameHeap,sameNext,sameStack,sameTape,returned⟩ :=
      PayloadTrieEmitProgram.read_high_with_stack lookupStart rfl word nextTrie
    rw [selected] at lookBudget lookedUp returned
    have lookedRelocated := ReferenceProgramLabels.run payloadLabel PayloadTrieEmitProgram.program program
      payload_slots lookedUp
    let retreat := ReferenceProgramStack.state [caller] (ReferenceProgramLabels.state payloadLabel result)
    have lookedFixed : NaturalRun program looked
        (state newHeap frontier offset c c offset source 64 [caller]) (first.map Event.emit) retreat :=
      ReferenceProgramStack.run program [caller] lookedRelocated
    have arrived : retreat.pc = 81 := by
      change payloadLabel result.pc = 81
      rw [returned]
      rfl
    have resumedStack : retreat.stack = [caller] := by
      simp [retreat,ReferenceProgramStack.state,ReferenceProgramLabels.state,sameStack,lookupStart]
    have resumedHeap : retreat.heap = newHeap := sameHeap
    have resumedNext : retreat.next = frontier := sameNext
    have resumedTape : retreat.source = source := sameTape
    have retStep : program 81 = .ret .r3 := rfl
    have continuation : tickNatural program retreat =
        some ⟨state newHeap frontier offset c c retreat.registers.d source 85,[],0⟩ := by
      simp [tickNatural,arrived,retStep,resumedStack,resumedHeap,resumedNext,resumedTape,
        caller,readRegs,state,Registers.set,Registers.get]
    have beforeLookup : tickNatural program (state newHeap frontier a b c offset source 63) =
        some ⟨state newHeap frontier offset b c offset source 83,[],0⟩ := rfl
    have setTrie : tickNatural program (state newHeap frontier offset b c offset source 83) =
        some ⟨state newHeap frontier offset c c offset source 84,[],0⟩ := rfl
    have callLookup : tickNatural program (state newHeap frontier offset c c offset source 84) =
        some ⟨state newHeap frontier offset c c offset source 64 [caller],[],0⟩ := rfl
    have executed : NaturalRun program (BinaryPredecessorProgram.steps cursor+1)
        (state heap next a b c d source 62) [] (state newHeap frontier a b c offset source 63) :=
      ReferenceProgramLabels.run predecessorLabel BinaryPredecessorProgram.program program predecessor_slots lowered
    have sameDense : frontier = newHeap.length := by simp [frontier,newHeap,dense]
    have remaining (j : ℕ) (inside : j < rest.length) :
        tree.lookup (rest.length-1-j).bits = some rest[j] := by
      have reached : j+1 < (first::rest).length := by simpa using Nat.succ_lt_succ inside
      have eq : (first::rest).length-1-(j+1) = rest.length-1-j := by simp only [List.length_cons]; omega
      have item : (first::rest)[j+1]'reached = rest[j]'inside := rfl
      simpa only [eq,item] using saved (j+1) reached
    have afterCount : value (predecessor cursor).1 = rest.length := by rw [firstAddress,value_bits]
    obtain ⟨tailTime,out,tailBudget,tailRun,sameSource,stack,final,nextValue,cells⟩ :=
      ih word nextTrie sameDense afterNormal afterCount smaller remaining
        (fun data member => sizes data (List.mem_cons_of_mem _ member))
    have body := NaturalRun.step enter (join executed (NaturalRun.step beforeLookup
      (NaturalRun.step setTrie (NaturalRun.step callLookup lookedFixed))))
    have complete := join body (NaturalRun.step continuation tailRun)
    have headBudget := BinaryPredecessorProgram.steps_bound cursor
    have firstSize := sizes first (List.mem_cons_self ..)
    have addCells := BinaryPredecessorProgram.cells_bound cursor
    refine ⟨BinaryPredecessorProgram.steps cursor+1+(looked+1+1+1)+1+(tailTime+1),out,
      ?_,?_,sameSource,stack,final,nextValue,?_⟩
    · change looked ≤ PayloadTrieReadProgram.stepBudget (predecessor cursor).1+4*first.length+3 at lookBudget
      rw [List.length_cons,Nat.succ_mul]
      unfold stepBound BinaryPredecessorProgram.inputSteps PayloadTrieReadProgram.stepBudget at *
      omega
    · simpa only [List.nil_append,List.flatMap_cons] using complete
    · change out.heap.length ≤ newHeap.length+rest.length*(3*D+4) at cells
      simp only [newHeap,List.length_append,length] at cells
      rw [List.length_cons,Nat.succ_mul]
      omega

/-- The fixed controller emits the complete saved sequence and takes one
terminal halt. Each reached payload is read without consuming source bits. -/
theorem read_bit {H B D W : ℕ} (initial : BitState 88) (bounded : initial.Bounded H B)
    (entry : initial.pc = 85) (empty : initial.stack = []) (dense : value initial.next = initial.heap.length)
    (cursor : Bits) (expected : List Bits) (tree : BinaryPayloadTrie.Tree)
    (stored : BoolList (eraseState initial).heap (eraseState initial).registers.a cursor)
    (represented : Trie (eraseState initial).heap (eraseState initial).registers.c tree)
    (canonical : Normal cursor) (counted : value cursor = expected.length) (width : cursor.length ≤ D)
    (saved : ∀ j (inside : j < expected.length), tree.lookup (expected.length-1-j).bits = some expected[j])
    (sizes : ∀ word ∈ expected, word.length ≤ W) :
    ∃ t charge out, t ≤ 1+expected.length*stepBound D W ∧
      Run program t charge initial (expected.flatMap fun word => word.map Event.emit) out ∧
      PackedWordPairTable.Extends initial.heap out.heap ∧
      out.source = initial.source ∧ out.stack = [] ∧ out.pc = 86 ∧ value out.next = out.heap.length ∧
      out.heap.length ≤ initial.heap.length+expected.length*(3*D+4) ∧
      (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 88 H B t := by
  let input := eraseState initial
  have next : input.next = input.heap.length := by
    simpa only [input,eraseState,State.map,List.length_map] using dense
  obtain ⟨t,terminal,time,high,source,stack,control,frontier,cells⟩ := sequence_high expected initial.source
    stored represented next canonical counted width saved sizes
  have assembled : state input.heap input.next input.registers.a input.registers.b input.registers.c
      input.registers.d initial.source 85 = input := by
    cases initial with
    | mk heap next registers stack pc source =>
      cases registers
      change stack = [] at empty
      change pc = 85 at entry
      subst stack
      subst pc
      rfl
  change NaturalRun program t (state input.heap input.next input.registers.a input.registers.b
    input.registers.c input.registers.d initial.source 85) _ terminal at high
  rw [assembled] at high
  have stopped : tickNatural program terminal = none := by rw [tickNatural,control]; rfl
  obtain ⟨charge,out,run,erase,halt,paid,sameTape⟩ := terminating_simulation bounded high stopped
  have finalStack : out.stack = [] := by
    have exactStack : (eraseState out).stack = [] := (congrArg State.stack erase).trans stack
    simpa [eraseState,State.map] using exactStack
  have finalControl : out.pc = 86 := (congrArg State.pc erase).trans control
  have finalNext : value out.next = out.heap.length := by
    have exactNext : (eraseState out).next = (eraseState out).heap.length := erase ▸ frontier
    simpa [eraseState,State.map] using exactNext
  have finalCells : out.heap.length ≤ initial.heap.length+expected.length*(3*D+4) := by
    rw [← erase] at cells
    simpa [input,eraseState,State.map] using cells
  exact ⟨t,charge,out,time,run,PayloadTrieWriteProgram.run_extends run,sameTape.trans source,finalStack,
    finalControl,finalNext,finalCells,halt,paid⟩

def prepare (arena : AddressedLiveSampleStore.Arena) (cursor source : Bits) : BitState 88 × ℕ :=
  let stored := PackedWordPairTable.word cursor arena.memory
  (⟨stored.heap,stored.next,⟨stored.root,[],arena.memory.root,[]⟩,[],85,source⟩,stored.operations+8)

def execute (arena : AddressedLiveSampleStore.Arena) (cursor source : Bits) :
    Option (AddressedExecutionReadback.Execution 88) :=
  let input := prepare arena cursor source
  let fuel := 1+value cursor*stepBound cursor.length arena.payloadTotal
  AddressedExecutionReadback.execute program fuel input.1

def afterExecution (arena : AddressedLiveSampleStore.Arena) (out : BitState 88) : AddressedLiveSampleStore.Arena :=
  {arena with memory := ⟨out.heap,out.next,arena.memory.root,0⟩}

def executeBudget (heap width count payload : ℕ) : ℕ :=
  let size := heap+2*width+2
  let fuel := 1+count*stepBound width payload
  64*size^3+8+completeBound 88 size size fuel+4*(count*payload)+8*(fuel+1)

theorem events_width (expected : List Bits) (W : ℕ) (sizes : ∀ word ∈ expected, word.length ≤ W) :
    (expected.flatMap fun word => word.map Event.emit).length ≤ expected.length*W := by
  induction expected with
  | nil => simp
  | cons first tail ih =>
    have head := sizes first (List.mem_cons_self ..)
    have rest := ih (fun word seen => sizes word (List.mem_cons_of_mem _ seen))
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    omega

set_option maxHeartbeats 1850000 in
theorem execute_spec {arena : AddressedLiveSampleStore.Arena} {store : BinaryPayloadTrie.Store}
    (represented : arena.Represents store) (cursor source : Bits) (expected : List Bits)
    (canonical : Normal cursor) (counted : value cursor = expected.length)
    (saved : ∀ j (inside : j < expected.length), store.tree.lookup (expected.length-1-j).bits = some expected[j]) :
    ∃ result : AddressedExecutionReadback.Execution 88, execute arena cursor source = some result ∧
      result.events = (expected.flatMap fun word => word.map Event.emit) ∧
      result.state.source = source ∧ result.state.pc = 86 ∧
      (afterExecution arena result.state).Represents store ∧
      PackedWordPairTable.Extends arena.memory.heap result.state.heap ∧
      result.state.heap.length ≤ arena.memory.heap.length+2*cursor.length+1+
        expected.length*(3*cursor.length+4) ∧
      (prepare arena cursor source).2+result.operations ≤
        executeBudget arena.memory.heap.length cursor.length expected.length arena.payloadTotal := by
  let initial := prepare arena cursor source
  let stored := PackedWordPairTable.word cursor arena.memory
  let size := arena.memory.heap.length+2*cursor.length+2
  let fuel := 1+expected.length*stepBound cursor.length arena.payloadTotal
  let events := expected.flatMap fun word => word.map Event.emit
  obtain ⟨old,limit,limitWidth,tree,extent,occupied⟩ := represented
  have written := PackedWordPairTable.word_spec cursor old
  have prep : PackedWordPairTable.Extends arena.memory.heap initial.1.heap := written.extension
  have storage : initial.1.heap.length+1 = size := by
    change stored.heap.length+1 = _
    rw [written.length]
    unfold size
    omega
  have room : initial.1.heap.length ≤ size := by rw [← storage]; exact Nat.le_succ _
  have roots : (⟨stored.root,[],arena.memory.root,[]⟩ : Registers Bits).All
      (fun index => index.length ≤ stored.heap.length) :=
    ⟨written.bound.root_width,by simp,old.root_width.trans prep.length_le,by simp⟩
  have fit : ReusableAddressedHeap.Fits initial.1 :=
    ⟨written.bound.next_value,le_rfl,written.bound.next_width,written.bound.heap_bound,roots,by simp [initial,prepare]⟩
  have bounded : initial.1.Bounded size size :=
    fit.2.mono (by simpa [initial,prepare,State.records] using storage.le) room
  have startTrie : Trie (eraseState initial.1).heap (eraseState initial.1).registers.c store.tree := by
    obtain ⟨suffix,extension⟩ := prep
    change Trie (eraseHeap initial.1.heap) (value arena.memory.root) store.tree
    rw [extension,PackedBooleanConstructor.eraseHeap_append]
    exact PayloadTrieWriteProgram.trie_extend tree (eraseHeap suffix)
  have sizes (word : Bits) (present : word ∈ expected) : word.length ≤ arena.payloadTotal := by
    obtain ⟨j,inside,rfl⟩ := List.mem_iff_getElem.mp present
    exact occupied _ _ (saved j inside)
  obtain ⟨t,charge,out,time,executed,extended,tape,_,control,_,growth,halt,paid⟩ :=
    read_bit initial.1 bounded rfl rfl fit.1 cursor expected store.tree written.representation startTrie
      canonical counted le_rfl saved sizes
  let ops := charge+(attempt program out).operations+4*events.length+8*(t+1)
  have exactRun : AddressedExecutionReadback.execute program fuel initial.1 = some ⟨out,events,ops⟩ :=
    AddressedExecutionReadback.execute_exact executed halt fuel time
  have observation : execute arena cursor source = some ⟨out,events,ops⟩ := by
    simp only [execute,counted]
    exact exactRun
  have grows := prep.trans extended
  have nextTrie : Trie (eraseHeap out.heap) (value arena.memory.root) store.tree := by
    obtain ⟨suffix,extension⟩ := grows
    rw [extension,PackedBooleanConstructor.eraseHeap_append]
    exact PayloadTrieWriteProgram.trie_extend tree (eraseHeap suffix)
  have ready := ReusableAddressedHeap.run executed fit
  have tracks : (afterExecution arena out).Represents store :=
    ⟨⟨ready.1,ready.2.2.1,old.root_width.trans grows.length_le,ready.2.2.2.1,Nat.zero_le _⟩,
      limit.trans grows.length_le,limitWidth,nextTrie,grows.word extent,occupied⟩
  refine ⟨⟨out,events,ops⟩,observation,rfl,tape,control,tracks,grows,?_,?_⟩
  · change out.heap.length ≤ _
    unfold size at storage
    omega
  · have prepFee : initial.2 ≤ 64*size^3+8 :=
      Nat.add_le_add_right (written.bound.charge.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room 3))) _
    have more : completeBound 88 size size t ≤ completeBound 88 size size fuel := by
      unfold completeBound runBound ImmutableReferenceSimulation.stepBound
      gcongr
    have runFee := paid.trans more
    have outputFee : events.length ≤ expected.length*arena.payloadTotal := events_width expected _ sizes
    change initial.2+ops ≤ 64*size^3+8+completeBound 88 size size fuel+
      4*(expected.length*arena.payloadTotal)+8*(fuel+1)
    dsimp only [ops]
    omega

end DirectedFlowCutGap.AddressedReversePayloadProgram
