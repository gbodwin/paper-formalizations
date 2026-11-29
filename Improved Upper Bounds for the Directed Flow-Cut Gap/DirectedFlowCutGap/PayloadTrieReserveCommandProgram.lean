import DirectedFlowCutGap.PayloadTrieReservation
import DirectedFlowCutGap.PayloadTrieCommandProgram
import DirectedFlowCutGap.PayloadTrieArrayPush

/-! Reserve at the old extent and run a linked command script in the same
physical heap. The script may copy words or store supplied payload entries. -/
namespace DirectedFlowCutGap.PayloadTrieReserveCommandProgram

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadTrie (Store)
open PayloadTrieReadProgram (Trie)
open PayloadTrieCommandProgram (Schedule)
open PayloadTrieCommands (Command)
open PackedBooleanConstructor (boolList_extend eraseHeap_append)

private def reserveLabel (pc : Fin 116) : Fin 244 := ⟨pc.val+5,by omega⟩
private def scriptLabel (pc : Fin 123) : Fin 244 := ⟨pc.val+121,by omega⟩

def program : Program 244 := fun pc =>
  if pc.val = 120 then .ret .r3
  else if _h : 5 ≤ pc.val ∧ pc.val < 121 then
    ReferenceProgramLabels.instruction reserveLabel (CanonicalArithmeticProgram.program ⟨pc.val-5,by omega⟩)
  else if _h : 121 ≤ pc.val then
    ReferenceProgramLabels.instruction scriptLabel (PayloadTrieCommandProgram.program ⟨pc.val-121,by omega⟩)
  else match pc.val with
  | 0 => .call (reserveLabel (CanonicalArithmeticProgram.top false)) 1 .r1
  | 1 => .move .r0 .r2 2
  | 2 => .move .r2 .r1 3
  | 3 => .move .r1 .r3 4
  | 4 => .move .r3 .r2 (scriptLabel 0)
  | _ => .halt

private theorem reserve_slots (pc : Fin 116) (live : CanonicalArithmeticProgram.program pc ≠ .halt) :
    program (reserveLabel pc) =
      ReferenceProgramLabels.instruction reserveLabel (CanonicalArithmeticProgram.program pc) := by
  fin_cases pc <;> first | rfl | exact (live rfl).elim

private theorem script_slots (pc : Fin 123) (_live : PayloadTrieCommandProgram.program pc ≠ .halt) :
    program (scriptLabel pc) =
      ReferenceProgramLabels.instruction scriptLabel (PayloadTrieCommandProgram.program pc) := by
  fin_cases pc <;> rfl

private abbrev state := @ReferenceProgramInvocation.state 244

def stepBudget (s : Store) (commands : List Command) (count : Bits) : ℕ :=
  CanonicalArithmeticProgram.instructions false s.next count+6+
    PayloadTrieCommandProgram.stepBudget commands
      (BinaryPayloadTrie.allocate s count).1.1.next

def cellBudget (s : Store) (commands : List Command) (count : Bits) : ℕ :=
  let next := (BinaryPayloadTrie.allocate s count).1.1.next
  CanonicalArithmeticProgram.rawCells false s.next count+next.length+
    PayloadTrieCommandProgram.cellBudget commands next

def OutputSpec (out : NaturalState 244) : Option Store → Prop
  | none => out.pc = scriptLabel 17
  | some updated => out.pc = scriptLabel 16 ∧ Trie out.heap out.registers.b updated.tree

private theorem finished {out : NaturalState 244} {expected : Option Store}
    (status : OutputSpec out expected) : program out.pc = .halt := by
  cases expected with
  | none =>
    change out.pc = scriptLabel 17 at status
    rw [status]
    simp [program,scriptLabel,PayloadTrieCommandProgram.program,ReferenceProgramLabels.instruction]
  | some updated =>
    change out.pc = scriptLabel 16 ∧ Trie out.heap out.registers.b updated.tree at status
    rw [status.1]
    simp [program,scriptLabel,PayloadTrieCommandProgram.program,ReferenceProgramLabels.instruction]

private theorem reserve_call {heap : NaturalHeap} {base size keys trie : ℕ} {extent count : Bits}
    (initialExtent : BoolList heap base extent) (quantity : BoolList heap size count)
    (stack : List (Frame ℕ 244)) (tape : Bits) :
    ∃ extension limit,
      extension.length = CanonicalArithmeticProgram.rawCells false extent count+
        (addCanonical extent count).1.length ∧
      NaturalRun program (CanonicalArithmeticProgram.instructions false extent count+6)
        (state heap ⟨base,size,keys,trie⟩ stack tape 0) []
        (state (heap++extension) ⟨keys,trie,limit,limit⟩ stack tape (scriptLabel 0)) ∧
      BoolList (heap++extension) limit (addCanonical extent count).1 := by
  let initial : NaturalState 116 := ReferenceProgramInvocation.state heap ⟨base,size,keys,trie⟩ [] tape
    (CanonicalArithmeticProgram.top false)
  obtain ⟨growth,limit,length,ran,stored⟩ :=
    CanonicalArithmeticProgram.canonical_high false initial rfl rfl initialExtent quantity rfl
  have body : NaturalRun CanonicalArithmeticProgram.program (CanonicalArithmeticProgram.instructions false extent count)
      initial []
      (ReferenceProgramInvocation.state (heap++growth) ⟨base,size,keys,limit⟩ [] tape 115) := by
    simpa [CanonicalArithmeticProgram.state,ReferenceProgramInvocation.state,initial] using ran
  have called := ReferenceProgramInvocation.call reserveLabel reserve_slots
    (caller:=0) (continuation:=1) (result:=.r3) (dst:=.r1) rfl rfl stack body
  have reserved : NaturalRun program (CanonicalArithmeticProgram.instructions false extent count+2)
      (state heap ⟨base,size,keys,trie⟩ stack tape 0) []
      (state (heap++growth) ⟨base,limit,keys,trie⟩ stack tape 1) := called
  let placed := state (heap++growth)
  have keysIn : tickNatural program (placed ⟨base,limit,keys,trie⟩ stack tape 1) =
      some ⟨placed ⟨keys,limit,keys,trie⟩ stack tape 2,[],0⟩ := rfl
  have extentHold : tickNatural program (placed ⟨keys,limit,keys,trie⟩ stack tape 2) =
      some ⟨placed ⟨keys,limit,limit,trie⟩ stack tape 3,[],0⟩ := rfl
  have trieIn : tickNatural program (placed ⟨keys,limit,limit,trie⟩ stack tape 3) =
      some ⟨placed ⟨keys,trie,limit,trie⟩ stack tape 4,[],0⟩ := rfl
  have extentIn : tickNatural program (placed ⟨keys,trie,limit,trie⟩ stack tape 4) =
      some ⟨placed ⟨keys,trie,limit,limit⟩ stack tape (scriptLabel 0),[],0⟩ := rfl
  have enter := NaturalRun.step keysIn (.step extentHold (.step trieIn (.step extentIn (.done _))))
  have same := CanonicalArithmeticProgram.result_exact false extent count
  refine ⟨growth,limit,?_,?_,?_⟩
  · simpa using length.trans (congrArg (fun w => CanonicalArithmeticProgram.rawCells false extent count+w.length) same)
  · exact ConcreteExpressionProgram.append_run reserved enter
  · simpa using same ▸ stored

theorem reserve_run_high (s : Store) (commands : List Command) (count : Bits) (initial : NaturalState 244)
    (start : initial.pc = 0) (dense : initial.next = initial.heap.length)
    (oldExtent : BoolList initial.heap initial.registers.a s.next)
    (quantity : BoolList initial.heap initial.registers.b count)
    (keys : Schedule initial.heap initial.registers.c commands)
    (trie : Trie initial.heap initial.registers.d s.tree) :
    let updated := (BinaryPayloadTrie.allocate s count).1.1
    ∃ t fresh out, t ≤ stepBudget s commands count ∧ fresh.length ≤ cellBudget s commands count ∧
      NaturalRun program t initial [] out ∧ out.heap = initial.heap++fresh ∧
      out.next = out.heap.length ∧ out.stack = initial.stack ∧ out.source = initial.source ∧
      OutputSpec out (PayloadTrieCommands.run commands updated) ∧
      BoolList out.heap initial.registers.a s.next ∧ BoolList out.heap out.registers.d updated.next ∧
      Trie out.heap initial.registers.d s.tree := by
  rcases initial with ⟨heap,next,⟨a,b,c,d⟩,stack,pc,tape⟩
  change next = heap.length at dense
  change pc = 0 at start
  subst next pc
  let updated := (BinaryPayloadTrie.allocate s count).1.1
  obtain ⟨extension,limit,extLen,reserved,representation⟩ :=
    reserve_call oldExtent quantity stack tape (keys:=c) (trie:=d)
  let copyInput : NaturalState 123 := ReferenceProgramInvocation.state (heap++extension)
    ⟨c,d,limit,limit⟩ [] tape 0
  obtain ⟨k,cells,out,steps,space,ran,he,ne,frames,src,observed,previous,retainedExtent⟩ :=
    PayloadTrieCommandProgram.run_high updated commands copyInput rfl rfl
      (keys.extend extension) (PayloadTrieWriteProgram.trie_extend trie extension) representation
  let final := ReferenceProgramStack.state stack (ReferenceProgramLabels.state scriptLabel out)
  have copied : NaturalRun program k (state (heap++extension) ⟨c,d,limit,limit⟩ stack tape (scriptLabel 0))
      [] final :=
    ReferenceProgramStack.run program stack
      (ReferenceProgramLabels.run scriptLabel PayloadTrieCommandProgram.program program script_slots ran)
  have full := ConcreteExpressionProgram.append_run reserved copied
  have heapFinal : final.heap = heap++(extension++cells) := by
    change out.heap = (heap++extension)++cells at he
    change out.heap = heap++(extension++cells)
    simpa only [List.append_assoc] using he
  have status : OutputSpec final (PayloadTrieCommands.run commands updated) := by
    cases answer : PayloadTrieCommands.run commands updated with
    | none =>
      rw [answer] at observed
      exact congrArg scriptLabel (show out.pc = 17 from observed)
    | some store =>
      rw [answer] at observed
      exact ⟨congrArg scriptLabel observed.1,observed.2⟩
  have finalExtent : final.registers.d = limit := retainedExtent
  have finalStack : final.stack = stack := by
    simp [final,ReferenceProgramStack.state,ReferenceProgramLabels.state,frames,copyInput,
      ReferenceProgramInvocation.state]
  refine ⟨_,extension++cells,final,?_,?_,full,heapFinal,ne,finalStack,src,status,?_,?_,previous⟩
  · change CanonicalArithmeticProgram.instructions false s.next count+6+k ≤
      CanonicalArithmeticProgram.instructions false s.next count+6+
        PayloadTrieCommandProgram.stepBudget commands updated.next
    exact Nat.add_le_add_left steps _
  · change (extension++cells).length ≤ CanonicalArithmeticProgram.rawCells false s.next count+
      (addCanonical s.next count).1.length+PayloadTrieCommandProgram.cellBudget commands updated.next
    rw [List.length_append,extLen]
    omega
  · rw [heapFinal]
    exact boolList_extend oldExtent _
  · rw [heapFinal,finalExtent,← List.append_assoc]
    exact boolList_extend representation cells

/-- Reservation and the scheduled stores and copies run on one addressed
heap. The old base stays readable and the new extent is in the last register. -/
theorem reserve_run_bit {H B : ℕ} (s : Store) (commands : List Command) (count : Bits) (initial : BitState 244)
    (bounded : initial.Bounded H B) (start : initial.pc = 0)
    (dense : (eraseState initial).next = (eraseState initial).heap.length)
    (oldExtent : BoolList (eraseState initial).heap (eraseState initial).registers.a s.next)
    (quantity : BoolList (eraseState initial).heap (eraseState initial).registers.b count)
    (keys : Schedule (eraseState initial).heap (eraseState initial).registers.c
      commands)
    (trie : Trie (eraseState initial).heap (eraseState initial).registers.d s.tree) :
    let updated := (BinaryPayloadTrie.allocate s count).1.1
    ∃ t charge out physical, t ≤ stepBudget s commands count ∧ physical.length ≤ cellBudget s commands count ∧
      Run program t charge initial [] out ∧ out.heap = initial.heap++physical ∧
      (eraseState out).next = (eraseState out).heap.length ∧
      (eraseState out).stack = (eraseState initial).stack ∧ out.source = initial.source ∧
      OutputSpec (eraseState out) (PayloadTrieCommands.run commands updated) ∧
      BoolList (eraseState out).heap (eraseState initial).registers.a s.next ∧
      BoolList (eraseState out).heap (eraseState out).registers.d updated.next ∧
      Trie (eraseState out).heap (eraseState initial).registers.d s.tree ∧
      (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 244 H B t := by
  obtain ⟨t,extra,final,steps,cells,high,heap,cursor,stack,tape,answer,base,extent,previous⟩ :=
    reserve_run_high s commands count (eraseState initial) start dense oldExtent quantity keys trie
  obtain ⟨charge,out,low,same,_,_,sourceTape⟩ := polynomial_simulation bounded high
  obtain ⟨physical,heapPrefix⟩ := PayloadTrieWriteProgram.run_extends low
  have erasedHeap : eraseHeap out.heap = eraseHeap initial.heap++extra := by
    change (eraseState out).heap = (eraseState initial).heap++extra
    rw [same,heap]
  have erasedExtra : eraseHeap physical = extra := by
    rw [heapPrefix,eraseHeap_append] at erasedHeap
    exact List.append_cancel_left erasedHeap
  have physicalSize : physical.length = extra.length := by
    simpa [eraseHeap] using congrArg List.length erasedExtra
  have halt : program out.pc = .halt := by
    change program (eraseState out).pc = .halt
    rw [same]
    exact finished answer
  have completion : (attempt program out).result = none := by rw [attempt_result,tick,halt]
  refine ⟨t,charge,out,physical,steps,physicalSize ▸ cells,low,heapPrefix,?_,?_,
    sourceTape.trans tape,?_,?_,?_,?_,completion,(terminal_accounting low bounded completion).2⟩
  · rw [same]; exact cursor
  · rw [same]; exact stack
  · rw [same]; exact answer
  · rw [same]; exact base
  · rw [same]; exact extent
  · rw [same]; exact previous


theorem matches_reference {s : Store} {legacy : BinaryPayloadStore.Store}
    {commands : List Command} {count : Bits} {out : NaturalState 244} (same : s.Represents legacy)
    (observed : OutputSpec out (PayloadTrieCommands.run commands (BinaryPayloadTrie.allocate s count).1.1)) :
    match PayloadTrieCommands.referenceRun commands (BinaryPayloadStore.allocate legacy count).1.1 with
    | none => out.pc = scriptLabel 17
    | some next => ∃ updated : Store, updated.Represents next ∧ OutputSpec out (some updated) := by
  have ⟨related,_,_⟩ := BinaryPayloadTrie.allocate_refines same count
  have agreement := PayloadTrieCommands.run_refines related commands
  generalize PayloadTrieCommands.run commands (BinaryPayloadTrie.allocate s count).1.1 =
    actual at agreement observed
  generalize PayloadTrieCommands.referenceRun commands (BinaryPayloadStore.allocate legacy count).1.1 =
    expected at agreement ⊢
  cases agreement with
  | none => exact observed
  | some rep => exact ⟨_,rep,observed⟩

/-- The actual fixed instructions realize the persistent bit-word array push.
The two headers and appended word use direct stores. The current trie loads
the old slots from their original addresses below the fresh range. -/
theorem array_push_bit {H B : ℕ} (s : Store) (legacy : BinaryPayloadStore.Store)
    (source : Bits) (xs : Array Bits) (word : Bits) (initial : BitState 244)
    (same : s.Represents legacy)
    (ready : BinaryPayloadBlockMove.Segment (value source) legacy.slots xs.toList)
    (before : value source+xs.size ≤ value legacy.next)
    (bounded : initial.Bounded H B) (start : initial.pc = 0)
    (dense : (eraseState initial).next = (eraseState initial).heap.length)
    (oldExtent : BoolList (eraseState initial).heap (eraseState initial).registers.a s.next)
    (quantity : BoolList (eraseState initial).heap (eraseState initial).registers.b
      (PayloadTrieArrayPush.amount xs.size))
    (encoded : Schedule (eraseState initial).heap (eraseState initial).registers.c
      (PayloadTrieArrayPush.commands source s.next xs.size word))
    (trie : Trie (eraseState initial).heap (eraseState initial).registers.d s.tree) :
    let commands := PayloadTrieArrayPush.commands source s.next xs.size word
    let count := PayloadTrieArrayPush.amount xs.size
    ∃ t charge out physical updated reference,
      t ≤ stepBudget s commands count ∧ physical.length ≤ cellBudget s commands count ∧
      Run program t charge initial [] out ∧ out.heap = initial.heap++physical ∧
      out.source = initial.source ∧ (eraseState out).stack = (eraseState initial).stack ∧
      OutputSpec (eraseState out) (some updated) ∧ updated.Represents reference ∧
      Trie (eraseState out).heap (eraseState initial).registers.d s.tree ∧
      BoolList (eraseState out).heap (eraseState out).registers.d reference.next ∧
      PayloadTrieArrayPush.Represents reference (value legacy.next) (xs.push word) ∧
      value reference.next = value legacy.next+xs.size+3 ∧
      (∀ address : ℕ, address < value legacy.next ∨ value legacy.next+xs.size+3 ≤ address →
        BinaryPayloadStore.observe address reference.slots = BinaryPayloadStore.observe address legacy.slots) ∧
      CachedHeapCopies.PushExec xs word (xs.push word) (CachedHeapCopies.pushTrace xs word) ∧
      (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 244 H B t := by
  let commands := PayloadTrieArrayPush.commands source s.next xs.size word
  let count := PayloadTrieArrayPush.amount xs.size
  let reserved := (BinaryPayloadStore.allocate legacy count).1
  have next := (BinaryPayloadStore.allocate_value legacy count).2.2
  change reserved.2 = legacy.next at next
  have addressSame : reserved.2 = s.next := next.trans same.1.symm
  obtain ⟨reference,executed,representation,sameExtent,extent,unchanged,push⟩ :=
    PayloadTrieArrayPush.push legacy source xs word ready before
  change PayloadTrieCommands.referenceRun (PayloadTrieArrayPush.commands source reserved.2 xs.size word)
    reserved.1 = some reference at executed
  rw [addressSame] at executed
  change PayloadTrieArrayPush.Represents reference (value reserved.2) (xs.push word) at representation
  rw [next] at representation
  obtain ⟨t,charge,out,fresh,time,cells,run,heap,_,stack,tape,status,_,newExtent,oldTrie,terminal,paid⟩ :=
    reserve_run_bit s commands count initial bounded start dense oldExtent quantity encoded trie
  have result := matches_reference same status
  rw [executed] at result
  obtain ⟨updated,reps,finish⟩ := result
  have writtenExtent : BoolList (eraseState out).heap (eraseState out).registers.d reference.next := by
    have ⟨h,_,_⟩ := BinaryPayloadTrie.allocate_refines same count
    rwa [h.1,← sameExtent] at newExtent
  exact ⟨t,charge,out,fresh,updated,reference,time,cells,run,heap,tape,stack,finish,reps,oldTrie,
    writtenExtent,representation,extent,unchanged,push,terminal,paid⟩

end DirectedFlowCutGap.PayloadTrieReserveCommandProgram
