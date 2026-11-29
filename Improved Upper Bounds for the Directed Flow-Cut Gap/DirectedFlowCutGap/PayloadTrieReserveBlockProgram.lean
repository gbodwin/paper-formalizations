import DirectedFlowCutGap.PayloadTrieReservation
import DirectedFlowCutGap.PayloadTrieBlockProgram

/-! Reserve at the old logical extent and copy into the newly reserved
range. The returned extent and updated trie share the actual heap. -/
namespace DirectedFlowCutGap.PayloadTrieReserveBlockProgram

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadTrie (Store)
open PayloadTrieReadProgram (Trie)
open PayloadTrieBlockProgram (Schedule schedule)
open PackedBooleanConstructor (boolList_extend eraseHeap_append)

private def reserveLabel (pc : Fin 116) : Fin 240 := ⟨pc.val+5,by omega⟩
private def blockLabel (pc : Fin 119) : Fin 240 := ⟨pc.val+121,by omega⟩

def program : Program 240 := fun pc =>
  if pc.val = 120 then .ret .r3
  else if _h : 5 ≤ pc.val ∧ pc.val < 121 then
    ReferenceProgramLabels.instruction reserveLabel (CanonicalArithmeticProgram.program ⟨pc.val-5,by omega⟩)
  else if _h : 121 ≤ pc.val then
    ReferenceProgramLabels.instruction blockLabel (PayloadTrieBlockProgram.program ⟨pc.val-121,by omega⟩)
  else match pc.val with
  | 0 => .call (reserveLabel (CanonicalArithmeticProgram.top false)) 1 .r1
  | 1 => .move .r0 .r2 2
  | 2 => .move .r2 .r1 3
  | 3 => .move .r1 .r3 4
  | 4 => .move .r3 .r2 (blockLabel 0)
  | _ => .halt

private theorem reserve_slots (pc : Fin 116) (live : CanonicalArithmeticProgram.program pc ≠ .halt) :
    program (reserveLabel pc) =
      ReferenceProgramLabels.instruction reserveLabel (CanonicalArithmeticProgram.program pc) := by
  fin_cases pc <;> first | rfl | exact (live rfl).elim

private theorem block_slots (pc : Fin 119) (_live : PayloadTrieBlockProgram.program pc ≠ .halt) :
    program (blockLabel pc) =
      ReferenceProgramLabels.instruction blockLabel (PayloadTrieBlockProgram.program pc) := by
  fin_cases pc <;> rfl

private abbrev state := @ReferenceProgramInvocation.state 240

def stepBudget (s : Store) (source count : Bits) : ℕ :=
  CanonicalArithmeticProgram.instructions false s.next count+6+
    PayloadTrieBlockProgram.stepBudget (schedule source s.next (value count))
      (BinaryPayloadTrie.allocate s count).1.1.next

def cellBudget (s : Store) (source count : Bits) : ℕ :=
  let next := (BinaryPayloadTrie.allocate s count).1.1.next
  CanonicalArithmeticProgram.rawCells false s.next count+next.length+
    PayloadTrieBlockProgram.cellBudget (schedule source s.next (value count)) next

def OutputSpec (out : NaturalState 240) : Option Store → Prop
  | none => out.pc = blockLabel 11
  | some updated => out.pc = blockLabel 10 ∧ Trie out.heap out.registers.b updated.tree

private theorem finished {out : NaturalState 240} {expected : Option Store}
    (status : OutputSpec out expected) : program out.pc = .halt := by
  cases expected with
  | none =>
    change out.pc = blockLabel 11 at status
    rw [status]
    simp [program,blockLabel,PayloadTrieBlockProgram.program,ReferenceProgramLabels.instruction]
  | some updated =>
    change out.pc = blockLabel 10 ∧ Trie out.heap out.registers.b updated.tree at status
    rw [status.1]
    simp [program,blockLabel,PayloadTrieBlockProgram.program,ReferenceProgramLabels.instruction]

private theorem reserve_call {heap : NaturalHeap} {base size keys trie : ℕ} {extent count : Bits}
    (initialExtent : BoolList heap base extent) (quantity : BoolList heap size count)
    (stack : List (Frame ℕ 240)) (tape : Bits) :
    ∃ extension limit,
      extension.length = CanonicalArithmeticProgram.rawCells false extent count+
        (addCanonical extent count).1.length ∧
      NaturalRun program (CanonicalArithmeticProgram.instructions false extent count+6)
        (state heap ⟨base,size,keys,trie⟩ stack tape 0) []
        (state (heap++extension) ⟨keys,trie,limit,limit⟩ stack tape (blockLabel 0)) ∧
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
      some ⟨placed ⟨keys,trie,limit,limit⟩ stack tape (blockLabel 0),[],0⟩ := rfl
  have enter := NaturalRun.step keysIn (.step extentHold (.step trieIn (.step extentIn (.done _))))
  have same := CanonicalArithmeticProgram.result_exact false extent count
  refine ⟨growth,limit,?_,?_,?_⟩
  · simpa using length.trans (congrArg (fun w => CanonicalArithmeticProgram.rawCells false extent count+w.length) same)
  · exact ConcreteExpressionProgram.append_run reserved enter
  · simpa using same ▸ stored

theorem reserve_copy_high (s : Store) (source count : Bits) (initial : NaturalState 240)
    (start : initial.pc = 0) (dense : initial.next = initial.heap.length)
    (oldExtent : BoolList initial.heap initial.registers.a s.next)
    (quantity : BoolList initial.heap initial.registers.b count)
    (keys : Schedule initial.heap initial.registers.c (schedule source s.next (value count)))
    (trie : Trie initial.heap initial.registers.d s.tree) :
    let updated := (BinaryPayloadTrie.allocate s count).1.1
    ∃ t fresh out, t ≤ stepBudget s source count ∧ fresh.length ≤ cellBudget s source count ∧
      NaturalRun program t initial [] out ∧ out.heap = initial.heap++fresh ∧
      out.next = out.heap.length ∧ out.stack = initial.stack ∧ out.source = initial.source ∧
      OutputSpec out (BinaryPayloadTrieBlockMove.run source s.next updated (value count)).1 ∧
      BoolList out.heap initial.registers.a s.next ∧ BoolList out.heap out.registers.d updated.next ∧
      Trie out.heap initial.registers.d s.tree := by
  rcases initial with ⟨heap,next,⟨a,b,c,d⟩,stack,pc,tape⟩
  change next = heap.length at dense
  change pc = 0 at start
  subst next pc
  let updated := (BinaryPayloadTrie.allocate s count).1.1
  let pairs := schedule source s.next (value count)
  obtain ⟨extension,limit,extLen,reserved,representation⟩ :=
    reserve_call oldExtent quantity stack tape (keys:=c) (trie:=d)
  let copyInput : NaturalState 119 := ReferenceProgramInvocation.state (heap++extension)
    ⟨c,d,limit,limit⟩ [] tape 0
  obtain ⟨k,cells,out,steps,space,ran,he,ne,frames,src,observed,previous,retainedExtent⟩ :=
    PayloadTrieBlockProgram.block_high_retains_extent updated pairs copyInput rfl rfl
      (keys.extend extension) (PayloadTrieWriteProgram.trie_extend trie extension) representation
  let final := ReferenceProgramStack.state stack (ReferenceProgramLabels.state blockLabel out)
  have copied : NaturalRun program k (state (heap++extension) ⟨c,d,limit,limit⟩ stack tape (blockLabel 0))
      [] final :=
    ReferenceProgramStack.run program stack
      (ReferenceProgramLabels.run blockLabel PayloadTrieBlockProgram.program program block_slots ran)
  have full := ConcreteExpressionProgram.append_run reserved copied
  have heapFinal : final.heap = heap++(extension++cells) := by
    change out.heap = (heap++extension)++cells at he
    change out.heap = heap++(extension++cells)
    simpa only [List.append_assoc] using he
  have status : OutputSpec final (BinaryPayloadTrieBlockMove.run source s.next updated (value count)).1 := by
    rw [← PayloadTrieBlockProgram.result_schedule]
    change OutputSpec final (PayloadTrieBlockProgram.result pairs updated)
    cases answer : PayloadTrieBlockProgram.result pairs updated with
    | none =>
      rw [answer] at observed
      exact congrArg blockLabel (show out.pc = 11 from observed)
    | some store =>
      rw [answer] at observed
      exact ⟨congrArg blockLabel observed.1,observed.2⟩
  have finalExtent : final.registers.d = limit := retainedExtent
  have finalStack : final.stack = stack := by
    simp [final,ReferenceProgramStack.state,ReferenceProgramLabels.state,frames,copyInput,
      ReferenceProgramInvocation.state]
  refine ⟨_,extension++cells,final,?_,?_,full,heapFinal,ne,finalStack,src,status,?_,?_,previous⟩
  · change CanonicalArithmeticProgram.instructions false s.next count+6+k ≤
      CanonicalArithmeticProgram.instructions false s.next count+6+
        PayloadTrieBlockProgram.stepBudget pairs updated.next
    exact Nat.add_le_add_left steps _
  · change (extension++cells).length ≤ CanonicalArithmeticProgram.rawCells false s.next count+
      (addCanonical s.next count).1.length+PayloadTrieBlockProgram.cellBudget pairs updated.next
    rw [List.length_append,extLen]
    omega
  · rw [heapFinal]
    exact boolList_extend oldExtent _
  · rw [heapFinal,finalExtent,← List.append_assoc]
    exact boolList_extend representation cells

/-- Both logical operations execute in the same addressed interpreter.
The old base is still readable and the new extent is in the last register. -/
theorem reserve_copy_bit {H B : ℕ} (s : Store) (source count : Bits) (initial : BitState 240)
    (bounded : initial.Bounded H B) (start : initial.pc = 0)
    (dense : (eraseState initial).next = (eraseState initial).heap.length)
    (oldExtent : BoolList (eraseState initial).heap (eraseState initial).registers.a s.next)
    (quantity : BoolList (eraseState initial).heap (eraseState initial).registers.b count)
    (keys : Schedule (eraseState initial).heap (eraseState initial).registers.c
      (schedule source s.next (value count)))
    (trie : Trie (eraseState initial).heap (eraseState initial).registers.d s.tree) :
    let updated := (BinaryPayloadTrie.allocate s count).1.1
    ∃ t charge out physical, t ≤ stepBudget s source count ∧ physical.length ≤ cellBudget s source count ∧
      Run program t charge initial [] out ∧ out.heap = initial.heap++physical ∧
      (eraseState out).next = (eraseState out).heap.length ∧
      (eraseState out).stack = (eraseState initial).stack ∧ out.source = initial.source ∧
      OutputSpec (eraseState out) (BinaryPayloadTrieBlockMove.run source s.next updated (value count)).1 ∧
      BoolList (eraseState out).heap (eraseState initial).registers.a s.next ∧
      BoolList (eraseState out).heap (eraseState out).registers.d updated.next ∧
      Trie (eraseState out).heap (eraseState initial).registers.d s.tree ∧
      (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 240 H B t := by
  obtain ⟨t,extra,final,steps,cells,high,heap,cursor,stack,tape,answer,base,extent,previous⟩ :=
    reserve_copy_high s source count (eraseState initial) start dense oldExtent quantity keys trie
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
    {source count : Bits} {out : NaturalState 240} (same : s.Represents legacy)
    (observed : OutputSpec out
      (BinaryPayloadTrieBlockMove.run source s.next (BinaryPayloadTrie.allocate s count).1.1 (value count)).1) :
    let reserved := (BinaryPayloadStore.allocate legacy count).1
    match (BinaryPayloadBlockMove.run source reserved.2 reserved.1 (value count)).1 with
    | none => out.pc = blockLabel 11
    | some next => ∃ updated : Store, updated.Represents next ∧ OutputSpec out (some updated) := by
  have ⟨related,_,_⟩ := BinaryPayloadTrie.allocate_refines same count
  let old := (BinaryPayloadStore.allocate legacy count).1
  let current := (BinaryPayloadTrie.allocate s count).1.1
  have base : old.2 = s.next := (BinaryPayloadStore.allocate_value legacy count).2.2.trans same.1.symm
  change (match (BinaryPayloadBlockMove.run source old.2 old.1 (value count)).1 with
    | none => _
    | some next => _)
  rw [base]
  have equivalent := BinaryPayloadTrieBlockMove.run_refines source s.next (value count) related
  generalize (BinaryPayloadTrieBlockMove.run source s.next current (value count)).1 = got at equivalent observed
  generalize (BinaryPayloadBlockMove.run source s.next old.1 (value count)).1 = expected at equivalent ⊢
  cases equivalent with
  | none => exact observed
  | some rep => exact ⟨_,rep,observed⟩

/-- A block ending before the old first free address is copied into a fresh
range. The allocation itself establishes the destination extent. -/
theorem initialized_success {s : Store} {legacy : BinaryPayloadStore.Store}
    {source count : Bits} {out : NaturalState 240} (same : s.Represents legacy)
    (payload : List Bits) (countFits : value count = payload.length)
    (before : value source+payload.length ≤ value s.next)
    (initialized : BinaryPayloadBlockMove.Segment (value source) legacy.slots payload)
    (observed : OutputSpec out
      (BinaryPayloadTrieBlockMove.run source s.next (BinaryPayloadTrie.allocate s count).1.1 (value count)).1) :
    ∃ updated : Store, OutputSpec out (some updated) ∧
      value updated.next = value s.next+payload.length ∧
      (∀ (i : ℕ) (inside : i < payload.length) (query : Bits), value query = value s.next+i →
        (BinaryPayloadTrie.read updated query).1 = some payload[i]) ∧
      (∀ query : Bits, value query < value s.next ∨ value s.next+payload.length ≤ value query →
        (BinaryPayloadTrie.read updated query).1 = (BinaryPayloadStore.read query legacy.slots).1) := by
  let reserved := (BinaryPayloadStore.allocate legacy count).1
  have ⟨extent,slots,base⟩ := BinaryPayloadStore.allocate_value legacy count
  change value reserved.1.next = value legacy.next+value count at extent
  change reserved.1.slots = legacy.slots at slots
  change reserved.2 = legacy.next at base
  rw [← same.1] at extent base
  have separated : value source+payload.length ≤ value reserved.2 := by rwa [base]
  have fits : value reserved.2+payload.length ≤ value reserved.1.next := by rw [base,extent,countFits]
  have ready : BinaryPayloadBlockMove.Segment (value source) reserved.1.slots payload := by
    rwa [slots]
  obtain ⟨reference,refRun,keepsExtent,written,unchanged⟩ :=
    BinaryPayloadBlockMove.run_preserves source reserved.2 reserved.1 payload separated fits ready
  have result := matches_reference same observed
  change (match (BinaryPayloadBlockMove.run source reserved.2 reserved.1 (value count)).1 with
    | none => out.pc = blockLabel 11
    | some next => ∃ updated : Store, updated.Represents next ∧ OutputSpec out (some updated)) at result
  rw [countFits,refRun] at result
  obtain ⟨updated,related,status⟩ := result
  refine ⟨updated,status,?_,?_,?_⟩
  · rw [related.1,keepsExtent,extent,countFits]
  · intro i inside query eq
    rw [related.2,BinaryPayloadStore.read_value,eq,← base]
    exact written i inside
  · intro query outside
    rw [related.2,BinaryPayloadStore.read_value,BinaryPayloadStore.read_value,← slots]
    apply unchanged
    rwa [base]

end DirectedFlowCutGap.PayloadTrieReserveBlockProgram
