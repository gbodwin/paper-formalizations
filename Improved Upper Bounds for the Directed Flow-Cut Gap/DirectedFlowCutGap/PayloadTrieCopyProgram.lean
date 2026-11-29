import DirectedFlowCutGap.PayloadTrieWriteProgram
import DirectedFlowCutGap.BinaryComparisonProgram
import DirectedFlowCutGap.ReferenceProgramInvocation
import DirectedFlowCutGap.BinaryPayloadTrieBlockMove

/-! A one-word copy joins trie lookup, the binary extent check and persistent
insertion on a single heap. The stored payload entry is shared directly. -/
namespace DirectedFlowCutGap.PayloadTrieCopyProgram

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadTrie (Store)
open PayloadTrieReadProgram (Entry Trie)
open PackedBooleanConstructor (boolList_extend eraseHeap_append)

private def lookupLabel (pc : Fin 12) : Fin 103 := ⟨pc.val+12,by omega⟩
private def compareLabel (pc : Fin 48) : Fin 103 := ⟨pc.val+24,by omega⟩
private def writeLabel (pc : Fin 31) : Fin 103 := ⟨pc.val+72,by omega⟩

def program : Program 103 := fun pc =>
  if pc.val = 23 then .ret .r3
  else if pc.val = 70 then .ret .r3
  else if _h : 12 ≤ pc.val ∧ pc.val < 24 then
    ReferenceProgramLabels.instruction lookupLabel (PayloadTrieReadProgram.program ⟨pc.val-12,by omega⟩)
  else if _h : 24 ≤ pc.val ∧ pc.val < 72 then
    ReferenceProgramLabels.instruction compareLabel (BinaryComparisonProgram.program ⟨pc.val-24,by omega⟩)
  else if _h : 72 ≤ pc.val then
    ReferenceProgramLabels.instruction writeLabel (PayloadTrieWriteProgram.program ⟨pc.val-72,by omega⟩)
  else match pc.val with
  | 0 => .call (lookupLabel 0) 1 .r0
  | 1 => .branch .r0 10 10 10 2
  | 2 => .call 3 5 .r3
  | 3 => .move .r0 .r3 4
  | 4 => .move .r1 .r2 (compareLabel 30)
  | 5 => .branch .r3 11 6 11 11
  | 6 => .move .r3 .r0 7
  | 7 => .move .r0 .r2 8
  | 8 => .move .r2 .r3 9
  | 9 => .call (writeLabel 0) (writeLabel 30) .r3
  | _ => .halt

private theorem lookup_slots (pc : Fin 12) (live : PayloadTrieReadProgram.program pc ≠ .halt) :
    program (lookupLabel pc) =
      ReferenceProgramLabels.instruction lookupLabel (PayloadTrieReadProgram.program pc) := by
  fin_cases pc <;> first | rfl | exact (live rfl).elim

private theorem compare_slots (pc : Fin 48) (live : BinaryComparisonProgram.program pc ≠ .halt) :
    program (compareLabel pc) =
      ReferenceProgramLabels.instruction compareLabel (BinaryComparisonProgram.program pc) := by
  fin_cases pc <;> first | rfl | exact (live rfl).elim

private theorem write_slots (pc : Fin 31) (_live : PayloadTrieWriteProgram.program pc ≠ .halt) :
    program (writeLabel pc) =
      ReferenceProgramLabels.instruction writeLabel (PayloadTrieWriteProgram.program pc) := by
  fin_cases pc <;> rfl

private abbrev state := @ReferenceProgramInvocation.state 103

private theorem join {s u v : NaturalState 103} {t k : ℕ}
    (first : NaturalRun program t s [] u) (second : NaturalRun program k u [] v) :
    NaturalRun program (t+k) s [] v :=
  ConcreteExpressionProgram.append_run first second

private theorem lookup {heap : NaturalHeap} {a b : ℕ} {key : Bits}
    {tree : BinaryPayloadTrie.Tree} (keyRep : BoolList heap a key) (treeRep : Trie heap b tree)
    (c d : ℕ) (stack : List (Frame ℕ 103)) (source : Bits) :
    ∃ t entry, t ≤ PayloadTrieReadProgram.stepBudget key + 2 ∧
      NaturalRun program t (state heap ⟨a,b,c,d⟩ stack source 0)
        [] (state heap ⟨entry,b,c,d⟩ stack source 1) ∧
      Entry heap entry (tree.lookup key) := by
  let start : NaturalState 12 := ReferenceProgramInvocation.state heap ⟨a,b,c,d⟩ [] source 0
  obtain ⟨t,⟨h,n,r,frames,pc,tape⟩,within,ran,heapEq,nextEq,stackEq,sourceEq,pcEq,found⟩ :=
    PayloadTrieReadProgram.read_high start rfl keyRep treeRep
  change h = heap at heapEq
  change n = heap.length at nextEq
  change frames = [] at stackEq
  change tape = source at sourceEq
  change pc = 11 at pcEq
  subst h n frames tape pc
  have localRun : NaturalRun PayloadTrieReadProgram.program t
      (ReferenceProgramInvocation.state heap ⟨a,b,c,d⟩ [] source 0) []
      (ReferenceProgramInvocation.state (heap++[]) r [] source 11) := by
    simpa only [start,ReferenceProgramInvocation.state,List.append_nil] using ran
  have called := ReferenceProgramInvocation.call lookupLabel lookup_slots
    (caller:=0) (continuation:=1) (result:=.r3) (dst:=.r0) rfl rfl stack localRun
  refine ⟨t+2,r.d,by omega,?_,found⟩
  simpa [state,ReferenceProgramInvocation.state,Registers.get,Registers.set] using called

private theorem guard {heap : NaturalHeap} {destRoot limitRoot : ℕ} {destination limit : Bits}
    (destRep : BoolList heap destRoot destination) (limitRep : BoolList heap limitRoot limit)
    (entry trie : ℕ) (stack : List (Frame ℕ 103)) (source : Bits) :
    ∃ extra flag,
      extra.length ≤ destination.length+limit.length+3 ∧
      NaturalRun program (BinaryComparisonProgram.steps limit destination+8)
        (state heap ⟨entry,trie,destRoot,limitRoot⟩ stack source 2) []
        (state (heap++extra) ⟨entry,trie,destRoot,flag⟩ stack source
          (if value destination < value limit then 6 else 11)) := by
  let original : Registers ℕ := ⟨entry,trie,destRoot,limitRoot⟩
  let args : Registers ℕ := ⟨limitRoot,destRoot,destRoot,limitRoot⟩
  let frame : Frame ℕ 103 := ⟨5,.r3,original⟩
  let start : NaturalState 48 := ReferenceProgramInvocation.state heap args [] source 30
  obtain ⟨⟨h,n,r,frames,pc,tape⟩,ran,tag,_,_,_,_,_,empty,tapeEq,pcEq,dense,⟨extra,heapEq,len⟩,_⟩ :=
    BinaryComparisonProgram.compare_high start rfl rfl limitRep destRep rfl
  change h = heap++extra at heapEq
  change n = h.length at dense
  change frames = [] at empty
  change pc = 46 at pcEq
  change tape = source at tapeEq
  subst h n frames pc tape
  have relocated := ReferenceProgramLabels.run compareLabel BinaryComparisonProgram.program program compare_slots ran
  have saved := ReferenceProgramStack.run program (frame::stack) relocated
  have compared : NaturalRun program (BinaryComparisonProgram.steps limit destination+3)
      (state heap args (frame::stack) source (compareLabel 30)) []
      (state (heap++extra) r (frame::stack) source (compareLabel 46)) := saved
  have call : tickNatural program (state heap original stack source 2) =
      some ⟨state heap original (frame::stack) source 3,[],0⟩ := rfl
  have wantLimit : tickNatural program (state heap original (frame::stack) source 3) =
      some ⟨state heap ⟨limitRoot,trie,destRoot,limitRoot⟩ (frame::stack) source 4,[],0⟩ := rfl
  have wantDest : tickNatural program
      (state heap ⟨limitRoot,trie,destRoot,limitRoot⟩ (frame::stack) source 4) =
      some ⟨state heap args (frame::stack) source (compareLabel 30),[],0⟩ := rfl
  have returnFlag : tickNatural program (state (heap++extra) r (frame::stack) source (compareLabel 46)) =
      some ⟨state (heap++extra) ⟨entry,trie,destRoot,r.d⟩ stack source 5,[],0⟩ := rfl
  have test : tickNatural program (state (heap++extra) ⟨entry,trie,destRoot,r.d⟩ stack source 5) =
      some ⟨state (heap++extra) ⟨entry,trie,destRoot,r.d⟩ stack source
        (if value destination < value limit then 6 else 11),[],0⟩ := by
    change (heap++extra)[r.d]? = some (.flag (lessEqual limit destination).1) at tag
    have flag := (lessEqual_spec limit destination).1
    by_cases inside : value destination < value limit
    · have falseFlag : (lessEqual limit destination).1 = false := by
        cases ans : (lessEqual limit destination).1
        · rfl
        · exact (not_le_of_gt inside (flag.mp ans)).elim
      simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,tag,tagBranch,inside,falseFlag]
    · have trueFlag : (lessEqual limit destination).1 = true := flag.mpr (le_of_not_gt inside)
      simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,tag,tagBranch,inside,trueFlag]
  have layout := BinaryComparisonProgram.cells_bound limit destination
  refine ⟨extra,r.d,by omega,?_⟩
  have tail := join compared (.step returnFlag (.step test (.done _)))
  convert NaturalRun.step call (NaturalRun.step wantLimit (NaturalRun.step wantDest tail)) using 1
  rfl

private theorem copied {heap : NaturalHeap} {entry root dest flag : ℕ}
    {key payload : Bits} {tree : BinaryPayloadTrie.Tree}
    (whereTo : BoolList heap dest key) (old : Trie heap root tree)
    (word : Entry heap entry (some payload)) (stack : List (Frame ℕ 103)) (source : Bits) :
    ∃ t extra newRoot, t ≤ 17*key.length+11 ∧ extra.length ≤ 4*key.length+3 ∧
      NaturalRun program t (state heap ⟨entry,root,dest,flag⟩ stack source 6)
        [] (state (heap++extra) ⟨dest,root,entry,newRoot⟩ stack source (writeLabel 30)) ∧
      Trie (heap++extra) newRoot (tree.insert key payload) ∧ Trie (heap++extra) root tree := by
  let regs : Registers ℕ := ⟨dest,root,entry,entry⟩
  let frame : Frame ℕ 31 := ⟨30,.r3,regs⟩
  let start : NaturalState 31 := ReferenceProgramInvocation.state heap regs [frame] source 0
  obtain ⟨t,extra,newRoot,⟨h,n,r,frames,pc,tape⟩,steps,cells,ran,heapEq,nextEq,regEq,stackEq,
      pcEq,tapeEq,updated,previous⟩ :=
    PayloadTrieWriteProgram.write_high start rfl rfl frame [] rfl whereTo old word
  change h = heap++extra at heapEq
  change n = h.length at nextEq
  change r = frame.saved.set frame.destination newRoot at regEq
  change frames = [] at stackEq
  change pc = frame.continuation at pcEq
  change tape = source at tapeEq
  subst h n r frames pc tape
  have relocated := ReferenceProgramLabels.run writeLabel PayloadTrieWriteProgram.program program write_slots ran
  have added := ReferenceProgramStack.run program stack relocated
  have written : NaturalRun program t
      (state heap regs (⟨writeLabel 30,.r3,regs⟩::stack) source (writeLabel 0))
      [] (state (heap++extra) ⟨dest,root,entry,newRoot⟩ stack source (writeLabel 30)) := added
  have saveEntry : tickNatural program (state heap ⟨entry,root,dest,flag⟩ stack source 6) =
      some ⟨state heap ⟨entry,root,dest,entry⟩ stack source 7,[],0⟩ := rfl
  have moveDest : tickNatural program (state heap ⟨entry,root,dest,entry⟩ stack source 7) =
      some ⟨state heap ⟨dest,root,dest,entry⟩ stack source 8,[],0⟩ := rfl
  have moveEntry : tickNatural program (state heap ⟨dest,root,dest,entry⟩ stack source 8) =
      some ⟨state heap regs stack source 9,[],0⟩ := rfl
  have callWrite : tickNatural program (state heap regs stack source 9) =
      some ⟨state heap regs (⟨writeLabel 30,.r3,regs⟩::stack) source (writeLabel 0),[],0⟩ := rfl
  refine ⟨t+4,extra,newRoot,by omega,cells,?_,updated,previous⟩
  simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.nil_append] using
    NaturalRun.step saveEntry (NaturalRun.step moveDest (NaturalRun.step moveEntry
      (NaturalRun.step callWrite written)))

/-- Lookup failure takes priority over a destination outside the reserved
range. A successful return supplies the updated root in the last register. -/
def ExitSpec (s : Store) (sourceAddress destinationAddress : Bits) (out : NaturalState 103) : Prop :=
  match (BinaryPayloadTrie.read s sourceAddress).1 with
  | none => out.pc = 10
  | some word =>
    if value destinationAddress < value s.next then
      out.pc = writeLabel 30 ∧
        Trie out.heap out.registers.d (s.tree.insert (trim destinationAddress).1 word)
    else out.pc = 11

def stepBudget (sourceAddress destinationAddress limit : Bits) : ℕ :=
  7*sourceAddress.length + 33*destinationAddress.length + 16*limit.length + 41

def cellBudget (destinationAddress limit : Bits) : ℕ := 5*destinationAddress.length + limit.length + 6

def MatchesResult (out : NaturalState 103) : Option Store → Prop
  | none => out.pc = 10 ∨ out.pc = 11
  | some s => out.pc = writeLabel 30 ∧ Trie out.heap out.registers.d s.tree

/-- The halt labels and returned reference refine exactly one step of the
typed sequential block move. -/
theorem matches_typed {s : Store} {sourceAddress destinationAddress : Bits} {out : NaturalState 103}
    (answer : ExitSpec s sourceAddress destinationAddress out) :
    MatchesResult out (BinaryPayloadTrieBlockMove.run sourceAddress destinationAddress s 1).1 := by
  unfold ExitSpec at answer
  rw [BinaryPayloadTrieBlockMove.run]
  dsimp only
  cases fetched : (BinaryPayloadTrie.read s sourceAddress).1 with
  | none =>
    rw [fetched] at answer
    exact Or.inl answer
  | some word =>
    rw [fetched] at answer
    dsimp only
    rw [BinaryPayloadTrie.write_value]
    by_cases inside : value destinationAddress < value s.next
    · simpa [inside,BinaryPayloadTrieBlockMove.run,MatchesResult] using answer
    · simp only [ite_eq_right inside] at answer ⊢
      exact Or.inr answer

theorem matches_reference {s : Store} {reference : BinaryPayloadStore.Store}
    {sourceAddress destinationAddress : Bits} {out : NaturalState 103}
    (same : s.Represents reference) (answer : ExitSpec s sourceAddress destinationAddress out) :
    match (BinaryPayloadBlockMove.run sourceAddress destinationAddress reference 1).1 with
    | none => out.pc = 10 ∨ out.pc = 11
    | some next => ∃ updated : Store, updated.Represents next ∧ MatchesResult out (some updated) := by
  have checked := matches_typed answer
  have equivalent := BinaryPayloadTrieBlockMove.run_refines sourceAddress destinationAddress 1 same
  generalize (BinaryPayloadTrieBlockMove.run sourceAddress destinationAddress s 1).1 =
    current at equivalent checked
  generalize (BinaryPayloadBlockMove.run sourceAddress destinationAddress reference 1).1 =
    prior at equivalent ⊢
  cases equivalent with
  | none => exact checked
  | some rep => exact ⟨_,rep,checked⟩

private theorem finished {s : Store} {sourceAddress destinationAddress : Bits} {out : NaturalState 103}
    (answer : ExitSpec s sourceAddress destinationAddress out) : program out.pc = .halt := by
  unfold ExitSpec at answer
  split at answer
  · rw [answer]
    rfl
  · split at answer
    · rw [answer.1]
      rfl
    · rw [answer]
      rfl

def WriteExit (s : Store) (address payload : Bits) (out : NaturalState 103) : Prop :=
  if value address < value s.next then
    out.pc = writeLabel 30 ∧ Trie out.heap out.registers.d (s.tree.insert (trim address).1 payload)
  else out.pc = 11

def writeStepBudget (address limit : Bits) : ℕ :=
  33*address.length+16*limit.length+36

theorem direct_write_high (s : Store) (address payload : Bits) (initial : NaturalState 103)
    (entry : initial.pc = 1) (dense : initial.next = initial.heap.length)
    (stored : Entry initial.heap initial.registers.a (some payload))
    (trie : Trie initial.heap initial.registers.b s.tree)
    (destination : BoolList initial.heap initial.registers.c (trim address).1)
    (limit : BoolList initial.heap initial.registers.d s.next) :
    ∃ t extra out, t ≤ writeStepBudget address s.next ∧ extra.length ≤ cellBudget address s.next ∧
      NaturalRun program t initial [] out ∧ out.heap = initial.heap++extra ∧
      out.next = out.heap.length ∧ out.stack = initial.stack ∧ out.source = initial.source ∧
      WriteExit s address payload out ∧ Trie out.heap initial.registers.b s.tree := by
  rcases initial with ⟨heap,next,⟨a,b,c,d⟩,stack,pc,source⟩
  change pc = 1 at entry
  change next = heap.length at dense
  subst pc next
  have branch : tickNatural program (state heap ⟨a,b,c,d⟩ stack source 1) =
      some ⟨state heap ⟨a,b,c,d⟩ stack source 2,[],0⟩ := by
    cases stored with
    | word node bits =>
      simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,node,tagBranch]
  obtain ⟨scratch,flag,checkSpace,checkRun⟩ := guard destination limit a b stack source
  have checkTime := BinaryComparisonProgram.steps_bound s.next (trim address).1
  have destinationWidth := (trim_spec address).2.2.1
  have destinationValue := (trim_spec address).2.1
  simp only [destinationValue] at checkRun
  have checked := join (.step branch (.done _)) checkRun
  have old := PayloadTrieWriteProgram.trie_extend trie scratch
  by_cases inside : value address < value s.next
  · simp only [ite_eq_left inside] at checked
    obtain ⟨k,added,root,writeTime,writeSpace,writeRun,updated,previous⟩ :=
      copied (boolList_extend destination scratch) old
        (PayloadTrieWriteProgram.entry_extend stored scratch) stack source
    refine ⟨_,scratch++added,_,?_,?_,join checked writeRun,
      by simp [state,ReferenceProgramInvocation.state,List.append_assoc],rfl,rfl,rfl,?_,previous⟩
    · unfold writeStepBudget
      omega
    · simp only [cellBudget,List.length_append]
      omega
    · simpa [WriteExit,inside,state,ReferenceProgramInvocation.state] using updated
  · simp only [ite_eq_right inside] at checked
    refine ⟨_,scratch,_,?_,?_,checked,rfl,rfl,rfl,rfl,?_,old⟩
    · unfold writeStepBudget
      omega
    · unfold cellBudget
      omega
    · simp [WriteExit,inside,state,ReferenceProgramInvocation.state]

private theorem write_halts {s : Store} {address payload : Bits} {out : NaturalState 103}
    (status : WriteExit s address payload out) : program out.pc = .halt := by
  unfold WriteExit at status
  split at status
  · rw [status.1]
    rfl
  · rw [status]
    rfl

theorem direct_write_result {s : Store} {address payload : Bits} {out : NaturalState 103}
    (status : WriteExit s address payload out) :
    match (BinaryPayloadTrie.write s address payload).1 with
    | none => out.pc = 11
    | some updated => MatchesResult out (some updated) := by
  rw [BinaryPayloadTrie.write_value]
  unfold WriteExit at status
  split at status
  · rename_i accepted
    simpa only [ite_eq_left accepted,MatchesResult] using status
  · rename_i rejected
    simpa only [ite_eq_right rejected] using status

theorem direct_write_reference {s : Store} {legacy : BinaryPayloadStore.Store}
    {address payload : Bits} {out : NaturalState 103}
    (same : s.Represents legacy) (status : WriteExit s address payload out) :
    match (BinaryPayloadStore.write legacy address payload).1 with
    | none => out.pc = 11
    | some next => ∃ updated : Store, updated.Represents next ∧ MatchesResult out (some updated) := by
  have checked := direct_write_result status
  have equivalent := BinaryPayloadTrie.write_refines same address payload
  generalize (BinaryPayloadTrie.write s address payload).1 = current at equivalent checked
  generalize (BinaryPayloadStore.write legacy address payload).1 = previous at equivalent ⊢
  cases equivalent with
  | none => exact checked
  | some rep => exact ⟨_,rep,checked⟩

/-- Use the already represented payload pointer and current trie on one
heap, including the actual destination comparison and terminal attempt. -/
theorem direct_write_bit {H B : ℕ} (s : Store) (address payload : Bits) (initial : BitState 103)
    (bounded : initial.Bounded H B) (entry : initial.pc = 1)
    (dense : (eraseState initial).next = (eraseState initial).heap.length)
    (stored : Entry (eraseState initial).heap (eraseState initial).registers.a (some payload))
    (trie : Trie (eraseState initial).heap (eraseState initial).registers.b s.tree)
    (destination : BoolList (eraseState initial).heap (eraseState initial).registers.c (trim address).1)
    (limit : BoolList (eraseState initial).heap (eraseState initial).registers.d s.next) :
    ∃ t charge out physical, t ≤ writeStepBudget address s.next ∧ physical.length ≤ cellBudget address s.next ∧
      Run program t charge initial [] out ∧ out.heap = initial.heap++physical ∧
      (eraseState out).next = (eraseState out).heap.length ∧
      (eraseState out).stack = (eraseState initial).stack ∧ out.source = initial.source ∧
      WriteExit s address payload (eraseState out) ∧
      Trie (eraseState out).heap (eraseState initial).registers.b s.tree ∧
      (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 103 H B t := by
  obtain ⟨t,extra,final,steps,cells,ran,heap,cursor,stack,source,observed,previous⟩ :=
    direct_write_high s address payload (eraseState initial) entry dense stored trie destination limit
  obtain ⟨charge,out,low,same,_,_,tape⟩ := polynomial_simulation bounded ran
  obtain ⟨physical,heapPrefix⟩ := PayloadTrieWriteProgram.run_extends low
  have erasedHeap : eraseHeap out.heap = eraseHeap initial.heap++extra := by
    change (eraseState out).heap = (eraseState initial).heap++extra
    rw [same,heap]
  have extraErasure : eraseHeap physical = extra := by
    rw [heapPrefix,eraseHeap_append] at erasedHeap
    exact List.append_cancel_left erasedHeap
  have size : physical.length = extra.length := by
    simpa [eraseHeap] using congrArg List.length extraErasure
  have halt : program out.pc = .halt := by
    change program (eraseState out).pc = .halt
    rw [same]
    exact write_halts observed
  have terminal : (attempt program out).result = none := by rw [attempt_result,tick,halt]
  refine ⟨t,charge,out,physical,steps,size ▸ cells,low,heapPrefix,?_,?_,tape.trans source,?_,?_,
    terminal,(terminal_accounting low bounded terminal).2⟩
  · rw [same]; exact cursor
  · rw [same]; exact stack
  · rw [same]; exact observed
  · rw [same]; exact previous

theorem copy_high (s : Store) (sourceAddress destinationAddress : Bits) (initial : NaturalState 103)
    (pc0 : initial.pc = 0) (dense : initial.next = initial.heap.length)
    (src : BoolList initial.heap initial.registers.a (trim sourceAddress).1)
    (trie : Trie initial.heap initial.registers.b s.tree)
    (dest : BoolList initial.heap initial.registers.c (trim destinationAddress).1)
    (limit : BoolList initial.heap initial.registers.d s.next) :
    ∃ t extra out, t ≤ stepBudget sourceAddress destinationAddress s.next ∧ extra.length ≤ cellBudget destinationAddress s.next ∧
      NaturalRun program t initial [] out ∧ out.heap = initial.heap++extra ∧
      out.next = out.heap.length ∧ out.stack = initial.stack ∧ out.source = initial.source ∧
      ExitSpec s sourceAddress destinationAddress out ∧ Trie out.heap initial.registers.b s.tree := by
  rcases initial with ⟨heap,next,⟨a,b,c,d⟩,stack,pc,source⟩
  change pc = 0 at pc0
  change next = heap.length at dense
  subst pc next
  obtain ⟨n,entry,readTime,readRun,found⟩ := lookup src trie c d stack source
  have srcWidth := (trim_spec sourceAddress).2.2.1
  have destWidth := (trim_spec destinationAddress).2.2.1
  simp only [PayloadTrieReadProgram.stepBudget] at readTime
  cases answer : s.tree.lookup (trim sourceAddress).1 with
  | none =>
    have noWord : heap[entry]? = some .nil := by
      rw [answer] at found
      cases found with | empty h => exact h
    have stop : tickNatural program (state heap ⟨entry,b,c,d⟩ stack source 1) =
        some ⟨state heap ⟨entry,b,c,d⟩ stack source 10,[],0⟩ := by
      simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,noWord,tagBranch]
    refine ⟨n+1,[],_,?_,by simp [cellBudget],
      join readRun (.step stop (.done _)),by simp [state,ReferenceProgramInvocation.state],
      rfl,rfl,rfl,?_,trie⟩
    · unfold stepBudget
      omega
    · simp [ExitSpec,BinaryPayloadTrie.read_key,answer,state,ReferenceProgramInvocation.state]
  | some word =>
    have stored : Entry heap entry (some word) := answer ▸ found
    let entryState := state heap ⟨entry,b,c,d⟩ stack source 1
    obtain ⟨k,extra,out,writeTime,writeSpace,run,heapEq,cursor,frames,tape,status,previous⟩ :=
      direct_write_high s destinationAddress word entryState rfl rfl stored trie dest limit
    refine ⟨n+k,extra,out,?_,writeSpace,join readRun run,heapEq,cursor,frames,tape,?_,previous⟩
    · unfold stepBudget writeStepBudget at *
      omega
    · simpa [WriteExit,ExitSpec,BinaryPayloadTrie.read_key,answer] using status

/-- Runs directly on a shared physical heap with represented normalized keys.
The existing payload entry is reused, and the costs count reached addressed
instructions and the terminal attempt. -/
theorem copy_bit {H B : ℕ} (s : Store) (sourceAddress destinationAddress : Bits) (initial : BitState 103)
    (bounded : initial.Bounded H B) (pc0 : initial.pc = 0)
    (dense : (eraseState initial).next = (eraseState initial).heap.length)
    (src : BoolList (eraseState initial).heap (eraseState initial).registers.a (trim sourceAddress).1)
    (trie : Trie (eraseState initial).heap (eraseState initial).registers.b s.tree)
    (dest : BoolList (eraseState initial).heap (eraseState initial).registers.c (trim destinationAddress).1)
    (limit : BoolList (eraseState initial).heap (eraseState initial).registers.d s.next) :
    ∃ t charge out physical, t ≤ stepBudget sourceAddress destinationAddress s.next ∧ physical.length ≤ cellBudget destinationAddress s.next ∧
      Run program t charge initial [] out ∧ out.heap = initial.heap++physical ∧
      (eraseState out).next = (eraseState out).heap.length ∧
      (eraseState out).stack = (eraseState initial).stack ∧ out.source = initial.source ∧
      ExitSpec s sourceAddress destinationAddress (eraseState out) ∧
      Trie (eraseState out).heap (eraseState initial).registers.b s.tree ∧
      (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 103 H B t := by
  obtain ⟨t,extra,final,steps,cells,ran,heap,next,stack,source,observed,previous⟩ :=
    copy_high s sourceAddress destinationAddress (eraseState initial) pc0 dense src trie dest limit
  obtain ⟨charge,out,low,same,_,_,tape⟩ := polynomial_simulation bounded ran
  obtain ⟨physical,heapPrefix⟩ := PayloadTrieWriteProgram.run_extends low
  have erasedHeap : eraseHeap out.heap = eraseHeap initial.heap++extra := by
    change (eraseState out).heap = (eraseState initial).heap++extra
    rw [same,heap]
  have extraErasure : eraseHeap physical = extra := by
    rw [heapPrefix,eraseHeap_append] at erasedHeap
    exact List.append_cancel_left erasedHeap
  have size : physical.length = extra.length := by
    simpa [eraseHeap] using congrArg List.length extraErasure
  have halt : program out.pc = .halt := by
    change program (eraseState out).pc = .halt
    rw [same]
    exact finished observed
  have terminal : (attempt program out).result = none := by rw [attempt_result,tick,halt]
  refine ⟨t,charge,out,physical,steps,size ▸ cells,low,heapPrefix,?_,?_,tape.trans source,?_,?_,
    terminal,(terminal_accounting low bounded terminal).2⟩
  · rw [same]; exact next
  · rw [same]; exact stack
  · rw [same]; exact observed
  · rw [same]; exact previous

end DirectedFlowCutGap.PayloadTrieCopyProgram
