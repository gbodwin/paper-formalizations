import DirectedFlowCutGap.PayloadTrieCommands

/-! A linked action script runs stores and copies on one physical heap.
Only the argument record decides which fixed operation to call. -/
namespace DirectedFlowCutGap.PayloadTrieCommandProgram

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadTrie (Store)
open PayloadTrieReadProgram (Entry Trie)
open PayloadTrieCommands (Command)
open PackedBooleanConstructor (lookup_extend boolList_extend eraseHeap_append)

private def wordLabel (pc : Fin 103) : Fin 123 := ⟨pc.val+20,by omega⟩

def program : Program 123 := fun pc =>
  if pc.val = 30 ∨ pc.val = 31 then .make .r3 .nil 11
  else if pc.val = 122 then .make .r3 (.pair .r3 .r3) 11
  else if _h : 20 ≤ pc.val then
    ReferenceProgramLabels.instruction wordLabel (PayloadTrieCopyProgram.program ⟨pc.val-20,by omega⟩)
  else match pc.val with
  | 0 => .branch .r0 16 17 17 1
  | 1 => .field .r2 .r0 false 2
  | 2 => .field .r0 .r0 true 3
  | 3 => .call 4 13 .r1
  | 4 => .field .r0 .r2 false 5
  | 5 => .field .r2 .r2 true 6
  | 6 => .branch .r0 17 7 9 17
  | 7 => .field .r0 .r2 false 8
  | 8 => .field .r2 .r2 true (wordLabel 0)
  | 9 => .field .r0 .r2 false 10
  | 10 => .field .r2 .r2 true (wordLabel 1)
  | 11 => .ret .r3
  | 13 => .branch .r1 17 17 17 14
  | 14 => .field .r1 .r1 false 0
  | _ => .halt

private theorem word_slots (pc : Fin 103) (live : PayloadTrieCopyProgram.program pc ≠ .halt) :
    program (wordLabel pc) =
      ReferenceProgramLabels.instruction wordLabel (PayloadTrieCopyProgram.program pc) := by
  fin_cases pc <;> first | rfl | exact (live rfl).elim

private abbrev state := @ReferenceProgramInvocation.state 123

inductive Arguments (heap : NaturalHeap) : ℕ → ℕ → ℕ → Command → Prop where
  | copy {tag src dst : ℕ} {source address : Bits} :
    heap[tag]? = some (.flag false) → BoolList heap src (trim source).1 →
    BoolList heap dst (trim address).1 → Arguments heap tag src dst (.copy source address)
  | write {tag entry dst : ℕ} {address payload : Bits} :
    heap[tag]? = some (.flag true) → Entry heap entry (some payload) →
    BoolList heap dst (trim address).1 → Arguments heap tag entry dst (.write address payload)

inductive Schedule (heap : NaturalHeap) : ℕ → List Command → Prop where
  | nil {root : ℕ} : heap[root]? = some .nil → Schedule heap root []
  | cons {root desc tag args src dst tail : ℕ} {command : Command} {more : List Command} :
    heap[root]? = some (.pair desc tail) → heap[desc]? = some (.pair tag args) →
    heap[args]? = some (.pair src dst) → Arguments heap tag src dst command →
    Schedule heap tail more → Schedule heap root (command::more)

private theorem Arguments.extend {heap : NaturalHeap} {tag src dst : ℕ} {command : Command}
    (args : Arguments heap tag src dst command) (extra : NaturalHeap) :
    Arguments (heap++extra) tag src dst command := by
  cases args with
  | copy label source address =>
    exact .copy (lookup_extend label extra) (boolList_extend source extra) (boolList_extend address extra)
  | write label entry address =>
    exact .write (lookup_extend label extra) (PayloadTrieWriteProgram.entry_extend entry extra)
      (boolList_extend address extra)

theorem Schedule.extend {heap : NaturalHeap} {root : ℕ} {commands : List Command}
    (input : Schedule heap root commands) (extra : NaturalHeap) :
    Schedule (heap++extra) root commands := by
  induction input with
  | nil last => exact .nil (lookup_extend last extra)
  | cons top desc args command _ tail =>
    exact .cons (lookup_extend top extra) (lookup_extend desc extra) (lookup_extend args extra)
      (command.extend extra) tail

def stepBudget (commands : List Command) (limit : Bits) : ℕ :=
  (commands.map fun command => command.steps limit+13).sum+1

def cellBudget (commands : List Command) (limit : Bits) : ℕ :=
  (commands.map fun command => PayloadTrieCopyProgram.cellBudget command.destination limit+1).sum

private theorem join {s u v : NaturalState 123} {t k : ℕ}
    (first : NaturalRun program t s [] u) (second : NaturalRun program k u [] v) :
    NaturalRun program (t+k) s [] v :=
  ConcreteExpressionProgram.append_run first second

private def entryLabel : Command → Fin 103
  | .copy .. => 0
  | .write .. => 1

private theorem perform (s : Store) {heap : NaturalHeap} {tag src dst root extent : ℕ}
    {command : Command} (args : Arguments heap tag src dst command)
    (trie : Trie heap root s.tree) (limit : BoolList heap extent s.next) (tape : Bits) :
    let input : NaturalState 103 := ReferenceProgramInvocation.state heap ⟨src,root,dst,extent⟩ []
      tape (entryLabel command)
    ∃ t extra out, t ≤ command.steps s.next ∧
      extra.length ≤ PayloadTrieCopyProgram.cellBudget command.destination s.next ∧
      NaturalRun PayloadTrieCopyProgram.program t input [] out ∧ out.heap = heap++extra ∧
      out.next = out.heap.length ∧ out.stack = [] ∧ out.source = tape ∧
      PayloadTrieCopyProgram.MatchesResult out (PayloadTrieCommands.step s command) ∧
      Trie out.heap root s.tree := by
  cases args with
  | @copy source address marker sourceKey addressKey =>
    obtain ⟨t,extra,out,steps,cells,ran,heapEq,cursor,frames,srcEq,status,old⟩ :=
      PayloadTrieCopyProgram.copy_high s source address
        (ReferenceProgramInvocation.state heap ⟨src,root,dst,extent⟩ [] tape 0) rfl rfl sourceKey trie addressKey limit
    exact ⟨t,extra,out,steps,cells,ran,heapEq,cursor,frames,srcEq,PayloadTrieCopyProgram.matches_typed status,old⟩
  | @write address payload marker payloadEntry addressKey =>
    obtain ⟨t,extra,out,steps,cells,ran,heapEq,cursor,frames,srcEq,status,old⟩ :=
      PayloadTrieCopyProgram.direct_write_high s address payload
        (ReferenceProgramInvocation.state heap ⟨src,root,dst,extent⟩ [] tape 1) rfl rfl payloadEntry trie addressKey limit
    have checked := PayloadTrieCopyProgram.direct_write_result status
    change (match (BinaryPayloadTrie.write s address payload).1 with
      | none => out.pc = 11
      | some p => PayloadTrieCopyProgram.MatchesResult out (some p)) at checked
    have answer : PayloadTrieCopyProgram.MatchesResult out (PayloadTrieCommands.step s (.write address payload)) := by
      rw [PayloadTrieCommands.step]
      generalize (BinaryPayloadTrie.write s address payload).1 = updated at checked ⊢
      cases updated with
      | none => exact Or.inr checked
      | some _ => exact checked
    exact ⟨t,extra,out,steps,cells,ran,heapEq,cursor,frames,srcEq,answer,old⟩

private theorem return_missing (heap : NaturalHeap) (r : Registers ℕ) (pc : Fin 103)
    (failed : pc = 10 ∨ pc = 11) (tail root node extent : ℕ)
    (stack : List (Frame ℕ 123)) (source : Bits) :
    let saved : Registers ℕ := ⟨tail,root,node,extent⟩
    let frame : Frame ℕ 123 := ⟨13,.r1,saved⟩
    NaturalRun program 3 (state heap r (frame::stack) source (wordLabel pc)) []
      (state (heap++[.nil]) ⟨tail,heap.length,node,extent⟩ stack source 17) := by
  let saved : Registers ℕ := ⟨tail,root,node,extent⟩
  let frame : Frame ℕ 123 := ⟨13,.r1,saved⟩
  let tagged := heap++[.nil]
  have mark : tickNatural program (state heap r (frame::stack) source (wordLabel pc)) =
      some ⟨state tagged (r.set .r3 heap.length) (frame::stack) source 11,[],0⟩ := by
    rcases failed with rfl | rfl <;>
      simp [tickNatural,program,state,ReferenceProgramInvocation.state,wordLabel,allocateNatural,Recipe.cell,tagged]
  have leave : tickNatural program (state tagged (r.set .r3 heap.length) (frame::stack) source 11) =
      some ⟨state tagged ⟨tail,heap.length,node,extent⟩ stack source 13,[],0⟩ := rfl
  have endBlock : tickNatural program (state tagged ⟨tail,heap.length,node,extent⟩ stack source 13) =
      some ⟨state tagged ⟨tail,heap.length,node,extent⟩ stack source 17,[],0⟩ := by
    simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,tagged,tagBranch]
  exact .step mark (.step leave (.step endBlock (.done _)))

private theorem return_next (heap : NaturalHeap) (r : Registers ℕ) (tail root node extent : ℕ)
    (stack : List (Frame ℕ 123)) (source : Bits) :
    let saved : Registers ℕ := ⟨tail,root,node,extent⟩
    let frame : Frame ℕ 123 := ⟨13,.r1,saved⟩
    NaturalRun program 4 (state heap r (frame::stack) source (wordLabel 102)) []
      (state (heap++[.pair r.d r.d]) ⟨tail,r.d,node,extent⟩ stack source 0) := by
  let saved : Registers ℕ := ⟨tail,root,node,extent⟩
  let frame : Frame ℕ 123 := ⟨13,.r1,saved⟩
  let tagged := heap++[.pair r.d r.d]
  have mark : tickNatural program (state heap r (frame::stack) source (wordLabel 102)) =
      some ⟨state tagged (r.set .r3 heap.length) (frame::stack) source 11,[],0⟩ := by
    simp [tickNatural,program,state,ReferenceProgramInvocation.state,wordLabel,allocateNatural,
      Recipe.cell,Registers.get,tagged]
  have leave : tickNatural program (state tagged (r.set .r3 heap.length) (frame::stack) source 11) =
      some ⟨state tagged ⟨tail,heap.length,node,extent⟩ stack source 13,[],0⟩ := rfl
  have good : tickNatural program (state tagged ⟨tail,heap.length,node,extent⟩ stack source 13) =
      some ⟨state tagged ⟨tail,heap.length,node,extent⟩ stack source 14,[],0⟩ := by
    simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,tagged,tagBranch]
  have read : tickNatural program (state tagged ⟨tail,heap.length,node,extent⟩ stack source 14) =
      some ⟨state tagged ⟨tail,r.d,node,extent⟩ stack source 0,[],0⟩ := by
    simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,Registers.set,tagged]
  exact .step mark (.step leave (.step good (.step read (.done _))))

private def argumentStart : Command → Fin 123
  | .copy .. => 7
  | .write .. => 9

private def argumentTail : Command → Fin 123
  | .copy .. => 8
  | .write .. => 10

private theorem transfer (s : Store) (command : Command) {heap : NaturalHeap}
    {head root work extent desc tail tag args src dst : ℕ}
    (link : heap[head]? = some (.pair desc tail))
    (descriptor : heap[desc]? = some (.pair tag args))
    (operands : heap[args]? = some (.pair src dst))
    (typed : Arguments heap tag src dst command)
    (trie : Trie heap root s.tree) (limit : BoolList heap extent s.next)
    (stack : List (Frame ℕ 123)) (tape : Bits) :
    ∃ k extra output stop, k ≤ command.steps s.next+13 ∧
      extra.length ≤ PayloadTrieCopyProgram.cellBudget command.destination s.next+1 ∧
      NaturalRun program k (state heap ⟨head,root,work,extent⟩ stack tape 0) []
        (state (heap++extra) ⟨tail,output,desc,extent⟩ stack tape stop) ∧
      Trie (heap++extra) root s.tree ∧
      (match PayloadTrieCommands.step s command with
      | none => stop = 17
      | some updated => stop = 0 ∧ Trie (heap++extra) output updated.tree) := by
  let saved : Registers ℕ := ⟨tail,root,desc,extent⟩
  let frame : Frame ℕ 123 := ⟨13,.r1,saved⟩
  let params : Registers ℕ := ⟨src,root,dst,extent⟩
  obtain ⟨t,ext,⟨h,n,r,fs,pc,source⟩,steps,space,ran,heapEq,dense,frames,tapeEq,matched,old⟩ :=
    perform s typed trie limit tape
  change h = heap++ext at heapEq
  change n = h.length at dense
  change fs = [] at frames
  change source = tape at tapeEq
  subst h n fs source
  have relocated := ReferenceProgramLabels.run wordLabel PayloadTrieCopyProgram.program program word_slots ran
  have executed : NaturalRun program t (state heap params (frame::stack) tape (wordLabel (entryLabel command)))
      [] (state (heap++ext) r (frame::stack) tape (wordLabel pc)) :=
    ReferenceProgramStack.run program (frame::stack) relocated
  let begin := state heap ⟨head,root,work,extent⟩ stack tape
  have reaches : tickNatural program (begin 0) = some ⟨begin 1,[],0⟩ := by
    simp [tickNatural,program,begin,state,ReferenceProgramInvocation.state,Registers.get,link,tagBranch]
  have pick : tickNatural program (begin 1) =
      some ⟨state heap ⟨head,root,desc,extent⟩ stack tape 2,[],0⟩ := by
    simp [tickNatural,program,begin,state,ReferenceProgramInvocation.state,Registers.get,Registers.set,link]
  have advance : tickNatural program (state heap ⟨head,root,desc,extent⟩ stack tape 2) =
      some ⟨state heap saved stack tape 3,[],0⟩ := by
    simp [tickNatural,program,saved,state,ReferenceProgramInvocation.state,Registers.get,Registers.set,link]
  have call : tickNatural program (state heap saved stack tape 3) =
      some ⟨state heap saved (frame::stack) tape 4,[],0⟩ := rfl
  have pickTag : tickNatural program (state heap saved (frame::stack) tape 4) =
      some ⟨state heap ⟨tag,root,desc,extent⟩ (frame::stack) tape 5,[],0⟩ := by
    simp [tickNatural,program,saved,state,ReferenceProgramInvocation.state,Registers.get,Registers.set,descriptor]
  have readArgs : tickNatural program (state heap ⟨tag,root,desc,extent⟩ (frame::stack) tape 5) =
      some ⟨state heap ⟨tag,root,args,extent⟩ (frame::stack) tape 6,[],0⟩ := by
    simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,Registers.set,descriptor]
  have branch : tickNatural program (state heap ⟨tag,root,args,extent⟩ (frame::stack) tape 6) =
      some ⟨state heap ⟨tag,root,args,extent⟩ (frame::stack) tape (argumentStart command),[],0⟩ := by
    cases typed with
    | copy marker a b =>
      simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,marker,tagBranch,argumentStart]
    | write marker a b =>
      simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,marker,tagBranch,argumentStart]
  have load : tickNatural program (state heap ⟨tag,root,args,extent⟩ (frame::stack) tape (argumentStart command)) =
      some ⟨state heap ⟨src,root,args,extent⟩ (frame::stack) tape (argumentTail command),[],0⟩ := by
    cases command <;>
      simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,Registers.set,
        operands,argumentStart,argumentTail]
  have target : tickNatural program (state heap ⟨src,root,args,extent⟩ (frame::stack) tape (argumentTail command)) =
      some ⟨state heap params (frame::stack) tape (wordLabel (entryLabel command)),[],0⟩ := by
    cases command <;>
      simp [tickNatural,program,params,state,ReferenceProgramInvocation.state,Registers.get,Registers.set,
        operands,argumentTail,entryLabel]
  have called : NaturalRun program (9+t) (begin 0) []
      (state (heap++ext) r (frame::stack) tape (wordLabel pc)) := by
    convert NaturalRun.step reaches (.step pick (.step advance (.step call (.step pickTag
      (.step readArgs (.step branch (.step load (.step target executed)))))))) using 1
    all_goals first | rfl | omega
  generalize PayloadTrieCommands.step s command = result at matched ⊢
  cases result with
  | none =>
    change pc = 10 ∨ pc = 11 at matched
    have returned := return_missing (heap++ext) r pc matched tail root desc extent stack tape
    refine ⟨9+t+3,ext++[.nil],(heap++ext).length,17,by omega,by simpa using space,?_,?_,rfl⟩
    · simpa [List.append_assoc] using join called returned
    · simpa [List.append_assoc] using PayloadTrieWriteProgram.trie_extend old [.nil]
  | some updated =>
    change pc = 102 ∧ Trie (heap++ext) r.d updated.tree at matched
    obtain ⟨rfl,newRoot⟩ := matched
    have returned := return_next (heap++ext) r tail root desc extent stack tape
    refine ⟨9+t+4,ext++[.pair r.d r.d],r.d,0,by omega,by simpa using space,?_,?_,rfl,?_⟩
    · simpa [List.append_assoc] using join called returned
    · simpa [List.append_assoc] using PayloadTrieWriteProgram.trie_extend old [.pair r.d r.d]
    · simpa [List.append_assoc] using PayloadTrieWriteProgram.trie_extend newRoot [.pair r.d r.d]

def OutputSpec (out : NaturalState 123) : Option Store → Prop
  | none => out.pc = 17
  | some updated => out.pc = 16 ∧ Trie out.heap out.registers.b updated.tree

private theorem at_halt {out : NaturalState 123} {expected : Option Store}
    (observed : OutputSpec out expected) : program out.pc = .halt := by
  cases expected with
  | none =>
    change out.pc = 17 at observed
    rw [observed]
    rfl
  | some updated =>
    change out.pc = 16 ∧ Trie out.heap out.registers.b updated.tree at observed
    rw [observed.1]
    rfl

private theorem loop (commands : List Command) (s : Store) {heap : NaturalHeap}
    {start root work extent : ℕ} (keys : Schedule heap start commands)
    (trie : Trie heap root s.tree) (limit : BoolList heap extent s.next)
    (stack : List (Frame ℕ 123)) (source : Bits) :
    ∃ t extra out, t ≤ stepBudget commands s.next ∧ extra.length ≤ cellBudget commands s.next ∧
      NaturalRun program t (state heap ⟨start,root,work,extent⟩ stack source 0) [] out ∧
      out.heap = heap++extra ∧ out.next = out.heap.length ∧
      out.stack = stack ∧ out.source = source ∧
      OutputSpec out (PayloadTrieCommands.run commands s) ∧ Trie out.heap root s.tree ∧ out.registers.d = extent := by
  induction commands generalizing s heap start root work extent with
  | nil =>
    cases keys with
    | nil ends =>
      let final := state heap ⟨start,root,work,extent⟩ stack source 16
      have done : tickNatural program (state heap ⟨start,root,work,extent⟩ stack source 0) =
          some ⟨final,[],0⟩ := by
        simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,ends,tagBranch,final]
      exact ⟨1,[],final,by simp [stepBudget],by simp [cellBudget],.step done (.done _),
        by simp [final,ReferenceProgramInvocation.state],rfl,rfl,rfl,⟨rfl,trie⟩,trie,rfl⟩
  | cons command commands ih =>
    cases keys with
    | @cons head desc tag args src dst tail _ _ link descriptor operands typed rest =>
      obtain ⟨k,extra,pointer,pc,workPaid,spacePaid,ran,old,observed⟩ :=
        transfer (work:=work) s command link descriptor operands typed trie limit stack source
      cases moved : PayloadTrieCommands.step s command with
      | none =>
        rw [moved] at observed
        subst pc
        refine ⟨k,extra,_,?_,?_,ran,rfl,rfl,rfl,rfl,?_,old,rfl⟩
        · simp only [stepBudget,List.map_cons,List.sum_cons]
          omega
        · simp only [cellBudget,List.map_cons,List.sum_cons]
          omega
        · simp [OutputSpec,PayloadTrieCommands.run,moved,state,ReferenceProgramInvocation.state]
      | some next =>
        rw [moved] at observed
        obtain ⟨rfl,newTree⟩ := observed
        have sameExtent := PayloadTrieCommands.same_extent moved
        have storedExtent : BoolList (heap++extra) extent next.next := by
          rw [sameExtent]
          exact boolList_extend limit extra
        obtain ⟨j,more,final,jPaid,moreSpace,runTail,h,n,st,tape,answer,previous,retainedExtent⟩ :=
          ih next (work:=desc) (rest.extend extra) newTree storedExtent
        rw [sameExtent] at jPaid moreSpace
        refine ⟨k+j,extra++more,final,?_,?_,join ran runTail,?_,n,st,tape,?_,?_,retainedExtent⟩
        · simp only [stepBudget,List.map_cons,List.sum_cons] at jPaid ⊢
          omega
        · simp only [cellBudget,List.map_cons,List.sum_cons,List.length_append] at moreSpace ⊢
          omega
        · simpa only [List.append_assoc] using h
        · simpa [PayloadTrieCommands.run,moved] using answer
        · rw [h]
          exact PayloadTrieWriteProgram.trie_extend old more

theorem run_high (s : Store) (commands : List Command) (initial : NaturalState 123)
    (start : initial.pc = 0) (dense : initial.next = initial.heap.length)
    (encoded : Schedule initial.heap initial.registers.a commands)
    (trie : Trie initial.heap initial.registers.b s.tree)
    (extent : BoolList initial.heap initial.registers.d s.next) :
    ∃ t extra out, t ≤ stepBudget commands s.next ∧ extra.length ≤ cellBudget commands s.next ∧
      NaturalRun program t initial [] out ∧ out.heap = initial.heap++extra ∧
      out.next = out.heap.length ∧ out.stack = initial.stack ∧ out.source = initial.source ∧
      OutputSpec out (PayloadTrieCommands.run commands s) ∧ Trie out.heap initial.registers.b s.tree ∧
      out.registers.d = initial.registers.d := by
  rcases initial with ⟨heap,next,⟨a,b,c,d⟩,stack,pc,source⟩
  change pc = 0 at start
  change next = heap.length at dense
  subst pc next
  exact loop commands s (work:=c) encoded trie extent stack source

theorem run_bit {H B : ℕ} (s : Store) (commands : List Command) (initial : BitState 123)
    (bounded : initial.Bounded H B) (start : initial.pc = 0)
    (dense : (eraseState initial).next = (eraseState initial).heap.length)
    (encoded : Schedule (eraseState initial).heap (eraseState initial).registers.a commands)
    (trie : Trie (eraseState initial).heap (eraseState initial).registers.b s.tree)
    (extent : BoolList (eraseState initial).heap (eraseState initial).registers.d s.next) :
    ∃ t charge out extra, t ≤ stepBudget commands s.next ∧ extra.length ≤ cellBudget commands s.next ∧
      Run program t charge initial [] out ∧ out.heap = initial.heap++extra ∧
      (eraseState out).next = (eraseState out).heap.length ∧
      (eraseState out).stack = (eraseState initial).stack ∧ out.source = initial.source ∧
      OutputSpec (eraseState out) (PayloadTrieCommands.run commands s) ∧
      Trie (eraseState out).heap (eraseState initial).registers.b s.tree ∧
      (eraseState out).registers.d = (eraseState initial).registers.d ∧
      (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 123 H B t := by
  obtain ⟨t,extra,final,span,cells,high,heap,cursor,frames,tape,observed,old,retained⟩ :=
    run_high s commands (eraseState initial) start dense encoded trie extent
  obtain ⟨charge,out,low,same,_,_,source⟩ := polynomial_simulation bounded high
  obtain ⟨physical,heapPrefix⟩ := PayloadTrieWriteProgram.run_extends low
  have heapErasure : eraseHeap out.heap = eraseHeap initial.heap++extra := by
    change (eraseState out).heap = (eraseState initial).heap++extra
    rw [same,heap]
  have erasedExtra : eraseHeap physical = extra := by
    rw [heapPrefix,eraseHeap_append] at heapErasure
    exact List.append_cancel_left heapErasure
  have physicalSize : physical.length = extra.length := by
    simpa [eraseHeap] using congrArg List.length erasedExtra
  have halt : program out.pc = .halt := by
    change program (eraseState out).pc = .halt
    rw [same]
    exact at_halt observed
  have paidHalt : (attempt program out).result = none := by rw [attempt_result,tick,halt]
  refine ⟨t,charge,out,physical,span,physicalSize ▸ cells,low,heapPrefix,?_,?_,source.trans tape,
    ?_,?_,?_,paidHalt,(terminal_accounting low bounded paidHalt).2⟩
  · rw [same]; exact cursor
  · rw [same]; exact frames
  · rw [same]; exact observed
  · rw [same]; exact old
  · rw [same]; exact retained

theorem matches_reference {s : Store} {legacy : BinaryPayloadStore.Store}
    {commands : List Command} {out : NaturalState 123} (same : s.Represents legacy)
    (observed : OutputSpec out (PayloadTrieCommands.run commands s)) :
    match PayloadTrieCommands.referenceRun commands legacy with
    | none => out.pc = 17
    | some next => ∃ updated : Store, updated.Represents next ∧ OutputSpec out (some updated) := by
  have agreement := PayloadTrieCommands.run_refines same commands
  generalize PayloadTrieCommands.run commands s = typed at agreement observed
  generalize PayloadTrieCommands.referenceRun commands legacy = expected at agreement ⊢
  cases agreement with
  | none => exact observed
  | some rep => exact ⟨_,rep,observed⟩

end DirectedFlowCutGap.PayloadTrieCommandProgram
