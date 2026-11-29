import DirectedFlowCutGap.PayloadTrieCopyProgram

/-! The fixed block controller consumes a represented sequence of source and
destination keys in order, retaining the shared heap after every transfer. -/
namespace DirectedFlowCutGap.PayloadTrieBlockProgram

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadTrie (Store)
open PayloadTrieReadProgram (Trie)
open PackedBooleanConstructor (boolList_extend eraseHeap_append lookup_extend)

private def copyLabel (pc : Fin 103) : Fin 119 := ⟨pc.val+16,by omega⟩

def program : Program 119 := fun pc =>
  if pc.val = 26 ∨ pc.val = 27 then .make .r3 .nil 6
  else if pc.val = 118 then .make .r3 (.pair .r3 .r3) 6
  else if _h : 16 ≤ pc.val then
    ReferenceProgramLabels.instruction copyLabel (PayloadTrieCopyProgram.program ⟨pc.val-16,by omega⟩)
  else match pc.val with
  | 0 => .branch .r0 10 11 11 1
  | 1 => .field .r2 .r0 false 2
  | 2 => .field .r0 .r0 true 3
  | 3 => .call 4 8 .r1
  | 4 => .field .r0 .r2 false 5
  | 5 => .field .r2 .r2 true (copyLabel 0)
  | 6 => .ret .r3
  | 8 => .branch .r1 11 11 11 9
  | 9 => .field .r1 .r1 false 0
  | _ => .halt

private theorem transfer_slots (pc : Fin 103) (live : PayloadTrieCopyProgram.program pc ≠ .halt) :
    program (copyLabel pc) =
      ReferenceProgramLabels.instruction copyLabel (PayloadTrieCopyProgram.program pc) := by
  fin_cases pc <;> first | rfl | exact (live rfl).elim

private abbrev state := @ReferenceProgramInvocation.state 119

inductive Schedule (heap : NaturalHeap) : ℕ → List (Bits × Bits) → Prop where
  | nil {root : ℕ} : heap[root]? = some .nil → Schedule heap root []
  | cons {root node tail src dst : ℕ} {a b : Bits} {more : List (Bits × Bits)} :
    heap[root]? = some (.pair node tail) → heap[node]? = some (.pair src dst) →
    BoolList heap src (trim a).1 → BoolList heap dst (trim b).1 → Schedule heap tail more →
    Schedule heap root ((a,b)::more)

theorem Schedule.extend {heap : NaturalHeap} {root : ℕ} {pairs : List (Bits × Bits)}
    (stored : Schedule heap root pairs) (extra : NaturalHeap) :
    Schedule (heap++extra) root pairs := by
  induction stored with
  | nil node => exact .nil (lookup_extend node extra)
  | cons link node left right _ tail =>
    exact .cons (lookup_extend link extra) (lookup_extend node extra)
      (boolList_extend left extra) (boolList_extend right extra) tail

def schedule (src dst : Bits) : ℕ → List (Bits × Bits)
  | 0 => []
  | n+1 => (src,dst)::schedule (addCanonical src [true]).1 (addCanonical dst [true]).1 n

def result : List (Bits × Bits) → Store → Option Store
  | [],s => some s
  | (a,b)::tail,s => (BinaryPayloadTrieBlockMove.run a b s 1).1.bind (result tail)

theorem result_schedule (src dst : Bits) (n : ℕ) (s : Store) :
    result (schedule src dst n) s = (BinaryPayloadTrieBlockMove.run src dst s n).1 := by
  induction n generalizing src dst s with
  | zero => rfl
  | succ n ih =>
    rw [schedule,result,BinaryPayloadTrieBlockMove.run,BinaryPayloadTrieBlockMove.run]
    dsimp only
    cases (BinaryPayloadTrie.read s src).1 with
    | none => rfl
    | some payload =>
      dsimp only
      cases (BinaryPayloadTrie.write s dst payload).1 with
      | none => rfl
      | some updated => exact ih _ _ updated

def stepBudget (pairs : List (Bits × Bits)) (limit : Bits) : ℕ :=
  (pairs.map fun p => PayloadTrieCopyProgram.stepBudget p.1 p.2 limit+10).sum+1

def cellBudget (pairs : List (Bits × Bits)) (limit : Bits) : ℕ :=
  (pairs.map fun p => PayloadTrieCopyProgram.cellBudget p.2 limit+1).sum

private theorem join {s u v : NaturalState 119} {t k : ℕ}
    (first : NaturalRun program t s [] u) (second : NaturalRun program k u [] v) :
    NaturalRun program (t+k) s [] v :=
  ConcreteExpressionProgram.append_run first second

private theorem return_missing (heap : NaturalHeap) (r : Registers ℕ) (pc : Fin 103)
    (failed : pc = 10 ∨ pc = 11) (tail root node extent : ℕ)
    (stack : List (Frame ℕ 119)) (source : Bits) :
    let saved : Registers ℕ := ⟨tail,root,node,extent⟩
    let frame : Frame ℕ 119 := ⟨8,.r1,saved⟩
    NaturalRun program 3 (state heap r (frame::stack) source (copyLabel pc)) []
      (state (heap++[.nil]) ⟨tail,heap.length,node,extent⟩ stack source 11) := by
  let saved : Registers ℕ := ⟨tail,root,node,extent⟩
  let frame : Frame ℕ 119 := ⟨8,.r1,saved⟩
  let tagged := heap++[.nil]
  have mark : tickNatural program (state heap r (frame::stack) source (copyLabel pc)) =
      some ⟨state tagged (r.set .r3 heap.length) (frame::stack) source 6,[],0⟩ := by
    rcases failed with rfl | rfl <;>
      simp [tickNatural,program,state,ReferenceProgramInvocation.state,copyLabel,allocateNatural,Recipe.cell,tagged]
  have leave : tickNatural program (state tagged (r.set .r3 heap.length) (frame::stack) source 6) =
      some ⟨state tagged ⟨tail,heap.length,node,extent⟩ stack source 8,[],0⟩ := rfl
  have endBlock : tickNatural program (state tagged ⟨tail,heap.length,node,extent⟩ stack source 8) =
      some ⟨state tagged ⟨tail,heap.length,node,extent⟩ stack source 11,[],0⟩ := by
    simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,tagged,tagBranch]
  exact .step mark (.step leave (.step endBlock (.done _)))

private theorem return_next (heap : NaturalHeap) (r : Registers ℕ) (tail root node extent : ℕ)
    (stack : List (Frame ℕ 119)) (source : Bits) :
    let saved : Registers ℕ := ⟨tail,root,node,extent⟩
    let frame : Frame ℕ 119 := ⟨8,.r1,saved⟩
    NaturalRun program 4 (state heap r (frame::stack) source (copyLabel 102)) []
      (state (heap++[.pair r.d r.d]) ⟨tail,r.d,node,extent⟩ stack source 0) := by
  let saved : Registers ℕ := ⟨tail,root,node,extent⟩
  let frame : Frame ℕ 119 := ⟨8,.r1,saved⟩
  let tagged := heap++[.pair r.d r.d]
  have mark : tickNatural program (state heap r (frame::stack) source (copyLabel 102)) =
      some ⟨state tagged (r.set .r3 heap.length) (frame::stack) source 6,[],0⟩ := by
    simp [tickNatural,program,state,ReferenceProgramInvocation.state,copyLabel,allocateNatural,
      Recipe.cell,Registers.get,tagged]
  have leave : tickNatural program (state tagged (r.set .r3 heap.length) (frame::stack) source 6) =
      some ⟨state tagged ⟨tail,heap.length,node,extent⟩ stack source 8,[],0⟩ := rfl
  have good : tickNatural program (state tagged ⟨tail,heap.length,node,extent⟩ stack source 8) =
      some ⟨state tagged ⟨tail,heap.length,node,extent⟩ stack source 9,[],0⟩ := by
    simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,tagged,tagBranch]
  have read : tickNatural program (state tagged ⟨tail,heap.length,node,extent⟩ stack source 9) =
      some ⟨state tagged ⟨tail,r.d,node,extent⟩ stack source 0,[],0⟩ := by
    simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,Registers.set,tagged]
  exact .step mark (.step leave (.step good (.step read (.done _))))

private theorem preserve_extent (s next : Store) (a b : Bits)
    (h : (BinaryPayloadTrieBlockMove.run a b s 1).1 = some next) : next.next = s.next := by
  rw [BinaryPayloadTrieBlockMove.run] at h
  dsimp only at h
  cases fetched : (BinaryPayloadTrie.read s a).1 with
  | none => simp [fetched] at h
  | some word =>
    rw [fetched] at h
    dsimp only at h
    rw [BinaryPayloadTrie.write_value] at h
    by_cases inside : value b < value s.next
    · rw [ite_eq_left inside] at h
      simp only [BinaryPayloadTrieBlockMove.run,Option.some.injEq] at h
      have same := congrArg Store.next h.symm
      exact same
    · simp [inside] at h

private theorem transfer (s : Store) (a b : Bits) {heap : NaturalHeap}
    {head root work extent node tail fromRoot toRoot : ℕ}
    (link : heap[head]? = some (.pair node tail))
    (item : heap[node]? = some (.pair fromRoot toRoot))
    (src : BoolList heap fromRoot (trim a).1) (dst : BoolList heap toRoot (trim b).1)
    (tree : Trie heap root s.tree) (limit : BoolList heap extent s.next)
    (stack : List (Frame ℕ 119)) (source : Bits) :
    ∃ k extra output stop, k ≤ PayloadTrieCopyProgram.stepBudget a b s.next+10 ∧
      extra.length ≤ PayloadTrieCopyProgram.cellBudget b s.next+1 ∧
      NaturalRun program k (state heap ⟨head,root,work,extent⟩ stack source 0) []
        (state (heap++extra) ⟨tail,output,node,extent⟩ stack source stop) ∧
      Trie (heap++extra) root s.tree ∧
      (match (BinaryPayloadTrieBlockMove.run a b s 1).1 with
      | none => stop = 11
      | some updated => stop = 0 ∧ Trie (heap++extra) output updated.tree) := by
  let saved : Registers ℕ := ⟨tail,root,node,extent⟩
  let frame : Frame ℕ 119 := ⟨8,.r1,saved⟩
  let args : Registers ℕ := ⟨fromRoot,root,toRoot,extent⟩
  let input : NaturalState 103 := ReferenceProgramInvocation.state heap args [] source 0
  obtain ⟨t,ext,⟨h,n,r,fs,pc,tape⟩,steps,space,ran,he,ne,fr,se,status,old⟩ :=
    PayloadTrieCopyProgram.copy_high s a b input rfl rfl src tree dst limit
  change h = heap++ext at he
  change n = h.length at ne
  change fs = [] at fr
  change tape = source at se
  subst h n fs tape
  change Trie (heap++ext) root s.tree at old
  have matched := PayloadTrieCopyProgram.matches_typed status
  have relocated := ReferenceProgramLabels.run copyLabel PayloadTrieCopyProgram.program program transfer_slots ran
  have copied : NaturalRun program t (state heap args (frame::stack) source (copyLabel 0)) []
      (state (heap++ext) r (frame::stack) source (copyLabel pc)) :=
    ReferenceProgramStack.run program (frame::stack) relocated
  let atHead := state heap ⟨head,root,work,extent⟩ stack source
  have nonempty : tickNatural program (atHead 0) = some ⟨atHead 1,[],0⟩ := by
    simp [tickNatural,program,atHead,state,ReferenceProgramInvocation.state,Registers.get,link,tagBranch]
  have getPair : tickNatural program (atHead 1) =
      some ⟨state heap ⟨head,root,node,extent⟩ stack source 2,[],0⟩ := by
    simp [tickNatural,program,atHead,state,ReferenceProgramInvocation.state,Registers.get,Registers.set,link]
  have getTail : tickNatural program (state heap ⟨head,root,node,extent⟩ stack source 2) =
      some ⟨state heap saved stack source 3,[],0⟩ := by
    simp [tickNatural,program,saved,state,ReferenceProgramInvocation.state,Registers.get,Registers.set,link]
  have begin : tickNatural program (state heap saved stack source 3) =
      some ⟨state heap saved (frame::stack) source 4,[],0⟩ := rfl
  have getSource : tickNatural program (state heap saved (frame::stack) source 4) =
      some ⟨state heap ⟨fromRoot,root,node,extent⟩ (frame::stack) source 5,[],0⟩ := by
    simp [tickNatural,program,saved,state,ReferenceProgramInvocation.state,Registers.get,Registers.set,item]
  have getDestination : tickNatural program (state heap ⟨fromRoot,root,node,extent⟩ (frame::stack) source 5) =
      some ⟨state heap args (frame::stack) source (copyLabel 0),[],0⟩ := by
    simp [tickNatural,program,args,state,ReferenceProgramInvocation.state,Registers.get,Registers.set,item]
  have moved : NaturalRun program (6+t) (atHead 0) []
      (state (heap++ext) r (frame::stack) source (copyLabel pc)) := by
    convert NaturalRun.step nonempty (.step getPair (.step getTail (.step begin
      (.step getSource (.step getDestination copied))))) using 1
    all_goals first | rfl | omega
  generalize (BinaryPayloadTrieBlockMove.run a b s 1).1 = expected at matched ⊢
  cases expected with
  | none =>
    change pc = 10 ∨ pc = 11 at matched
    have exit := return_missing (heap++ext) r pc matched tail root node extent stack source
    refine ⟨6+t+3,ext++[.nil],(heap++ext).length,11,by omega,by simpa using space,?_,?_,rfl⟩
    · simpa [List.append_assoc] using join moved exit
    · simpa [List.append_assoc] using PayloadTrieWriteProgram.trie_extend old [.nil]
  | some updated =>
    change pc = 102 ∧ Trie (heap++ext) r.d updated.tree at matched
    obtain ⟨rfl,newRoot⟩ := matched
    have exit := return_next (heap++ext) r tail root node extent stack source
    refine ⟨6+t+4,ext++[.pair r.d r.d],r.d,0,by omega,by simpa using space,?_,?_,rfl,?_⟩
    · simpa [List.append_assoc] using join moved exit
    · simpa [List.append_assoc] using PayloadTrieWriteProgram.trie_extend old [.pair r.d r.d]
    · simpa [List.append_assoc] using PayloadTrieWriteProgram.trie_extend newRoot [.pair r.d r.d]

def OutputSpec (out : NaturalState 119) : Option Store → Prop
  | none => out.pc = 11
  | some updated => out.pc = 10 ∧ Trie out.heap out.registers.b updated.tree

private theorem at_halt {out : NaturalState 119} {expected : Option Store}
    (observed : OutputSpec out expected) : program out.pc = .halt := by
  cases expected with
  | none =>
    change out.pc = 11 at observed
    rw [observed]
    rfl
  | some updated =>
    change out.pc = 10 ∧ Trie out.heap out.registers.b updated.tree at observed
    rw [observed.1]
    rfl

private theorem loop (pairs : List (Bits × Bits)) (s : Store) {heap : NaturalHeap}
    {start root work extent : ℕ} (keys : Schedule heap start pairs)
    (trie : Trie heap root s.tree) (limit : BoolList heap extent s.next)
    (stack : List (Frame ℕ 119)) (source : Bits) :
    ∃ t extra out, t ≤ stepBudget pairs s.next ∧ extra.length ≤ cellBudget pairs s.next ∧
      NaturalRun program t (state heap ⟨start,root,work,extent⟩ stack source 0) [] out ∧
      out.heap = heap++extra ∧ out.next = out.heap.length ∧
      out.stack = stack ∧ out.source = source ∧
      OutputSpec out (result pairs s) ∧ Trie out.heap root s.tree ∧ out.registers.d = extent := by
  induction pairs generalizing s heap start root work extent with
  | nil =>
    cases keys with
    | nil ends =>
      let final := state heap ⟨start,root,work,extent⟩ stack source 10
      have done : tickNatural program (state heap ⟨start,root,work,extent⟩ stack source 0) =
          some ⟨final,[],0⟩ := by
        simp [tickNatural,program,state,ReferenceProgramInvocation.state,Registers.get,ends,tagBranch,final]
      exact ⟨1,[],final,by simp [stepBudget],by simp [cellBudget],.step done (.done _),
        by simp [final,ReferenceProgramInvocation.state],rfl,rfl,rfl,⟨rfl,trie⟩,trie,rfl⟩
  | cons pair pairs ih =>
    rcases pair with ⟨a,b⟩
    cases keys with
    | @cons head node tail fromRoot toRoot _ _ _ link item src dst rest =>
      obtain ⟨k,extra,pointer,pc,workPaid,spacePaid,ran,old,observed⟩ :=
        transfer (work:=work) s a b link item src dst trie limit stack source
      cases moved : (BinaryPayloadTrieBlockMove.run a b s 1).1 with
      | none =>
        rw [moved] at observed
        subst pc
        refine ⟨k,extra,_,?_,?_,ran,rfl,rfl,rfl,rfl,?_,old,rfl⟩
        · simp only [stepBudget,List.map_cons,List.sum_cons]
          omega
        · simp only [cellBudget,List.map_cons,List.sum_cons]
          omega
        · simp [OutputSpec,result,moved,state,ReferenceProgramInvocation.state]
      | some next =>
        rw [moved] at observed
        obtain ⟨rfl,newTree⟩ := observed
        have sameExtent := preserve_extent s next a b moved
        have storedExtent : BoolList (heap++extra) extent next.next := by
          rw [sameExtent]
          exact boolList_extend limit extra
        obtain ⟨j,more,final,jPaid,moreSpace,runTail,h,n,st,tape,answer,previous,retainedExtent⟩ :=
          ih next (work:=node) (rest.extend extra) newTree storedExtent
        rw [sameExtent] at jPaid moreSpace
        refine ⟨k+j,extra++more,final,?_,?_,join ran runTail,?_,n,st,tape,?_,?_,retainedExtent⟩
        · simp only [stepBudget,List.map_cons,List.sum_cons] at jPaid ⊢
          omega
        · simp only [cellBudget,List.map_cons,List.sum_cons,List.length_append] at moreSpace ⊢
          omega
        · simpa only [List.append_assoc] using h
        · simpa [result,moved] using answer
        · rw [h]
          exact PayloadTrieWriteProgram.trie_extend old more

theorem block_high_retains_extent (s : Store) (pairs : List (Bits × Bits)) (initial : NaturalState 119)
    (start : initial.pc = 0) (dense : initial.next = initial.heap.length)
    (keys : Schedule initial.heap initial.registers.a pairs)
    (trie : Trie initial.heap initial.registers.b s.tree)
    (extent : BoolList initial.heap initial.registers.d s.next) :
    ∃ t extra out, t ≤ stepBudget pairs s.next ∧ extra.length ≤ cellBudget pairs s.next ∧
      NaturalRun program t initial [] out ∧ out.heap = initial.heap++extra ∧
      out.next = out.heap.length ∧ out.stack = initial.stack ∧ out.source = initial.source ∧
      OutputSpec out (result pairs s) ∧ Trie out.heap initial.registers.b s.tree ∧
      out.registers.d = initial.registers.d := by
  rcases initial with ⟨heap,next,⟨a,b,c,d⟩,stack,pc,source⟩
  change pc = 0 at start
  change next = heap.length at dense
  subst pc next
  exact loop pairs s (work:=c) keys trie extent stack source

theorem block_high (s : Store) (pairs : List (Bits × Bits)) (initial : NaturalState 119)
    (start : initial.pc = 0) (dense : initial.next = initial.heap.length)
    (keys : Schedule initial.heap initial.registers.a pairs)
    (trie : Trie initial.heap initial.registers.b s.tree)
    (extent : BoolList initial.heap initial.registers.d s.next) :
    ∃ t extra out, t ≤ stepBudget pairs s.next ∧ extra.length ≤ cellBudget pairs s.next ∧
      NaturalRun program t initial [] out ∧ out.heap = initial.heap++extra ∧
      out.next = out.heap.length ∧ out.stack = initial.stack ∧ out.source = initial.source ∧
      OutputSpec out (result pairs s) ∧ Trie out.heap initial.registers.b s.tree := by
  obtain ⟨t,extra,out,steps,cells,ran,heap,cursor,frames,tape,answer,original,_⟩ :=
    block_high_retains_extent s pairs initial start dense keys trie extent
  exact ⟨t,extra,out,steps,cells,ran,heap,cursor,frames,tape,answer,original⟩

/-- A block copy on the fixed bit machine, using one represented schedule and
an append-only heap. It stops on the first lost read or rejected write. -/
theorem block_bit {H B : ℕ} (s : Store) (a b : Bits) (count : ℕ) (initial : BitState 119)
    (bounded : initial.Bounded H B) (start : initial.pc = 0)
    (dense : (eraseState initial).next = (eraseState initial).heap.length)
    (keys : Schedule (eraseState initial).heap (eraseState initial).registers.a (schedule a b count))
    (trie : Trie (eraseState initial).heap (eraseState initial).registers.b s.tree)
    (extent : BoolList (eraseState initial).heap (eraseState initial).registers.d s.next) :
    ∃ t charge out extra,
      t ≤ stepBudget (schedule a b count) s.next ∧ extra.length ≤ cellBudget (schedule a b count) s.next ∧
      Run program t charge initial [] out ∧ out.heap = initial.heap++extra ∧
      (eraseState out).next = (eraseState out).heap.length ∧
      (eraseState out).stack = (eraseState initial).stack ∧ out.source = initial.source ∧
      OutputSpec (eraseState out) (BinaryPayloadTrieBlockMove.run a b s count).1 ∧
      Trie (eraseState out).heap (eraseState initial).registers.b s.tree ∧
      (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 119 H B t := by
  obtain ⟨t,extra,final,span,cells,high,heap,cursor,frames,tape,observed,old⟩ :=
    block_high s (schedule a b count) (eraseState initial) start dense keys trie extent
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
  refine ⟨t,charge,out,physical,span,physicalSize ▸ cells,low,heapPrefix,?_,?_,
    source.trans tape,?_,?_,paidHalt,(terminal_accounting low bounded paidHalt).2⟩
  · rw [same]; exact cursor
  · rw [same]; exact frames
  · rw [same,← result_schedule]; exact observed
  · rw [same]; exact old

theorem matches_reference {s : Store} {legacy : BinaryPayloadStore.Store}
    {a b : Bits} {count : ℕ} {out : NaturalState 119} (same : s.Represents legacy)
    (observed : OutputSpec out (BinaryPayloadTrieBlockMove.run a b s count).1) :
    match (BinaryPayloadBlockMove.run a b legacy count).1 with
    | none => out.pc = 11
    | some next => ∃ updated : Store, updated.Represents next ∧ OutputSpec out (some updated) := by
  have equivalent := BinaryPayloadTrieBlockMove.run_refines a b count same
  generalize (BinaryPayloadTrieBlockMove.run a b s count).1 = current at equivalent observed
  generalize (BinaryPayloadBlockMove.run a b legacy count).1 = previous at equivalent ⊢
  cases equivalent with
  | none => exact observed
  | some rep => exact ⟨_,rep,observed⟩

end DirectedFlowCutGap.PayloadTrieBlockProgram
