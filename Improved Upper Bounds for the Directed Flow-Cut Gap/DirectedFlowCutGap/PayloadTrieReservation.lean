import DirectedFlowCutGap.PayloadTrieWriteProgram
import DirectedFlowCutGap.CanonicalArithmeticProgram

/-! Logical reserve uses the fixed binary canonical addition table. The
first free logical address is distinct from the machine's physical cursor. -/
namespace DirectedFlowCutGap.PayloadTrieReservation

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadTrie (Store)
open PackedBooleanConstructor (boolList_extend eraseHeap_append)
open PayloadTrieReadProgram (Trie)

private abbrev theory := CanonicalArithmeticProgram.program

/-- The original padded base and the canonical new extent both remain on the
same heap. Reserving a range leaves every trie entry intact. -/
theorem reserve {H B : ℕ} (s : Store) (count : Bits) (initial : BitState 116)
    (bounded : initial.Bounded H B) (entry : initial.pc = CanonicalArithmeticProgram.top false)
    (dense : (eraseState initial).next = (eraseState initial).heap.length) (empty : initial.stack = [])
    (oldExtent : BoolList (eraseState initial).heap (eraseState initial).registers.a s.next)
    (requested : BoolList (eraseState initial).heap (eraseState initial).registers.b count)
    (trie : Trie (eraseState initial).heap (eraseState initial).registers.c s.tree) :
    let reserved := (BinaryPayloadTrie.allocate s count).1
    let t := CanonicalArithmeticProgram.instructions false s.next count
    ∃ charge out fresh,
      t ≤ 200*(s.next.length+count.length+2)^2 ∧
      Run theory t charge initial [] out ∧ out.heap = initial.heap++fresh ∧
      fresh.length = CanonicalArithmeticProgram.rawCells false s.next count+reserved.1.next.length ∧
      out.source = initial.source ∧ out.stack = [] ∧ out.pc = 115 ∧
      (eraseState out).next = (eraseState out).heap.length ∧
      (eraseState out).registers.a = (eraseState initial).registers.a ∧
      (eraseState out).registers.c = (eraseState initial).registers.c ∧
      BoolList (eraseState out).heap (eraseState out).registers.a reserved.2 ∧
      BoolList (eraseState out).heap (eraseState out).registers.d reserved.1.next ∧
      Trie (eraseState out).heap (eraseState out).registers.c reserved.1.tree ∧
      value reserved.1.next = value s.next+value count ∧
      (attempt theory out).result = none ∧
      charge+(attempt theory out).operations ≤ completeBound 116 H B t := by
  let high := eraseState initial
  have quiet : high.stack = [] := by simp [high,eraseState,State.map,empty]
  obtain ⟨cells,root,length,ran,extended⟩ :=
    CanonicalArithmeticProgram.canonical_high false high entry dense oldExtent requested quiet
  obtain ⟨charge,out,executed,same,_,_,tape⟩ := polynomial_simulation bounded ran
  obtain ⟨physical,heapPrefix⟩ := PayloadTrieWriteProgram.run_extends executed
  have actualHeap : eraseHeap out.heap = eraseHeap initial.heap++cells := by
    change (eraseState out).heap = high.heap++cells
    rw [same]
    rfl
  have erasedCells : eraseHeap physical = cells := by
    rw [heapPrefix,eraseHeap_append] at actualHeap
    exact List.append_cancel_left actualHeap
  have physicalLength : physical.length = cells.length := by
    simpa [eraseHeap] using congrArg List.length erasedCells
  have extentResult : (BinaryPayloadTrie.allocate s count).1.1.next =
      CanonicalArithmeticProgram.result false s.next count :=
    (CanonicalArithmeticProgram.result_exact false s.next count).symm
  have base : (BinaryPayloadTrie.allocate s count).1.2 = s.next := copiedWord _
  have finish : out.pc = 115 := (congrArg State.pc same).trans rfl
  have stop : (attempt theory out).result = none := by
    rw [attempt_result,tick,finish]
    rfl
  refine ⟨charge,out,physical,CanonicalArithmeticProgram.instructions_bound false _ _,executed,heapPrefix,
    by rw [physicalLength,length,extentResult],tape,?_,finish,?_,?_,?_,?_,?_,?_,
    (canonical_values s.next count).1,stop,(terminal_accounting executed bounded stop).2⟩
  · have emptyStack : (eraseState out).stack = [] := by rw [same]; rfl
    simpa [eraseState,State.map] using emptyStack
  · rw [same]
    simpa [CanonicalArithmeticProgram.state] using congrArg (·+cells.length) dense
  · rw [same]; rfl
  · rw [same]; rfl
  · rw [same,base]
    exact boolList_extend oldExtent cells
  · rw [same,extentResult]
    exact extended
  · rw [same]
    exact PayloadTrieWriteProgram.trie_extend trie cells

end DirectedFlowCutGap.PayloadTrieReservation
