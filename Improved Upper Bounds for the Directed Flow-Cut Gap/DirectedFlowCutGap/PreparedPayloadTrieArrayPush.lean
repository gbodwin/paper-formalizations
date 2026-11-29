import DirectedFlowCutGap.PayloadTrieReserveCommandProgram
import DirectedFlowCutGap.PreparedPayloadTrieCommands

/-! Charge script generation, one migration of the supplied store, the
literal heap construction, and the fixed addressed run of a persistent push. -/
namespace DirectedFlowCutGap.PreparedPayloadTrieArrayPush

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadTrie (Store ofStorePaid migrationSize slotsSize)
open PayloadTrieReadProgram (Trie)
open PayloadTrieCommandProgram (Schedule)
open PayloadTrieCommands (Command)
open PackedBooleanConstructor (eraseHeap_append heapBound_mono)
open PackedWordPairTable (word)
open PreparedLegacyReserveBlock (encodeCount encodeCount_spec)
open PayloadTrieArrayPush (commands amount widthBound generationBudget)

def scriptBudget (width size : ℕ) : ℕ := (size+3)*(2*width+1)

def heapBudget (legacy : BinaryPayloadStore.Store) (source : Bits) (size : ℕ) (payload : Bits) : ℕ :=
  let width := widthBound source legacy.next size payload
  7*scriptBudget width size+5*slotsSize legacy.slots+2*legacy.next.length+2*(size+3)+5

def prepareBudget (legacy : BinaryPayloadStore.Store) (source : Bits) (size : ℕ) (payload : Bits) : ℕ :=
  let width := widthBound source legacy.next size payload
  32*migrationSize legacy+generationBudget width size+18*scriptBudget width size+
    64*(heapBudget legacy source size payload)^3+32*(size+4)^2+33

def stepBound (width extentWidth size : ℕ) : ℕ :=
  200*(extentWidth+size+5)^2+(size+3)*(56*width+54)+7

def appendBound (width extentWidth size : ℕ) : ℕ :=
  2*(extentWidth+size+3)+3+width+(size+3)*(6*width+7)

private theorem sum_bound {α : Type*} (xs : List α) (f : α → ℕ) (limit : ℕ)
    (bounded : ∀ x ∈ xs, f x ≤ limit) : (xs.map f).sum ≤ xs.length*limit := by
  induction xs with
  | nil => simp
  | cons first rest ih =>
    have this := bounded first (List.mem_cons_self ..)
    have later := ih fun x h => bounded x (List.mem_cons_of_mem _ h)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem script_bound (source base : Bits) (size : ℕ) (payload : Bits) :
    PreparedPayloadTrieCommands.scriptSize (commands source base size payload) ≤
      scriptBudget (widthBound source base size payload) size := by
  obtain ⟨length,_,width⟩ := PayloadTrieArrayPush.generation_bounds source base size payload
  let w := widthBound source base size payload
  have sizeOf (c : Command) (present : c ∈ commands source base size payload) :
      PreparedPayloadTrieCommands.sizeOfCommand c ≤ 2*w+1 := by
    have fit := width c present
    cases c with
    | copy a b => change a.length+b.length+1 ≤ 2*w+1; omega
    | write a b => change b.length+a.length+1 ≤ 2*w+1; omega
  change (List.map PreparedPayloadTrieCommands.sizeOfCommand (commands source base size payload)).sum ≤
    (size+3)*(2*w+1)
  exact (sum_bound _ _ _ sizeOf).trans (by
    change (commands source base size payload).length = size+3 at length
    rw [length])

theorem program_budgets (s : Store) (source : Bits) (size : ℕ) (payload : Bits) :
    let width := widthBound source s.next size payload
    PayloadTrieReserveCommandProgram.stepBudget s (commands source s.next size payload) (amount size)
      ≤ stepBound width s.next.length size ∧
    PayloadTrieReserveCommandProgram.cellBudget s (commands source s.next size payload) (amount size)
      ≤ appendBound width s.next.length size := by
  let rows := commands source s.next size payload
  let width := widthBound source s.next size payload
  let limit := (BinaryPayloadTrie.allocate s (amount size)).1.1.next
  obtain ⟨length,_,fits⟩ := PayloadTrieArrayPush.generation_bounds source s.next size payload
  change rows.length = size+3 at length
  have qty : (amount size).length ≤ size+3 := (encodeCount_spec _).2.1
  have widthValue : width = max (max source.length s.next.length) payload.length+3*size+8 := rfl
  have extentWidth := (le_max_right source.length s.next.length).trans
    (le_max_left (max source.length s.next.length) payload.length)
  have sumWidth : limit.length ≤ width := by
    have raw := (add_spec false s.next (amount size)).2.1
    have short := (trim_spec (add false s.next (amount size)).1).2.2.1
    have upper : max s.next.length (amount size).length ≤ s.next.length+size+3 :=
      max_le (by omega) (by omega)
    change (trim (add false s.next (amount size)).1).1.length ≤ width
    omega
  have time (c : Command) (present : c ∈ rows) : c.steps limit+13 ≤ 56*width+54 := by
    have fit := fits c present
    cases c <;> simp only [Command.steps,PayloadTrieCopyProgram.stepBudget,
      PayloadTrieCopyProgram.writeStepBudget] <;> omega
  have space (c : Command) (present : c ∈ rows) :
      PayloadTrieCopyProgram.cellBudget c.destination limit+1 ≤ 6*width+7 := by
    have fit := fits c present
    cases c <;> simp only [Command.destination,PayloadTrieCopyProgram.cellBudget] <;> omega
  have steps := sum_bound _ _ _ time
  have cells := sum_bound _ _ _ space
  rw [length] at steps cells
  have addTime := (CanonicalArithmeticProgram.instructions_bound false s.next (amount size)).trans
    (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (show s.next.length+(amount size).length+2
      ≤ s.next.length+size+5 by omega) 2))
  have addSpace : CanonicalArithmeticProgram.rawCells false s.next (amount size) ≤
      2*(s.next.length+size+3)+3 :=
    (BinaryAdditionProgram.cells_bound false s.next (amount size)).trans (by omega)
  constructor
  · change CanonicalArithmeticProgram.instructions false s.next (amount size)+6+
      ((rows.map fun c => c.steps limit+13).sum+1) ≤ stepBound width s.next.length size
    unfold stepBound
    omega
  · change CanonicalArithmeticProgram.rawCells false s.next (amount size)+limit.length+
      (rows.map fun c => PayloadTrieCopyProgram.cellBudget c.destination limit+1).sum ≤
        appendBound width s.next.length size
    unfold appendBound
    omega

def prepare (legacy : BinaryPayloadStore.Store) (source tape : Bits) (size : ℕ) (payload : Bits) :
    BitState 244 × ℕ :=
  let migrated := ofStorePaid legacy
  let plan := PayloadTrieArrayPush.commandsPaid source migrated.1.next size payload
  let script := PreparedPayloadTrieCommands.into plan.1 PackedWordPairTable.empty
  let trie := PreparedPayloadTrie.trieInto migrated.1.tree script.1
  let base := word migrated.1.next trie
  let count := encodeCount (size+3)
  let packed := word count.1 base
  (⟨packed.heap,packed.next,⟨base.root,packed.root,script.1.root,trie.root⟩,[],0,tape⟩,
    migrated.2+plan.2+script.2+packed.operations+count.2+32)

theorem prepare_spec (legacy : BinaryPayloadStore.Store) (source tape : Bits) (size : ℕ) (payload : Bits) :
    let s := (ofStorePaid legacy).1
    let h := heapBudget legacy source size payload
    let p := prepare legacy source tape size payload
    p.1.Bounded h h ∧ (eraseState p.1).next = (eraseState p.1).heap.length ∧ p.1.source = tape ∧
    BoolList (eraseState p.1).heap (eraseState p.1).registers.a s.next ∧
    BoolList (eraseState p.1).heap (eraseState p.1).registers.b (amount size) ∧
    Schedule (eraseState p.1).heap (eraseState p.1).registers.c (commands source s.next size payload) ∧
    Trie (eraseState p.1).heap (eraseState p.1).registers.d s.tree ∧
    p.2 ≤ prepareBudget legacy source size payload := by
  let migrated := ofStorePaid legacy
  let s := migrated.1
  let plan := PayloadTrieArrayPush.commandsPaid source s.next size payload
  let script := PreparedPayloadTrieCommands.into plan.1 PackedWordPairTable.empty
  let trie := PreparedPayloadTrie.trieInto s.tree script.1
  let base := word s.next trie
  let count := encodeCount (size+3)
  let packed := word count.1 base
  let h := heapBudget legacy source size payload
  let w := widthBound source legacy.next size payload
  obtain ⟨migrationEq,migrationFee⟩ := BinaryPayloadTrie.ofStorePaid_spec legacy
  have extent : s.next = legacy.next := congrArg Store.next migrationEq
  have tree : s.tree = (BinaryPayloadTrie.ofStore legacy).tree := congrArg Store.tree migrationEq
  have sizeScript := script_bound source s.next size payload
  have ⟨sb,_,scriptSize,commandsRep,scriptFee⟩ :=
    PreparedPayloadTrieCommands.into_spec plan.1 PackedWordPairTable.empty_bound
  have tr := PreparedPayloadTrie.trie_spec s.tree sb
  have b := PackedWordPairTable.word_spec s.next tr.bound
  have c := PackedWordPairTable.word_spec count.1 b.bound
  have e := b.extension.trans c.extension
  have whole := tr.extension.trans e
  have width : count.1.length ≤ size+3 := (encodeCount_spec (size+3)).2.1
  have quantityFee : count.2 ≤ 32*(size+4)^2 := (encodeCount_spec (size+3)).2.2
  have logicalCells := PreparedPayloadTrie.cells_ofStore legacy
  have packedLength : packed.heap.length = script.1.heap.length+PreparedPayloadTrie.cells s.tree+
      1+2*s.next.length+1+2*count.1.length := by
    calc
      packed.heap.length = base.heap.length+1+2*count.1.length := c.length
      _ = (trie.heap.length+1+2*s.next.length)+1+2*count.1.length := by
        rw [show base.heap.length = trie.heap.length+1+2*s.next.length from b.length]
      _ = _ := by
        rw [show trie.heap.length = script.1.heap.length+PreparedPayloadTrie.cells s.tree from tr.length]
  change migrated.2 ≤ 32*migrationSize legacy at migrationFee
  change script.2 ≤ 18*PreparedPayloadTrieCommands.scriptSize plan.1+1 at scriptFee
  change PreparedPayloadTrieCommands.scriptSize plan.1 ≤ scriptBudget (widthBound source s.next size payload) size at sizeScript
  rw [extent] at sizeScript
  change PreparedPayloadTrieCommands.scriptSize plan.1 ≤ scriptBudget w size at sizeScript
  have bound : packed.heap.length+1 ≤ h := by
    change _ ≤ 7*scriptBudget w size+5*slotsSize legacy.slots+2*legacy.next.length+2*(size+3)+5
    change script.1.heap.length ≤ 0+7*PreparedPayloadTrieCommands.scriptSize plan.1+1 at scriptSize
    rw [packedLength,extent,tree]
    omega
  have fit : packed.heap.length ≤ h := by omega
  have scriptStored : Schedule (eraseHeap packed.heap) (value script.1.root) plan.1 := by
    obtain ⟨extra,shape⟩ := whole
    rw [shape,eraseHeap_append]
    exact commandsRep.extend _
  have trieStored : Trie (eraseHeap packed.heap) (value trie.root) s.tree := by
    obtain ⟨extra,shape⟩ := e
    rw [shape,eraseHeap_append]
    exact PayloadTrieWriteProgram.trie_extend tr.representation _
  refine ⟨?_,?_,rfl,c.extension.word b.representation,c.representation,scriptStored,trieStored,?_⟩
  · refine ⟨?_,c.bound.next_width.trans fit,heapBound_mono c.bound.heap_bound fit,?_,?_⟩
    · change packed.heap.length+1+0 ≤ h
      exact bound
    · exact ⟨b.bound.root_width.trans (c.extension.length_le.trans fit),c.bound.root_width.trans fit,
        sb.root_width.trans (whole.length_le.trans fit),tr.bound.root_width.trans (e.length_le.trans fit)⟩
    · intro f member
      cases member
  · change value packed.next = (eraseHeap packed.heap).length
    simpa [eraseHeap] using c.bound.next_value
  · have genFee := (PayloadTrieArrayPush.generation_bounds source s.next size payload).2.1
    have heapFee := c.bound.charge.trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left fit 3))
    change packed.operations ≤ 64*h^3 at heapFee
    change plan.2 ≤ generationBudget (widthBound source s.next size payload) size at genFee
    rw [extent] at genFee
    change plan.2 ≤ generationBudget w size at genFee
    change migrated.2+plan.2+script.2+packed.operations+count.2+32 ≤
      32*migrationSize legacy+generationBudget w size+18*scriptBudget w size+64*h^3+32*(size+4)^2+33
    omega

/-- From a supplied legacy store with an initialized old data segment, run one
persistent push from paid preparation to halt. Every logical effect is read
through the returned trie, which shares its physical heap with the old root. -/
theorem push (legacy : BinaryPayloadStore.Store) (source tape : Bits) (xs : Array Bits) (payload : Bits)
    (ready : BinaryPayloadBlockMove.Segment (value source) legacy.slots xs.toList)
    (before : value source+xs.size ≤ value legacy.next) :
    let initial := (prepare legacy source tape xs.size payload).1
    let h := heapBudget legacy source xs.size payload
    let width := widthBound source legacy.next xs.size payload
    ∃ t pay out fresh updated reference,
      t ≤ stepBound width legacy.next.length xs.size ∧
      fresh.length ≤ appendBound width legacy.next.length xs.size ∧
      Run PayloadTrieReserveCommandProgram.program t pay initial [] out ∧ out.heap = initial.heap++fresh ∧
      out.source = tape ∧ (eraseState out).stack = [] ∧
      PayloadTrieReserveCommandProgram.OutputSpec (eraseState out) (some updated) ∧
      updated.Represents reference ∧
      Trie (eraseState out).heap (eraseState initial).registers.d (ofStorePaid legacy).1.tree ∧
      BoolList (eraseState out).heap (eraseState out).registers.d reference.next ∧
      PayloadTrieArrayPush.Represents reference (value legacy.next) (xs.push payload) ∧
      value reference.next = value legacy.next+xs.size+3 ∧
      (∀ address : ℕ, address < value legacy.next ∨ value legacy.next+xs.size+3 ≤ address →
        BinaryPayloadStore.observe address reference.slots = BinaryPayloadStore.observe address legacy.slots) ∧
      CachedHeapCopies.PushExec xs payload (xs.push payload) (CachedHeapCopies.pushTrace xs payload) ∧
      (attempt PayloadTrieReserveCommandProgram.program out).result = none ∧
      (prepare legacy source tape xs.size payload).2+pay+
        (attempt PayloadTrieReserveCommandProgram.program out).operations ≤
        prepareBudget legacy source xs.size payload+completeBound 244 h h t := by
  let s := (ofStorePaid legacy).1
  let initial := (prepare legacy source tape xs.size payload).1
  have migration := (BinaryPayloadTrie.ofStorePaid_spec legacy).1
  have extent : s.next = legacy.next := congrArg Store.next migration
  have same : s.Represents legacy := by
    unfold s
    rw [migration]
    exact BinaryPayloadTrie.ofStore_represents legacy
  have ⟨bound,dense,tapeEq,base,count,script,trie,prep⟩ := prepare_spec legacy source tape xs.size payload
  obtain ⟨t,pay,out,fresh,updated,reference,time,cells,run,heap,tapeOut,stack,result,rep,oldTrie,
    limit,placed,size,stable,trace,terminal,paid⟩ :=
    PayloadTrieReserveCommandProgram.array_push_bit s legacy source xs payload initial same ready before
      bound rfl dense base count script trie
  have ⟨step,space⟩ := program_budgets s source xs.size payload
  refine ⟨t,pay,out,fresh,updated,reference,?_,?_,run,heap,tapeOut.trans tapeEq,stack,result,rep,oldTrie,
    limit,placed,size,stable,trace,terminal,?_⟩
  · exact time.trans (step.trans (by rw [extent]))
  · exact cells.trans (space.trans (by rw [extent]))
  · omega

end DirectedFlowCutGap.PreparedPayloadTrieArrayPush
