import DirectedFlowCutGap.ReusableAddressedHeap
import DirectedFlowCutGap.PreparedPayloadTrieArrayBatch
import DirectedFlowCutGap.CachedReferenceExecution

/-! Pack new command records in the heap actually returned by the last
script. The previous result root and extent are reused by address. -/
namespace DirectedFlowCutGap.AddressedArrayContinuation

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadTrie (Store)
open PayloadTrieReadProgram (Trie)
open PayloadTrieCommandProgram (Schedule)
open PayloadTrieArrayBatch (Request Ready Stored totalSpan)
open PreparedPayloadTrieArrayBatch (Script Part generate)
open ReusableAddressedHeap (Fits seed)
open PackedBooleanConstructor (eraseHeap_append heapBound_mono)

def cells (script : Script) : ℕ :=
  7*PreparedPayloadTrieCommands.scriptSize script.commands+2*script.count.length+2

def prepare (prior : BitState 244) (script : Script) : BitState 244 × ℕ :=
  let schedule := PreparedPayloadTrieCommands.into script.commands (seed prior .r3)
  let n := PackedWordPairTable.word script.count schedule.1
  (⟨n.heap,n.next,⟨prior.registers.d,n.root,schedule.1.root,prior.registers.b⟩,
      prior.stack,0,prior.source⟩,
    schedule.2+n.operations+24)

/-- Prepare the literal command table and count directly in the retained prefix cache. -/
def prepareRetained (prior : CachedReferenceExecution.FastState 244) (script : Script) :
    CachedReferenceExecution.FastState 244 × ℕ :=
  let cached : CachedWordPairTable.Prepared := ⟨prior.store,prior.next,prior.registers.get .r3,0⟩
  let schedule := PreparedPayloadTrieCommands.intoCached script.commands cached
  let n := CachedWordPairTable.word script.count schedule.1
  (⟨n.store,n.next,⟨prior.registers.d,n.root,schedule.1.root,prior.registers.b⟩,
      prior.stack,0,prior.source⟩,
    schedule.2+n.operations+24)

theorem prepareRetained_eq (prior : CachedReferenceExecution.FastState 244) (script : Script) :
    let cached := prepareRetained prior script
    (cached.1.freeze,cached.2)=prepare prior.freeze script := by
  let before : CachedWordPairTable.Prepared := ⟨prior.store,prior.next,prior.registers.get .r3,0⟩
  let schedule := PreparedPayloadTrieCommands.intoCached script.commands before
  let expected := PreparedPayloadTrieCommands.into script.commands (seed prior.freeze .r3)
  let count := CachedWordPairTable.word script.count schedule.1
  have scheduleEq : (CachedWordPairTable.freeze schedule.1,schedule.2)=expected := by
    change (CachedWordPairTable.freeze schedule.1,schedule.2)=
      PreparedPayloadTrieCommands.into script.commands (CachedWordPairTable.freeze before)
    exact PreparedPayloadTrieCommands.intoCached_eq script.commands before
  have stateEq : CachedWordPairTable.freeze schedule.1=expected.1 := congrArg Prod.fst scheduleEq
  have countEq : CachedWordPairTable.freeze count=PackedWordPairTable.word script.count expected.1 := by
    unfold count
    rw [CachedWordPairTable.freeze_word,stateEq]
  let finish (p : PackedWordPairTable.Prepared × ℕ) (n : PackedWordPairTable.Prepared) : BitState 244 × ℕ :=
    (⟨n.heap,n.next,⟨prior.registers.d,n.root,p.1.root,prior.registers.b⟩,
        prior.stack,0,prior.source⟩,
      p.2+n.operations+24)
  change finish (CachedWordPairTable.freeze schedule.1,schedule.2) (CachedWordPairTable.freeze count)=_
  rw [scheduleEq,countEq]
  rfl

def prepareFromCache (prior : BitState 244) (script : Script) : CachedReferenceExecution.FastState 244 × ℕ :=
  prepareRetained (CachedReferenceExecution.FastState.ofReference prior) script

theorem prepareFromCache_eq (prior : BitState 244) (script : Script) :
    let cached := prepareFromCache prior script
    (cached.1.freeze,cached.2)=prepare prior script := by
  have prepared := prepareRetained_eq (CachedReferenceExecution.FastState.ofReference prior) script
  simpa only [prepareFromCache,CachedReferenceExecution.freeze_ofReference] using prepared

def records (prior : BitState 244) (script : Script) : ℕ := prior.records+cells script

theorem packed_fits (s : Store) (script : Script) (tape : Bits) :
    Fits (PreparedPayloadTrieArrayBatch.pack s script tape).1 := by
  let schedule := PreparedPayloadTrieCommands.into script.commands PackedWordPairTable.empty
  let typed := PreparedPayloadTrie.trieInto s.tree schedule.1
  let base := PackedWordPairTable.word s.next typed
  let count := PackedWordPairTable.word script.count base
  have ⟨sb,_,_,_,_⟩ :=
    PreparedPayloadTrieCommands.into_spec script.commands PackedWordPairTable.empty_bound
  have t := PreparedPayloadTrie.trie_spec s.tree sb
  have b := PackedWordPairTable.word_spec s.next t.bound
  have c := PackedWordPairTable.word_spec script.count b.bound
  have all := t.extension.trans (b.extension.trans c.extension)
  have frame : ∀ f ∈ ([] : List (Frame Bits 244)), f.saved.All (fun a => a.length ≤ count.heap.length) := by
    intro f found
    cases found
  exact ⟨c.bound.next_value,le_rfl,c.bound.next_width,c.bound.heap_bound,
    ⟨b.bound.root_width.trans c.extension.length_le,c.bound.root_width,sb.root_width.trans all.length_le,
      t.bound.root_width.trans (b.extension.trans c.extension).length_le⟩,frame⟩

/-- Paid metadata construction appends to the existing heap and uses the
exact raw trie and extent references returned by the previous batch. -/
theorem prepare_spec (prior : BitState 244) (script : Script)
    (fits : Fits prior) (s : Store)
    (extent : BoolList (eraseState prior).heap (eraseState prior).registers.d s.next)
    (trie : Trie (eraseState prior).heap (eraseState prior).registers.b s.tree) :
    let p := prepare prior script
    let h := records prior script
    Fits p.1 ∧ p.1.Bounded h h ∧ p.1.stack = prior.stack ∧ p.1.source = prior.source ∧
    PackedWordPairTable.Extends prior.heap p.1.heap ∧ p.1.heap.length ≤ prior.heap.length+cells script ∧
    BoolList (eraseState p.1).heap (eraseState p.1).registers.a s.next ∧
    BoolList (eraseState p.1).heap (eraseState p.1).registers.b script.count ∧
    Schedule (eraseState p.1).heap (eraseState p.1).registers.c script.commands ∧
    Trie (eraseState p.1).heap (eraseState p.1).registers.d s.tree ∧
    p.2 ≤ 64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25 := by
  let p := prepare prior script
  let h := records prior script
  let pack := PreparedPayloadTrieCommands.into script.commands (seed prior .r3)
  let qty := PackedWordPairTable.word script.count pack.1
  obtain ⟨ready,extended,size,stored,work⟩ :=
    PreparedPayloadTrieCommands.into_spec script.commands (ReusableAddressedHeap.seed_spec fits .r3)
  have n := PackedWordPairTable.word_spec script.count ready
  have whole := extended.trans n.extension
  have extentHeld := whole.word extent
  have trieHeld : Trie (eraseHeap qty.heap) (value prior.registers.b) s.tree := by
    obtain ⟨extra,shape⟩ := whole
    rw [shape,eraseHeap_append]
    exact PayloadTrieWriteProgram.trie_extend trie _
  have scheduleHeld : Schedule (eraseHeap qty.heap) (value pack.1.root) script.commands := by
    obtain ⟨extra,shape⟩ := n.extension
    rw [shape,eraseHeap_append]
    exact stored.extend _
  have space : qty.heap.length ≤ prior.heap.length+cells script := by
    change pack.1.heap.length ≤ prior.heap.length+7*PreparedPayloadTrieCommands.scriptSize script.commands+1 at size
    have exactLength : qty.heap.length = pack.1.heap.length+1+2*script.count.length := n.length
    rw [exactLength]
    unfold cells
    omega
  have registers : p.1.registers.All (fun address => address.length ≤ qty.heap.length) :=
    ⟨fits.2.2.2.2.1.2.2.2.trans whole.length_le,n.bound.root_width,
      ready.root_width.trans n.extension.length_le,fits.2.2.2.2.1.2.1.trans whole.length_le⟩
  have storedFrames : ∀ f ∈ p.1.stack, f.saved.All (fun address => address.length ≤ qty.heap.length) := by
    intro f loc
    exact (fits.2.2.2.2.2 f loc).mono fun _ old => old.trans whole.length_le
  have valid : Fits p.1 :=
    ⟨n.bound.next_value,le_rfl,n.bound.next_width,n.bound.heap_bound,registers,storedFrames⟩
  have count : p.1.records ≤ h := by
    change qty.heap.length+prior.stack.length+1 ≤ prior.records+cells script
    unfold State.records
    omega
  have addrCap : qty.heap.length ≤ h := by
    have had : qty.heap.length+prior.stack.length+1 ≤ h := count
    omega
  refine ⟨valid,valid.2.mono count addrCap,rfl,rfl,whole,space,
    extentHeld,n.representation,scheduleHeld,trieHeld,?_⟩
  have charge : qty.operations ≤ 64*h^3 := n.bound.charge.trans
    (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left addrCap 3))
  change pack.2 ≤ 18*PreparedPayloadTrieCommands.scriptSize script.commands+1 at work
  change pack.2+qty.operations+24 ≤ 64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25
  omega

/-- Extend and execute a second batch in the original physical heap. No
store migration or reconstruction of the represented trie is performed. -/
theorem run_exact_extent (prior : BitState 244) (s : Store) (legacy : BinaryPayloadStore.Store)
    (requests : List Request) (fits : Fits prior) (same : s.Represents legacy)
    (extent : BoolList (eraseState prior).heap (eraseState prior).registers.d s.next)
    (trie : Trie (eraseState prior).heap (eraseState prior).registers.b s.tree)
    (ready : Ready legacy (value legacy.next) requests) :
    let script := generate s.next (requests.map Part.ofRequest)
    let start := (prepare prior script).1
    let h := records prior script
    ∃ t charge out extra,
      t ≤ PayloadTrieReserveCommandProgram.stepBudget s script.commands script.count ∧
      extra.length ≤ cells script+PayloadTrieReserveCommandProgram.cellBudget s script.commands script.count ∧
      Run PayloadTrieReserveCommandProgram.program t charge start [] out ∧ out.heap = prior.heap++extra ∧
      Fits out ∧ out.source = prior.source ∧ (eraseState out).stack = (eraseState prior).stack ∧
      Trie (eraseState out).heap (eraseState prior).registers.b s.tree ∧
      (∃ updated reference, PayloadTrieReserveCommandProgram.OutputSpec (eraseState out) (some updated) ∧
        updated.Represents reference ∧
        BoolList (eraseState out).heap (eraseState out).registers.d reference.next ∧
        Stored reference (value legacy.next) requests ∧ value reference.next = value legacy.next+totalSpan requests ∧
        reference.next = (addCanonical legacy.next script.count).1 ∧
        ∀ q, q < value legacy.next ∨ value legacy.next+totalSpan requests ≤ q →
          BinaryPayloadStore.observe q reference.slots = BinaryPayloadStore.observe q legacy.slots) ∧
      (attempt PayloadTrieReserveCommandProgram.program out).result = none ∧
      script.work+(prepare prior script).2+charge+(attempt PayloadTrieReserveCommandProgram.program out).operations ≤
        script.work+64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25+completeBound 244 h h t := by
  let script := generate s.next (requests.map Part.ofRequest)
  let start := (prepare prior script).1
  obtain ⟨list,valueCount⟩ := PreparedPayloadTrieArrayBatch.generate_exact s.next requests
  have scriptEq : script.commands = PayloadTrieArrayBatch.commands s.next requests := list
  obtain ⟨valid,bounded,stack,tape,⟨prepended,heap⟩,heapSize,a,b,c,d,prep⟩ :=
    prepare_spec prior script fits s extent trie
  rw [scriptEq] at c
  have dense : (eraseState start).next = (eraseState start).heap.length := by
    simpa [eraseState,State.map,eraseHeap] using valid.1
  obtain ⟨t,charge,out,fresh,updated,reference,time,memory,ran,h1,tapeOut,stackOut,status,refined,
    earlier,newExtent,stored,finalSize,stable,halted,paid,canonical⟩ :=
    PayloadTrieArrayBatch.batch_bit_exact_extent s legacy requests script.count start same valueCount ready bounded rfl dense
      a b c d
  have spread : prepended.length ≤ cells script := by
    rw [heap,List.length_append] at heapSize
    omega
  have size : (prepended++fresh).length ≤ cells script+
      PayloadTrieReserveCommandProgram.cellBudget s script.commands script.count := by
    rw [List.length_append,scriptEq]
    omega
  have frames : (eraseState out).stack = (eraseState prior).stack := by
    rw [stackOut]
    exact congrArg (List.map (Frame.map value)) stack
  have resultHeap : out.heap = prior.heap++(prepended++fresh) := by
    rw [h1,heap,List.append_assoc]
  refine ⟨t,charge,out,prepended++fresh,?_,size,ran,resultHeap,ReusableAddressedHeap.run ran valid,
    tapeOut.trans tape,frames,earlier,⟨updated,reference,status,refined,newExtent,stored,finalSize,canonical,stable⟩,halted,?_⟩
  · rwa [scriptEq]
  · change script.work+(prepare prior script).2+charge+(attempt PayloadTrieReserveCommandProgram.program out).operations ≤
      script.work+64*(records prior script)^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25+
        completeBound 244 (records prior script) (records prior script) t
    omega

theorem run (prior : BitState 244) (s : Store) (legacy : BinaryPayloadStore.Store)
    (requests : List Request) (fits : Fits prior) (same : s.Represents legacy)
    (extent : BoolList (eraseState prior).heap (eraseState prior).registers.d s.next)
    (trie : Trie (eraseState prior).heap (eraseState prior).registers.b s.tree)
    (ready : Ready legacy (value legacy.next) requests) :
    let script := generate s.next (requests.map Part.ofRequest)
    let start := (prepare prior script).1
    let h := records prior script
    ∃ t charge out extra,
      t ≤ PayloadTrieReserveCommandProgram.stepBudget s script.commands script.count ∧
      extra.length ≤ cells script+PayloadTrieReserveCommandProgram.cellBudget s script.commands script.count ∧
      Run PayloadTrieReserveCommandProgram.program t charge start [] out ∧ out.heap = prior.heap++extra ∧
      Fits out ∧ out.source = prior.source ∧ (eraseState out).stack = (eraseState prior).stack ∧
      Trie (eraseState out).heap (eraseState prior).registers.b s.tree ∧
      (∃ updated reference, PayloadTrieReserveCommandProgram.OutputSpec (eraseState out) (some updated) ∧
        updated.Represents reference ∧
        BoolList (eraseState out).heap (eraseState out).registers.d reference.next ∧
        Stored reference (value legacy.next) requests ∧ value reference.next = value legacy.next+totalSpan requests ∧
        ∀ q, q < value legacy.next ∨ value legacy.next+totalSpan requests ≤ q →
          BinaryPayloadStore.observe q reference.slots = BinaryPayloadStore.observe q legacy.slots) ∧
      (attempt PayloadTrieReserveCommandProgram.program out).result = none ∧
      script.work+(prepare prior script).2+charge+(attempt PayloadTrieReserveCommandProgram.program out).operations ≤
        script.work+64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25+completeBound 244 h h t := by
  obtain ⟨t,charge,out,extra,steps,size,ran,heap,valid,tape,frames,oldRoot,
    ⟨updated,reference,status,refined,newExtent,stored,finalSize,_,stable⟩,halted,paid⟩ :=
    run_exact_extent prior s legacy requests fits same extent trie ready
  exact ⟨t,charge,out,extra,steps,size,ran,heap,valid,tape,frames,oldRoot,
    ⟨updated,reference,status,refined,newExtent,stored,finalSize,stable⟩,halted,paid⟩

end DirectedFlowCutGap.AddressedArrayContinuation
