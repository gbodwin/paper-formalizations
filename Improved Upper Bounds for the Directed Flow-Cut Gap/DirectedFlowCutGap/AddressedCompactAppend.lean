import DirectedFlowCutGap.AddressedCachedHeapOperands
import DirectedFlowCutGap.AddressedCachedAllocation

/-!
The cell and both cumulative counters for logical index `i` occupy one
three-word record. Appending reserves just three slots and preserves the
addresses of every old cell and counter.
-/

namespace DirectedFlowCutGap.AddressedCompactAppend

open BinaryArithmetic ImmutableReferenceSimulation
open BinaryPayloadStore (Store Slot observe)
open PayloadTrieCommands (referenceRun)
open ImmutableReferenceTerminal (attempt completeBound)
open BooleanTableRead (BoolList)
open PayloadTrieReadProgram (Trie)
open ReusableAddressedHeap (Fits)

def position (base i : ℕ) (field : Fin 3) : ℕ := base+3*i+field.val

def record (cache : CachedReferenceHeap.Store) (i : ℕ) (field : Fin 3) : Bits :=
  match field.val with
  | 0 => (cache.cells[i]?.map AddressedCachedHeapAppend.encodeCell).getD []
  | 1 => (cache.cellPrefix[i+1]?.getD 0).bits
  | _ => (cache.countPrefix[i+1]?.getD 0).bits

structure Represents (cache : CachedReferenceHeap.Store) (legacy : Store) (base : ℕ) : Prop where
  extent : value legacy.next=base+3*cache.cells.size
  stored : ∀ i < cache.cells.size, ∀ field,
    observe (position base i field) legacy.slots=some (record cache i field)

theorem empty (legacy : Store) (base : ℕ) (atBase : value legacy.next=base) :
    Represents CachedReferenceHeap.empty legacy base := by
  exact ⟨by simpa [CachedReferenceHeap.empty],by simp [CachedReferenceHeap.empty]⟩

def plan (extent length payload address : Bits) (cell : Cell Bits) : PreparedPayloadTrieArrayBatch.Script :=
  let one := addCanonical extent [true]
  let two := addCanonical one.1 [true]
  let data := AddressedCachedHeapAppend.encodeCellPaid cell
  let counters := AddressedCachedHeapOperands.update length payload address cell
  ⟨[.write extent data.1,.write one.1 counters.1.1,.write two.1 counters.1.2],
    [true,true],one.2+two.2+data.2+counters.2+16⟩

private def newStore (legacy : Store) (data payload address : Bits) : Store :=
  let reserved := (BinaryPayloadStore.allocate legacy [true,true]).1.1
  let one := (addCanonical legacy.next [true]).1
  let two := (addCanonical one [true]).1
  ⟨reserved.next,⟨two,address⟩::⟨one,payload⟩::⟨legacy.next,data⟩::legacy.slots⟩

private theorem extent_value (legacy : Store) (data payload address : Bits) :
    value (newStore legacy data payload address).next=value legacy.next+3 := by
  exact (BinaryPayloadStore.allocate_value legacy [true,true]).1

private theorem observed (legacy : Store) (data payload address : Bits) (q : ℕ) :
    observe q (newStore legacy data payload address).slots =
      if q=value legacy.next then some data
      else if q=value legacy.next+1 then some payload
      else if q=value legacy.next+2 then some address
      else observe q legacy.slots := by
  have one := (canonical_values legacy.next [true]).1
  have two : value (addCanonical (addCanonical legacy.next [true]).1 [true]).1 = value legacy.next+2 := by
    rw [(canonical_values (addCanonical legacy.next [true]).1 [true]).1,one]
    rfl
  change _ = value legacy.next+1 at one
  simp only [newStore,observe,two,one]
  split_ifs <;> first | rfl | omega

private theorem writes_exact (legacy : Store) (base length payload address : Bits) (cell : Cell Bits)
    (eq : base=legacy.next) :
    let script := plan base length payload address cell
    let data := AddressedCachedHeapAppend.encodeCellPaid cell
    let counters := AddressedCachedHeapOperands.update length payload address cell
    referenceRun script.commands (BinaryPayloadStore.allocate legacy script.count).1.1 =
      some (newStore legacy data.1 counters.1.1 counters.1.2) := by
  subst base
  let one := (addCanonical legacy.next [true]).1
  let two := (addCanonical one [true]).1
  let reserve := (BinaryPayloadStore.allocate legacy [true,true]).1.1
  have extend : value reserve.next=value legacy.next+3 := (BinaryPayloadStore.allocate_value ..).1
  have slots : reserve.slots=legacy.slots := (BinaryPayloadStore.allocate_value ..).2.1
  have first : value one=value legacy.next+1 := (canonical_values ..).1
  have second : value two=value legacy.next+2 := by
    show value (addCanonical one [true]).1 = _
    rw [(canonical_values one [true]).1,first]
    rfl
  have here : value legacy.next<value reserve.next := by omega
  have inc : value one<value reserve.next := by omega
  have last : value two<value reserve.next := by omega
  dsimp only [reserve,one,two] at here inc last slots
  simp only [plan,referenceRun,PayloadTrieCommands.referenceStep,BinaryPayloadStore.write_value,
    here,inc,last,ite_true,Option.bind_some,newStore,slots]

theorem preserves_old (legacy : Store) (data payload address : Bits) (q : ℕ)
    (old : q<value legacy.next ∨ value legacy.next+3≤q) :
    observe q (newStore legacy data payload address).slots=observe q legacy.slots := by
  rw [observed]
  split_ifs <;> first | rfl | omega

private theorem record_old (cache : CachedReferenceHeap.Store) (cell : Cell Bits) (i : ℕ)
    (inside : i < cache.cells.size) (field : Fin 3) :
    record (CachedReferenceHeap.append cache cell).1 i field = record cache i field := by
  let next := (CachedReferenceHeap.append cache cell).1
  have cells : next.cells=cache.cells.push cell := rfl
  have payload : next.cellPrefix=cache.cellPrefix.push (CachedHeapCopies.payloadAfter cache cell) := rfl
  have address : next.countPrefix=cache.countPrefix.push (CachedHeapCopies.addressAfter cache) := rfl
  have payInside : i+1<cache.cellPrefix.size := cache.cell_size ▸ Nat.succ_lt_succ inside
  have addrInside : i+1<cache.countPrefix.size := cache.count_size ▸ Nat.succ_lt_succ inside
  change record next i field=record cache i field
  simp only [record,cells,payload,address,Array.getElem?_push_lt inside,
    Array.getElem?_push_lt payInside,Array.getElem?_push_lt addrInside,
    Array.getElem?_eq_getElem inside,Array.getElem?_eq_getElem payInside,Array.getElem?_eq_getElem addrInside]

private theorem record_new (cache : CachedReferenceHeap.Store) (cell : Cell Bits) (field : Fin 3) :
    record (CachedReferenceHeap.append cache cell).1 cache.cells.size field =
      match field.val with
      | 0 => AddressedCachedHeapAppend.encodeCell cell
      | 1 => (CachedBinaryAppend.counters cache cell).payload.bits
      | _ => (CachedBinaryAppend.counters cache cell).addresses.bits := by
  let next := (CachedReferenceHeap.append cache cell).1
  have cells : next.cells=cache.cells.push cell := rfl
  have payload : next.cellPrefix=cache.cellPrefix.push (CachedHeapCopies.payloadAfter cache cell) := rfl
  have address : next.countPrefix=cache.countPrefix.push (CachedHeapCopies.addressAfter cache) := rfl
  obtain ⟨paid,counted,_⟩ := CachedBinaryAppend.counter_values cache cell
  have indexedPayload := Array.getElem?_push_size (xs := cache.cellPrefix) (x := CachedHeapCopies.payloadAfter cache cell)
  have indexedAddress := Array.getElem?_push_size (xs := cache.countPrefix) (x := CachedHeapCopies.addressAfter cache)
  rw [cache.cell_size] at indexedPayload
  rw [cache.count_size] at indexedAddress
  change record next cache.cells.size field = _
  simp only [record,cells,payload,address,Array.getElem?_push_size,
    indexedPayload,indexedAddress,Option.map_some,Option.getD_some,paid,counted]

theorem plan_refines (cache : CachedReferenceHeap.Store) (cell : Cell Bits) (legacy : Store) (base : ℕ)
    (before : Represents cache legacy base) (length payload address : Bits)
    (size : value length=cache.cells.size)
    (paid : value payload=cache.cellPrefix[cache.cells.size]?.getD 0)
    (counted : value address=cache.countPrefix[cache.cells.size]?.getD 0) :
    let script := plan legacy.next length payload address cell
    ∃ next, referenceRun script.commands (BinaryPayloadStore.allocate legacy script.count).1.1 = some next ∧
      Represents (CachedReferenceHeap.append cache cell).1 next base ∧
      next.next=(addCanonical legacy.next [true,true]).1 ∧
      (∀ q, q<value legacy.next ∨ value legacy.next+3≤q → observe q next.slots=observe q legacy.slots) := by
  dsimp only
  let data := AddressedCachedHeapAppend.encodeCellPaid cell
  let counters := AddressedCachedHeapOperands.update length payload address cell
  let next := newStore legacy data.1 counters.1.1 counters.1.2
  let updated := (CachedReferenceHeap.append cache cell).1
  have dimension : updated.cells.size=cache.cells.size+1 := Array.size_push ..
  have written : referenceRun (plan legacy.next length payload address cell).commands
      (BinaryPayloadStore.allocate legacy (plan legacy.next length payload address cell).count).1.1 = some next :=
    writes_exact legacy legacy.next length payload address cell rfl
  have bound := before.extent
  refine ⟨next,written,⟨?_,?_⟩,rfl,preserves_old _ _ _ _⟩
  · change value (newStore legacy data.1 counters.1.1 counters.1.2).next=base+3*updated.cells.size
    rw [extent_value,dimension,bound]
    omega
  · intro i range field
    have fieldRange : field.val<3 := field.isLt
    change i<updated.cells.size at range
    change observe (position base i field) next.slots=some (record updated i field)
    by_cases inside : i<cache.cells.size
    · have old : position base i field < value legacy.next := by unfold position; omega
      rw [preserves_old _ _ _ _ _ (Or.inl old),record_old cache cell i inside]
      exact before.stored i inside field
    · have atEnd : i=cache.cells.size := by omega
      subst i
      have computed := AddressedCachedHeapOperands.update_exact cache cell length payload address size paid counted
      have dataEq : data.1=AddressedCachedHeapAppend.encodeCell cell := (AddressedCachedHeapAppend.encode_paid cell).1
      have payEq : counters.1.1=(CachedBinaryAppend.counters cache cell).payload.bits := congrArg Prod.fst computed
      have addrEq : counters.1.2=(CachedBinaryAppend.counters cache cell).addresses.bits := congrArg Prod.snd computed
      rw [observed, record_new cache cell field]
      simp only [position,← bound,dataEq,payEq,addrEq]
      fin_cases field <;> simp

structure Result where
  state : BitState 244
  operations : ℕ

def finishRun (work preparation fuel : ℕ) :
    Option (AddressedExecutionReadback.Execution 244) → Option Result
  | none => none
  | some out => if out.state.pc=137 then some ⟨out.state,work+preparation+fuel+out.operations+12⟩ else none

def run (prior : BitState 244) (extent length payload address : Bits) (cell : Cell Bits) : Option Result :=
  let script := plan extent length payload address cell
  let start := AddressedArrayContinuation.prepare prior script
  let fuel := AddressedCachedAllocation.fuelPlan extent script
  finishRun script.work start.2 fuel.2
    (AddressedExecutionReadback.execute PayloadTrieReserveCommandProgram.program fuel.1 start.1)

private def runFromCache (prior : BitState 244) (extent length payload address : Bits) (cell : Cell Bits) : Option Result :=
  let script := plan extent length payload address cell
  let start := AddressedArrayContinuation.prepareFromCache prior script
  let fuel := AddressedCachedAllocation.fuelPlan extent script
  finishRun script.work start.2 fuel.2
    (AddressedExecutionReadback.executeFromCache PayloadTrieReserveCommandProgram.program fuel.1 start.1)

/-- The command-table encoder and actual reserve program share one prefix cache.
The native replacement preserves the whole reached heap and payment. -/
@[csimp] theorem run_compiler_eq : @run = @runFromCache := by
  funext prior extent length payload address cell
  simp only [runFromCache,AddressedExecutionReadback.executeFromCache_eq]
  let script := plan extent length payload address cell
  let fuel := AddressedCachedAllocation.fuelPlan extent script
  let finish (start : BitState 244 × ℕ) := finishRun script.work start.2 fuel.2
    (AddressedExecutionReadback.execute PayloadTrieReserveCommandProgram.program fuel.1 start.1)
  exact (congrArg finish (AddressedArrayContinuation.prepareFromCache_eq prior script)).symm

set_option maxHeartbeats 1000000 in
theorem run_exact_spec (prior : BitState 244) (typed : BinaryPayloadTrie.Store) (legacy : Store)
    (cache : CachedReferenceHeap.Store) (base : ℕ) (length payload address : Bits) (cell : Cell Bits)
    (fits : Fits prior) (same : typed.Represents legacy)
    (extent : BoolList (eraseState prior).heap (eraseState prior).registers.d typed.next)
    (trie : Trie (eraseState prior).heap (eraseState prior).registers.b typed.tree)
    (before : Represents cache legacy base) (size : value length=cache.cells.size)
    (paid : value payload=cache.cellPrefix[cache.cells.size]?.getD 0)
    (counted : value address=cache.countPrefix[cache.cells.size]?.getD 0) :
    let script := plan typed.next length payload address cell
    let h := AddressedArrayContinuation.records prior script
    let fuel := (AddressedCachedAllocation.fuelPlan typed.next script).1
    ∃ (result : Result) (reference : Store) (updated : BinaryPayloadTrie.Store) (extra : Heap) (t : ℕ),
      run prior typed.next length payload address cell=some result ∧
      Fits result.state ∧ result.state.heap=prior.heap++extra ∧ result.state.source=prior.source ∧
      (eraseState result.state).stack=(eraseState prior).stack ∧
      Represents (CachedReferenceHeap.append cache cell).1 reference base ∧
      updated.Represents reference ∧
      Trie (eraseState result.state).heap (eraseState result.state).registers.b updated.tree ∧
      Trie (eraseState result.state).heap (eraseState prior).registers.b typed.tree ∧
      BoolList (eraseState result.state).heap (eraseState result.state).registers.d reference.next ∧
      value reference.next=value legacy.next+3 ∧
      reference.next=(addCanonical legacy.next [true,true]).1 ∧
      (∀ q, q<value legacy.next ∨ value legacy.next+3≤q → observe q reference.slots=observe q legacy.slots) ∧
      extra.length ≤ AddressedArrayContinuation.cells script+
        PayloadTrieReserveCommandProgram.cellBudget typed script.commands script.count ∧
      t ≤ fuel ∧ result.operations ≤ script.work+64*h^3+
        18*PreparedPayloadTrieCommands.scriptSize script.commands+25+
        completeBound 244 h h t+24*(fuel+1)+8*(t+1)+12 := by
  dsimp only
  let script := plan typed.next length payload address cell
  let start := AddressedArrayContinuation.prepare prior script
  let fuel := AddressedCachedAllocation.fuelPlan typed.next script
  let h := AddressedArrayContinuation.records prior script
  obtain ⟨reference,expected,represented,extentBits,outside⟩ :=
    plan_refines cache cell legacy base before length payload address size paid counted
  have referenceRun : PayloadTrieCommands.referenceRun script.commands
      (BinaryPayloadStore.allocate legacy script.count).1.1=some reference := by
    simpa only [script,same.1] using expected
  obtain ⟨valid,bounded,frames,tape,⟨prepared,extension⟩,maxCells,p1,p2,p3,p4,meter⟩ :=
    AddressedArrayContinuation.prepare_spec prior script fits typed extent trie
  have dense : (eraseState start.1).next=(eraseState start.1).heap.length := by
    simpa [eraseState,State.map,eraseHeap] using valid.1
  obtain ⟨t,fee,out,fresh,steps,space,trace,heap,cursor,stack,suffix,answer,_,newExtent,oldTree,halt,charge⟩ :=
    PayloadTrieReserveCommandProgram.reserve_run_bit typed script.commands script.count start.1
      bounded rfl dense p1 p2 p3 p4
  have actual := PayloadTrieReserveCommandProgram.matches_reference same answer
  rw [referenceRun] at actual
  obtain ⟨updated,related,pc,root⟩ := actual
  have stopped : out.pc=137 := pc
  have enough : t ≤ fuel.1 := steps.trans (AddressedCachedAllocation.fuelPlan_enough typed script)
  have reached := AddressedExecutionReadback.execute_exact trace halt fuel.1 enough
  let cost := script.work+start.2+fuel.2+
    (fee+(attempt PayloadTrieReserveCommandProgram.program out).operations+8*(t+1))+12
  let result : Result := ⟨out,cost⟩
  have oldFrames : (eraseState out).stack=(eraseState prior).stack :=
    stack.trans (congrArg (List.map (Frame.map value)) frames)
  have sameExtent : (BinaryPayloadTrie.allocate typed script.count).1.1.next=reference.next := by
    rw [extentBits]
    change (addCanonical typed.next [true,true]).1 = _
    rw [same.1]
  have extentValue : value reference.next=value legacy.next+3 := by
    rw [extentBits,(canonical_values legacy.next [true,true]).1]
    rfl
  have setupSize : prepared.length ≤ AddressedArrayContinuation.cells script := by
    rw [extension,List.length_append] at maxCells
    omega
  have totalHeap : out.heap=prior.heap++(prepared++fresh) := by rw [heap,extension,List.append_assoc]
  refine ⟨result,reference,updated,prepared++fresh,t,?_,ReusableAddressedHeap.run trace valid,totalHeap,
    suffix.trans tape,oldFrames,represented,related,root,?_,sameExtent ▸ newExtent,extentValue,extentBits,outside,?_,enough,?_⟩
  · simp only [run,finishRun,← show script = plan typed.next length payload address cell from rfl,
      ← show start = AddressedArrayContinuation.prepare prior script from rfl,
      ← show fuel = AddressedCachedAllocation.fuelPlan typed.next script from rfl,
      reached,stopped,ite_true,List.length_nil,Nat.mul_zero,Nat.add_zero,result,cost]
  · change Trie (eraseState out).heap (value prior.registers.b) typed.tree
    exact oldTree
  · exact List.length_append .. ▸ Nat.add_le_add setupSize space
  · have extra := AddressedCachedAllocation.fuelPlan_paid typed.next script
    change cost ≤ script.work+64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25+
      completeBound 244 h h t+24*(fuel.1+1)+8*(t+1)+12
    change start.2 ≤ 64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25 at meter
    change fee+(attempt PayloadTrieReserveCommandProgram.program out).operations ≤ completeBound 244 h h t at charge
    change fuel.2 ≤ 24*(fuel.1+1) at extra
    dsimp only [cost]
    omega

theorem run_spec (prior : BitState 244) (typed : BinaryPayloadTrie.Store) (legacy : Store)
    (cache : CachedReferenceHeap.Store) (base : ℕ) (length payload address : Bits) (cell : Cell Bits)
    (fits : Fits prior) (same : typed.Represents legacy)
    (extent : BoolList (eraseState prior).heap (eraseState prior).registers.d typed.next)
    (trie : Trie (eraseState prior).heap (eraseState prior).registers.b typed.tree)
    (before : Represents cache legacy base) (size : value length=cache.cells.size)
    (paid : value payload=cache.cellPrefix[cache.cells.size]?.getD 0)
    (counted : value address=cache.countPrefix[cache.cells.size]?.getD 0) :
    let script := plan typed.next length payload address cell
    let h := AddressedArrayContinuation.records prior script
    let fuel := (AddressedCachedAllocation.fuelPlan typed.next script).1
    ∃ (result : Result) (reference : Store) (updated : BinaryPayloadTrie.Store) (extra : Heap) (t : ℕ),
      run prior typed.next length payload address cell=some result ∧
      Fits result.state ∧ result.state.heap=prior.heap++extra ∧ result.state.source=prior.source ∧
      (eraseState result.state).stack=(eraseState prior).stack ∧
      Represents (CachedReferenceHeap.append cache cell).1 reference base ∧
      updated.Represents reference ∧
      Trie (eraseState result.state).heap (eraseState result.state).registers.b updated.tree ∧
      Trie (eraseState result.state).heap (eraseState prior).registers.b typed.tree ∧
      BoolList (eraseState result.state).heap (eraseState result.state).registers.d reference.next ∧
      value reference.next=value legacy.next+3 ∧
      (∀ q, q<value legacy.next ∨ value legacy.next+3≤q → observe q reference.slots=observe q legacy.slots) ∧
      extra.length ≤ AddressedArrayContinuation.cells script+
        PayloadTrieReserveCommandProgram.cellBudget typed script.commands script.count ∧
      t ≤ fuel ∧ result.operations ≤ script.work+64*h^3+
        18*PreparedPayloadTrieCommands.scriptSize script.commands+25+
        completeBound 244 h h t+24*(fuel+1)+8*(t+1)+12 := by
  obtain ⟨result,reference,updated,extra,t,ran,ready,heap,tape,stack,rep,related,root,oldRoot,extent,dimension,
    _,outside,space,steps,work⟩ := run_exact_spec prior typed legacy cache base length payload address
      cell fits same extent trie before size paid counted
  exact ⟨result,reference,updated,extra,t,ran,ready,heap,tape,stack,rep,related,root,oldRoot,extent,
    dimension,outside,space,steps,work⟩

end DirectedFlowCutGap.AddressedCompactAppend
