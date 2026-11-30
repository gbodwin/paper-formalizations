import DirectedFlowCutGap.AddressedCompactAppend

/-! Read compact cache entries and their tail counters directly from the
reached trie. The same heap and root are reused for each query. -/
namespace DirectedFlowCutGap.AddressedCompactReadback

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open BooleanTableRead (BoolList)
open ReusableAddressedHeap (Fits)
open PackedBooleanConstructor (eraseHeap_append)
open PayloadTrieReadProgram (Trie)
open AddressedCompactAppend (Represents position record)

structure Ready (state : BitState 244) (typed : BinaryPayloadTrie.Store) : Prop where
  fits : Fits state
  extent : BoolList (eraseState state).heap (eraseState state).registers.d typed.next
  trie : Trie (eraseState state).heap (eraseState state).registers.b typed.tree

def query (state : BitState 244) (key : Bits) : Option (AddressedExecutionReadback.Result 244) :=
  let width := state.heap.length
  (AddressedExecutionReadback.readValue width state .r1 key).map fun got =>
    {got with operations := got.operations+4*width+6}

def queryBudget (h a : ℕ) : ℕ :=
  AddressedCachedHeapReadback.readBudget h h a+4*h+6

set_option maxHeartbeats 600000 in
theorem query_spec (prior : BitState 244) (typed : BinaryPayloadTrie.Store)
    (legacy : BinaryPayloadStore.Store) (key : Bits)
    (ready : Ready prior typed) (same : typed.Represents legacy) :
    ∃ got extra,
      query prior key=some got ∧ got.payload=BinaryPayloadStore.observe (value key) legacy.slots ∧
      Ready got.state typed ∧ got.state.heap=prior.heap++extra ∧ extra.length ≤ 2*key.length+1 ∧
      got.state.registers=prior.registers ∧ got.state.stack=prior.stack ∧ got.state.source=prior.source ∧
      got.operations ≤ queryBudget prior.heap.length key.length := by
  have fit := AddressedStoredWordBounds.lookup_width ready.trie (trim key).1
  rw [← BinaryPayloadTrie.read_key] at fit
  have cap : ((BinaryPayloadTrie.read typed key).1.getD []).length ≤ prior.heap.length := by
    simpa only [eraseState,State.map,eraseHeap,List.length_map] using fit
  obtain ⟨read,extra,t,done,answer,steps,heap,space,regs,stack,tape,fits,trie,paid⟩ :=
    AddressedExecutionReadback.readValue_spec prior .r1 key typed ready.fits ready.trie cap
  let got : AddressedExecutionReadback.Result 244 :=
    {read with operations := read.operations+4*prior.heap.length+6}
  have valueAt : (BinaryPayloadTrie.read typed key).1=BinaryPayloadStore.observe (value key) legacy.slots := by
    rw [same.2,BinaryPayloadStore.read_value]
  have held : BoolList (eraseState read.state).heap (eraseState read.state).registers.d typed.next := by
    change BoolList (eraseHeap read.state.heap) (value read.state.registers.d) typed.next
    rw [heap,regs,eraseHeap_append]
    exact PackedBooleanConstructor.boolList_extend ready.extent _
  have tree : Trie (eraseState read.state).heap (eraseState read.state).registers.b typed.tree := by
    rw [show (eraseState read.state).registers.b=(eraseState prior).registers.b from
      congrArg (fun state : Registers Bits => value state.b) regs]
    exact trie
  have limit : read.operations ≤ AddressedCachedHeapReadback.readBudget prior.heap.length prior.heap.length key.length := by
    apply paid.trans
    dsimp only [AddressedCachedHeapReadback.readBudget,AddressedPayloadObservation.heapLimit,
      completeBound,ImmutableReferenceSimulation.stepBound,runBound]
    gcongr
  exact ⟨got,extra,by simp only [query,done,Option.map_some,got],answer.trans valueAt,
    ⟨fits,held,tree⟩,heap,space,regs,stack,tape,Nat.add_le_add_right (Nat.add_le_add_right limit _) _⟩

structure Operands where
  state : BitState 244
  extent : Bits
  payload : Bits
  address : Bits
  operations : ℕ

def readOperands (prior : BitState 244) (length : Bits) : Option Operands :=
  (AddressedRetainedExtent.read prior).bind fun (extent,meter) =>
    let zero := isZero length
    if zero.1 then
      some ⟨prior,extent,[],[],meter+zero.2+8⟩
    else
      let addressKey := predecessor extent
      let payloadKey := predecessor addressKey.1
      (query prior payloadKey.1).bind fun payloadWord =>
        payloadWord.payload.bind fun payload =>
          (query payloadWord.state addressKey.1).bind fun addressWord =>
            addressWord.payload.map fun address =>
              ⟨addressWord.state,extent,payload,address,
                meter+zero.2+addressKey.2+payloadKey.2+payloadWord.operations+addressWord.operations+16⟩

private theorem predecessor_width (bits : Bits) : (predecessor bits).1.length≤bits.length := by
  rw [(predecessor_spec bits).2.1]
  exact Nat.size_le.mpr ((Nat.sub_le ..).trans_lt (value_lt bits))

private theorem queryBudget_mono {a b key cap : ℕ} (heap : a≤b) (inside : key≤cap) :
    queryBudget a key ≤ queryBudget b cap := by
  dsimp only [queryBudget,AddressedCachedHeapReadback.readBudget,completeBound,ImmutableReferenceSimulation.stepBound,runBound]
  gcongr

def operandBudget (h bits : ℕ) : ℕ := AddressedRetainedExtent.budget (h+1)+
  4*(bits+1)+64*(h+1)+queryBudget h h+queryBudget (3*h+1) h+16

set_option maxHeartbeats 1000000 in
theorem readOperands_exact (prior : BitState 244) (typed : BinaryPayloadTrie.Store)
    (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store) (base : ℕ) (length : Bits)
    (ready : Ready prior typed) (same : typed.Represents legacy) (rep : Represents cache legacy base)
    (size : value length=cache.cells.size) :
    ∃ got extra,
      readOperands prior length=some got ∧ got.extent=typed.next ∧ Ready got.state typed ∧
      got.payload=(cache.cellPrefix[cache.cells.size]?.getD 0).bits ∧
      got.address=(cache.countPrefix[cache.cells.size]?.getD 0).bits ∧
      got.state.heap=prior.heap++extra ∧ extra.length ≤ 4*typed.next.length+2 ∧
      got.state.registers=prior.registers ∧ got.state.stack=prior.stack ∧ got.state.source=prior.source ∧
      got.operations ≤ operandBudget prior.heap.length length.length := by
  let h := prior.heap.length
  obtain ⟨meter,readExtent,extentPaid⟩ := AddressedRetainedExtent.read_spec prior typed.next ready.fits ready.extent
  change meter ≤ AddressedRetainedExtent.budget (h+1) at extentPaid
  have zeroPaid := (isZero_spec length).2
  by_cases zero : (isZero length).1=true
  · have noCells : cache.cells.size=0 := size.symm.trans ((isZero_spec length).1.mp zero)
    have emptyPayload : cache.cellPrefix[0]?.getD 0 = 0 := by
      rw [cache.cell_spec 0 (Nat.zero_le _)]
      rfl
    have emptyAddress : cache.countPrefix[0]?.getD 0 = 0 := by
      rw [cache.count_spec 0 (Nat.zero_le _)]
      rfl
    let got : Operands := ⟨prior,typed.next,[],[],meter+(isZero length).2+8⟩
    refine ⟨got,[],?_,rfl,ready,?_,?_,(List.append_nil _).symm,by simp,rfl,rfl,rfl,?_⟩
    · simp only [readOperands,readExtent,Option.bind_some,zero,ite_true,got]
    · change []=(cache.cellPrefix[cache.cells.size]?.getD 0).bits
      rw [noCells,emptyPayload]
      rfl
    · change []=(cache.countPrefix[cache.cells.size]?.getD 0).bits
      rw [noCells,emptyAddress]
      rfl
    · change meter+(isZero length).2+8 ≤ operandBudget h length.length
      unfold operandBudget
      omega
  · let index := cache.cells.size-1
    let keyAddress := predecessor typed.next
    let keyPayload := predecessor keyAddress.1
    have active : 0<cache.cells.size := Nat.pos_of_ne_zero (fun empty => zero ((isZero_spec length).1.mpr (size.trans empty)))
    have inside : index<cache.cells.size := by unfold index; omega
    have current : index+1=cache.cells.size := by unfold index; omega
    have baseExtent : value typed.next=base+3*cache.cells.size := same.1 ▸ rep.extent
    have valueAddress : value keyAddress.1=position base index 2 := by
      change value (predecessor typed.next).1 = _
      rw [(predecessor_spec typed.next).1,baseExtent]
      change base+3*cache.cells.size-1=base+3*index+2
      omega
    have valuePayload : value keyPayload.1=position base index 1 := by
      change value (predecessor keyAddress.1).1 = _
      rw [(predecessor_spec keyAddress.1).1,valueAddress]
      change base+3*index+2-1=base+3*index+1
      omega
    obtain ⟨payload,added,gotPayload,loadedPayload,next,heap₁,space₁,reg₁,stack₁,tape₁,fee₁⟩ :=
      query_spec prior typed legacy keyPayload.1 ready same
    obtain ⟨address,further,gotAddress,loadedAddress,reached,heap₂,space₂,reg₂,stack₂,tape₂,fee₂⟩ :=
      query_spec payload.state typed legacy keyAddress.1 next same
    let payWord := (cache.cellPrefix[cache.cells.size]?.getD 0).bits
    let addrWord := (cache.countPrefix[cache.cells.size]?.getD 0).bits
    have payBits : payload.payload=some payWord := by
      rw [loadedPayload,valuePayload,rep.stored index inside 1]
      simp only [record,Fin.val_one,current,payWord]
    have addrBits : address.payload=some addrWord := by
      rw [loadedAddress,valueAddress,rep.stored index inside 2]
      change some (cache.countPrefix[index+1]?.getD 0).bits=some addrWord
      rw [current]
    let fees := meter+(isZero length).2+keyAddress.2+keyPayload.2+payload.operations+address.operations+16
    let got : Operands := ⟨address.state,typed.next,payWord,addrWord,fees⟩
    have addrWidth : keyAddress.1.length≤typed.next.length := predecessor_width typed.next
    have payWidth : keyPayload.1.length≤typed.next.length := (predecessor_width keyAddress.1).trans addrWidth
    have width : typed.next.length≤h := by
      have fit := (AddressedStoredWordBounds.length_lt ready.extent).le
      simpa only [eraseState,State.map,eraseHeap,List.length_map] using fit
    have stateBound : payload.state.heap.length≤3*h+1 := by
      rw [heap₁,List.length_append]
      change _+added.length≤3*prior.heap.length+1
      have p := payWidth.trans width
      omega
    have readPay : payload.operations ≤ queryBudget h h := fee₁.trans (queryBudget_mono le_rfl (payWidth.trans width))
    have readAddr : address.operations ≤ queryBudget (3*h+1) h := fee₂.trans (queryBudget_mono stateBound (addrWidth.trans width))
    have prev₁ := (predecessor_spec typed.next).2.2
    have prev₂ := (predecessor_spec keyAddress.1).2.2
    have rawPayload : query prior (predecessor (predecessor typed.next).1).1=some payload := gotPayload
    have rawAddress : query payload.state (predecessor typed.next).1=some address := gotAddress
    refine ⟨got,added++further,?_,rfl,reached,rfl,rfl,?_,?_,reg₂.trans reg₁,
      stack₂.trans stack₁,tape₂.trans tape₁,?_⟩
    · simp only [readOperands,readExtent,Option.bind_some,ite_eq_right zero,rawPayload,payBits,rawAddress,
        addrBits,Option.map_some,got,fees]
      rfl
    · rw [heap₂,heap₁,List.append_assoc]
    · rw [List.length_append]
      omega
    · change fees≤operandBudget h length.length
      unfold fees operandBudget
      change keyAddress.2≤32*(typed.next.length+1) at prev₁
      change keyPayload.2≤32*(keyAddress.1.length+1) at prev₂
      omega

theorem readOperands_spec (prior : BitState 244) (typed : BinaryPayloadTrie.Store)
    (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store) (base : ℕ) (length : Bits)
    (ready : Ready prior typed) (same : typed.Represents legacy) (rep : Represents cache legacy base)
    (size : value length=cache.cells.size) :
    ∃ got extra,
      readOperands prior length=some got ∧ got.extent=typed.next ∧ Ready got.state typed ∧
      value got.payload=cache.cellPrefix[cache.cells.size]?.getD 0 ∧
      value got.address=cache.countPrefix[cache.cells.size]?.getD 0 ∧
      got.state.heap=prior.heap++extra ∧ extra.length ≤ 4*typed.next.length+2 ∧
      got.state.registers=prior.registers ∧ got.state.stack=prior.stack ∧ got.state.source=prior.source ∧
      got.operations ≤ operandBudget prior.heap.length length.length := by
  obtain ⟨got,extra,ran,extent,reached,payload,address,heap,space,regs,stack,tape,fee⟩ :=
    readOperands_exact prior typed legacy cache base length ready same rep size
  refine ⟨got,extra,ran,extent,reached,?_,?_,heap,space,regs,stack,tape,fee⟩
  · simpa only [value_bits] using congrArg value payload
  · simpa only [value_bits] using congrArg value address

end DirectedFlowCutGap.AddressedCompactReadback
