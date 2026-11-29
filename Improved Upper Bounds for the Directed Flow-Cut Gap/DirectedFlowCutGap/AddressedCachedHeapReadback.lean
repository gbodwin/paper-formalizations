import DirectedFlowCutGap.AddressedCachedHeapOperands
import DirectedFlowCutGap.AddressedExecutionReadback

/-! Three actual reads feed the counter arithmetic for the next cache append.
The read path uses the live trie and no supplied typed cache at runtime. -/
namespace DirectedFlowCutGap.AddressedCachedHeapReadback

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PayloadTrieReadProgram (Trie)
open AddressedCachedHeapOperands (counterKeys keyWidth update scalarBudget)
open AddressedExecutionReadback (readValue)
open ReusableAddressedHeap (Fits)

structure Readback (C : ℕ) where
  state : BitState C
  size : ℕ
  words : Bits × Bits
  operations : ℕ

def read {C : ℕ} (width : ℕ) (prior : BitState C) (root : Reg) (base : Bits) (cell : Cell Bits) :
    Option (Readback C) := do
  let header ← readValue width prior root base
  let size ← header.payload
  let n := DirectNaturalView.decode size
  let a := counterKeys base n.1
  let payload ← readValue width header.state root a.1.1
  let p ← payload.payload
  let addresses ← readValue width payload.state root a.1.2
  let q ← addresses.payload
  let updated := update size p q cell
  return ⟨addresses.state,n.1,updated.1,
    header.operations+n.2+a.2+payload.operations+addresses.operations+updated.2+40⟩

def readBudget (heap word key : ℕ) : ℕ :=
  let h := heap+2*key+2
  let fuel := 7*key+4*word+6
  64*h^3+8*key+33+completeBound 19 h h fuel+8*(word+fuel+1)

private theorem bound_mono {heap maxHeap word key maxKey : ℕ} (h : heap ≤ maxHeap) (k : key ≤ maxKey) :
    readBudget heap word key ≤ readBudget maxHeap word maxKey := by
  dsimp only [readBudget,completeBound,ImmutableReferenceSimulation.stepBound,runBound]
  gcongr

private theorem present {C W : ℕ} (input : BitState C) (root : Reg) (key bits : Bits)
    (typed : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (fits : Fits input)
    (data : Trie (eraseState input).heap ((eraseState input).registers.get root) typed.tree)
    (same : typed.Represents legacy) (stored : BinaryPayloadStore.observe (value key) legacy.slots = some bits)
    (width : bits.length ≤ W) :
    ∃ result extra, readValue W input root key = some result ∧ result.payload = some bits ∧
      result.state.heap = input.heap++extra ∧ extra.length ≤ 2*key.length+1 ∧
      result.state.registers = input.registers ∧ result.state.stack = input.stack ∧
      result.state.source = input.source ∧ Fits result.state ∧
      Trie (eraseState result.state).heap ((eraseState input).registers.get root) typed.tree ∧
      result.operations ≤ readBudget input.heap.length W key.length := by
  have answer : (BinaryPayloadTrie.read typed key).1 = some bits := by
    rw [same.2,BinaryPayloadStore.read_value,stored]
  have getWidth : ((BinaryPayloadTrie.read typed key).1.getD []).length ≤ W := by
    rw [answer]
    exact width
  have got := AddressedExecutionReadback.readValue_spec input root key typed fits data getWidth
  rw [answer] at got
  obtain ⟨out,extra,t,ran,read,steps,heap,space,registers,stack,tape,valid,trie,cost⟩ := got
  refine ⟨out,extra,ran,read,heap,space,registers,stack,tape,valid,trie,cost.trans ?_⟩
  dsimp only [readBudget,AddressedPayloadObservation.heapLimit,completeBound,ImmutableReferenceSimulation.stepBound,runBound]
  gcongr

/-- The executable reads the old size and both counters, then computes the
exact new counter words. Fuel uses a bound on the widths of the three
literal operands. Every key is appended to the current heap, and the current
registers, caller and unread source survive all three reads. -/
theorem read_spec {C W B : ℕ} (prior : BitState C) (root : Reg) (base : Bits) (cell : Cell Bits)
    (s : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (fits : Fits prior) (data : Trie (eraseState prior).heap ((eraseState prior).registers.get root) s.tree)
    (same : s.Represents legacy) (layout : AddressedCachedHeapAppend.Represents cache legacy (value base))
    (cWidth : cell.Bounded B)
    (lengthWidth : (PreparedLegacyReserveBlock.encodeCount cache.cells.size).1.length ≤ W)
    (payloadWidth : (cache.cellPrefix[cache.cells.size]?.getD 0).bits.length ≤ W)
    (addressWidth : (cache.countPrefix[cache.cells.size]?.getD 0).bits.length ≤ W) :
    let k := keyWidth base cache.cells.size
    ∃ result extra, read W prior root base cell = some result ∧ result.size = cache.cells.size ∧
      result.words = ((CachedBinaryAppend.counters cache cell).payload.bits,
        (CachedBinaryAppend.counters cache cell).addresses.bits) ∧
      result.state.heap = prior.heap++extra ∧ extra.length ≤ 6*k+3 ∧
      result.state.registers = prior.registers ∧ result.state.stack = prior.stack ∧
      result.state.source = prior.source ∧ Fits result.state ∧
      Trie (eraseState result.state).heap ((eraseState prior).registers.get root) s.tree ∧
      result.operations ≤ 3*readBudget (prior.heap.length+6*k+3) W k+
        16*(W+1)^2+(16*(k+1)^2+192*(k+2)+32)+scalarBudget W B+40 := by
  let n := cache.cells.size
  let digit := (PreparedLegacyReserveBlock.encodeCount n).1
  let p := (cache.cellPrefix[n]?.getD 0).bits
  let q := (cache.countPrefix[n]?.getD 0).bits
  let k := keyWidth base n
  let keys := counterKeys base n
  let h := prior.heap.length+6*k+3
  let updated := update digit p q cell
  have baseSize : base.length ≤ k := by unfold k keyWidth; omega
  have ⟨pWidth,qWidth,keysFee⟩ := AddressedCachedHeapOperands.keys_paid base n
  change keys.1.1.length ≤ k at pWidth
  change keys.1.2.length ≤ k at qWidth
  change keys.2 ≤ 16*(k+1)^2+192*(k+2)+32 at keysFee
  have decoded : (DirectNaturalView.decode digit).1 = n :=
    (PreparedLegacyReserveBlock.encodeCount_spec n).1
  change digit.length ≤ W at lengthWidth
  have decodedFee : (DirectNaturalView.decode digit).2 ≤ 16*(W+1)^2 := by
    rw [DirectNaturalView.decode_eq]
    exact (BinaryNaturalView.decode_paid digit).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
  have ⟨sizeAt,pAt,qAt⟩ := AddressedCachedHeapOperands.positions base legacy cache layout
  obtain ⟨head,e₁,ranHead,seenHead,heapHead,lenHead,rHead,sHead,tHead,okHead,rootHead,feeHead⟩ :=
    present prior root base digit s legacy fits data same sizeAt lengthWidth
  have extHead : (eraseState head.state).registers = (eraseState prior).registers :=
    congrArg (Registers.map value) rHead
  have onHead : Trie (eraseState head.state).heap ((eraseState head.state).registers.get root) s.tree := by
    rw [extHead]
    exact rootHead
  obtain ⟨payload,e₂,ranP,seenP,heapP,lenP,rP,sP,tP,okP,rootP,feeP⟩ :=
    present head.state root keys.1.1 p s legacy okHead onHead same pAt payloadWidth
  have extP : (eraseState payload.state).registers = (eraseState head.state).registers :=
    congrArg (Registers.map value) rP
  have onPayload : Trie (eraseState payload.state).heap ((eraseState payload.state).registers.get root) s.tree := by
    rw [extP]
    exact rootP
  obtain ⟨addresses,e₃,ranQ,seenQ,heapQ,lenQ,rQ,sQ,tQ,okQ,rootQ,feeQ⟩ :=
    present payload.state root keys.1.2 q s legacy okP onPayload same qAt addressWidth
  rw [extP,extHead] at rootQ
  have limitHead : head.state.heap.length ≤ h := by
    rw [heapHead,List.length_append]
    unfold h
    omega
  have limitP : payload.state.heap.length ≤ h := by
    rw [heapP,heapHead,List.length_append,List.length_append]
    unfold h
    omega
  have firstFee := feeHead.trans (bound_mono (word:=W) (show prior.heap.length ≤ h by unfold h; omega) baseSize)
  have secondFee := feeP.trans (bound_mono (word:=W) limitHead pWidth)
  have thirdFee := feeQ.trans (bound_mono (word:=W) limitP qWidth)
  have scalarFee : updated.2 ≤ scalarBudget W B :=
    AddressedCachedHeapOperands.update_paid digit p q cell lengthWidth payloadWidth addressWidth cWidth
  have result := AddressedCachedHeapOperands.update_exact cache cell digit p q decoded
    (value_bits _) (value_bits _)
  let allFee := head.operations+(DirectNaturalView.decode digit).2+keys.2+payload.operations+
    addresses.operations+updated.2+40
  refine ⟨⟨addresses.state,n,updated.1,allFee⟩,e₁++e₂++e₃,?_,rfl,result,?_,?_,
    rQ.trans (rP.trans rHead),sQ.trans (sP.trans sHead),tQ.trans (tP.trans tHead),okQ,rootQ,?_⟩
  · simp [read,ranHead,seenHead,decoded,ranP,seenP,ranQ,seenQ,keys,updated,allFee]
  · simp only [heapQ,heapP,heapHead,List.append_assoc]
  · change (e₁++e₂++e₃).length ≤ 6*k+3
    simp only [List.length_append]
    omega
  · change allFee ≤ 3*readBudget h W k+
      16*(W+1)^2+(16*(k+1)^2+192*(k+2)+32)+scalarBudget W B+40
    unfold allFee
    omega

end DirectedFlowCutGap.AddressedCachedHeapReadback
