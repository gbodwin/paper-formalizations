import DirectedFlowCutGap.AddressedPayloadObservation
import DirectedFlowCutGap.AddressedCachedHeapAppend

/-! Read a contiguous cache's size and last cumulative counter words from
the live trie. These reads use the prepared binary keys and exact payloads. -/
namespace DirectedFlowCutGap.AddressedCachedHeapOperands

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PayloadTrieReadProgram (Trie)
open ReusableAddressedHeap (Fits)
open BinaryPayloadStore (observe)

def counterKeys (base : Bits) (size : ℕ) : (Bits × Bits) × ℕ :=
  let n := DirectNaturalView.encode size
  let double := addCanonical n.1 n.1
  let triple := addCanonical double.1 n.1
  let payloadOffset := addCanonical double.1 [false,false,true]
  let addressOffset := addCanonical triple.1 [true,true,true]
  let payload := addCanonical base payloadOffset.1
  let address := addCanonical base addressOffset.1
  ((payload.1,address.1),
    n.2+double.2+triple.2+payloadOffset.2+addressOffset.2+payload.2+address.2+32)

theorem keys_value (base : Bits) (size : ℕ) :
    let keys := (counterKeys base size).1
    value keys.1 = value base+2*size+4 ∧ value keys.2 = value base+3*size+7 := by
  let n := DirectNaturalView.encode size
  have number : value n.1 = size := value_bits size
  have four : value ([false,false,true] : Bits) = 4 := by decide
  have seven : value ([true,true,true] : Bits) = 7 := by decide
  change value (addCanonical base (addCanonical (addCanonical n.1 n.1).1 [false,false,true]).1).1 =
       value base+2*size+4 ∧
    value (addCanonical base (addCanonical (addCanonical (addCanonical n.1 n.1).1 n.1).1
      [true,true,true]).1).1 = value base+3*size+7
  simp only [(canonical_values _ _).1,number,four,seven]
  omega

theorem sum_width (a b : Bits) : (addCanonical a b).1.length ≤ a.length+b.length+1 := by
  have stored := (add_spec false a b).2.1
  have reduced := (trim_spec (add false a b).1).2.2.1
  have cap : max a.length b.length ≤ a.length+b.length := max_le (by omega) (by omega)
  exact reduced.trans (stored.trans (by omega))

def keyWidth (base : Bits) (size : ℕ) : ℕ := base.length+3*size.size+10

theorem keys_paid (base : Bits) (size : ℕ) :
    let width := keyWidth base size
    let p := counterKeys base size
    p.1.1.length ≤ width ∧ p.1.2.length ≤ width ∧
      p.2 ≤ 16*(width+1)^2+192*(width+2)+32 := by
  let W := keyWidth base size
  let n := DirectNaturalView.encode size
  let double := addCanonical n.1 n.1
  let triple := addCanonical double.1 n.1
  let po := addCanonical double.1 [false,false,true]
  let ao := addCanonical triple.1 [true,true,true]
  let payload := addCanonical base po.1
  let address := addCanonical base ao.1
  have digits : n.1.length = size.size := Nat.size_eq_bits_len size
  have exactWidth : W = base.length+3*size.size+10 := rfl
  have first : double.1.length ≤ 2*size.size+1 := by
    have w := sum_width n.1 n.1
    change double.1.length ≤ n.1.length+n.1.length+1 at w
    omega
  have second : triple.1.length ≤ 3*size.size+2 := by
    have w : triple.1.length ≤ double.1.length+n.1.length+1 := sum_width _ _
    omega
  have pSize : po.1.length ≤ double.1.length+3+1 := sum_width _ _
  have aSize : ao.1.length ≤ triple.1.length+3+1 := sum_width _ _
  have outputP : payload.1.length ≤ base.length+po.1.length+1 := sum_width _ _
  have outputA : address.1.length ≤ base.length+ao.1.length+1 := sum_width _ _
  have nPaid : n.2 ≤ 16*(W+1)^2 := by
    unfold n
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid size).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
  have fee (x y : Bits) (hx : x.length ≤ W) (hy : y.length ≤ W) : (addCanonical x y).2 ≤ 32*(W+2) :=
    (canonical_charges hx hy).1
  have a : double.2 ≤ 32*(W+2) := fee n.1 n.1 (by omega) (by omega)
  have b : triple.2 ≤ 32*(W+2) := fee double.1 n.1 (by omega) (by omega)
  have c : po.2 ≤ 32*(W+2) := fee double.1 [false,false,true] (by omega) (by change 3 ≤ W; omega)
  have d : ao.2 ≤ 32*(W+2) := fee triple.1 [true,true,true] (by omega) (by change 3 ≤ W; omega)
  have e : payload.2 ≤ 32*(W+2) := fee base po.1 (by omega) (by omega)
  have f : address.2 ≤ 32*(W+2) := fee base ao.1 (by omega) (by omega)
  change payload.1.length ≤ W ∧ address.1.length ≤ W ∧
    n.2+double.2+triple.2+po.2+ao.2+payload.2+address.2+32 ≤ 16*(W+1)^2+192*(W+2)+32
  exact ⟨by omega,by omega,by omega⟩

def Emits {C : ℕ} (prior : BitState C) (root : Reg) (key digits : Bits) : Prop :=
  let bound := AddressedPayloadObservation.heapLimit prior key
  let query := AddressedPayloadObservation.prepare prior root key
  ∃ t pay out extra, t ≤ 7*key.length+4*digits.length+6 ∧
    Run PayloadTrieEmitProgram.program t pay query.1 (digits.map Event.emit) out ∧
    out.heap = prior.heap++extra ∧ extra.length ≤ 2*key.length+1 ∧ out.source = prior.source ∧
    out.pc = PayloadTrieEmitProgram.terminal (some digits) ∧ (attempt PayloadTrieEmitProgram.program out).result = none ∧
    query.2+pay+(attempt PayloadTrieEmitProgram.program out).operations ≤
      64*bound^3+8*key.length+13+completeBound 19 bound bound t

private theorem emit {C : ℕ} (prior : BitState C) (root : Reg) (key digits : Bits)
    (s : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (bound : Fits prior)
    (data : Trie (eraseState prior).heap ((eraseState prior).registers.get root) s.tree)
    (same : s.Represents legacy) (word : observe (value key) legacy.slots = some digits) :
    Emits prior root key digits := by
  have got := AddressedPayloadObservation.read prior root key s bound data
  have stored : (BinaryPayloadTrie.read s key).1 = some digits := by
    rw [same.2,BinaryPayloadStore.read_value,word]
  rw [stored] at got
  obtain ⟨t,pay,out,extra,time,ran,heap,size,_,tape,_,pc,stop,cost⟩ := got
  simp only [PayloadTrieEmitProgram.emitSteps] at time
  exact ⟨t,pay,out,extra,by omega,ran,heap,size,tape,pc,stop,cost⟩

theorem positions (base : Bits) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (layout : AddressedCachedHeapAppend.Represents cache legacy (value base)) :
    let n := cache.cells.size
    let keys := (counterKeys base n).1
    observe (value base) legacy.slots = some (PreparedLegacyReserveBlock.encodeCount n).1 ∧
    observe (value keys.1) legacy.slots = some (cache.cellPrefix[n]?.getD 0).bits ∧
    observe (value keys.2) legacy.slots = some (cache.countPrefix[n]?.getD 0).bits := by
  let n := cache.cells.size
  let keys := (counterKeys base n).1
  obtain ⟨payloadAt,addressAt⟩ := keys_value base n
  have plen : n < cache.cellPrefix.size := by rw [cache.cell_size]; omega
  have alen : n < cache.countPrefix.size := by rw [cache.count_size]; omega
  have p : n < (cache.cellPrefix.map Nat.bits).toList.length := by simpa using plen
  have a : n < (cache.countPrefix.map Nat.bits).toList.length := by simpa using alen
  have fieldP := layout.2.1.2.2 n p
  have fieldA := layout.2.2.2.2 n a
  change value keys.1 = value base+2*n+4 at payloadAt
  change value keys.2 = value base+3*n+7 at addressAt
  have pAddr : value keys.1 = value base+cache.cells.size+2+2+n := by
    unfold n at *
    omega
  have aAddr : value keys.2 = value base+cache.cells.size+2+cache.cellPrefix.size+2+2+n := by
    rw [cache.cell_size]
    unfold n at *
    omega
  have payload : observe (value keys.1) legacy.slots = some (cache.cellPrefix[n]?.getD 0).bits := by
    rw [pAddr,Array.getElem?_eq_getElem plen,Option.getD_some]
    simpa using fieldP
  have addresses : observe (value keys.2) legacy.slots = some (cache.countPrefix[n]?.getD 0).bits := by
    rw [aAddr,Array.getElem?_eq_getElem alen,Option.getD_some]
    simpa using fieldA
  have header : observe (value base) legacy.slots = some (PreparedLegacyReserveBlock.encodeCount n).1 := by
    simpa only [Array.size_map] using layout.1.1
  exact ⟨header,payload,addresses⟩

/-- All three scalar operands are available as actual emitted words. The
same theorem applies after an addressed append establishes a new layout. -/
theorem read_operands {C : ℕ} (prior : BitState C) (root : Reg) (base : Bits)
    (s : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (fits : Fits prior) (data : Trie (eraseState prior).heap ((eraseState prior).registers.get root) s.tree)
    (same : s.Represents legacy) (layout : AddressedCachedHeapAppend.Represents cache legacy (value base)) :
    let n := cache.cells.size
    let keys := (counterKeys base n).1
    Emits prior root base (PreparedLegacyReserveBlock.encodeCount n).1 ∧
    Emits prior root keys.1 (cache.cellPrefix[n]?.getD 0).bits ∧
    Emits prior root keys.2 (cache.countPrefix[n]?.getD 0).bits := by
  obtain ⟨header,payload,addresses⟩ := positions base legacy cache layout
  exact ⟨emit prior root base _ s legacy fits data same header,
    emit prior root _ _ s legacy fits data same payload,
    emit prior root _ _ s legacy fits data same addresses⟩

theorem add_bits (a b : Bits) : (addCanonical a b).1 = (value a+value b).bits := by
  rw [← (canonical_values a b).1]
  exact (normal_bits (trim_spec (add false a b).1).1).symm

/-- Compute the same cumulative counters directly from the three emitted
words. The only input about the appended cell is its literal binary value. -/
def update (length lastPayload lastAddress : Bits) (cell : Cell Bits) : (Bits × Bits) × ℕ :=
  let next := addCanonical length [true]
  let copied := copyCell cell
  let payloadFee := DirectNaturalView.encode copied.2
  let payload := addCanonical lastPayload payloadFee.1
  let zero := isZero next.1
  let prior := predecessor next.1
  let addressFee := CachedScalarRead.sumMeasured [zero.2,prior.2,6]
  let encodedFee := DirectNaturalView.encode addressFee.1
  let addresses := addCanonical lastAddress encodedFee.1
  ((payload.1,addresses.1),next.2+copied.2+payloadFee.2+payload.2+zero.2+prior.2+
    addressFee.2+encodedFee.2+addresses.2+32)

theorem update_exact (cache : CachedReferenceHeap.Store) (cell : Cell Bits)
    (length lastPayload lastAddress : Bits) (size : value length = cache.cells.size)
    (payload : value lastPayload = cache.cellPrefix[cache.cells.size]?.getD 0)
    (addresses : value lastAddress = cache.countPrefix[cache.cells.size]?.getD 0) :
    (update length lastPayload lastAddress cell).1 =
      ((CachedBinaryAppend.counters cache cell).payload.bits,(CachedBinaryAppend.counters cache cell).addresses.bits) := by
  obtain ⟨afterPayload,afterAddresses,_⟩ := CachedBinaryAppend.counter_values cache cell
  have one : value ([true] : Bits) = 1 := rfl
  simp only [update,add_bits,DirectNaturalView.encode,value_bits,size,payload,addresses,one,
    CachedScalarRead.sum_value,List.sum_cons,List.sum_nil,Nat.add_zero,afterPayload,afterAddresses]
  rfl

def scalarBudget (width cellWidth : ℕ) : ℕ := 512*(44*(width+cellWidth+4)+2)^2

private theorem size_bound {n cap : ℕ} (fits : n ≤ cap) : n.size ≤ cap :=
  Nat.size_le.mpr (fits.trans_lt Nat.lt_two_pow_self)

theorem update_paid (length lastPayload lastAddress : Bits) (cell : Cell Bits) {W B : ℕ}
    (lengthFits : length.length ≤ W) (pFits : lastPayload.length ≤ W) (aFits : lastAddress.length ≤ W)
    (cellFits : cell.Bounded B) : (update length lastPayload lastAddress cell).2 ≤ scalarBudget W B := by
  let M := 44*(W+B+4)
  let next := addCanonical length [true]
  let copied := copyCell cell
  let p := DirectNaturalView.encode copied.2
  let zero := isZero next.1
  let prior := predecessor next.1
  let amounts := [zero.2,prior.2,6]
  let addressFee := CachedScalarRead.sumMeasured amounts
  let a := DirectNaturalView.encode addressFee.1
  have copiedFee : copied.2 ≤ 8*(B+1) := copyCell_bound cellFits
  have nextWidth : next.1.length ≤ W+2 := (sum_width length [true]).trans (by simp only [List.length_cons,List.length_nil]; omega)
  have nextFee : next.2 ≤ 32*(M+2) :=
    (canonical_charges (show length.length ≤ M by unfold M; omega)
      (show ([true] : Bits).length ≤ M by unfold M; simp; omega)).1
  have isZeroFee : zero.2 ≤ 4*(W+3) := (isZero_spec next.1).2.trans (by omega)
  have predecessorFee : prior.2 ≤ 32*(W+3) := (predecessor_spec next.1).2.2.trans (by omega)
  have pSize : copied.2.size ≤ M := size_bound (by unfold M; omega)
  have totals : amounts.sum ≤ M := by
    change zero.2+(prior.2+(6+0)) ≤ 44*(W+B+4)
    omega
  have tSize := size_bound totals
  have aSize : addressFee.1.size ≤ M := by unfold addressFee; rwa [CachedScalarRead.sum_value]
  have pWidth : p.1.length ≤ M := (Nat.size_eq_bits_len _).le.trans pSize
  have aWidth : a.1.length ≤ M := (Nat.size_eq_bits_len _).le.trans aSize
  have encode (number : ℕ) (widthFits : number.size ≤ M) : (DirectNaturalView.encode number).2 ≤ 16*(M+2)^2 := by
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid number).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
  have pBuild : p.2 ≤ 16*(M+2)^2 := encode copied.2 pSize
  have aBuild : a.2 ≤ 16*(M+2)^2 := encode addressFee.1 aSize
  have pCharge := (canonical_charges (show lastPayload.length ≤ M by unfold M; omega) pWidth).1
  have aCharge := (canonical_charges (show lastAddress.length ≤ M by unfold M; omega) aWidth).1
  have aPaid := CachedScalarRead.sum_paid amounts tSize
  change addressFee.2 ≤ 3*(96*(M+2)^2+4)+1 at aPaid
  have linear : M+2 ≤ (M+2)^2 := by
    rw [pow_two]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (M+2) (show 1 ≤ M+2 by omega)
  have four : 4 ≤ (M+2)^2 := Nat.pow_le_pow_left (show 2 ≤ M+2 by omega) 2
  change next.2+copied.2+p.2+(addCanonical lastPayload p.1).2+zero.2+prior.2+
    addressFee.2+a.2+(addCanonical lastAddress a.1).2+32 ≤ 512*(M+2)^2
  have fees : copied.2+zero.2+prior.2 ≤ M := by unfold M; omega
  omega

theorem emitted_updates {C : ℕ} (prior : BitState C) (root : Reg) (base : Bits)
    (s : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (cell : Cell Bits) (fits : Fits prior) (data : Trie (eraseState prior).heap ((eraseState prior).registers.get root) s.tree)
    (same : s.Represents legacy) (layout : AddressedCachedHeapAppend.Represents cache legacy (value base)) :
    let n := cache.cells.size
    let keys := (counterKeys base n).1
    ∃ length payload addresses, Emits prior root base length ∧ Emits prior root keys.1 payload ∧
      Emits prior root keys.2 addresses ∧ value length = n ∧
      (update length payload addresses cell).1 =
        ((CachedBinaryAppend.counters cache cell).payload.bits,(CachedBinaryAppend.counters cache cell).addresses.bits) := by
  let n := cache.cells.size
  let length := (PreparedLegacyReserveBlock.encodeCount n).1
  let payload := (cache.cellPrefix[n]?.getD 0).bits
  let addresses := (cache.countPrefix[n]?.getD 0).bits
  obtain ⟨height,p,a⟩ := read_operands prior root base s legacy cache fits data same layout
  have size : value length = n := (PreparedLegacyReserveBlock.encodeCount_spec n).1
  exact ⟨length,payload,addresses,height,p,a,size,update_exact cache cell length payload addresses size
    (value_bits _) (value_bits _)⟩

end DirectedFlowCutGap.AddressedCachedHeapOperands
