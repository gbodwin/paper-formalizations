import DirectedFlowCutGap.LegacyPayloadBlock
import DirectedFlowCutGap.PayloadTrieReserveBlockProgram

/-! The reserve-and-copy controller receives a heap constructed once from
the supplied shadowing store, a source address and a numerical count. -/
namespace DirectedFlowCutGap.PreparedLegacyReserveBlock

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadTrie (Store ofStorePaid migrationSize)
open PayloadTrieReadProgram (Trie)
open PackedBooleanConstructor (eraseHeap_append heapBound_mono)

def encodeCount : ℕ → Bits × ℕ
  | 0 => ([],1)
  | count+1 =>
    let earlier := encodeCount count
    let next := increment true earlier.1
    (next.1,earlier.2+next.2+4)

theorem encodeCount_spec (count : ℕ) :
    value (encodeCount count).1 = count ∧ (encodeCount count).1.length ≤ count ∧
      (encodeCount count).2 ≤ 32*(count+1)^2 := by
  induction count with
  | zero => exact ⟨rfl,by decide,by decide⟩
  | succ count ih =>
    have step := increment_spec true (encodeCount count).1
    refine ⟨by simpa [encodeCount,ih.1] using step.1,?_,?_⟩
    · change (increment true (encodeCount count).1).1.length ≤ count+1
      omega
    · change (encodeCount count).2+(increment true (encodeCount count).1).2+4 ≤ 32*(count+2)^2
      nlinarith [ih.2.1,ih.2.2,step.2.2]

def heapBudget (legacy : BinaryPayloadStore.Store) (a : Bits) (count : ℕ) : ℕ :=
  LegacyPayloadBlock.heapBudget legacy a legacy.next count+2*count+2

def prepareBudget (legacy : BinaryPayloadStore.Store) (a : Bits) (count : ℕ) : ℕ :=
  32*migrationSize legacy+128*(heapBudget legacy a count)^3+
    count*(100*(LegacyPayloadBlock.keyWidth legacy a legacy.next count+2))+
    32*(count+1)^2+41

def widthBound (legacy : BinaryPayloadStore.Store) (a : Bits) (count : ℕ) : ℕ :=
  max a.length legacy.next.length+2*count+2

def stepBound (legacy : BinaryPayloadStore.Store) (a : Bits) (count : ℕ) : ℕ :=
  200*(legacy.next.length+count+2)^2+count*(56*widthBound legacy a count+51)+7

def appendBound (legacy : BinaryPayloadStore.Store) (a : Bits) (count : ℕ) : ℕ :=
  2*(legacy.next.length+count)+3+widthBound legacy a count+count*(6*widthBound legacy a count+7)

/-- The fixed program's operation counts are polynomial in the supplied
numerical count, extent width and source address width. -/
theorem budgets (legacy : BinaryPayloadStore.Store) (a : Bits) (count : ℕ) :
    let s := (ofStorePaid legacy).1
    let q := (encodeCount count).1
    PayloadTrieReserveBlockProgram.stepBudget s a q ≤ stepBound legacy a count ∧
    PayloadTrieReserveBlockProgram.cellBudget s a q ≤ appendBound legacy a count := by
  let s := (ofStorePaid legacy).1
  let q := (encodeCount count).1
  let width := widthBound legacy a count
  let limit := (BinaryPayloadTrie.allocate s q).1.1.next
  have exactExtent : s.next = legacy.next :=
    congrArg Store.next (BinaryPayloadTrie.ofStorePaid_spec legacy).1
  have ⟨countValue,digits,_⟩ := encodeCount_spec count
  change value q = count at countValue
  change q.length ≤ count at digits
  have ha : a.length+2*count ≤ width := by
    unfold width widthBound
    have lower := le_max_left a.length legacy.next.length
    omega
  have hb : s.next.length+2*count ≤ width := by
    rw [exactExtent]
    unfold width widthBound
    have lower := le_max_right a.length legacy.next.length
    omega
  have length := (add_spec false s.next q).2.1
  have trimmed := (trim_spec (add false s.next q).1).2.2.1
  have extentWidth : limit.length ≤ width := by
    change (trim (add false s.next q).1).1.length ≤ width
    have cap : max s.next.length q.length ≤ max a.length legacy.next.length+count := by
      rw [exactExtent]
      refine max_le ?_ ?_
      · have lo := le_max_right a.length legacy.next.length
        omega
      · omega
    unfold width widthBound
    omega
  obtain ⟨bodyTime,bodyCells⟩ :=
    PreparedPayloadTrieBlock.schedule_bounds a s.next limit count width ha hb extentWidth
  have inputs : s.next.length+q.length+2 ≤ legacy.next.length+count+2 := by
    simpa only [exactExtent,Nat.add_assoc] using
      Nat.add_le_add_left (Nat.add_le_add_right digits 2) legacy.next.length
  have reserveTime := (CanonicalArithmeticProgram.instructions_bound false s.next q).trans
    (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left inputs 2))
  have reserveCells : CanonicalArithmeticProgram.rawCells false s.next q ≤
      2*(legacy.next.length+count)+3 := by
    change BinaryAdditionProgram.cells false s.next q ≤ _
    rw [exactExtent]
    exact (BinaryAdditionProgram.cells_bound false legacy.next q).trans
      (by omega)
  constructor
  · change CanonicalArithmeticProgram.instructions false s.next q+6+
      PayloadTrieBlockProgram.stepBudget (PayloadTrieBlockProgram.schedule a s.next (value q)) limit
      ≤ 200*(legacy.next.length+count+2)^2+count*(56*width+51)+7
    rw [countValue]
    omega
  · change CanonicalArithmeticProgram.rawCells false s.next q+limit.length+
      PayloadTrieBlockProgram.cellBudget (PayloadTrieBlockProgram.schedule a s.next (value q)) limit
      ≤ 2*(legacy.next.length+count)+3+width+count*(6*width+7)
    rw [countValue]
    omega

private def feed (packed : BitState 119) : PackedWordPairTable.Prepared :=
  ⟨packed.heap,packed.next,packed.registers.d,0⟩

def prepare (legacy : BinaryPayloadStore.Store) (a tape : Bits) (count : ℕ) : BitState 240 × ℕ :=
  let fast := ofStorePaid legacy
  let packed := PreparedPayloadTrieBlock.prepare fast.1 a fast.1.next tape count
  let qty := encodeCount count
  let last := PackedWordPairTable.word qty.1 (feed packed.1)
  (⟨last.heap,last.next,⟨packed.1.registers.d,last.root,packed.1.registers.a,packed.1.registers.b⟩,
      [],0,tape⟩,
    fast.2+packed.2+qty.2+last.operations+20)

private theorem typed_budget (legacy : BinaryPayloadStore.Store) (a : Bits) (count : ℕ) :
    let s := (ofStorePaid legacy).1
    PreparedPayloadTrieBlock.heapBudget s a s.next count ≤
      LegacyPayloadBlock.heapBudget legacy a legacy.next count := by
  dsimp only
  rw [(BinaryPayloadTrie.ofStorePaid_spec legacy).1]
  have cells := PreparedPayloadTrie.cells_ofStore legacy
  change PreparedPayloadTrie.cells (BinaryPayloadTrie.ofStore legacy).tree+4*count+
      4*count*LegacyPayloadBlock.keyWidth legacy a legacy.next count+2*legacy.next.length+4
    ≤ 5*BinaryPayloadTrie.slotsSize legacy.slots+4*count+
      4*count*LegacyPayloadBlock.keyWidth legacy a legacy.next count+2*legacy.next.length+5
  omega

theorem prepare_spec (legacy : BinaryPayloadStore.Store) (a tape : Bits) (count : ℕ) :
    let s := (ofStorePaid legacy).1
    let qty := (encodeCount count).1
    let h := heapBudget legacy a count
    let p := prepare legacy a tape count
    p.1.Bounded h h ∧ (eraseState p.1).next = (eraseState p.1).heap.length ∧ p.1.source = tape ∧
    BoolList (eraseState p.1).heap (eraseState p.1).registers.a s.next ∧
    BoolList (eraseState p.1).heap (eraseState p.1).registers.b qty ∧
    PayloadTrieBlockProgram.Schedule (eraseState p.1).heap (eraseState p.1).registers.c
      (PayloadTrieBlockProgram.schedule a s.next (value qty)) ∧
    Trie (eraseState p.1).heap (eraseState p.1).registers.d s.tree ∧
    p.2 ≤ prepareBudget legacy a count := by
  let fast := ofStorePaid legacy
  let s := fast.1
  let qty := encodeCount count
  let packed := PreparedPayloadTrieBlock.prepare s a s.next tape count
  let last := PackedWordPairTable.word qty.1 (feed packed.1)
  let h₀ := PreparedPayloadTrieBlock.heapBudget s a s.next count
  let h := heapBudget legacy a count
  have ⟨converted,migration⟩ := BinaryPayloadTrie.ofStorePaid_spec legacy
  have same : s.next = legacy.next := congrArg Store.next converted
  have ⟨baseBound,_,_,keys,trie,oldExtent,baseFee⟩ :=
    PreparedPayloadTrieBlock.prepare_spec s a s.next tape count
  have first := PackedWordPairTable.word_spec qty.1
    (PreparedPayloadTrieBlock.prepared_extent s a s.next tape count)
  have encoding := encodeCount_spec count
  have budget := typed_budget legacy a count
  change h₀ ≤ LegacyPayloadBlock.heapBudget legacy a legacy.next count at budget
  have rows : packed.1.heap.length+1 ≤ h₀ := baseBound.1
  have added : last.heap.length = packed.1.heap.length+1+2*qty.1.length := first.length
  have size : last.heap.length+1 ≤ h := by
    change _ ≤ LegacyPayloadBlock.heapBudget legacy a legacy.next count+2*count+2
    have countWidth : qty.1.length ≤ count := encoding.2.1
    omega
  have h₀_le : h₀ ≤ h := budget.trans (by unfold h heapBudget; omega)
  have fit : last.heap.length ≤ h := by omega
  have extension : PackedWordPairTable.Extends packed.1.heap last.heap := first.extension
  have newKeys : PayloadTrieBlockProgram.Schedule (eraseHeap last.heap) (value packed.1.registers.a)
      (PayloadTrieBlockProgram.schedule a s.next (value qty.1)) := by
    rw [encoding.1]
    obtain ⟨extra,eq⟩ := extension
    rw [eq,eraseHeap_append]
    exact keys.extend _
  have sameTrie : Trie (eraseHeap last.heap) (value packed.1.registers.b) s.tree := by
    obtain ⟨extra,eq⟩ := extension
    rw [eq,eraseHeap_append]
    exact PayloadTrieWriteProgram.trie_extend trie _
  have width : PreparedPayloadTrieBlock.keyWidth s a s.next count =
      LegacyPayloadBlock.keyWidth legacy a legacy.next count := by
    unfold PreparedPayloadTrieBlock.keyWidth LegacyPayloadBlock.keyWidth
    rw [same]
  have oldCube := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left h₀_le 3)
  have newFee := first.bound.charge.trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left fit 3))
  refine ⟨?_,?_,rfl,extension.word oldExtent,first.representation,newKeys,sameTrie,?_⟩
  · refine ⟨?_,first.bound.next_width.trans fit,heapBound_mono first.bound.heap_bound fit,?_,?_⟩
    · change last.heap.length+1+0 ≤ h
      exact size
    · obtain ⟨scheduleWidth,trieWidth,_,extentWidth⟩ := baseBound.2.2.2.1
      exact ⟨extentWidth.trans h₀_le,first.bound.root_width.trans fit,
        scheduleWidth.trans h₀_le,trieWidth.trans h₀_le⟩
    · intro f member
      cases member
  · change value last.next = (eraseHeap last.heap).length
    have consecutive : value last.next = last.heap.length := first.bound.next_value
    simpa [eraseHeap] using consecutive
  · change fast.2+packed.2+qty.2+last.operations+20 ≤
      32*migrationSize legacy+128*h^3+
      count*(100*(LegacyPayloadBlock.keyWidth legacy a legacy.next count+2))+32*(count+1)^2+41
    change last.operations ≤ 64*h^3 at newFee
    change fast.2 ≤ 32*migrationSize legacy at migration
    change packed.2 ≤ 64*h₀^3+count*(100*(PreparedPayloadTrieBlock.keyWidth s a s.next count+2))+21 at baseFee
    rw [width] at baseFee
    have countFee := encoding.2.2
    change qty.2 ≤ 32*(count+1)^2 at countFee
    omega

def LegacyResult (out : NaturalState 240) : Option BinaryPayloadStore.Store → Prop
  | none => PayloadTrieReserveBlockProgram.OutputSpec out none
  | some reference => ∃ updated : Store,
      updated.Represents reference ∧ PayloadTrieReserveBlockProgram.OutputSpec out (some updated)

theorem reserve_and_copy (legacy : BinaryPayloadStore.Store) (a tape : Bits) (count : ℕ) :
    let s := (ofStorePaid legacy).1
    let quantity := (encodeCount count).1
    let reserved := (BinaryPayloadStore.allocate legacy quantity).1
    let input := (prepare legacy a tape count).1
    let h := heapBudget legacy a count
    ∃ t pay out fresh, t ≤ PayloadTrieReserveBlockProgram.stepBudget s a quantity ∧
      fresh.length ≤ PayloadTrieReserveBlockProgram.cellBudget s a quantity ∧
      Run PayloadTrieReserveBlockProgram.program t pay input [] out ∧ out.heap = input.heap++fresh ∧
      out.source = tape ∧ out.stack = [] ∧
      LegacyResult (eraseState out) (BinaryPayloadBlockMove.run a reserved.2 reserved.1 count).1 ∧
      BoolList (eraseState out).heap (eraseState input).registers.a legacy.next ∧
      BoolList (eraseState out).heap (eraseState out).registers.d reserved.1.next ∧
      Trie (eraseState out).heap (eraseState input).registers.d s.tree ∧
      (attempt PayloadTrieReserveBlockProgram.program out).result = none ∧
      (prepare legacy a tape count).2+pay+(attempt PayloadTrieReserveBlockProgram.program out).operations ≤
        prepareBudget legacy a count+completeBound 240 h h t := by
  let s := (ofStorePaid legacy).1
  let qty := (encodeCount count).1
  let input := (prepare legacy a tape count).1
  have same : s.Represents legacy := by
    unfold s
    rw [(BinaryPayloadTrie.ofStorePaid_spec legacy).1]
    exact BinaryPayloadTrie.ofStore_represents legacy
  have ⟨bounded,dense,tapeEq,base,qtyRep,rows,trie,prepFee⟩ := prepare_spec legacy a tape count
  obtain ⟨t,pay,out,fresh,time,cells,executed,heap,_,erasedStack,source,answer,oldExtent,newExtent,oldTrie,
    stop,stepsFee⟩ :=
    PayloadTrieReserveBlockProgram.reserve_copy_bit s a qty input bounded rfl dense base qtyRep rows trie
  have seen := PayloadTrieReserveBlockProgram.matches_reference same answer
  rw [(encodeCount_spec count).1] at seen
  have ⟨related,_,_⟩ := BinaryPayloadTrie.allocate_refines same qty
  have finalStack : out.stack = [] := by
    simpa [input,prepare,eraseState,State.map] using erasedStack
  refine ⟨t,pay,out,fresh,time,cells,executed,heap,source.trans tapeEq,finalStack,seen,?_,?_,
    oldTrie,stop,?_⟩
  · rwa [same.1] at oldExtent
  · rwa [related.1] at newExtent
  · rw [Nat.add_assoc]
    exact Nat.add_le_add prepFee stepsFee

end DirectedFlowCutGap.PreparedLegacyReserveBlock
