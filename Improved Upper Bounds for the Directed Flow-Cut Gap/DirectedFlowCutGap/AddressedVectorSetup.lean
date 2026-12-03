import DirectedFlowCutGap.AddressedVectorRead

/-! Pack a contiguous vector of literal words into the physical trie used by
the addressed reader. Both the logical extent and heap cursor are retained. -/
namespace DirectedFlowCutGap.AddressedVectorSetup

open BinaryArithmetic ImmutableReferenceSimulation
open BinaryPayloadStore (Slot Store observe)
open PayloadTrieReadProgram (Trie)
open ReusableAddressedHeap (Fits)
open AddressedVectorRead (Stores key key_value key_bounds keyBudget)

private def slots {n : ℕ} (base : Bits) (entries : Vector Bits n) : List (Fin n) → List Slot × ℕ
  | [] => ([],4)
  | i::rest =>
    let prior := slots base entries rest
    let address := key base i
    (⟨address.1,entries[i.val]⟩::prior.1,address.2+prior.2+8)

private theorem slots_at {n : ℕ} (base : Bits) (entries : Vector Bits n) (i : Fin n)
    (indices : List (Fin n)) (present : i ∈ indices) :
    observe (value base+i.val) (slots base entries indices).1 = some entries[i.val] := by
  induction indices with
  | nil => simp at present
  | cons j rest ih =>
    simp only [slots,observe,key_value]
    by_cases same : j=i
    · subst j
      rw [ite_eq_left rfl]
    · have distinct : value base+j.val ≠ value base+i.val := by
        intro equal
        exact same (Fin.ext (Nat.add_left_cancel equal))
      rw [ite_eq_right distinct]
      exact ih ((List.mem_cons.mp present).resolve_left (Ne.symm same))

private theorem slots_bound {n B W : ℕ} (base : Bits) (entries : Vector Bits n)
    (baseWidth : base.length ≤ B) (size : n.size ≤ B) (words : ∀ i : Fin n, entries[i.val].length ≤ W)
    (indices : List (Fin n)) :
    BinaryPayloadTrie.slotsSize (slots base entries indices).1 ≤ indices.length*(2*B+W+2) ∧
      (slots base entries indices).2 ≤ indices.length*(keyBudget B+8)+4 := by
  induction indices with
  | nil => simp [slots,BinaryPayloadTrie.slotsSize]
  | cons i rest ih =>
    obtain ⟨width,paid⟩ := key_bounds base i baseWidth size
    have length := words i
    simp only [slots,BinaryPayloadTrie.slotsSize,List.map_cons,List.sum_cons]
    rw [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul]
    exact ⟨by
      have previous := ih.1
      unfold BinaryPayloadTrie.slotsSize at previous
      omega,by have previous := ih.2; omega⟩

def pack {C n : ℕ} (pc : Fin C) (base : Bits) (entries : Vector Bits n) (source : Bits) : BitState C × ℕ :=
  let numbered := slots base entries (List.finRange n)
  let extent := key base (Fin.last n)
  let stored := BinaryPayloadTrie.ofStorePaid ⟨extent.1,numbered.1⟩
  let heap := PreparedPayloadTrie.trieInto stored.1.tree PackedWordPairTable.empty
  (⟨heap.heap,heap.next,⟨[],heap.root,[],[]⟩,[],pc,source⟩,numbered.2+extent.2+stored.2+heap.operations+12)

private theorem increment_normal {offset : Bits} (normal : Normal offset) :
    Normal (increment true offset).1 := by
  induction normal with
  | nil => exact .digit .nil (fun _ => rfl)
  | @digit bit rest normal last ih =>
    cases bit with
    | false => exact .digit normal (fun _ => rfl)
    | true =>
      refine .digit ih ?_
      intro empty
      have positive := (increment_spec true rest).1
      simp [empty,value] at positive

private theorem increment_bits (index : ℕ) : (increment true index.bits).1 = (index+1).bits := by
  have normal : Normal index.bits := by
    obtain ⟨normal,denotes,_,_⟩ := trim_spec index.bits
    rw [value_bits] at denotes
    have canonical := normal_bits normal
    rw [denotes] at canonical
    rw [canonical]
    exact normal
  have result := normal_bits (increment_normal normal)
  rw [(increment_spec true _).1, value_bits, Bool.toNat_true] at result
  exact result.symm

private theorem increment_charge (offset : Bits) :
    (increment true offset).2 ≤ 8*offset.length+1 := by
  induction offset with
  | nil => rfl
  | cons bit rest ih =>
    cases bit <;> simp only [increment,List.length_cons] <;> omega

/-- A slot's original encoding allowance and overhead cover advancing the
binary cursor, scanning its width, and six list-control units. -/
theorem sequentialOffset_paid (offset : Bits) :
    (increment true offset).2+offset.length+6 ≤ 4*offset.length^2+12*offset.length+1+8 := by
  have carry := increment_charge offset
  have square : 0 ≤ 4*offset.length^2 := Nat.zero_le _
  omega

private def keyWithOffset (base offset : Bits) : Bits × ℕ :=
  let address := addCanonical base offset
  let width := offset.length
  let conversion := 4*width^2+12*width+1
  (address.1,conversion+address.2+4)

private theorem keyWithOffset_eq {n : ℕ} (base : Bits) (i : Fin n) :
    keyWithOffset base i.val.bits = key base i := rfl

private structure SequentialSlots where
  numbered : List Slot × ℕ
  extent : Bits

private def sequentialSlots (base : Bits) : Bits → List Bits → SequentialSlots
  | offset, [] => ⟨([],4),offset⟩
  | offset, word::rest =>
    let next := increment true offset
    let prior := sequentialSlots base next.1 rest
    let address := keyWithOffset base offset
    ⟨(⟨address.1,word⟩::prior.numbered.1,address.2+prior.numbered.2+8),prior.extent⟩

private structure SlotAccumulator where
  offset : Bits
  pending : List Slot
  paid : Nat

private def pushSlot (base : Bits) (state : SlotAccumulator) (word : Bits) : SlotAccumulator :=
  let next := increment true state.offset
  let address := keyWithOffset base state.offset
  ⟨next.1, ⟨address.1,word⟩::state.pending, state.paid+address.2+8⟩

private def finishSlots (state : SlotAccumulator) : SequentialSlots :=
  ⟨(state.pending.reverse,state.paid+4),state.offset⟩

private theorem foldSlots_refines (base : Bits) (words : List Bits) (state : SlotAccumulator) :
    finishSlots (words.foldl (pushSlot base) state) =
      let result := sequentialSlots base state.offset words
      ⟨(state.pending.reverse ++ result.numbered.1,state.paid+result.numbered.2),result.extent⟩ := by
  induction words generalizing state with
  | nil => simp [finishSlots, sequentialSlots]
  | cons word rest ih =>
    simp only [List.foldl_cons, ih, pushSlot, sequentialSlots, List.reverse_cons, List.append_assoc,
      List.singleton_append, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private def sequentialSlotsArray {n : Nat} (base : Bits) (entries : Vector Bits n) : SequentialSlots :=
  finishSlots (entries.foldl (pushSlot base) ⟨[],[],0⟩)

/-- The direct vector fold preserves the ordered slots, final binary extent
and exact charged result without materializing an input list. -/
private theorem sequentialSlotsArray_refines {n : Nat} (base : Bits) (entries : Vector Bits n) :
    sequentialSlotsArray base entries = sequentialSlots base [] entries.toList := by
  simp [sequentialSlotsArray, ← Vector.foldl_toList, foldSlots_refines]

/-- Charge the cursor carry, its width scan and list control at each slot.
List control includes reading the next input and visiting its saved slot in
the final reversal. -/
def sequentialControlWork : Bits → List Bits → Nat
  | _, [] => 4
  | offset, _::rest =>
    let next := increment true offset
    next.2+offset.length+6+sequentialControlWork next.1 rest

theorem sequentialControlWork_paid (base offset : Bits) (words : List Bits) :
    sequentialControlWork offset words ≤ (sequentialSlots base offset words).numbered.2 := by
  induction words generalizing offset with
  | nil => rfl
  | cons word rest ih =>
    have here := sequentialOffset_paid offset
    have later := ih (increment true offset).1
    simp only [sequentialControlWork, sequentialSlots, keyWithOffset]
    omega

private theorem sequentialSlots_eq {n : ℕ} (base : Bits) (entries : Vector Bits n)
    (indices : List (Fin n)) (start : ℕ)
    (consecutive : indices.map Fin.val = List.range' start indices.length) :
    sequentialSlots base start.bits (indices.map fun i => entries[i.val]) =
      ⟨slots base entries indices,(start+indices.length).bits⟩ := by
  induction indices generalizing start with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at consecutive
    obtain ⟨atStart,tail⟩ := consecutive
    subst start
    simp only [sequentialSlots,List.map_cons,slots,increment_bits,ih _ tail,keyWithOffset_eq,
      List.length_cons,show i.val+1+rest.length = i.val+(rest.length+1) by omega]

private theorem indices_consecutive (n : ℕ) :
    (List.finRange n).map Fin.val = List.range' 0 (List.finRange n).length := by
  rw [List.length_finRange]
  apply List.ext_getElem
  · simp
  · intro i left right
    simp [List.finRange, List.getElem_range']

private theorem list_entries {n : ℕ} (entries : Vector Bits n) :
    (List.finRange n).map (fun i => entries[i.val]) = entries.toList := by
  rw [List.finRange,List.map_ofFn,← Vector.toList_ofFn]
  change (Vector.ofFn fun i => entries[i.val]).toList = entries.toList
  rw [Vector.ofFn_getElem]

private def packSequential {C n : ℕ} (pc : Fin C) (base : Bits) (entries : Vector Bits n)
    (source : Bits) : BitState C × ℕ :=
  let numbered := sequentialSlotsArray base entries
  let extent := keyWithOffset base numbered.extent
  let stored := BinaryPayloadTrie.ofStorePaid ⟨extent.1,numbered.numbered.1⟩
  let heap := PreparedPayloadTrie.trieInto stored.1.tree PackedWordPairTable.empty
  (⟨heap.heap,heap.next,⟨[],heap.root,[],[]⟩,[],pc,source⟩,
    numbered.numbered.2+extent.2+stored.2+heap.operations+12)

/-- The native packer consumes the words sequentially and uses an explicit
binary successor to maintain their offsets. Its heap and recorded charge are
identical to the vector-indexed specification. -/
@[csimp] theorem pack_compiler_eq : @pack = @packSequential := by
  funext C n pc base entries source
  have sequential := sequentialSlots_eq base entries (List.finRange n) 0 (indices_consecutive n)
  rw [list_entries] at sequential
  rw [List.length_finRange,Nat.zero_add] at sequential
  change sequentialSlots base [] entries.toList = ⟨slots base entries (List.finRange n),n.bits⟩ at sequential
  simp only [pack,packSequential,sequentialSlotsArray_refines,sequential,show keyWithOffset base n.bits = key base (Fin.last n) from rfl]

def heapBudget {R : Type*} [Semiring R] (n B W : R) : R := 5*(n*(2*B+W+2))+1

def packBudget {R : Type*} [Semiring R] (n B W : R) : R :=
  n*(keyBudget B+8)+4+keyBudget B+32*(n*(2*B+W+2)+(2*B+1)+1)+64*(heapBudget n B W)^3+12

theorem pack_spec {C n B W : ℕ} (pc : Fin C) (base : Bits) (entries : Vector Bits n) (source : Bits)
    (baseWidth : base.length ≤ B) (size : (n+1).size ≤ B) (words : ∀ i : Fin n, entries[i.val].length ≤ W) :
    let out := pack pc base entries source
    ∃ (stored : BinaryPayloadTrie.Store) (reference : Store),
      stored.Represents reference ∧ Stores reference (value base) entries ∧
      value reference.next = value base+n ∧ Fits out.1 ∧
      Trie (eraseState out.1).heap (eraseState out.1).registers.b stored.tree ∧
      out.1.source=source ∧ out.1.heap.length ≤ heapBudget n B W ∧ out.2 ≤ packBudget n B W := by
  let out := pack pc base entries source
  let numbered := slots base entries (List.finRange n)
  let extent := key base (Fin.last n)
  let reference : Store := ⟨extent.1,numbered.1⟩
  let stored := BinaryPayloadTrie.ofStorePaid reference
  let heap := PreparedPayloadTrie.trieInto stored.1.tree PackedWordPairTable.empty
  obtain ⟨cells,scanFee⟩ := slots_bound base entries baseWidth
    ((Nat.size_le_size (Nat.le_succ n)).trans size) words (List.finRange n)
  obtain ⟨extentWidth,extentFee⟩ := key_bounds base (Fin.last n) baseWidth size
  obtain ⟨tree,copyFee⟩ := BinaryPayloadTrie.ofStorePaid_spec reference
  have packed := PreparedPayloadTrie.trie_spec stored.1.tree PackedWordPairTable.empty_bound
  let good := packed.bound
  have right : stored.1.Represents reference := tree.symm ▸ BinaryPayloadTrie.ofStore_represents reference
  have indices : Stores reference (value base) entries := fun i =>
    slots_at base entries i (List.finRange n) (List.mem_finRange i)
  have span : value reference.next=value base+n := key_value base (Fin.last n)
  have fits : Fits out.1 := by
    have emptyFits : ([] : Bits).length ≤ heap.heap.length := Nat.zero_le _
    refine ⟨good.next_value,le_rfl,good.next_width,good.heap_bound,
      ⟨emptyFits,good.root_width,emptyFits,emptyFits⟩,?_⟩
    intro frame visible
    cases visible
  have heapCount : heap.heap.length ≤ heapBudget n B W := by
    have shape : heap.heap.length = PreparedPayloadTrie.cells stored.1.tree := by
      change (PreparedPayloadTrie.trieInto stored.1.tree PackedWordPairTable.empty).heap.length = _
      rw [packed.length]
      exact Nat.zero_add _
    rw [shape,show stored.1=BinaryPayloadTrie.ofStore reference from tree]
    have bound := PreparedPayloadTrie.cells_ofStore reference
    change BinaryPayloadTrie.slotsSize reference.slots ≤ (List.finRange n).length*(2*B+W+2) at cells
    rw [List.length_finRange] at cells
    exact bound.trans (by unfold heapBudget; omega)
  have processed : stored.2 ≤ 32*(n*(2*B+W+2)+(2*B+1)+1) := by
    change BinaryPayloadTrie.slotsSize reference.slots ≤ (List.finRange n).length*(2*B+W+2) at cells
    rw [List.length_finRange] at cells
    have extentFits : reference.next.length ≤ 2*B+1 := extentWidth
    exact copyFee.trans (by unfold BinaryPayloadTrie.migrationSize; omega)
  have allocated : heap.operations ≤ 64*(heapBudget n B W)^3 := good.charge.trans (by gcongr)
  refine ⟨stored.1,reference,right,indices,span,fits,packed.representation,rfl,heapCount,?_⟩
  change numbered.2+extent.2+stored.2+heap.operations+12 ≤ _
  change numbered.2 ≤ (List.finRange n).length*(keyBudget B+8)+4 at scanFee
  rw [List.length_finRange] at scanFee
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add scanFee extentFee) processed) allocated) 12

def gather {n : ℕ} (base : Bits) (entries : Vector Bits n) (indices : List (Fin n)) (source : Bits) :
    Option (AddressedVectorRead.Gathered 1) :=
  let initial := pack (0 : Fin 1) base entries source
  (AddressedVectorRead.gather initial.1 .r1 base indices).map fun out =>
    {out with operations := initial.2+out.operations+4}

def gatherBudget {R : Type*} [Semiring R] (n count B W : R) : R :=
  packBudget n B W+count*(AddressedVectorRead.budget (heapBudget n B W+count*(4*B+3)) B+8)+8

theorem gatherBudget_eval (n count B W : Polynomial ℕ) (x : ℕ) :
    (gatherBudget n count B W).eval x=gatherBudget (n.eval x) (count.eval x) (B.eval x) (W.eval x) := by
  simp [gatherBudget,packBudget,heapBudget,AddressedVectorRead.budget_eval,AddressedVectorRead.keyBudget]

theorem gather_spec {n B W : ℕ} (base : Bits) (entries : Vector Bits n) (indices : List (Fin n)) (source : Bits)
    (baseWidth : base.length ≤ B) (size : (n+1).size ≤ B) (words : ∀ i : Fin n, entries[i.val].length ≤ W) :
    ∃ out, gather base entries indices source=some out ∧ out.words=indices.map (fun i => entries[i.val]) ∧
      out.state.source=source ∧ out.operations ≤ gatherBudget n indices.length B W := by
  let initial := pack (0 : Fin 1) base entries source
  let H := heapBudget n B W+indices.length*(4*B+3)
  obtain ⟨stored,reference,related,layout,_,fits,trie,tape,space,prepareFee⟩ :=
    pack_spec (0 : Fin 1) base entries source baseWidth size words
  have width : n.size ≤ B := (Nat.size_le_size (Nat.le_succ n)).trans size
  have capacity : initial.1.heap.length+indices.length*(4*B+3) ≤ H := Nat.add_le_add_right space _
  obtain ⟨out,_,ran,read,_,_,_,_,suffix,_,_,paid⟩ := AddressedVectorRead.gather_spec
    initial.1 .r1 base entries indices stored reference fits trie related layout baseWidth width capacity
  refine ⟨{out with operations := initial.2+out.operations+4},?_,read,suffix.trans tape,?_⟩
  · simp only [gather,initial,ran,Option.map_some]
  · change initial.2+out.operations+4 ≤ gatherBudget n indices.length B W
    unfold gatherBudget
    change initial.2 ≤ packBudget n B W at prepareFee
    have work := Nat.add_le_add prepareFee paid
    change _ ≤ packBudget n B W+indices.length*(AddressedVectorRead.budget H B+8)+8
    omega

def readMany {n : ℕ} (base : Bits) (entries : Vector Bits n) (indices : List (Fin n)) (source : Bits) :
    Option (List Bits × ℕ) :=
  let initial := pack (0 : Fin 1) base entries source
  (AddressedVectorRead.readMany initial.1 .r1 base indices).map fun out => (out.1,initial.2+out.2+4)

def readManyBudget {R : Type*} [Semiring R] (n count B W : R) : R :=
  packBudget n B W+count*(AddressedVectorRead.budget (heapBudget n B W) B+8)+8

theorem readManyBudget_le_gatherBudget (n count B W : ℕ) : readManyBudget n count B W ≤ gatherBudget n count B W := by
  have heap : heapBudget n B W ≤ heapBudget n B W+count*(4*B+3) := Nat.le_add_right _ _
  have read := AddressedVectorRead.budget_heap_mono (width:=B) heap
  unfold readManyBudget gatherBudget
  exact Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left count (Nat.add_le_add_right read 8)) _) 8

theorem readManyBudget_eval (n count B W : Polynomial ℕ) (x : ℕ) :
    (readManyBudget n count B W).eval x=readManyBudget (n.eval x) (count.eval x) (B.eval x) (W.eval x) := by
  simp [readManyBudget,packBudget,heapBudget,AddressedVectorRead.budget_eval,AddressedVectorRead.keyBudget]

theorem readMany_spec {n B W : ℕ} (base : Bits) (entries : Vector Bits n) (indices : List (Fin n)) (source : Bits)
    (baseWidth : base.length ≤ B) (size : (n+1).size ≤ B) (words : ∀ i : Fin n, entries[i.val].length ≤ W) :
    ∃ fee ≤ readManyBudget n indices.length B W,
      readMany base entries indices source=some (indices.map (fun i => entries[i.val]),fee) := by
  let initial := pack (0 : Fin 1) base entries source
  obtain ⟨stored,reference,related,layout,_,fits,trie,_,space,prepareFee⟩ :=
    pack_spec (0 : Fin 1) base entries source baseWidth size words
  have width : n.size ≤ B := (Nat.size_le_size (Nat.le_succ n)).trans size
  obtain ⟨reading,paid,ran⟩ :=
    AddressedVectorRead.readMany_spec initial.1 .r1 base entries indices stored reference fits trie related layout
      baseWidth width space
  refine ⟨initial.2+reading+4,?_,?_⟩
  · change initial.2 ≤ packBudget n B W at prepareFee
    unfold readManyBudget
    omega
  · simp only [readMany,initial,ran,Option.map_some]

end DirectedFlowCutGap.AddressedVectorSetup
