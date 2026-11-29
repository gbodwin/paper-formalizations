import DirectedFlowCutGap.PreparedPayloadTrieArrayBatch
import DirectedFlowCutGap.CachedBinaryAppend
import DirectedFlowCutGap.SelfDelimitedWordProgram

/-! The cache's actual cell array and both cumulative counters can be
pushed together as literal bit-word arrays in one reserved range. -/
namespace DirectedFlowCutGap.AddressedCachedHeapAppend

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PayloadTrieArrayBatch (Request Ready Stored totalSpan)
open CachedHeapCopies (payloadAfter addressAfter pushTrace PushExec)
open PayloadTrieReadProgram (Trie)
open PayloadTrieCommandProgram (Schedule)
open PreparedPayloadTrieArrayBatch (Part generate)

/-- Preserve literal pointer padding. The last component of a pair occupies
the rest of the word and the first component is self-delimiting. -/
def encodeCell : Cell Bits → Bits
  | .nil => [false,false]
  | .flag b => [false,true,b]
  | .pair left right => true::(SelfDelimitedWordProgram.encode left++right)

private def takeWord : Bits → Option (Bits × Bits)
  | false::rest => some ([],rest)
  | true::b::rest => (takeWord rest).map fun p => (b::p.1,p.2)
  | _ => none

def decodeCell : Bits → Option (Cell Bits)
  | [false,false] => some .nil
  | [false,true,b] => some (.flag b)
  | true::rest => (takeWord rest).map fun p => .pair p.1 p.2
  | _ => none

private theorem take_word (left right : Bits) :
    takeWord (SelfDelimitedWordProgram.encode left++right) = some (left,right) := by
  induction left with
  | nil => rfl
  | cons bit rest ih =>
    simp only [SelfDelimitedWordProgram.encode,List.cons_append,takeWord,ih,Option.map_some]

theorem decode_encode (c : Cell Bits) : decodeCell (encodeCell c) = some c := by
  cases c with
  | nil => rfl
  | flag b => rfl
  | pair left right =>
    simp only [encodeCell,decodeCell,take_word,Option.map_some]

theorem encode_length (c : Cell Bits) : (encodeCell c).length ≤ 2*cellSize c := by
  cases c with
  | nil => decide
  | flag b => change 3 ≤ 2*2; decide
  | pair left right =>
    simp only [encodeCell,cellSize,List.length_cons,List.length_append,SelfDelimitedWordProgram.encode_length]
    omega

private def prefixWord (field tail : Bits) : Bits × ℕ :=
  match field with
  | [] => (false::tail,3)
  | b::rest =>
    let next := prefixWord rest tail
    (true::b::next.1,next.2+5)

private theorem prefix_spec (field tail : Bits) :
    (prefixWord field tail).1 = SelfDelimitedWordProgram.encode field++tail ∧
      (prefixWord field tail).2 = 5*field.length+3 := by
  induction field with
  | nil => exact ⟨rfl,rfl⟩
  | cons bit rest ih =>
    refine ⟨by simp only [prefixWord,SelfDelimitedWordProgram.encode,List.cons_append,ih.1],?_⟩
    simp only [prefixWord,ih.2,List.length_cons]
    omega

def encodeCellPaid (cell : Cell Bits) : Bits × ℕ :=
  match cell with
  | .nil => ([false,false],4)
  | .flag b => ([false,true,b],5)
  | .pair left right =>
    let encoded := EncodedSequenceAccess.copyBits right
    let fields := prefixWord left encoded.1
    (true::fields.1,encoded.2+fields.2+5)

theorem encode_paid (c : Cell Bits) :
    (encodeCellPaid c).1 = encodeCell c ∧ (encodeCellPaid c).2 ≤ 16*cellSize c+8 := by
  cases c with
  | nil => exact ⟨rfl,by decide⟩
  | flag b => exact ⟨rfl,by change 5 ≤ 40; decide⟩
  | pair a b =>
    have ⟨digits,cost⟩ := prefix_spec a (EncodedSequenceAccess.copyBits b).1
    refine ⟨?_,?_⟩
    · change true::(prefixWord a (EncodedSequenceAccess.copyBits b).1).1 = _
      rw [digits,copiedWord]
      rfl
    · change (EncodedSequenceAccess.copyBits b).2+(prefixWord a (EncodedSequenceAccess.copyBits b).1).2+5
        ≤ 16*(a.length+b.length+3)+8
      rw [cost,copiedWordCost]
      omega

structure Sources where
  cells : Bits
  payloadCounters : Bits
  addressCounters : Bits

def requests (s : CachedReferenceHeap.Store) (c : Cell Bits) (bases : Sources) : List Request :=
  let derived := CachedBinaryAppend.counters s c
  [⟨bases.cells,s.cells.map encodeCell,encodeCell c⟩,
    ⟨bases.payloadCounters,s.cellPrefix.map Nat.bits,derived.payload.bits⟩,
    ⟨bases.addressCounters,s.countPrefix.map Nat.bits,derived.addresses.bits⟩]

def parts (s : CachedReferenceHeap.Store) (c : Cell Bits) (bases : Sources) : List Part × ℕ :=
  let derived := CachedBinaryAppend.counters s c
  let data := encodeCellPaid c
  let payload := DirectNaturalView.encode derived.payload
  let addresses := DirectNaturalView.encode derived.addresses
  ([⟨bases.cells,s.cells.size,data.1⟩,⟨bases.payloadCounters,s.cellPrefix.size,payload.1⟩,
    ⟨bases.addressCounters,s.countPrefix.size,addresses.1⟩],
    derived.work+data.2+payload.2+addresses.2+24)

theorem parts_exact (s : CachedReferenceHeap.Store) (c : Cell Bits) (bases : Sources) :
    (parts s c bases).1 = (requests s c bases).map Part.ofRequest := by
  simp only [parts,requests,List.map_cons,List.map_nil,Part.ofRequest,Array.size_map,(encode_paid c).1]
  rfl

def operandBudget (H B : ℕ) : ℕ :=
  1240*(CachedHeapWidths.readerWidth (H+1) B+2)^2+32*(B+1)+96

theorem parts_paid {s : CachedReferenceHeap.Store} {c : Cell Bits} (bases : Sources) {H B : ℕ}
    (size : s.cells.size ≤ H) (bounded : Heap.Bounded B s.cells.toList) (cell : c.Bounded B) :
    (parts s c bases).2 ≤ operandBudget H B := by
  let W := CachedHeapWidths.readerWidth (H+1) B
  let d := CachedBinaryAppend.counters s c
  have measured : d.work ≤ 1200*(W+2)^2 := CachedBinaryAppend.paid size bounded cell
  have ⟨p,a,_⟩ := CachedBinaryAppend.counter_values s c
  have ⟨_,_,payload,addresses,_⟩ := CachedControllerStorage.append_operands size bounded cell
  have pFits : d.payload.size ≤ W := by change _ ≤ W at payload; rwa [p]
  have aFits : d.addresses.size ≤ W := by change _ ≤ W at addresses; rwa [a]
  have number (n : ℕ) (fits : n.size ≤ W) : (DirectNaturalView.encode n).2 ≤ 16*(W+2)^2 := by
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid n).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
  have cSize : cellSize c ≤ 2*B+3 := by
    cases c with
    | nil => change 1 ≤ 2*B+3; omega
    | flag b => change 2 ≤ 2*B+3; omega
    | pair left right =>
      obtain ⟨l,r⟩ := cell
      change left.length+right.length+3 ≤ 2*B+3
      omega
  have cPaid := (encode_paid c).2
  have pPaid := number d.payload pFits
  have aPaid := number d.addresses aFits
  change d.work+(encodeCellPaid c).2+(DirectNaturalView.encode d.payload).2+
      (DirectNaturalView.encode d.addresses).2+24 ≤ 1240*(W+2)^2+32*(B+1)+96
  omega

def Represents (s : CachedReferenceHeap.Store) (legacy : BinaryPayloadStore.Store) (base : ℕ) : Prop :=
  PayloadTrieArrayPush.Represents legacy base (s.cells.map encodeCell) ∧
  PayloadTrieArrayPush.Represents legacy (base+s.cells.size+2) (s.cellPrefix.map Nat.bits) ∧
  PayloadTrieArrayPush.Represents legacy (base+s.cells.size+2+s.cellPrefix.size+2)
    (s.countPrefix.map Nat.bits)

theorem span (s : CachedReferenceHeap.Store) (c : Cell Bits) (bases : Sources) :
    totalSpan (requests s c bases) = 3*s.cells.size+11 := by
  simp only [requests,totalSpan,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Request.span,Array.size_map,s.cell_size,s.count_size]
  omega

theorem arrays {s : CachedReferenceHeap.Store} {c : Cell Bits} {bases : Sources}
    {legacy : BinaryPayloadStore.Store} {base : ℕ}
    (written : Stored legacy base (requests s c bases)) :
    Represents (CachedReferenceHeap.append s c).1 legacy base := by
  obtain ⟨p,q,_⟩ := CachedBinaryAppend.counter_values s c
  change PayloadTrieArrayPush.Represents legacy base ((s.cells.map encodeCell).push (encodeCell c)) ∧
      PayloadTrieArrayPush.Represents legacy (base+((s.cells.map encodeCell).size+3))
        ((s.cellPrefix.map Nat.bits).push (CachedBinaryAppend.counters s c).payload.bits) ∧
      PayloadTrieArrayPush.Represents legacy
        (base+((s.cells.map encodeCell).size+3)+((s.cellPrefix.map Nat.bits).size+3))
        ((s.countPrefix.map Nat.bits).push (CachedBinaryAppend.counters s c).addresses.bits) ∧ True at written
  change PayloadTrieArrayPush.Represents legacy base ((s.cells.push c).map encodeCell) ∧
    PayloadTrieArrayPush.Represents legacy (base+(s.cells.push c).size+2)
      ((s.cellPrefix.push (payloadAfter s c)).map Nat.bits) ∧
    PayloadTrieArrayPush.Represents legacy
      (base+(s.cells.push c).size+2+(s.cellPrefix.push (payloadAfter s c)).size+2)
      ((s.countPrefix.push (addressAfter s)).map Nat.bits)
  simp only [Array.map_push,Array.size_push]
  simp only [Array.size_map,p,q,and_true] at written
  have middle : base+(s.cells.size+1)+2 = base+(s.cells.size+3) := by omega
  have last : base+(s.cells.size+1)+2+(s.cellPrefix.size+1)+2 =
      base+(s.cells.size+3)+(s.cellPrefix.size+3) := by omega
  rw [last,middle]
  exact written

private def offset (base : Bits) (amount : ℕ) : Bits :=
  (addCanonical base (DirectNaturalView.encode amount).1).1

private theorem offset_value (base : Bits) (amount : ℕ) : value (offset base amount) = value base+amount := by
  rw [offset,(canonical_values _ _).1]
  exact congrArg (value base+·) (value_bits amount)

/-- Source data addresses for three arrays packed with two headers each. -/
def sourcesAt (s : CachedReferenceHeap.Store) (base : Bits) : Sources :=
  ⟨offset base 2,offset base (s.cells.size+4),offset base (s.cells.size+s.cellPrefix.size+6)⟩

theorem ready_of_layout (s : CachedReferenceHeap.Store) (c : Cell Bits) (base : Bits)
    (legacy : BinaryPayloadStore.Store) (stored : Represents s legacy (value base))
    (room : value base+s.cells.size+s.cellPrefix.size+s.countPrefix.size+6 ≤ value legacy.next) :
    Ready legacy (value legacy.next) (requests s c (sourcesAt s base)) := by
  let sources := sourcesAt s base
  obtain ⟨data,payload,addresses⟩ := stored
  have a : value sources.cells = value base+2 := offset_value ..
  have b : value sources.payloadCounters = value base+s.cells.size+4 := (offset_value ..).trans (by omega)
  have d : value sources.addressCounters = value base+s.cells.size+2+s.cellPrefix.size+2+2 :=
    (offset_value ..).trans (by omega)
  intro r member
  simp only [requests,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · simp only [Array.size_map]
    rw [a]
    exact ⟨by omega,data.2.2⟩
  · simp only [Array.size_map]
    rw [b]
    exact ⟨by omega,(by simpa only [Nat.add_assoc] using payload.2.2)⟩
  · simp only [Array.size_map]
    rw [d]
    exact ⟨by omega,addresses.2.2⟩

def prepare (s : CachedReferenceHeap.Store) (c : Cell Bits) (bases : Sources)
    (legacy : BinaryPayloadStore.Store) (tape : Bits) : BitState 244 × ℕ :=
  let p := parts s c bases
  let prepared := PreparedPayloadTrieArrayBatch.prepare legacy p.1 tape
  (prepared.1,p.2+prepared.2+12)

/-- Start from a supplied cache and initialized encoded array data in the
legacy store. Execute all three pushes without rebuilding the trie between
them. The scalar cost is the existing measured cached append computation. -/
theorem append (s : CachedReferenceHeap.Store) (c : Cell Bits) (bases : Sources)
    (legacy : BinaryPayloadStore.Store) (tape : Bits) {H B : ℕ} (size : s.cells.size ≤ H)
    (bounded : Heap.Bounded B s.cells.toList) (cell : c.Bounded B)
    (ready : Ready legacy (value legacy.next) (requests s c bases)) :
    let input := (prepare s c bases legacy tape).1
    let migrated := (BinaryPayloadTrie.ofStorePaid legacy).1
    let commands := (parts s c bases).1
    let h := PreparedPayloadTrieArrayBatch.heapBound legacy commands
    ∃ t pay out fresh updated reference,
      t ≤ PreparedPayloadTrieArrayBatch.instructionBound legacy.next commands ∧
      fresh.length ≤ PreparedPayloadTrieArrayBatch.cellBound legacy.next commands ∧
      Run PayloadTrieReserveCommandProgram.program t pay input [] out ∧ out.heap = input.heap++fresh ∧
      out.source = tape ∧ (eraseState out).stack = [] ∧
      PayloadTrieReserveCommandProgram.OutputSpec (eraseState out) (some updated) ∧ updated.Represents reference ∧
      Trie (eraseState out).heap (eraseState input).registers.d migrated.tree ∧
      BoolList (eraseState out).heap (eraseState out).registers.d reference.next ∧
      Represents (CachedReferenceHeap.append s c).1 reference (value legacy.next) ∧
      value reference.next = value legacy.next+3*s.cells.size+11 ∧
      (∀ q, q < value legacy.next ∨ value legacy.next+3*s.cells.size+11 ≤ q →
        BinaryPayloadStore.observe q reference.slots = BinaryPayloadStore.observe q legacy.slots) ∧
      (attempt PayloadTrieReserveCommandProgram.program out).result = none ∧
      (prepare s c bases legacy tape).2+pay+(attempt PayloadTrieReserveCommandProgram.program out).operations ≤
        operandBudget H B+PreparedPayloadTrieArrayBatch.prepareBound legacy commands+completeBound 244 h h t+12 := by
  let reqs := requests s c bases
  let layout := parts s c bases
  let migrated := (BinaryPayloadTrie.ofStorePaid legacy).1
  have exactParts : layout.1 = reqs.map Part.ofRequest := parts_exact s c bases
  have extent : totalSpan reqs = 3*s.cells.size+11 := span s c bases
  have price := parts_paid bases size bounded cell
  change layout.2 ≤ operandBudget H B at price
  let script := generate migrated.next layout.1
  let input := (prepare s c bases legacy tape).1
  let h := PreparedPayloadTrieArrayBatch.heapBound legacy layout.1
  have closed := PreparedPayloadTrieArrayBatch.push legacy tape reqs ready
  rw [← exactParts] at closed
  obtain ⟨t,pay,out,fresh,updated,reference,steps,cells,ran,heap,source,stack,
    result,rep,oldTrie,limit,stored,endAddress,kept,stop,paid⟩ := closed
  rw [extent] at endAddress kept
  have valueEnd : value reference.next = value legacy.next+3*s.cells.size+11 := by omega
  have stable (q : ℕ) (outside : q < value legacy.next ∨ value legacy.next+3*s.cells.size+11 ≤ q) :
      BinaryPayloadStore.observe q reference.slots = BinaryPayloadStore.observe q legacy.slots :=
    kept q (by omega)
  obtain ⟨heapSize,prepCost,time,space⟩ := PreparedPayloadTrieArrayBatch.budgets legacy layout.1
  have charged : completeBound 244 (PreparedPayloadTrieArrayBatch.heapBudget migrated script)
      (PreparedPayloadTrieArrayBatch.heapBudget migrated script) t ≤ completeBound 244 h h t := by
    change PreparedPayloadTrieArrayBatch.heapBudget migrated script ≤ h at heapSize
    unfold completeBound ImmutableReferenceSimulation.runBound ImmutableReferenceSimulation.stepBound
    gcongr
  refine ⟨t,pay,out,fresh,updated,reference,steps.trans time,cells.trans space,ran,heap,source,stack,result,rep,oldTrie,
    limit,arrays stored,valueEnd,stable,stop,?_⟩
  change layout.2+(PreparedPayloadTrieArrayBatch.prepare legacy layout.1 tape).2+12+pay+
      (attempt PayloadTrieReserveCommandProgram.program out).operations ≤
    operandBudget H B+PreparedPayloadTrieArrayBatch.prepareBound legacy layout.1+completeBound 244 h h t+12
  change (PreparedPayloadTrieArrayBatch.prepare legacy layout.1 tape).2+pay+
      (attempt PayloadTrieReserveCommandProgram.program out).operations ≤
    PreparedPayloadTrieArrayBatch.preparationBudget legacy script+
      completeBound 244 (PreparedPayloadTrieArrayBatch.heapBudget migrated script)
        (PreparedPayloadTrieArrayBatch.heapBudget migrated script) t at paid
  change PreparedPayloadTrieArrayBatch.preparationBudget legacy script ≤
    PreparedPayloadTrieArrayBatch.prepareBound legacy layout.1 at prepCost
  omega

end DirectedFlowCutGap.AddressedCachedHeapAppend
