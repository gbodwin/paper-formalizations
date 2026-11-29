import DirectedFlowCutGap.AddressedCachedHeapReadback
import DirectedFlowCutGap.AddressedCachedHeapContinuation
import DirectedFlowCutGap.AddressedStoredWordBounds

/-! Feed the three emitted cache operands into the addressed append setup.
The executable takes the existing heap, cache base and retained extent bits.
The cache record occurs only in its agreement theorem. -/
namespace DirectedFlowCutGap.AddressedCachedHeapAppendReadback

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PayloadTrieReadProgram (Trie)
open PreparedPayloadTrieArrayBatch (Part Script generate)
open ReusableAddressedHeap (Fits)
open AddressedCachedHeapOperands (keyWidth sum_width add_bits scalarBudget)

def sources (base : Bits) (size : ℕ) : AddressedCachedHeapAppend.Sources × ℕ :=
  let n := DirectNaturalView.encode size
  let afterHeader := addCanonical base [false,true]
  let payloadOffset := addCanonical n.1 [false,false,true]
  let twice := addCanonical n.1 n.1
  let addressOffset := addCanonical twice.1 [true,true,true]
  let payload := addCanonical base payloadOffset.1
  let addresses := addCanonical base addressOffset.1
  (⟨afterHeader.1,payload.1,addresses.1⟩,
    n.2+afterHeader.2+payloadOffset.2+twice.2+addressOffset.2+payload.2+addresses.2+32)

theorem sources_exact (base : Bits) (cache : CachedReferenceHeap.Store) :
    (sources base cache.cells.size).1 = AddressedCachedHeapAppend.sourcesAt cache base := by
  let n := cache.cells.size
  change AddressedCachedHeapAppend.Sources.mk _ _ _ =
    ⟨(addCanonical base (DirectNaturalView.encode 2).1).1,
     (addCanonical base (DirectNaturalView.encode (n+4)).1).1,
     (addCanonical base (DirectNaturalView.encode (n+cache.cellPrefix.size+6)).1).1⟩
  have last : n+cache.cellPrefix.size+6 = n+n+7 := by rw [cache.cell_size]; unfold n; omega
  rw [last]
  have nums : value ([false,true] : Bits) = 2 ∧ value ([false,false,true] : Bits) = 4 ∧
      value ([true,true,true] : Bits) = 7 := by decide
  simp only [add_bits,DirectNaturalView.encode,value_bits,nums.1,nums.2.1,nums.2.2]
  rfl

theorem sources_paid (base : Bits) (size : ℕ) :
    let k := keyWidth base size
    (sources base size).2 ≤ 16*(k+1)^2+192*(k+2)+32 := by
  let K := keyWidth base size
  let n := DirectNaturalView.encode size
  let a := addCanonical base [false,true]
  let offset := addCanonical n.1 [false,false,true]
  let twice := addCanonical n.1 n.1
  let tail := addCanonical twice.1 [true,true,true]
  let p := addCanonical base offset.1
  let q := addCanonical base tail.1
  have numeral : n.1.length = size.size := Nat.size_eq_bits_len size
  have bound : K = base.length+3*size.size+10 := rfl
  have offsetWidth : offset.1.length ≤ n.1.length+4 := sum_width _ _
  have doubled : twice.1.length ≤ n.1.length+n.1.length+1 := sum_width _ _
  have tailWidth : tail.1.length ≤ twice.1.length+4 := sum_width _ _
  have fee (x y : Bits) (h : x.length ≤ K) (j : y.length ≤ K) : (addCanonical x y).2 ≤ 32*(K+2) :=
    (canonical_charges h j).1
  have px : offset.2 ≤ 32*(K+2) := fee n.1 [false,false,true] (by omega) (by change 3 ≤ K; omega)
  have qx : tail.2 ≤ 32*(K+2) := fee twice.1 [true,true,true] (by omega) (by change 3 ≤ K; omega)
  have aa : a.2 ≤ 32*(K+2) := fee base [false,true] (by omega) (by change 2 ≤ K; omega)
  have two : twice.2 ≤ 32*(K+2) := fee n.1 n.1 (by omega) (by omega)
  have pp : p.2 ≤ 32*(K+2) := fee base offset.1 (by omega) (by omega)
  have qq : q.2 ≤ 32*(K+2) := fee base tail.1 (by omega) (by omega)
  have nFee : n.2 ≤ 16*(K+1)^2 := by
    unfold n
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid size).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
  change n.2+a.2+offset.2+twice.2+tail.2+p.2+q.2+32 ≤ 16*(K+1)^2+192*(K+2)+32
  omega

def plan (base : Bits) (size : ℕ) (c : Cell Bits) (newCounters : Bits × Bits) : List Part × ℕ :=
  let bases := sources base size
  let cell := AddressedCachedHeapAppend.encodeCellPaid c
  ([⟨bases.1.cells,size,cell.1⟩,⟨bases.1.payloadCounters,size+1,newCounters.1⟩,
     ⟨bases.1.addressCounters,size+1,newCounters.2⟩],bases.2+cell.2+32)

theorem plan_exact (base : Bits) (cache : CachedReferenceHeap.Store) (cell : Cell Bits)
    (newCounters : Bits × Bits)
    (agree : newCounters = ((CachedBinaryAppend.counters cache cell).payload.bits,
      (CachedBinaryAppend.counters cache cell).addresses.bits)) :
    (plan base cache.cells.size cell newCounters).1 =
      (AddressedCachedHeapAppend.parts cache cell (AddressedCachedHeapAppend.sourcesAt cache base)).1 := by
  rw [AddressedCachedHeapAppend.parts_exact]
  simp only [plan,sources_exact,(AddressedCachedHeapAppend.encode_paid cell).1,agree,
    AddressedCachedHeapAppend.requests,List.map_cons,List.map_nil,Part.ofRequest,Array.size_map,
    cache.cell_size,cache.count_size]

theorem plan_paid (base : Bits) (size : ℕ) (cell : Cell Bits) (words : Bits × Bits) :
    let k := keyWidth base size
    (plan base size cell words).2 ≤ 16*(k+1)^2+192*(k+2)+16*cellSize cell+72 := by
  have addresses := sources_paid base size
  have data := (AddressedCachedHeapAppend.encode_paid cell).2
  change (sources base size).2+(AddressedCachedHeapAppend.encodeCellPaid cell).2+32 ≤ _
  omega

structure Prepared where
  state : BitState 244
  script : Script
  operations : ℕ

def prepare (width : ℕ) (previous : BitState 244) (base logicalExtent : Bits) (cell : Cell Bits) :
    Option Prepared := do
  let observed ← AddressedCachedHeapReadback.read width previous .r1 base cell
  let parts := plan base observed.size cell observed.words
  let script := generate logicalExtent parts.1
  let stage := AddressedArrayContinuation.prepare observed.state script
  return ⟨stage.1,script,observed.operations+parts.2+script.work+stage.2+16⟩

def records (previous : BitState 244) (base : Bits) (size : ℕ) (script : Script) : ℕ :=
  previous.records+6*keyWidth base size+3+AddressedArrayContinuation.cells script

def chargedBudget (W B : ℕ) (previous : BitState 244) (base : Bits) (size : ℕ) (cell : Cell Bits)
    (script : Script) (steps : ℕ) : ℕ :=
  let k := keyWidth base size
  let h := records previous base size script
  3*AddressedCachedHeapReadback.readBudget (previous.heap.length+6*k+3) W k+
    16*(W+1)^2+32*(k+1)^2+384*(k+2)+16*cellSize cell+scalarBudget W B+185+
    script.work+64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+completeBound 244 h h steps

def CorrectAppend (W B : ℕ) (previous : BitState 244) (base : Bits) (cell : Cell Bits)
    (s : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store) : Prop :=
    ∃ prepared t pay out physical updated reference,
      prepare W previous base s.next cell = some prepared ∧
      prepared.script = generate s.next
        (AddressedCachedHeapAppend.parts cache cell (AddressedCachedHeapAppend.sourcesAt cache base)).1 ∧
      t ≤ PayloadTrieReserveCommandProgram.stepBudget s prepared.script.commands prepared.script.count ∧
      physical.length ≤ 6*keyWidth base cache.cells.size+3+AddressedArrayContinuation.cells prepared.script+
        PayloadTrieReserveCommandProgram.cellBudget s prepared.script.commands prepared.script.count ∧
      Run PayloadTrieReserveCommandProgram.program t pay prepared.state [] out ∧
      out.heap = previous.heap++physical ∧ Fits out ∧ out.source = previous.source ∧
      (eraseState out).stack = (eraseState previous).stack ∧
      PayloadTrieReserveCommandProgram.OutputSpec (eraseState out) (some updated) ∧ updated.Represents reference ∧
      Trie (eraseState out).heap (eraseState previous).registers.b s.tree ∧
      BoolList (eraseState out).heap (eraseState out).registers.d reference.next ∧
      AddressedCachedHeapAppend.Represents (CachedReferenceHeap.append cache cell).1 reference (value legacy.next) ∧
      value reference.next = value legacy.next+3*cache.cells.size+11 ∧
      (∀ q, q < value legacy.next ∨ value legacy.next+3*cache.cells.size+11 ≤ q →
        BinaryPayloadStore.observe q reference.slots = BinaryPayloadStore.observe q legacy.slots) ∧
      reference.next = (addCanonical legacy.next prepared.script.count).1 ∧
      (attempt PayloadTrieReserveCommandProgram.program out).result = none ∧
      prepared.operations+pay+(attempt PayloadTrieReserveCommandProgram.program out).operations ≤
        chargedBudget W B previous base cache.cells.size cell prepared.script t

set_option maxHeartbeats 600000 in
/-- The interpreter takes its newly generated script from the actual reads.
The only additional raw input is the literal logical extent, whose agreement
with the pointer in the entering heap is a hypothesis. The initialized layout supplies
the old data and headers and lies below that extent. -/
theorem append {W B : ℕ} (previous : BitState 244) (base : Bits) (cell : Cell Bits)
    (s : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (fits : Fits previous)
    (trie : Trie (eraseState previous).heap (eraseState previous).registers.b s.tree)
    (extent : BoolList (eraseState previous).heap (eraseState previous).registers.d s.next)
    (same : s.Represents legacy) (layout : AddressedCachedHeapAppend.Represents cache legacy (value base))
    (room : value base+cache.cells.size+cache.cellPrefix.size+cache.countPrefix.size+6 ≤ value legacy.next)
    (cellWidth : cell.Bounded B)
    (lengthWidth : (PreparedLegacyReserveBlock.encodeCount cache.cells.size).1.length ≤ W)
    (payloadWidth : (cache.cellPrefix[cache.cells.size]?.getD 0).bits.length ≤ W)
    (addressWidth : (cache.countPrefix[cache.cells.size]?.getD 0).bits.length ≤ W) :
    CorrectAppend W B previous base cell s legacy cache := by
  unfold CorrectAppend
  let bases := AddressedCachedHeapAppend.sourcesAt cache base
  let request := AddressedCachedHeapAppend.requests cache cell bases
  obtain ⟨seen,queries,read,knownCount,knownCounters,heapAfter,querySize,heldRegisters,heldStack,heldTape,valid,kept,readFee⟩ :=
    AddressedCachedHeapReadback.read_spec previous .r1 base cell s legacy cache fits trie same layout
      cellWidth lengthWidth payloadWidth addressWidth
  let generated := plan base seen.size cell seen.words
  have planMatch : generated.1 = (AddressedCachedHeapAppend.parts cache cell bases).1 := by
    unfold generated
    rw [knownCount,plan_exact base cache cell seen.words knownCounters]
  have scriptInput : generated.1 = request.map Part.ofRequest :=
    planMatch.trans (AddressedCachedHeapAppend.parts_exact cache cell bases)
  let script := generate s.next generated.1
  have inputTrie : Trie (eraseState seen.state).heap (eraseState seen.state).registers.b s.tree := by
    have raw := congrArg (fun r : Registers Bits => value r.b) heldRegisters
    change (eraseState seen.state).registers.b = (eraseState previous).registers.b at raw
    rw [raw]
    exact kept
  have inputExtent : BoolList (eraseState seen.state).heap (eraseState seen.state).registers.d s.next := by
    have raw := congrArg (fun r : Registers Bits => value r.d) heldRegisters
    change (eraseState seen.state).registers.d = (eraseState previous).registers.d at raw
    change BoolList (eraseHeap seen.state.heap) _ _
    rw [raw,heapAfter,PackedBooleanConstructor.eraseHeap_append]
    exact PackedBooleanConstructor.boolList_extend extent _
  have ready := AddressedCachedHeapAppend.ready_of_layout cache cell base legacy layout room
  have done := AddressedArrayContinuation.run_exact_extent seen.state s legacy request valid same inputExtent inputTrie ready
  rw [← scriptInput] at done
  obtain ⟨t,pay,out,fresh,steps,space,ran,heap,validOut,source,stack,oldRoot,
    ⟨updated,reference,status,rep,field,outLayout,length,canonical,stable⟩,stopped,spent⟩ := done
  let metadata := AddressedArrayContinuation.prepare seen.state script
  let prepared : Prepared :=
    ⟨metadata.1,script,seen.operations+generated.2+script.work+metadata.2+16⟩
  have span : PayloadTrieArrayBatch.totalSpan request = 3*cache.cells.size+11 :=
    AddressedCachedHeapAppend.span cache cell bases
  have sameStack : (eraseState seen.state).stack = (eraseState previous).stack :=
    congrArg (List.map (Frame.map value)) heldStack
  refine ⟨prepared,t,pay,out,queries++fresh,updated,reference,?_,congrArg (generate s.next) planMatch,steps,?_,ran,?_,validOut,source.trans heldTape,
    stack.trans sameStack,status,rep,?_,field,AddressedCachedHeapAppend.arrays outLayout,?_,?_,canonical,stopped,?_⟩
  · simp [prepare,read,prepared,metadata,script,generated]
  · simp only [List.length_append]
    change queries.length+fresh.length ≤ 6*keyWidth base cache.cells.size+3+
      AddressedArrayContinuation.cells script+PayloadTrieReserveCommandProgram.cellBudget s script.commands script.count
    change fresh.length ≤ AddressedArrayContinuation.cells script+
      PayloadTrieReserveCommandProgram.cellBudget s script.commands script.count at space
    omega
  · rw [heap,heapAfter,List.append_assoc]
  · have raw := congrArg (fun r : Registers Bits => value r.b) heldRegisters
    change (eraseState seen.state).registers.b = (eraseState previous).registers.b at raw
    rwa [raw] at oldRoot
  · rw [span] at length
    omega
  · intro q away
    apply stable
    rw [span]
    exact away
  · let k := keyWidth base cache.cells.size
    let h := records previous base cache.cells.size script
    let actual := AddressedArrayContinuation.records seen.state script
    have heapSize : actual ≤ h := by
      unfold actual AddressedArrayContinuation.records h records State.records
      rw [heldStack,heapAfter,List.length_append]
      omega
    have cap := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left heapSize 3)
    have stepsFee : completeBound 244 actual actual t ≤ completeBound 244 h h t := by
      unfold completeBound runBound ImmutableReferenceSimulation.stepBound
      gcongr
    have planFee := plan_paid base seen.size cell seen.words
    change generated.2 ≤ 16*(keyWidth base seen.size+1)^2+192*(keyWidth base seen.size+2)+16*cellSize cell+72 at planFee
    have measuredWidth : keyWidth base seen.size = k := congrArg (keyWidth base) knownCount
    rw [measuredWidth] at planFee
    change generated.2 ≤ 16*(k+1)^2+192*(k+2)+16*cellSize cell+72 at planFee
    change seen.operations ≤ 3*AddressedCachedHeapReadback.readBudget (previous.heap.length+6*k+3) W k+
      16*(W+1)^2+(16*(k+1)^2+192*(k+2)+32)+scalarBudget W B+40 at readFee
    change script.work+metadata.2+pay+(attempt PayloadTrieReserveCommandProgram.program out).operations ≤
      script.work+64*actual^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25+
        completeBound 244 actual actual t at spent
    change seen.operations+generated.2+script.work+metadata.2+16+pay+
      (attempt PayloadTrieReserveCommandProgram.program out).operations ≤
      3*AddressedCachedHeapReadback.readBudget (previous.heap.length+6*k+3) W k+
        16*(W+1)^2+32*(k+1)^2+384*(k+2)+16*cellSize cell+scalarBudget W B+185+
        script.work+64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+completeBound 244 h h t
    omega


/-- A complete stored word has fewer spine positions than physical heap
cells. The input heap length therefore supplies the read width for a
represented cache, with no separate payload-width hypothesis. -/
theorem append_from_heap {B : ℕ} (previous : BitState 244) (base : Bits) (cell : Cell Bits)
    (s : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (fits : Fits previous)
    (trie : Trie (eraseState previous).heap (eraseState previous).registers.b s.tree)
    (extent : BoolList (eraseState previous).heap (eraseState previous).registers.d s.next)
    (same : s.Represents legacy) (layout : AddressedCachedHeapAppend.Represents cache legacy (value base))
    (room : value base+cache.cells.size+cache.cellPrefix.size+cache.countPrefix.size+6 ≤ value legacy.next)
    (cellWidth : cell.Bounded B) :
    CorrectAppend previous.heap.length B previous base cell s legacy cache := by
  obtain ⟨length,payload,addresses⟩ :=
    AddressedStoredWordBounds.operand_widths previous .r1 base s legacy cache trie same layout
  exact append previous base cell s legacy cache fits trie extent same layout room cellWidth length payload addresses

end DirectedFlowCutGap.AddressedCachedHeapAppendReadback
