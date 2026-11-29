import DirectedFlowCutGap.AddressedArrayContinuation
import DirectedFlowCutGap.AddressedCachedHeapAppend

/-! A further cache append uses the result root and extent left in the prior
machine state, and appends only the new command records and result cells. -/
namespace DirectedFlowCutGap.AddressedCachedHeapContinuation

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadTrie (Store)
open PayloadTrieArrayBatch (Ready totalSpan)
open PayloadTrieReadProgram (Trie)
open PreparedPayloadTrieArrayBatch (generate Part)
open ReusableAddressedHeap (Fits)
open PackedBooleanConstructor (eraseHeap_append)

def prepare (prior : BitState 244) (logicalExtent : Bits) (cache : CachedReferenceHeap.Store)
    (cell : Cell Bits) (sources : AddressedCachedHeapAppend.Sources) : BitState 244 × ℕ :=
  let plan := AddressedCachedHeapAppend.parts cache cell sources
  let script := generate logicalExtent plan.1
  let encoded := AddressedArrayContinuation.prepare prior script
  (encoded.1,plan.2+script.work+encoded.2+12)

theorem append (prior : BitState 244) (s : Store) (legacy : BinaryPayloadStore.Store)
    (cache : CachedReferenceHeap.Store) (cell : Cell Bits) (sources : AddressedCachedHeapAppend.Sources)
    (fits : Fits prior) (same : s.Represents legacy)
    (extent : BoolList (eraseState prior).heap (eraseState prior).registers.d s.next)
    (trie : Trie (eraseState prior).heap (eraseState prior).registers.b s.tree)
    (ready : Ready legacy (value legacy.next) (AddressedCachedHeapAppend.requests cache cell sources))
    {H B : ℕ} (size : cache.cells.size ≤ H) (bounded : Heap.Bounded B cache.cells.toList) (c : cell.Bounded B) :
    let input := (prepare prior s.next cache cell sources).1
    let script := generate s.next (AddressedCachedHeapAppend.parts cache cell sources).1
    let h := AddressedArrayContinuation.records prior script
    ∃ t pay out extra updated reference,
      t ≤ PayloadTrieReserveCommandProgram.stepBudget s script.commands script.count ∧
      extra.length ≤ AddressedArrayContinuation.cells script+
        PayloadTrieReserveCommandProgram.cellBudget s script.commands script.count ∧
      Run PayloadTrieReserveCommandProgram.program t pay input [] out ∧ out.heap = prior.heap++extra ∧
      Fits out ∧ out.source = prior.source ∧ (eraseState out).stack = (eraseState prior).stack ∧
      Trie (eraseState out).heap (eraseState prior).registers.b s.tree ∧
      PayloadTrieReserveCommandProgram.OutputSpec (eraseState out) (some updated) ∧ updated.Represents reference ∧
      BoolList (eraseState out).heap (eraseState out).registers.d reference.next ∧
      AddressedCachedHeapAppend.Represents (CachedReferenceHeap.append cache cell).1 reference (value legacy.next) ∧
      value reference.next = value legacy.next+3*cache.cells.size+11 ∧
      (∀ q, q < value legacy.next ∨ value legacy.next+3*cache.cells.size+11 ≤ q →
        BinaryPayloadStore.observe q reference.slots = BinaryPayloadStore.observe q legacy.slots) ∧
      (attempt PayloadTrieReserveCommandProgram.program out).result = none ∧
      (prepare prior s.next cache cell sources).2+pay+(attempt PayloadTrieReserveCommandProgram.program out).operations ≤
        AddressedCachedHeapAppend.operandBudget H B+script.work+64*h^3+
          18*PreparedPayloadTrieCommands.scriptSize script.commands+37+completeBound 244 h h t := by
  let plan := AddressedCachedHeapAppend.parts cache cell sources
  let reqs := AddressedCachedHeapAppend.requests cache cell sources
  let script := generate s.next plan.1
  let h := AddressedArrayContinuation.records prior script
  have metadata : plan.1 = reqs.map Part.ofRequest := AddressedCachedHeapAppend.parts_exact cache cell sources
  have q := AddressedArrayContinuation.run prior s legacy reqs fits same extent trie ready
  rw [← metadata] at q
  obtain ⟨t,pay,out,extra,time,cells,ran,heap,fitsOut,tape,stack,oldRoot,
    ⟨updated,reference,result,rep,limit,stored,length,stable⟩,stop,paid⟩ := q
  have region : totalSpan reqs = 3*cache.cells.size+11 := AddressedCachedHeapAppend.span cache cell sources
  rw [region] at length stable
  have height : value reference.next = value legacy.next+3*cache.cells.size+11 := by omega
  have unchanged (q : ℕ) (outside : q < value legacy.next ∨ value legacy.next+3*cache.cells.size+11 ≤ q) :
      BinaryPayloadStore.observe q reference.slots = BinaryPayloadStore.observe q legacy.slots :=
    stable q (by omega)
  refine ⟨t,pay,out,extra,updated,reference,time,cells,ran,heap,fitsOut,tape,stack,oldRoot,
    result,rep,limit,AddressedCachedHeapAppend.arrays stored,height,unchanged,stop,?_⟩
  have price : plan.2 ≤ AddressedCachedHeapAppend.operandBudget H B :=
    AddressedCachedHeapAppend.parts_paid sources size bounded c
  change script.work+(AddressedArrayContinuation.prepare prior script).2+pay+
    (attempt PayloadTrieReserveCommandProgram.program out).operations ≤
      script.work+64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25+completeBound 244 h h t at paid
  change plan.2+script.work+(AddressedArrayContinuation.prepare prior script).2+12+pay+
    (attempt PayloadTrieReserveCommandProgram.program out).operations ≤
      AddressedCachedHeapAppend.operandBudget H B+script.work+64*h^3+
        18*PreparedPayloadTrieCommands.scriptSize script.commands+37+completeBound 244 h h t
  omega

set_option maxHeartbeats 800000 in
/-- Two consecutive cache appends retain the input and intermediate trie
roots in the final heap. The second uses the first appended arrays as its
source and builds only its own metadata. -/
theorem twice (cache : CachedReferenceHeap.Store) (a b : Cell Bits)
    (sources : AddressedCachedHeapAppend.Sources) (legacy : BinaryPayloadStore.Store) (tape : Bits)
    (ready : Ready legacy (value legacy.next) (AddressedCachedHeapAppend.requests cache a sources))
    {H B : ℕ} (size : cache.cells.size ≤ H) (bounded : Heap.Bounded B cache.cells.toList)
    (aFits : a.Bounded B) (bFits : b.Bounded B) :
    let input := (AddressedCachedHeapAppend.prepare cache a sources legacy tape).1
    let mid := (CachedReferenceHeap.append cache a).1
    let final := (CachedReferenceHeap.append mid b).1
    ∃ t₁ q₁ first trie₁ ref₁ t₂ q₂ out trie₂ ref₂ initialExtra more,
      Run PayloadTrieReserveCommandProgram.program t₁ q₁ input [] first ∧
      PayloadTrieReserveCommandProgram.OutputSpec (eraseState first) (some trie₁) ∧ trie₁.Represents ref₁ ∧
      (attempt PayloadTrieReserveCommandProgram.program first).result = none ∧
      Run PayloadTrieReserveCommandProgram.program t₂ q₂
        (prepare first trie₁.next mid b (AddressedCachedHeapAppend.sourcesAt mid legacy.next)).1 [] out ∧
      PayloadTrieReserveCommandProgram.OutputSpec (eraseState out) (some trie₂) ∧ trie₂.Represents ref₂ ∧
      (attempt PayloadTrieReserveCommandProgram.program out).result = none ∧
      first.heap = input.heap++initialExtra ∧ out.heap = first.heap++more ∧ out.source = tape ∧
      Trie (eraseState out).heap (eraseState input).registers.d (BinaryPayloadTrie.ofStorePaid legacy).1.tree ∧
      Trie (eraseState out).heap (eraseState first).registers.b trie₁.tree ∧
      AddressedCachedHeapAppend.Represents mid ref₁ (value legacy.next) ∧
      AddressedCachedHeapAppend.Represents final ref₂ (value ref₁.next) ∧
      value ref₂.next = value legacy.next+6*cache.cells.size+25 ∧
      (∀ q, q < value legacy.next ∨ value ref₂.next ≤ q →
        BinaryPayloadStore.observe q ref₂.slots = BinaryPayloadStore.observe q legacy.slots) := by
  let input := (AddressedCachedHeapAppend.prepare cache a sources legacy tape).1
  let mid := (CachedReferenceHeap.append cache a).1
  have midSize : mid.cells.size = cache.cells.size+1 := by
    change (cache.cells.push a).size = cache.cells.size+1
    exact Array.size_push a
  have midBound : mid.cells.size ≤ H+1 := by omega
  have cached : Heap.Bounded B mid.cells.toList := by
    intro c present
    change c ∈ (cache.cells.push a).toList at present
    rw [Array.toList_push] at present
    rcases List.mem_append.mp present with old | new
    · exact bounded c old
    · have equality : c = a := List.mem_singleton.mp new
      exact equality ▸ aFits
  obtain ⟨t₁,q₁,first,extra,trie₁,ref₁,_,_,ran,heap,tapeFirst,_,result,trieRef,retained,extent,
    firstLayout,grew,unchanged,firstStop,_⟩ :=
    AddressedCachedHeapAppend.append cache a sources legacy tape size bounded aFits ready
  let s := (BinaryPayloadTrie.ofStorePaid legacy).1
  let parts := (AddressedCachedHeapAppend.parts cache a sources).1
  have fitsIn : Fits input :=
    AddressedArrayContinuation.packed_fits s (generate s.next parts) tape
  have fitsFirst := ReusableAddressedHeap.run ran fitsIn
  have shelf : value legacy.next+mid.cells.size+mid.cellPrefix.size+mid.countPrefix.size+6 ≤ value ref₁.next := by
    rw [mid.cell_size,mid.count_size]
    omega
  have readyAgain := AddressedCachedHeapAppend.ready_of_layout mid b legacy.next ref₁ firstLayout shelf
  have newExtent : BoolList (eraseState first).heap (eraseState first).registers.d trie₁.next := by
    rwa [trieRef.1]
  have newRoot : Trie (eraseState first).heap (eraseState first).registers.b trie₁.tree := result.2
  obtain ⟨t₂,q₂,out,more,trie₂,ref₂,_,_,continued,shape,_,tapeLast,_,previousRoot,finalStatus,finalRef,
    _,finalLayout,newSize,outside,finalStop,_⟩ :=
    append first trie₁ ref₁ mid b (AddressedCachedHeapAppend.sourcesAt mid legacy.next)
      fitsFirst trieRef newExtent newRoot readyAgain midBound cached bFits
  have original : Trie (eraseState out).heap (eraseState input).registers.d (BinaryPayloadTrie.ofStorePaid legacy).1.tree := by
    change Trie (eraseHeap out.heap) _ _
    rw [shape,eraseHeap_append]
    exact PayloadTrieWriteProgram.trie_extend retained _
  refine ⟨t₁,q₁,first,trie₁,ref₁,t₂,q₂,out,trie₂,ref₂,extra,more,ran,result,trieRef,firstStop,
    continued,finalStatus,finalRef,finalStop,heap,shape,tapeLast.trans tapeFirst,original,previousRoot,
    firstLayout,finalLayout,by omega,?_⟩
  intro q frame
  exact (outside q (by omega)).trans (unchanged q (by omega))

end DirectedFlowCutGap.AddressedCachedHeapContinuation
