import DirectedFlowCutGap.AddressedCachedHeapAppendReadback

/-! Emit the retained logical extent from its actual pointer, then feed the
same literal digits to the read-backed append preparation. -/
namespace DirectedFlowCutGap.AddressedRetainedExtent

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open ReusableAddressedHeap (Fits)
open PayloadTrieReadProgram (Trie)
open AddressedCachedHeapAppendReadback (Prepared CorrectAppend)
open AddressedExecutionReadback (execute execute_exact)

def input (prior : BitState 244) : BitState 5 :=
  ⟨prior.heap,prior.next,⟨prior.registers.d,[],[],[]⟩,[],0,prior.source⟩

private def emitted (event : Event) : Option Bool :=
  match event with | .emit bit => some bit | .request _ => none

def read (prior : BitState 244) : Option (Bits × ℕ) :=
  let width := prior.heap.length
  match execute HeapWordEmit.program (4*width+1) (input prior) with
  | none => none
  | some got =>
    if got.state.pc = 4 then
      some (got.events.filterMap emitted,got.operations+4*got.events.length+4*width+16)
    else none

def budget (h : ℕ) : ℕ := completeBound 5 h h (4*h+1)+8*h+8*(4*h+2)+4*h+16

private theorem decode (word : Bits) : (word.map Event.emit).filterMap emitted = word := by
  induction word with
  | nil => rfl
  | cons b word ih => simp [emitted,ih]

theorem read_spec (prior : BitState 244) (extent : Bits) (fits : Fits prior)
    (stored : BoolList (eraseState prior).heap (eraseState prior).registers.d extent) :
    ∃ operations, read prior = some (extent,operations) ∧ operations ≤ budget (prior.heap.length+1) := by
  let h := prior.heap.length+1
  let width := prior.heap.length
  let start := input prior
  have ready : start.Bounded h h := by
    have allows : prior.heap.length ≤ h := by unfold h; omega
    refine ⟨?_,fits.2.2.1.trans allows,?_,?_,?_⟩
    · change prior.heap.length+0+1 ≤ h
      rfl
    · intro cell present
      exact (fits.2.2.2.1 cell present).mono allows
    · exact ⟨fits.2.2.2.2.1.2.2.2.trans allows,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    · intro frame found
      cases found
  have len := AddressedStoredWordBounds.length_lt stored
  have widthBound : extent.length ≤ width := by
    change extent.length < (eraseHeap prior.heap).length at len
    simpa only [eraseHeap,List.length_map] using len.le
  have quick : 4*extent.length+1 ≤ 4*width+1 := by omega
  obtain ⟨pay,out,ran,_,_,pc,halt,charged⟩ := HeapWordEmit.emit_bit start ready rfl stored
  have actual := execute_exact ran halt (4*width+1) quick
  let fee := pay+(attempt HeapWordEmit.program out).operations+8*extent.length+
    8*(4*extent.length+2)+4*width+16
  refine ⟨fee,?_,?_⟩
  · have exactRun : execute HeapWordEmit.program (4*prior.heap.length+1) (input prior) = _ := actual
    simp only [read,exactRun,pc,ite_true,decode,List.length_map,Option.some.injEq,Prod.mk.injEq]
    change True ∧ _ = fee
    refine ⟨trivial,?_⟩
    unfold fee
    omega
  · have under : completeBound 5 h h (4*extent.length+1) ≤ completeBound 5 h h (4*h+1) := by
      have size : extent.length ≤ h := by unfold width at widthBound; unfold h; omega
      unfold completeBound runBound ImmutableReferenceSimulation.stepBound
      gcongr
    change fee ≤ budget h
    unfold fee budget
    have w : width ≤ h := by unfold width h; omega
    omega

def prepare (prior : BitState 244) (base : Bits) (cell : Cell Bits) : Option (Bits × Prepared) :=
  (read prior).bind fun extent =>
    (AddressedCachedHeapAppendReadback.prepare prior.heap.length prior base extent.1 cell).map
      fun ready => (extent.1,{ready with operations := ready.operations+extent.2+12+4*prior.heap.length+8})

theorem prepare_spec {B : ℕ} (prior : BitState 244) (base : Bits) (cell : Cell Bits)
    (s : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (fits : Fits prior) (trie : Trie (eraseState prior).heap (eraseState prior).registers.b s.tree)
    (extent : BoolList (eraseState prior).heap (eraseState prior).registers.d s.next)
    (same : s.Represents legacy) (layout : AddressedCachedHeapAppend.Represents cache legacy (value base))
    (room : value base+cache.cells.size+cache.cellPrefix.size+cache.countPrefix.size+6 ≤ value legacy.next)
    (cellWidth : cell.Bounded B) :
    ∃ pay, read prior = some (s.next,pay) ∧ pay ≤ budget (prior.heap.length+1) ∧
      prepare prior base cell =
        (AddressedCachedHeapAppendReadback.prepare prior.heap.length prior base s.next cell).map
          (fun p => (s.next,{p with operations := p.operations+pay+12+4*prior.heap.length+8})) ∧
      CorrectAppend prior.heap.length B prior base cell s legacy cache := by
  obtain ⟨pay,actual,cap⟩ := read_spec prior s.next fits extent
  refine ⟨pay,actual,cap,?_,AddressedCachedHeapAppendReadback.append_from_heap prior base cell s legacy cache
    fits trie extent same layout room cellWidth⟩
  simp only [prepare,actual,Option.bind_some]

end DirectedFlowCutGap.AddressedRetainedExtent
