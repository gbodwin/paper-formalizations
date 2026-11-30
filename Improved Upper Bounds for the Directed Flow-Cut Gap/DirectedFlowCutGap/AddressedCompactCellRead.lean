import DirectedFlowCutGap.AddressedCompactReadback
import DirectedFlowCutGap.AddressedCachedCellRead

/-! Use the logical address to read one interleaved cache cell. The index
bound is checked in binary and all prior physical records stay readable. -/
namespace DirectedFlowCutGap.AddressedCompactCellRead

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open AddressedCompactAppend (Represents position record)
open AddressedCompactReadback (Ready query query_spec queryBudget)

def cellKey (base index : Bits) : Bits × ℕ :=
  let two := addCanonical index index
  let three := addCanonical two.1 index
  let start := addCanonical base three.1
  (start.1,two.2+three.2+start.2+5)

theorem cellKey_value (base index : Bits) : value (cellKey base index).1=position (value base) (value index) 0 := by
  simp only [cellKey,(canonical_values _ _).1,position,Fin.val_zero]
  omega

def keyWidth (base index : Bits) : ℕ := base.length+3*index.length+3

theorem cellKey_paid (base index : Bits) :
    (cellKey base index).1.length ≤ keyWidth base index ∧
    (cellKey base index).2 ≤ 96*(keyWidth base index+2)+5 := by
  let two := addCanonical index index
  let three := addCanonical two.1 index
  let start := addCanonical base three.1
  let W := keyWidth base index
  have a : two.1.length ≤ 2*index.length+1 := by
    have first := AddressedCachedHeapOperands.sum_width index index
    change two.1.length ≤ _ at first
    omega
  have b : three.1.length ≤ 3*index.length+2 := by
    have second := AddressedCachedHeapOperands.sum_width two.1 index
    change three.1.length ≤ _ at second
    omega
  have c : start.1.length ≤ base.length+three.1.length+1 := AddressedCachedHeapOperands.sum_width ..
  have x : index.length ≤ W := by unfold W keyWidth; omega
  have y : two.1.length ≤ W := by unfold W keyWidth; omega
  have z : three.1.length ≤ W := by unfold W keyWidth; omega
  have v : base.length ≤ W := by unfold W keyWidth; omega
  have m₁ : two.2 ≤ 32*(W+2) := (canonical_charges x x).1
  have m₂ : three.2 ≤ 32*(W+2) := (canonical_charges y x).1
  have m₃ : start.2 ≤ 32*(W+2) := (canonical_charges v z).1
  refine ⟨?_,?_⟩
  · change start.1.length ≤ keyWidth base index
    unfold keyWidth
    omega
  · change two.2+three.2+start.2+5 ≤ 96*(W+2)+5
    omega

structure Result where
  state : BitState 244
  cell : Option (Cell Bits)
  operations : ℕ

def read (prior : BitState 244) (base length index : Bits) : Option Result :=
  let valid := BinaryArithmetic.compare index length
  if valid.less then
    let key := cellKey base index
    (query prior key.1).map fun got =>
      let start := valid.steps+key.2+got.operations+8
      match got.payload with
      | none => ⟨got.state,none,start⟩
      | some word =>
        let result := AddressedCachedCellRead.decode word
        ⟨got.state,result.1,start+result.2⟩
  else
    some ⟨prior,none,valid.steps+8⟩

def budget (h : ℕ) (base length index : Bits) : ℕ :=
  let W := keyWidth base index
  16*(index.length+length.length+1)+96*(W+2)+5+queryBudget h W+8*h+18

set_option maxHeartbeats 1100000 in
theorem read_spec (prior : BitState 244) (typed : BinaryPayloadTrie.Store)
    (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store) (base : ℕ)
    (baseBits length index : Bits) (ready : Ready prior typed) (same : typed.Represents legacy)
    (packed : Represents cache legacy base) (bias : value baseBits=base) (size : value length=cache.cells.size) :
    ∃ got extra,
      read prior baseBits length index=some got ∧ got.cell=cache.cells[value index]? ∧
      Ready got.state typed ∧ got.state.heap=prior.heap++extra ∧ extra.length ≤ 2*keyWidth baseBits index+1 ∧
      got.state.registers=prior.registers ∧ got.state.stack=prior.stack ∧ got.state.source=prior.source ∧
      got.operations ≤ budget prior.heap.length baseBits length index := by
  let valid := BinaryArithmetic.compare index length
  let h := prior.heap.length
  let W := keyWidth baseBits index
  have test : valid.steps ≤ 16*(index.length+length.length+1) := (compare_spec index length).2.2.trans (by
    have sum : max index.length length.length ≤ index.length+length.length :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega)
  by_cases inside : value index<cache.cells.size
  · have accepted : valid.less=true := (compare_spec index length).1.mpr (size.symm ▸ inside)
    let key := cellKey baseBits index
    have placed : value key.1=position base (value index) 0 := by
      rw [cellKey_value,bias]
    let cell := cache.cells[value index]
    let digits := AddressedCachedHeapAppend.encodeCell cell
    have stored : BinaryPayloadStore.observe (value key.1) legacy.slots=some digits := by
      rw [placed,packed.stored _ inside 0]
      simp only [record,Fin.val_zero,Array.getElem?_eq_getElem inside,Option.map_some,Option.getD_some,digits,cell]
    obtain ⟨found,more,queryDone,observed,reached,heap,space,regs,stack,tape,paid⟩ :=
      query_spec prior typed legacy key.1 ready same
    have reachedWord : found.payload=some digits := observed.trans stored
    have ⟨value',decodePaid⟩ := AddressedCachedCellRead.decode_exact cell
    change (AddressedCachedCellRead.decode digits).1=some cell at value'
    change (AddressedCachedCellRead.decode digits).2 ≤ 8*digits.length+10 at decodePaid
    have fitsWord : digits.length ≤ h := by
      have fits := AddressedStoredWordBounds.lookup_width ready.trie (trim key.1).1
      rw [← BinaryPayloadTrie.read_key,same.2,BinaryPayloadStore.read_value,stored] at fits
      simpa only [Option.getD_some,eraseState,State.map,eraseHeap,List.length_map] using fits
    obtain ⟨keySize,keyFee⟩ := cellKey_paid baseBits index
    have queryPaid : found.operations ≤ queryBudget h W := paid.trans (by
      dsimp only [queryBudget,AddressedCachedHeapReadback.readBudget,completeBound,ImmutableReferenceSimulation.stepBound,runBound,h]
      gcongr)
    have raw : (BinaryArithmetic.compare index length).less=true := accepted
    have rawQuery : query prior (cellKey baseBits index).1=some found := queryDone
    let cost := valid.steps+key.2+found.operations+8+(AddressedCachedCellRead.decode digits).2
    let got : Result := ⟨found.state,some cell,cost⟩
    refine ⟨got,more,?_,?_,reached,heap,?_,regs,stack,tape,?_⟩
    · simp only [read,raw,ite_true,rawQuery,Option.map_some,reachedWord,value',got,cost]
      rfl
    · rw [Array.getElem?_eq_getElem inside]
    · change more.length ≤ 2*W+1
      change key.1.length ≤ W at keySize
      omega
    · change cost ≤ budget h baseBits length index
      dsimp only [cost,budget]
      change key.2 ≤ 96*(W+2)+5 at keyFee
      change _ ≤ 16*(index.length+length.length+1)+96*(W+2)+5+queryBudget h W+8*h+18
      omega
  · have rejected : (BinaryArithmetic.compare index length).less≠true := fun seen =>
      inside (size ▸ (compare_spec index length).1.mp seen)
    let got : Result := ⟨prior,none,valid.steps+8⟩
    refine ⟨got,[],?_,?_,ready,(List.append_nil _).symm,by simp,rfl,rfl,rfl,?_⟩
    · simp only [read,ite_eq_right rejected,got]
      rfl
    · exact (Array.getElem?_eq_none (Nat.le_of_not_gt inside)).symm
    · change valid.steps+8 ≤ budget h baseBits length index
      dsimp only [budget]
      omega

end DirectedFlowCutGap.AddressedCompactCellRead
