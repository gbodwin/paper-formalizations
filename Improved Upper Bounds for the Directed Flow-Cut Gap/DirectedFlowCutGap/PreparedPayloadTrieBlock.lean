import DirectedFlowCutGap.PayloadTrieBlockProgram
import DirectedFlowCutGap.PreparedPayloadTrie

/-! Paid preparation constructs the binary address schedule, its physical
linked table, the supplied trie once, and the logical extent. -/
namespace DirectedFlowCutGap.PreparedPayloadTrieBlock

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadTrie (Store)
open PayloadTrieReadProgram (Trie)
open PayloadTrieBlockProgram (Schedule schedule)
open PackedBooleanConstructor (heapBound_mono)

private def canonicalPair (row : Bits × Bits) : Bits × Bits :=
  ((trim row.1).1,(trim row.2).1)

def makeSchedule (a b : Bits) : ℕ → List (Bits × Bits) × ℕ
  | 0 => ([],1)
  | count+1 =>
    let src := trim a
    let dst := trim b
    let nextSrc := addCanonical a [true]
    let nextDst := addCanonical b [true]
    let later := makeSchedule nextSrc.1 nextDst.1 count
    ((src.1,dst.1)::later.1,src.2+dst.2+nextSrc.2+nextDst.2+later.2+16)

private theorem advance_width (a : Bits) : (addCanonical a [true]).1.length ≤ a.length+2 := by
  have added := (add_spec false a [true]).2.1
  have reduced := (trim_spec (add false a [true]).1).2.2.1
  change (trim (add false a [true]).1).1.length ≤ _
  change (add false a [true]).1.length ≤ max a.length 1+1 at added
  have maxWidth : max a.length 1 ≤ a.length+1 := max_le (by omega) (by omega)
  omega

private theorem schedule_length (a b : Bits) (count : ℕ) : (schedule a b count).length = count := by
  induction count generalizing a b with
  | zero => rfl
  | succ count ih => simp [schedule,ih]

private theorem schedule_spec (a b : Bits) (count B : ℕ)
    (sourceWidth : a.length+2*count ≤ B) (destinationWidth : b.length+2*count ≤ B) :
    (makeSchedule a b count).1 = (schedule a b count).map canonicalPair ∧
      (makeSchedule a b count).2 ≤ count*(100*(B+2))+1 ∧
      ∀ pair ∈ schedule a b count, pair.1.length ≤ B ∧ pair.2.length ≤ B := by
  induction count generalizing a b with
  | zero => simp [makeSchedule,schedule]
  | succ count ih =>
    have nextSource := advance_width a
    have nextDestination := advance_width b
    obtain ⟨exactWords,laterPaid,moreWidth⟩ :=
      ih (addCanonical a [true]).1 (addCanonical b [true]).1 (by omega) (by omega)
    have one : ([true] : Bits).length ≤ B := by change 1 ≤ B; omega
    have addSource := (canonical_charges (show a.length ≤ B by omega) one).1
    have addDestination := (canonical_charges (show b.length ≤ B by omega) one).1
    have trimSource := (trim_spec a).2.2.2
    have trimDestination := (trim_spec b).2.2.2
    refine ⟨by simp [makeSchedule,schedule,canonicalPair,exactWords],?_,?_⟩
    · rw [makeSchedule,Nat.succ_mul]
      dsimp only
      omega
    · intro pair mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨by dsimp; omega,by dsimp; omega⟩
      · exact moreWidth pair later

private theorem asSchedule {heap : NaturalHeap} {root : ℕ} {rows : List (Bits × Bits)}
    (written : WordPairTableRead.Table heap root (rows.map canonicalPair)) :
    Schedule heap root rows := by
  induction rows generalizing root with
  | nil =>
    change WordPairTableRead.Table heap root [] at written
    cases written with | nil leaf => exact .nil leaf
  | cons pair rest ih =>
    rcases pair with ⟨a,b⟩
    change WordPairTableRead.Table heap root (canonicalPair (a,b)::rest.map canonicalPair) at written
    cases written with
    | cons top row lhs rhs rest => exact .cons top row lhs rhs (ih rest)

private theorem stored_bound {rows : List (Bits × Bits)} {B : ℕ}
    (parts : ∀ pair ∈ rows, pair.1.length ≤ B ∧ pair.2.length ≤ B) :
    PackedWordPairTable.storedBits (rows.map canonicalPair) ≤ rows.length*(2*B) := by
  induction rows with
  | nil => simp
  | cons pair rest ih =>
    have head := parts pair (by simp)
    have tail := ih fun p member => parts p (List.mem_cons_of_mem pair member)
    have first := (trim_spec pair.1).2.2.1
    have second := (trim_spec pair.2).2.2.1
    simp only [List.map_cons,PackedWordPairTable.storedBits_cons,canonicalPair,List.length_cons]
    rw [Nat.succ_mul rest.length (2*B)]
    omega

private theorem budget_bounds (rows : List (Bits × Bits)) (limit : Bits) {B : ℕ}
    (limitWidth : limit.length ≤ B)
    (parts : ∀ pair ∈ rows, pair.1.length ≤ B ∧ pair.2.length ≤ B) :
    PayloadTrieBlockProgram.stepBudget rows limit ≤ rows.length*(56*B+51)+1 ∧
    PayloadTrieBlockProgram.cellBudget rows limit ≤ rows.length*(6*B+7) := by
  induction rows with
  | nil => simp [PayloadTrieBlockProgram.stepBudget,PayloadTrieBlockProgram.cellBudget]
  | cons pair rest ih =>
    have head := parts pair (by simp)
    obtain ⟨tailTime,tailSpace⟩ := ih fun p member => parts p (List.mem_cons_of_mem pair member)
    have headTime : PayloadTrieCopyProgram.stepBudget pair.1 pair.2 limit+10 ≤ 56*B+51 := by
      unfold PayloadTrieCopyProgram.stepBudget
      omega
    have headSpace : PayloadTrieCopyProgram.cellBudget pair.2 limit+1 ≤ 6*B+7 := by
      unfold PayloadTrieCopyProgram.cellBudget
      omega
    have time : PayloadTrieBlockProgram.stepBudget (pair::rest) limit =
        PayloadTrieCopyProgram.stepBudget pair.1 pair.2 limit+10+PayloadTrieBlockProgram.stepBudget rest limit := by
      simp [PayloadTrieBlockProgram.stepBudget,Nat.add_assoc]
    have cells : PayloadTrieBlockProgram.cellBudget (pair::rest) limit =
        PayloadTrieCopyProgram.cellBudget pair.2 limit+1+PayloadTrieBlockProgram.cellBudget rest limit := by
      simp [PayloadTrieBlockProgram.cellBudget]
    constructor
    · rw [time,List.length_cons,Nat.succ_mul rest.length (56*B+51)]
      omega
    · rw [cells,List.length_cons,Nat.succ_mul rest.length (6*B+7)]
      omega

def keyWidth (s : Store) (a b : Bits) (count : ℕ) : ℕ :=
  max (max a.length b.length) s.next.length + 2*count+1

theorem schedule_bounds (a b limit : Bits) (count width : ℕ)
    (sourceWidth : a.length+2*count ≤ width) (destinationWidth : b.length+2*count ≤ width)
    (limitWidth : limit.length ≤ width) :
    PayloadTrieBlockProgram.stepBudget (schedule a b count) limit ≤ count*(56*width+51)+1 ∧
    PayloadTrieBlockProgram.cellBudget (schedule a b count) limit ≤ count*(6*width+7) := by
  have budget := budget_bounds (schedule a b count) limit limitWidth
    (schedule_spec a b count width sourceWidth destinationWidth).2.2
  rwa [schedule_length] at budget

def heapBudget (s : Store) (a b : Bits) (count : ℕ) : ℕ :=
  PreparedPayloadTrie.cells s.tree+4*count+4*count*keyWidth s a b count+2*s.next.length+4

def prepare (s : Store) (a b source : Bits) (count : ℕ) : BitState 119 × ℕ :=
  let schedule := makeSchedule a b count
  let rows := PackedWordPairTable.construct schedule.1
  let trie := PreparedPayloadTrie.trieInto s.tree rows
  let extent := PackedWordPairTable.word s.next trie
  (⟨extent.heap,extent.next,⟨rows.root,trie.root,[],extent.root⟩,[],0,source⟩,
    extent.operations+schedule.2+20)

def prepareBudget (s : Store) (a b : Bits) (count : ℕ) : ℕ :=
  64*(heapBudget s a b count)^3+count*(100*(keyWidth s a b count+2))+21

theorem prepare_spec (s : Store) (a b source : Bits) (count : ℕ) :
    let h := heapBudget s a b count
    let p := prepare s a b source count
    p.1.Bounded h h ∧ (eraseState p.1).next = (eraseState p.1).heap.length ∧ p.1.source = source ∧
    Schedule (eraseState p.1).heap (eraseState p.1).registers.a (schedule a b count) ∧
    Trie (eraseState p.1).heap (eraseState p.1).registers.b s.tree ∧
    BoolList (eraseState p.1).heap (eraseState p.1).registers.d s.next ∧
    p.2 ≤ prepareBudget s a b count := by
  let width := keyWidth s a b count
  let n := heapBudget s a b count
  let addresses := makeSchedule a b count
  let rows := PackedWordPairTable.construct addresses.1
  let trie := PreparedPayloadTrie.trieInto s.tree rows
  let limit := PackedWordPairTable.word s.next trie
  have left : a.length+2*count ≤ width := by
    unfold width keyWidth
    have base := (le_max_left a.length b.length).trans (le_max_left _ s.next.length)
    omega
  have right : b.length+2*count ≤ width := by
    unfold width keyWidth
    have base := (le_max_right a.length b.length).trans (le_max_left _ s.next.length)
    omega
  obtain ⟨addrLit,addrCharge,addrWidth⟩ := schedule_spec a b count width left right
  have table := PackedWordPairTable.construct_valid addresses.1
  have store := PreparedPayloadTrie.trie_spec s.tree table.bound
  have extent := PackedWordPairTable.word_spec s.next store.bound
  have space := stored_bound addrWidth
  have nr := schedule_length a b count
  have rowSize : rows.heap.length ≤ 1+4*count+4*count*width := by
    have amount := table.length
    change rows.heap.length = 1+4*addresses.1.length+2*PackedWordPairTable.storedBits addresses.1 at amount
    rw [show addresses.1 = _ from addrLit,List.length_map,nr] at amount
    rw [nr] at space
    have twice := Nat.mul_le_mul_left 2 space
    rw [show 2*(count*(2*width)) = 4*count*width by ring] at twice
    omega
  have room : limit.heap.length+1 ≤ n := by
    have full := extent.length
    change limit.heap.length = trie.heap.length+1+2*s.next.length at full
    have size := store.length
    change trie.heap.length = rows.heap.length+PreparedPayloadTrie.cells s.tree at size
    change limit.heap.length+1 ≤ PreparedPayloadTrie.cells s.tree+4*count+4*count*width+2*s.next.length+4
    omega
  have heapFits : limit.heap.length ≤ n := by omega
  have ext := store.extension.trans extent.extension
  have triePersistent : Trie (eraseHeap limit.heap) (value trie.root) s.tree := by
    obtain ⟨extra,eq⟩ := extent.extension
    rw [eq,PackedBooleanConstructor.eraseHeap_append]
    exact PayloadTrieWriteProgram.trie_extend store.representation _
  have scheduleStored : Schedule (eraseHeap limit.heap) (value rows.root) (schedule a b count) := by
    apply asSchedule
    have rep : WordPairTableRead.Table (eraseHeap limit.heap) (value rows.root) addresses.1 :=
      ext.table table.representation
    exact Eq.mp (congrArg (WordPairTableRead.Table (eraseHeap limit.heap) (value rows.root)) addrLit) rep
  have stepFee := extent.bound.charge.trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left heapFits 3))
  refine ⟨?_,?_,rfl,scheduleStored,triePersistent,extent.representation,?_⟩
  · refine ⟨?_,extent.bound.next_width.trans heapFits,heapBound_mono extent.bound.heap_bound heapFits,
       ⟨table.bound.root_width.trans (ext.length_le.trans heapFits),
        store.bound.root_width.trans (extent.extension.length_le.trans heapFits),by change 0 ≤ n; omega,
        extent.bound.root_width.trans heapFits⟩,?_⟩
    · change limit.heap.length+1+0 ≤ n
      exact room
    · intro f member
      cases member
  · change value limit.next = (eraseHeap limit.heap).length
    simpa [eraseHeap] using extent.bound.next_value
  · change limit.operations+addresses.2+20 ≤ 64*n^3+count*(100*(width+2))+21
    change limit.operations ≤ 64*n^3 at stepFee
    change addresses.2 ≤ count*(100*(width+2))+1 at addrCharge
    omega

/-- The packed state can accept another literal word on the same cursor.
The new word constructor uses a fresh counter, separate from preparation. -/
theorem prepared_extent (s : Store) (a b source : Bits) (count : ℕ) :
    let p := (prepare s a b source count).1
    PackedWordPairTable.StateBound ⟨p.heap,p.next,p.registers.d,0⟩ := by
  have table := PackedWordPairTable.construct_valid (makeSchedule a b count).1
  have trie := PreparedPayloadTrie.trie_spec s.tree table.bound
  have extent := (PackedWordPairTable.word_spec s.next trie.bound).bound
  exact ⟨extent.next_value,extent.next_width,extent.root_width,extent.heap_bound,Nat.zero_le _⟩

theorem copy (s : Store) (a b source : Bits) (count : ℕ) :
    let h := heapBudget s a b count
    let width := keyWidth s a b count
    let input := (prepare s a b source count).1
    ∃ t charge out extra, t ≤ count*(56*width+51)+1 ∧ extra.length ≤ count*(6*width+7) ∧
      Run PayloadTrieBlockProgram.program t charge input [] out ∧ out.heap = input.heap++extra ∧
      out.source = source ∧ out.stack = [] ∧
      PayloadTrieBlockProgram.OutputSpec (eraseState out) (BinaryPayloadTrieBlockMove.run a b s count).1 ∧
      Trie (eraseState out).heap (eraseState input).registers.b s.tree ∧
      (attempt PayloadTrieBlockProgram.program out).result = none ∧
      (prepare s a b source count).2+charge+(attempt PayloadTrieBlockProgram.program out).operations ≤
        prepareBudget s a b count+completeBound 119 h h t := by
  have h := prepare_spec s a b source count
  obtain ⟨bounded,dense,inputTape,keys,trie,extent,prepFee⟩ := h
  obtain ⟨t,charge,out,extra,time,cells,ran,heap,_,stack,tape,answer,original,halt,paid⟩ :=
    PayloadTrieBlockProgram.block_bit s a b count (prepare s a b source count).1
      bounded rfl dense keys trie extent
  let width := keyWidth s a b count
  have left : a.length+2*count ≤ width := by
    unfold width keyWidth
    have base := (le_max_left a.length b.length).trans (le_max_left _ s.next.length)
    omega
  have right : b.length+2*count ≤ width := by
    unfold width keyWidth
    have base := (le_max_right a.length b.length).trans (le_max_left _ s.next.length)
    omega
  have nextWidth : s.next.length ≤ width := by
    unfold width keyWidth
    have base := le_max_right (max a.length b.length) s.next.length
    omega
  have quotas := budget_bounds (schedule a b count) s.next nextWidth
    (schedule_spec a b count width left right).2.2
  rw [schedule_length] at quotas
  have noFrames : out.stack = [] := by
    simpa [prepare,eraseState,State.map] using stack
  refine ⟨t,charge,out,extra,time.trans quotas.1,cells.trans quotas.2,ran,heap,
    tape.trans inputTape,noFrames,answer,original,halt,?_⟩
  rw [Nat.add_assoc]
  exact Nat.add_le_add prepFee paid

end DirectedFlowCutGap.PreparedPayloadTrieBlock
