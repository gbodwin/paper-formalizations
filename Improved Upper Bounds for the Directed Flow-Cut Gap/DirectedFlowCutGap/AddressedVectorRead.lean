import DirectedFlowCutGap.AddressedCachedHeapReadback
import DirectedFlowCutGap.AddressedStoredWordBounds
import DirectedFlowCutGap.BinaryNaturalOperations

/-! A typed index becomes a literal address into a stored contiguous vector.
The returned value is emitted by the addressed trie program. -/
namespace DirectedFlowCutGap.AddressedVectorRead

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open PayloadTrieReadProgram (Trie)
open AddressedExecutionReadback (Result readValue)
open ReusableAddressedHeap (Fits)
open AddressedCachedHeapReadback (readBudget)

def Stores {n : ℕ} (reference : BinaryPayloadStore.Store) (base : ℕ) (entries : Vector Bits n) : Prop :=
  ∀ i : Fin n, BinaryPayloadStore.observe (base+i.val) reference.slots=some entries[i.val]

def key {n : ℕ} (base : Bits) (i : Fin n) : Bits × ℕ :=
  let offset := DirectNaturalView.encode i.val
  let address := addCanonical base offset.1
  (address.1,offset.2+address.2+4)

theorem key_value {n : ℕ} (base : Bits) (i : Fin n) : value (key base i).1=value base+i.val := by
  simp only [key,(canonical_values ..).1,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]

def keyBudget {R : Type*} [Semiring R] (b : R) : R := 16*(b+1)^2+32*(b+2)+4

theorem key_bounds {n b : ℕ} (base : Bits) (i : Fin n) (baseWidth : base.length ≤ b) (size : n.size ≤ b) :
    (key base i).1.length ≤ 2*b+1 ∧ (key base i).2 ≤ keyBudget b := by
  let offset := DirectNaturalView.encode i.val
  have iWidth := (Nat.size_le_size i.isLt.le).trans size
  have offsetWidth : offset.1.length ≤ b := by
    change (DirectNaturalView.encode i.val).1.length ≤ b
    rw [DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
    exact iWidth
  have converted : offset.2 ≤ 16*(b+1)^2 := by
    change (DirectNaturalView.encode i.val).2 ≤ 16*(b+1)^2
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid i.val).trans (by gcongr)
  have addrWidth := AddressedCachedHeapOperands.sum_width base offset.1
  have computation := (canonical_charges baseWidth offsetWidth).1
  change (addCanonical base offset.1).1.length ≤ 2*b+1 ∧
    offset.2+(addCanonical base offset.1).2+4 ≤ keyBudget b
  unfold keyBudget
  omega

def read {C n : ℕ} (prior : BitState C) (root : Reg) (base : Bits) (i : Fin n) : Option (Result C) :=
  let digits := key base i
  (readValue prior.heap.length prior root digits.1).map fun result =>
    {result with operations := digits.2+result.operations+8}

def budget {R : Type*} [Semiring R] (heap width : R) : R :=
  let keyWidth := 2*width+1
  let height := heap+2*keyWidth+2
  let fuel := 7*keyWidth+4*heap+6
  let control : R := (controlCost 19+128 : ℕ)
  let run := control*fuel*(height+height+2*fuel+1)^2
  let step := control*(height+fuel+1)*(height+fuel+1)
  keyBudget width+(64*height^3+8*keyWidth+33+(run+step)+8*(heap+fuel+1))+8

theorem budget_nat_eq (heap width : ℕ) : budget heap width=keyBudget width+readBudget heap heap (2*width+1)+8 := rfl

theorem budget_eval (heap width : Polynomial ℕ) (x : ℕ) :
    (budget heap width).eval x=budget (heap.eval x) (width.eval x) := by
  simp [budget,keyBudget]

theorem budget_heap_mono {heap cap width : ℕ} (fit : heap ≤ cap) : budget heap width ≤ budget cap width := by
  dsimp only [budget]
  gcongr

theorem read_spec {C n B : ℕ} (prior : BitState C) (root : Reg) (base : Bits)
    (entries : Vector Bits n) (i : Fin n) (stored : BinaryPayloadTrie.Store) (reference : BinaryPayloadStore.Store)
    (fits : Fits prior) (trie : Trie (eraseState prior).heap ((eraseState prior).registers.get root) stored.tree)
    (same : stored.Represents reference) (layout : Stores reference (value base) entries)
    (baseWidth : base.length ≤ B) (size : n.size ≤ B) :
    ∃ result extra, read prior root base i=some result ∧ result.payload=some entries[i.val] ∧
      result.state.heap=prior.heap++extra ∧ extra.length ≤ 4*B+3 ∧ result.state.registers=prior.registers ∧
      result.state.stack=prior.stack ∧ result.state.source=prior.source ∧ Fits result.state ∧
      Trie (eraseState result.state).heap ((eraseState prior).registers.get root) stored.tree ∧
      result.operations ≤ budget prior.heap.length B := by
  let digits := key base i
  have answer : (BinaryPayloadTrie.read stored digits.1).1=some entries[i.val] := by
    rw [same.2,BinaryPayloadStore.read_value,key_value]
    exact layout i
  have width : ((BinaryPayloadTrie.read stored digits.1).1.getD []).length ≤ prior.heap.length := by
    have finite := AddressedStoredWordBounds.lookup_width trie (trim digits.1).1
    rw [← BinaryPayloadTrie.read_key] at finite
    simpa only [eraseState,State.map,eraseHeap,List.length_map] using finite
  obtain ⟨result,extra,t,ran,seen,steps,heap,space,registers,stack,tape,valid,held,paid⟩ :=
    AddressedExecutionReadback.readValue_spec prior root digits.1 stored fits trie width
  have ⟨keyWidth,keyPaid⟩ := key_bounds base i baseWidth size
  change digits.1.length ≤ 2*B+1 at keyWidth
  have span : extra.length ≤ 4*B+3 := by omega
  have stepBound : t ≤ 7*(2*B+1)+4*prior.heap.length+6 := by omega
  refine ⟨{result with operations := digits.2+result.operations+8},extra,?_,seen.trans answer,
    heap,span,registers,stack,tape,valid,held,?_⟩
  · simp only [read,ran,Option.map_some,digits]
  · rw [budget_nat_eq]
    refine Nat.add_le_add_right (Nat.add_le_add keyPaid (paid.trans ?_)) 8
    dsimp only [readBudget,AddressedPayloadObservation.heapLimit,completeBound,
      ImmutableReferenceSimulation.runBound,ImmutableReferenceSimulation.stepBound]
    gcongr

structure Gathered (C : ℕ) where
  state : BitState C
  words : List Bits
  operations : ℕ

def gather {C n : ℕ} (prior : BitState C) (root : Reg) (base : Bits) : List (Fin n) → Option (Gathered C)
  | [] => some ⟨prior,[],4⟩
  | i::rest => do
    let item ← read prior root base i
    let word ← item.payload
    let tail ← gather item.state root base rest
    return ⟨tail.state,word::tail.words,item.operations+tail.operations+8⟩

theorem gather_spec {C n B H : ℕ} (prior : BitState C) (root : Reg) (base : Bits)
    (entries : Vector Bits n) (indices : List (Fin n)) (stored : BinaryPayloadTrie.Store)
    (reference : BinaryPayloadStore.Store)
    (fits : Fits prior) (trie : Trie (eraseState prior).heap ((eraseState prior).registers.get root) stored.tree)
    (same : stored.Represents reference) (layout : Stores reference (value base) entries)
    (baseWidth : base.length ≤ B) (size : n.size ≤ B)
    (cap : prior.heap.length+indices.length*(4*B+3) ≤ H) :
    ∃ result extra, gather prior root base indices=some result ∧ result.words=indices.map (fun i => entries[i.val]) ∧
      result.state.heap=prior.heap++extra ∧ extra.length ≤ indices.length*(4*B+3) ∧
      result.state.registers=prior.registers ∧ result.state.stack=prior.stack ∧ result.state.source=prior.source ∧
      Fits result.state ∧ Trie (eraseState result.state).heap ((eraseState prior).registers.get root) stored.tree ∧
      result.operations ≤ indices.length*(budget H B+8)+4 := by
  induction indices generalizing prior with
  | nil => exact ⟨⟨prior,[],4⟩,[],rfl,rfl,by simp,by simp,rfl,rfl,rfl,fits,trie,by simp⟩
  | cons i rest ih =>
    obtain ⟨item,extra,read,word,heap,space,regs,stack,tape,valid,held,paid⟩ :=
      read_spec prior root base entries i stored reference fits trie same layout baseWidth size
    have mapped : (eraseState item.state).registers=(eraseState prior).registers :=
      congrArg (Registers.map value) regs
    have itemTrie : Trie (eraseState item.state).heap ((eraseState item.state).registers.get root) stored.tree := by
      rwa [mapped]
    have nextCap : item.state.heap.length+rest.length*(4*B+3) ≤ H := by
      rw [heap,List.length_append]
      rw [List.length_cons,Nat.add_mul,Nat.one_mul] at cap
      omega
    obtain ⟨tail,later,ran,words,finalHeap,finalSize,finalRegs,finalStack,finalTape,finalValid,finalTrie,fee⟩ :=
      ih item.state valid itemTrie nextCap
    have firstFee : item.operations ≤ budget H B := paid.trans (budget_heap_mono (by omega))
    refine ⟨⟨tail.state,entries[i.val]::tail.words,item.operations+tail.operations+8⟩,
      extra++later,?_,?_,?_,?_,finalRegs.trans regs,finalStack.trans stack,finalTape.trans tape,finalValid,?_,?_⟩
    · simp [gather,read,word,ran,Bind.bind]
    · simp only [List.map_cons,words]
    · rw [finalHeap,heap,List.append_assoc]
    · rw [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · rwa [mapped] at finalTrie
    · change item.operations+tail.operations+8 ≤ (i::rest).length*(budget H B+8)+4
      rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

/-! Read-only clients can reuse the same packed state for each lookup. The
decoded payload is retained, and each lookup's scratch state is discarded. -/
def readMany {C n : ℕ} (prior : BitState C) (root : Reg) (base : Bits) :
    List (Fin n) → Option (List Bits × ℕ)
  | [] => some ([],4)
  | i::rest => do
    let item ← read prior root base i
    let word ← item.payload
    let tail ← readMany prior root base rest
    return (word::tail.1,item.operations+tail.2+8)

/-- Reuse the compact representation of an immutable state. The payload and
charge are copied out and the scratch state is discarded. -/
def readObservationRetained {C n : ℕ} (prior : CachedReferenceExecution.FastState C)
    (root : Reg) (base : Bits) (i : Fin n) : Option (Option Bits × ℕ) :=
  let digits := key base i
  (AddressedExecutionReadback.readRetained prior.store.cells.size prior root digits.1).map
    fun result => (result.payload,digits.2+result.operations+8)

theorem readObservationRetained_eq {C n : ℕ} (prior : CachedReferenceExecution.FastState C)
    (root : Reg) (base : Bits) (i : Fin n) :
    readObservationRetained prior root base i =
      (read prior.freeze root base i).map fun result => (result.payload,result.operations) := by
  have extent : prior.freeze.heap.length=prior.store.cells.size := by
    simp [CachedReferenceExecution.FastState.freeze]
  simp only [readObservationRetained,read,extent,← AddressedExecutionReadback.readRetained_eq,
    Option.map_map,Function.comp_def,AddressedExecutionReadback.RetainedRead.freeze]

private def readManyRetained {C n : ℕ} (prior : CachedReferenceExecution.FastState C)
    (root : Reg) (base : Bits) : List (Fin n) → Option (List Bits × ℕ)
  | [] => some ([],4)
  | i::rest => do
    let item ← readObservationRetained prior root base i
    let word ← item.1
    let tail ← readManyRetained prior root base rest
    return (word::tail.1,item.2+tail.2+8)

private theorem readManyRetained_eq {C n : ℕ} (prior : CachedReferenceExecution.FastState C)
    (root : Reg) (base : Bits) (queries : List (Fin n)) :
    readManyRetained prior root base queries=readMany prior.freeze root base queries := by
  induction queries with
  | nil => rfl
  | cons i tail ih =>
    rw [readManyRetained,readMany,readObservationRetained_eq,ih]
    cases read prior.freeze root base i <;> rfl

private def readManyCached {C n : ℕ} (prior : BitState C) (root : Reg) (base : Bits)
    (indices : List (Fin n)) : Option (List Bits × ℕ) :=
  readManyRetained (CachedReferenceExecution.FastState.ofReference prior) root base indices

/-- Reuse one retained heap for the complete native lookup sequence. -/
@[csimp] theorem readMany_compiler_eq : @readMany = @readManyCached := by
  funext C n prior root base indices
  simp only [readManyCached,readManyRetained_eq,CachedReferenceExecution.freeze_ofReference]

theorem readMany_spec {C n B H : ℕ} (prior : BitState C) (root : Reg) (base : Bits)
    (entries : Vector Bits n) (indices : List (Fin n)) (stored : BinaryPayloadTrie.Store)
    (reference : BinaryPayloadStore.Store) (fits : Fits prior)
    (trie : Trie (eraseState prior).heap ((eraseState prior).registers.get root) stored.tree)
    (same : stored.Represents reference) (layout : Stores reference (value base) entries)
    (baseWidth : base.length ≤ B) (size : n.size ≤ B) (cap : prior.heap.length ≤ H) :
    ∃ fee ≤ indices.length*(budget H B+8)+4,
      readMany prior root base indices=some (indices.map (fun i => entries[i.val]),fee) := by
  induction indices with
  | nil => exact ⟨4,by simp,rfl⟩
  | cons i rest ih =>
    obtain ⟨item,_,ran,word,_,_,_,_,_,_,_,paid⟩ :=
      read_spec prior root base entries i stored reference fits trie same layout baseWidth size
    obtain ⟨fee,total,tail⟩ := ih
    refine ⟨item.operations+fee+8,?_,?_⟩
    · have first := paid.trans (budget_heap_mono cap)
      rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · simp [readMany,ran,word,tail,Bind.bind]

end DirectedFlowCutGap.AddressedVectorRead
