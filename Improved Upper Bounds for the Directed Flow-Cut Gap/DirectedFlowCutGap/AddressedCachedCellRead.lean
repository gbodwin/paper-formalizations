import DirectedFlowCutGap.AddressedCachedHeapAppendReadback

/-! Addressed cell read through the retained length header. Out-of-range
logical addresses do not consult arbitrary words beyond the cell array. -/
namespace DirectedFlowCutGap.AddressedCachedCellRead

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PayloadTrieReadProgram (Trie)
open AddressedExecutionReadback (readValue)
open AddressedCachedHeapAppend (encodeCell)
open AddressedCachedHeapReadback (readBudget)
open ReusableAddressedHeap (Fits)

private def readField : Bits → Option (Bits × Bits) × ℕ
  | false::rest => (some ([],rest),4)
  | true::b::rest =>
    let earlier := readField rest
    (earlier.1.map fun p => (b::p.1,p.2),earlier.2+8)
  | _ => (none,3)

def decode : Bits → Option (Cell Bits) × ℕ
  | [false,false] => (some .nil,4)
  | [false,true,b] => (some (.flag b),5)
  | true::rest =>
    let fields := readField rest
    (fields.1.map fun pair => .pair pair.1 pair.2,fields.2+4)
  | _ => (none,5)

private theorem prefix_exact (first last : Bits) :
    readField (SelfDelimitedWordProgram.encode first++last) = (some (first,last),8*first.length+4) := by
  induction first with
  | nil => rfl
  | cons digit first ih =>
    simp only [SelfDelimitedWordProgram.encode,List.cons_append,readField,ih,Option.map_some,
      List.length_cons]
    congr 1

theorem decode_exact (cell : Cell Bits) :
    (decode (encodeCell cell)).1 = some cell ∧ (decode (encodeCell cell)).2 ≤ 8*(encodeCell cell).length+10 := by
  cases cell with
  | nil => exact ⟨rfl,by decide⟩
  | flag b => refine ⟨rfl,?_⟩; change 5 ≤ 8*3+10; decide
  | pair a b =>
    simp only [encodeCell,decode,prefix_exact,Option.map_some,List.length_cons,List.length_append,
      SelfDelimitedWordProgram.encode_length]
    constructor
    · trivial
    · omega

def cellKey (base address : Bits) : Bits × ℕ :=
  let offset := addCanonical address [false,true]
  let absolute := addCanonical base offset.1
  (absolute.1,offset.2+absolute.2+4)

theorem cellKey_value (base address : Bits) : value (cellKey base address).1 = value base+2+value address := by
  have two : value ([false,true] : Bits) = 2 := rfl
  simp only [cellKey,(canonical_values _ _).1,two]
  omega

def keyWidth (base address : Bits) : ℕ := base.length+address.length+4

theorem cellKey_paid (base address : Bits) :
    let width := keyWidth base address
    (cellKey base address).1.length ≤ width ∧ (cellKey base address).2 ≤ 64*(width+2)+4 := by
  let width := keyWidth base address
  let displaced := addCanonical address [false,true]
  let key := addCanonical base displaced.1
  have w : width = base.length+address.length+4 := rfl
  have a : displaced.1.length ≤ address.length+3 := AddressedCachedHeapOperands.sum_width ..
  have b : key.1.length ≤ base.length+displaced.1.length+1 := AddressedCachedHeapOperands.sum_width ..
  have costA : displaced.2 ≤ 32*(width+2) :=
    (canonical_charges (show address.length ≤ width by omega)
      (show ([false,true] : Bits).length ≤ width by change 2 ≤ width; omega)).1
  have costB : key.2 ≤ 32*(width+2) :=
    (canonical_charges (show base.length ≤ width by omega) (show displaced.1.length ≤ width by omega)).1
  exact ⟨by change key.1.length ≤ width; omega,by change displaced.2+key.2+4 ≤ _; omega⟩

def budget (heap : ℕ) (base address : Bits) : ℕ :=
  let k := keyWidth base address
  2*readBudget (heap+2*k+1) heap k+16*(address.length+heap+1)+64*(k+2)+12*heap+54

private theorem budget_mono {heap limit word key cap : ℕ} (h : heap ≤ limit) (k : key ≤ cap) :
    readBudget heap word key ≤ readBudget limit word cap := by
  dsimp only [readBudget,completeBound,ImmutableReferenceSimulation.stepBound,runBound]
  gcongr

structure Loaded (C : ℕ) where
  state : BitState C
  cell : Option (Cell Bits)
  operations : ℕ

def read {C : ℕ} (prior : BitState C) (root : Reg) (base address : Bits) : Option (Loaded C) := do
  let width := prior.heap.length
  let header ← readValue width prior root base
  let size ← header.payload
  let check := BinaryArithmetic.compare address size
  if check.less then
    let key := cellKey base address
    let observed ← readValue width header.state root key.1
    let word ← observed.payload
    let decoded := decode word
    let result ← decoded.1
    return ⟨observed.state,some result,header.operations+check.steps+key.2+observed.operations+decoded.2+4*width+40⟩
  else
    return ⟨header.state,none,header.operations+check.steps+4*width+24⟩

private theorem found {C : ℕ} (input : BitState C) (root : Reg) (key word : Bits) (W : ℕ)
    (s : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (fits : Fits input)
    (tree : Trie (eraseState input).heap ((eraseState input).registers.get root) s.tree)
    (same : s.Represents legacy) (atKey : BinaryPayloadStore.observe (value key) legacy.slots = some word)
    (width : word.length ≤ W) :
    ∃ result extra, readValue W input root key = some result ∧ result.payload = some word ∧
      result.state.heap = input.heap++extra ∧ extra.length ≤ 2*key.length+1 ∧
      result.state.registers = input.registers ∧
      result.state.stack = input.stack ∧ result.state.source = input.source ∧ Fits result.state ∧
      Trie (eraseState result.state).heap ((eraseState input).registers.get root) s.tree ∧
      result.operations ≤ readBudget input.heap.length W key.length := by
  have valueAt : (BinaryPayloadTrie.read s key).1 = some word := by
    rw [same.2,BinaryPayloadStore.read_value,atKey]
  have cap : ((BinaryPayloadTrie.read s key).1.getD []).length ≤ W := by
    rw [valueAt]
    exact width
  have found := AddressedExecutionReadback.readValue_spec input root key s fits tree cap
  rw [valueAt] at found
  obtain ⟨result,extra,t,ran,seen,time,heap,space,regs,stack,tape,bounded,rep,cost⟩ := found
  refine ⟨result,extra,ran,seen,heap,space,regs,stack,tape,bounded,rep,cost.trans ?_⟩
  dsimp only [readBudget,AddressedPayloadObservation.heapLimit,completeBound,ImmutableReferenceSimulation.stepBound,runBound]
  gcongr

private theorem width {C : ℕ} (prior : BitState C) (root : Reg) (s : BinaryPayloadTrie.Store)
    (legacy : BinaryPayloadStore.Store) (tree : Trie (eraseState prior).heap ((eraseState prior).registers.get root) s.tree)
    (same : s.Represents legacy) (key word : Bits) (atKey : BinaryPayloadStore.observe (value key) legacy.slots = some word) :
    word.length ≤ prior.heap.length := by
  have enough := AddressedStoredWordBounds.lookup_width tree (trim key).1
  rw [← BinaryPayloadTrie.read_key,same.2,BinaryPayloadStore.read_value,atKey] at enough
  change word.length ≤ (eraseHeap prior.heap).length at enough
  simpa only [eraseHeap,List.length_map] using enough

/-- Read the corresponding actual cached cell, preserving exact literal
addresses in its pair fields. A control-state caller can reuse the result's
heap for its next operation. -/
theorem read_spec {C : ℕ} (prior : BitState C) (root : Reg) (base address : Bits)
    (s : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (fits : Fits prior) (tree : Trie (eraseState prior).heap ((eraseState prior).registers.get root) s.tree)
    (same : s.Represents legacy) (layout : AddressedCachedHeapAppend.Represents cache legacy (value base)) :
    ∃ result extra, read prior root base address = some result ∧ result.cell = cache.cells[value address]? ∧
      result.state.heap = prior.heap++extra ∧ result.state.registers = prior.registers ∧
      result.state.stack = prior.stack ∧ result.state.source = prior.source ∧ Fits result.state ∧
      Trie (eraseState result.state).heap ((eraseState prior).registers.get root) s.tree ∧
      extra.length ≤ 4*keyWidth base address+2 ∧ result.operations ≤ budget prior.heap.length base address := by
  let size := (PreparedLegacyReserveBlock.encodeCount cache.cells.size).1
  let w := prior.heap.length
  have headerWord : BinaryPayloadStore.observe (value base) legacy.slots = some size := by
    simpa only [Array.size_map] using layout.1.1
  have length := (PreparedLegacyReserveBlock.encodeCount_spec cache.cells.size).1
  change value size = cache.cells.size at length
  have sizeWidth := width prior root s legacy tree same base size headerWord
  obtain ⟨head,first,ran,seen,heap,sizeFirst,regs,stack,tape,valid,kept,headerFee⟩ :=
    found prior root base size w s legacy fits tree same headerWord (width prior root s legacy tree same base size headerWord)
  change readValue prior.heap.length prior root base = some head at ran
  have shifted : (eraseState head.state).registers = (eraseState prior).registers :=
    congrArg (Registers.map value) regs
  have haveTree : Trie (eraseState head.state).heap ((eraseState head.state).registers.get root) s.tree := by
    rw [shifted]
    exact kept
  have comparator := (compare_spec address size).1
  let k := keyWidth base address
  let cap := prior.heap.length+2*k+1
  have kFormula : k = base.length+address.length+4 := rfl
  have hCap : head.state.heap.length ≤ cap := by
    rw [heap,List.length_append]
    unfold cap
    omega
  have queryFee : head.operations ≤ readBudget cap w k :=
    headerFee.trans (budget_mono (by unfold cap; omega) (by omega))
  have compareFee : (BinaryArithmetic.compare address size).steps ≤ 16*(address.length+w+1) := by
    have measured := (compare_spec address size).2.2
    have maxWord : max address.length size.length ≤ address.length+w := max_le (by omega) (by omega)
    omega
  by_cases inside : value address < cache.cells.size
  · let actual := cache.cells[value address]
    let key := cellKey base address
    have taken : (BinaryArithmetic.compare address size).less = true := comparator.mpr (by rwa [length])
    have offset : value key.1 = value base+2+value address := cellKey_value base address
    have inArray : value address < (cache.cells.map encodeCell).toList.length := by simpa using inside
    have encoded : BinaryPayloadStore.observe (value key.1) legacy.slots = some (encodeCell actual) := by
      rw [offset]
      simpa [actual] using layout.1.2.2 (value address) inArray
    have wordWidth := width prior root s legacy tree same key.1 (encodeCell actual) encoded
    obtain ⟨readout,fresh,queried,selected,physical,growth,regs',stack',tape',valid',retained,dataFee⟩ :=
      found head.state root key.1 (encodeCell actual) w s legacy valid haveTree same encoded
        (width prior root s legacy tree same key.1 (encodeCell actual) encoded)
    change readValue prior.heap.length head.state root (cellKey base address).1 = some readout at queried
    let fee := head.operations+(BinaryArithmetic.compare address size).steps+key.2+
      readout.operations+(decode (encodeCell actual)).2+4*w+40
    rw [shifted] at retained
    have ⟨rk,kFee⟩ := cellKey_paid base address
    change key.1.length ≤ k at rk
    change key.2 ≤ 64*(k+2)+4 at kFee
    have hData := dataFee.trans (budget_mono (word:=w) hCap rk)
    refine ⟨⟨readout.state,some actual,fee⟩,first++fresh,?_,?_,?_,regs'.trans regs,
      stack'.trans stack,tape'.trans tape,valid',retained,?_,?_⟩
    · simp [read,ran,seen,taken,queried,selected,(decode_exact actual).1,key,fee,w]
    · exact (Array.getElem?_eq_getElem inside).symm
    · rw [physical,heap,List.append_assoc]
    · change (first++fresh).length ≤ 4*k+2
      rw [List.length_append]
      omega
    · have decodeFee := (decode_exact actual).2
      change head.operations+(BinaryArithmetic.compare address size).steps+key.2+
        readout.operations+(decode (encodeCell actual)).2+4*w+40 ≤
        2*readBudget cap w k+16*(address.length+w+1)+64*(k+2)+12*w+54
      omega
  · have denied : (BinaryArithmetic.compare address size).less = false := Bool.eq_false_of_not_eq_true
      (comparator.not.mpr (by rwa [length]))
    let fee := head.operations+(BinaryArithmetic.compare address size).steps+4*w+24
    refine ⟨⟨head.state,none,fee⟩,first,?_,?_,heap,regs,stack,tape,valid,kept,?_,?_⟩
    · simp [read,ran,seen,denied,fee,w]
    · exact (Array.getElem?_eq_none_iff.mpr (by omega)).symm
    · change first.length ≤ 4*k+2
      omega
    · change head.operations+(BinaryArithmetic.compare address size).steps+4*w+24 ≤
        2*readBudget cap w k+16*(address.length+w+1)+64*(k+2)+12*w+54
      omega

end DirectedFlowCutGap.AddressedCachedCellRead
