import DirectedFlowCutGap.PreparedPayloadTrieBlock

/-! Start the fixed block copy at the legacy shadowing store. The one-time
conversion, physical preparation, copy loop and terminal attempt are charged. -/
namespace DirectedFlowCutGap.LegacyPayloadBlock

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open BinaryPayloadTrie (Store ofStore ofStorePaid migrationSize slotsSize)

def keyWidth (legacy : BinaryPayloadStore.Store) (a b : Bits) (count : ℕ) : ℕ :=
  max (max a.length b.length) legacy.next.length+2*count+1

def heapBudget (legacy : BinaryPayloadStore.Store) (a b : Bits) (count : ℕ) : ℕ :=
  5*slotsSize legacy.slots+4*count+4*count*keyWidth legacy a b count+2*legacy.next.length+5

def prepareBudget (legacy : BinaryPayloadStore.Store) (a b : Bits) (count : ℕ) : ℕ :=
  32*migrationSize legacy+64*(heapBudget legacy a b count)^3
    +count*(100*(keyWidth legacy a b count+2))+25

def prepare (legacy : BinaryPayloadStore.Store) (a b source : Bits) (count : ℕ) : BitState 119 × ℕ :=
  let converted := ofStorePaid legacy
  let p := PreparedPayloadTrieBlock.prepare converted.1 a b source count
  (p.1,converted.2+p.2+4)

private theorem packed_bound (legacy : BinaryPayloadStore.Store) (a b : Bits) (count : ℕ) :
    PreparedPayloadTrieBlock.heapBudget (ofStore legacy) a b count ≤ heapBudget legacy a b count := by
  have fit := PreparedPayloadTrie.cells_ofStore legacy
  change PreparedPayloadTrie.cells (ofStore legacy).tree+4*count+
      4*count*keyWidth legacy a b count+2*legacy.next.length+4
    ≤ 5*slotsSize legacy.slots+4*count+4*count*keyWidth legacy a b count+2*legacy.next.length+5
  omega

private theorem complete_mono {x y : ℕ} (fit : x ≤ y) (t : ℕ) :
    completeBound 119 x x t ≤ completeBound 119 y y t := by
  unfold completeBound runBound stepBound
  gcongr

def LegacyResult (out : NaturalState 119) : Option BinaryPayloadStore.Store → Prop
  | none => out.pc = 11
  | some reference => ∃ updated : Store,
      updated.Represents reference ∧ PayloadTrieBlockProgram.OutputSpec out (some updated)

theorem copy (legacy : BinaryPayloadStore.Store) (a b source : Bits) (count : ℕ) :
    let width := keyWidth legacy a b count
    let bound := heapBudget legacy a b count
    let input := (prepare legacy a b source count).1
    ∃ t charge out extra, t ≤ count*(56*width+51)+1 ∧ extra.length ≤ count*(6*width+7) ∧
      Run PayloadTrieBlockProgram.program t charge input [] out ∧ out.heap = input.heap++extra ∧
      out.source = source ∧ out.stack = [] ∧
      LegacyResult (eraseState out) (BinaryPayloadBlockMove.run a b legacy count).1 ∧
      PayloadTrieReadProgram.Trie (eraseState out).heap (eraseState input).registers.b (ofStore legacy).tree ∧
      (attempt PayloadTrieBlockProgram.program out).result = none ∧
      (prepare legacy a b source count).2+charge+(attempt PayloadTrieBlockProgram.program out).operations ≤
        prepareBudget legacy a b count+completeBound 119 bound bound t := by
  let f := ofStorePaid legacy
  let p := PreparedPayloadTrieBlock.prepare f.1 a b source count
  let h := PreparedPayloadTrieBlock.heapBudget f.1 a b count
  let H := heapBudget legacy a b count
  let width := keyWidth legacy a b count
  obtain ⟨same,conversion⟩ := BinaryPayloadTrie.ofStorePaid_spec legacy
  change f.1 = ofStore legacy at same
  change f.2 ≤ 32*migrationSize legacy at conversion
  have represents : f.1.Represents legacy := same.symm ▸ BinaryPayloadTrie.ofStore_represents legacy
  have wordSize : PreparedPayloadTrieBlock.keyWidth f.1 a b count = width :=
    congrArg (fun store => PreparedPayloadTrieBlock.keyWidth store a b count) same
  have fit : h ≤ H := by
    unfold h H
    rw [same]
    exact packed_bound legacy a b count
  obtain ⟨t,charge,out,extra,steps,cells,executed,prefixEq,tape,frames,observed,original,halt,paid⟩ :=
    PreparedPayloadTrieBlock.copy f.1 a b source count
  rw [wordSize] at steps cells
  have result : LegacyResult (eraseState out) (BinaryPayloadBlockMove.run a b legacy count).1 :=
    PayloadTrieBlockProgram.matches_reference represents observed
  have originalTrie : PayloadTrieReadProgram.Trie (eraseState out).heap (eraseState p.1).registers.b
      (ofStore legacy).tree := by
    rw [← same]
    exact original
  refine ⟨t,charge,out,extra,steps,cells,executed,prefixEq,tape,frames,result,originalTrie,halt,?_⟩
  have packing := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left fit 3)
  have run := complete_mono fit t
  change p.2+charge+(attempt PayloadTrieBlockProgram.program out).operations ≤
    PreparedPayloadTrieBlock.prepareBudget f.1 a b count+completeBound 119 h h t at paid
  have chargeShape : PreparedPayloadTrieBlock.prepareBudget f.1 a b count =
      64*h^3+count*(100*(width+2))+21 := by
    unfold PreparedPayloadTrieBlock.prepareBudget
    rw [wordSize]
  rw [chargeShape] at paid
  change f.2+p.2+4+charge+(attempt PayloadTrieBlockProgram.program out).operations ≤
    32*migrationSize legacy+64*H^3+count*(100*(width+2))+25+completeBound 119 H H t
  omega

/-- The original disjoint initialized copy contract, realized by the actual
addressed run and inherited by the returned typed root. -/
theorem copy_segment (legacy : BinaryPayloadStore.Store) (a b source : Bits) (payload : List Bits)
    (separate : value a+payload.length ≤ value b)
    (reserved : value b+payload.length ≤ value legacy.next)
    (initialized : BinaryPayloadBlockMove.Segment (value a) legacy.slots payload) :
    let count := payload.length
    let input := (prepare legacy a b source count).1
    let bound := heapBudget legacy a b count
    ∃ (t charge : ℕ) (out : BitState 119) (updated : Store),
      Run PayloadTrieBlockProgram.program t charge input [] out ∧ out.source = source ∧
      PayloadTrieBlockProgram.OutputSpec (eraseState out) (some updated) ∧ updated.next = legacy.next ∧
      (∀ (i : ℕ) (inside : i < payload.length) (query : Bits), value query = value b+i →
        (BinaryPayloadTrie.read updated query).1 = some payload[i]) ∧
      (∀ query : Bits, value query < value b ∨ value b+payload.length ≤ value query →
        (BinaryPayloadTrie.read updated query).1 = (BinaryPayloadStore.read query legacy.slots).1) ∧
      (prepare legacy a b source count).2+charge+(attempt PayloadTrieBlockProgram.program out).operations ≤
        prepareBudget legacy a b count+completeBound 119 bound bound t := by
  obtain ⟨reference,refRun,sameExtent,written,framed⟩ :=
    BinaryPayloadBlockMove.run_preserves a b legacy payload separate reserved initialized
  obtain ⟨t,charge,out,_,_,_,ran,_,tape,_,result,_,_,paid⟩ := copy legacy a b source payload.length
  rw [refRun] at result
  obtain ⟨updated,represents,status⟩ := result
  refine ⟨t,charge,out,updated,ran,tape,status,represents.1.trans sameExtent,?_,?_,paid⟩
  · intro i inside query eq
    rw [represents.2,BinaryPayloadStore.read_value,eq]
    exact written i inside
  · intro query outside
    rw [represents.2,BinaryPayloadStore.read_value,BinaryPayloadStore.read_value]
    exact framed (value query) outside

end DirectedFlowCutGap.LegacyPayloadBlock
