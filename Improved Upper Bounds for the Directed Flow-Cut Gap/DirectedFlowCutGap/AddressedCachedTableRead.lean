import DirectedFlowCutGap.AddressedRawSourceFraming
import DirectedFlowCutGap.PhysicalCoverReader

/-! Recover the literal words in a source table by following its actual
addresses in the rooted cache. Each observation extends the same heap. -/
namespace DirectedFlowCutGap.AddressedCachedTableRead

open BinaryArithmetic ImmutableReferenceSimulation BooleanTableRead
open AddressedCachedController (RepresentsStore)
open AddressedCachedCellRead (Loaded read read_spec)
open PackedWordPairTable (Extends)
open WordPairTableRead (Table)

structure Keeps (before after : BitState 244) : Prop where
  heap : Extends before.heap after.heap
  registers : after.registers = before.registers
  stack : after.stack = before.stack
  tape : after.source = before.source

theorem Keeps.trans {a b c : BitState 244} (first : Keeps a b) (last : Keeps b c) : Keeps a c :=
  ⟨first.heap.trans last.heap,last.registers.trans first.registers,last.stack.trans first.stack,
    last.tape.trans first.tape⟩

private theorem loaded (prior : BitState 244) (base addr : Bits) (logical : ImmutableReferenceSimulation.Heap)
    (represented : RepresentsStore prior base logical) :
    ∃ found, read prior .r1 base addr = some found ∧
      found.cell.map eraseCell = (eraseHeap logical)[value addr]? ∧ Keeps prior found.state ∧
      RepresentsStore found.state base logical := by
  obtain ⟨typed,legacy,cache,ready,trie,extent,same,layout,room,shape⟩ := represented
  obtain ⟨found,fresh,ran,saw,raw,regs,stack,tape,valid,oldRoot,_,_⟩ :=
    read_spec prior .r1 base addr typed legacy cache ready trie same layout
  have shifted : (eraseState found.state).registers = (eraseState prior).registers :=
    congrArg (Registers.map value) regs
  refine ⟨found,ran,?_,⟨⟨fresh,raw⟩,regs,stack,tape⟩,typed,legacy,cache,valid,?_,?_,same,layout,room,shape⟩
  · rw [saw,shape]
    simp only [eraseHeap,List.getElem?_map,Array.getElem?_toList]
  · rw [shifted]
    exact oldRoot
  · rw [shifted]
    change BoolList (eraseHeap found.state.heap) (eraseState prior).registers.d typed.next
    rw [raw,PackedBooleanConstructor.eraseHeap_append]
    exact PackedBooleanConstructor.boolList_extend extent _

private theorem list_end (prior : BitState 244) (base addr : Bits) (logical : ImmutableReferenceSimulation.Heap)
    (represented : RepresentsStore prior base logical)
    (shape : (eraseHeap logical)[value addr]? = some .nil) :
    ∃ found, read prior .r1 base addr = some found ∧ found.cell = some .nil ∧ Keeps prior found.state ∧
      RepresentsStore found.state base logical := by
  obtain ⟨found,ran,seen,kept,next⟩ := loaded prior base addr logical represented
  rw [shape] at seen
  refine ⟨found,ran,?_,kept,next⟩
  cases cell : found.cell with
  | none => simp [cell] at seen
  | some item => cases item <;> simp_all [eraseCell,Cell.map]

private theorem pair_read (prior : BitState 244) (base addr : Bits) (logical : ImmutableReferenceSimulation.Heap)
    (represented : RepresentsStore prior base logical) {left right : ℕ}
    (shape : (eraseHeap logical)[value addr]? = some (.pair left right)) :
    ∃ found a b, read prior .r1 base addr = some found ∧ found.cell = some (.pair a b) ∧
      value a = left ∧ value b = right ∧ Keeps prior found.state ∧ RepresentsStore found.state base logical := by
  obtain ⟨found,ran,seen,kept,next⟩ := loaded prior base addr logical represented
  rw [shape] at seen
  cases cell : found.cell with
  | none => simp [cell] at seen
  | some item =>
    cases item with
    | nil | flag => simp [cell,eraseCell,Cell.map] at seen
    | pair a b =>
      simp [cell,eraseCell,Cell.map] at seen
      exact ⟨found,a,b,ran,cell,seen.1,seen.2,kept,next⟩

private theorem flag_read (prior : BitState 244) (base addr : Bits) (logical : ImmutableReferenceSimulation.Heap)
    (represented : RepresentsStore prior base logical) {bit : Bool}
    (shape : (eraseHeap logical)[value addr]? = some (.flag bit)) :
    ∃ found, read prior .r1 base addr = some found ∧ found.cell = some (.flag bit) ∧ Keeps prior found.state ∧
      RepresentsStore found.state base logical := by
  obtain ⟨found,ran,seen,kept,next⟩ := loaded prior base addr logical represented
  rw [shape] at seen
  refine ⟨found,ran,?_,kept,next⟩
  cases cell : found.cell with
  | none => simp [cell] at seen
  | some item => cases item <;> simp_all [eraseCell,Cell.map]

structure Scan (α : Type) where
  data : α
  state : BitState 244
  operations : ℕ

def word (base : Bits) : ℕ → BitState 244 → Bits → Option (Scan Bits)
  | 0, _, _ => none
  | fuel+1, prior, addr => (read prior .r1 base addr).bind fun found =>
    match found.cell with
    | some .nil => some ⟨[],found.state,found.operations+8⟩
    | some (.pair bit rest) => (read found.state .r1 base bit).bind fun checked =>
      match checked.cell with
      | some (.flag digit) => (word base fuel checked.state rest).map fun tail =>
        ⟨digit::tail.data,tail.state,found.operations+checked.operations+tail.operations+16⟩
      | _ => none
    | _ => none

def entry (base : Bits) (fuel : ℕ) (prior : BitState 244) (addr : Bits) : Option (Scan (Bits × Bits)) :=
  (read prior .r1 base addr).bind fun found =>
    match found.cell with
    | some (.pair left right) =>
      (word base fuel found.state left).bind fun a =>
        (word base fuel a.state right).map fun b =>
          ⟨(a.data,b.data),b.state,found.operations+a.operations+b.operations+16⟩
    | _ => none

def table (base : Bits) (wordFuel : ℕ) : ℕ → BitState 244 → Bits → Option (Scan (List (Bits × Bits)))
  | 0, _, _ => none
  | fuel+1, prior, addr => (read prior .r1 base addr).bind fun found =>
    match found.cell with
    | some .nil => some ⟨[],found.state,found.operations+8⟩
    | some (.pair item rest) => (entry base wordFuel found.state item).bind fun row =>
      (table base wordFuel fuel row.state rest).map fun next =>
        ⟨row.data::next.data,next.state,found.operations+row.operations+next.operations+16⟩
    | _ => none

theorem word_spec {logical : ImmutableReferenceSimulation.Heap} {root : ℕ} {bits : Bits}
    (stored : BoolList (eraseHeap logical) root bits) (base : Bits) (fuel : ℕ) (enough : bits.length < fuel)
    (prior : BitState 244) (addr : Bits) (address : value addr = root) (related : RepresentsStore prior base logical) :
    ∃ found, word base fuel prior addr = some found ∧ found.data = bits ∧ Keeps prior found.state ∧
      RepresentsStore found.state base logical := by
  induction stored generalizing prior addr fuel with
  | nil atRoot =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      obtain ⟨node,seen,last,held,ready⟩ := list_end prior base addr logical related (by rwa [address])
      exact ⟨⟨[],node.state,node.operations+8⟩,by simp only [word,seen,Option.bind_some,last],rfl,held,ready⟩
  | @cons root bit tail digit digits atRoot atBit rest ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      obtain ⟨node,first,last,seen,selected,headAddr,tailAddr,held,ready⟩ :=
        pair_read prior base addr logical related (by rwa [address])
      obtain ⟨letter,fetch,isDigit,keepLetter,readyTail⟩ :=
        flag_read node.state base first logical ready (by rwa [headAddr])
      have smaller : digits.length < fuel := by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using enough
      obtain ⟨next,ran,output,after,readyOut⟩ := ih fuel smaller letter.state last tailAddr readyTail
      refine ⟨⟨digit::next.data,next.state,node.operations+letter.operations+next.operations+16⟩,
        ?_,by rw [output],held.trans (keepLetter.trans after),readyOut⟩
      simp only [word,seen,Option.bind_some,selected,fetch,isDigit,ran,Option.map_some]

theorem entry_spec {logical : ImmutableReferenceSimulation.Heap} (base : Bits) (fuel : ℕ)
    (wide : logical.length ≤ fuel) (prior : BitState 244) (addr : Bits) {left right : ℕ} {a b : Bits}
    (related : RepresentsStore prior base logical) (shape : (eraseHeap logical)[value addr]? = some (.pair left right))
    (first : BoolList (eraseHeap logical) left a) (second : BoolList (eraseHeap logical) right b) :
    ∃ found, entry base fuel prior addr = some found ∧ found.data = (a,b) ∧ Keeps prior found.state ∧
      RepresentsStore found.state base logical := by
  obtain ⟨node,x,y,seen,fields,leftAddr,rightAddr,held,ready⟩ := pair_read prior base addr logical related shape
  have size {root : ℕ} {bits : Bits} (stored : BoolList (eraseHeap logical) root bits) : bits.length < fuel := by
    apply (AddressedStoredWordBounds.length_lt stored).trans_le
    simpa only [eraseHeap,List.length_map] using wide
  obtain ⟨u,readLeft,leftWord,keepLeft,readyRight⟩ :=
    word_spec first base fuel (size first) node.state x leftAddr ready
  obtain ⟨v,readRight,rightWord,keepRight,readyOut⟩ :=
    word_spec second base fuel (size second) u.state y rightAddr readyRight
  refine ⟨⟨(u.data,v.data),v.state,node.operations+u.operations+v.operations+16⟩,
    ?_,by rw [leftWord,rightWord],held.trans (keepLeft.trans keepRight),readyOut⟩
  simp only [entry,seen,fields,readLeft,readRight,Option.bind_some,Option.map_some]

theorem table_spec {logical : ImmutableReferenceSimulation.Heap} {root : ℕ} {rows : List (Bits × Bits)}
    (stored : Table (eraseHeap logical) root rows) (base : Bits) (wordFuel : ℕ) (wide : logical.length ≤ wordFuel)
    (fuel : ℕ) (enough : rows.length < fuel) (prior : BitState 244) (addr : Bits) (address : value addr = root)
    (related : RepresentsStore prior base logical) :
    ∃ found, table base wordFuel fuel prior addr = some found ∧ found.data = rows ∧ Keeps prior found.state ∧
      RepresentsStore found.state base logical := by
  induction stored generalizing prior addr fuel with
  | nil atRoot =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      obtain ⟨node,ran,empty,held,ready⟩ := list_end prior base addr logical related (by rwa [address])
      exact ⟨⟨[],node.state,node.operations+8⟩,by simp only [table,ran,empty,Option.bind_some],rfl,held,ready⟩
  | @cons root item tail num den a b rest atRoot atItem left right children ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      obtain ⟨node,first,last,seen,selected,firstAddr,lastAddr,held,ready⟩ :=
        pair_read prior base addr logical related (by rwa [address])
      obtain ⟨row,readRow,fields,keepRow,readyTail⟩ :=
        entry_spec base wordFuel wide node.state first ready (by rwa [firstAddr]) left right
      have smaller : rest.length < fuel := by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using enough
      obtain ⟨next,ran,output,after,readyOut⟩ := ih fuel smaller row.state last lastAddr readyTail
      refine ⟨⟨row.data::next.data,next.state,node.operations+row.operations+next.operations+16⟩,
        ?_,by rw [fields,output],held.trans (keepRow.trans after),readyOut⟩
      simp only [table,seen,selected,readRow,ran,Option.bind_some,Option.map_some]

theorem row_count {logical : ImmutableReferenceSimulation.Heap} {root : ℕ} {rows : List (Bits × Bits)}
    (stored : Table (eraseHeap logical) root rows) : rows.length < logical.length := by
  have spine : IndexSpine (eraseHeap logical) root rows.length := by
    induction stored with
    | nil atRoot => exact .nil atRoot
    | cons atRoot _ _ _ _ tail => exact .cons atRoot tail
  simpa only [eraseHeap,List.length_map] using PhysicalCoverReader.spine_short spine

end DirectedFlowCutGap.AddressedCachedTableRead
