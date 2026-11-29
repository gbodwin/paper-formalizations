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

def queryCells (E B : ℕ) : ℕ := 4*(E+B+4)+2

def queryWork (P E B : ℕ) : ℕ :=
  AddressedCachedWorkBound.readInstructionBudget 0 P E B+16

private theorem query_paid {P E B : ℕ} (prior : BitState 244) (base addr : Bits)
    (logical : ImmutableReferenceSimulation.Heap) (related : RepresentsStore prior base logical)
    (words : ImmutableReferenceSimulation.Heap.Bounded B logical) (baseSize : base.length ≤ E) (addrSize : addr.length ≤ B)
    (cap : prior.records+queryCells E B ≤ P) {actual : Loaded 244}
    (ran : read prior .r1 base addr = some actual) :
    actual.state.records ≤ prior.records+queryCells E B ∧ actual.operations+16 ≤ queryWork P E B ∧
    ∀ cell, actual.cell = some cell → cell.Bounded B := by
  obtain ⟨typed,legacy,cache,ready,trie,_,same,layout,_,shape⟩ := related
  obtain ⟨out,fresh,checked,selected,extended,_,stack,_,_,_,room,fee⟩ :=
    read_spec prior .r1 base addr typed legacy cache ready trie same layout
  have eq := Option.some.inj (checked.symm.trans ran)
  subst actual
  have heapSize : prior.heap.length ≤ P := by
    unfold State.records at cap
    omega
  have work := AddressedCachedWorkBound.read_paid (C:=0) heapSize baseSize addrSize
  have key : AddressedCachedCellRead.keyWidth base addr ≤ E+B+4 := by
    unfold AddressedCachedCellRead.keyWidth
    omega
  refine ⟨?_,?_,?_⟩
  · unfold State.records queryCells
    rw [extended,List.length_append,stack]
    omega
  · unfold queryWork
    omega
  · intro cell observed
    have present : logical[value addr]? = some cell := by
      rw [shape,Array.getElem?_toList,← selected,observed]
    exact words cell (List.mem_of_getElem? present)

set_option maxHeartbeats 750000 in
theorem word_metered {logical : ImmutableReferenceSimulation.Heap} {root : ℕ} {bits : Bits} {P E B : ℕ}
    (stored : BoolList (eraseHeap logical) root bits) (base : Bits) (fuel : ℕ) (enough : bits.length < fuel)
    (prior : BitState 244) (addr : Bits) (address : value addr = root) (related : RepresentsStore prior base logical)
    (words : ImmutableReferenceSimulation.Heap.Bounded B logical) (baseSize : base.length ≤ E) (addrSize : addr.length ≤ B)
    (cap : prior.records+2*fuel*queryCells E B ≤ P) :
    ∃ found, word base fuel prior addr = some found ∧ found.data = bits ∧ Keeps prior found.state ∧
      RepresentsStore found.state base logical ∧ found.state.records ≤ prior.records+2*fuel*queryCells E B ∧
      found.operations ≤ 2*fuel*queryWork P E B := by
  let Q := queryCells E B
  let W := queryWork P E B
  induction stored generalizing prior addr fuel with
  | nil atRoot =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      obtain ⟨node,seen,last,held,ready⟩ := list_end prior base addr logical related (by rwa [address])
      have limit : prior.records+Q ≤ P := by
        change prior.records+2*(fuel+1)*Q ≤ P at cap
        rw [show 2*(fuel+1)*Q = 2*fuel*Q+2*Q by ring] at cap
        omega
      obtain ⟨heap,paid,_⟩ := query_paid prior base addr logical related words baseSize addrSize limit seen
      refine ⟨⟨[],node.state,node.operations+8⟩,by simp only [word,seen,Option.bind_some,last],rfl,held,ready,?_,?_⟩
      · change node.state.records ≤ prior.records+2*(fuel+1)*Q
        rw [show 2*(fuel+1)*Q = 2*fuel*Q+2*Q by ring]
        change node.state.records ≤ prior.records+Q at heap
        omega
      · change node.operations+8 ≤ 2*(fuel+1)*W
        rw [show 2*(fuel+1)*W = 2*fuel*W+2*W by ring]
        change node.operations+16 ≤ W at paid
        omega
  | @cons root bit tail digit digits atRoot atBit rest ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      change prior.records+2*(fuel+1)*Q ≤ P at cap
      rw [show 2*(fuel+1)*Q = 2*fuel*Q+2*Q by ring] at cap
      obtain ⟨node,first,last,seen,selected,headAddr,tailAddr,held,ready⟩ :=
        pair_read prior base addr logical related (by rwa [address])
      have firstCap : prior.records+Q ≤ P := by omega
      obtain ⟨nodeHeap,nodePaid,fields⟩ :=
        query_paid prior base addr logical related words baseSize addrSize firstCap seen
      obtain ⟨headWidth,tailWidth⟩ := fields (.pair first last) selected
      change node.state.records ≤ prior.records+Q at nodeHeap
      have flagCap : node.state.records+Q ≤ P := by omega
      obtain ⟨letter,fetch,isDigit,keepLetter,readyTail⟩ :=
        flag_read node.state base first logical ready (by rwa [headAddr])
      obtain ⟨flagHeap,flagPaid,_⟩ := query_paid node.state base first logical ready words baseSize headWidth flagCap fetch
      change letter.state.records ≤ node.state.records+Q at flagHeap
      have tailCap : letter.state.records+2*fuel*Q ≤ P := by omega
      have smaller : digits.length < fuel := by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using enough
      obtain ⟨next,ran,output,after,readyOut,tailHeap,tailPaid⟩ :=
        ih fuel smaller letter.state last tailAddr readyTail tailWidth tailCap
      refine ⟨⟨digit::next.data,next.state,node.operations+letter.operations+next.operations+16⟩,
        ?_,by rw [output],held.trans (keepLetter.trans after),readyOut,?_,?_⟩
      · simp only [word,seen,Option.bind_some,selected,fetch,isDigit,ran,Option.map_some]
      · change next.state.records ≤ prior.records+2*(fuel+1)*Q
        rw [show 2*(fuel+1)*Q = 2*fuel*Q+2*Q by ring]
        change next.state.records ≤ letter.state.records+2*fuel*Q at tailHeap
        omega
      · change node.operations+letter.operations+next.operations+16 ≤ 2*(fuel+1)*W
        rw [show 2*(fuel+1)*W = 2*fuel*W+2*W by ring]
        change node.operations+16 ≤ W at nodePaid
        change letter.operations+16 ≤ W at flagPaid
        change next.operations ≤ 2*fuel*W at tailPaid
        omega

set_option maxHeartbeats 800000 in
theorem entry_metered {logical : ImmutableReferenceSimulation.Heap} {P E B : ℕ} (base : Bits) (fuel : ℕ)
    (wide : logical.length ≤ fuel) (prior : BitState 244) (addr : Bits) {left right : ℕ} {a b : Bits}
    (related : RepresentsStore prior base logical) (shape : (eraseHeap logical)[value addr]? = some (.pair left right))
    (first : BoolList (eraseHeap logical) left a) (second : BoolList (eraseHeap logical) right b)
    (words : ImmutableReferenceSimulation.Heap.Bounded B logical) (baseSize : base.length ≤ E) (addrSize : addr.length ≤ B)
    (cap : prior.records+(1+4*fuel)*queryCells E B ≤ P) :
    ∃ found, entry base fuel prior addr = some found ∧ found.data = (a,b) ∧ Keeps prior found.state ∧
      RepresentsStore found.state base logical ∧ found.state.records ≤ prior.records+(1+4*fuel)*queryCells E B ∧
      found.operations ≤ (1+4*fuel)*queryWork P E B := by
  let Q := queryCells E B
  let W := queryWork P E B
  change prior.records+(1+4*fuel)*Q ≤ P at cap
  rw [show (1+4*fuel)*Q = Q+2*fuel*Q+2*fuel*Q by ring] at cap
  obtain ⟨node,x,y,seen,fields,leftAddr,rightAddr,held,ready⟩ := pair_read prior base addr logical related shape
  have nodeCap : prior.records+Q ≤ P := by omega
  obtain ⟨nodeSize,nodePaid,limits⟩ := query_paid prior base addr logical related words baseSize addrSize nodeCap seen
  obtain ⟨firstWidth,secondWidth⟩ := limits (.pair x y) fields
  have size {root : ℕ} {bits : Bits} (value : BoolList (eraseHeap logical) root bits) : bits.length < fuel := by
    apply (AddressedStoredWordBounds.length_lt value).trans_le
    simpa only [eraseHeap,List.length_map] using wide
  change node.state.records ≤ prior.records+Q at nodeSize
  have firstCap : node.state.records+2*fuel*Q ≤ P := by omega
  obtain ⟨u,readLeft,leftWord,keepLeft,readyRight,leftSize,leftPaid⟩ :=
    word_metered first base fuel (size first) node.state x leftAddr ready words baseSize firstWidth firstCap
  change u.state.records ≤ node.state.records+2*fuel*Q at leftSize
  have secondCap : u.state.records+2*fuel*Q ≤ P := by omega
  obtain ⟨v,readRight,rightWord,keepRight,readyOut,rightSize,rightPaid⟩ :=
    word_metered second base fuel (size second) u.state y rightAddr readyRight words baseSize secondWidth secondCap
  refine ⟨⟨(u.data,v.data),v.state,node.operations+u.operations+v.operations+16⟩,
    ?_,by rw [leftWord,rightWord],held.trans (keepLeft.trans keepRight),readyOut,?_,?_⟩
  · simp only [entry,seen,fields,readLeft,readRight,Option.bind_some,Option.map_some]
  · change v.state.records ≤ prior.records+(1+4*fuel)*Q
    change v.state.records ≤ u.state.records+2*fuel*Q at rightSize
    rw [show (1+4*fuel)*Q = Q+2*fuel*Q+2*fuel*Q by ring]
    omega
  · change node.operations+u.operations+v.operations+16 ≤ (1+4*fuel)*W
    change node.operations+16 ≤ W at nodePaid
    change u.operations ≤ 2*fuel*W at leftPaid
    change v.operations ≤ 2*fuel*W at rightPaid
    rw [show (1+4*fuel)*W = W+2*fuel*W+2*fuel*W by ring]
    omega

def tableQueries (wordFuel fuel : ℕ) : ℕ := fuel*(2+4*wordFuel)

set_option maxHeartbeats 900000 in
theorem table_metered {logical : ImmutableReferenceSimulation.Heap} {root : ℕ} {rows : List (Bits × Bits)}
    {P E B : ℕ} (stored : Table (eraseHeap logical) root rows) (base : Bits)
    (wordFuel : ℕ) (wide : logical.length ≤ wordFuel) (fuel : ℕ) (enough : rows.length < fuel)
    (prior : BitState 244) (addr : Bits) (address : value addr = root) (related : RepresentsStore prior base logical)
    (words : ImmutableReferenceSimulation.Heap.Bounded B logical) (baseSize : base.length ≤ E) (addrSize : addr.length ≤ B)
    (cap : prior.records+tableQueries wordFuel fuel*queryCells E B ≤ P) :
    ∃ found, table base wordFuel fuel prior addr = some found ∧ found.data = rows ∧ Keeps prior found.state ∧
      RepresentsStore found.state base logical ∧
      found.state.records ≤ prior.records+tableQueries wordFuel fuel*queryCells E B ∧
      found.operations ≤ tableQueries wordFuel fuel*queryWork P E B := by
  let Q := queryCells E B
  let W := queryWork P E B
  have splitCount (g rate : ℕ) :
      tableQueries wordFuel (g+1)*rate = tableQueries wordFuel g*rate+rate+(1+4*wordFuel)*rate := by
    unfold tableQueries
    ring
  induction stored generalizing prior addr fuel with
  | nil atRoot =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      change prior.records+tableQueries wordFuel (fuel+1)*Q ≤ P at cap
      rw [splitCount] at cap
      obtain ⟨node,ran,empty,held,ready⟩ := list_end prior base addr logical related (by rwa [address])
      have available : prior.records+Q ≤ P := by omega
      obtain ⟨heap,paid,_⟩ := query_paid prior base addr logical related words baseSize addrSize available ran
      refine ⟨⟨[],node.state,node.operations+8⟩,by simp only [table,ran,empty,Option.bind_some],rfl,held,ready,?_,?_⟩
      · change node.state.records ≤ prior.records+tableQueries wordFuel (fuel+1)*Q
        rw [splitCount]
        change node.state.records ≤ prior.records+Q at heap
        omega
      · change node.operations+8 ≤ tableQueries wordFuel (fuel+1)*W
        rw [splitCount]
        change node.operations+16 ≤ W at paid
        omega
  | @cons root item tail num den a b rest atRoot atItem left right children ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      change prior.records+tableQueries wordFuel (fuel+1)*Q ≤ P at cap
      rw [splitCount] at cap
      obtain ⟨node,first,last,seen,selected,firstAddr,lastAddr,held,ready⟩ :=
        pair_read prior base addr logical related (by rwa [address])
      have available : prior.records+Q ≤ P := by omega
      obtain ⟨nodeSize,nodePaid,limits⟩ :=
        query_paid prior base addr logical related words baseSize addrSize available seen
      obtain ⟨firstWidth,lastWidth⟩ := limits (.pair first last) selected
      change node.state.records ≤ prior.records+Q at nodeSize
      have rowCap : node.state.records+(1+4*wordFuel)*Q ≤ P := by omega
      obtain ⟨row,readRow,fields,keepRow,readyTail,rowSize,rowPaid⟩ :=
        entry_metered base wordFuel wide node.state first ready (by rwa [firstAddr]) left right words baseSize firstWidth rowCap
      change row.state.records ≤ node.state.records+(1+4*wordFuel)*Q at rowSize
      have smaller : rest.length < fuel := by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using enough
      have tailCap : row.state.records+tableQueries wordFuel fuel*Q ≤ P := by omega
      obtain ⟨next,ran,output,after,readyOut,tailSize,tailPaid⟩ :=
        ih fuel smaller row.state last lastAddr readyTail lastWidth tailCap
      refine ⟨⟨row.data::next.data,next.state,node.operations+row.operations+next.operations+16⟩,
        ?_,by rw [fields,output],held.trans (keepRow.trans after),readyOut,?_,?_⟩
      · simp only [table,seen,selected,readRow,ran,Option.bind_some,Option.map_some]
      · change next.state.records ≤ prior.records+tableQueries wordFuel (fuel+1)*Q
        change next.state.records ≤ row.state.records+tableQueries wordFuel fuel*Q at tailSize
        rw [splitCount]
        omega
      · change node.operations+row.operations+next.operations+16 ≤ tableQueries wordFuel (fuel+1)*W
        rw [splitCount]
        change node.operations+16 ≤ W at nodePaid
        change row.operations ≤ (1+4*wordFuel)*W at rowPaid
        change next.operations ≤ tableQueries wordFuel fuel*W at tailPaid
        omega

end DirectedFlowCutGap.AddressedCachedTableRead
