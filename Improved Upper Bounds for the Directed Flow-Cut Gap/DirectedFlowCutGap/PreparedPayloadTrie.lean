import DirectedFlowCutGap.PayloadTrieReadProgram
import DirectedFlowCutGap.PackedWordPairTable

/-! Assemble a typed payload trie and a padded address using paid binary
heap operations, then run the fixed lookup program. -/
namespace DirectedFlowCutGap.PreparedPayloadTrie

open BinaryArithmetic BinaryPayloadTrie
open ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PackedBooleanConstructor (heapBound_mono)
open PayloadTrieReadProgram (Entry Trie)
open PackedWordPairTable (Prepared StateBound Extends word word_spec)

private def entryInto (entry : Option Bits) (s : Prepared) : Prepared :=
  match entry with
  | none => PackedWordPairTable.allocate .nil s
  | some payload =>
    let saved := word payload s
    PackedWordPairTable.allocate (.pair saved.root saved.root) saved

def trieInto : Tree → Prepared → Prepared
  | .empty, s => PackedWordPairTable.allocate .nil s
  | .node entry zero one, s =>
    let saved := entryInto entry s
    let left := trieInto zero saved
    let right := trieInto one left
    let children := PackedWordPairTable.allocate (.pair left.root right.root) right
    PackedWordPairTable.allocate (.pair saved.root children.root) children

private def cellCopyWork (c : Cell Bits) : ℕ := (copyCell c).2+2

private def prefixCopyWork (heap : Heap) : ℕ := (heap.map cellCopyWork).sum

private theorem append_work (heap : Heap) (cell : Cell Bits) :
    (appendCell heap cell).2 = prefixCopyWork heap+cellCopyWork cell := by
  induction heap with
  | nil => simp [appendCell,prefixCopyWork,cellCopyWork]
  | cons first rest ih =>
    simp only [appendCell,ih,prefixCopyWork,List.map_cons,List.sum_cons,cellCopyWork]
    omega

private theorem prefixCopyWork_reverse (heap : Heap) : prefixCopyWork heap.reverse = prefixCopyWork heap := by
  simp only [prefixCopyWork,List.map_reverse,List.sum_reverse]

private structure Builder where
  reversed : Heap
  copyWork : ℕ
  recordsCopyWork : copyWork = prefixCopyWork reversed
  next : Bits
  root : Bits
  operations : ℕ

private def Builder.start (s : Prepared) : Builder :=
  ⟨s.heap.reverse,prefixCopyWork s.heap.reverse,rfl,s.next,s.root,s.operations⟩

private def Builder.finish (s : Builder) : Prepared :=
  ⟨s.reversed.reverse,s.next,s.root,s.operations⟩

private def Builder.allocate (s : Builder) (c : Cell Bits) : Builder :=
  let work := s.copyWork+cellCopyWork c
  let root := EncodedSequenceAccess.copyBits s.next
  let next := increment true s.next
  ⟨c::s.reversed,work,by simp only [work,s.recordsCopyWork,prefixCopyWork,List.map_cons,List.sum_cons,Nat.add_comm],
    next.1,root.1,s.operations+work+root.2+next.2+32⟩

private theorem Builder.start_finish (s : Prepared) : (Builder.start s).finish = s := by
  cases s
  simp only [Builder.start,Builder.finish,List.reverse_reverse]

private theorem Builder.finish_allocate (s : Builder) (c : Cell Bits) :
    (s.allocate c).finish = PackedWordPairTable.allocate c s.finish := by
  simp only [Builder.allocate,Builder.finish,PackedWordPairTable.allocate,appendCell_value,append_work,
    List.reverse_cons,prefixCopyWork_reverse,s.recordsCopyWork]

private def buildWord : Bits → Builder → Builder
  | [], s => s.allocate .nil
  | bit::rest, s =>
    let tail := buildWord rest s
    let flag := tail.allocate (.flag bit)
    flag.allocate (.pair flag.root tail.root)

private theorem buildWord_eq (bits : Bits) (s : Builder) : (buildWord bits s).finish = word bits s.finish := by
  induction bits generalizing s with
  | nil => exact s.finish_allocate .nil
  | cons bit rest ih =>
    have saved := ih s
    have flag := (buildWord rest s).finish_allocate (.flag bit)
    have tailRoot := congrArg Prepared.root saved
    have flagRoot := congrArg Prepared.root (flag.trans (congrArg (PackedWordPairTable.allocate (.flag bit)) saved))
    simp only [buildWord,word,Builder.finish_allocate,saved]
    change PackedWordPairTable.allocate (.pair (Builder.allocate (buildWord rest s) (.flag bit)).root
      (buildWord rest s).root) (PackedWordPairTable.allocate (.flag bit) (word rest s.finish)) = _
    rw [show (buildWord rest s).root = (word rest s.finish).root from tailRoot,
      show (Builder.allocate (buildWord rest s) (.flag bit)).root =
        (PackedWordPairTable.allocate (.flag bit) (word rest s.finish)).root from flagRoot]

private def buildEntry (entry : Option Bits) (s : Builder) : Builder :=
  match entry with
  | none => s.allocate .nil
  | some bits =>
    let saved := buildWord bits s
    saved.allocate (.pair saved.root saved.root)

private theorem buildEntry_eq (entry : Option Bits) (s : Builder) :
    (buildEntry entry s).finish = entryInto entry s.finish := by
  cases entry with
  | none => exact s.finish_allocate .nil
  | some bits =>
    have saved := buildWord_eq bits s
    have root : (buildWord bits s).root = (word bits s.finish).root := congrArg Prepared.root saved
    simp only [buildEntry,entryInto,Builder.finish_allocate,saved,root]

private def buildTrie : Tree → Builder → Builder
  | .empty, s => s.allocate .nil
  | .node entry zero one, s =>
    let saved := buildEntry entry s
    let left := buildTrie zero saved
    let right := buildTrie one left
    let children := right.allocate (.pair left.root right.root)
    children.allocate (.pair saved.root children.root)

private theorem buildTrie_eq (tree : Tree) (s : Builder) : (buildTrie tree s).finish = trieInto tree s.finish := by
  induction tree generalizing s with
  | empty => exact s.finish_allocate .nil
  | node entry zero one hz ho =>
    let saved := buildEntry entry s
    let left := buildTrie zero saved
    let right := buildTrie one left
    let children := right.allocate (.pair left.root right.root)
    have savedEq : saved.finish = entryInto entry s.finish := buildEntry_eq entry s
    have leftEq : left.finish = trieInto zero (entryInto entry s.finish) := by
      change (buildTrie zero saved).finish = _
      rw [hz,savedEq]
    have rightEq : right.finish = trieInto one (trieInto zero (entryInto entry s.finish)) := by
      change (buildTrie one left).finish = _
      rw [ho,leftEq]
    have savedRoot : saved.root = (entryInto entry s.finish).root := congrArg Prepared.root savedEq
    have leftRoot : left.root = (trieInto zero (entryInto entry s.finish)).root := congrArg Prepared.root leftEq
    have rightRoot : right.root = (trieInto one (trieInto zero (entryInto entry s.finish))).root :=
      congrArg Prepared.root rightEq
    have childrenEq : children.finish = PackedWordPairTable.allocate
        (.pair (trieInto zero (entryInto entry s.finish)).root
          (trieInto one (trieInto zero (entryInto entry s.finish))).root)
        (trieInto one (trieInto zero (entryInto entry s.finish))) := by
      change (right.allocate (.pair left.root right.root)).finish = _
      rw [Builder.finish_allocate,leftRoot,rightRoot,rightEq]
    have childrenRoot : children.root = (PackedWordPairTable.allocate
        (.pair (trieInto zero (entryInto entry s.finish)).root
          (trieInto one (trieInto zero (entryInto entry s.finish))).root)
        (trieInto one (trieInto zero (entryInto entry s.finish)))).root := congrArg Prepared.root childrenEq
    change (children.allocate (.pair saved.root children.root)).finish = _
    rw [Builder.finish_allocate,savedRoot,childrenRoot,childrenEq,trieInto]

private def trieIntoWithBuilder (tree : Tree) (s : Prepared) : Prepared :=
  (buildTrie tree (Builder.start s)).finish

/-- Build the identical ordered heap and charge by maintaining the cost of
copying its prefix. Each native allocation prepends one cell to the builder. -/
@[csimp] theorem trieInto_compiler_eq : trieInto = trieIntoWithBuilder := by
  funext tree s
  simp only [trieIntoWithBuilder,buildTrie_eq,Builder.start_finish]

private def entryCells : Option Bits → ℕ
  | none => 1
  | some payload => 2+2*payload.length

def cells : Tree → ℕ
  | .empty => 1
  | .node entry zero one => entryCells entry + cells zero + cells one + 2

theorem cells_insert (t : Tree) (key word : Bits) :
    cells (t.insert key word) ≤ cells t+4*key.length+2*word.length+5 := by
  induction key generalizing t with
  | nil =>
    cases t with
    | empty =>
      rw [← Tree.insert_materialize Tree.empty]
      simp [cells,entryCells]
      omega
    | node saved zero one =>
      cases saved <;> simp [cells,entryCells] <;> omega
  | cons bit key ih =>
    cases bit <;> cases t with
    | empty =>
      rw [← Tree.insert_materialize Tree.empty]
      have tail := ih .empty
      simp [cells,entryCells] at tail ⊢
      omega
    | node saved zero one =>
      have left := ih zero
      have right := ih one
      simp only [Tree.insert_left,Tree.insert_right,cells,List.length_cons]
      omega

theorem cells_ofStore (s : BinaryPayloadStore.Store) :
    cells (ofStore s).tree ≤ 5*slotsSize s.slots+1 := by
  rcases s with ⟨next,slots⟩
  induction slots with
  | nil => simp [ofStore_empty,cells,slotsSize]
  | cons slot rest ih =>
    rw [ofStore_cons]
    have insert := cells_insert (ofStore ⟨next,rest⟩).tree (trim slot.address).1 slot.payload
    have width := (trim_spec slot.address).2.2.1
    simp only [slotsSize,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem entry_extend {h k : Heap} (ext : Extends h k) {root : ℕ} {entry : Option Bits}
    (stored : Entry (eraseHeap h) root entry) : Entry (eraseHeap k) root entry := by
  cases stored with
  | empty hn => exact .empty (ext.lookup hn)
  | word hp payload => exact .word (ext.lookup hp) (ext.word payload)

private theorem trie_extend {h k : Heap} (ext : Extends h k) {root : ℕ} {tree : Tree}
    (stored : Trie (eraseHeap h) root tree) : Trie (eraseHeap k) root tree := by
  induction stored with
  | empty hn => exact .empty (ext.lookup hn)
  | node node children entry _ _ left right =>
    exact .node (ext.lookup node) (ext.lookup children) (entry_extend ext entry) left right

private theorem entry_spec (entry : Option Bits) {s : Prepared} (valid : StateBound s) :
    let out := entryInto entry s
    StateBound out ∧ Extends s.heap out.heap ∧
    out.heap.length = s.heap.length + entryCells entry ∧
    Entry (eraseHeap out.heap) (value out.root) entry := by
  cases entry with
  | none =>
    exact ⟨PackedWordPairTable.allocate_bound valid trivial,
      PackedWordPairTable.allocate_extends .., PackedWordPairTable.allocate_length ..,
      .empty (PackedWordPairTable.allocate_lookup valid .nil)⟩
  | some payload =>
    let saved := word payload s
    let data := Cell.pair saved.root saved.root
    have ws := word_spec payload valid
    have good : data.Bounded saved.heap.length := ⟨ws.bound.root_width,ws.bound.root_width⟩
    have ext := PackedWordPairTable.allocate_extends data saved
    refine ⟨PackedWordPairTable.allocate_bound ws.bound good,ws.extension.trans ext,?_,
      .word (PackedWordPairTable.allocate_lookup ws.bound data) (ext.word ws.representation)⟩
    change (PackedWordPairTable.allocate data saved).heap.length = _
    rw [PackedWordPairTable.allocate_length,ws.length,entryCells]
    omega

structure TrieResult (s : Prepared) (tree : Tree) (out : Prepared) : Prop where
  bound : StateBound out
  extension : Extends s.heap out.heap
  length : out.heap.length = s.heap.length + cells tree
  representation : Trie (eraseHeap out.heap) (value out.root) tree

theorem trie_spec (tree : Tree) {s : Prepared} (valid : StateBound s) :
    TrieResult s tree (trieInto tree s) := by
  induction tree generalizing s with
  | empty =>
    exact ⟨PackedWordPairTable.allocate_bound valid trivial,
      PackedWordPairTable.allocate_extends ..,PackedWordPairTable.allocate_length ..,
      .empty (PackedWordPairTable.allocate_lookup valid .nil)⟩
  | node entry zero one leftIH rightIH =>
    let saved := entryInto entry s
    let left := trieInto zero saved
    let right := trieInto one left
    let childData := Cell.pair left.root right.root
    let children := PackedWordPairTable.allocate childData right
    let rootData := Cell.pair saved.root children.root
    obtain ⟨entryBound, entryExt, entryLength, entryRep⟩ := entry_spec entry valid
    have hl := leftIH entryBound
    have hr := rightIH hl.bound
    have childrenGood : childData.Bounded right.heap.length :=
      ⟨hl.bound.root_width.trans hr.extension.length_le,hr.bound.root_width⟩
    have hc := PackedWordPairTable.allocate_bound hr.bound childrenGood
    have childExt := PackedWordPairTable.allocate_extends childData right
    have later := hl.extension.trans (hr.extension.trans childExt)
    have rootGood : rootData.Bounded children.heap.length :=
      ⟨entryBound.root_width.trans later.length_le,hc.root_width⟩
    have rootExt := PackedWordPairTable.allocate_extends rootData children
    refine ⟨PackedWordPairTable.allocate_bound hc rootGood,entryExt.trans (later.trans rootExt),?_,?_⟩
    · change (PackedWordPairTable.allocate rootData children).heap.length = _
      rw [PackedWordPairTable.allocate_length]
      have pairLength : children.heap.length = right.heap.length+1 := PackedWordPairTable.allocate_length ..
      rw [pairLength,hr.length,hl.length,entryLength,cells]
      omega
    · apply Trie.node (PackedWordPairTable.allocate_lookup hc rootData)
        (rootExt.lookup (PackedWordPairTable.allocate_lookup hr.bound childData))
      · exact entry_extend (later.trans rootExt) entryRep
      · exact trie_extend (hr.extension.trans (childExt.trans rootExt)) hl.representation
      · exact trie_extend (childExt.trans rootExt) hr.representation

def inputSize (tree : Tree) (address : Bits) : ℕ := cells tree + 2*address.length + 2

def prepare (s : BinaryPayloadTrie.Store) (address source : Bits) : BitState 12 × ℕ :=
  let trie := trieInto s.tree PackedWordPairTable.empty
  let key := trim address
  let stored := word key.1 trie
  (⟨stored.heap,stored.next,⟨stored.root,trie.root,[],[]⟩,[],0,source⟩,
    stored.operations+key.2+12)

theorem prepare_spec (s : BinaryPayloadTrie.Store) (address source : Bits) :
    let n := inputSize s.tree address
    let p := prepare s address source
    p.1.Bounded n n ∧ value p.1.next = p.1.heap.length ∧ p.1.source = source ∧
    BoolList (eraseState p.1).heap (eraseState p.1).registers.a (trim address).1 ∧
    Trie (eraseState p.1).heap (eraseState p.1).registers.b s.tree ∧ p.2 ≤ 100*n^3 := by
  let trie := trieInto s.tree PackedWordPairTable.empty
  let key := trim address
  let stored := word key.1 trie
  let n := inputSize s.tree address
  have tr := trie_spec s.tree PackedWordPairTable.empty_bound
  have info := word_spec key.1 tr.bound
  have padded := (trim_spec address).2.2.1
  have keyCost := (trim_spec address).2.2.2
  have extent : stored.heap.length+1 ≤ n := by
    have trieLength : trie.heap.length = cells s.tree := by
      change (trieInto s.tree PackedWordPairTable.empty).heap.length = cells s.tree
      simpa [PackedWordPairTable.empty] using tr.length
    rw [info.length,trieLength]
    dsimp [n,inputSize,key]
    omega
  have widthBound : stored.heap.length ≤ n := Nat.le_of_succ_le extent
  refine ⟨?_,info.bound.next_value,rfl,info.representation,?_,?_⟩
  · simp only [prepare, State.Bounded, State.records, List.length_nil, Nat.add_zero,
      Registers.All, List.not_mem_nil, false_implies]
    exact ⟨extent,info.bound.next_width.trans widthBound,
      heapBound_mono info.bound.heap_bound widthBound,
      ⟨info.bound.root_width.trans widthBound,
        (tr.bound.root_width.trans info.extension.length_le).trans widthBound,by omega,by omega⟩,
      fun _ => trivial⟩
  · exact trie_extend info.extension tr.representation
  · change stored.operations+key.2+12 ≤ 100*n^3
    have pot : stored.operations ≤ 64*n^3 := info.bound.charge.trans
      (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left widthBound 3))
    have p : 1 ≤ n := by dsimp [n,inputSize]; omega
    have cube : n ≤ n^3 := by
      calc
        n = n*1^2 := by simp
        _ ≤ n*n^2 := Nat.mul_le_mul_left n (Nat.pow_le_pow_left p 2)
        _ = _ := by ring
    have width : address.length+1 ≤ n := by dsimp [n,inputSize]; omega
    have charged : key.2 ≤ 8*address.length+1 := keyCost.le
    omega

theorem read (s : BinaryPayloadTrie.Store) (address source : Bits) :
    let n := inputSize s.tree address
    let prep := prepare s address source
    ∃ t charge out, t ≤ 7*address.length+3 ∧
      Run PayloadTrieReadProgram.program t charge prep.1 [] out ∧
      (eraseState out).heap = (eraseState prep.1).heap ∧ out.source = source ∧
      (attempt PayloadTrieReadProgram.program out).result = none ∧
      Entry (eraseState out).heap (eraseState out).registers.d (BinaryPayloadTrie.read s address).1 ∧
      prep.2 + charge + (attempt PayloadTrieReadProgram.program out).operations ≤ 100000*n^3 := by
  let n := inputSize s.tree address
  let prep := prepare s address source
  obtain ⟨bounded,_,original,key,trie,paid⟩ := prepare_spec s address source
  obtain ⟨t,charge,out,steps,ran,fixed,sourceEq,_,halted,found,spent⟩ :=
    PayloadTrieReadProgram.read_bit prep.1 bounded rfl key trie
  have width := (trim_spec address).2.2.1
  have limit : t ≤ 7*address.length+3 := by
    unfold PayloadTrieReadProgram.stepBudget at steps
    omega
  refine ⟨t,charge,out,limit,ran,fixed,sourceEq.trans original,halted,?_,?_⟩
  · rw [BinaryPayloadTrie.read_key]
    exact found
  · have one : 1 ≤ n := by dsimp [n,inputSize]; omega
    have room : t≤4*n := by dsimp [n,inputSize]; omega
    have heap : n+n+2*t+1 ≤ 11*n := by omega
    have regs : n+t+1 ≤ 6*n := by omega
    have model : completeBound 12 n n t ≤ 156*(4*n)*(11*n)^2 + 156*(6*n)*(6*n) := by
      unfold completeBound runBound stepBound controlCost
      norm_num
      gcongr
    have square : n^2 ≤ n^3 := by
      calc
        n^2 = n^2*1 := (Nat.mul_one _).symm
        _ ≤ n^2*n := Nat.mul_le_mul_left _ one
        _ = _ := by ring
    have total : 100*n^3 + (156*(4*n)*(11*n)^2 + 156*(6*n)*(6*n)) ≤ 100000*n^3 := by
      nlinarith
    rw [Nat.add_assoc]
    exact (Nat.add_le_add paid (spent.trans model)).trans total

end DirectedFlowCutGap.PreparedPayloadTrie
