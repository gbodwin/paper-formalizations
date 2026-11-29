import DirectedFlowCutGap.PayloadTrieReadProgram

/-! Insert a represented word with one fixed instruction table. Recursive
calls retain the old node and return a new child reference. The write path
uses fresh cells and leaves the earlier heap available to existing callers. -/
namespace DirectedFlowCutGap.PayloadTrieWriteProgram

open BinaryArithmetic BinaryPayloadTrie
open ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead PackedBooleanConstructor
open PayloadTrieReadProgram (Entry Trie)

def program : Program 31 := fun pc => match pc.val with
  | 0 => .branch .r1 1 30 30 3
  | 1 => .make .r3 (.pair .r1 .r1) 2
  | 2 => .make .r1 (.pair .r1 .r3) 3
  | 3 => .branch .r0 4 30 30 7
  | 4 => .field .r3 .r1 true 5
  | 5 => .make .r3 (.pair .r2 .r3) 6
  | 6 => .ret .r3
  | 7 => .field .r3 .r0 false 8
  | 8 => .branch .r3 30 9 14 30
  | 9 => .move .r3 .r1 10
  | 10 => .field .r1 .r1 true 11
  | 11 => .field .r1 .r1 false 12
  | 12 => .field .r0 .r0 true 13
  | 13 => .call 0 19 .r0
  | 14 => .move .r3 .r1 15
  | 15 => .field .r1 .r1 true 16
  | 16 => .field .r1 .r1 true 17
  | 17 => .field .r0 .r0 true 18
  | 18 => .call 0 25 .r0
  | 19 => .field .r1 .r3 true 20
  | 20 => .field .r1 .r1 true 21
  | 21 => .make .r1 (.pair .r0 .r1) 22
  | 22 => .field .r3 .r3 false 23
  | 23 => .make .r3 (.pair .r3 .r1) 6
  | 25 => .field .r1 .r3 true 26
  | 26 => .field .r1 .r1 false 27
  | 27 => .make .r1 (.pair .r1 .r0) 28
  | 28 => .field .r3 .r3 false 29
  | 29 => .make .r3 (.pair .r3 .r1) 6
  | _ => .halt

private def state (heap : NaturalHeap) (a b c d : ℕ)
    (stack : List (Frame ℕ 31)) (source : Bits) (pc : Fin 31) : NaturalState 31 :=
  ⟨heap,heap.length,⟨a,b,c,d⟩,stack,pc,source⟩

private def returned (heap : NaturalHeap) (root : ℕ) (caller : Frame ℕ 31)
    (stack : List (Frame ℕ 31)) (source : Bits) : NaturalState 31 :=
  ⟨heap,heap.length,caller.saved.set caller.destination root,stack,caller.continuation,source⟩

private theorem join {s u v : NaturalState 31} {t k : ℕ} {events more : List Event}
    (first : NaturalRun program t s events u) (second : NaturalRun program k u more v) :
    NaturalRun program (t+k) s (events++more) v := by
  induction first with
  | done s => simpa using second
  | step head _ ih =>
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,List.append_assoc] using NaturalRun.step head (ih second)

private theorem entry_extend {heap : NaturalHeap} {root : ℕ} {entry : Option Bits}
    (rep : Entry heap root entry) (extra : NaturalHeap) : Entry (heap++extra) root entry := by
  cases rep with
  | empty hm => exact .empty (lookup_extend hm extra)
  | word hp hw => exact .word (lookup_extend hp extra) (boolList_extend hw extra)

private theorem trie_extend {heap : NaturalHeap} {root : ℕ} {tree : Tree}
    (rep : Trie heap root tree) (extra : NaturalHeap) : Trie (heap++extra) root tree := by
  induction rep with
  | empty hm => exact .empty (lookup_extend hm extra)
  | node node child entry _ _ left right =>
    exact .node (lookup_extend node extra) (lookup_extend child extra) (entry_extend entry extra) left right

private theorem newest (heap : NaturalHeap) (cell : Cell ℕ) :
    (heap++[cell])[heap.length]? = some cell := by
  rw [List.getElem?_append_right le_rfl]
  simp

private theorem materialize {heap : NaturalHeap} {root : ℕ} {tree : Tree}
    (rep : Trie heap root tree) (a c d : ℕ) (stack : List (Frame ℕ 31)) (source : Bits) :
    ∃ steps extra root' scratch, steps ≤ 3 ∧ extra.length ≤ 2 ∧
      NaturalRun program steps (state heap a root c d stack source 0) []
        (state (heap++extra) a root' c scratch stack source 3) ∧
      Trie (heap++extra) root' tree.materialize := by
  cases rep with
  | empty missing =>
    let pair : Cell ℕ := .pair root root
    let node : Cell ℕ := .pair root heap.length
    have t0 : tickNatural program (state heap a root c d stack source 0) =
        some ⟨state heap a root c d stack source 1,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,tagBranch,missing]
    have t1 : tickNatural program (state heap a root c d stack source 1) =
        some ⟨state (heap++[pair]) a root c heap.length stack source 2,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,Registers.set,Recipe.cell,allocateNatural,pair]
    have t2 : tickNatural program (state (heap++[pair]) a root c heap.length stack source 2) =
        some ⟨state (heap++[pair,node]) a (heap.length+1) c heap.length stack source 3,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,Registers.set,Recipe.cell,allocateNatural,node,List.append_assoc]
    have children : (heap++[pair,node])[heap.length]? = some pair := by
      rw [List.getElem?_append_right le_rfl]
      simp
    have rootNew : (heap++[pair,node])[heap.length+1]? = some node := by
      rw [List.getElem?_append_right (Nat.le_succ heap.length)]
      simp
    have old := lookup_extend missing [pair,node]
    exact ⟨3,[pair,node],heap.length+1,heap.length,by decide,by simp,
      .step t0 (.step t1 (.step t2 (.done _))),.node rootNew children (.empty old) (.empty old) (.empty old)⟩
  | node found children entry left right =>
    have t0 : tickNatural program (state heap a root c d stack source 0) =
        some ⟨state heap a root c d stack source 3,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,tagBranch,found]
    exact ⟨1,[],root,d,by decide,by decide,
      by simpa using NaturalRun.step t0 (.done _),
      by simpa only [List.append_nil,Tree.materialize_node] using Trie.node found children entry left right⟩

private theorem append_root {heap : NaturalHeap} {newEntry children left right : ℕ}
    {word : Bits} {zero one : Tree}
    (entry : Entry heap newEntry (some word)) (kids : heap[children]? = some (.pair left right))
    (lo : Trie heap left zero) (hi : Trie heap right one) :
    Trie (heap++[.pair newEntry children]) heap.length (.node (some word) zero one) :=
  .node (newest ..) (lookup_extend kids _) (entry_extend entry _) (trie_extend lo _) (trie_extend hi _)

private theorem finish_leaf {heap : NaturalHeap} {a b entry children c d : ℕ}
    (key : heap[a]?=some .nil) (node : heap[b]?=some (.pair entry children))
    (caller : Frame ℕ 31) (stack : List (Frame ℕ 31)) (source : Bits) :
    NaturalRun program 4 (state heap a b c d (caller::stack) source 3) []
      (returned (heap++[.pair c children]) heap.length caller stack source) := by
  have t3 : tickNatural program (state heap a b c d (caller::stack) source 3) =
      some ⟨state heap a b c d (caller::stack) source 4,[],0⟩ := by
    simp [tickNatural,program,state,Registers.get,tagBranch,key]
  have t4 : tickNatural program (state heap a b c d (caller::stack) source 4) =
      some ⟨state heap a b c children (caller::stack) source 5,[],0⟩ := by
    simp [tickNatural,program,state,Registers.get,Registers.set,node]
  have t5 : tickNatural program (state heap a b c children (caller::stack) source 5) =
      some ⟨state (heap++[.pair c children]) a b c heap.length (caller::stack) source 6,[],0⟩ := by
    simp [tickNatural,program,state,Registers.get,Registers.set,Recipe.cell,allocateNatural]
  have t6 : tickNatural program (state (heap++[.pair c children]) a b c heap.length (caller::stack) source 6) =
      some ⟨returned (heap++[.pair c children]) heap.length caller stack source,[],0⟩ := by
    simp [tickNatural,program,state,returned,Registers.get]
  exact .step t3 (.step t4 (.step t5 (.step t6 (.done _))))

private def resume (bit : Bool) : Fin 31 := if bit then 25 else 19

private def save (bit : Bool) (tail child newEntry parent : ℕ) : Frame ℕ 31 :=
  ⟨resume bit,.r0,⟨tail,child,newEntry,parent⟩⟩

private theorem descend {heap : NaturalHeap} {a b c d entry children left right flag tail : ℕ}
    {bit : Bool} (key : heap[a]? = some (.pair flag tail)) (digit : heap[flag]? = some (.flag bit))
    (node : heap[b]? = some (.pair entry children)) (kids : heap[children]? = some (.pair left right))
    (stack : List (Frame ℕ 31)) (source : Bits) :
    let child := if bit then right else left
    NaturalRun program 8 (state heap a b c d stack source 3) []
      (state heap tail child c b (save bit tail child c b::stack) source 0) := by
  let child := if bit then right else left
  let b0 : Fin 31 := if bit then 14 else 9
  let b1 : Fin 31 := if bit then 15 else 10
  let b2 : Fin 31 := if bit then 16 else 11
  let b3 : Fin 31 := if bit then 17 else 12
  let b4 : Fin 31 := if bit then 18 else 13
  have t3 : tickNatural program (state heap a b c d stack source 3) =
      some ⟨state heap a b c d stack source 7,[],0⟩ := by
    simp [tickNatural,program,state,Registers.get,tagBranch,key]
  have t7 : tickNatural program (state heap a b c d stack source 7) =
      some ⟨state heap a b c flag stack source 8,[],0⟩ := by
    simp [tickNatural,program,state,Registers.get,Registers.set,key]
  have t8 : tickNatural program (state heap a b c flag stack source 8) =
      some ⟨state heap a b c flag stack source b0,[],0⟩ := by
    cases bit <;> simp [tickNatural,program,state,Registers.get,tagBranch,digit,b0]
  have t0 : tickNatural program (state heap a b c flag stack source b0) =
      some ⟨state heap a b c b stack source b1,[],0⟩ := by
    cases bit <;> simp [tickNatural,program,state,Registers.get,Registers.set,b0,b1]
  have t1 : tickNatural program (state heap a b c b stack source b1) =
      some ⟨state heap a children c b stack source b2,[],0⟩ := by
    cases bit <;> simp [tickNatural,program,state,Registers.get,Registers.set,node,b1,b2]
  have t2 : tickNatural program (state heap a children c b stack source b2) =
      some ⟨state heap a child c b stack source b3,[],0⟩ := by
    cases bit <;> simp [tickNatural,program,state,Registers.get,Registers.set,kids,b2,b3,child]
  have t3' : tickNatural program (state heap a child c b stack source b3) =
      some ⟨state heap tail child c b stack source b4,[],0⟩ := by
    cases bit <;> simp [tickNatural,program,state,Registers.get,Registers.set,key,b3,b4]
  have t4 : tickNatural program (state heap tail child c b stack source b4) =
      some ⟨state heap tail child c b (save bit tail child c b::stack) source 0,[],0⟩ := by
    cases bit <;> simp [tickNatural,program,state,save,resume,b4]
  exact .step t3 (.step t7 (.step t8 (.step t0 (.step t1 (.step t2 (.step t3' (.step t4 (.done _))))))))

private def replaceChild (bit : Bool) (left right updated : ℕ) : Cell ℕ :=
  if bit then .pair left updated else .pair updated right

private def rebuiltCells (heap : NaturalHeap) (bit : Bool) (entry left right updated : ℕ) : NaturalHeap :=
  [replaceChild bit left right updated,.pair entry heap.length]

private theorem ascend {heap : NaturalHeap} {parent c child updated entry children left right : ℕ}
    (bit : Bool) (node : heap[parent]? = some (.pair entry children))
    (kids : heap[children]? = some (.pair left right))
    (caller : Frame ℕ 31) (stack : List (Frame ℕ 31)) (source : Bits) :
    NaturalRun program 6 (state heap updated child c parent (caller::stack) source (resume bit)) []
      (returned (heap++rebuiltCells heap bit entry left right updated) (heap.length+1) caller stack source) := by
  let sibling := if bit then left else right
  let pair := replaceChild bit left right updated
  let p1 : Fin 31 := if bit then 26 else 20
  let p2 : Fin 31 := if bit then 27 else 21
  let p3 : Fin 31 := if bit then 28 else 22
  let p4 : Fin 31 := if bit then 29 else 23
  have t0 : tickNatural program (state heap updated child c parent (caller::stack) source (resume bit)) =
      some ⟨state heap updated children c parent (caller::stack) source p1,[],0⟩ := by
    cases bit <;> simp [tickNatural,program,state,Registers.get,Registers.set,node,resume,p1]
  have t1 : tickNatural program (state heap updated children c parent (caller::stack) source p1) =
      some ⟨state heap updated sibling c parent (caller::stack) source p2,[],0⟩ := by
    cases bit <;> simp [tickNatural,program,state,Registers.get,Registers.set,kids,p1,p2,sibling]
  have t2 : tickNatural program (state heap updated sibling c parent (caller::stack) source p2) =
      some ⟨state (heap++[pair]) updated heap.length c parent (caller::stack) source p3,[],0⟩ := by
    cases bit <;> simp [tickNatural,program,state,Registers.get,Registers.set,Recipe.cell,allocateNatural,
      p2,p3,pair,sibling,replaceChild]
  have old := lookup_extend node [pair]
  have t3 : tickNatural program (state (heap++[pair]) updated heap.length c parent (caller::stack) source p3) =
      some ⟨state (heap++[pair]) updated heap.length c entry (caller::stack) source p4,[],0⟩ := by
    cases bit <;> simp [tickNatural,program,state,Registers.get,Registers.set,old,p3,p4]
  have t4 : tickNatural program (state (heap++[pair]) updated heap.length c entry (caller::stack) source p4) =
      some ⟨state (heap++rebuiltCells heap bit entry left right updated) updated heap.length c (heap.length+1)
        (caller::stack) source 6,[],0⟩ := by
    cases bit <;> simp [tickNatural,program,state,Registers.get,Registers.set,Recipe.cell,allocateNatural,
      p4,pair,rebuiltCells,replaceChild,List.append_assoc]
  have t6 : tickNatural program (state (heap++rebuiltCells heap bit entry left right updated) updated heap.length
        c (heap.length+1) (caller::stack) source 6) =
      some ⟨returned (heap++rebuiltCells heap bit entry left right updated) (heap.length+1) caller stack source,[],0⟩ := by
    simp [tickNatural,program,state,returned,Registers.get]
  exact .step t0 (.step t1 (.step t2 (.step t3 (.step t4 (.step t6 (.done _))))))

private theorem materialized_shape (tree : Tree) :
    ∃ entry zero one, tree.materialize = BinaryPayloadTrie.Tree.node entry zero one := by
  cases tree with
  | empty => exact ⟨none,.empty,.empty,Tree.materialize_empty⟩
  | node entry zero one => exact ⟨entry,zero,one,Tree.materialize_node ..⟩

private theorem unpack_node {heap : NaturalHeap} {root : ℕ} {payload : Option Bits} {zero one : Tree}
    (rep : Trie heap root (.node payload zero one)) :
    ∃ entry children left right, heap[root]? = some (.pair entry children) ∧
      heap[children]? = some (.pair left right) ∧ Entry heap entry payload ∧
      Trie heap left zero ∧ Trie heap right one := by
  cases rep with
  | node node kids entry lo hi => exact ⟨_,_,_,_,node,kids,entry,lo,hi⟩

private theorem append_branch {heap : NaturalHeap} {entry left right updated : ℕ}
    {payload : Option Bits} {zero one : Tree} {path word : Bits} (bit : Bool)
    (stored : Entry heap entry payload) (lo : Trie heap left zero) (hi : Trie heap right one)
    (newChild : Trie heap updated ((if bit then one else zero).insert path word)) :
    Trie (heap++rebuiltCells heap bit entry left right updated) (heap.length+1)
      ((BinaryPayloadTrie.Tree.node payload zero one).insert (bit::path) word) := by
  let extra := rebuiltCells heap bit entry left right updated
  have childCell : (heap++extra)[heap.length]? = some (replaceChild bit left right updated) := by
    rw [List.getElem?_append_right le_rfl]
    simp [extra,rebuiltCells]
  have rootCell : (heap++extra)[heap.length+1]? = some (.pair entry heap.length) := by
    rw [List.getElem?_append_right (Nat.le_succ heap.length)]
    simp [extra,rebuiltCells]
  cases bit with
  | false =>
    exact .node rootCell childCell (entry_extend stored extra)
      (trie_extend newChild extra) (trie_extend hi extra)
  | true =>
    exact .node rootCell childCell (entry_extend stored extra)
      (trie_extend lo extra) (trie_extend newChild extra)

private theorem write_core {heap : NaturalHeap} {a b c d : ℕ} {key word : Bits} {tree : Tree}
    (path : BoolList heap a key) (before : Trie heap b tree) (payload : Entry heap c (some word))
    (caller : Frame ℕ 31) (stack : List (Frame ℕ 31)) (source : Bits) :
    ∃ t extra root, t ≤ 17*key.length+7 ∧ extra.length ≤ 4*key.length+3 ∧
      NaturalRun program t (state heap a b c d (caller::stack) source 0) []
        (returned (heap++extra) root caller stack source) ∧
      Trie (heap++extra) root (tree.insert key word) := by
  induction key generalizing heap a b c d tree caller stack
  all_goals
    obtain ⟨prep,initialCells,now,scratch,prepBudget,extraBudget,initial,normal⟩ :=
      materialize before a c d (caller::stack) source
    obtain ⟨entry,zero,one,shape⟩ := materialized_shape tree
    obtain ⟨ep,kids,l,r,nodeCell,childCell,stored,lo,hi⟩ := unpack_node (shape ▸ normal)
    have key := boolList_extend path initialCells
    have newEntry := entry_extend payload initialCells
  case nil =>
    cases key with
    | nil keyCell =>
      let extra := initialCells++[Cell.pair c kids]
      let root := (heap++initialCells).length
      have executed := join initial (finish_leaf (d := scratch) keyCell nodeCell caller stack source)
      refine ⟨prep+4,extra,root,?_,?_,?_,?_⟩
      · simp only [List.length_nil,Nat.mul_zero,Nat.zero_add]
        omega
      · simp only [extra,List.length_append,List.length_singleton,List.length_nil,Nat.mul_zero,Nat.zero_add]
        omega
      · simpa only [extra,root,List.append_assoc,List.nil_append] using executed
      · rw [← Tree.insert_materialize,shape,Tree.insert_here]
        simpa only [extra,root,List.append_assoc] using append_root newEntry childCell lo hi
  case cons bit rest ih =>
    cases key with
    | @cons _ flag tail _ _ first digit suffix =>
      let child := if bit then r else l
      let subtree := if bit then one else zero
      have childRep : Trie (heap++initialCells) child subtree := by
        cases bit
        · exact lo
        · exact hi
      let frame := save bit tail child c now
      obtain ⟨steps,added,updated,stepLimit,addLimit,recursed,built⟩ :=
        ih suffix childRep newEntry frame (caller::stack)
      let history := (heap++initialCells)++added
      let fresh := rebuiltCells history bit ep l r updated
      let extra := initialCells++added++fresh
      have edgeToChild := descend (c := c) (d := scratch) first digit nodeCell childCell (caller::stack) source
      have returnedChild : NaturalRun program steps
          (state (heap++initialCells) tail child c now (frame::caller::stack) source 0) []
          (state history updated child c now (caller::stack) source (resume bit)) := recursed
      have rebuilt := ascend (c := c) (child := child) (updated := updated) bit
        (lookup_extend nodeCell added) (lookup_extend childCell added) caller stack source
      have executed := join (join initial edgeToChild) (join returnedChild rebuilt)
      have represented := append_branch (path := rest) (word := word) bit (entry_extend stored added)
        (trie_extend lo added) (trie_extend hi added) built
      refine ⟨prep+8+steps+6,extra,history.length+1,?_,?_,?_,?_⟩
      · simp only [List.length_cons] at *
        omega
      · simp only [extra,fresh,rebuiltCells,List.length_append,List.length_cons,List.length_nil]
        omega
      · simpa only [extra,history,fresh,List.append_assoc,Nat.add_assoc,List.nil_append] using executed
      · rw [← Tree.insert_materialize,shape]
        simpa only [extra,history,fresh,List.append_assoc] using represented

/-- Actual caller return, with the exact new tree and an unchanged old heap prefix. -/
theorem write_high {key word : Bits} {tree : Tree} (initial : NaturalState 31)
    (pc0 : initial.pc = 0) (dense : initial.next = initial.heap.length)
    (caller : Frame ℕ 31) (stack : List (Frame ℕ 31)) (entered : initial.stack = caller::stack)
    (path : BoolList initial.heap initial.registers.a key)
    (before : Trie initial.heap initial.registers.b tree)
    (payload : Entry initial.heap initial.registers.c (some word)) :
    ∃ t extra root out, t ≤ 17*key.length+7 ∧ extra.length ≤ 4*key.length+3 ∧
      NaturalRun program t initial [] out ∧
      out.heap = initial.heap++extra ∧ out.next = out.heap.length ∧
      out.registers = caller.saved.set caller.destination root ∧ out.stack = stack ∧
      out.pc = caller.continuation ∧ out.source = initial.source ∧
      Trie out.heap root (tree.insert key word) ∧ Trie out.heap initial.registers.b tree := by
  rcases initial with ⟨heap,next,⟨a,b,c,d⟩,frames,pc,source⟩
  change pc = 0 at pc0
  change next = heap.length at dense
  change frames = caller::stack at entered
  subst pc next frames
  obtain ⟨t,extra,root,steps,allocation,executed,rep⟩ := write_core path before payload caller stack source
  exact ⟨t,extra,root,returned (heap++extra) root caller stack source,steps,allocation,executed,
    rfl,rfl,rfl,rfl,rfl,rfl,rep,trie_extend before extra⟩

private theorem step_extends {C : ℕ} {p : Program C} {s : BitState C} {r : Result Bits C}
    (step : tick p s = some r) : ∃ extra : Heap, r.state.heap = s.heap++extra := by
  cases op : p s.pc
  case make dst recipe pc =>
    simp only [tick,op,Option.some.injEq] at step
    subst r
    exact ⟨[recipe.cell s.registers],appendCell_value ..⟩
  case request dst pc =>
    simp only [tick,op,Option.some.injEq] at step
    subst r
    exact ⟨[.flag (s.source.headD false)],appendCell_value ..⟩
  all_goals
    simp only [tick,op] at step
    first
    | cases step <;> exact ⟨[],(List.append_nil _).symm⟩
    | split at step <;> (cases step; try exact ⟨[],(List.append_nil _).symm⟩)

private theorem run_extends {C t charge : ℕ} {p : Program C} {s u : BitState C} {events : List Event}
    (trace : Run p t charge s events u) : ∃ extra : Heap, u.heap = s.heap++extra := by
  induction trace with
  | done => exact ⟨[],(List.append_nil _).symm⟩
  | step step _ ih =>
    obtain ⟨first,one⟩ := step_extends step
    obtain ⟨rest,more⟩ := ih
    exact ⟨first++rest,by simp [more,one,List.append_assoc]⟩

theorem write_bit {H B : ℕ} {key word : Bits} {tree : Tree} (initial : BitState 31)
    (bounded : initial.Bounded H B) (pc0 : initial.pc = 0)
    (dense : (eraseState initial).next = (eraseState initial).heap.length)
    (caller : Frame ℕ 31) (stack : List (Frame ℕ 31))
    (entered : (eraseState initial).stack = caller::stack)
    (path : BoolList (eraseState initial).heap (eraseState initial).registers.a key)
    (before : Trie (eraseState initial).heap (eraseState initial).registers.b tree)
    (payload : Entry (eraseState initial).heap (eraseState initial).registers.c (some word)) :
    ∃ t charge extra root out, t ≤ 17*key.length+7 ∧ extra.length ≤ 4*key.length+3 ∧
      Run program t charge initial [] out ∧ charge ≤ runBound 31 H B t ∧
      (∃ physical : Heap, out.heap = initial.heap++physical ∧ eraseHeap physical = extra) ∧
      (eraseState out).heap = (eraseState initial).heap++extra ∧
      (eraseState out).next = (eraseState out).heap.length ∧
      (eraseState out).registers = caller.saved.set caller.destination root ∧ (eraseState out).stack = stack ∧
      out.pc = caller.continuation ∧ out.source = initial.source ∧
      Trie (eraseState out).heap root (tree.insert key word) ∧
      Trie (eraseState out).heap (eraseState initial).registers.b tree := by
  obtain ⟨t,extra,root,final,steps,allocation,high,heap,next,regs,frames,pc,source,rep,previous⟩ :=
    write_high (eraseState initial) pc0 dense caller stack entered path before payload
  obtain ⟨charge,out,actual,observe,_,paid,returnedSource⟩ := polynomial_simulation bounded high
  have newHeap : (eraseState out).heap = (eraseState initial).heap++extra := by rw [observe,heap]
  obtain ⟨physical,physicalHeap⟩ := run_extends actual
  have erasedPhysical : eraseHeap physical = extra := by
    change eraseHeap out.heap = eraseHeap initial.heap++extra at newHeap
    rw [physicalHeap,eraseHeap_append] at newHeap
    exact List.append_cancel_left newHeap
  refine ⟨t,charge,extra,root,out,steps,allocation,actual,paid,⟨physical,physicalHeap,erasedPhysical⟩,
    newHeap,?_,?_,?_,?_,returnedSource.trans source,?_,?_⟩
  · rw [observe]; exact next
  · rw [observe]; exact regs
  · rw [observe]; exact frames
  · exact (congrArg State.pc observe).trans pc
  · rw [observe]; exact rep
  · rw [observe]; exact previous

end DirectedFlowCutGap.PayloadTrieWriteProgram
