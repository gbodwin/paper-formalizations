import DirectedFlowCutGap.BinaryPayloadTrie
import DirectedFlowCutGap.PackedBooleanConstructor

/-! Read a represented trie with one fixed instruction table. A successful
search returns the root of the stored option, including an explicit absent
result. The bit interpreter pays for each actual address and field read. -/
namespace DirectedFlowCutGap.PayloadTrieReadProgram

open BinaryArithmetic BinaryPayloadTrie
open ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead

inductive Entry (heap : NaturalHeap) : ℕ → Option Bits → Prop
  | empty {root : ℕ} : heap[root]? = some .nil → Entry heap root none
  | word {root value marker : ℕ} {word : Bits} :
    heap[root]? = some (.pair value marker) → BoolList heap value word → Entry heap root (some word)

inductive Trie (heap : NaturalHeap) : ℕ → Tree → Prop
  | empty {root : ℕ} : heap[root]? = some .nil → Trie heap root .empty
  | node {root entry children left right : ℕ} {payload : Option Bits} {zero one : Tree} :
    heap[root]? = some (.pair entry children) → heap[children]? = some (.pair left right) →
    Entry heap entry payload → Trie heap left zero → Trie heap right one →
    Trie heap root (.node payload zero one)

def program : Program 12 := fun pc => match pc.val with
  | 0 => .branch .r1 10 11 11 1
  | 1 => .branch .r0 9 11 11 2
  | 2 => .field .r2 .r0 false 3
  | 3 => .branch .r2 11 4 5 11
  | 4 => .field .r1 .r1 true 6
  | 5 => .field .r1 .r1 true 7
  | 6 => .field .r1 .r1 false 8
  | 7 => .field .r1 .r1 true 8
  | 8 => .field .r0 .r0 true 0
  | 9 => .field .r3 .r1 false 11
  | 10 => .move .r3 .r1 11
  | _ => .halt

private def state (heap : NaturalHeap) (next a b c d : ℕ)
    (stack : List (Frame ℕ 12)) (source : Bits) (pc : Fin 12) : NaturalState 12 :=
  ⟨heap,next,⟨a,b,c,d⟩,stack,pc,source⟩

def stepBudget (key : Bits) : ℕ := 7*key.length+3

private theorem absent {heap : NaturalHeap} {root : ℕ} (missing : heap[root]? = some .nil)
    (next a c d : ℕ) (stack : List (Frame ℕ 12)) (source : Bits) :
    NaturalRun program 2 (state heap next a root c d stack source 0) []
      (state heap next a root c root stack source 11) := by
  have branch : tickNatural program (state heap next a root c d stack source 0) =
      some ⟨state heap next a root c d stack source 10,[],0⟩ := by
    simp [tickNatural,program,state,Registers.get,tagBranch,missing]
  have take : tickNatural program (state heap next a root c d stack source 10) =
      some ⟨state heap next a root c root stack source 11,[],0⟩ := by
    simp [tickNatural,program,state,Registers.get,Registers.set]
  exact .step branch (.step take (.done _))

private theorem loop {heap : NaturalHeap} {a b : ℕ} {key : Bits} {tree : Tree}
    (storedKey : BoolList heap a key) (storedTrie : Trie heap b tree)
    (next c d : ℕ) (stack : List (Frame ℕ 12)) (source : Bits) :
    ∃ t a' b' c' d', t ≤ stepBudget key ∧
      NaturalRun program t (state heap next a b c d stack source 0) []
        (state heap next a' b' c' d' stack source 11) ∧
      Entry heap d' (tree.lookup key) := by
  induction key generalizing a b c d tree with
  | nil =>
    cases storedTrie with
    | empty missing =>
      exact ⟨2,a,b,c,b,by decide,absent missing next a c d stack source,
        by simpa using Entry.empty missing⟩
    | @node root entry children left right payload zero one node kids saved lo hi =>
      cases storedKey with
      | nil keyEnd =>
        have t0 : tickNatural program (state heap next a b c d stack source 0) =
            some ⟨state heap next a b c d stack source 1,[],0⟩ := by
          simp [tickNatural,program,state,Registers.get,tagBranch,node]
        have t1 : tickNatural program (state heap next a b c d stack source 1) =
            some ⟨state heap next a b c d stack source 9,[],0⟩ := by
          simp [tickNatural,program,state,Registers.get,tagBranch,keyEnd]
        have t9 : tickNatural program (state heap next a b c d stack source 9) =
            some ⟨state heap next a b c entry stack source 11,[],0⟩ := by
          simp [tickNatural,program,state,Registers.get,Registers.set,node]
        exact ⟨3,a,b,c,entry,by decide,.step t0 (.step t1 (.step t9 (.done _))),by simpa using saved⟩
  | cons bit key ih =>
    cases storedTrie with
    | empty missing =>
      exact ⟨2,a,b,c,b,by simp [stepBudget],absent missing next a c d stack source,
        by simpa using Entry.empty missing⟩
    | @node root entry children left right payload zero one node kids saved lo hi =>
      cases storedKey with
      | @cons keyRoot flag tail _ _ pair digit rest =>
        let child := if bit then right else left
        let subtree := if bit then one else zero
        let nodeLabel : Fin 12 := if bit then 5 else 4
        let childLabel : Fin 12 := if bit then 7 else 6
        have childStored : Trie heap child subtree := by
          cases bit <;> simpa [child,subtree] using ‹Trie heap _ _›
        obtain ⟨t,a',b',c',d',within,ran,result⟩ := ih rest childStored flag d
        have t0 : tickNatural program (state heap next a b c d stack source 0) =
            some ⟨state heap next a b c d stack source 1,[],0⟩ := by
          simp [tickNatural,program,state,Registers.get,tagBranch,node]
        have t1 : tickNatural program (state heap next a b c d stack source 1) =
            some ⟨state heap next a b c d stack source 2,[],0⟩ := by
          simp [tickNatural,program,state,Registers.get,tagBranch,pair]
        have t2 : tickNatural program (state heap next a b c d stack source 2) =
            some ⟨state heap next a b flag d stack source 3,[],0⟩ := by
          simp [tickNatural,program,state,Registers.get,Registers.set,pair]
        have t3 : tickNatural program (state heap next a b flag d stack source 3) =
            some ⟨state heap next a b flag d stack source nodeLabel,[],0⟩ := by
          cases bit <;> simp [tickNatural,program,state,Registers.get,tagBranch,digit,nodeLabel]
        have t4 : tickNatural program (state heap next a b flag d stack source nodeLabel) =
            some ⟨state heap next a children flag d stack source childLabel,[],0⟩ := by
          cases bit <;> simp [tickNatural,program,state,Registers.get,Registers.set,node,nodeLabel,childLabel]
        have t6 : tickNatural program (state heap next a children flag d stack source childLabel) =
            some ⟨state heap next a child flag d stack source 8,[],0⟩ := by
          cases bit <;> simp [tickNatural,program,state,Registers.get,Registers.set,kids,childLabel,child]
        have t8 : tickNatural program (state heap next a child flag d stack source 8) =
            some ⟨state heap next tail child flag d stack source 0,[],0⟩ := by
          simp [tickNatural,program,state,Registers.get,Registers.set,pair]
        refine ⟨t+7,a',b',c',d',?_,?_,by simpa [subtree] using result⟩
        · simp only [stepBudget,List.length_cons] at within ⊢
          omega
        · exact .step t0 (.step t1 (.step t2 (.step t3 (.step t4 (.step t6 (.step t8 ran))))))

theorem read_high {key : Bits} {tree : Tree} (initial : NaturalState 12) (pc0 : initial.pc = 0)
    (storedKey : BoolList initial.heap initial.registers.a key)
    (storedTrie : Trie initial.heap initial.registers.b tree) :
    ∃ t out, t ≤ stepBudget key ∧ NaturalRun program t initial [] out ∧
      out.heap = initial.heap ∧ out.next = initial.next ∧ out.stack = initial.stack ∧
      out.source = initial.source ∧ out.pc = 11 ∧
      Entry out.heap out.registers.d (tree.lookup key) := by
  rcases initial with ⟨heap,next,⟨a,b,c,d⟩,stack,pc,source⟩
  change pc = 0 at pc0
  subst pc
  obtain ⟨t,a',b',c',d',steps,ran,found⟩ := loop storedKey storedTrie next c d stack source
  exact ⟨t,state heap next a' b' c' d' stack source 11,steps,ran,rfl,rfl,rfl,rfl,rfl,found⟩

theorem read_bit {H B : ℕ} {key : Bits} {tree : Tree} (initial : BitState 12)
    (bounded : initial.Bounded H B) (pc0 : initial.pc = 0)
    (storedKey : BoolList (eraseState initial).heap (eraseState initial).registers.a key)
    (storedTrie : Trie (eraseState initial).heap (eraseState initial).registers.b tree) :
    ∃ t charge out, t ≤ stepBudget key ∧ Run program t charge initial [] out ∧
      (eraseState out).heap = (eraseState initial).heap ∧ out.source = initial.source ∧
      out.pc = 11 ∧ (attempt program out).result = none ∧
      Entry (eraseState out).heap (eraseState out).registers.d (tree.lookup key) ∧
      charge + (attempt program out).operations ≤ completeBound 12 H B t := by
  obtain ⟨t,highOut,steps,ran,heap,_,_,source,pc,found⟩ :=
    read_high (eraseState initial) pc0 storedKey storedTrie
  obtain ⟨charge,out,low,corresponds,_,_,sourceEq⟩ := polynomial_simulation bounded ran
  have exit : out.pc = 11 := (congrArg State.pc corresponds).trans pc
  have halted : (attempt program out).result = none := by
    rw [attempt_result]
    simp [tick,program,exit]
  refine ⟨t,charge,out,steps,low,?_,sourceEq.trans source,exit,halted,?_,
    (terminal_accounting low bounded halted).2⟩
  · rw [corresponds,heap]
  · rw [corresponds]
    exact found

end DirectedFlowCutGap.PayloadTrieReadProgram
