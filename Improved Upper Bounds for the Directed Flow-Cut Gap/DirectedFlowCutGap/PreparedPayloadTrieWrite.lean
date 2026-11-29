import DirectedFlowCutGap.PayloadTrieWriteProgram
import DirectedFlowCutGap.PreparedPayloadTrie

/-! An addressed write entry with a paid reservation check, heap
construction, address normalization and a physically saved caller frame. -/
namespace DirectedFlowCutGap.PreparedPayloadTrieWrite

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadTrie (Store)
open PayloadTrieReadProgram (Entry Trie)
open PackedBooleanConstructor (heapBound_mono)
open PackedWordPairTable (Prepared StateBound)

def inputSize (tree : BinaryPayloadTrie.Tree) (address payload : Bits) : ℕ :=
  PreparedPayloadTrie.cells tree+2*address.length+2*payload.length+6

private def pack (s : Store) (address payload source : Bits) : BitState 31 × ℕ :=
  let trie := PreparedPayloadTrie.trieInto s.tree PackedWordPairTable.empty
  let key := trim address
  let path := PackedWordPairTable.word key.1 trie
  let data := PackedWordPairTable.word payload path
  let entry := PackedWordPairTable.allocate (.pair data.root data.root) data
  let regs : Registers Bits := ⟨path.root,trie.root,entry.root,[]⟩
  let saved := copyRegisters regs
  (⟨entry.heap,entry.next,regs,[⟨30,.r3,saved.1⟩],0,source⟩,
    entry.operations+key.2+saved.2+20)

private theorem trie_extend {h k : Heap} (ext : PackedWordPairTable.Extends h k) {root : ℕ}
    {tree : BinaryPayloadTrie.Tree} (before : Trie (eraseHeap h) root tree) :
    Trie (eraseHeap k) root tree := by
  induction before with
  | empty missing => exact .empty (ext.lookup missing)
  | node node kids saved _ _ lo hi =>
    apply Trie.node (ext.lookup node) (ext.lookup kids) ?_ lo hi
    cases saved with
    | empty missing => exact .empty (ext.lookup missing)
    | word pair word => exact .word (ext.lookup pair) (ext.word word)

private theorem pack_spec (s : Store) (address payload source : Bits) :
    let n := inputSize s.tree address payload
    let p := pack s address payload source
    p.1.Bounded n n ∧ (eraseState p.1).next = (eraseState p.1).heap.length ∧ p.1.source = source ∧
    (eraseState p.1).stack = [⟨30,.r3,(eraseState p.1).registers⟩] ∧
    BoolList (eraseState p.1).heap (eraseState p.1).registers.a (trim address).1 ∧
    Trie (eraseState p.1).heap (eraseState p.1).registers.b s.tree ∧
    Entry (eraseState p.1).heap (eraseState p.1).registers.c (some payload) ∧
    p.2 ≤ 128*n^3 := by
  let trie := PreparedPayloadTrie.trieInto s.tree PackedWordPairTable.empty
  let key := trim address
  let path := PackedWordPairTable.word key.1 trie
  let data := PackedWordPairTable.word payload path
  let cell : Cell Bits := .pair data.root data.root
  let entry := PackedWordPairTable.allocate cell data
  let regs : Registers Bits := ⟨path.root,trie.root,entry.root,[]⟩
  let n := inputSize s.tree address payload
  have packed := PreparedPayloadTrie.trie_spec s.tree PackedWordPairTable.empty_bound
  have keyInfo := PackedWordPairTable.word_spec key.1 packed.bound
  have wordInfo := PackedWordPairTable.word_spec payload keyInfo.bound
  have cellFits : cell.Bounded data.heap.length := ⟨wordInfo.bound.root_width,wordInfo.bound.root_width⟩
  have bounded : StateBound entry := PackedWordPairTable.allocate_bound wordInfo.bound cellFits
  have stored := PackedWordPairTable.allocate_extends cell data
  have fromPath := wordInfo.extension.trans stored
  have fromTrie := keyInfo.extension.trans fromPath
  have trieCells : trie.heap.length = PreparedPayloadTrie.cells s.tree := by
    change (PreparedPayloadTrie.trieInto s.tree PackedWordPairTable.empty).heap.length = _
    simpa [PackedWordPairTable.empty] using packed.length
  have layout : entry.heap.length+2 ≤ n := by
    change (PackedWordPairTable.allocate cell data).heap.length+2 ≤ _
    rw [PackedWordPairTable.allocate_length,wordInfo.length,keyInfo.length,trieCells]
    dsimp [n,inputSize,key]
    have width := (trim_spec address).2.2.1
    omega
  have heapWidth : entry.heap.length ≤ n := by omega
  have regsFit : regs.All (fun a => a.length ≤ n) :=
    ⟨keyInfo.bound.root_width.trans (fromPath.length_le.trans heapWidth),
     packed.bound.root_width.trans (fromTrie.length_le.trans heapWidth),
     bounded.root_width.trans heapWidth,by simp [regs]⟩
  refine ⟨?_,?_,rfl,?_,?_,?_,?_,?_⟩
  · have records : (pack s address payload source).1.records ≤ n := by
      change entry.heap.length+1+1 ≤ n
      simpa only [Nat.add_assoc] using layout
    refine ⟨records,bounded.next_width.trans heapWidth,
      heapBound_mono bounded.heap_bound heapWidth,regsFit,?_⟩
    intro f member
    change f ∈ [⟨30,.r3,(copyRegisters regs).1⟩] at member
    rw [copyRegisters_value] at member
    obtain rfl := List.mem_singleton.mp member
    exact regsFit
  · change value entry.next = (eraseHeap entry.heap).length
    rw [eraseHeap,List.length_map]
    exact bounded.next_value
  · simp [pack,eraseState,State.map,Frame.map,copyRegisters_value]
  · exact fromPath.word keyInfo.representation
  · exact trie_extend fromTrie packed.representation
  · exact .word (PackedWordPairTable.allocate_lookup wordInfo.bound cell) (stored.word wordInfo.representation)
  · change entry.operations+key.2+(copyRegisters regs).2+20 ≤ 128*n^3
    have keyCost := (trim_spec address).2.2.2
    have registerCost := copyRegisters_bound regsFit
    have heapCost : entry.operations ≤ 64*n^3 := bounded.charge.trans
      (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left heapWidth 3))
    have two : 2 ≤ n := by dsimp [n,inputSize]; omega
    have cube : n ≤ n^3 := by
      calc
        n = n*1^2 := by simp
        _ ≤ n*n^2 := Nat.mul_le_mul_left n (Nat.pow_le_pow_left (by omega) 2)
        _ = _ := by ring
    have addressWidth : address.length ≤ n := by dsimp [n,inputSize]; omega
    change key.2 = 8*address.length+1 at keyCost
    omega

def check (s : Store) (address payload source : Bits) : Option (BitState 31) × ℕ :=
  let test := BinaryArithmetic.compare address s.next
  if test.less then
    let p := pack s address payload source
    (some p.1,test.steps+p.2+3)
  else (none,test.steps+3)

def checkBudget (s : Store) (address payload : Bits) : ℕ :=
  16*(max address.length s.next.length+1)+128*(inputSize s.tree address payload)^3+3

theorem rejected (s : Store) (address payload source : Bits) (outside : value s.next ≤ value address) :
    (check s address payload source).1 = none ∧
      (check s address payload source).2 ≤ 16*(max address.length s.next.length+1)+3 := by
  have test := compare_spec address s.next
  rw [check,ite_eq_right (test.1.not.mpr (not_lt_of_ge outside))]
  exact ⟨rfl,Nat.add_le_add_right test.2.2 3⟩

theorem write (s : Store) (address payload source : Bits) (inside : value address < value s.next) :
    let n := inputSize s.tree address payload
    ∃ t charge input out root physical,
      (check s address payload source).1 = some input ∧
      t ≤ 17*address.length+7 ∧ physical.length ≤ 4*address.length+3 ∧
      Run PayloadTrieWriteProgram.program t charge input [] out ∧ out.heap = input.heap++physical ∧
      out.source = source ∧ out.stack = [] ∧ out.pc = 30 ∧
      (attempt PayloadTrieWriteProgram.program out).result = none ∧
      (eraseState out).registers.d = root ∧
      Trie (eraseState out).heap (eraseState input).registers.b s.tree ∧
      Trie (eraseState out).heap root (s.tree.insert (trim address).1 payload) ∧
      (BinaryPayloadTrie.write s address payload).1 = some ⟨s.next,s.tree.insert (trim address).1 payload⟩ ∧
      (check s address payload source).2+charge+(attempt PayloadTrieWriteProgram.program out).operations ≤
        checkBudget s address payload+completeBound 31 n n t := by
  let p := pack s address payload source
  let n := inputSize s.tree address payload
  let caller : Frame ℕ 31 := ⟨30,.r3,(eraseState p.1).registers⟩
  obtain ⟨bounded,dense,initialTape,calls,key,trie,word,prepPaid⟩ := pack_spec s address payload source
  obtain ⟨t,charge,extra,root,out,steps,allocation,executed,_,⟨physical,unchanged,length⟩,
      _,_,registers,returnedStack,pc,tape,after,before⟩ :=
    PayloadTrieWriteProgram.write_bit p.1 bounded rfl dense caller [] calls key trie word
  have width := (trim_spec address).2.2.1
  have bitCount : physical.length = extra.length := by
    simpa [eraseHeap] using congrArg List.length length
  have exit : out.pc = 30 := pc
  have stop : (attempt PayloadTrieWriteProgram.program out).result = none := by
    rw [attempt_result,tick,exit]
    rfl
  have test := compare_spec address s.next
  have accepted : (check s address payload source).1 = some p.1 := by
    simp [check,test.1.mpr inside,p]
  have unstacked : out.stack = [] := by simpa [eraseState,State.map] using returnedStack
  have resultRoot : (eraseState out).registers.d = root := by
    rw [registers]
    rfl
  have introPaid : (check s address payload source).2 ≤ checkBudget s address payload := by
    rw [check,ite_eq_left (test.1.mpr inside)]
    exact Nat.add_le_add_right (Nat.add_le_add test.2.2 prepPaid) 3
  have represented : (BinaryPayloadTrie.write s address payload).1 =
      some ⟨s.next,s.tree.insert (trim address).1 payload⟩ := by
    rw [BinaryPayloadTrie.write_value,ite_eq_left inside]
  refine ⟨t,charge,p.1,out,root,physical,accepted,by omega,by omega,executed,unchanged,
    tape.trans initialTape,unstacked,exit,stop,resultRoot,before,after,represented,?_⟩
  rw [Nat.add_assoc]
  exact Nat.add_le_add introPaid (terminal_accounting executed bounded stop).2

end DirectedFlowCutGap.PreparedPayloadTrieWrite
