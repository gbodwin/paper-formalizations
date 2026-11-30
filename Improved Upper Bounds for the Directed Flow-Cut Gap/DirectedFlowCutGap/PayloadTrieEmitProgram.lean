import DirectedFlowCutGap.PreparedPayloadTrie
import DirectedFlowCutGap.HeapWordEmit
import DirectedFlowCutGap.ReferenceProgramLabels
import DirectedFlowCutGap.ReferenceProgramStack

/-! Join trie lookup and literal word emission in one finite program. An
absent entry and a stored empty word have distinct terminal labels. -/
namespace DirectedFlowCutGap.PayloadTrieEmitProgram

open BinaryArithmetic BinaryPayloadTrie
open ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PayloadTrieReadProgram (Entry Trie)

private def lookupLabel (pc : Fin 12) : Fin 19 := ⟨pc.val,by omega⟩
private def emitLabel (pc : Fin 5) : Fin 19 := ⟨pc.val+13,by omega⟩

def program : Program 19 := fun pc =>
  if before : pc.val < 11 then
    ReferenceProgramLabels.instruction lookupLabel (PayloadTrieReadProgram.program ⟨pc.val,by omega⟩)
  else if active : 13 ≤ pc.val ∧ pc.val < 17 then
    ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program ⟨pc.val-13,by omega⟩)
  else match pc.val with
  | 11 => .branch .r3 18 18 18 12
  | 12 => .field .r0 .r3 false 13
  | _ => .halt

private theorem lookup_slots (pc : Fin 12) (live : PayloadTrieReadProgram.program pc ≠ .halt) :
    program (lookupLabel pc) = ReferenceProgramLabels.instruction lookupLabel
      (PayloadTrieReadProgram.program pc) := by
  fin_cases pc <;> simp_all [program,lookupLabel,PayloadTrieReadProgram.program,
    ReferenceProgramLabels.instruction]

private theorem emit_slots (pc : Fin 5) (live : HeapWordEmit.program pc ≠ .halt) :
    program (emitLabel pc) = ReferenceProgramLabels.instruction emitLabel (HeapWordEmit.program pc) := by
  fin_cases pc <;> simp_all [program,emitLabel,HeapWordEmit.program,ReferenceProgramLabels.instruction]

private def state (heap : NaturalHeap) (next a b c d : ℕ)
    (stack : List (Frame ℕ 19)) (source : Bits) (pc : Fin 19) : NaturalState 19 :=
  ⟨heap,next,⟨a,b,c,d⟩,stack,pc,source⟩

def terminal : Option Bits → Fin 19
  | none => 18
  | some _ => 17

private theorem terminal_halt (answer : Option Bits) : program (terminal answer) = .halt := by
  cases answer <;> rfl

def emitSteps : Option Bits → ℕ
  | none => 1
  | some payload => 4*payload.length+3

private def onlyReads : Instruction 19 → Prop
  | .halt | .move .. | .branch .. | .field .. | .emit .. => True
  | _ => False

private theorem program_reads (pc : Fin 19) : onlyReads (program pc) := by
  fin_cases pc <;> trivial

private theorem tick_preserves {s : BitState 19} {r : Result Bits 19}
    (executed : tick program s = some r) :
    r.state.heap = s.heap ∧ r.state.next = s.next ∧
      r.state.stack = s.stack ∧ r.state.source = s.source := by
  have reads := program_reads s.pc
  cases op : program s.pc <;> simp only [op,onlyReads] at reads <;> try contradiction
  all_goals
    simp only [tick,op] at executed
    first
    | cases executed <;> exact ⟨rfl,rfl,rfl,rfl⟩
    | split at executed <;> (cases executed; try exact ⟨rfl,rfl,rfl,rfl⟩)

theorem run_preserves {s u : BitState 19} {t charge : ℕ} {events : List Event}
    (trace : Run program t charge s events u) :
    u.heap = s.heap ∧ u.next = s.next ∧ u.stack = s.stack ∧ u.source = s.source := by
  induction trace with
  | done => exact ⟨rfl,rfl,rfl,rfl⟩
  | step executed _ ih =>
    obtain ⟨heap,next,stack,source⟩ := tick_preserves executed
    exact ⟨ih.1.trans heap,ih.2.1.trans next,ih.2.2.1.trans stack,ih.2.2.2.trans source⟩

private theorem join {s u v : NaturalState 19} {t k : ℕ} {events more : List Event}
    (first : NaturalRun program t s events u) (second : NaturalRun program k u more v) :
    NaturalRun program (t+k) s (events++more) v := by
  induction first with
  | done s => simpa using second
  | step head _ ih =>
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,List.append_assoc] using
      NaturalRun.step head (ih second)

private theorem emit_entry {heap : NaturalHeap} {d : ℕ} {answer : Option Bits}
    (entry : Entry heap d answer) (next a b c : ℕ)
    (stack : List (Frame ℕ 19)) (source : Bits) :
    ∃ a' c', NaturalRun program (emitSteps answer) (state heap next a b c d stack source 11)
      ((answer.getD []).map Event.emit) (state heap next a' b c' d stack source (terminal answer)) := by
  cases entry with
  | empty missing =>
    have stop : tickNatural program (state heap next a b c d stack source 11) =
        some ⟨state heap next a b c d stack source 18,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,tagBranch,missing]
    exact ⟨a,c,.step stop (.done _)⟩
  | @word value marker payload present stored =>
    obtain ⟨tail,last,executed,_⟩ := HeapWordEmit.emit stored next b c d [] source
    have relocated := ReferenceProgramLabels.run emitLabel HeapWordEmit.program program emit_slots executed
    have added := ReferenceProgramStack.run program stack relocated
    have emits : NaturalRun program (4*payload.length+1) (state heap next value b c d stack source 13)
        (payload.map Event.emit) (state heap next tail b last d stack source 17) := by
      simpa [ReferenceProgramLabels.state,ReferenceProgramStack.state,HeapWordEmit.state,emitLabel,state]
        using added
    have t11 : tickNatural program (state heap next a b c d stack source 11) =
        some ⟨state heap next a b c d stack source 12,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,tagBranch,present]
    have t12 : tickNatural program (state heap next a b c d stack source 12) =
        some ⟨state heap next value b c d stack source 13,[],0⟩ := by
      simp [tickNatural,program,state,Registers.get,Registers.set,present]
    refine ⟨tail,last,?_⟩
    simpa [emitSteps,terminal,Nat.add_assoc] using NaturalRun.step t11 (.step t12 emits)

theorem read_high_with_stack {key : Bits} {tree : Tree} (initial : NaturalState 12) (pc0 : initial.pc = 0)
    (storedKey : BoolList initial.heap initial.registers.a key)
    (storedTrie : Trie initial.heap initial.registers.b tree) :
    let answer := tree.lookup key
    ∃ t out, t ≤ PayloadTrieReadProgram.stepBudget key + emitSteps answer ∧
      NaturalRun program t (ReferenceProgramLabels.state lookupLabel initial)
        ((answer.getD []).map Event.emit) out ∧
      out.heap = initial.heap ∧ out.next = initial.next ∧ out.stack = initial.stack.map (ReferenceProgramLabels.frame lookupLabel) ∧
      out.source = initial.source ∧
      out.pc = terminal answer := by
  obtain ⟨t,middle,steps,search,heap,next,stack,source,pc,found⟩ :=
    PayloadTrieReadProgram.read_high initial pc0 storedKey storedTrie
  have first := ReferenceProgramLabels.run lookupLabel PayloadTrieReadProgram.program program lookup_slots search
  obtain ⟨a',c',last⟩ := emit_entry found middle.next middle.registers.a middle.registers.b
    middle.registers.c (middle.stack.map (ReferenceProgramLabels.frame lookupLabel)) middle.source
  have hmiddle : ReferenceProgramLabels.state lookupLabel middle =
      state middle.heap middle.next middle.registers.a middle.registers.b middle.registers.c
        middle.registers.d (middle.stack.map (ReferenceProgramLabels.frame lookupLabel)) middle.source 11 := by
    cases middle with
    | mk heap next reg stack label source =>
      cases reg
      change label = 11 at pc
      subst label
      rfl
  rw [hmiddle] at first
  let out := state middle.heap middle.next a' middle.registers.b c' middle.registers.d
    (middle.stack.map (ReferenceProgramLabels.frame lookupLabel)) middle.source (terminal (tree.lookup key))
  refine ⟨t+emitSteps (tree.lookup key),out,Nat.add_le_add_right steps _,?_,heap,next,?_,source,rfl⟩
  · exact join first last
  · simp only [out,state,stack]

theorem read_high {key : Bits} {tree : Tree} (initial : NaturalState 12) (pc0 : initial.pc = 0)
    (storedKey : BoolList initial.heap initial.registers.a key)
    (storedTrie : Trie initial.heap initial.registers.b tree) :
    let answer := tree.lookup key
    ∃ t out, t ≤ PayloadTrieReadProgram.stepBudget key + emitSteps answer ∧
      NaturalRun program t (ReferenceProgramLabels.state lookupLabel initial)
        ((answer.getD []).map Event.emit) out ∧
      out.heap = initial.heap ∧ out.next = initial.next ∧ out.source = initial.source ∧
      out.pc = terminal answer := by
  obtain ⟨t,out,time,ran,heap,next,_,source,stop⟩ := read_high_with_stack initial pc0 storedKey storedTrie
  exact ⟨t,out,time,ran,heap,next,source,stop⟩

def prepare (s : BinaryPayloadTrie.Store) (address source : Bits) : BitState 19 × ℕ :=
  let packed := PreparedPayloadTrie.prepare s address source
  (⟨packed.1.heap,packed.1.next,packed.1.registers,[],0,packed.1.source⟩,packed.2)

theorem read (s : BinaryPayloadTrie.Store) (address source : Bits) :
    let n := PreparedPayloadTrie.inputSize s.tree address
    let input := prepare s address source
    let answer := (BinaryPayloadTrie.read s address).1
    ∃ t charge out, t ≤ 7*address.length+3+emitSteps answer ∧
      Run program t charge input.1 ((answer.getD []).map Event.emit) out ∧
      out.heap = input.1.heap ∧ out.next = input.1.next ∧ out.stack = input.1.stack ∧ out.source = source ∧
      out.pc = terminal answer ∧ (attempt program out).result = none ∧
      input.2+charge+(attempt program out).operations ≤ 100*n^3+completeBound 19 n n t := by
  have h := PreparedPayloadTrie.prepare_spec s address source
  obtain ⟨bounded,_,sourceEq,key,trie,paid⟩ := h
  let packed := PreparedPayloadTrie.prepare s address source
  let input := prepare s address source
  let n := PreparedPayloadTrie.inputSize s.tree address
  let answer := s.tree.lookup (trim address).1
  have initialEq : eraseState input.1 = ReferenceProgramLabels.state lookupLabel (eraseState packed.1) := rfl
  have initialBound : input.1.Bounded n n := by
    obtain ⟨records,cursor,cells,registers,_⟩ := bounded
    exact ⟨records,cursor,cells,registers,by simp [input,prepare]⟩
  obtain ⟨t,final,steps,trace,_,_,_,pc⟩ := read_high (eraseState packed.1) rfl key trie
  rw [← initialEq] at trace
  obtain ⟨charge,out,ran,observes,_,_,_⟩ := polynomial_simulation initialBound trace
  obtain ⟨heap,next,stack,unchanged⟩ := run_preserves ran
  have exit : out.pc = terminal answer := (congrArg State.pc observes).trans pc
  have finished : (attempt program out).result = none := by
    rw [attempt_result,tick,exit,terminal_halt]
  simp only [BinaryPayloadTrie.read_key]
  refine ⟨t,charge,out,?_,ran,heap,next,stack,unchanged.trans sourceEq,exit,finished,?_⟩
  · have width := (trim_spec address).2.2.1
    unfold PayloadTrieReadProgram.stepBudget at steps
    omega
  · rw [Nat.add_assoc]
    exact Nat.add_le_add paid (terminal_accounting ran initialBound finished).2

end DirectedFlowCutGap.PayloadTrieEmitProgram
