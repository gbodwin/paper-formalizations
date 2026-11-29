import DirectedFlowCutGap.AddressedCachedAllocation
import DirectedFlowCutGap.AddressedCachedReadInstructions

/-! The addressed implementation of an arbitrary fixed reference machine.
Its logical registers and call frames are distinct from the interpreter
registers that retain the live cache root and extent. -/
namespace DirectedFlowCutGap.AddressedCachedController

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PayloadTrieReadProgram (Trie)
open ReusableAddressedHeap (Fits)

structure Machine (C : ℕ) where
  physical : BitState 244
  base : Bits
  next : Bits
  registers : Registers Bits
  stack : List (Frame Bits C)
  pc : Fin C

def Machine.controlState {C : ℕ} (m : Machine C) : BitState C :=
  ⟨[],m.next,m.registers,m.stack,m.pc,m.physical.source⟩

structure Step (C : ℕ) where
  state : Machine C
  events : List Event
  advanced : Bool
  operations : ℕ

private def readStep {C : ℕ} (cmd : AddressedCachedReadInstructions.Command C) (m : Machine C) :
    Option (Step C) :=
  (AddressedCachedReadInstructions.execute cmd m.physical .r1 m.base m.registers).map fun read =>
    match read.control with
    | none => ⟨{m with physical := read.heap},[],false,read.operations+12⟩
    | some act =>
      ⟨{m with physical := read.heap,registers := act.registers,pc := act.pc},act.events,true,read.operations+12⟩

private def allocationStep {C : ℕ} (m : Machine C) (plan : Option (AddressedCachedAllocation.Allocation C)) :
    Option (Step C) :=
  (plan.bind AddressedCachedAllocation.finish).map fun done =>
    ⟨⟨done.physical,done.base,done.next,done.registers,m.stack,done.pc⟩,done.events,true,done.operations+12⟩

private def controlStep {C : ℕ} (i : Instruction C) (m : Machine C) : Option (Step C) :=
  let ran := ImmutableReferenceTerminal.attempt (fun _ => i) m.controlState
  match ran.result with
  | none => some ⟨m,[],false,ran.operations+12⟩
  | some done =>
    some ⟨{m with registers := done.state.registers,stack := done.state.stack,pc := done.state.pc},
      done.events,true,ran.operations+12⟩

def tick {C : ℕ} (p : Program C) (m : Machine C) : Option (Step C) :=
  match p m.pc with
  | .branch src n f t pair => readStep (.branch src n f t pair) m
  | .field dst src right next => readStep (.field dst src right next) m
  | .emit src next => readStep (.emit src next) m
  | .make dst recipe next =>
    allocationStep m (AddressedCachedAllocation.stageMake m.physical m.base m.next m.registers dst recipe next)
  | .request dst next =>
    allocationStep m (AddressedCachedAllocation.stageRequest m.physical m.base m.next m.registers dst next)
  | .move dst src next => controlStep (.move dst src next) m
  | .call entry continuation destination => controlStep (.call entry continuation destination) m
  | .ret result => controlStep (.ret result) m
  | .halt => controlStep .halt m

def RepresentsStore (physical : BitState 244) (base : Bits) (heap : ImmutableReferenceSimulation.Heap) : Prop :=
  ∃ (typed : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store),
    Fits physical ∧ Trie (eraseState physical).heap (eraseState physical).registers.b typed.tree ∧
    BoolList (eraseState physical).heap (eraseState physical).registers.d typed.next ∧
    typed.Represents legacy ∧ AddressedCachedHeapAppend.Represents cache legacy (value base) ∧
    value base+cache.cells.size+cache.cellPrefix.size+cache.countPrefix.size+6 ≤ value legacy.next ∧
    heap = cache.cells.toList

structure Represents {C : ℕ} (m : Machine C) (s : BitState C) : Prop where
  store : RepresentsStore m.physical m.base s.heap
  next : m.next = s.next
  registers : m.registers = s.registers
  stack : m.stack = s.stack
  pc : m.pc = s.pc
  tape : m.physical.source = s.source

def Step.Agrees {C : ℕ} (step : Step C) (before : BitState C) : Option (Result Bits C) → Prop
  | none => step.advanced = false ∧ step.events = [] ∧ Represents step.state before
  | some next => step.advanced = true ∧ step.events = next.events ∧ Represents step.state next.state

def Refines {C : ℕ} (actual : Option (Step C)) (m : Machine C) (s : BitState C)
    (expected : Option (Result Bits C)) : Prop :=
  ∃ step fresh, actual = some step ∧ step.Agrees s expected ∧
    step.state.physical.heap = m.physical.heap++fresh

set_option maxHeartbeats 650000 in
private theorem read_refines {C H B : ℕ} (p : Program C) (m : Machine C) (s : BitState C)
    (cmd : AddressedCachedReadInstructions.Command C) (related : Represents m s)
    (bounded : s.Bounded H B) (opcode : p s.pc = cmd.instruction) :
    Refines (readStep cmd m) m s (ImmutableReferenceSimulation.tick p s) := by
  obtain ⟨store,next,registers,stack,pc,tape⟩ := related
  obtain ⟨typed,legacy,cache,fit,trie,extent,same,layout,room,logicalHeap⟩ := store
  have sourceTrie : Trie (eraseState m.physical).heap ((eraseState m.physical).registers.get .r1) typed.tree := trie
  obtain ⟨got,fresh,ran,act,heap,regs,frames,raw,valid,kept,_,_⟩ :=
    AddressedCachedReadInstructions.step p s cmd m.physical .r1 m.base typed legacy cache fit sourceTrie
      same layout logicalHeap bounded.2.2.1 opcode
  have active : AddressedCachedReadInstructions.execute cmd m.physical .r1 m.base m.registers = some got := by
    rwa [registers]
  have rs : (eraseState got.heap).registers = (eraseState m.physical).registers :=
    congrArg (Registers.map value) regs
  have retained : RepresentsStore got.heap m.base s.heap := by
    refine ⟨typed,legacy,cache,valid,?_,?_,same,layout,room,logicalHeap⟩
    · rw [rs]
      exact kept
    · rw [rs]
      have extended : (eraseState got.heap).heap = (eraseState m.physical).heap++eraseHeap fresh := by
        change eraseHeap got.heap.heap = eraseHeap m.physical.heap++eraseHeap fresh
        simp only [heap,eraseHeap,List.map_append]
      rw [extended]
      exact PackedBooleanConstructor.boolList_extend extent _
  cases wanted : ImmutableReferenceSimulation.tick p s with
  | none =>
    have stopped : got.control = none := by simpa only [wanted,Option.map_none] using act
    refine ⟨⟨{m with physical := got.heap},[],false,got.operations+12⟩,fresh,?_,
      ⟨rfl,rfl,⟨retained,next,registers,stack,pc,raw.trans tape⟩⟩,heap⟩
    simp only [readStep,active,Option.map_some,stopped]
  | some expected =>
    have acted : got.control = some (AddressedCachedReadInstructions.observe expected) := by
      simpa only [wanted,Option.map_some] using act
    obtain ⟨sameHeap,sameNext,sameStack,sameTape⟩ :=
      AddressedCachedReadInstructions.step_frame p s cmd opcode wanted
    refine ⟨⟨{m with physical := got.heap, registers := expected.state.registers,pc := expected.state.pc},
      expected.events,true,got.operations+12⟩,fresh,?_,⟨rfl,rfl,?_⟩,heap⟩
    · simp only [readStep,active,Option.map_some,acted,AddressedCachedReadInstructions.observe]
    · exact ⟨sameHeap ▸ retained,next.trans sameNext.symm,rfl,stack.trans sameStack.symm,rfl,
        raw.trans (tape.trans sameTape.symm)⟩

private theorem allocation_refines {C B : ℕ} (m : Machine C) (s : BitState C)
    (plan : Option (AddressedCachedAllocation.Allocation C)) (expected : Result Bits C)
    (typed : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (cell : Cell Bits) (unchanged : expected.state.stack = s.stack) (stack : m.stack = s.stack)
    (ran : AddressedCachedAllocation.CorrectStep (plan.bind AddressedCachedAllocation.finish)
      m.physical m.base s expected B typed legacy cache cell) :
    Refines (allocationStep m plan) m s (some expected) := by
  obtain ⟨out,typed',reference,fresh,t,script,produced,physical,fit,tape,trie,extent,same,layout,room,logicalHeap,
    _,next,registers,pc,events,_,_,_,_,_⟩ := ran
  refine ⟨⟨⟨out.physical,out.base,out.next,out.registers,m.stack,out.pc⟩,out.events,true,out.operations+12⟩,
    fresh,?_,⟨rfl,events,?_⟩,physical⟩
  · simp only [allocationStep,produced,Option.map_some]
  · exact ⟨⟨typed',reference,(CachedReferenceHeap.append cache cell).1,fit,trie,extent,same,layout,room.le,
        logicalHeap.symm⟩,next,registers,stack.trans unchanged.symm,pc,tape⟩

private def plain {C : ℕ} : Instruction C → Prop
  | .move .. | .call .. | .ret .. | .halt => True
  | _ => False

private theorem plain_drop {C : ℕ} (i : Instruction C) (s : BitState C) (ordinary : plain i) :
    ImmutableReferenceSimulation.tick (fun _ => i) {s with heap := []} =
      (ImmutableReferenceSimulation.tick (fun _ => i) s).map (fun r => {r with state := {r.state with heap := []}}) := by
  cases i <;> simp only [plain] at ordinary
  all_goals first | rfl | cases saved : s.stack <;> simp [ImmutableReferenceSimulation.tick,saved]

private theorem plain_frame {C : ℕ} (i : Instruction C) (s : BitState C) (ordinary : plain i)
    {r : Result Bits C} (ran : ImmutableReferenceSimulation.tick (fun _ => i) s = some r) :
    r.state.heap = s.heap ∧ r.state.next = s.next ∧ r.state.source = s.source := by
  cases i <;> simp only [plain] at ordinary
  case halt => cases ran
  case ret =>
    cases saved : s.stack <;> simp [ImmutableReferenceSimulation.tick,saved] at ran
    subst r
    exact ⟨rfl,rfl,rfl⟩
  all_goals
    simp only [ImmutableReferenceSimulation.tick,Option.some.injEq] at ran
    subst r
    exact ⟨rfl,rfl,rfl⟩

private theorem control_refines {C : ℕ} (p : Program C) (m : Machine C) (s : BitState C)
    (i : Instruction C) (related : Represents m s) (ordinary : plain i) (opcode : p s.pc = i) :
    Refines (controlStep i m) m s (ImmutableReferenceSimulation.tick p s) := by
  have small : m.controlState = {s with heap := []} := by
    simp [Machine.controlState,related.next,related.registers,related.stack,related.pc,related.tape]
  have unchanged : ImmutableReferenceSimulation.tick p s = ImmutableReferenceSimulation.tick (fun _ => i) s := by
    simp only [ImmutableReferenceSimulation.tick,opcode]
  have ran : (attempt (fun _ => i) m.controlState).result =
      (ImmutableReferenceSimulation.tick p s).map (fun r => {r with state := {r.state with heap := []}}) := by
    rw [attempt_result,small,unchanged]
    exact plain_drop i s ordinary
  let operations := (attempt (fun _ => i) m.controlState).operations+12
  cases wanted : ImmutableReferenceSimulation.tick p s with
  | none =>
    have stop : (attempt (fun _ => i) m.controlState).result = none := by simpa only [wanted,Option.map_none] using ran
    refine ⟨⟨m,[],false,operations⟩,[],?_,⟨rfl,rfl,related⟩,by simp⟩
    simp only [controlStep,stop,operations]
  | some expected =>
    have took : (attempt (fun _ => i) m.controlState).result = some {expected with state := {expected.state with heap := []}} := by
      simpa only [wanted,Option.map_some] using ran
    obtain ⟨heap,next,tape⟩ := plain_frame i s ordinary (unchanged.symm.trans wanted)
    refine ⟨⟨{m with registers := expected.state.registers,stack := expected.state.stack,pc := expected.state.pc},
      expected.events,true,operations⟩,[],?_,⟨rfl,rfl,?_⟩,by simp⟩
    · simp only [controlStep,took,operations]
    · exact ⟨heap ▸ related.store,related.next.trans next.symm,rfl,rfl,rfl,related.tape.trans tape.symm⟩

set_option maxHeartbeats 700000 in
/-- Every original instruction is dispatched on the represented cache.
The stopped outcome, exact ordered events, frame, and next control state
agree, and the physical heap only grows by appending fresh records. -/
theorem step {C H B : ℕ} (p : Program C) (m : Machine C) (s : BitState C)
    (related : Represents m s) (bounded : s.Bounded H B) :
    Refines (tick p m) m s (ImmutableReferenceSimulation.tick p s) := by
  cases opcode : p s.pc with
  | branch src n f t pair =>
    simpa only [tick,related.pc,opcode] using read_refines p m s (.branch src n f t pair) related bounded opcode
  | field dst src right next =>
    simpa only [tick,related.pc,opcode] using read_refines p m s (.field dst src right next) related bounded opcode
  | emit src next =>
    simpa only [tick,related.pc,opcode] using read_refines p m s (.emit src next) related bounded opcode
  | move dst src next =>
    simpa only [tick,related.pc,opcode] using control_refines p m s (.move dst src next) related trivial opcode
  | call entry continuation destination =>
    simpa only [tick,related.pc,opcode] using
      control_refines p m s (.call entry continuation destination) related trivial opcode
  | ret result =>
    simpa only [tick,related.pc,opcode] using control_refines p m s (.ret result) related trivial opcode
  | halt =>
    simpa only [tick,related.pc,opcode] using control_refines p m s .halt related trivial opcode
  | make dst recipe next =>
    obtain ⟨typed,legacy,cache,fits,trie,extent,same,layout,room,heap⟩ := related.store
    obtain ⟨out,wanted,ran⟩ := AddressedCachedAllocation.make p s m.physical m.base dst recipe next
      opcode typed legacy cache fits trie extent same layout room bounded.2.2.2.1 related.tape heap
    have stack : out.state.stack = s.stack := by
      simp only [ImmutableReferenceSimulation.tick,opcode,Option.some.injEq] at wanted
      rw [← wanted]
      rfl
    simp only [tick,related.pc,opcode,wanted]
    apply allocation_refines m s _ out typed legacy cache (recipe.cell s.registers) stack related.stack
    simpa only [related.next,related.registers] using ran
  | request dst next =>
    obtain ⟨typed,legacy,cache,fits,trie,extent,same,layout,room,heap⟩ := related.store
    obtain ⟨out,wanted,ran⟩ := AddressedCachedAllocation.request (B:=B) p s m.physical m.base dst next
      opcode typed legacy cache fits trie extent same layout room related.tape heap
    have stack : out.state.stack = s.stack := by
      simp only [ImmutableReferenceSimulation.tick,opcode,Option.some.injEq] at wanted
      rw [← wanted]
      rfl
    simp only [tick,related.pc,opcode,wanted]
    apply allocation_refines m s _ out typed legacy cache (.flag (s.source.headD false)) stack related.stack
    simpa only [related.next,related.registers] using ran

structure Execution (C : ℕ) where
  state : Machine C
  events : List Event
  operations : ℕ

/-- Fuel counts successful logical instructions. The final stopped attempt
is executed and its work is retained, even when no fuel remains. -/
def execute {C : ℕ} (p : Program C) : ℕ → Machine C → Option (Execution C)
  | 0,m => (tick p m).bind fun first =>
    if first.advanced then none else some ⟨first.state,[],first.operations+8⟩
  | fuel+1,m => (tick p m).bind fun first =>
    if first.advanced then
      (execute p fuel first.state).map fun tail =>
        ⟨tail.state,first.events++tail.events,first.operations+tail.operations+4*first.events.length+8⟩
    else some ⟨first.state,[],first.operations+8⟩

set_option maxHeartbeats 650000 in
/-- Whole fixed-program refinement, beginning with a physically represented
cache. Every emitted or requested bit agrees in its original order. -/
theorem execute_refines {C H B t pay : ℕ} {p : Program C} {s out : BitState C}
    {events : List Event} (run : Run p t pay s events out)
    (stopped : ImmutableReferenceSimulation.tick p out = none) (bounded : s.Bounded H B)
    (m : Machine C) (related : Represents m s) (fuel : ℕ) (enough : t ≤ fuel) :
    ∃ result fresh, execute p fuel m = some result ∧ Represents result.state out ∧
      result.events = events ∧ result.state.physical.heap = m.physical.heap++fresh := by
  induction run generalizing H B m fuel with
  | done s =>
    obtain ⟨first,fresh,ran,agrees,heap⟩ := step p m s related bounded
    rw [stopped] at agrees
    obtain ⟨closed,_,keep⟩ := agrees
    refine ⟨⟨first.state,[],first.operations+8⟩,fresh,?_,keep,rfl,heap⟩
    cases fuel <;> simp only [execute,ran,Option.bind_some,closed,Bool.false_eq_true,ite_false]
  | @step s out first t pay events ran remainder ih =>
    obtain ⟨low,localHeap,took,agrees,physical⟩ := step p m s related bounded
    rw [ran] at agrees
    obtain ⟨active,effects,keep⟩ := agrees
    have reached := (tick_controlled bounded ran).1
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨tail,fresh,after,represented,rest,heap⟩ := ih stopped reached low.state keep fuel (by omega)
      refine ⟨⟨tail.state,low.events++tail.events,low.operations+tail.operations+4*low.events.length+8⟩,
        localHeap++fresh,?_,represented,?_,?_⟩
      · simp only [execute,took,Option.bind_some,active,ite_true,after,Option.map_some]
      · rw [effects,rest]
      · rw [heap,physical,List.append_assoc]

end DirectedFlowCutGap.AddressedCachedController
