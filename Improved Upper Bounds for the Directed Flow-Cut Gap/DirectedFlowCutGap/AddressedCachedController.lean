import DirectedFlowCutGap.AddressedCachedAllocation
import DirectedFlowCutGap.AddressedCachedReadInstructions
import DirectedFlowCutGap.AddressedCachedWorkBound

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

structure PhysicalExtentWithin (physical : BitState 244) (baseWord : Bits) (E : ℕ) : Prop where
  base : baseWord.length ≤ E
  stored : ∃ word, BoolList (eraseState physical).heap (eraseState physical).registers.d word ∧
    word.length = (value word).size ∧ value word ≤ E

abbrev ExtentWithin {C : ℕ} (m : Machine C) (E : ℕ) : Prop := PhysicalExtentWithin m.physical m.base E

theorem PhysicalExtentWithin.mono {E F : ℕ} {phys : BitState 244} {base : Bits}
    (fits : PhysicalExtentWithin phys base E) (less : E ≤ F) : PhysicalExtentWithin phys base F := by
  obtain ⟨word,stored,length,cap⟩ := fits.stored
  exact ⟨fits.base.trans less,word,stored,length,cap.trans less⟩

def stepCells (E H B : ℕ) : ℕ := 100000*(2*E+H+B+10)^3

def stepWork (C P E H B : ℕ) : ℕ :=
  AddressedCachedWorkBound.allocationBudget C P (2*E+H+B+10) B+
  AddressedCachedWorkBound.readInstructionBudget C P E B+
  ImmutableReferenceSimulation.stepBound C H B+24

def RefinesWithBounds {C : ℕ} (actual : Option (Step C)) (m : Machine C) (s : BitState C)
    (expected : Option (Result Bits C)) (H B : ℕ) : Prop :=
  ∃ step fresh, actual = some step ∧ step.Agrees s expected ∧
    step.state.physical.heap = m.physical.heap++fresh ∧
    ∀ E, ExtentWithin m E →
      ExtentWithin step.state (E+3*H+11) ∧
      step.state.physical.records ≤ m.physical.records+stepCells E H B ∧
      step.operations ≤ stepWork C m.physical.records E H B

private theorem readCells {E H B : ℕ} : 4*(E+B+4)+2 ≤ stepCells E H B := by
  let M := 2*E+H+B+10
  have room : 4*(E+B+4)+2 ≤ 4*M := by unfold M; omega
  have pos : 1 ≤ M := by unfold M; omega
  have pow : M ≤ M^3 := by simpa using (Nat.pow_le_pow_right pos (by decide : 1 ≤ 3))
  change _ ≤ 100000*M^3
  omega

set_option maxHeartbeats 650000 in
private theorem read_refines {C H B : ℕ} (p : Program C) (m : Machine C) (s : BitState C)
    (cmd : AddressedCachedReadInstructions.Command C) (related : Represents m s)
    (bounded : s.Bounded H B) (opcode : p s.pc = cmd.instruction) :
    RefinesWithBounds (readStep cmd m) m s (ImmutableReferenceSimulation.tick p s) H B := by
  obtain ⟨store,next,registers,stack,pc,tape⟩ := related
  obtain ⟨typed,legacy,cache,fit,trie,extent,same,layout,room,logicalHeap⟩ := store
  have sourceTrie : Trie (eraseState m.physical).heap ((eraseState m.physical).registers.get .r1) typed.tree := trie
  obtain ⟨got,fresh,ran,act,heap,regs,frames,raw,valid,kept,space,paid⟩ :=
    AddressedCachedReadInstructions.step p s cmd m.physical .r1 m.base typed legacy cache fit sourceTrie
      same layout logicalHeap bounded.2.2.1 opcode
  have active : AddressedCachedReadInstructions.execute cmd m.physical .r1 m.base m.registers = some got := by
    rwa [registers]
  have rs : (eraseState got.heap).registers = (eraseState m.physical).registers :=
    congrArg (Registers.map value) regs
  have extended : (eraseState got.heap).heap = (eraseState m.physical).heap++eraseHeap fresh := by
    change eraseHeap got.heap.heap = eraseHeap m.physical.heap++eraseHeap fresh
    simp only [heap,eraseHeap,List.map_append]
  have retained : RepresentsStore got.heap m.base s.heap := by
    refine ⟨typed,legacy,cache,valid,?_,?_,same,layout,room,logicalHeap⟩
    · rw [rs]
      exact kept
    · rw [rs]
      rw [extended]
      exact PackedBooleanConstructor.boolList_extend extent _
  have resources (E : ℕ) (limits : ExtentWithin m E) :
      ExtentWithin {m with physical := got.heap} (E+3*H+11) ∧
      got.heap.records ≤ m.physical.records+stepCells E H B ∧
      got.operations+12 ≤ stepWork C m.physical.records E H B := by
    have addr := Registers.get_all bounded.2.2.2.1 cmd.source
    have offset : AddressedCachedCellRead.keyWidth m.base (s.registers.get cmd.source) ≤ E+B+4 := by
      have field := limits.base
      unfold AddressedCachedCellRead.keyWidth
      omega
    have keySize : 4*AddressedCachedCellRead.keyWidth m.base (s.registers.get cmd.source)+2 ≤ 4*(E+B+4)+2 := by omega
    have localSpace : fresh.length ≤ stepCells E H B := space.trans (keySize.trans readCells)
    have h : m.physical.heap.length ≤ m.physical.records := by unfold State.records; omega
    have fee := paid.trans (AddressedCachedWorkBound.read_paid (C:=C) h limits.base addr)
    obtain ⟨word,stored,canonical,value⟩ := limits.stored
    have held : BoolList (eraseState got.heap).heap (eraseState got.heap).registers.d word := by
      rw [rs,extended]
      exact PackedBooleanConstructor.boolList_extend stored _
    refine ⟨⟨limits.base.trans (by omega),word,held,canonical,value.trans (by omega)⟩,?_,?_⟩
    · unfold State.records
      rw [heap,List.length_append,frames]
      omega
    · unfold stepWork
      omega
  cases wanted : ImmutableReferenceSimulation.tick p s with
  | none =>
    have stopped : got.control = none := by simpa only [wanted,Option.map_none] using act
    refine ⟨⟨{m with physical := got.heap},[],false,got.operations+12⟩,fresh,?_,
      ⟨rfl,rfl,⟨retained,next,registers,stack,pc,raw.trans tape⟩⟩,heap,resources⟩
    simp only [readStep,active,Option.map_some,stopped]
  | some expected =>
    have acted : got.control = some (AddressedCachedReadInstructions.observe expected) := by
      simpa only [wanted,Option.map_some] using act
    obtain ⟨sameHeap,sameNext,sameStack,sameTape⟩ :=
      AddressedCachedReadInstructions.step_frame p s cmd opcode wanted
    refine ⟨⟨{m with physical := got.heap, registers := expected.state.registers,pc := expected.state.pc},
      expected.events,true,got.operations+12⟩,fresh,?_,⟨rfl,rfl,?_⟩,heap,resources⟩
    · simp only [readStep,active,Option.map_some,acted,AddressedCachedReadInstructions.observe]
    · exact ⟨sameHeap ▸ retained,next.trans sameNext.symm,rfl,stack.trans sameStack.symm,rfl,
        raw.trans (tape.trans sameTape.symm)⟩

set_option maxHeartbeats 1000000 in
private theorem allocation_refines {C H B : ℕ} (m : Machine C) (s : BitState C)
    (plan : Option (AddressedCachedAllocation.Allocation C)) (expected : Result Bits C)
    (typed : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (cell : Cell Bits) (unchanged : expected.state.stack = s.stack) (related : Represents m s)
    (legacyMatch : typed.Represents legacy) (logical : s.heap = cache.cells.toList)
    (priorExtent : BoolList (eraseState m.physical).heap (eraseState m.physical).registers.d typed.next)
    (bounded : s.Bounded H B) (item : cell.Bounded B)
    (ran : AddressedCachedAllocation.CorrectStep (plan.bind AddressedCachedAllocation.finish)
      m.physical m.base s expected B typed legacy cache cell) :
    RefinesWithBounds (allocationStep m plan) m s (some expected) H B := by
  obtain ⟨out,typed',reference,fresh,t,script,produced,physical,fit,tape,trie,extent,same,layout,room,logicalHeap,
    newBase,next,registers,pc,events,_,_,growth,steps,paid,scriptEq,extentEq,stackSize⟩ := ran
  let after : Machine C := ⟨out.physical,out.base,out.next,out.registers,m.stack,out.pc⟩
  refine ⟨⟨after,out.events,true,out.operations+12⟩,fresh,?_,⟨rfl,events,?_⟩,physical,?_⟩
  · simp only [allocationStep,produced,Option.map_some,after]
  · exact ⟨⟨typed',reference,(CachedReferenceHeap.append cache cell).1,fit,trie,extent,same,layout,room.le,
        logicalHeap.symm⟩,next,registers,related.stack.trans unchanged.symm,pc,tape⟩
  · intro E limits
    obtain ⟨old,stored,canonical,oldCap⟩ := limits.stored
    have oldEq := AddressedStoredWordBounds.unique stored priorExtent
    rw [oldEq] at canonical oldCap
    have priorWidth : typed.next.length ≤ E := by
      rw [canonical]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans oldCap
    have baseEq : out.base = typed.next := newBase.trans legacyMatch.1.symm
    have count : cache.cells.size ≤ H := by
      have copy := congrArg List.length logical
      have recorded := bounded.1
      simp only [Array.length_toList,State.records] at copy recorded
      omega
    have words : ImmutableReferenceSimulation.Heap.Bounded B cache.cells.toList := logical ▸ bounded.2.2.1
    have shape := AddressedCachedAllocation.span_after_push cache cell
    have currentCount : value typed'.next ≤ E+3*H+11 := by
      rw [same.1]
      rw [baseEq] at room
      dsimp only at shape
      omega
    have nextWidth : typed'.next.length = (value typed'.next).size := by
      rw [same.1]
      exact AddressedCachedAppendBudget.add_extent_width extentEq
    refine ⟨⟨?_,typed'.next,extent,nextWidth,currentCount⟩,?_,?_⟩
    · change out.base.length ≤ E+3*H+11
      rw [baseEq]
      omega
    · change out.physical.records ≤ m.physical.records+stepCells E H B
      have work := (AddressedCachedAppendBudget.allocation_bounds typed cache cell m.base count words item).1
      change script = PreparedPayloadTrieArrayBatch.generate typed.next
        (AddressedCachedAppendBudget.parts cache cell m.base) at scriptEq
      rw [scriptEq] at growth
      have exactSize := growth.trans (work.trans (AddressedCachedAppendBudget.fresh_poly _ _ _ _))
      have poly : 100000*(m.base.length+typed.next.length+H+B+10)^3 ≤ stepCells E H B := by
        have a := limits.base
        unfold stepCells
        exact Nat.mul_le_mul_left 100000 (Nat.pow_le_pow_left (by omega) 3)
      have covered := exactSize.trans poly
      unfold State.records
      rw [physical,List.length_append,stackSize]
      omega
    · change out.operations+12 ≤ stepWork C m.physical.records E H B
      change script = PreparedPayloadTrieArrayBatch.generate typed.next
        (AddressedCachedAppendBudget.parts cache cell m.base) at scriptEq
      rw [scriptEq] at steps
      have measured := AddressedCachedWorkBound.allocation_paid (C:=C) m.physical m.base typed cache cell count words item steps
      rw [baseEq,scriptEq] at paid
      have M : m.base.length+typed.next.length+H+B+10 ≤ 2*E+H+B+10 := by
        have bound := limits.base
        omega
      have allowed := AddressedCachedWorkBound.allocationBudget_mono (C:=C) (P:=m.physical.records) (B:=B)
        le_rfl M le_rfl
      have n := bounded.2.1
      unfold stepWork
      omega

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

private theorem control_refines {C H B : ℕ} (p : Program C) (m : Machine C) (s : BitState C)
    (i : Instruction C) (related : Represents m s) (bounded : s.Bounded H B)
    (ordinary : plain i) (opcode : p s.pc = i) :
    RefinesWithBounds (controlStep i m) m s (ImmutableReferenceSimulation.tick p s) H B := by
  have small : m.controlState = {s with heap := []} := by
    simp [Machine.controlState,related.next,related.registers,related.stack,related.pc,related.tape]
  have unchanged : ImmutableReferenceSimulation.tick p s = ImmutableReferenceSimulation.tick (fun _ => i) s := by
    simp only [ImmutableReferenceSimulation.tick,opcode]
  have ran : (attempt (fun _ => i) m.controlState).result =
      (ImmutableReferenceSimulation.tick p s).map (fun r => {r with state := {r.state with heap := []}}) := by
    rw [attempt_result,small,unchanged]
    exact plain_drop i s ordinary
  let operations := (attempt (fun _ => i) m.controlState).operations+12
  have shell : m.controlState.Bounded H B := by
    obtain ⟨records,next,_,registers,stack⟩ := bounded
    rw [small]
    refine ⟨?_,next,?_,registers,stack⟩
    · unfold State.records at records ⊢
      change 0+s.stack.length+1 ≤ H
      omega
    · simp [ImmutableReferenceSimulation.Heap.Bounded]
  have fare := attempt_bound (p:=fun _ => i) shell
  have resources (E : ℕ) (ext : ExtentWithin m E) :
      ExtentWithin m (E+3*H+11) ∧
      m.physical.records ≤ m.physical.records+stepCells E H B ∧
      operations ≤ stepWork C m.physical.records E H B := by
    refine ⟨ext.mono (by omega),Nat.le_add_right _ _,?_⟩
    unfold operations stepWork
    omega
  cases wanted : ImmutableReferenceSimulation.tick p s with
  | none =>
    have stop : (attempt (fun _ => i) m.controlState).result = none := by simpa only [wanted,Option.map_none] using ran
    refine ⟨⟨m,[],false,operations⟩,[],?_,⟨rfl,rfl,related⟩,by simp,resources⟩
    simp only [controlStep,stop,operations]
  | some expected =>
    have took : (attempt (fun _ => i) m.controlState).result = some {expected with state := {expected.state with heap := []}} := by
      simpa only [wanted,Option.map_some] using ran
    obtain ⟨heap,next,tape⟩ := plain_frame i s ordinary (unchanged.symm.trans wanted)
    refine ⟨⟨{m with registers := expected.state.registers,stack := expected.state.stack,pc := expected.state.pc},
      expected.events,true,operations⟩,[],?_,⟨rfl,rfl,?_⟩,by simp,resources⟩
    · simp only [controlStep,took,operations]
    · exact ⟨heap ▸ related.store,related.next.trans next.symm,rfl,rfl,rfl,related.tape.trans tape.symm⟩

set_option maxHeartbeats 750000 in
/-- Each original instruction has the same outcome and a uniform local
work and heap-growth bound from its represented physical and logical input. -/
theorem step_with_bounds {C H B : ℕ} (p : Program C) (m : Machine C) (s : BitState C)
    (related : Represents m s) (bounded : s.Bounded H B) :
    RefinesWithBounds (tick p m) m s (ImmutableReferenceSimulation.tick p s) H B := by
  cases opcode : p s.pc with
  | branch src n f t pair =>
    simpa only [tick,related.pc,opcode] using read_refines p m s (.branch src n f t pair) related bounded opcode
  | field dst src right next =>
    simpa only [tick,related.pc,opcode] using read_refines p m s (.field dst src right next) related bounded opcode
  | emit src next =>
    simpa only [tick,related.pc,opcode] using read_refines p m s (.emit src next) related bounded opcode
  | move dst src next =>
    simpa only [tick,related.pc,opcode] using control_refines p m s (.move dst src next) related bounded trivial opcode
  | call entry continuation destination =>
    simpa only [tick,related.pc,opcode] using
      control_refines p m s (.call entry continuation destination) related bounded trivial opcode
  | ret result =>
    simpa only [tick,related.pc,opcode] using control_refines p m s (.ret result) related bounded trivial opcode
  | halt =>
    simpa only [tick,related.pc,opcode] using control_refines p m s .halt related bounded trivial opcode
  | make dst recipe next =>
    obtain ⟨typed,legacy,cache,fits,trie,extent,same,layout,room,heap⟩ := related.store
    obtain ⟨out,wanted,ran⟩ := AddressedCachedAllocation.make p s m.physical m.base dst recipe next
      opcode typed legacy cache fits trie extent same layout room bounded.2.2.2.1 related.tape heap
    have stack : out.state.stack = s.stack := by
      simp only [ImmutableReferenceSimulation.tick,opcode,Option.some.injEq] at wanted
      rw [← wanted]
      rfl
    simp only [tick,related.pc,opcode,wanted]
    apply allocation_refines m s _ out typed legacy cache (recipe.cell s.registers) stack related same heap extent
      bounded (recipe.bounded bounded.2.2.2.1)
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
    apply allocation_refines m s _ out typed legacy cache (.flag (s.source.headD false)) stack related same heap extent
      bounded trivial
    simpa only [related.next,related.registers] using ran

/-- All instructions, including stopped attempts, preserve the exact
logical semantics and extend the physical heap by a suffix. -/
theorem step {C H B : ℕ} (p : Program C) (m : Machine C) (s : BitState C)
    (related : Represents m s) (bounded : s.Bounded H B) :
    Refines (tick p m) m s (ImmutableReferenceSimulation.tick p s) := by
  obtain ⟨out,fresh,ran,agrees,heap,_⟩ := step_with_bounds p m s related bounded
  exact ⟨out,fresh,ran,agrees,heap⟩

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
