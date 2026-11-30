import DirectedFlowCutGap.AddressedCompactAllocation
import DirectedFlowCutGap.AddressedCompactCellRead
import DirectedFlowCutGap.AddressedCachedController

/-!
The logical machine interface is unchanged. The physical store retains each
cache record at a fixed address, and allocating a new logical cell appends
only its three literal words.
-/
namespace DirectedFlowCutGap.AddressedCompactController

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine Step)
open AddressedCompactReadback (Ready)
open AddressedCachedReadInstructions (Command control observe)

def RepresentsStore (physical : BitState 244) (base : Bits) (heap : Heap) : Prop :=
  ∃ (typed : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store),
    Ready physical typed ∧ typed.Represents legacy ∧
    AddressedCompactAppend.Represents cache legacy (value base) ∧ heap=cache.cells.toList

structure Represents {C : ℕ} (m : Machine C) (s : BitState C) : Prop where
  store : RepresentsStore m.physical m.base s.heap
  dense : value s.next=s.heap.length
  next : m.next=s.next
  registers : m.registers=s.registers
  stack : m.stack=s.stack
  pc : m.pc=s.pc
  tape : m.physical.source=s.source

private def readStep {C : ℕ} (cmd : Command C) (m : Machine C) : Option (Step C) :=
  (AddressedCompactCellRead.read m.physical m.base m.next (m.registers.get cmd.source)).map fun got =>
    let after := control cmd m.registers got.cell
    let fee := got.operations+after.2+12
    match after.1 with
    | none => ⟨{m with physical:=got.state},[],false,fee⟩
    | some moved => ⟨{m with physical:=got.state,registers:=moved.registers,pc:=moved.pc},moved.events,true,fee⟩

private def allocateStep {C : ℕ} (m : Machine C) (dst : Reg) (cell : Cell Bits) (next : Fin C)
    (events : List Event) : Option (Step C) :=
  (AddressedCompactAllocation.append m.physical m.next cell).map fun got =>
    let address := EncodedSequenceAccess.copyBits m.next
    let extent := increment true m.next
    let output := {m with physical:=got.state,next:=extent.1,registers:=m.registers.set dst address.1,pc:=next}
    ⟨output,events,true,got.operations+address.2+extent.2+controlCost C+12⟩

def tick {C : ℕ} (p : Program C) (m : Machine C) : Option (Step C) :=
  match p m.pc with
  | .branch src nil onFalse onTrue pair => readStep (.branch src nil onFalse onTrue pair) m
  | .field dst src right next => readStep (.field dst src right next) m
  | .emit src next => readStep (.emit src next) m
  | .make dst recipe next => allocateStep m dst (recipe.cell m.registers) next []
  | .request dst next =>
    let bit := m.physical.source.headD false
    let consumed := {m with physical:={m.physical with source:=m.physical.source.tail}}
    allocateStep consumed dst (.flag bit) next [.request bit]
  | .move dst src next => AddressedCachedController.tick (fun _ => .move dst src next) m
  | .call entry continuation dst => AddressedCachedController.tick (fun _ => .call entry continuation dst) m
  | .ret src => AddressedCachedController.tick (fun _ => .ret src) m
  | .halt => AddressedCachedController.tick (fun _ => .halt) m

def Agrees {C : ℕ} (actual : Step C) (before : BitState C) :
    Option (ImmutableReferenceSimulation.Result Bits C) → Prop
  | none => actual.advanced=false ∧ actual.events=[] ∧ Represents actual.state before
  | some result => actual.advanced=true ∧ actual.events=result.events ∧ Represents actual.state result.state

def Refines {C : ℕ} (actual : Option (Step C)) (m : Machine C) (s : BitState C)
    (expected : Option (ImmutableReferenceSimulation.Result Bits C)) : Prop :=
  ∃ step extra, actual=some step ∧ Agrees step s expected ∧ step.state.physical.heap=m.physical.heap++extra

set_option maxHeartbeats 1000000 in
private theorem readStep_spec {C : ℕ} (p : Program C) (m : Machine C) (s : BitState C)
    (cmd : Command C) (rel : Represents m s) (opcode : p s.pc=cmd.instruction) :
    Refines (readStep cmd m) m s (ImmutableReferenceSimulation.tick p s) := by
  obtain ⟨typed,legacy,cache,ready,same,packed,cacheHeap⟩ := rel.store
  have size : value m.next=cache.cells.size := by
    rw [rel.next,rel.dense,cacheHeap,Array.length_toList]
  obtain ⟨got,fresh,ran,cell,reached,heap,_,_,_,tape,_⟩ :=
    AddressedCompactCellRead.read_spec m.physical typed legacy cache (value m.base) m.base m.next
      (m.registers.get cmd.source) ready same packed rfl size
  have sameCell : got.cell=(lookup (s.registers.get cmd.source) s.heap).1 := by
    rw [cell,lookup_value,cacheHeap,Array.getElem?_toList,rel.registers]
  have acted : (control cmd m.registers got.cell).1 =
      (ImmutableReferenceSimulation.tick p s).map observe := by
    rw [rel.registers,sameCell]
    exact AddressedCachedReadInstructions.control_exact p s cmd opcode
  have stored : RepresentsStore got.state m.base s.heap := ⟨typed,legacy,cache,reached,same,packed,cacheHeap⟩
  let fee := got.operations+(control cmd m.registers got.cell).2+12
  cases expected : ImmutableReferenceSimulation.tick p s with
  | none =>
    have stopped : (control cmd m.registers got.cell).1=none := by simpa only [expected,Option.map_none] using acted
    let out : Step C := ⟨{m with physical:=got.state},[],false,fee⟩
    refine ⟨out,fresh,?_,⟨rfl,rfl,stored,rel.dense,rel.next,rel.registers,rel.stack,rel.pc,tape.trans rel.tape⟩,heap⟩
    simp only [readStep,ran,Option.map_some,stopped,out,fee]
  | some result =>
    have advanced : (control cmd m.registers got.cell).1=some (observe result) := by
      simpa only [expected,Option.map_some] using acted
    obtain ⟨sameHeap,sameNext,sameStack,sameSource⟩ :=
      AddressedCachedReadInstructions.step_frame p s cmd opcode expected
    let state : Machine C := {m with physical:=got.state,registers:=result.state.registers,pc:=result.state.pc}
    let out : Step C := ⟨state,result.events,true,fee⟩
    have dense : value result.state.next=result.state.heap.length := by
      rw [sameHeap,sameNext]
      exact rel.dense
    refine ⟨out,fresh,?_,⟨rfl,rfl,sameHeap ▸ stored,dense,rel.next.trans sameNext.symm,rfl,
      rel.stack.trans sameStack.symm,rfl,tape.trans (rel.tape.trans sameSource.symm)⟩,heap⟩
    simp only [readStep,ran,Option.map_some,advanced,observe,state,out,fee]

set_option maxHeartbeats 1000000 in
private theorem allocateStep_spec {C : ℕ} (m : Machine C) (s : BitState C)
    (dst : Reg) (cell : Cell Bits) (next : Fin C) (events : List Event) (rel : Represents m s) :
    Refines (allocateStep m dst cell next events) m s (some (allocate s dst cell next events)) := by
  obtain ⟨typed,legacy,cache,ready,same,packed,cacheHeap⟩ := rel.store
  have size : value m.next=cache.cells.size := by
    rw [rel.next,rel.dense,cacheHeap,Array.length_toList]
  obtain ⟨got,reference,updated,first,last,_,ran,_,_,_,heap,tape,_,ready',same',packed',_,_,_,_,_⟩ :=
    AddressedCompactAllocation.append_spec m.physical typed legacy cache (value m.base) m.next cell ready same packed size
  let expected := allocate s dst cell next events
  let address := EncodedSequenceAccess.copyBits m.next
  let extent := increment true m.next
  let state : Machine C := {m with physical:=got.state,next:=extent.1,registers:=m.registers.set dst address.1,pc:=next}
  let out : Step C := ⟨state,events,true,got.operations+address.2+extent.2+controlCost C+12⟩
  have cells : expected.state.heap=(CachedReferenceHeap.append cache cell).1.cells.toList := by
    change (appendCell s.heap cell).1=_
    rw [cacheHeap]
    exact (congrArg Prod.fst (CachedReferenceHeap.append_eq cache cell)).symm
  have stored : RepresentsStore got.state m.base expected.state.heap :=
    ⟨updated,reference,(CachedReferenceHeap.append cache cell).1,ready',same',packed',cells⟩
  have dense : value expected.state.next=expected.state.heap.length := by
    have advanced : value (increment true s.next).1=value s.next+1 := by
      simpa only [Bool.toNat_true] using (increment_spec true s.next).1
    change value (increment true s.next).1=(appendCell s.heap cell).1.length
    rw [advanced,appendCell_value,List.length_append,List.length_singleton,rel.dense]
  have sameNext : state.next=expected.state.next := by
    change (increment true m.next).1=(increment true s.next).1
    rw [rel.next]
  have regs : state.registers=expected.state.registers := by
    change m.registers.set dst (EncodedSequenceAccess.copyBits m.next).1 =
      s.registers.set dst (EncodedSequenceAccess.copyBits s.next).1
    rw [rel.registers,rel.next]
  refine ⟨out,first++last,?_,⟨rfl,rfl,stored,dense,sameNext,regs,rel.stack,rfl,tape.trans rel.tape⟩,heap⟩
  simp only [allocateStep,ran,Option.map_some,out,state,address,extent]

private def ControlInstruction {C : ℕ} (instruction : Instruction C) : Prop :=
  match instruction with
  | .halt | .move .. | .call .. | .ret .. => True
  | _ => False

private def controlFrom {C : ℕ} (m : Machine C) (s : BitState C) : Machine C :=
  {m with registers:=s.registers,stack:=s.stack,pc:=s.pc}

private theorem controlFrom_spec {C : ℕ} {m : Machine C} {s out : BitState C}
    (rel : Represents m s) (heap : out.heap=s.heap) (position : out.next=s.next) (tape : out.source=s.source) :
    Represents (controlFrom m out) out := by
  refine ⟨heap ▸ rel.store,?_,rel.next.trans position.symm,rfl,rfl,rfl,rel.tape.trans tape.symm⟩
  rw [heap,position]
  exact rel.dense

private theorem stop_control {C : ℕ} (m : Machine C) (s : BitState C) (fee : ℕ)
    (rel : Represents m s) : Refines (some ⟨m,[],false,fee⟩) m s none :=
  ⟨⟨m,[],false,fee⟩,[],rfl,⟨rfl,rfl,rel⟩,(List.append_nil _).symm⟩

private theorem step_control {C : ℕ} (m : Machine C) (s : BitState C)
    (out : ImmutableReferenceSimulation.Result Bits C) (rel : Represents m s)
    (heap : out.state.heap=s.heap) (position : out.state.next=s.next) (tape : out.state.source=s.source) :
    Refines (some ⟨controlFrom m out.state,out.events,true,out.cost+12⟩) m s (some out) :=
  ⟨⟨controlFrom m out.state,out.events,true,out.cost+12⟩,[],rfl,
    ⟨rfl,rfl,controlFrom_spec rel heap position tape⟩,(List.append_nil _).symm⟩

private def controlExec {C : ℕ} (i : Instruction C) (m : Machine C) : Option (Step C) :=
  let ran := ImmutableReferenceTerminal.attempt (fun _ => i) m.controlState
  match ran.result with
  | none => some ⟨m,[],false,ran.operations+12⟩
  | some done => some ⟨controlFrom m done.state,done.events,true,ran.operations+12⟩

private theorem controlExec_eq {C : ℕ} (i : Instruction C) (m : Machine C) (safe : ControlInstruction i) :
    AddressedCachedController.tick (fun _ => i) m=controlExec i m := by
  cases i <;> first | rfl | exact False.elim safe

set_option maxHeartbeats 700000 in
private theorem control_spec {C : ℕ} (i : Instruction C) (m : Machine C) (s : BitState C)
    (rel : Represents m s) (safe : ControlInstruction i) :
    Refines (AddressedCachedController.tick (fun _ => i) m) m s
      (ImmutableReferenceSimulation.tick (fun _ => i) s) := by
  rw [controlExec_eq i m safe]
  cases i with
  | halt => exact stop_control m s _ rel
  | move dst src next =>
    let new := EncodedSequenceAccess.copyBits (s.registers.get src)
    let result : ImmutableReferenceSimulation.Result Bits C :=
      ⟨{s with registers:=s.registers.set dst new.1,pc:=next},[],new.2+controlCost C⟩
    have actual : controlExec (.move dst src next) m =
        some ⟨controlFrom m result.state,result.events,true,result.cost+12⟩ := by
      simp only [controlExec,ImmutableReferenceTerminal.attempt,Machine.controlState,
        rel.registers,rel.stack,ImmutableReferenceTerminal.success,controlFrom,result,new]
    rw [actual]
    exact step_control m s result rel rfl rfl rfl
  | call entry continuation dst =>
    let saved := copyRegisters s.registers
    let result : ImmutableReferenceSimulation.Result Bits C :=
      ⟨{s with registers:=saved.1,stack:=⟨continuation,dst,saved.1⟩::s.stack,pc:=entry},[],
        saved.2+saved.2+controlCost C⟩
    have actual : controlExec (.call entry continuation dst) m =
        some ⟨controlFrom m result.state,result.events,true,result.cost+12⟩ := by
      simp only [controlExec,ImmutableReferenceTerminal.attempt,Machine.controlState,
        rel.registers,rel.stack,ImmutableReferenceTerminal.success,controlFrom,result,saved]
    rw [actual]
    exact step_control m s result rel rfl rfl rfl
  | ret src =>
    cases stack : s.stack with
    | nil =>
      have prior : m.stack=[] := rel.stack.trans stack
      have actual : controlExec (.ret src) m=some ⟨m,[],false,controlCost C+12⟩ := by
        simp only [controlExec,ImmutableReferenceTerminal.attempt,Machine.controlState,prior,ImmutableReferenceTerminal.stopped]
      rw [actual]
      simp only [ImmutableReferenceSimulation.tick,stack]
      exact stop_control m s _ rel
    | cons frame tail =>
      have prior : m.stack=frame::tail := rel.stack.trans stack
      let saved := copyRegisters frame.saved
      let value := EncodedSequenceAccess.copyBits (s.registers.get src)
      let result : ImmutableReferenceSimulation.Result Bits C :=
        ⟨{s with registers:=saved.1.set frame.destination value.1,stack:=tail,pc:=frame.continuation},[],
          saved.2+value.2+controlCost C⟩
      have actual : controlExec (.ret src) m =
          some ⟨controlFrom m result.state,result.events,true,result.cost+12⟩ := by
        simp only [controlExec,ImmutableReferenceTerminal.attempt,Machine.controlState,
          prior,rel.registers,ImmutableReferenceTerminal.success,controlFrom,result,saved,value]
      rw [actual]
      simp only [ImmutableReferenceSimulation.tick,stack]
      exact step_control m s result rel rfl rfl rfl
  | make | branch | field | request | emit => exact False.elim safe

private theorem request_spec {C : ℕ} (m : Machine C) (s : BitState C)
    (dst : Reg) (next : Fin C) (rel : Represents m s) :
    let bit := m.physical.source.headD false
    let consumed := {m with physical:={m.physical with source:=m.physical.source.tail}}
    Refines (allocateStep consumed dst (.flag bit) next [.request bit]) m s
      (some (allocate {s with source:=s.source.tail} dst (.flag (s.source.headD false)) next [.request (s.source.headD false)])) := by
  let consumed := {m with physical:={m.physical with source:=m.physical.source.tail}}
  let model := {s with source:=s.source.tail}
  have nextStore : RepresentsStore consumed.physical consumed.base model.heap := by
    obtain ⟨typed,legacy,cache,ready,same,stored,heap⟩ := rel.store
    exact ⟨typed,legacy,cache,⟨ready.fits,ready.extent,ready.trie⟩,same,stored,heap⟩
  have nextRelation : Represents consumed model := ⟨nextStore,rel.dense,rel.next,rel.registers,rel.stack,
    rel.pc,congrArg List.tail rel.tape⟩
  dsimp only
  rw [show m.physical.source.headD false=s.source.headD false from congrArg (fun tape => tape.headD false) rel.tape]
  obtain ⟨step,extra,actual,agrees,heap⟩ := allocateStep_spec consumed model dst (.flag (s.source.headD false))
    next [.request (s.source.headD false)] nextRelation
  exact ⟨step,extra,actual,agrees,heap⟩

set_option maxHeartbeats 900000 in
theorem tick_spec {C : ℕ} (p : Program C) (m : Machine C) (s : BitState C) (rel : Represents m s) :
    Refines (tick p m) m s (ImmutableReferenceSimulation.tick p s) := by
  cases opcode : p s.pc with
  | branch src nil onFalse onTrue pair =>
    simpa only [tick,rel.pc,opcode] using readStep_spec p m s (.branch src nil onFalse onTrue pair) rel opcode
  | field dst src right next =>
    simpa only [tick,rel.pc,opcode] using readStep_spec p m s (.field dst src right next) rel opcode
  | emit src next =>
    simpa only [tick,rel.pc,opcode] using readStep_spec p m s (.emit src next) rel opcode
  | make dst recipe next =>
    simp only [tick,rel.pc,opcode,rel.registers,ImmutableReferenceSimulation.tick]
    exact allocateStep_spec m s dst (recipe.cell s.registers) next [] rel
  | request dst next =>
    simpa only [tick,rel.pc,opcode,ImmutableReferenceSimulation.tick] using request_spec m s dst next rel
  | move dst src next =>
    simpa only [tick,rel.pc,opcode,ImmutableReferenceSimulation.tick] using
      control_spec (.move dst src next) m s rel trivial
  | call entry continuation dst =>
    simpa only [tick,rel.pc,opcode,ImmutableReferenceSimulation.tick] using
      control_spec (.call entry continuation dst) m s rel trivial
  | ret src =>
    simpa only [tick,rel.pc,opcode,ImmutableReferenceSimulation.tick] using control_spec (.ret src) m s rel trivial
  | halt =>
    simpa only [tick,rel.pc,opcode,ImmutableReferenceSimulation.tick] using control_spec .halt m s rel trivial

end DirectedFlowCutGap.AddressedCompactController
