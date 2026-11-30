import DirectedFlowCutGap.AddressedCompactAllocationResources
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

/-- A bound on the exact stored extent digits, independent of the size of
the underlying addressed heap. -/
def ExtentWidth {C : ℕ} (m : Machine C) (width : ℕ) : Prop :=
  ∃ digits, BooleanTableRead.BoolList (eraseState m.physical).heap
    (eraseState m.physical).registers.d digits ∧ digits.length ≤ width

def allocationWidth (E H B : ℕ) : ℕ := E+B+8*H*(B+1)+42*H*(H+1)

private theorem allocation_operands {H B E : ℕ} (cache : CachedReferenceHeap.Store)
    (cells : cache.cells.size ≤ H) (bounded : Heap.Bounded B cache.cells.toList) :
    let W := allocationWidth E H B
    E ≤ W ∧ B ≤ W ∧ (cache.cellPrefix[cache.cells.size]?.getD 0).size ≤ W ∧
      (cache.countPrefix[cache.cells.size]?.getD 0).size ≤ W := by
  let n := cache.cells.size
  have payload := (BinaryNaturalOperations.size_le_self (cache.cellPrefix[n]?.getD 0)).trans
    (CachedHeapWidths.payload_counter cache B n bounded le_rfl)
  have payloadCap : n*(8*(B+1)) ≤ 8*H*(B+1) := by
    calc
      _ ≤ H*(8*(B+1)) := Nat.mul_le_mul_right _ cells
      _ = _ := by ring
  have address := (BinaryNaturalOperations.size_le_self (cache.countPrefix[n]?.getD 0)).trans
    (CachedHeapWidths.address_counter cache n le_rfl)
  have index : n.size ≤ H := (BinaryNaturalOperations.size_le_self n).trans cells
  have addressCap := Nat.mul_le_mul (Nat.mul_le_mul_left 42 cells) (Nat.add_le_add_right index 1)
  unfold allocationWidth
  exact ⟨by omega,by omega,payload.trans (payloadCap.trans (by omega)),
    address.trans (addressCap.trans (by omega))⟩

set_option maxHeartbeats 1200000 in
private theorem allocateStep_metered {C H B E : ℕ} (m : Machine C) (s : BitState C)
    (dst : Reg) (cell : Cell Bits) (next : Fin C) (events : List Event) (rel : Represents m s)
    (logical : s.Bounded H B) (element : cell.Bounded B) (oldWidth : ExtentWidth m E) :
    let W := allocationWidth E H B
    ∃ actual extra,
      allocateStep m dst cell next events=some actual ∧
      actual.state.physical.heap=m.physical.heap++extra ∧
      extra.length ≤ AddressedCompactAllocationResources.cells W ∧
      actual.state.physical.stack.length=m.physical.stack.length ∧ actual.state.base=m.base ∧
      ExtentWidth actual.state (E+3) ∧
      actual.operations ≤ AddressedCompactAllocationResources.work m.physical.heap.length
        m.physical.records m.next.length W+16*(B+1)+controlCost C+12 := by
  let W := allocationWidth E H B
  obtain ⟨typed,legacy,cache,ready,same,packed,cacheHeap⟩ := rel.store
  have size : value m.next=cache.cells.size := by
    rw [rel.next,rel.dense,cacheHeap,Array.length_toList]
  have capacity : cache.cells.size ≤ H := by
    have h := logical.1
    unfold State.records at h
    rw [cacheHeap,Array.length_toList] at h
    omega
  have validHeap : Heap.Bounded B cache.cells.toList := cacheHeap ▸ logical.2.2.1
  obtain ⟨enoughE,enoughB,paid,counted⟩ := allocation_operands (E:=E) cache capacity validHeap
  obtain ⟨raw,priorExtent,extentSize⟩ := oldWidth
  have old : typed.next.length ≤ E := (AddressedStoredWordBounds.unique ready.extent priorExtent).symm ▸ extentSize
  have nextWidth : m.next.length ≤ B := by rw [rel.next]; exact logical.2.1
  have elementFits : cell.Bounded W := element.mono enoughB
  obtain ⟨got,_,updated,extra,ran,ready',_,_,heap,cells,frames,_,extent,fee⟩ :=
    AddressedCompactAllocationResources.append_bounds m.physical typed legacy cache (value m.base)
      m.next cell W ready same packed size (old.trans enoughE) (nextWidth.trans enoughB) paid counted elementFits
  let address := EncodedSequenceAccess.copyBits m.next
  let extent' := increment true m.next
  let state : Machine C := {m with physical:=got.state,next:=extent'.1,registers:=m.registers.set dst address.1,pc:=next}
  let out : Step C := ⟨state,events,true,got.operations+address.2+extent'.2+controlCost C+12⟩
  have copied : address.2 ≤ 4*B+1 := by
    change (EncodedSequenceAccess.copyBits m.next).2 ≤ _
    rw [copiedWordCost]
    omega
  have added : extent'.2 ≤ 8*(B+1) := (increment_spec true m.next).2.2.trans (by omega)
  refine ⟨out,extra,?_,heap,cells,frames,rfl,⟨updated.next,ready'.extent,by omega⟩,?_⟩
  · simp only [allocateStep,ran,Option.map_some,out,state,address,extent']
  · change got.operations+address.2+extent'.2+controlCost C+12 ≤
      AddressedCompactAllocationResources.work m.physical.heap.length m.physical.records m.next.length W+
        16*(B+1)+controlCost C+12
    omega

def readKeyWidth (base B : ℕ) : ℕ := base+3*B+3

def readerWork (h base B : ℕ) : ℕ :=
  let W := readKeyWidth base B
  16*(2*B+1)+96*(W+2)+5+AddressedCompactReadback.queryBudget h W+8*h+18

private theorem readWork_le {h base B : ℕ} {rawBase length index : Bits}
    (fitsBase : rawBase.length ≤ base) (fitsLength : length.length ≤ B) (fitsIndex : index.length ≤ B) :
    AddressedCompactCellRead.budget h rawBase length index ≤ readerWork h base B := by
  dsimp only [AddressedCompactCellRead.budget,readerWork,readKeyWidth,AddressedCompactCellRead.keyWidth,
    AddressedCompactReadback.queryBudget,AddressedCachedHeapReadback.readBudget,
    ImmutableReferenceTerminal.completeBound,ImmutableReferenceSimulation.stepBound,ImmutableReferenceSimulation.runBound]
  have sum : index.length+length.length ≤ 2*B := by omega
  gcongr

set_option maxHeartbeats 1250000 in
private theorem readStep_metered {C H B E A : ℕ} (cmd : Command C) (m : Machine C) (s : BitState C)
    (rel : Represents m s) (logical : s.Bounded H B) (oldWidth : ExtentWidth m E) (base : m.base.length ≤ A) :
    ∃ actual extra,
      readStep cmd m=some actual ∧
      actual.state.physical.heap=m.physical.heap++extra ∧ extra.length ≤ 2*readKeyWidth A B+1 ∧
      actual.state.physical.stack.length=m.physical.stack.length ∧ actual.state.base=m.base ∧
      ExtentWidth actual.state E ∧
      actual.operations ≤ readerWork m.physical.heap.length A B+4*B+1+controlCost C+12 := by
  obtain ⟨typed,legacy,cache,ready,same,packed,cacheHeap⟩ := rel.store
  have size : value m.next=cache.cells.size := by rw [rel.next,rel.dense,cacheHeap,Array.length_toList]
  let index := m.registers.get cmd.source
  have indexWidth : index.length ≤ B := by
    unfold index
    rw [rel.registers]
    exact Registers.get_all logical.2.2.2.1 cmd.source
  have len : m.next.length ≤ B := by rw [rel.next]; exact logical.2.1
  obtain ⟨got,fresh,ran,cell,reached,heap,space,_,stack,_,fee⟩ :=
    AddressedCompactCellRead.read_spec m.physical typed legacy cache (value m.base) m.base m.next
      index ready same packed rfl size
  have sameCell : got.cell=(lookup (s.registers.get cmd.source) s.heap).1 := by
    rw [cell,lookup_value,cacheHeap,Array.getElem?_toList]
    dsimp only [index]
    rw [rel.registers]
  have cellFits (item : Cell Bits) (seen : got.cell=some item) : item.Bounded B := by
    cases item with
    | nil => trivial
    | flag b => trivial
    | pair a b => exact lookup_bounded logical.2.2.1 (sameCell.symm.trans seen)
  let after := control cmd m.registers got.cell
  let cost := got.operations+after.2+12
  let out : Step C := match after.1 with
    | none => ⟨{m with physical:=got.state},[],false,cost⟩
    | some moved => ⟨{m with physical:=got.state,registers:=moved.registers,pc:=moved.pc},moved.events,true,cost⟩
  have observed : readStep cmd m=some out := by simp only [readStep,ran,Option.map_some,out,cost,after,index]
  have keep : out.state.physical=got.state ∧ out.state.base=m.base ∧ out.operations=cost := by
    cases active : after.1 <;> simp only [out,active,and_self]
  obtain ⟨extent,stored,width⟩ := oldWidth
  have ext : typed.next.length ≤ E := (AddressedStoredWordBounds.unique ready.extent stored).symm ▸ width
  have paid := fee.trans (readWork_le base len indexWidth)
  have transition := AddressedCachedReadInstructions.control_paid cmd m.registers got.cell cellFits
  have expansion : fresh.length ≤ 2*readKeyWidth A B+1 := by
    unfold AddressedCompactCellRead.keyWidth at space
    unfold readKeyWidth
    omega
  refine ⟨out,fresh,observed,?_,expansion,?_,keep.2.1,?_,?_⟩
  · rw [keep.1,heap]
  · rw [keep.1,stack]
  · exact ⟨typed.next,keep.1.symm ▸ reached.extent,ext⟩
  · rw [keep.2.2]
    unfold cost
    change after.2 ≤ 4*B+1+controlCost C at transition
    omega

set_option maxHeartbeats 850000 in
private theorem controlExec_metered {C B : ℕ} (i : Instruction C) (m : Machine C)
    (registers : m.registers.All (fun a => a.length ≤ B))
    (frames : ∀ frame ∈ m.stack, frame.saved.All (fun a => a.length ≤ B)) (safe : ControlInstruction i) :
    ∃ actual, controlExec i m=some actual ∧ actual.state.physical=m.physical ∧ actual.state.base=m.base ∧
      actual.operations ≤ 44*(B+1)+controlCost C+12 := by
  cases i with
  | halt =>
    exact ⟨⟨m,[],false,controlCost C+12⟩,rfl,rfl,rfl,by change controlCost C+12 ≤ _; omega⟩
  | move dst src pc =>
    let value := EncodedSequenceAccess.copyBits (m.registers.get src)
    let state : Machine C := {m with registers:=m.registers.set dst value.1,pc:=pc}
    let out : Step C := ⟨state,[],true,value.2+controlCost C+12⟩
    refine ⟨out,rfl,rfl,rfl,?_⟩
    have width := Registers.get_all registers src
    change (m.registers.get src).length ≤ B at width
    change (EncodedSequenceAccess.copyBits (m.registers.get src)).2+controlCost C+12 ≤ _
    rw [copiedWordCost]
    omega
  | call entry continuation dst =>
    let saved := copyRegisters m.registers
    let state : Machine C := {m with registers:=saved.1,stack:=⟨continuation,dst,saved.1⟩::m.stack,pc:=entry}
    let out : Step C := ⟨state,[],true,saved.2+saved.2+controlCost C+12⟩
    refine ⟨out,rfl,rfl,rfl,?_⟩
    have fee : saved.2 ≤ 20*(B+1) := copyRegisters_bound registers
    change saved.2+saved.2+controlCost C+12 ≤ _
    omega
  | ret src =>
    cases found : m.stack with
    | nil =>
      refine ⟨⟨m,[],false,controlCost C+12⟩,?_,rfl,rfl,by change controlCost C+12 ≤ _; omega⟩
      simp only [controlExec,ImmutableReferenceTerminal.attempt,Machine.controlState,found,ImmutableReferenceTerminal.stopped]
    | cons frame tail =>
      let saved := copyRegisters frame.saved
      let value := EncodedSequenceAccess.copyBits (m.registers.get src)
      let state : Machine C := {m with registers:=saved.1.set frame.destination value.1,stack:=tail,pc:=frame.continuation}
      let out : Step C := ⟨state,[],true,saved.2+value.2+controlCost C+12⟩
      refine ⟨out,?_,rfl,rfl,?_⟩
      · simp only [controlExec,ImmutableReferenceTerminal.attempt,Machine.controlState,found,ImmutableReferenceTerminal.success,
          controlFrom,out,state,saved,value]
      · have onStack := frames frame (by rw [found]; exact List.mem_cons_self)
        have fee : saved.2 ≤ 20*(B+1) := copyRegisters_bound onStack
        have width := Registers.get_all registers src
        change saved.2+(EncodedSequenceAccess.copyBits (m.registers.get src)).2+controlCost C+12 ≤ _
        rw [copiedWordCost]
        omega
  | make | branch | field | request | emit => exact False.elim safe

def stepCells (base E H B : ℕ) : ℕ :=
  AddressedCompactAllocationResources.cells (allocationWidth E H B)+2*readKeyWidth base B+1

def stepWork (C physical base E H B : ℕ) : ℕ :=
  AddressedCompactAllocationResources.work physical physical B (allocationWidth E H B)+
    readerWork physical base B+100*(B+1)+controlCost C+32

private theorem work_mono_inputs {h h' R R' B B' W : ℕ}
    (heap : h ≤ h') (records : R ≤ R') (bits : B ≤ B') :
    AddressedCompactAllocationResources.work h R B W ≤ AddressedCompactAllocationResources.work h' R' B' W := by
  dsimp only [AddressedCompactAllocationResources.work,AddressedCompactReadback.operandBudget,
    AddressedRetainedExtent.budget,AddressedCompactScriptResources.appendBudget,
    AddressedCompactReadback.queryBudget,AddressedCachedHeapReadback.readBudget,
    ImmutableReferenceTerminal.completeBound,ImmutableReferenceSimulation.stepBound,ImmutableReferenceSimulation.runBound]
  gcongr

private theorem reader_mono {h h' base B : ℕ} (heap : h ≤ h') : readerWork h base B ≤ readerWork h' base B := by
  dsimp only [readerWork,AddressedCompactReadback.queryBudget,AddressedCachedHeapReadback.readBudget,
    ImmutableReferenceTerminal.completeBound,ImmutableReferenceSimulation.stepBound,ImmutableReferenceSimulation.runBound]
  gcongr

theorem ExtentWidth.mono {C E E' : ℕ} {m : Machine C} (old : ExtentWidth m E) (enough : E ≤ E') :
    ExtentWidth m E' := by
  obtain ⟨word,stored,width⟩ := old
  exact ⟨word,stored,width.trans enough⟩

private theorem records_extension {C : ℕ} (prior after : BitState C) (extra : Heap)
    (heap : after.heap=prior.heap++extra) (frames : after.stack.length=prior.stack.length) :
    after.records=prior.records+extra.length := by
  unfold State.records
  rw [heap,List.length_append,frames]
  omega

def StepBudgeted {C : ℕ} (prior : Machine C) (result : Option (Step C)) (P A E H B : ℕ) : Prop :=
  ∃ out, result=some out ∧ out.state.base=prior.base ∧ ExtentWidth out.state (E+3) ∧
    out.state.physical.records ≤ prior.physical.records+stepCells A E H B ∧
    out.operations ≤ stepWork C P A E H B

set_option maxHeartbeats 1250000 in
private theorem with_read_budget {C P A E H B : ℕ} (cmd : Command C) (m : Machine C) (s : BitState C)
    (related : Represents m s) (bounded : s.Bounded H B) (extent : ExtentWidth m E)
    (base : m.base.length ≤ A) (records : m.physical.records ≤ P) :
    StepBudgeted m (readStep cmd m) P A E H B := by
  obtain ⟨found,extra,ran,heap,cells,frames,unchanged,width,paid⟩ :=
    readStep_metered cmd m s related bounded extent base
  have physical := records_extension m.physical found.state.physical extra heap frames
  have heapBound : m.physical.heap.length ≤ P := by unfold State.records at records; omega
  have read := reader_mono (base:=A) (B:=B) heapBound
  refine ⟨found,ran,unchanged,width.mono (Nat.le_add_right _ _),?_,?_⟩
  · rw [physical]
    unfold stepCells
    omega
  · unfold stepWork
    omega

set_option maxHeartbeats 1250000 in
private theorem with_allocation_budget {C P A E H B : ℕ} (m : Machine C) (s : BitState C) (dst : Reg)
    (cell : Cell Bits) (next : Fin C) (events : List Event) (related : Represents m s)
    (bounded : s.Bounded H B) (element : cell.Bounded B) (extent : ExtentWidth m E)
    (records : m.physical.records ≤ P) :
    StepBudgeted m (allocateStep m dst cell next events) P A E H B := by
  obtain ⟨found,extra,ran,heap,cells,frames,unchanged,width,paid⟩ :=
    allocateStep_metered m s dst cell next events related bounded element extent
  have physical := records_extension m.physical found.state.physical extra heap frames
  have heapBound : m.physical.heap.length ≤ P := by unfold State.records at records; omega
  have len : m.next.length ≤ B := by rw [related.next]; exact bounded.2.1
  have common := work_mono_inputs (W:=allocationWidth E H B) heapBound records len
  refine ⟨found,ran,unchanged,width,?_,?_⟩
  · rw [physical]
    unfold stepCells
    omega
  · unfold stepWork
    omega

private theorem with_control_budget {C P A E H B : ℕ} (instruction : Instruction C) (m : Machine C) (s : BitState C)
    (related : Represents m s) (bounded : s.Bounded H B) (extent : ExtentWidth m E) (safe : ControlInstruction instruction) :
    StepBudgeted m (AddressedCachedController.tick (fun _ => instruction) m) P A E H B := by
  have registers : m.registers.All (fun a => a.length ≤ B) := related.registers.symm ▸ bounded.2.2.2.1
  have frames : ∀ frame ∈ m.stack, frame.saved.All (fun a => a.length ≤ B) :=
    related.stack.symm ▸ bounded.2.2.2.2
  obtain ⟨found,ran,physical,base,paid⟩ := controlExec_metered instruction m registers frames safe
  have old := extent.mono (Nat.le_add_right E 3)
  rw [controlExec_eq instruction m safe]
  refine ⟨found,ran,base,?_,?_,?_⟩
  · unfold ExtentWidth at old ⊢
    rw [physical]
    exact old
  · rw [physical]
    exact Nat.le_add_right _ _
  · unfold stepWork
    omega

set_option maxHeartbeats 1400000 in
theorem tick_metered {C P A E H B : ℕ} (p : Program C) (m : Machine C) (s : BitState C)
    (related : Represents m s) (bounded : s.Bounded H B) (extent : ExtentWidth m E)
    (base : m.base.length ≤ A) (records : m.physical.records ≤ P) :
    StepBudgeted m (tick p m) P A E H B := by
  cases opcode : p s.pc with
  | branch src nil onFalse onTrue pair =>
    simpa only [tick,related.pc,opcode] using
      with_read_budget (.branch src nil onFalse onTrue pair) m s related bounded extent base records
  | field dst src right next =>
    simpa only [tick,related.pc,opcode] using with_read_budget (.field dst src right next) m s related bounded extent base records
  | emit src next =>
    simpa only [tick,related.pc,opcode] using with_read_budget (.emit src next) m s related bounded extent base records
  | make dst recipe next =>
    have fits : (recipe.cell m.registers).Bounded B := by
      rw [related.registers]
      exact Recipe.bounded bounded.2.2.2.1 recipe
    simpa only [tick,related.pc,opcode] using
      with_allocation_budget (A:=A) m s dst (recipe.cell m.registers) next [] related bounded fits extent records
  | request dst next =>
    let bit := m.physical.source.headD false
    let consumed := {m with physical:={m.physical with source:=m.physical.source.tail}}
    let model := {s with source:=s.source.tail}
    have store : RepresentsStore consumed.physical consumed.base model.heap := by
      obtain ⟨typed,legacy,cache,ready,same,stored,heap⟩ := related.store
      exact ⟨typed,legacy,cache,⟨ready.fits,ready.extent,ready.trie⟩,same,stored,heap⟩
    have nextRelation : Represents consumed model := ⟨store,related.dense,related.next,related.registers,related.stack,
      related.pc,congrArg List.tail related.tape⟩
    have measured : StepBudgeted consumed (allocateStep consumed dst (.flag bit) next [.request bit]) P A E H B :=
      with_allocation_budget consumed model dst (.flag bit) next [.request bit] nextRelation bounded trivial extent records
    have chosen : p m.pc=.request dst next := related.pc ▸ opcode
    simp only [tick,chosen]
    exact measured
  | move dst src next =>
    simpa only [tick,related.pc,opcode] using with_control_budget (.move dst src next) m s related bounded extent trivial
  | call entry continuation dst =>
    simpa only [tick,related.pc,opcode] using with_control_budget (.call entry continuation dst) m s related bounded extent trivial
  | ret src =>
    simpa only [tick,related.pc,opcode] using with_control_budget (.ret src) m s related bounded extent trivial
  | halt =>
    simpa only [tick,related.pc,opcode] using with_control_budget .halt m s related bounded extent trivial

theorem stepCells_mono {A A' E E' H H' B B' : ℕ}
    (base : A≤A') (extent : E≤E') (nodes : H≤H') (width : B≤B') :
    stepCells A E H B ≤ stepCells A' E' H' B' := by
  dsimp only [stepCells,AddressedCompactAllocationResources.cells,AddressedCompactScriptResources.layoutBudget,
    AddressedCompactScriptResources.wordCap,allocationWidth,readKeyWidth]
  gcongr

theorem stepWork_mono {C P P' A A' E E' H H' B B' : ℕ}
    (physical : P≤P') (base : A≤A') (extent : E≤E') (nodes : H≤H') (width : B≤B') :
    stepWork C P A E H B ≤ stepWork C P' A' E' H' B' := by
  dsimp only [stepWork,AddressedCompactAllocationResources.work,AddressedCompactReadback.operandBudget,
    AddressedRetainedExtent.budget,AddressedCompactScriptResources.appendBudget,
    AddressedCompactReadback.queryBudget,AddressedCachedHeapReadback.readBudget,
    AddressedCompactScriptResources.wordCap,AddressedCompactScriptResources.generationBudget,
    AddressedCompactScriptResources.fuelBudget,AddressedCachedHeapOperands.scalarBudget,allocationWidth,
    readerWork,readKeyWidth,ImmutableReferenceTerminal.completeBound,ImmutableReferenceSimulation.stepBound,
    ImmutableReferenceSimulation.runBound]
  gcongr

end DirectedFlowCutGap.AddressedCompactController
