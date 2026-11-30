import DirectedFlowCutGap.AddressedCompactController
import DirectedFlowCutGap.AddressedCompactRetainedAccess

/-! Carry the live physical prefix cache across compact instructions. The
public machine projection preserves all reached records and each paid step. -/
namespace DirectedFlowCutGap.AddressedCompactRetainedController

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open AddressedCachedReadInstructions (Command control)
open AddressedCompactRetainedAccess (readCell readCell_eq append append_eq)

structure Machine (C : ℕ) where
  physical : CachedReferenceExecution.FastState 244
  base : Bits
  next : Bits
  registers : Registers Bits
  stack : List (Frame Bits C)
  pc : Fin C

def Machine.freeze {C : ℕ} (m : Machine C) : AddressedCachedController.Machine C :=
  ⟨m.physical.freeze,m.base,m.next,m.registers,m.stack,m.pc⟩

def Machine.ofReference {C : ℕ} (m : AddressedCachedController.Machine C) : Machine C :=
  ⟨CachedReferenceExecution.FastState.ofReference m.physical,m.base,m.next,m.registers,m.stack,m.pc⟩

@[simp] theorem Machine.freeze_ofReference {C : ℕ} (m : AddressedCachedController.Machine C) :
    (Machine.ofReference m).freeze=m := by
  cases m
  simp only [Machine.freeze,Machine.ofReference,CachedReferenceExecution.freeze_ofReference]

structure Step (C : ℕ) where
  state : Machine C
  events : List Event
  advanced : Bool
  operations : ℕ

def Step.freeze {C : ℕ} (step : Step C) : AddressedCachedController.Step C :=
  ⟨step.state.freeze,step.events,step.advanced,step.operations⟩

private def readStep {C : ℕ} (cmd : Command C) (m : Machine C) : Option (Step C) :=
  (readCell m.physical m.base m.next (m.registers.get cmd.source)).map fun got =>
    let result := control cmd m.registers got.cell
    let fee := got.operations+result.2+12
    match result.1 with
    | none => ⟨{m with physical:=got.state},[],false,fee⟩
    | some moved => ⟨{m with physical:=got.state,registers:=moved.registers,pc:=moved.pc},moved.events,true,fee⟩

private theorem readStep_eq {C : ℕ} (cmd : Command C) (m : Machine C) :
    (readStep cmd m).map Step.freeze=AddressedCompactController.readStep cmd m.freeze := by
  unfold readStep AddressedCompactController.readStep
  change ((readCell m.physical m.base m.next (m.registers.get cmd.source)).map _).map Step.freeze=
    (AddressedCompactCellRead.read m.physical.freeze m.base m.next (m.registers.get cmd.source)).map _
  rw [← readCell_eq]
  simp only [Option.map_map]
  congr 1
  funext got
  cases seen : (control cmd m.registers got.cell).1 <;>
    simp [AddressedCompactRetainedAccess.CellResult.freeze,Machine.freeze,Step.freeze,seen]

private def allocateStep {C : ℕ} (m : Machine C) (dst : Reg) (cell : Cell Bits) (next : Fin C)
    (events : List Event) : Option (Step C) :=
  (append m.physical m.next cell).map fun got =>
    let address := EncodedSequenceAccess.copyBits m.next
    let extent := increment true m.next
    let output := {m with physical:=got.state,next:=extent.1,registers:=m.registers.set dst address.1,pc:=next}
    ⟨output,events,true,got.operations+address.2+extent.2+controlCost C+12⟩

private theorem allocateStep_eq {C : ℕ} (m : Machine C) (dst : Reg) (cell : Cell Bits) (next : Fin C)
    (events : List Event) : (allocateStep m dst cell next events).map Step.freeze=
      AddressedCompactController.allocateStep m.freeze dst cell next events := by
  unfold allocateStep AddressedCompactController.allocateStep
  change ((append m.physical m.next cell).map _).map Step.freeze=
    (AddressedCompactAllocation.append m.physical.freeze m.next cell).map _
  rw [← append_eq]
  simp only [Option.map_map]
  rfl

private def controlStep {C : ℕ} (i : Instruction C) (m : Machine C) : Option (Step C) :=
  let control : BitState C := ⟨[],m.next,m.registers,m.stack,m.pc,m.physical.source⟩
  let ran := ImmutableReferenceTerminal.attempt (fun _ => i) control
  match ran.result with
  | none => some ⟨m,[],false,ran.operations+12⟩
  | some done => some ⟨{m with registers:=done.state.registers,stack:=done.state.stack,pc:=done.state.pc},
      done.events,true,ran.operations+12⟩

private theorem controlStep_eq {C : ℕ} (i : Instruction C) (m : Machine C) :
    (controlStep i m).map Step.freeze =
      let ran := ImmutableReferenceTerminal.attempt (fun _ => i) m.freeze.controlState
      match ran.result with
      | none => some ⟨m.freeze,[],false,ran.operations+12⟩
      | some done => some ⟨{m.freeze with registers:=done.state.registers,stack:=done.state.stack,pc:=done.state.pc},
          done.events,true,ran.operations+12⟩ := by
  unfold controlStep
  have same : m.freeze.controlState=⟨[],m.next,m.registers,m.stack,m.pc,m.physical.source⟩ := rfl
  rw [same]
  dsimp only
  cases found : (ImmutableReferenceTerminal.attempt (fun _ => i)
      (⟨[],m.next,m.registers,m.stack,m.pc,m.physical.source⟩ : BitState C)).result <;>
    simp [Step.freeze,Machine.freeze]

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
  | .move dst src next => controlStep (.move dst src next) m
  | .call entry continuation dst => controlStep (.call entry continuation dst) m
  | .ret src => controlStep (.ret src) m
  | .halt => controlStep .halt m

theorem tick_eq {C : ℕ} (p : Program C) (m : Machine C) :
    (tick p m).map Step.freeze=AddressedCompactController.tick p m.freeze := by
  have pc : m.freeze.pc=m.pc := rfl
  cases instruction : p m.pc with
  | branch | field | emit =>
    simp only [tick,AddressedCompactController.tick,pc,instruction,readStep_eq]
  | make | request =>
    simp only [tick,AddressedCompactController.tick,pc,instruction,allocateStep_eq]
    rfl
  | move | call | ret | halt =>
    simp only [tick,AddressedCompactController.tick,pc,instruction]
    change (controlStep _ m).map Step.freeze=AddressedCachedController.tick _ m.freeze
    exact controlStep_eq _ m

end DirectedFlowCutGap.AddressedCompactRetainedController
