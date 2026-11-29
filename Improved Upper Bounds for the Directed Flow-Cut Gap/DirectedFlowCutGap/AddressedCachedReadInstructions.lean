import DirectedFlowCutGap.AddressedCachedCellRead

/-! Branch, field and emit instructions use the same represented cache read.
The resulting decoded registers, next instruction and events match tick. -/
namespace DirectedFlowCutGap.AddressedCachedReadInstructions

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PayloadTrieReadProgram (Trie)
open ReusableAddressedHeap (Fits)

inductive Command (C : ℕ) where
  | branch (source : Reg) (nil onFalse onTrue pair : Fin C)
  | field (destination source : Reg) (right : Bool) (next : Fin C)
  | emit (source : Reg) (next : Fin C)

def Command.source {C : ℕ} : Command C → Reg
  | .branch source .. | .field _ source .. | .emit source .. => source

def Command.instruction {C : ℕ} : Command C → Instruction C
  | .branch source nil onFalse onTrue pair => .branch source nil onFalse onTrue pair
  | .field destination source right next => .field destination source right next
  | .emit source next => .emit source next

structure Transition (C : ℕ) where
  registers : Registers Bits
  pc : Fin C
  events : List Event

def observe {C : ℕ} (r : ImmutableReferenceSimulation.Result Bits C) : Transition C :=
  ⟨r.state.registers,r.state.pc,r.events⟩

def control {C : ℕ} (command : Command C) (registers : Registers Bits)
    (cell : Option (Cell Bits)) : Option (Transition C) × ℕ :=
  match command,cell with
  | .branch _ nil onFalse onTrue pair,some item =>
    (some ⟨registers,tagBranch nil onFalse onTrue pair item,[]⟩,controlCost C)
  | .field destination _ right next,some (.pair a b) =>
    let bits := EncodedSequenceAccess.copyBits (if right then b else a)
    (some ⟨registers.set destination bits.1,next,[]⟩,bits.2+controlCost C)
  | .emit _ next,some (.flag bit) => (some ⟨registers,next,[.emit bit]⟩,controlCost C)
  | _,_ => (none,controlCost C)

structure Execution (C H : ℕ) where
  heap : BitState H
  control : Option (Transition C)
  operations : ℕ

def execute {C H : ℕ} (command : Command C) (prior : BitState H) (root : Reg)
    (base : Bits) (registers : Registers Bits) : Option (Execution C H) := do
  let got ← AddressedCachedCellRead.read prior root base (registers.get command.source)
  let after := control command registers got.cell
  return ⟨got.state,after.1,got.operations+after.2+12⟩

theorem control_exact {C : ℕ} (p : Program C) (s : BitState C) (command : Command C)
    (opcode : p s.pc = command.instruction) :
    (control command s.registers (lookup (s.registers.get command.source) s.heap).1).1 =
      (tick p s).map observe := by
  cases command with
  | branch src nil onFalse onTrue pair =>
    simp only [Command.source,Command.instruction] at opcode ⊢
    simp only [tick,opcode,copiedWord]
    cases loaded : (lookup (s.registers.get src) s.heap).1 <;> rfl
  | field dst src right next =>
    simp only [Command.source,Command.instruction] at opcode ⊢
    simp only [tick,opcode,copiedWord]
    cases loaded : (lookup (s.registers.get src) s.heap).1 with
    | none => rfl
    | some cell => cases cell <;> simp [control,observe]
  | emit src next =>
    simp only [Command.source,Command.instruction] at opcode ⊢
    simp only [tick,opcode,copiedWord]
    cases loaded : (lookup (s.registers.get src) s.heap).1 with
    | none => rfl
    | some cell => cases cell <;> rfl

theorem control_paid {C B : ℕ} (cmd : Command C) (registers : Registers Bits)
    (cell : Option (Cell Bits)) (fits : ∀ item, cell = some item → item.Bounded B) :
    (control cmd registers cell).2 ≤ 4*B+1+controlCost C := by
  cases cell with
  | none => cases cmd <;> simp [control]
  | some item =>
    have bounded := fits item rfl
    cases cmd with
    | branch => cases item <;> simp [control]
    | emit => cases item <;> simp [control]
    | field dst src right next =>
      cases item with
      | nil | flag => simp [control]
      | pair a b =>
        rcases bounded with ⟨aWidth,bWidth⟩
        cases right <;> simp [control] <;> omega

/-- The fields of the logical state that a read instruction leaves alone. -/
theorem step_frame {C : ℕ} (p : Program C) (s : BitState C) (cmd : Command C)
    (current : p s.pc = cmd.instruction) {result : Result Bits C} (ran : tick p s = some result) :
    result.state.heap = s.heap ∧ result.state.next = s.next ∧
      result.state.stack = s.stack ∧ result.state.source = s.source := by
  cases cmd with
  | branch src n f t pair =>
    simp only [Command.instruction,tick,current,copiedWord] at ran
    cases found : (lookup (s.registers.get src) s.heap).1 with
    | none => simp [found] at ran
    | some item => simp only [found,Option.some.injEq] at ran; subst result; exact ⟨rfl,rfl,rfl,rfl⟩
  | field dst src right next =>
    simp only [Command.instruction,tick,current,copiedWord] at ran
    cases found : (lookup (s.registers.get src) s.heap).1 with
    | none => simp [found] at ran
    | some item =>
      cases item <;> simp only [found,Option.some.injEq,reduceCtorEq] at ran
      subst result
      exact ⟨rfl,rfl,rfl,rfl⟩
  | emit src next =>
    simp only [Command.instruction,tick,current,copiedWord] at ran
    cases found : (lookup (s.registers.get src) s.heap).1 with
    | none => simp [found] at ran
    | some item =>
      cases item <;> simp only [found,Option.some.injEq,reduceCtorEq] at ran
      subst result
      exact ⟨rfl,rfl,rfl,rfl⟩

/-- Reading the live physical cache is a refinement of all three read
instructions. On success both events and decoded registers match the
original machine. A failed lookup has the same stopped outcome. -/
theorem step {C H B : ℕ} (p : Program C) (s : BitState C) (cmd : Command C)
    (prior : BitState H) (root : Reg) (base : Bits) (typed : BinaryPayloadTrie.Store)
    (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (valid : Fits prior) (trie : Trie (eraseState prior).heap ((eraseState prior).registers.get root) typed.tree)
    (same : typed.Represents legacy) (layout : AddressedCachedHeapAppend.Represents cache legacy (value base))
    (original : s.heap = cache.cells.toList) (logicalWidth : ImmutableReferenceSimulation.Heap.Bounded B s.heap)
    (current : p s.pc = cmd.instruction) :
    ∃ result extra, execute cmd prior root base s.registers = some result ∧
      result.control = (tick p s).map observe ∧
      result.heap.heap = prior.heap++extra ∧ result.heap.registers = prior.registers ∧
      result.heap.stack = prior.stack ∧ result.heap.source = prior.source ∧ Fits result.heap ∧
      Trie (eraseState result.heap).heap ((eraseState prior).registers.get root) typed.tree ∧
      extra.length ≤ 4*AddressedCachedCellRead.keyWidth base (s.registers.get cmd.source)+2 ∧
      result.operations ≤ AddressedCachedCellRead.budget prior.heap.length base (s.registers.get cmd.source)+
        4*B+13+controlCost C := by
  obtain ⟨stored,extra,ran,decoded,heap,registers,stack,tape,fits,kept,space,fee⟩ :=
    AddressedCachedCellRead.read_spec prior root base (s.registers.get cmd.source) typed legacy cache valid trie same layout
  let acted := control cmd s.registers stored.cell
  have sameCell : (lookup (s.registers.get cmd.source) s.heap).1 = stored.cell := by
    rw [lookup_value,original,decoded]
    simp
  have behavior := control_exact p s cmd current
  rw [sameCell] at behavior
  have rate := control_paid cmd s.registers stored.cell
    (fun item found => lookup_bounded logicalWidth (sameCell.trans found))
  refine ⟨⟨stored.state,acted.1,stored.operations+acted.2+12⟩,extra,?_,behavior,
    heap,registers,stack,tape,fits,kept,space,?_⟩
  · simp [execute,ran,acted]
  · change stored.operations+acted.2+12 ≤ _
    change acted.2 ≤ _ at rate
    omega

end DirectedFlowCutGap.AddressedCachedReadInstructions
