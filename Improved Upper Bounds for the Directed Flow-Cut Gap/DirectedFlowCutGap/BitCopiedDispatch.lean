import DirectedFlowCutGap.FastCopiedRecordCharges
import DirectedFlowCutGap.CachedHeapRecords
import DirectedFlowCutGap.BitRecordSequences
import DirectedFlowCutGap.CheckedDispatchWidths

/-! Realize the data movement of each register instruction,
including a binary copy of every traversed heap record and saved frame. -/
namespace DirectedFlowCutGap.BitCopiedDispatch

open DispatchCore

private def jump {slots : Nat} (state : State slots) (target : Fin slots)
    (effect : Option Event) : Step slots × Nat :=
  let pc := BitRecordCopies.label target
  (.advanced {state with pc := pc.1} effect,pc.2+1)

private theorem jump_value {slots : Nat} (state : State slots) (target : Fin slots)
    (effect : Option Event) :
    (jump state target effect).1 = .advanced {state with pc := target} effect := by
  simp only [jump,BitRecordCopies.label_value]

private def writeRegisters {slots : Nat} (state : State slots) (values : Registers)
    (target : Fin slots) (effect : Option Event) : Step slots × Nat :=
  let stored := BitRecordCopies.registers values
  let jumped := jump {state with registers := stored.1} target effect
  (jumped.1,stored.2+jumped.2)

private theorem writeRegisters_value {slots : Nat} (state : State slots) (values : Registers)
    (target : Fin slots) (effect : Option Event) :
    (writeRegisters state values target effect).1 =
      .advanced {state with registers := values,pc := target} effect := by
  simp only [writeRegisters,jump_value,BitRecordCopies.registers_value]

private def allocateCell {slots : Nat} (state : State slots) (destination : Register) (cell : Cell)
    (target : Fin slots) (effect : Option Event) : Step slots × Nat :=
  let stored := BitRecordSequences.append BitRecordCopies.cell state.heap cell
  let wrote := writeRegisters {state with heap := stored.1}
    (state.registers.set destination state.heap.size) target effect
  (wrote.1,stored.2+wrote.2+1)

private theorem allocateCell_value {slots : Nat} (state : State slots) (destination : Register) (cell : Cell)
    (target : Fin slots) (effect : Option Event) :
    (allocateCell state destination cell target effect).1 =
      DispatchCore.allocate state destination cell target effect := by
  simp only [allocateCell,writeRegisters_value,
    BitRecordSequences.append_value BitRecordCopies.cell state.heap cell BitRecordCopies.cell_value]
  cases state
  rfl

private def heapLoad {slots : Nat} (state : State slots) (address : Register) : Option Cell × Nat :=
  BitRecordSequences.lookup BitRecordCopies.cell state.heap (state.registers.get address)

private theorem heapLoad_value {slots : Nat} (state : State slots) (address : Register) :
    (heapLoad state address).1 = state.heap[state.registers.get address]? :=
  BitRecordSequences.lookup_value _ _ _ BitRecordCopies.cell_value

private def chargeStep {slots : Nat} (step : Step slots × Nat) (cost : Nat) : Step slots × Nat :=
  (step.1,step.2+cost)

private theorem chargeStep_value {slots : Nat} (step : Step slots × Nat) (cost : Nat) :
    (chargeStep step cost).1 = step.1 := rfl

def execute {slots : Nat} (s : State slots) : Instruction slots → Step slots × Nat
  | .halt => (.finished .halt s,1)
  | .move destination source target =>
    writeRegisters s (s.registers.set destination (s.registers.get source)) target none
  | .make destination recipe target =>
    allocateCell s destination (recipe.cell s.registers) target none
  | .branch source nilCase falseCase trueCase pairCase =>
    let loaded := heapLoad s source
    let result := match loaded.1 with
      | none => (.finished .invalid s,1)
      | some value =>
        let target := match value with
          | .nil => nilCase
          | .flag false => falseCase
          | .flag true => trueCase
          | .pair _ _ => pairCase
        jump s target none
    chargeStep result loaded.2
  | .field destination source right target =>
    let loaded := heapLoad s source
    let result := match loaded.1 with
      | some (.pair left b) =>
        let selected := if right then b else left
        writeRegisters s (s.registers.set destination selected) target none
      | _ => (.finished .invalid s,1)
    chargeStep result loaded.2
  | .call entry continuation destination =>
    let saved := BitRecordCopies.frame ⟨continuation,destination,s.registers⟩
    chargeStep (jump {s with stack := saved.1::s.stack} entry none) (saved.2+1)
  | .ret source =>
    match s.stack with
    | [] => (.finished .invalid s,1)
    | frame::rest =>
      let restored := BitRecordCopies.frame frame
      let registers := restored.1.saved.set restored.1.destination (s.registers.get source)
      chargeStep (writeRegisters {s with stack := rest} registers restored.1.continuation none)
        (restored.2+1)
  | .request destination target =>
    let bit := s.source.headD false
    chargeStep (allocateCell {s with source := s.source.tail} destination (.flag bit) target
      (some (.request bit))) 1
  | .emit source target =>
    let loaded := heapLoad s source
    let result := match loaded.1 with
      | some (.flag bit) => jump s target (some (.emit bit))
      | _ => (.finished .invalid s,1)
    chargeStep result loaded.2

theorem execute_value {slots : Nat} (s : State slots) (encoded : Instruction slots) :
    (execute s encoded).1 = DispatchCore.step (fun _ => encoded) s := by
  cases encoded with
  | halt => rfl
  | move => simp only [execute,writeRegisters_value,DispatchCore.step]
  | make => simp only [execute,allocateCell_value,DispatchCore.step]
  | request => simp only [execute,chargeStep_value,allocateCell_value,DispatchCore.step]
  | call => simp only [execute,chargeStep_value,jump_value,BitRecordCopies.frame_value,DispatchCore.step]
  | ret source =>
    cases stack : s.stack with
    | nil => simp only [execute,stack,DispatchCore.step]
    | cons frame rest =>
      simp only [execute,stack,chargeStep_value,writeRegisters_value,BitRecordCopies.frame_value,
        DispatchCore.step]
  | branch source | field _ source | emit source =>
    simp only [execute,chargeStep_value,heapLoad_value,DispatchCore.step]
    cases found : s.heap[s.registers.get source]? with
    | none => rfl
    | some item =>
      cases item with
      | nil | pair => simp only [jump_value,writeRegisters_value]
      | flag bit => cases bit <;> simp only [jump_value]

private def jumpBudget (space : Nat) : Nat := BitRecordCopies.naturalBudget space.size+1

private def registerBudget (space : Nat) : Nat := BitRecordCopies.registersBudget space.size+jumpBudget space

private def heapBudget (space : Nat) : Nat :=
  BitRecordSequences.snapshotBudget space (BitRecordCopies.cellBudget space.size)

private def loadBudget (space : Nat) : Nat := heapBudget space+BitRecordSequences.indexBudget space

private def allocateBudget (space : Nat) : Nat :=
  heapBudget space+BitRecordCopies.cellBudget space.size+(space+1)+registerBudget space+1

def instructionBudget (space : Nat) : Nat :=
  loadBudget space+allocateBudget space+registerBudget space+jumpBudget space+
    BitRecordCopies.frameBudget space.size+4

private theorem registerSet_fits {space : Nat} {registers : Registers}
    (bounded : DispatchRelocation.RegisterRange (space+1) registers) (destination : Register)
    {value : Nat} (fits : value ≤ space) :
    DispatchRelocation.RegisterRange (space+1) (registers.set destination value) := by
  have first := bounded .r0
  have second := bounded .r1
  have third := bounded .r2
  have fourth := bounded .r3
  intro key
  cases destination <;> cases key <;>
    simp only [Registers.set, Registers.get] at * <;> omega

private theorem recipe_fits {space : Nat} {registers : Registers}
    (bounded : DispatchRelocation.RegisterRange (space+1) registers) (recipe : Recipe) :
    DispatchRelocation.CellRange (space+1) (recipe.cell registers) := by
  cases recipe with
  | nil | flag => trivial
  | pair a b => exact ⟨bounded a,bounded b⟩

private theorem heap_elements_fit {slots space : Nat} {state : State slots}
    (fits : CheckedDispatchWidths.Fits space state) :
    ∀ cell ∈ state.heap.toList, (BitRecordCopies.cell cell).2 ≤ BitRecordCopies.cellBudget space.size := by
  intro item observed
  have member : item ∈ state.heap := by simpa only [Array.mem_toList_iff] using observed
  obtain ⟨index, inside, same⟩ := Array.mem_iff_getElem.mp member
  have read : state.heap[index]? = some item := Array.getElem?_eq_some_iff.mpr ⟨inside,same⟩
  exact BitRecordCopies.cell_work (fits.2.2 read)

private theorem jump_work {slots space : Nat} (state : State slots) (target : Fin slots)
    (effect : Option Event) (control : slots ≤ space) :
    (jump state target effect).2 ≤ jumpBudget space :=
  Nat.add_le_add_right (BitRecordCopies.label_work target control) 1

private theorem writeRegisters_work {slots space : Nat} (state : State slots) {values : Registers}
    (target : Fin slots) (effect : Option Event) (control : slots ≤ space)
    (fits : DispatchRelocation.RegisterRange (space+1) values) :
    (writeRegisters state values target effect).2 ≤ registerBudget space :=
  Nat.add_le_add (BitRecordCopies.registers_work fits) (jump_work _ target effect control)

private theorem allocateCell_work {slots space : Nat} (state : State slots) (destination : Register)
    {cell : Cell} (target : Fin slots) (effect : Option Event)
    (control : slots ≤ space) (heap : state.heap.size ≤ space)
    (fits : CheckedDispatchWidths.Fits space state) (valid : DispatchRelocation.CellRange (space+1) cell) :
    (allocateCell state destination cell target effect).2 ≤ allocateBudget space := by
  have pushed := BitRecordSequences.append_work BitRecordCopies.cell state.heap cell
    BitRecordCopies.cell_value (heap_elements_fit fits) (BitRecordCopies.cell_work valid) heap
  have roots := registerSet_fits fits.1 destination heap
  have locations := writeRegisters_work
    {state with heap := (BitRecordSequences.append BitRecordCopies.cell state.heap cell).1}
    target effect control roots
  unfold allocateCell allocateBudget heapBudget
  dsimp only
  omega

private theorem heapLoad_work {slots space : Nat} (state : State slots) (address : Register)
    (heap : state.heap.size ≤ space) (fits : CheckedDispatchWidths.Fits space state) :
    (heapLoad state address).2 ≤ loadBudget space :=
  BitRecordSequences.lookup_work BitRecordCopies.cell state.heap BitRecordCopies.cell_value
    (heap_elements_fit fits) (Nat.le_of_lt_succ (fits.1 address)) heap

private theorem chargeStep_work {slots : Nat} (result : Step slots × Nat) (work : Nat) :
    (chargeStep result work).2 = result.2+work := rfl

theorem execute_work {slots space : Nat} (s : State slots) (encoded : Instruction slots)
    (control : slots ≤ space) (heap : s.heap.size ≤ space) (fits : CheckedDispatchWidths.Fits space s) :
    (execute s encoded).2 ≤ instructionBudget space := by
  cases encoded with
  | halt => change 1 ≤ _; unfold instructionBudget; omega
  | move d src next =>
    have paid := writeRegisters_work s next none control
      (registerSet_fits fits.1 d (Nat.le_of_lt_succ (fits.1 src)))
    simp only [execute]
    unfold instructionBudget
    omega
  | make d recipe next =>
    have paid := allocateCell_work s d next none control heap fits (recipe_fits fits.1 recipe)
    simp only [execute]
    unfold instructionBudget
    omega
  | request d next =>
    have paid := allocateCell_work {s with source := s.source.tail}
      d next (some (.request (s.source.headD false))) control heap fits
      (show DispatchRelocation.CellRange (space+1) (.flag (s.source.headD false)) from trivial)
    simp only [execute,chargeStep_work]
    unfold instructionBudget
    omega
  | call entry continuation d =>
    have copied := BitRecordCopies.frame_work (⟨continuation,d,s.registers⟩ : Frame slots) control fits.1
    have continued := jump_work {s with stack := (BitRecordCopies.frame ⟨continuation,d,s.registers⟩).1::s.stack}
      entry none control
    simp only [execute,chargeStep_work]
    unfold instructionBudget
    omega
  | ret src =>
    cases list : s.stack with
    | nil =>
      simp only [execute,list]
      unfold instructionBudget
      omega
    | cons frame rest =>
      have member : frame ∈ s.stack := by rw [list]; exact List.mem_cons_self
      have prior := fits.2.1 frame member
      have copied := BitRecordCopies.frame_work frame control prior
      have roots := registerSet_fits prior frame.destination (Nat.le_of_lt_succ (fits.1 src))
      have continued := writeRegisters_work {s with stack := rest} frame.continuation none control roots
      simp only [execute,list,chargeStep_work,BitRecordCopies.frame_value]
      unfold instructionBudget
      omega
  | branch src no ff tt pair =>
    have loaded := heapLoad_work s src heap fits
    cases arrived : (heapLoad s src).1 with
    | none =>
      simp only [execute,arrived,chargeStep_work]
      unfold instructionBudget
      omega
    | some item =>
      let target := match item with
        | .nil => no
        | .flag false => ff
        | .flag true => tt
        | .pair _ _ => pair
      have continued := jump_work s target none control
      simp only [execute,arrived,chargeStep_work]
      change (jump s target none).2+(heapLoad s src).2 ≤ _
      unfold instructionBudget
      omega
  | field d src side next =>
    have loaded := heapLoad_work s src heap fits
    cases arrived : (heapLoad s src).1 with
    | none =>
      simp only [execute,arrived,chargeStep_work]
      unfold instructionBudget
      omega
    | some item =>
      cases item with
      | nil | flag =>
        simp only [execute,arrived,chargeStep_work]
        unfold instructionBudget
        omega
      | pair a b =>
        have found : s.heap[s.registers.get src]? = some (.pair a b) :=
          (heapLoad_value s src) ▸ arrived
        have both := fits.2.2 found
        change a < space+1 ∧ b < space+1 at both
        have selected : (if side then b else a) ≤ space := by
          split <;> omega
        have wrote := writeRegisters_work s next none control (registerSet_fits fits.1 d selected)
        simp only [execute,arrived,chargeStep_work]
        unfold instructionBudget
        omega
  | emit src next =>
    have loaded := heapLoad_work s src heap fits
    cases arrived : (heapLoad s src).1 with
    | none =>
      simp only [execute,arrived,chargeStep_work]
      unfold instructionBudget
      omega
    | some item =>
      cases item with
      | nil | pair =>
        simp only [execute,arrived,chargeStep_work]
        unfold instructionBudget
        omega
      | flag bit =>
        have continued := jump_work s next (some (.emit bit)) control
        simp only [execute,arrived,chargeStep_work]
        unfold instructionBudget
        omega

def instructionWorkBound {R : Type*} [Semiring R] (space width : R) : R :=
  let natural := 32*(width+1)^2
  let cell := 2*natural+3
  let registers := 4*natural+4
  let jump := natural+1
  let registerMove := registers+jump
  let records := space*(cell+2)+1
  let read := records+(16*(width+1)^2+(space+1)*(12*(width+1)+4))
  let allocate := records+cell+(space+1)+registerMove+1
  let frame := natural+registers+2
  read+allocate+registerMove+jump+frame+4

theorem instructionBudget_eq (space : Nat) :
    instructionBudget space = instructionWorkBound space space.size := rfl

theorem instructionBudget_le (space : Nat) : instructionBudget space ≤ instructionWorkBound space space := by
  rw [instructionBudget_eq]
  have width : space.size ≤ space := Nat.size_le.mpr space.lt_two_pow_self
  unfold instructionWorkBound
  dsimp only
  gcongr

theorem instructionWorkBound_eval (space width : Polynomial Nat) (n : Nat) :
    (instructionWorkBound space width).eval n =
      instructionWorkBound (space.eval n) (width.eval n) := by
  simp [instructionWorkBound]

private def allocateCached {slots : Nat} (state : State slots) (bank : CachedHeapRecords.Cache state.heap)
    (destination : Register) (cell : Cell)
    (target : Fin slots) (effect : Option Event) : Step slots × Nat :=
  match state with
  | ⟨_heap,registers,stack,pc,source⟩ =>
    let stored := CachedHeapRecords.appendWithAddress bank cell
    let wrote := writeRegisters ⟨stored.1.1,registers,stack,pc,source⟩
      (registers.set destination stored.1.2) target effect
    (wrote.1,stored.2+wrote.2+1)

private theorem allocateCached_eq {slots : Nat} (state : State slots)
    (bank : CachedHeapRecords.Cache state.heap) (destination : Register) (cell : Cell)
    (target : Fin slots) (effect : Option Event) :
    allocateCached state bank destination cell target effect = allocateCell state destination cell target effect := by
  cases state with
  | mk heap registers stack pc source =>
    simp only [allocateCached,allocateCell,← CachedHeapRecords.append_eq bank cell,
      CachedHeapRecords.append,CachedHeapRecords.appended_address]

def executeCached {slots : Nat} (s : State slots) (bank : CachedHeapRecords.Cache s.heap) : Instruction slots → Step slots × Nat
  | .halt => (.finished .halt s,1)
  | .move destination source target =>
    writeRegisters s (s.registers.set destination (s.registers.get source)) target none
  | .make destination recipe target =>
    allocateCached s bank destination (recipe.cell s.registers) target none
  | .branch source nilCase falseCase trueCase pairCase =>
    let loaded := CachedHeapRecords.lookup bank (s.registers.get source)
    let result := match loaded.1 with
      | none => (.finished .invalid s,1)
      | some value =>
        let target := match value with
          | .nil => nilCase
          | .flag false => falseCase
          | .flag true => trueCase
          | .pair _ _ => pairCase
        jump s target none
    chargeStep result loaded.2
  | .field destination source right target =>
    let loaded := CachedHeapRecords.lookup bank (s.registers.get source)
    let result := match loaded.1 with
      | some (.pair left b) =>
        let selected := if right then b else left
        writeRegisters s (s.registers.set destination selected) target none
      | _ => (.finished .invalid s,1)
    chargeStep result loaded.2
  | .call entry continuation destination =>
    let saved := BitRecordCopies.frame ⟨continuation,destination,s.registers⟩
    chargeStep (jump {s with stack := saved.1::s.stack} entry none) (saved.2+1)
  | .ret source =>
    match s.stack with
    | [] => (.finished .invalid s,1)
    | frame::rest =>
      let restored := BitRecordCopies.frame frame
      let registers := restored.1.saved.set restored.1.destination (s.registers.get source)
      chargeStep (writeRegisters {s with stack := rest} registers restored.1.continuation none)
        (restored.2+1)
  | .request destination target =>
    let bit := s.source.headD false
    chargeStep (allocateCached {s with source := s.source.tail} bank destination (.flag bit) target
      (some (.request bit))) 1
  | .emit source target =>
    let loaded := CachedHeapRecords.lookup bank (s.registers.get source)
    let result := match loaded.1 with
      | some (.flag bit) => jump s target (some (.emit bit))
      | _ => (.finished .invalid s,1)
    chargeStep result loaded.2

theorem executeCached_eq {slots : Nat} (state : State slots) (bank : CachedHeapRecords.Cache state.heap)
    (opcode : Instruction slots) : executeCached state bank opcode = execute state opcode := by
  cases opcode with
  | halt | move | call | ret => rfl
  | make | request => simp only [executeCached,execute,allocateCached_eq]
  | branch | field | emit => simp only [executeCached,execute,CachedHeapRecords.lookup_eq,heapLoad]

end DirectedFlowCutGap.BitCopiedDispatch
