import DirectedFlowCutGap.AddressedRetainedExtent

/-! Prepare a logical machine allocation using the extant addressed cache.
The result contains the original register, counter and continuation update
and the prepared physical cache append that realizes its heap effect. -/
namespace DirectedFlowCutGap.AddressedCachedAllocation

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PayloadTrieReadProgram (Trie)
open ReusableAddressedHeap (Fits)
open EncodedSequenceAccess (copyBits)
open AddressedCachedHeapAppendReadback (Prepared CorrectAppend chargedBudget)
open PayloadTrieReserveCommandProgram (stepBudget cellBudget)

structure Allocation (C : ℕ) where
  prepared : Prepared
  base : Bits
  next : Bits
  registers : Registers Bits
  pc : Fin C
  events : List Event
  metaOperations : ℕ

def stage {C : ℕ} (prior : BitState 244) (base next : Bits) (registers : Registers Bits)
    (dst : Reg) (pc : Fin C) (cell : Cell Bits) (events : List Event) : Option (Allocation C) :=
  (AddressedRetainedExtent.prepare prior base cell).map fun current =>
    let after := increment true next
    let saved := copyBits next
    ⟨current.2,current.1,after.1,registers.set dst saved.1,pc,events,after.2+saved.2+controlCost C+12⟩

def stageMake {C : ℕ} (prior : BitState 244) (base next : Bits) (registers : Registers Bits)
    (dst : Reg) (recipe : Recipe) (pc : Fin C) : Option (Allocation C) :=
  stage prior base next registers dst pc (recipe.cell registers) []

def stageRequest {C : ℕ} (prior : BitState 244) (base next : Bits) (registers : Registers Bits)
    (dst : Reg) (pc : Fin C) : Option (Allocation C) :=
  let bit := prior.source.headD false
  stage {prior with source := prior.source.tail} base next registers dst pc (.flag bit) [.request bit]

set_option maxHeartbeats 800000 in
/-- The prepared physical execution realizes the logical allocation,
including its exact register digits and the reference store append.
The prepared heap inherits the same unread logical source. -/
theorem stage_spec {C B : ℕ} (prior : BitState 244) (base : Bits) (s : BitState C)
    (dst : Reg) (pc : Fin C) (cell : Cell Bits) (events : List Event)
    (typed : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (fits : Fits prior) (trie : Trie (eraseState prior).heap (eraseState prior).registers.b typed.tree)
    (extent : BoolList (eraseState prior).heap (eraseState prior).registers.d typed.next)
    (same : typed.Represents legacy) (layout : AddressedCachedHeapAppend.Represents cache legacy (value base))
    (room : value base+cache.cells.size+cache.cellPrefix.size+cache.countPrefix.size+6 ≤ value legacy.next)
    (cellWidth : cell.Bounded B) (tape : prior.source = s.source) (heap : s.heap = cache.cells.toList) :
    let expected := allocate s dst cell pc events
    ∃ staged t pay physical fresh updated reference,
      stage prior base s.next s.registers dst pc cell events = some staged ∧
      Run PayloadTrieReserveCommandProgram.program t pay staged.prepared.state [] physical ∧
      PayloadTrieReserveCommandProgram.OutputSpec (eraseState physical) (some updated) ∧ updated.Represents reference ∧
      physical.heap = prior.heap++fresh ∧ Fits physical ∧
      Trie (eraseState physical).heap (eraseState prior).registers.b typed.tree ∧
      BoolList (eraseState physical).heap (eraseState physical).registers.d reference.next ∧
      AddressedCachedHeapAppend.Represents (CachedReferenceHeap.append cache cell).1 reference (value staged.base) ∧
      (CachedReferenceHeap.append cache cell).1.cells.toList = expected.state.heap ∧
      staged.base = legacy.next ∧ staged.registers = expected.state.registers ∧ staged.next = expected.state.next ∧
      staged.pc = expected.state.pc ∧ staged.events = expected.events ∧ physical.source = expected.state.source ∧
      (attempt PayloadTrieReserveCommandProgram.program physical).result = none ∧
      staged.prepared.operations+pay+(attempt PayloadTrieReserveCommandProgram.program physical).operations ≤
        chargedBudget prior.heap.length B prior base cache.cells.size cell staged.prepared.script t+
          AddressedRetainedExtent.budget (prior.heap.length+1)+12+4*prior.heap.length+8 ∧
      staged.metaOperations ≤ 12*s.next.length+controlCost C+21 ∧
      t ≤ stepBudget typed staged.prepared.script.commands staged.prepared.script.count ∧
      fresh.length ≤ 6*AddressedCachedHeapOperands.keyWidth base cache.cells.size+3+
        AddressedArrayContinuation.cells staged.prepared.script+
        cellBudget typed staged.prepared.script.commands staged.prepared.script.count ∧
      value reference.next = value legacy.next+3*cache.cells.size+11 ∧
      (∀ q, q < value legacy.next ∨ value legacy.next+3*cache.cells.size+11 ≤ q →
        BinaryPayloadStore.observe q reference.slots = BinaryPayloadStore.observe q legacy.slots) ∧
      staged.prepared.script = PreparedPayloadTrieArrayBatch.generate typed.next
        (AddressedCachedHeapAppend.parts cache cell (AddressedCachedHeapAppend.sourcesAt cache base)).1 ∧
      reference.next = (addCanonical legacy.next staged.prepared.script.count).1 ∧
      physical.stack.length = prior.stack.length := by
  obtain ⟨extentFee,_,price,preparedExtent,verified⟩ :=
    AddressedRetainedExtent.prepare_spec prior base cell typed legacy cache fits trie extent same layout room cellWidth
  unfold CorrectAppend at verified
  obtain ⟨prepared,t,pay,out,fresh,updated,reference,made,script,steps,space,ran,physical,valid,source,frames,answer,
    sameOut,oldRoot,newExtent,layoutOut,span,outside,canonical,halted,cost⟩ := verified
  let staged : Allocation C := ⟨{prepared with operations := prepared.operations+extentFee+12+4*prior.heap.length+8},
    typed.next,(increment true s.next).1,s.registers.set dst (copyBits s.next).1,pc,events,
    (increment true s.next).2+(copyBits s.next).2+controlCost C+12⟩
  have sameCache := congrArg Prod.fst (CachedReferenceHeap.append_eq cache cell)
  have metafees := (increment_spec true s.next).2.2
  have stackSize : out.stack.length = prior.stack.length := by
    simpa only [eraseState,State.map,List.length_map] using congrArg List.length frames
  refine ⟨staged,t,pay,out,fresh,updated,reference,?_,ran,answer,sameOut,physical,valid,oldRoot,newExtent,?_,?_,
    same.1,rfl,rfl,rfl,rfl,source.trans tape,halted,?_,?_,steps,space,span,outside,script,canonical,stackSize⟩
  · simp only [stage,preparedExtent,made,Option.map_some,staged]
  · change AddressedCachedHeapAppend.Represents (CachedReferenceHeap.append cache cell).1 reference (value typed.next)
    rw [same.1]
    exact layoutOut
  · change (CachedReferenceHeap.append cache cell).1.cells.toList = (appendCell s.heap cell).1
    rw [heap]
    exact sameCache
  · change prepared.operations+extentFee+12+4*prior.heap.length+8+pay+
      (attempt PayloadTrieReserveCommandProgram.program out).operations ≤
      chargedBudget prior.heap.length B prior base cache.cells.size cell prepared.script t+
        AddressedRetainedExtent.budget (prior.heap.length+1)+12+4*prior.heap.length+8
    omega
  · change (increment true s.next).2+(copyBits s.next).2+controlCost C+12 ≤ _
    rw [copiedWordCost]
    omega

private def commandPlan (width : ℕ) : List PayloadTrieCommands.Command → ℕ × ℕ
  | [] => (1,1)
  | command::rest =>
    let steps := match command with
      | .copy src dst => 7*src.length+33*dst.length+16*width+54
      | .write dst _ => 33*dst.length+16*width+49
    let tail := commandPlan width rest
    (steps+tail.1,8*steps+16+tail.2)

def fuelPlan (base : Bits) (script : PreparedPayloadTrieArrayBatch.Script) : ℕ × ℕ :=
  let width := base.length+script.count.length+1
  let reserve := 200*(width+1)^2+6
  let commands := commandPlan width script.commands
  (reserve+commands.1,16*reserve+commands.2+16)

private theorem commandPlan_enough (commands : List PayloadTrieCommands.Command)
    (extent : Bits) (width : ℕ) (fits : extent.length ≤ width) :
    PayloadTrieCommandProgram.stepBudget commands extent ≤ (commandPlan width commands).1 := by
  induction commands with
  | nil => rfl
  | cons command rest ih =>
    have split : PayloadTrieCommandProgram.stepBudget (command::rest) extent =
        command.steps extent+13+PayloadTrieCommandProgram.stepBudget rest extent := by
      simp only [PayloadTrieCommandProgram.stepBudget,List.map_cons,List.sum_cons,Nat.add_assoc]
    rw [split]
    cases command <;> simp only [PayloadTrieCommands.Command.steps,commandPlan,
      PayloadTrieCopyProgram.stepBudget,PayloadTrieCopyProgram.writeStepBudget] <;> omega

theorem fuelPlan_enough (typed : BinaryPayloadTrie.Store) (script : PreparedPayloadTrieArrayBatch.Script) :
    stepBudget typed script.commands script.count ≤ (fuelPlan typed.next script).1 := by
  have reserve := CanonicalArithmeticProgram.instructions_bound false typed.next script.count
  let after := (BinaryPayloadTrie.allocate typed script.count).1.1.next
  have limit : after.length ≤ typed.next.length+script.count.length+1 := by
    change (addCanonical typed.next script.count).1.length ≤ _
    have added := (add_spec false typed.next script.count).2.1
    have trimmed := (trim_spec (add false typed.next script.count).1).2.2.1
    have maxLen : max typed.next.length script.count.length ≤ typed.next.length+script.count.length :=
      max_le (by omega) (by omega)
    change (trim (add false typed.next script.count).1).1.length ≤ _
    omega
  have commands := commandPlan_enough script.commands after _ limit
  unfold stepBudget fuelPlan
  change CanonicalArithmeticProgram.instructions false typed.next script.count+6+
    PayloadTrieCommandProgram.stepBudget script.commands after ≤ _
  dsimp only
  have reserveEq : typed.next.length+script.count.length+1+1 = typed.next.length+script.count.length+2 := by omega
  rw [reserveEq]
  omega

theorem fuelPlan_paid (base : Bits) (script : PreparedPayloadTrieArrayBatch.Script) :
    (fuelPlan base script).2 ≤ 24*((fuelPlan base script).1+1) := by
  have commands (width : ℕ) (rows : List PayloadTrieCommands.Command) :
      (commandPlan width rows).2 ≤ 24*(commandPlan width rows).1 := by
    induction rows with
    | nil => exact Nat.one_le_of_lt (by decide : 0 < 24*1)
    | cons row rest ih =>
      cases row <;> simp only [commandPlan] <;> omega
  unfold fuelPlan
  dsimp only
  have total := commands (base.length+script.count.length+1) script.commands
  omega

private theorem commandPlan_limit (width W : ℕ) (commands : List PayloadTrieCommands.Command)
    (bounded : ∀ row ∈ commands, match row with
      | .copy src dst => src.length ≤ W ∧ dst.length ≤ W
      | .write dst payload => dst.length ≤ W ∧ payload.length ≤ W) :
    (commandPlan width commands).1 ≤ commands.length*(40*W+16*width+54)+1 := by
  induction commands with
  | nil => simp [commandPlan]
  | cons row rest ih =>
    have fit := bounded row (List.mem_cons_self ..)
    have enough := ih (fun c mem => bounded c (List.mem_cons_of_mem _ mem))
    cases row with
    | copy src dst =>
      change src.length ≤ W ∧ dst.length ≤ W at fit
      simp only [commandPlan,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    | write dst payload =>
      change dst.length ≤ W ∧ payload.length ≤ W at fit
      simp only [commandPlan,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

theorem fuelPlan_bound (base : Bits) (script : PreparedPayloadTrieArrayBatch.Script) (W : ℕ)
    (bounded : ∀ row ∈ script.commands, match row with
      | .copy src dst => src.length ≤ W ∧ dst.length ≤ W
      | .write dst payload => dst.length ≤ W ∧ payload.length ≤ W) :
    let k := base.length+script.count.length+1
    (fuelPlan base script).1 ≤ 200*(k+1)^2+6+script.commands.length*(40*W+16*k+54)+1 := by
  have commands := commandPlan_limit (base.length+script.count.length+1) W script.commands bounded
  unfold fuelPlan
  dsimp only
  omega

structure Execution (C : ℕ) where
  physical : BitState 244
  base : Bits
  next : Bits
  registers : Registers Bits
  pc : Fin C
  events : List Event
  operations : ℕ

/-- Execute the prepared append to the success label with fuel computed
from its retained extent and actual command words. -/
def finish {C : ℕ} (staged : Allocation C) : Option (Execution C) :=
  let fuel := fuelPlan staged.base staged.prepared.script
  (AddressedExecutionReadback.execute PayloadTrieReserveCommandProgram.program fuel.1 staged.prepared.state).bind
    fun out =>
      if out.state.pc = 137 then
        some ⟨out.state,staged.base,staged.next,staged.registers,staged.pc,staged.events,
          staged.prepared.operations+staged.metaOperations+fuel.2+out.operations+12⟩
      else none

theorem span_after_push (cache : CachedReferenceHeap.Store) (cell : Cell Bits) :
    let new := (CachedReferenceHeap.append cache cell).1
    new.cells.size+new.cellPrefix.size+new.countPrefix.size+6 = 3*cache.cells.size+11 := by
  dsimp only
  let new := (CachedReferenceHeap.append cache cell).1
  have extra : new.cells.size = cache.cells.size+1 := Array.size_push ..
  change new.cells.size+new.cellPrefix.size+new.countPrefix.size+6 = _
  rw [new.cell_size,new.count_size,extra]
  omega

def CorrectStep {C : ℕ} (result : Option (Execution C)) (prior : BitState 244) (base : Bits)
    (logical : BitState C) (expected : Result Bits C) (B : ℕ) (before : BinaryPayloadTrie.Store)
    (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store) (cell : Cell Bits) : Prop :=
  let new := (CachedReferenceHeap.append cache cell).1
  ∃ (out : Execution C) (typed : BinaryPayloadTrie.Store) (reference : BinaryPayloadStore.Store)
    (fresh : ImmutableReferenceSimulation.Heap) (t : ℕ) (script : PreparedPayloadTrieArrayBatch.Script),
    result = some out ∧
    out.physical.heap = prior.heap++fresh ∧ Fits out.physical ∧
    out.physical.source = expected.state.source ∧
    Trie (eraseState out.physical).heap (eraseState out.physical).registers.b typed.tree ∧
    BoolList (eraseState out.physical).heap (eraseState out.physical).registers.d typed.next ∧
    typed.Represents reference ∧ AddressedCachedHeapAppend.Represents new reference (value out.base) ∧
    value out.base+new.cells.size+new.cellPrefix.size+new.countPrefix.size+6 = value reference.next ∧
    new.cells.toList = expected.state.heap ∧
    out.base = legacy.next ∧ out.next = expected.state.next ∧ out.registers = expected.state.registers ∧
    out.pc = expected.state.pc ∧ out.events = expected.events ∧
    Trie (eraseState out.physical).heap (eraseState prior).registers.b before.tree ∧
    (∀ q, q < value legacy.next ∨ value reference.next ≤ q →
      BinaryPayloadStore.observe q reference.slots = BinaryPayloadStore.observe q legacy.slots) ∧
    fresh.length ≤ 6*AddressedCachedHeapOperands.keyWidth base cache.cells.size+3+
      AddressedArrayContinuation.cells script+cellBudget before script.commands script.count ∧
    t ≤ stepBudget before script.commands script.count ∧
    out.operations ≤ chargedBudget prior.heap.length B prior base cache.cells.size cell script t+
      AddressedRetainedExtent.budget (prior.heap.length+1)+4*prior.heap.length+
      12*logical.next.length+controlCost C+24*((fuelPlan out.base script).1+1)+8*(t+1)+53 ∧
    script = PreparedPayloadTrieArrayBatch.generate before.next
      (AddressedCachedHeapAppend.parts cache cell (AddressedCachedHeapAppend.sourcesAt cache base)).1 ∧
    reference.next = (addCanonical legacy.next script.count).1 ∧
    out.physical.stack.length = prior.stack.length

set_option maxHeartbeats 800000 in
theorem execute {C B : ℕ} (prior : BitState 244) (base : Bits) (s : BitState C)
    (dst : Reg) (pc : Fin C) (cell : Cell Bits) (events : List Event)
    (typed : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (fits : Fits prior) (trie : Trie (eraseState prior).heap (eraseState prior).registers.b typed.tree)
    (extent : BoolList (eraseState prior).heap (eraseState prior).registers.d typed.next)
    (same : typed.Represents legacy) (layout : AddressedCachedHeapAppend.Represents cache legacy (value base))
    (room : value base+cache.cells.size+cache.cellPrefix.size+cache.countPrefix.size+6 ≤ value legacy.next)
    (cellWidth : cell.Bounded B) (tape : prior.source = s.source) (heap : s.heap = cache.cells.toList) :
    CorrectStep ((stage prior base s.next s.registers dst pc cell events).bind finish)
      prior base s (allocate s dst cell pc events) B typed legacy cache cell := by
  obtain ⟨staged,t,pay,out,fresh,updated,reference,made,ran,answer,sameOut,physical,valid,oldRoot,newExtent,
    layoutOut,logicalHeap,newBase,registers,next,pc',events',source,halted,paid,metaFee,steps,growth,span,outside,
    script,canonical,stackSize⟩ :=
    stage_spec prior base s dst pc cell events typed legacy cache fits trie extent same layout room cellWidth tape heap
  have pcOk : out.pc = 137 := answer.1
  have rootOk : Trie (eraseState out).heap (eraseState out).registers.b updated.tree := answer.2
  let fuel := fuelPlan staged.base staged.prepared.script
  have rightBase : staged.base = typed.next := newBase.trans same.1.symm
  have enough : t ≤ fuel.1 := by
    dsimp only [fuel]
    rw [rightBase]
    exact steps.trans (fuelPlan_enough typed staged.prepared.script)
  have terminal := AddressedExecutionReadback.execute_exact ran halted fuel.1 enough
  have price := fuelPlan_paid staged.base staged.prepared.script
  let charge := staged.prepared.operations+staged.metaOperations+fuel.2+
    (pay+(attempt PayloadTrieReserveCommandProgram.program out).operations+8*(t+1))+12
  let result : Execution C := ⟨out,staged.base,staged.next,staged.registers,staged.pc,staged.events,charge⟩
  refine ⟨result,updated,reference,fresh,t,staged.prepared.script,?_,physical,valid,source,rootOk,?_,sameOut,
    layoutOut,?_,logicalHeap,newBase,next,registers,pc',events',oldRoot,?_,growth,steps,?_,script,canonical,stackSize⟩
  · simp only [made,Option.bind_some,finish,← show fuel = fuelPlan staged.base staged.prepared.script from rfl,
      terminal,pcOk,ite_true,List.length_nil,Nat.mul_zero,Nat.add_zero,result,charge]
  · rw [sameOut.1]
    exact newExtent
  · dsimp only [result]
    rw [newBase,span]
    have grown := span_after_push cache cell
    dsimp only at grown
    omega
  · rw [span]
    exact outside
  · change fuel.2 ≤ 24*(fuel.1+1) at price
    change charge ≤ chargedBudget prior.heap.length B prior base cache.cells.size cell staged.prepared.script t+
      AddressedRetainedExtent.budget (prior.heap.length+1)+4*prior.heap.length+
      12*s.next.length+controlCost C+24*(fuel.1+1)+8*(t+1)+53
    dsimp only [charge]
    omega

theorem make {C B : ℕ} (p : Program C) (s : BitState C) (prior : BitState 244) (base : Bits)
    (dst : Reg) (recipe : Recipe) (pc : Fin C) (opcode : p s.pc = .make dst recipe pc)
    (typed : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (fits : Fits prior) (trie : Trie (eraseState prior).heap (eraseState prior).registers.b typed.tree)
    (extent : BoolList (eraseState prior).heap (eraseState prior).registers.d typed.next)
    (same : typed.Represents legacy) (layout : AddressedCachedHeapAppend.Represents cache legacy (value base))
    (room : value base+cache.cells.size+cache.cellPrefix.size+cache.countPrefix.size+6 ≤ value legacy.next)
    (bounded : s.registers.All (fun x => x.length ≤ B)) (tape : prior.source = s.source)
    (heap : s.heap = cache.cells.toList) :
    ∃ expected, tick p s = some expected ∧
      CorrectStep ((stageMake prior base s.next s.registers dst recipe pc).bind finish)
        prior base s expected B typed legacy cache (recipe.cell s.registers) := by
  refine ⟨allocate s dst (recipe.cell s.registers) pc [],?_,?_⟩
  · rw [tick,opcode]
  · exact execute prior base s dst pc _ [] typed legacy cache fits trie extent same layout room
      (recipe.bounded bounded) tape heap

theorem request {C B : ℕ} (p : Program C) (s : BitState C) (prior : BitState 244) (base : Bits)
    (dst : Reg) (pc : Fin C) (opcode : p s.pc = .request dst pc)
    (typed : BinaryPayloadTrie.Store) (legacy : BinaryPayloadStore.Store) (cache : CachedReferenceHeap.Store)
    (fits : Fits prior) (trie : Trie (eraseState prior).heap (eraseState prior).registers.b typed.tree)
    (extent : BoolList (eraseState prior).heap (eraseState prior).registers.d typed.next)
    (same : typed.Represents legacy) (layout : AddressedCachedHeapAppend.Represents cache legacy (value base))
    (room : value base+cache.cells.size+cache.cellPrefix.size+cache.countPrefix.size+6 ≤ value legacy.next)
    (tape : prior.source = s.source) (heap : s.heap = cache.cells.toList) :
    ∃ expected, tick p s = some expected ∧
      CorrectStep ((stageRequest prior base s.next s.registers dst pc).bind finish)
        prior base s expected B typed legacy cache (.flag (s.source.headD false)) := by
  let physicalTail := {prior with source := prior.source.tail}
  let logicalTail := {s with source := s.source.tail}
  let bit := s.source.headD false
  refine ⟨allocate logicalTail dst (.flag bit) pc [.request bit],?_,?_⟩
  · rw [tick,opcode]
  · have answer := execute physicalTail base logicalTail dst pc (.flag bit) [.request bit]
      typed legacy cache fits trie extent same layout room (show (Cell.flag bit : Cell Bits).Bounded B from trivial)
      (congrArg List.tail tape) heap
    dsimp only [stageRequest]
    rw [show prior.source.headD false = bit from congrArg (fun xs : Bits => xs.headD false) tape]
    unfold CorrectStep at answer ⊢
    exact answer

end DirectedFlowCutGap.AddressedCachedAllocation
