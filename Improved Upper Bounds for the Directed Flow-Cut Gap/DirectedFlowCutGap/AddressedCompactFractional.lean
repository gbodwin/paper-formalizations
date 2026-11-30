import DirectedFlowCutGap.AddressedCompactExecution
import DirectedFlowCutGap.AddressedFractionalPlan

/-! Run the existing fixed fractional cover table on the compact cache and
read the terminal plan directly from its reached heap. -/
namespace DirectedFlowCutGap.AddressedCompactFractional

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine Execution)
open AddressedCompactController (Represents)
open PhysicalCoverAccess (Read)
open PhysicalCoverReader (Plan)
open PhysicalSourceDispatch (input parseLabel)
open AddressedFractionalDispatch (instructionLimit)

private def cell {C : ℕ} (frame : Machine C) (address : Bits) : Read (Cell Bits) :=
  match AddressedCompactCellRead.read frame.physical frame.base frame.next address with
  | none => (none,4)
  | some found => (found.cell,found.operations+4)

private theorem cell_value {C : ℕ} {frame : Machine C} {logical : BitState C}
    (related : Represents frame logical) (address : Bits) :
    (cell frame address).1=(PhysicalCoverAccess.access logical.heap address).1 := by
  obtain ⟨typed,legacy,cache,ready,same,packed,stored⟩ := related.store
  have size : value frame.next=cache.cells.size := by
    rw [related.next,related.dense,stored,Array.length_toList]
  obtain ⟨got,_,ran,found,_,_,_,_,_,_,_⟩ :=
    AddressedCompactCellRead.read_spec frame.physical typed legacy cache (value frame.base)
      frame.base frame.next address ready same packed rfl size
  simp only [cell,ran,found,PhysicalCoverAccess.access,lookup_value,stored,Array.getElem?_toList]

def readPlan {C : ℕ} (n : ℕ) (frame : Machine C) : Read (Plan n) :=
  let size := DirectNaturalView.decode frame.next
  let plan := BinaryCoverReadback.readPlanWithLookup n (cell frame) size.1 frame.registers.d
  (plan.1,plan.2+size.2+8)

theorem readPlan_value {C n : ℕ} {frame : Machine C} {logical : BitState C}
    (related : Represents frame logical) :
    (readPlan n frame).1=(BinaryCoverReadback.readPlan n logical.heap logical.registers.d).1 := by
  unfold readPlan
  simp only [DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,related.next,related.dense,related.registers]
  exact BinaryCoverReadback.readPlanWithLookup_value n (cell frame) logical.heap logical.registers.d (cell_value related)

private abbrev slots := 13384

@[irreducible] private def drive (fuel : ℕ) (machine : Machine slots) : Option (Execution slots) :=
  AddressedCompactExecution.execute PhysicalSourceDispatch.program fuel machine

def output (source : Bits) (fuel : ℕ) : Read (Execution slots) :=
  let start := AddressedCompactExecution.start (parseLabel 48) source
  let execution := drive fuel start.1
  (execution,start.2+(execution.map Execution.operations).getD 0+8)

def run {n : ℕ} (D : BinaryFractionalGuesses.Input n) : Read (Plan n) :=
  let wire := BinarySourceSerialization.run D
  let fuel := BinarySourceFuel.compute wire.1.length
  let execution := output wire.1 fuel.1
  let plan := execution.1.map fun r => readPlan n r.state
  (plan.bind Prod.fst,wire.2+fuel.2+execution.2+(plan.map Prod.snd).getD 0+8)

attribute [local irreducible] PhysicalSourceDispatch.program PhysicalSourceDispatch.input PhysicalSourceDispatch.steps
  BinarySourceSerialization.run BinarySourceFuel.compute BinaryFractionalGuesses.solveInput in
set_option maxHeartbeats 900000 in
theorem run_value {n : ℕ} (D : BinaryFractionalGuesses.Input n) :
    (run D).1=some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) ∧
    ∃ run, (output (input D) (instructionLimit (input D).length)).1=some run ∧
      run.events=(input D).map Event.request ∧ run.state.physical.source=[] := by
  let wire := input D
  let fuel := instructionLimit wire.length
  obtain ⟨k,q,logical,steps,trace,stop,tape,_,answer⟩ := PhysicalSourceDispatch.bit_trace D
  have initial : PhysicalSourceDispatch.initial wire=AddressedCachedBootstrap.emptyState (parseLabel 48) wire := rfl
  rw [initial] at trace
  have enough : PhysicalSourceDispatch.instructionPolynomial.eval wire.length ≤ fuel := by
    unfold fuel instructionLimit
    rw [BinarySourceFuel.fuel_value]
    exact Nat.le_succ _
  have time : k ≤ fuel := steps.trans ((PhysicalSourceDispatch.steps_polynomial D).trans enough)
  have halted := (ImmutableReferenceTerminal.attempt_result PhysicalSourceDispatch.program logical).symm.trans stop
  let m := (AddressedCompactExecution.start (parseLabel 48) wire).1
  obtain ⟨actual,_,ran,related,events,_⟩ := AddressedCompactExecution.execute_spec trace halted m
    (AddressedCompactExecution.start_spec (parseLabel 48) wire) fuel time
  have execution : (output wire fuel).1=some actual := (drive.eq_def fuel m).trans ran
  refine ⟨?_,actual,execution,events,related.tape.trans tape⟩
  have value := readPlan_value (n:=n) related
  rw [BinaryCoverReadback.readPlan_value,PhysicalCoverAccess.readPlan_value] at value
  unfold fuel instructionLimit wire at execution
  simp only [run,BinarySourceSerialization.run_value,execution,Option.map_some,Option.bind_some,value]
  exact PhysicalCoverReader.readPlan_eq answer

end DirectedFlowCutGap.AddressedCompactFractional
