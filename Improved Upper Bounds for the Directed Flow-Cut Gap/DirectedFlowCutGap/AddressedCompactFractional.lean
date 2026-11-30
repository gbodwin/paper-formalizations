import DirectedFlowCutGap.AddressedCompactExecution
import DirectedFlowCutGap.AddressedFractionalPlan
import DirectedFlowCutGap.AddressedCompactResourcePolynomial

/-! Run the existing fixed fractional cover table on the compact cache and
read the terminal plan directly from its reached heap. -/
namespace DirectedFlowCutGap.AddressedCompactFractional

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine Execution)
open AddressedCompactController (Represents)
open PhysicalCoverAccess (Read)
open PhysicalCoverReader (Plan)
open PhysicalSourceDispatch (input parseLabel)
open AddressedFractionalDispatch (instructionLimit overhead)
open AddressedCompactResourcePolynomial (lookupWork recordLimit runLimit)
open AddressedFractionalPlan (terminalBudget)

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

private theorem cell_metered {C P A B : ℕ} {frame : Machine C} {logical : BitState C}
    (related : Represents frame logical) (physical : frame.physical.records ≤ P)
    (base : frame.base.length ≤ A) (length : frame.next.length ≤ B)
    {address : Bits} (fits : address.length ≤ B) :
    (cell frame address).2 ≤ lookupWork P A B+4 := by
  obtain ⟨typed,legacy,cache,ready,same,packed,stored⟩ := related.store
  have size : value frame.next=cache.cells.size := by
    rw [related.next,related.dense,stored,Array.length_toList]
  obtain ⟨got,_,ran,_,_,_,_,_,_,_,paid⟩ :=
    AddressedCompactCellRead.read_spec frame.physical typed legacy cache (value frame.base)
      frame.base frame.next address ready same packed rfl size
  have records : frame.physical.heap.length ≤ P := by
    unfold State.records at physical
    omega
  have cap : AddressedCompactCellRead.budget frame.physical.heap.length frame.base frame.next address ≤
      AddressedCompactController.readerWork P A B := by
    dsimp only [AddressedCompactCellRead.budget,AddressedCompactController.readerWork,
      AddressedCompactController.readKeyWidth,AddressedCompactCellRead.keyWidth,
      AddressedCompactReadback.queryBudget,AddressedCachedHeapReadback.readBudget,
      ImmutableReferenceTerminal.completeBound,ImmutableReferenceSimulation.stepBound,
      ImmutableReferenceSimulation.runBound]
    have sum : address.length+frame.next.length ≤ 2*B := by omega
    gcongr
  simp only [cell,ran,AddressedCompactResourcePolynomial.lookupWork_nat]
  exact Nat.add_le_add_right (paid.trans cap) 4

theorem readPlan_metered {C H P A B n : ℕ} {frame : Machine C} {logical : BitState C}
    (related : Represents frame logical) (bounded : logical.Bounded H B)
    (physical : frame.physical.records ≤ P) (base : frame.base.length ≤ A) (nodes : n ≤ B) :
    (readPlan n frame).2 ≤ terminalBudget H B (lookupWork P A B+4) := by
  let size := DirectNaturalView.decode frame.next
  have numeric : size.1=logical.heap.length := by
    simp only [size,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,related.next,related.dense]
  have width : frame.next.length ≤ B := by rw [related.next]; exact bounded.2.1
  have copied : size.2 ≤ 16*(B+1)^2 := by
    unfold size
    rw [DirectNaturalView.decode_eq]
    exact (BinaryNaturalView.decode_paid frame.next).trans (by gcongr)
  have fields {addr a b : Bits} (seen : (cell frame addr).1=some (.pair a b)) :
      a.length ≤ B ∧ b.length ≤ B := by
    exact lookup_bounded bounded.2.2.1 ((cell_value related addr).symm.trans seen)
  have root : frame.registers.d.length ≤ B := by
    rw [related.registers]
    exact bounded.2.2.2.1.2.2.2
  have heapSize : logical.heap.length ≤ H := by
    have records := bounded.1
    unfold State.records at records
    omega
  have fee := BinaryCoverReadback.readPlanWithLookup_paid n (cell frame) (H:=size.1) nodes root
    (fun {addr} fits => cell_metered related physical base width (address:=addr) fits) fields
  change (BinaryCoverReadback.readPlanWithLookup n (cell frame) size.1 frame.registers.d).2+
    size.2+8 ≤ terminalBudget H B (lookupWork P A B+4)
  rw [numeric] at fee
  rw [numeric]
  have enlarged := fee.trans (BinaryCoverReadback.budgetAt_mono heapSize le_rfl le_rfl)
  exact Nat.add_le_add_right (Nat.add_le_add enlarged copied) 8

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

open AddressedCompactExecution (start)

def initialRecords : ℕ := (start (0 : Fin 1) []).1.physical.records

attribute [local irreducible] PhysicalSourceDispatch.program

private theorem output_metered (wire : Bits) (fuel : ℕ) {k q : ℕ} {logical : BitState slots}
    {events : List Event}
    (trace : Run PhysicalSourceDispatch.program k q (AddressedCachedBootstrap.emptyState (parseLabel 48) wire)
      events logical)
    (halted : tick PhysicalSourceDispatch.program logical=none) (enough : k≤fuel) :
    ∃ actual, (output wire fuel).1=some actual ∧ Represents actual.state logical ∧
      actual.state.base.length ≤ 0 ∧ actual.state.physical.records ≤ recordLimit initialRecords 0 0 1 0 fuel ∧
      (output wire fuel).2 ≤ (start (0 : Fin 1) []).2+runLimit slots initialRecords 0 0 1 0 fuel+8 := by
  let m := (start (parseLabel 48) wire).1
  have base : m.base.length ≤ 0 := le_rfl
  obtain ⟨actual,_,executed,related,_,_,sameBase,_,space,paid⟩ :=
    AddressedCompactExecution.execute_metered trace halted m (AddressedCompactExecution.start_spec _ _)
      fuel enough (AddressedCachedBootstrap.empty_bounded _ _) (AddressedCompactExecution.start_extent _ _) base
  have ran : drive fuel m=some actual := (drive.eq_def fuel m).trans executed
  have startSize : m.physical.records=initialRecords := AddressedCompactExecution.start_records (parseLabel 48) wire
  rw [startSize] at space paid
  have space' : actual.state.physical.records ≤ recordLimit initialRecords 0 0 1 0 k := by
    rw [AddressedCompactResourcePolynomial.recordLimit_nat]
    simpa only [Nat.zero_add] using space
  have paid' : actual.operations ≤ runLimit slots initialRecords 0 0 1 0 k := by
    rw [AddressedCompactResourcePolynomial.runLimit_nat,AddressedCompactResourcePolynomial.recordLimit_nat]
    simpa only [Nat.zero_add] using paid
  refine ⟨actual,ran,related,sameBase ▸ base,
    space'.trans (AddressedCompactResourcePolynomial.recordLimit_mono _ _ _ _ _ enough),?_⟩
  change (start (parseLabel 48) wire).2+(Option.map Execution.operations (drive fuel m)).getD 0+8 ≤ _
  rw [ran,AddressedCompactExecution.start_cost]
  exact Nat.add_le_add_right
    (Nat.add_le_add_left (paid'.trans (AddressedCompactResourcePolynomial.runLimit_mono _ _ _ _ _ _ enough)) _) 8

attribute [local irreducible] PhysicalSourceDispatch.input PhysicalSourceDispatch.steps
  BinarySourceSerialization.run BinarySourceFuel.compute BinaryFractionalGuesses.solveInput

set_option maxHeartbeats 900000 in
theorem run_spec {n : ℕ} (D : BinaryFractionalGuesses.Input n) :
    let length := (input D).length
    let fuel := instructionLimit length
    (run D).1=some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) ∧
      (run D).2 ≤ (start (0 : Fin 1) []).2+runLimit slots initialRecords 0 0 1 0 fuel+overhead length fuel+
        terminalBudget (1+fuel) fuel (lookupWork (recordLimit initialRecords 0 0 1 0 fuel) 0 fuel+4)+8 := by
  dsimp only
  let wire := input D
  let fuel := instructionLimit wire.length
  obtain ⟨k,q,logical,steps,trace,stop,_,_,_⟩ := PhysicalSourceDispatch.bit_trace D
  have initial : PhysicalSourceDispatch.initial wire=AddressedCachedBootstrap.emptyState (parseLabel 48) wire := rfl
  rw [initial] at trace
  have enough : PhysicalSourceDispatch.instructionPolynomial.eval wire.length ≤ fuel := by
    unfold fuel instructionLimit
    rw [BinarySourceFuel.fuel_value]
    exact Nat.le_succ _
  have time : k ≤ fuel := steps.trans ((PhysicalSourceDispatch.steps_polynomial D).trans enough)
  have halted := (ImmutableReferenceTerminal.attempt_result PhysicalSourceDispatch.program logical).symm.trans stop
  obtain ⟨actual,ran,related,base,physical,work⟩ := output_metered wire fuel trace halted time
  have bounded : logical.Bounded (1+fuel) fuel := by
    simpa only [Nat.zero_add] using reached_bounded trace (AddressedCachedBootstrap.empty_bounded _ _) time
  have dimensions := BinarySourceSerialization.input_dimensions D
  have nodes : n≤fuel :=
    ((Nat.le_succ n).trans dimensions).trans ((BinarySourceFuel.length_le _).trans enough)
  have length : 1≤wire.length := (Nat.succ_le_succ (Nat.zero_le n)).trans dimensions
  have serialization : (BinarySourceSerialization.run D).2 ≤ BinarySourceSerialization.budget wire.length :=
    BinarySourceSerialization.run_paid D
  have compute : (BinarySourceFuel.compute wire.length).2 ≤ BinarySourceFuel.budget fuel :=
    (BinarySourceFuel.compute_paid length).trans (BinarySourceFuel.budget_mono enough)
  have terminal := readPlan_metered related bounded physical base nodes
  refine ⟨(run_value D).1,?_⟩
  have executable : (output (input D) (BinarySourceFuel.compute (input D).length).1).1=some actual := ran
  simp only [run,BinarySourceSerialization.run_value,executable,Option.map_some,Option.getD_some]
  change (BinarySourceSerialization.run D).2+(BinarySourceFuel.compute wire.length).2+
    (output wire fuel).2+(readPlan n actual.state).2+8 ≤
      (start (0 : Fin 1) []).2+runLimit slots initialRecords 0 0 1 0 fuel+overhead wire.length fuel+
        terminalBudget (1+fuel) fuel (lookupWork (recordLimit initialRecords 0 0 1 0 fuel) 0 fuel+4)+8
  dsimp only [overhead]
  omega

open Polynomial AddressedCompactResourcePolynomial in
theorem run_polynomial : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n),
    (run D).2 ≤ p.eval (input D).length := by
  let fuel := PhysicalSourceDispatch.instructionPolynomial+1
  let S := (start (0 : Fin 1) []).2
  let P := C initialRecords
  let work := runLimit (C slots) P 0 0 1 0 fuel
  let query := lookupWork (recordLimit P 0 0 1 0 fuel) 0 fuel+4
  refine ⟨C S+work+overhead X fuel+terminalBudget (1+fuel) fuel query+8,fun {n} D => ?_⟩
  let length := (input D).length
  let t := instructionLimit length
  have gas : fuel.eval length=t := by
    simp only [fuel,eval_add,eval_one,t,instructionLimit,BinarySourceFuel.fuel_value]
  have paid : work.eval length=runLimit slots initialRecords 0 0 1 0 t := by
    simp only [work,P,runLimit_eval,eval_C,eval_zero,eval_one,gas]
  have lookup : query.eval length=lookupWork (recordLimit initialRecords 0 0 1 0 t) 0 t+4 := by
    simp only [query,P,lookupWork_eval,recordLimit_eval,eval_add,eval_C,eval_zero,eval_one,eval_ofNat,gas]
  have finish : (terminalBudget (1+fuel) fuel query).eval length=
      terminalBudget (1+t) t (lookupWork (recordLimit initialRecords 0 0 1 0 t) 0 t+4) := by
    simp only [terminalBudget,eval_add,eval_mul,eval_ofNat,eval_one,eval_pow,
      BinaryCoverReadback.budgetAt_eval,lookup,gas]
  have setup : (overhead X fuel).eval length=overhead length t := by
    simp only [overhead,eval_add,eval_ofNat,BinarySourceSerialization.budget_eval,BinarySourceFuel.budget_eval,eval_X,gas]
  change (run D).2 ≤ (C S+work+overhead X fuel+terminalBudget (1+fuel) fuel query+8).eval length
  rw [eval_add,eval_add,eval_add,eval_add,eval_C,paid,setup,finish,eval_ofNat]
  exact (run_spec D).2

end DirectedFlowCutGap.AddressedCompactFractional
