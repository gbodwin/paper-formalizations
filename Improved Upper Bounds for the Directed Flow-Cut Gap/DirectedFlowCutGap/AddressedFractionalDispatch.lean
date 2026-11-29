import DirectedFlowCutGap.AddressedCachedBootstrap
import DirectedFlowCutGap.AddressedCachedRunBudget
import DirectedFlowCutGap.BinarySourceFuel
import DirectedFlowCutGap.BinarySourceSerialization

/-! Execute the existing framed fractional cover program through the addressed
machine, including the real heap used by the terminal plan. -/
namespace DirectedFlowCutGap.AddressedFractionalDispatch

open BinaryArithmetic ImmutableReferenceSimulation
open ImmutableReferenceTerminal (attempt attempt_result)
open AddressedCachedBootstrap (start emptyState empty_bounded start_with_extent start_cost start_records)
open AddressedCachedController (Machine Execution Represents ExtentWithin)
open AddressedCachedRunBudget (extentLimit physicalLimit paidLimit)
open PhysicalSourceDispatch (initial input parseLabel)

private abbrev slots := 13384

@[irreducible] private def drive (fuel : ℕ) (m : Machine slots) : Option (Execution slots) :=
  AddressedCachedController.execute PhysicalSourceDispatch.program fuel m

def output (source : Bits) (fuel : ℕ) : Option (Execution slots) × ℕ :=
  let before := start (parseLabel 48) source
  let run := drive fuel before.1
  (run,before.2+(run.map Execution.operations).getD 0+8)

def read {n : ℕ} (D : BinaryFractionalGuesses.Input n) : Option (Execution slots) × ℕ :=
  let wire := BinarySourceSerialization.run D
  let fuel := BinarySourceFuel.compute wire.1.length
  let result := output wire.1 fuel.1
  (result.1,wire.2+fuel.2+result.2+8)

def instructionLimit (length : ℕ) : ℕ := (BinarySourceFuel.compute length).1

def initialRecords : ℕ := (start (0 : Fin 1) []).1.physical.records

def recordLimit (fuel : ℕ) : ℕ := physicalLimit 1 0 initialRecords 8 fuel

def finalExtent (fuel : ℕ) : ℕ := extentLimit 1 8 fuel+3*(1+fuel)+11

def overhead {R : Type*} [Semiring R] (length limit : R) : R :=
  BinarySourceSerialization.budget length+BinarySourceFuel.budget limit+16

private theorem natural_dense {C t : ℕ} {p : Program C} {s out : NaturalState C} {events : List Event}
    (trace : NaturalRun p t s events out) (dense : s.next = s.heap.length) :
    out.next = out.heap.length := by
  induction trace with
  | done => exact dense
  | step ran _ tail =>
    apply tail
    unfold tickNatural at ran
    split at ran
    all_goals first
      | cases ran
        simpa only [allocateNatural,List.length_append,List.length_singleton] using
          congrArg (· + 1) dense
      | cases ran <;> exact dense
      | split at ran
        all_goals cases ran
        all_goals exact dense

attribute [local irreducible] PhysicalSourceDispatch.program

private theorem output_spec (source : Bits) (fuel : ℕ) {k q : ℕ} {logical : BitState slots}
    {events : List Event} (trace : Run PhysicalSourceDispatch.program k q
      (emptyState (parseLabel 48) source) events logical)
    (halted : tick PhysicalSourceDispatch.program logical = none) (enough : k ≤ fuel) :
    ∃ actual, (output source fuel).1 = some actual ∧ Represents actual.state logical ∧
      actual.events = events ∧ actual.state.physical.records ≤ recordLimit fuel ∧
      ExtentWithin actual.state (finalExtent fuel) ∧
      (output source fuel).2 ≤ (start (0 : Fin 1) []).2+paidLimit slots 1 0 initialRecords 8 fuel+8 := by
  let m := (start (parseLabel 48) source).1
  obtain ⟨before,extent⟩ := start_with_extent (parseLabel 48) source
  have bounded := empty_bounded (parseLabel 48) source
  obtain ⟨actual,_,executed,retained,effects,_,records,term,paid⟩ :=
    AddressedCachedRunBudget.execute_paid trace halted bounded m before extent fuel enough
  have observed : drive fuel m = some actual := (drive.eq_def fuel m).trans executed
  have same : m.physical.records = initialRecords := start_records (parseLabel 48) source
  rw [same] at records paid
  have extentBound := AddressedCachedRunBudget.extentLimit_mono (H:=1) (E:=8) le_rfl le_rfl enough
  have width := Nat.add_le_add_right (Nat.add_le_add extentBound
    (Nat.mul_le_mul_left 3 (Nat.add_le_add_left enough 1))) 11
  have fee := paid.trans (AddressedCachedRunBudget.paidLimit_mono le_rfl le_rfl le_rfl le_rfl enough)
  refine ⟨actual,observed,retained,effects,records.trans
    (AddressedCachedRunBudget.physicalLimit_mono le_rfl le_rfl le_rfl le_rfl enough),term.mono width,?_⟩
  change (start (parseLabel 48) source).2+(Option.map Execution.operations (drive fuel m)).getD 0+8 ≤ _
  rw [observed,start_cost]
  exact Nat.add_le_add_right (Nat.add_le_add_left fee _) 8

private theorem combine_fees (wire gas startup work : ℕ) :
    wire+gas+(startup+work+8)+8 = startup+work+(wire+gas+16) := by omega

attribute [local irreducible] PhysicalSourceDispatch.input PhysicalSourceDispatch.steps
  BinarySourceSerialization.run BinarySourceFuel.compute BinaryFractionalGuesses.solveInput

set_option maxHeartbeats 800000 in
theorem read_spec {n : ℕ} (D : BinaryFractionalGuesses.Input n) :
    let wire := input D
    let fuel := instructionLimit wire.length
    ∃ actual logical,
      (read D).1 = some actual ∧ Represents actual.state logical ∧
      actual.state.physical.source = [] ∧ actual.events = wire.map Event.request ∧
      FinalDispatch.Output (eraseState logical).heap (eraseState logical).registers.d
        (BinaryFractionalGuesses.solveInput D).1 ∧ value logical.next = logical.heap.length ∧
      logical.Bounded (1+fuel) fuel ∧
      actual.state.physical.records ≤ recordLimit fuel ∧ ExtentWithin actual.state (finalExtent fuel) ∧
      (read D).2 ≤ (start (0 : Fin 1) []).2+paidLimit slots 1 0 initialRecords 8 fuel+
        overhead wire.length fuel := by
  dsimp only
  let wire := input D
  let fuel := instructionLimit wire.length
  obtain ⟨k,q,logical,steps,trace,stop,tape,_,answer⟩ := PhysicalSourceDispatch.bit_trace D
  have starts : initial wire = emptyState (parseLabel 48) wire := rfl
  rw [starts] at trace
  have hL : 1 ≤ wire.length := (Nat.succ_le_succ (Nat.zero_le n)).trans (BinarySourceSerialization.input_dimensions D)
  have enough : PhysicalSourceDispatch.instructionPolynomial.eval wire.length ≤ fuel := by
    unfold fuel instructionLimit
    rw [BinarySourceFuel.fuel_value]
    exact Nat.le_succ _
  have time : k ≤ fuel := steps.trans ((PhysicalSourceDispatch.steps_polynomial D).trans enough)
  have halted := (attempt_result PhysicalSourceDispatch.program logical).symm.trans stop
  obtain ⟨actual,ran,retained,events,space,extent,paid⟩ := output_spec wire fuel trace halted time
  have dense : value logical.next = logical.heap.length := by
    simpa only [eraseState,State.map,List.length_map] using natural_dense trace.erase rfl
  have width : logical.Bounded (1+fuel) fuel := by
    simpa only [Nat.zero_add] using reached_bounded trace (empty_bounded (parseLabel 48) wire) time
  refine ⟨actual,logical,?_,retained,retained.tape.trans tape,events,answer,dense,width,space,extent,?_⟩
  · unfold fuel instructionLimit wire at ran
    simpa only [read,BinarySourceSerialization.run_value] using ran
  · have serialization : (BinarySourceSerialization.run D).2 ≤ BinarySourceSerialization.budget wire.length :=
      BinarySourceSerialization.run_paid D
    have setup := (BinarySourceFuel.compute_paid hL).trans (BinarySourceFuel.budget_mono enough)
    simp only [read,BinarySourceSerialization.run_value]
    change (BinarySourceSerialization.run D).2+(BinarySourceFuel.compute wire.length).2+
      (output wire fuel).2+8 ≤ (start (0 : Fin 1) []).2+paidLimit slots 1 0 initialRecords 8 fuel+
        overhead wire.length fuel
    exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add serialization setup) paid) 8).trans_eq
      (combine_fees _ _ _ _)

end DirectedFlowCutGap.AddressedFractionalDispatch
