import DirectedFlowCutGap.DispatchSourceCountersAmortized
import DirectedFlowCutGap.FuelReservedDispatch

/-! Execute the typed collector and instruction without calculating the
measured phase fee in the loop. Retain the binary fuel and tick counters
and their own charge. -/
namespace DirectedFlowCutGap.UnmeteredDispatchBitCounters

open BinaryArithmetic DispatchCore CheckedCompactionLayout CheckedCompactDispatch

private def addEvent (item : Option Event) (seen : List Event) : List Event :=
  match item with | none => seen | some event => event::seen

private def finish {slots : Nat} (state : State slots) (stop : Stop) (seen : List Event)
    (ticks : Bits) (counters : Nat) : Run slots × Nat :=
  let elapsed := BinaryNaturalView.decode ticks
  (⟨state,stop,seen,elapsed.1⟩,counters+elapsed.2)

def drive {slots : Nat} (program : Fin slots → Instruction slots) (threshold : Nat)
    (fuel : Bits) (state : State slots) (seen : List Event) (ticks : Bits)
    (counters : Nat) : Run slots × Nat :=
  let empty := isZero fuel
  if exhausted : empty.1 = true then
    finish state .fuel seen ticks (counters+empty.2+4)
  else
    let prepared := CheckedCompactionLayout.prepare (propose threshold 0) state
    match step program prepared with
    | .finished reason final => finish final reason seen ticks (counters+empty.2+4)
    | .advanced next event =>
      let remaining := predCore fuel
      let elapsed := increment true ticks
      drive program threshold remaining.1 next (addEvent event seen) elapsed.1
        (counters+empty.2+remaining.2+elapsed.2+4)
termination_by value fuel
decreasing_by
  have nonzero : value fuel ≠ 0 := fun zero => exhausted ((isZero_spec fuel).1.mpr zero)
  have reduced := (predCore_spec fuel).1 (Nat.pos_of_ne_zero nonzero)
  omega

theorem drive_matches {slots threshold : Nat} {table : Vector (Instruction slots) slots}
    (phases : MeasuredMemoryDriver.Phases table threshold) (fuel : Bits) (state : State slots)
    (seen : List Event) (ticks : Bits) (phaseFee counters : Nat) :
    let metered := DispatchBitCountersAmortized.drive phases fuel state seen ticks phaseFee counters
    drive table.get threshold fuel state seen ticks counters = (metered.1.1,metered.2) := by
  dsimp only
  generalize available : value fuel = N
  induction N generalizing fuel state seen ticks phaseFee counters with
  | zero =>
    have empty := (isZero_spec fuel).1.mpr available
    rw [drive,DispatchBitCountersAmortized.drive,dite_eq_left empty,dite_eq_left empty]
    rfl
  | succ N ih =>
    have positive : 0 < value fuel := by omega
    have nonempty : (isZero fuel).1 ≠ true := fun empty => by
      have zero := (isZero_spec fuel).1.mp empty
      omega
    have nextFuel : value (predCore fuel).1 = N := by
      have next := (predCore_spec fuel).1 positive
      omega
    rw [drive,DispatchBitCountersAmortized.drive,dite_eq_right nonempty,dite_eq_right nonempty]
    dsimp only
    rw [phases.instructionValue,phases.prepareValue state 0]
    cases action : step table.get (CheckedCompactionLayout.prepare (propose threshold 0) state) with
    | finished why final => rfl
    | advanced next event =>
      cases event <;> apply ih <;> exact nextFuel

def run {slots : Nat} (table : Vector (Instruction slots) slots) (threshold : Nat)
    (pc : Fin slots) (source : Bits) : Run slots × Nat :=
  let fuel := CheckedFuelWords.make source
  drive table.get threshold fuel.1 (initial pc source) [] [] fuel.2

theorem run_matches {slots : Nat} (table : Vector (Instruction slots) slots) (threshold : Nat)
    (pc : Fin slots) (source : Bits) :
    run table threshold pc source =
      ((DispatchSourceCountersAmortized.run table threshold pc source).1.1,
        (DispatchSourceCountersAmortized.run table threshold pc source).2) := by
  have installed := BitProgramTable.install_value table
  unfold run DispatchSourceCountersAmortized.run
  dsimp only
  rw [installed]
  exact drive_matches (ReservedTypedCollector.phases table threshold) _ _ _ _ _ _

theorem run_value {slots : Nat} (table : Vector (Instruction slots) slots) (threshold : Nat)
    (pc : Fin slots) (source : Bits) :
    (run table threshold pc source).1 =
      (FuelReservedDispatch.run table threshold (CheckedFuelNatural.make source).1 pc source).1 := by
  rw [run_matches]
  exact (congrArg Prod.fst (DispatchSourceCountersAmortized.run_value table threshold pc source)).trans
    (FuelReservedDispatch.run_matches table threshold _ pc source).symm

theorem run_counters_paid {slots : Nat} (table : Vector (Instruction slots) slots) (threshold : Nat)
    (pc : Fin slots) (source : Bits) :
    (run table threshold pc source).2 ≤ DispatchSourceCountersAmortized.controlPolynomial.eval source.length := by
  rw [run_matches]
  exact DispatchSourceCountersAmortized.run_counters_paid table threshold pc source

end DirectedFlowCutGap.UnmeteredDispatchBitCounters
