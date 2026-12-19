import DirectedFlowCutGap.CachedStateWire
import DirectedFlowCutGap.PlanSnapshots

/-! A polynomial-length, reversible record of the fractional dispatcher.
After reading it, the terminal plan can be recovered without a second
call to the dispatcher. The decoding algorithm has no time claim here. -/
namespace DirectedFlowCutGap.PlanStateWire
open BinaryArithmetic (Bits)
open PhysicalSourceDispatch (program initial instructionPolynomial)
open BinaryFractionalGuesses (Input)
open PlanSnapshots (trace)
open CachedStateWire (read write)
open CachedReferenceExecution (FastState)
open Polynomial

attribute [local irreducible] instructionPolynomial program

def record (src rest : Bits) := write (trace src) rest

noncomputable def poly : Polynomial ℕ :=
  StateTraceWire.allowance 13384 1 0 (instructionPolynomial+1) X

private theorem evaluated (n : ℕ) :
    poly.eval n = StateTraceWire.allowance 13384 1 0 (BinarySourceFuel.compute n).1 n := by
  rw [BinarySourceFuel.fuel_value]
  simp only [poly,StateTraceWire.allowance,MachineSnapshots.budget,MachineSnapshots.allowance,
    eval_add,eval_mul,eval_one,eval_zero,eval_ofNat,eval_X]

theorem any_source (src rest : Bits) :
    read 13384 (record src rest) = some (trace src,rest) ∧
    (record src rest).length ≤ poly.eval src.length + rest.length := by
  refine ⟨CachedStateWire.exact _ _,?_⟩
  rw [evaluated]
  have start : (FastState.ofReference (initial src)).freeze.Bounded 1 0 := by
    simp [CachedReferenceExecution.freeze_ofReference,initial,ImmutableReferenceSimulation.State.Bounded,
      ImmutableReferenceSimulation.State.records,ImmutableReferenceSimulation.Registers.All,
      ImmutableReferenceSimulation.Heap.Bounded]
  exact CachedStateWire.length (p:=program) _ _ start

def recover (n : ℕ) (bits : Bits) : Option (PhysicalCoverReader.Plan n × Bits) := do
  let (states,rest) ← read 13384 bits
  let last ← states.getLast?
  let plan ← (BinaryCoverReadback.readPlanWithBitCharge n last.store last.registers.d).1
  return (plan,rest)

private theorem after (n : ℕ) (src rest : Bits) :
    recover n (record src rest) = (PlanSnapshots.observe n src).map (·,rest) := by
  unfold recover
  rw [(any_source src rest).1]
  simp only [PlanSnapshots.observe,Option.bind_eq_bind,Option.bind_some]
  cases (trace src).getLast? <;> simp
  rename_i a
  cases (BinaryCoverReadback.readPlanWithBitCharge n a.store a.registers.d).1 <;> rfl

theorem exact_plan {n : ℕ} (D : Input n) (rest : Bits) :
    let src := (BinarySourceSerialization.run D).1
    recover n (record src rest) =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1,rest) ∧
    (record src rest).length ≤ poly.eval src.length + rest.length := by
  refine ⟨?_,(any_source _ _).2⟩
  rw [after,PlanSnapshots.exact_plan]
  rfl

end DirectedFlowCutGap.PlanStateWire
