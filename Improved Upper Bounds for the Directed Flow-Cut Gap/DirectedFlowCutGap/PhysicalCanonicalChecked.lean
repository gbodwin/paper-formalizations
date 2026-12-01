import DirectedFlowCutGap.PhysicalCanonicalNatural
import DirectedFlowCutGap.CheckedEmptyHeapStart

/-! Join the checked relocating driver to the actual canonical instruction
table and input format, including the initial calls before allocation. -/
namespace DirectedFlowCutGap.PhysicalCanonicalChecked

open DispatchCore DispatchRelocation
open NaturalDispatchRefinement (encode observation referenceEvent)

def program (pc : Fin 13384) : Instruction 13384 := encode (PhysicalSourceDispatch.program pc)

private def instructions : Vector (Instruction 13384) 13384 :=
  Vector.ofFn fun pc => encode (PhysicalSourceDispatch.program pc)

private def indexed : Fin 13384 → Instruction 13384 := instructions.get

@[csimp] private theorem program_compiler_eq : program = indexed := by
  funext pc
  let original (q : Fin 13384) := encode (PhysicalSourceDispatch.program q)
  change original pc = (Vector.ofFn original)[pc.val]'(pc.isLt)
  have address : (⟨pc.val, pc.isLt⟩ : Fin 13384) = pc := Fin.ext rfl
  exact (congrArg original address).symm.trans (Vector.getElem_ofFn (f := original) pc.isLt).symm

def checkedInstructions : Vector (Instruction 13384) 13384 := instructions

theorem checkedInstructions_value : checkedInstructions.get = program :=
  program_compiler_eq.symm

def run {n : Nat} (threshold : Nat) (D : BinaryFractionalGuesses.Input n) : Run 13384 :=
  CheckedCompactDispatch.run program threshold (PhysicalSourceDispatch.steps D + 1)
    (initial (PhysicalSourceDispatch.parseLabel 48) (PhysicalSourceDispatch.input D))

def reference {n : Nat} (D : BinaryFractionalGuesses.Input n) : Run 13384 :=
  DispatchCore.drive program (PhysicalSourceDispatch.steps D + 1)
    (initial (PhysicalSourceDispatch.parseLabel 48) (PhysicalSourceDispatch.input D)) [] 0

theorem states_related {n : Nat} (D : BinaryFractionalGuesses.Input n)
    {threshold : Nat} (positive : 0 < threshold) :
    let compact := run threshold D
    let original := reference D
    compact.reason = original.reason ∧ compact.ticks = original.ticks ∧
      compact.eventsReversed = original.eventsReversed ∧
      (compact.state = original.state ∨ ∃ f, Renames f compact.state original.state) :=
  CheckedEmptyHeapStart.drive_matches program positive (PhysicalSourceDispatch.steps D + 1)
    (CheckedEmptyHeapStart.initial_cold (PhysicalSourceDispatch.parseLabel 48)
      (PhysicalSourceDispatch.input D)) [] 0

private theorem sources_equal {slots : Nat} {small large : State slots}
    (same : small = large ∨ ∃ f, Renames f small large) : small.source = large.source := by
  rcases same with identical | ⟨_,renamed⟩
  · exact congrArg State.source identical
  · exact renamed.source

theorem complete {n : Nat} (D : BinaryFractionalGuesses.Input n)
    {threshold : Nat} (positive : 0 < threshold) :
    let compact := run threshold D
    let original := reference D
    compact.reason = .halt ∧ compact.state.source = [] ∧
      compact.ticks ≤ PhysicalSourceDispatch.steps D ∧
      compact.eventsReversed.reverse.map referenceEvent =
        (PhysicalSourceDispatch.input D).map ImmutableReferenceSimulation.Event.request ∧
      (compact.state = original.state ∨ ∃ f, Renames f compact.state original.state) ∧
      FinalDispatch.Output (observation original.state).heap (observation original.state).registers.d
        (BinaryFractionalGuesses.solveInput D).1 := by
  obtain ⟨reason,ticks,events,states⟩ := states_related D positive
  have original := NaturalDispatchRefinement.canonical D
  change (reference D).reason = .halt ∧ _ at original
  obtain ⟨halts,empty,bound,observed,answer⟩ := original
  exact ⟨reason.trans halts,(sources_equal states).trans empty,ticks.trans_le bound,
    (congrArg (fun xs => xs.reverse.map referenceEvent) events).trans observed,states,answer⟩

end DirectedFlowCutGap.PhysicalCanonicalChecked
