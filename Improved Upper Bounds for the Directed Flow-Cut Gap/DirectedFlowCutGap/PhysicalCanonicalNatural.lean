import DirectedFlowCutGap.NaturalDispatchRefinement
import DirectedFlowCutGap.PhysicalSourceDispatch

namespace DirectedFlowCutGap.NaturalDispatchRefinement

open ImmutableReferenceSimulation

private theorem haltAtTerminal :
    PhysicalSourceDispatch.program (PhysicalSourceDispatch.solveLabel 13319) = .halt := by
  have notHandoff : (PhysicalSourceDispatch.solveLabel 13319).val ≠ 56 := by decide
  have notParse : ¬ (PhysicalSourceDispatch.solveLabel 13319).val < 64 := by decide
  unfold PhysicalSourceDispatch.program
  rw [ite_eq_right notHandoff, dite_eq_right notParse]
  change ReferenceProgramLabels.instruction PhysicalSourceDispatch.solveLabel
    (FinalDispatch.program 13319) = .halt
  rfl

theorem canonical {n : ℕ} (D : BinaryFractionalGuesses.Input n) :
    let tape := PhysicalSourceDispatch.input D
    let start := DispatchCore.initial (PhysicalSourceDispatch.parseLabel 48) tape
    let out := DispatchCore.drive (fun pc => encode (PhysicalSourceDispatch.program pc))
      (PhysicalSourceDispatch.steps D+1) start [] 0
    out.reason = .halt ∧ out.state.source = [] ∧ out.ticks ≤ PhysicalSourceDispatch.steps D ∧
      out.eventsReversed.reverse.map referenceEvent = tape.map Event.request ∧
      FinalDispatch.Output (observation out.state).heap (observation out.state).registers.d
        (BinaryFractionalGuesses.solveInput D).1 := by
  let tape := PhysicalSourceDispatch.input D
  let start := DispatchCore.initial (PhysicalSourceDispatch.parseLabel 48) tape
  let expected (state : NaturalState 13384) : Prop :=
    FinalDispatch.Output state.heap state.registers.d (BinaryFractionalGuesses.solveInput D).1
  apply accepts_trace PhysicalSourceDispatch.program (PhysicalSourceDispatch.steps D) start tape expected
  obtain ⟨ticks, final, bound, trace, label, empty, outputs⟩ := PhysicalSourceDispatch.high_trace D
  have halted : PhysicalSourceDispatch.program final.pc = .halt := by
    rw [label]
    exact haltAtTerminal
  have related : observation start = eraseState (PhysicalSourceDispatch.initial tape) := rfl
  exact ⟨ticks, final, bound, related.symm ▸ trace, halted, empty, outputs⟩

end DirectedFlowCutGap.NaturalDispatchRefinement
