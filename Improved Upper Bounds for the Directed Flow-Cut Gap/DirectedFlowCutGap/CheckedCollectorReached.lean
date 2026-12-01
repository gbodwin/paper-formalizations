import DirectedFlowCutGap.CheckedDispatchWidths

/-! The width and footprint invariants discharge the hypotheses of the
collector's binary-indexed interpretation on the checked run. -/
namespace DirectedFlowCutGap.CheckedCollectorReached

open DispatchCore CheckedCompactDispatch

theorem collect_safe {slots : Nat} {state : State slots} (safe : CheckedDispatchWidths.Safe state) :
    (collectBits state).1 = collect state ∧
      (collectBits state).2 ≤ collectBitWork state.heap.size state.stack.length := by
  obtain ⟨roots,stack,fields⟩ := CheckedDispatchWidths.fitted (count := state.heap.size) safe le_rfl
  exact ⟨collectBits_value state,collectBits_work state roots stack fields⟩

theorem initial_collect {slots threshold : Nat} (program : Fin slots → Instruction slots)
    (positive : 0 < threshold) (fuel : Nat) (pc : Fin slots) (source : List Bool) :
    let reached := run program threshold fuel (initial pc source)
    (collectBits reached.state).1 = collect reached.state ∧
      (collectBits reached.state).2 ≤ collectWorkBound fuel fuel fuel := by
  have safe := CheckedDispatchWidths.drive_safe program positive fuel
    (Or.inl (CheckedEmptyHeapStart.initial_cold pc source)) [] 0
  obtain ⟨size,frames⟩ := CheckedCompactFootprint.initial_run_space program threshold fuel pc source
  obtain ⟨equal,paid⟩ := collect_safe safe
  exact ⟨equal,paid.trans (collectBitWork_le size frames)⟩

end DirectedFlowCutGap.CheckedCollectorReached
