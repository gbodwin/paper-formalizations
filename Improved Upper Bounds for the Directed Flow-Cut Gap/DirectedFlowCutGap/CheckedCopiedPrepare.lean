import DirectedFlowCutGap.FastCopiedRecordCharges
import DirectedFlowCutGap.CheckedValidatedPrepare

/-! At a collection boundary, the collector and validator both use the
charged binary copies of the records that they read and write. -/
namespace DirectedFlowCutGap.CheckedCopiedPrepare

open DispatchCore CheckedCompactionLayout CheckedCompactDispatch

def prepareCopied {slots : Nat} (threshold : Nat) (state : State slots) : State slots × Nat :=
  let gate := lessNatural state.heap.size threshold
  if gate.1 then (state,gate.2+1) else
    let candidate := collectCopied state
    match candidate.1 with
    | none => (state,gate.2+candidate.2+1)
    | some payload =>
      let screened := payload.checkCopied state
      (if screened.1 then payload.state state else state,gate.2+candidate.2+screened.2+1)

theorem prepareCopied_value {slots : Nat} (threshold elapsed : Nat) (state : State slots) :
    (prepareCopied threshold state).1 = prepare (propose threshold elapsed) state := by
  by_cases below : state.heap.size < threshold
  · simp only [prepareCopied,lessNatural_value,decide_eq_true_eq,below,ite_true,prepare,propose]
  · simp only [prepareCopied,lessNatural_value,decide_eq_true_eq,ite_eq_right below,
      collectCopied_value,prepare,propose]
    cases found : collect state with
    | none => rfl
    | some payload => simp only [Payload.checkCopied_value]

def budget {R : Type*} [Semiring R] (space frames slots : R) : R :=
  (32*(space+1)^2+16*(space+1))+
    copiedCollectorBudget space frames space (space+1) (space+slots)+
    copiedValidationBudget space frames space+1

theorem budget_eval (space frames slots : Polynomial Nat) (n : Nat) :
    (budget space frames slots).eval n = budget (space.eval n) (frames.eval n) (slots.eval n) := by
  simp [budget,copiedCollectorBudget_eval,copiedValidationBudget_eval]

theorem prepareCopied_work {slots threshold space frames : Nat} {state : State slots}
    (safe : CheckedDispatchWidths.Safe state) (control : slots ≤ space)
    (heap : state.heap.size ≤ space) (stack : state.stack.length ≤ frames) (gate : threshold ≤ space) :
    (prepareCopied threshold state).2 ≤ budget space frames slots := by
  have widths : space.size ≤ space := Nat.size_le.mpr space.lt_two_pow_self
  have paidGate := (lessNatural_work heap gate).trans
    (show comparisonWork space.size ≤ 32*(space+1)^2+16*(space+1) by
      unfold comparisonWork
      gcongr)
  obtain ⟨roots,saved,cells⟩ := CheckedDispatchWidths.fitted (count := state.heap.size) safe le_rfl
  have collected := (collectCopied_work state roots saved cells).trans (collectCopiedBudget_le heap stack)
  cases screened : (lessNatural state.heap.size threshold).1 with
  | true =>
    simp only [prepareCopied,screened,ite_true,budget]
    omega
  | false =>
    simp only [prepareCopied,screened,Bool.false_eq_true,ite_false,budget]
    cases found : (collectCopied state).1 with
    | none =>
      change (lessNatural state.heap.size threshold).2+(collectCopied state).2+1 ≤ _
      omega
    | some payload =>
      change (lessNatural state.heap.size threshold).2+(collectCopied state).2+
        (payload.checkCopied state).2+1 ≤ _
      have old := (collectCopied_value state) ▸ found
      obtain ⟨_,_,frameCount⟩ := collect_slot_counts old
      have checked := Payload.checkCopied_work
        (CheckedValidatedPrepare.validator_fitted safe heap control old)
      rw [payloadCheckCopiedWork_eq,frameCount] at checked
      have paid := checked.trans (copiedValidationBudget_mono le_rfl stack widths)
      omega

end DirectedFlowCutGap.CheckedCopiedPrepare
