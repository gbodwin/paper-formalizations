import DirectedFlowCutGap.CheckedCollectorReached

/-! The binary checked collector and validator can act together at every
checked dispatch boundary. A failed proposal or check returns the input. -/
namespace DirectedFlowCutGap.CheckedValidatedPrepare

open DispatchCore CheckedCompactionLayout CheckedCompactDispatch
open DispatchRelocation (RegisterRange CellRange)

private theorem extendRoots {a b : Nat} {roots : Registers}
    (growth : a ≤ b) (fits : RegisterRange (a+1) roots) :
    RegisterRange (b+1) roots :=
  fun r => (fits r).trans_le (Nat.add_le_add_right growth 1)

private theorem extendCell {a b : Nat} {cell : Cell}
    (growth : a ≤ b) (fit : CellRange (a+1) cell) : CellRange (b+1) cell := by
  cases cell with
  | nil | flag => trivial
  | pair left right =>
    have wider := Nat.add_le_add_right growth 1
    exact ⟨fit.1.trans_le wider,fit.2.trans_le wider⟩

theorem validator_fitted {slots space : Nat} {old : State slots} {proposal : Payload slots}
    (safe : CheckedDispatchWidths.Safe old) (capacity : old.heap.size ≤ space)
    (control : slots ≤ space) (found : collect old = some proposal) :
    BitValidationFits space proposal old := by
  obtain ⟨oldRoots,oldStack,oldCells⟩ := CheckedDispatchWidths.fitted safe capacity
  obtain ⟨_,_,localCells⟩ := CheckedDispatchWidths.fitted (count := old.heap.size) safe le_rfl
  obtain ⟨newRoots,newStack,newCells,owners⟩ := collect_payload_widths localCells found
  obtain ⟨size,table,_⟩ := collect_slot_counts found
  refine ⟨control,capacity,size.trans capacity,table.le.trans (size.trans capacity),?_,
    oldRoots,extendRoots capacity newRoots,oldStack,?_,oldCells,?_⟩
  · intro i entry seen
    exact (owners seen).le.trans capacity
  · intro f present
    exact extendRoots capacity (newStack f present)
  · intro i cell present
    exact extendCell capacity (newCells present)

def prepareBits {slots : Nat} (threshold : Nat) (state : State slots) : State slots × Nat :=
  let gate := lessNatural state.heap.size threshold
  if gate.1 then (state,gate.2+1) else
    let candidate := collectBits state
    match candidate.1 with
    | none => (state,gate.2+candidate.2+1)
    | some payload =>
      let screened := payload.checkBits state
      (if screened.1 then payload.state state else state,gate.2+candidate.2+screened.2+1)

theorem prepareBits_value {slots : Nat} (threshold elapsed : Nat) (state : State slots) :
    (prepareBits threshold state).1 = prepare (propose threshold elapsed) state := by
  by_cases below : state.heap.size < threshold
  · simp only [prepareBits,lessNatural_value,decide_eq_true_eq,below,ite_true,prepare,propose]
  · simp only [prepareBits,lessNatural_value,decide_eq_true_eq,ite_eq_right below,
      collectBits_value,prepare,propose]
    cases found : collect state with
    | none => rfl
    | some payload => simp only [Payload.checkBits_value]

def prepareBitWork (space frames : Nat) : Nat :=
  comparisonWork space.size+collectWorkBound space frames space+payloadCheckBitWork space frames+1

theorem prepareBits_work {slots threshold space frames : Nat} {state : State slots}
    (safe : CheckedDispatchWidths.Safe state) (control : slots ≤ space)
    (heap : state.heap.size ≤ space) (stack : state.stack.length ≤ frames) (gate : threshold ≤ space) :
    (prepareBits threshold state).2 ≤ prepareBitWork space frames := by
  have paidGate := lessNatural_work heap gate
  obtain ⟨same,fee⟩ := CheckedCollectorReached.collect_safe safe
  have collected := fee.trans (collectBitWork_le heap stack)
  cases tested : (lessNatural state.heap.size threshold).1 with
  | true =>
    simp only [prepareBits,tested,ite_true,prepareBitWork]
    omega
  | false =>
    simp only [prepareBits,tested,Bool.false_eq_true,ite_false,prepareBitWork]
    cases found : (collectBits state).1 with
    | none =>
      change (lessNatural state.heap.size threshold).2+(collectBits state).2+1 ≤ _
      omega
    | some payload =>
      change (lessNatural state.heap.size threshold).2+(collectBits state).2+(payload.checkBits state).2+1 ≤ _
      have old := same ▸ found
      obtain ⟨_,_,frameCount⟩ := collect_slot_counts old
      have checked := Payload.checkBits_work (validator_fitted safe heap control old)
      rw [frameCount] at checked
      have paid := checked.trans (payloadCheckBitWork_frames_mono space stack)
      omega

def prepareBudget {R : Type*} [Semiring R] (space frames width : R) : R :=
  (32*(width+1)^2+16*(width+1))+collectWorkBound space frames space+
    validationBudget space frames width+1

theorem prepareBitWork_eq (space frames : Nat) :
    prepareBitWork space frames = prepareBudget space frames space.size := rfl

theorem prepareBudget_mono {a b frames other width wide : Nat}
    (extent : a ≤ b) (stack : frames ≤ other) (bits : width ≤ wide) :
    prepareBudget a frames width ≤ prepareBudget b other wide := by
  have collect := collectWorkBound_mono extent stack extent
  have check := validationBudget_mono extent stack bits
  unfold prepareBudget
  gcongr

theorem prepareBudget_eval (space frames width : Polynomial Nat) (n : Nat) :
    (prepareBudget space frames width).eval n =
      prepareBudget (space.eval n) (frames.eval n) (width.eval n) := by
  simp [prepareBudget,collectWorkBound_eval,validationBudget_eval]

end DirectedFlowCutGap.CheckedValidatedPrepare
