import DirectedFlowCutGap.CheckedValidatedPrepare
import DirectedFlowCutGap.CheckedBitInstructions

/-! Binary-indexed collection, layout validation and reached instruction
loads in one tail-recursive dispatcher. Record and loop moves have unit
charges. -/
namespace DirectedFlowCutGap.CheckedValidatedDispatch

open DispatchCore CheckedCompactionLayout CheckedCompactDispatch

private def prependEvent (event : Option Event) (seen : List Event) : List Event :=
  match event with
  | none => seen
  | some bit => bit::seen

def driveBits {slots : Nat} (table : Vector (Instruction slots) slots) (threshold : Nat) :
    Nat → State slots → List Event → Nat → Nat → Run slots × Nat
  | 0,state,seen,ticks,paid => (⟨state,.fuel,seen,ticks⟩,paid)
  | fuel+1,state,seen,ticks,paid =>
    let prepared := CheckedValidatedPrepare.prepareBits threshold state
    let attempted := CheckedBitInstructions.step table prepared.1
    let charged := paid+prepared.2+attempted.2+1
    match attempted.1 with
    | .finished reason final => (⟨final,reason,seen,ticks⟩,charged)
    | .advanced next event => driveBits table threshold fuel next (prependEvent event seen) (ticks+1) charged

theorem driveBits_value {slots : Nat} (table : Vector (Instruction slots) slots)
    (threshold fuel : Nat) (state : State slots) (seen : List Event) (ticks paid : Nat) :
    (driveBits table threshold fuel state seen ticks paid).1 =
      CheckedCompactionLayout.drive table.get (propose threshold) fuel state seen ticks := by
  induction fuel generalizing state seen ticks paid with
  | zero => rfl
  | succ fuel ih =>
    simp only [driveBits,CheckedCompactionLayout.drive,CheckedBitInstructions.step_value,
      CheckedValidatedPrepare.prepareBits_value threshold ticks]
    cases outcome : step table.get (prepare (propose threshold ticks) state) with
    | finished reason final => rfl
    | advanced next event =>
      cases event with
      | none => exact ih next seen (ticks+1) _
      | some bit => exact ih next (bit::seen) (ticks+1) _

def oneBitWork (slots space frames : Nat) : Nat :=
  CheckedValidatedPrepare.prepareBitWork space frames +
    (BitIndexedRecords.scanBound slots slots.size + (BitIndexedRecords.scanBound space space.size+1))+1

theorem driveBits_work {slots threshold fuel space frames : Nat}
    (table : Vector (Instruction slots) slots) (state : State slots) (seen : List Event) (ticks paid : Nat)
    (positive : 0 < threshold) (safe : CheckedDispatchWidths.Safe state)
    (fixed : slots ≤ space) (gate : threshold ≤ space)
    (heap : state.heap.size+fuel ≤ space) (stack : state.stack.length+fuel ≤ frames) :
    (driveBits table threshold fuel state seen ticks paid).2 ≤ paid+fuel*oneBitWork slots space frames := by
  induction fuel generalizing state seen ticks paid with
  | zero => simp only [driveBits,Nat.zero_mul,Nat.add_zero,Nat.le_refl]
  | succ fuel ih =>
    let ready := prepare (propose threshold ticks) state
    let measured := CheckedValidatedPrepare.prepareBits threshold state
    let instruction := CheckedBitInstructions.step table ready
    let fee := paid+measured.2+instruction.2+1
    have equalReady : measured.1 = ready := CheckedValidatedPrepare.prepareBits_value threshold ticks state
    have readyFit : CheckedDispatchWidths.Safe ready := CheckedDispatchWidths.prepare_safe positive ticks safe
    have readyHeap : ready.heap.size ≤ state.heap.size :=
      CheckedCompactFootprint.prepare_does_not_grow threshold ticks state
    have readyStack : ready.stack.length = state.stack.length :=
      CheckedCompactFootprint.prepare_frames (propose threshold ticks) state
    have measuredFee := CheckedValidatedPrepare.prepareBits_work safe fixed
      (by omega : state.heap.size ≤ space) (by omega : state.stack.length ≤ frames) gate
    have heapSpace : ready.heap.size ≤ space := by omega
    have accessed := CheckedBitInstructions.step_work table ready
      (CheckedDispatchWidths.fitted readyFit heapSpace) heapSpace
    have total : fee ≤ paid+oneBitWork slots space frames := by
      unfold fee oneBitWork
      change measured.2 ≤ CheckedValidatedPrepare.prepareBitWork space frames at measuredFee
      change instruction.2 ≤ _ at accessed
      omega
    have grew := DispatchHeapBound.step_size table.get ready
    have pushed := CheckedCompactFootprint.step_stack table.get ready
    have chosen : instruction.1 = step table.get ready := CheckedBitInstructions.step_value table ready
    change (match (CheckedBitInstructions.step table measured.1).1 with
        | .finished reason final => ((⟨final,reason,seen,ticks⟩ : Run slots),
          paid+measured.2+(CheckedBitInstructions.step table measured.1).2+1)
        | .advanced next event => driveBits table threshold fuel next (prependEvent event seen) (ticks+1)
          (paid+measured.2+(CheckedBitInstructions.step table measured.1).2+1)).2 ≤ _
    rw [equalReady, ← show instruction = CheckedBitInstructions.step table ready from rfl,chosen,Nat.succ_mul]
    cases advanced : step table.get ready with
    | finished reason final =>
      change fee ≤ _
      omega
    | advanced next event =>
      have nextSafe := CheckedDispatchWidths.advance_safe table.get readyFit advanced
      rw [advanced] at grew pushed
      change next.heap.size ≤ ready.heap.size+1 at grew
      change next.stack.length ≤ ready.stack.length+1 at pushed
      have later := ih next (prependEvent event seen) (ticks+1) fee nextSafe (by omega) (by omega)
      exact later.trans (by omega)

def runBits {slots : Nat} (table : Vector (Instruction slots) slots)
    (threshold fuel : Nat) (pc : Fin slots) (source : List Bool) : Run slots × Nat :=
  driveBits table threshold fuel (initial pc source) [] 0 0

theorem runBits_spec {slots threshold : Nat} (table : Vector (Instruction slots) slots)
    (positive : 0 < threshold) (fuel : Nat) (pc : Fin slots) (source : List Bool) :
    let space := fuel+slots+threshold
    let result := runBits table threshold fuel pc source
    result.1 = run table.get threshold fuel (initial pc source) ∧
      result.2 ≤ fuel*oneBitWork slots space fuel := by
  let space := fuel+slots+threshold
  have fitted : CheckedDispatchWidths.Safe (initial pc source) :=
    Or.inl (CheckedEmptyHeapStart.initial_cold pc source)
  refine ⟨driveBits_value table threshold fuel (initial pc source) [] 0 0,?_⟩
  have charged := driveBits_work (threshold := threshold) (fuel := fuel) (space := space) (frames := fuel)
    table (initial pc source) [] 0 0 positive fitted (by dsimp only [space]; omega)
    (by dsimp only [space]; omega)
    (by simp only [initial,Array.size_empty,Nat.zero_add,space]; omega)
    (by simp only [initial,List.length_nil,Nat.zero_add,Nat.le_refl])
  simpa only [runBits,Nat.zero_add] using charged

def combinedStepBudget {R : Type*} [Semiring R] (fetch space frames width : R) : R :=
  CheckedValidatedPrepare.prepareBudget space frames width+
    (fetch+((space+1)*(12*(width+1)+4)+1))+1

theorem combinedStepBudget_eval (fetch space frames width : Polynomial Nat) (n : Nat) :
    (combinedStepBudget fetch space frames width).eval n = combinedStepBudget
      (fetch.eval n) (space.eval n) (frames.eval n) (width.eval n) := by
  simp [combinedStepBudget,CheckedValidatedPrepare.prepareBudget_eval]

theorem oneBitWork_le (slots space frames : Nat) :
    oneBitWork slots space frames ≤
      combinedStepBudget (BitIndexedRecords.scanBound slots slots.size) space frames space := by
  have width : space.size ≤ space := Nat.size_le.mpr space.lt_two_pow_self
  have prepared := CheckedValidatedPrepare.prepareBudget_mono
    (le_rfl : space ≤ space) (le_rfl : frames ≤ frames) width
  unfold oneBitWork combinedStepBudget
  rw [CheckedValidatedPrepare.prepareBitWork_eq]
  unfold BitIndexedRecords.scanBound
  gcongr

theorem runBits_polynomial {slots threshold : Nat} (table : Vector (Instruction slots) slots)
    (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ fuel (pc : Fin slots) source,
      (runBits table threshold fuel pc source).2 ≤ p.eval fuel := by
  let extent : Polynomial Nat := Polynomial.X+Polynomial.C (slots+threshold)
  let preload : Polynomial Nat := Polynomial.C (BitIndexedRecords.scanBound slots slots.size)
  refine ⟨Polynomial.X*combinedStepBudget preload extent Polynomial.X extent,?_⟩
  intro fuel pc source
  let size := fuel+slots+threshold
  have work := (runBits_spec table positive fuel pc source).2
  have evaluated : (Polynomial.X*combinedStepBudget preload extent Polynomial.X extent).eval fuel =
      fuel*combinedStepBudget (BitIndexedRecords.scanBound slots slots.size) size fuel size := by
    simp only [Polynomial.eval_mul,Polynomial.eval_X,combinedStepBudget_eval,extent,preload,
      Polynomial.eval_add,Polynomial.eval_C,size,Nat.add_assoc]
  rw [evaluated]
  exact work.trans (Nat.mul_le_mul_left fuel (oneBitWork_le slots size fuel))

end DirectedFlowCutGap.CheckedValidatedDispatch
