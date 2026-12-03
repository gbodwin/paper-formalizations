import DirectedFlowCutGap.MeasuredMemoryDriver
import DirectedFlowCutGap.BinaryNaturalView

/-! Run the measured phases with binary fuel and elapsed ticks. The extra
charge covers only the operations on these two words. -/
namespace DirectedFlowCutGap.DispatchBitCountersAmortized

open BinaryArithmetic DispatchCore
open MeasuredMemoryDriver (Phases)

private def addEvent (item : Option Event) (seen : List Event) : List Event :=
  match item with | none => seen | some event => event::seen

private def finish {slots : Nat} (state : State slots) (stop : Stop) (seen : List Event)
    (ticks : Bits) (work counters : Nat) : (Run slots × Nat) × Nat :=
  let elapsed := BinaryNaturalView.decode ticks
  ((⟨state,stop,seen,elapsed.1⟩,work),counters+elapsed.2)

def drive {slots threshold : Nat} {table : Vector (Instruction slots) slots}
    (phases : Phases table threshold) (fuel : Bits) (state : State slots) (seen : List Event)
    (ticks : Bits) (work counters : Nat) : (Run slots × Nat) × Nat :=
  let empty := isZero fuel
  if exhausted : empty.1 = true then
    finish state .fuel seen ticks work (counters+empty.2+4)
  else
    let ready := phases.prepare state
    let action := phases.instruction ready.1
    let due := work+ready.2+action.2+1
    match action.1 with
    | .finished reason final => finish final reason seen ticks due (counters+empty.2+4)
    | .advanced next event =>
      let remaining := predCore fuel
      let elapsed := increment true ticks
      drive phases remaining.1 next (addEvent event seen) elapsed.1 due
        (counters+empty.2+remaining.2+elapsed.2+4)
termination_by value fuel
decreasing_by
  have nonzero : value fuel ≠ 0 := fun zero => exhausted ((isZero_spec fuel).1.mpr zero)
  have reduced := (predCore_spec fuel).1 (Nat.pos_of_ne_zero nonzero)
  omega

theorem drive_matches {slots threshold : Nat} {table : Vector (Instruction slots) slots}
    (phases : Phases table threshold) (fuel : Bits) (state : State slots) (seen : List Event)
    (ticks : Bits) (work counters : Nat) :
    (drive phases fuel state seen ticks work counters).1 =
      MeasuredMemoryDriver.drive phases (value fuel) state seen (value ticks) work := by
  generalize exactFuel : value fuel = available
  induction available generalizing fuel state seen ticks work counters with
  | zero =>
    have empty := (isZero_spec fuel).1.mpr exactFuel
    rw [drive,dite_eq_left empty]
    simp only [finish,BinaryNaturalView.decode_value,MeasuredMemoryDriver.drive]
  | succ n ih =>
    have nonzero : (isZero fuel).1 ≠ true := fun empty => by
      have zero := (isZero_spec fuel).1.mp empty
      omega
    have reduced : value (predCore fuel).1 = n := by
      have smaller := (predCore_spec fuel).1 (by omega)
      omega
    have advanced := (increment_spec true ticks).1
    rw [drive,dite_eq_right nonzero]
    simp only [MeasuredMemoryDriver.drive]
    generalize h : (phases.instruction (phases.prepare state).1).1 = action
    cases action with
    | finished reason final =>
      simp only [finish,BinaryNaturalView.decode_value]
    | advanced next item =>
      cases item <;> dsimp only [addEvent] <;> rw [ih _ _ _ _ _ _ reduced] <;>
        simp only [advanced,Bool.toNat_true] <;> rfl

def counterBudget (fuelWidth tickWidth : Nat) : Nat :=
  12*(fuelWidth+1)+8*(tickWidth+1)+4

theorem drive_counters_paid {slots threshold : Nat} {table : Vector (Instruction slots) slots}
    (phases : Phases table threshold) (fuel : Bits) (state : State slots) (seen : List Event)
    (ticks : Bits) (work counters fuelWidth tickWidth : Nat)
    (fitsFuel : fuel.length ≤ fuelWidth) (fitsTicks : ticks.length+value fuel ≤ tickWidth) :
    (drive phases fuel state seen ticks work counters).2 ≤ counters+
      (value fuel+1)*counterBudget fuelWidth tickWidth+16*(tickWidth+1)^2 := by
  generalize exactFuel : value fuel = available at *
  induction available generalizing fuel state seen ticks work counters with
  | zero =>
    have empty := (isZero_spec fuel).1.mpr exactFuel
    have zeroFee := (isZero_spec fuel).2.trans
      (Nat.mul_le_mul_left 4 (Nat.add_le_add_right fitsFuel 1))
    have ticksFit : ticks.length ≤ tickWidth := by omega
    have decode := (BinaryNaturalView.decode_paid ticks).trans
      (by gcongr : 16*(ticks.length+1)^2 ≤ 16*(tickWidth+1)^2)
    rw [drive,dite_eq_left empty]
    simp only [finish,Nat.zero_add,Nat.one_mul]
    unfold counterBudget
    omega
  | succ n ih =>
    have nonzero : (isZero fuel).1 ≠ true := fun empty => by
      have zero := (isZero_spec fuel).1.mp empty
      omega
    have reduced : value (predCore fuel).1 = n := by
      have smaller := (predCore_spec fuel).1 (by omega)
      omega
    have ticksFit : ticks.length ≤ tickWidth := by omega
    have decode := (BinaryNaturalView.decode_paid ticks).trans
      (by gcongr : 16*(ticks.length+1)^2 ≤ 16*(tickWidth+1)^2)
    have zeroFee := (isZero_spec fuel).2.trans
      (Nat.mul_le_mul_left 4 (Nat.add_le_add_right fitsFuel 1))
    rw [drive,dite_eq_right nonzero]
    simp only [Nat.succ_mul]
    cases h : (phases.instruction (phases.prepare state).1).1 with
    | finished reason final =>
      simp only [finish]
      unfold counterBudget
      omega
    | advanced next event =>
      have pred := predCore_spec fuel
      have inc := increment_spec true ticks
      have predFee := pred.2.2.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right fitsFuel 1))
      have incFee := inc.2.2.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right ticksFit 1))
      let due := work+(phases.prepare state).2+(phases.instruction (phases.prepare state).1).2+1
      let counterDue := counters+(isZero fuel).2+(predCore fuel).2+(increment true ticks).2+4
      have future := ih _ next (addEvent event seen) (increment true ticks).1 due counterDue
        (pred.2.1.trans fitsFuel) reduced (by omega : (increment true ticks).1.length+n ≤ tickWidth)
      unfold counterBudget counterDue at future
      simp only [Nat.add_mul,Nat.one_mul] at future
      apply future.trans
      unfold counterBudget
      omega

private theorem pred_zeros (fuel : Bits) (positive : 0 < value fuel) :
    (isZero fuel).2+(predCore fuel).2+4+12*(predCore fuel).1.count false =
      24+12*fuel.count false := by
  induction fuel with
  | nil => exact False.elim (Nat.lt_irrefl 0 positive)
  | cons bit rest ih =>
    cases bit with
    | false =>
      have remaining : 0 < value rest := by
        simp only [value,Bool.toNat_false,Nat.zero_add] at positive
        omega
      have balance := ih remaining
      simp [isZero,predCore] at balance ⊢
      omega
    | true =>
      simp [isZero,predCore]
      omega

private theorem inc_ones (ticks : Bits) :
    (increment true ticks).2+8*(increment true ticks).1.count true ≤ 12+8*ticks.count true := by
  induction ticks with
  | nil => decide
  | cons bit rest ih =>
    cases bit with
    | false => simp [increment]; omega
    | true => simp [increment] at ih ⊢; omega

private theorem increment_width (ticks : Bits) (width : Nat) (fits : ticks.length ≤ width)
    (below : value ticks+1 < 2^width) : (increment true ticks).1.length ≤ width := by
  induction ticks generalizing width with
  | nil =>
    cases width with
    | zero => simp [value] at below
    | succ width => simp [increment]
  | cons bit rest ih =>
    cases width with
    | zero => simp at fits
    | succ width =>
      have restFits : rest.length ≤ width := by simpa using fits
      cases bit with
      | false =>
        simpa only [increment,List.length_cons] using fits
      | true =>
        simp only [value,Bool.toNat_true,pow_succ] at below
        have restBelow : value rest+1 < 2^width := by omega
        simpa only [increment,List.length_cons] using Nat.succ_le_succ (ih width restFits restBelow)

def potential (fuel ticks : Bits) : Nat := 12*fuel.count false+8*ticks.count true

private theorem advance_amortized (fuel ticks : Bits) (positive : 0 < value fuel) :
    (isZero fuel).2+(predCore fuel).2+(increment true ticks).2+4+
      potential (predCore fuel).1 (increment true ticks).1 ≤ 36+potential fuel ticks := by
  have fuelBalance := pred_zeros fuel positive
  have tickBalance := inc_ones ticks
  unfold potential
  omega

theorem drive_counters_amortized {slots threshold : Nat} {table : Vector (Instruction slots) slots}
    (phases : Phases table threshold) (fuel : Bits) (state : State slots) (seen : List Event)
    (ticks : Bits) (work counters fuelWidth tickWidth : Nat)
    (fitsFuel : fuel.length ≤ fuelWidth) (fitsTicks : ticks.length ≤ tickWidth)
    (remainingFits : value ticks+value fuel < 2^tickWidth) :
    (drive phases fuel state seen ticks work counters).2 ≤ counters+
      36*value fuel+potential fuel ticks+4*(fuelWidth+1)+4+16*(tickWidth+1)^2 := by
  generalize exactFuel : value fuel = available at *
  induction available generalizing fuel state seen ticks work counters with
  | zero =>
    have empty := (isZero_spec fuel).1.mpr exactFuel
    have zeroFee := (isZero_spec fuel).2.trans
      (Nat.mul_le_mul_left 4 (Nat.add_le_add_right fitsFuel 1))
    have decode := (BinaryNaturalView.decode_paid ticks).trans
      (by gcongr : 16*(ticks.length+1)^2 ≤ 16*(tickWidth+1)^2)
    rw [drive,dite_eq_left empty]
    simp only [finish,Nat.mul_zero,Nat.add_zero]
    omega
  | succ n ih =>
    have positive : 0 < value fuel := by omega
    have nonzero : (isZero fuel).1 ≠ true := fun empty => by
      have zero := (isZero_spec fuel).1.mp empty
      omega
    have reduced : value (predCore fuel).1 = n := by
      have smaller := (predCore_spec fuel).1 positive
      omega
    have decode := (BinaryNaturalView.decode_paid ticks).trans
      (by gcongr : 16*(ticks.length+1)^2 ≤ 16*(tickWidth+1)^2)
    have zeroFee := (isZero_spec fuel).2.trans
      (Nat.mul_le_mul_left 4 (Nat.add_le_add_right fitsFuel 1))
    rw [drive,dite_eq_right nonzero]
    dsimp only
    cases h : (phases.instruction (phases.prepare state).1).1 with
    | finished reason final =>
      simp only [finish]
      omega
    | advanced next event =>
      have pred := predCore_spec fuel
      have inc := increment_spec true ticks
      have balance := advance_amortized fuel ticks positive
      let due := work+(phases.prepare state).2+(phases.instruction (phases.prepare state).1).2+1
      let counterDue := counters+(isZero fuel).2+(predCore fuel).2+(increment true ticks).2+4
      have nextTicks := increment_width ticks tickWidth fitsTicks (by omega)
      have nextRemaining : value (increment true ticks).1+n < 2^tickWidth := by
        have nextValue := inc.1
        simp only [Bool.toNat_true] at nextValue
        omega
      have future := ih _ next (addEvent event seen) (increment true ticks).1 due counterDue
        (pred.2.1.trans fitsFuel) nextTicks reduced nextRemaining
      apply future.trans
      unfold counterDue
      omega

end DirectedFlowCutGap.DispatchBitCountersAmortized
