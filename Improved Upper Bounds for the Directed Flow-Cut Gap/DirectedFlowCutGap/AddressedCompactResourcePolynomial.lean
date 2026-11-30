import DirectedFlowCutGap.AddressedCompactExecution
import DirectedFlowCutGap.PhysicalIntegerRoundingCost

/-! Polynomial forms of the measured compact-controller budgets. Evaluation
in the naturals recovers the exact caps used by the instruction proof. -/
namespace DirectedFlowCutGap.AddressedCompactResourcePolynomial

open Polynomial
open AddressedCachedController (Machine)

private def interpreter {R : Type*} [Semiring R] (slots cells refs steps : R) : R :=
  let step := slots+16+128
  step*steps*(cells+refs+2*steps+1)^2+step*(cells+steps+1)*(refs+steps+1)

private def extentWork {R : Type*} [Semiring R] (heap : R) : R :=
  let cells := heap+1
  interpreter 5 cells cells (4*cells+1)+8*cells+8*(4*cells+2)+4*cells+16

def queryWork {R : Type*} [Semiring R] (heap key : R) : R :=
  let cells := heap+2*key+2
  let steps := 7*key+4*heap+6
  64*cells^3+8*key+33+interpreter 19 cells cells steps+8*(heap+steps+1)+4*heap+6

def lookupWork {R : Type*} [Semiring R] (heap base width : R) : R :=
  let key := base+3*width+3
  16*(2*width+1)+96*(key+2)+5+queryWork heap key+8*heap+18

private def recordWord {R : Type*} [Semiring R] (width : R) : R := 100*(width+4)

private def allocationWork {R : Type*} [Semiring R] (heap words indexWidth width : R) : R :=
  let fields := recordWord width
  let script := 6*fields+3
  let cells := words+4*width+2+(7*script+6)
  let fuel := 200*(width+4)^2+6+3*(40*fields+16*(width+3)+54)+1
  let generation := 512*(44*(width+width+4)+2)^2+128*(width+8)
  let operands := extentWork heap+4*(indexWidth+1)+64*(heap+1)+
    queryWork heap heap+queryWork (3*heap+1) heap+16
  operands+(generation+64*cells^3+18*script+25+interpreter 244 cells cells fuel+32*(fuel+1)+12)+8

private def allocationWidth {R : Type*} [Semiring R] (extent logical width : R) : R :=
  extent+width+8*logical*(width+1)+42*logical*(logical+1)

private def growth {R : Type*} [Semiring R] (base extent logical width : R) : R :=
  let W := allocationWidth extent logical width
  (4*W+2+(100*recordWord W+100))+2*(base+3*width+3)+1

private def instructionWork {R : Type*} [Semiring R] (slots heap base extent logical width : R) : R :=
  allocationWork heap heap width (allocationWidth extent logical width)+
    lookupWork heap base width+100*(width+1)+(slots+16)+32

def recordLimit {R : Type*} [Semiring R] (physical base extent logical width steps : R) : R :=
  physical+(steps+1)*growth base (extent+3*(steps+1)) (logical+steps) (width+steps)

def runLimit {R : Type*} [Semiring R] (slots physical base extent logical width steps : R) : R :=
  let records := recordLimit physical base extent logical width steps
  (steps+1)*(instructionWork slots records base (extent+3*(steps+1)) (logical+steps) (width+steps)+12)

theorem queryWork_nat (heap key : ℕ) :
    queryWork heap key=AddressedCompactReadback.queryBudget heap key := by
  unfold queryWork AddressedCompactReadback.queryBudget AddressedCachedHeapReadback.readBudget
  rfl

theorem lookupWork_nat (heap base width : ℕ) :
    lookupWork heap base width=AddressedCompactController.readerWork heap base width := by
  unfold lookupWork AddressedCompactController.readerWork AddressedCompactController.readKeyWidth
  simp only [queryWork_nat]

theorem growth_nat (base extent logical width : ℕ) :
    growth base extent logical width=AddressedCompactController.stepCells base extent logical width := rfl

theorem instructionWork_nat (slots heap base extent logical width : ℕ) :
    instructionWork slots heap base extent logical width=AddressedCompactController.stepWork slots heap base extent logical width := by
  unfold instructionWork AddressedCompactController.stepWork allocationWork
    AddressedCompactAllocationResources.work AddressedCompactScriptResources.appendBudget lookupWork
    AddressedCompactController.readerWork extentWork AddressedCompactReadback.operandBudget
  simp only [queryWork_nat]
  rfl

theorem recordLimit_nat (physical base extent logical width steps : ℕ) :
    recordLimit physical base extent logical width steps=
      physical+(steps+1)*AddressedCompactController.stepCells base (extent+3*(steps+1)) (logical+steps) (width+steps) := rfl

theorem runLimit_nat (slots physical base extent logical width steps : ℕ) :
    runLimit slots physical base extent logical width steps=
      (steps+1)*(AddressedCompactController.stepWork slots (recordLimit physical base extent logical width steps)
        base (extent+3*(steps+1)) (logical+steps) (width+steps)+12) := by
  unfold runLimit
  simp only [instructionWork_nat]

theorem queryWork_eval (heap key : Polynomial ℕ) (x : ℕ) :
    (queryWork heap key).eval x=queryWork (heap.eval x) (key.eval x) := by
  simp only [queryWork,interpreter,eval_mul,eval_add,eval_pow,eval_ofNat,eval_one]

theorem lookupWork_eval (heap base width : Polynomial ℕ) (x : ℕ) :
    (lookupWork heap base width).eval x=lookupWork (heap.eval x) (base.eval x) (width.eval x) := by
  simp only [lookupWork,queryWork_eval,eval_add,eval_mul,eval_ofNat,eval_one]

theorem recordLimit_eval (physical base extent logical width steps : Polynomial ℕ) (x : ℕ) :
    (recordLimit physical base extent logical width steps).eval x=
      recordLimit (physical.eval x) (base.eval x) (extent.eval x) (logical.eval x) (width.eval x) (steps.eval x) := by
  simp only [recordLimit,growth,allocationWidth,recordWord,eval_add,eval_mul,eval_ofNat,eval_one]

theorem runLimit_eval (slots physical base extent logical width steps : Polynomial ℕ) (x : ℕ) :
    (runLimit slots physical base extent logical width steps).eval x=
      runLimit (slots.eval x) (physical.eval x) (base.eval x) (extent.eval x) (logical.eval x) (width.eval x) (steps.eval x) := by
  simp only [runLimit,instructionWork,allocationWork,allocationWidth,lookupWork,recordWord,queryWork_eval,
    extentWork,interpreter,recordLimit_eval,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

@[gcongr] theorem lookupWork_mono {P A B P' A' B' : ℕ}
    (physical : P≤P') (base : A≤A') (width : B≤B') :
    lookupWork P A B≤lookupWork P' A' B' := by
  dsimp only [lookupWork,queryWork,interpreter]
  gcongr

@[gcongr] theorem recordLimit_mono_args {P A E H B t P' A' E' H' B' t' : ℕ}
    (physical : P≤P') (base : A≤A') (extent : E≤E') (logical : H≤H') (width : B≤B') (steps : t≤t') :
    recordLimit P A E H B t≤recordLimit P' A' E' H' B' t' := by
  dsimp only [recordLimit,growth,allocationWidth,recordWord]
  gcongr

@[gcongr] theorem runLimit_mono_args {C P A E H B t P' A' E' H' B' t' : ℕ}
    (physical : P≤P') (base : A≤A') (extent : E≤E') (logical : H≤H') (width : B≤B') (steps : t≤t') :
    runLimit C P A E H B t≤runLimit C P' A' E' H' B' t' := by
  rw [runLimit_nat,runLimit_nat]
  apply Nat.mul_le_mul (Nat.add_le_add_right steps 1)
  apply Nat.add_le_add_right
  exact AddressedCompactController.stepWork_mono
    (recordLimit_mono_args physical base extent logical width steps) base
    (Nat.add_le_add extent (Nat.mul_le_mul_left 3 (Nat.add_le_add_right steps 1)))
    (Nat.add_le_add logical steps) (Nat.add_le_add width steps)

theorem recordLimit_mono (physical base extent logical width : ℕ) {a b : ℕ} (le : a≤b) :
    recordLimit physical base extent logical width a≤recordLimit physical base extent logical width b := by
  simpa only [recordLimit_eval,eval_C,eval_X] using
    PhysicalIntegerRoundingCost.eval_mono (recordLimit (C physical) (C base) (C extent) (C logical) (C width) X) le

theorem runLimit_mono (slots physical base extent logical width : ℕ) {a b : ℕ} (le : a≤b) :
    runLimit slots physical base extent logical width a≤runLimit slots physical base extent logical width b := by
  simpa only [runLimit_eval,eval_C,eval_X] using
    PhysicalIntegerRoundingCost.eval_mono
      (runLimit (C slots) (C physical) (C base) (C extent) (C logical) (C width) X) le

end DirectedFlowCutGap.AddressedCompactResourcePolynomial
