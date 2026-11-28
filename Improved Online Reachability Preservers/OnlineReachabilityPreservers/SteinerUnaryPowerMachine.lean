import OnlineReachabilityPreservers.SteinerHeightIndexWork
import OnlineReachabilityPreservers.SteinerUnaryProductMachine
import OnlineReachabilityPreservers.SteinerStackFrame
import OnlineReachabilityPreservers.SteinerStackReturn

/-! Reuse one unary base for fixed powers and bounded history counts. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PowerProduct := steinerUnaryProductMachine
private instance : Fintype PowerProduct.Λ := PowerProduct.ΛFin
private instance : Fintype PowerProduct.σ := PowerProduct.σFin

private inductive PowerLabel where
  | exponent | base | next | copy | restore | previous | product (label : PowerProduct.Λ) | addUnit | clear
  deriving Fintype

private abbrev PowerRegister := Option Bool × PowerProduct.σ
private abbrev PowerProgram := StackMachineTag.Program (Fin 8) Bool PowerLabel PowerRegister

private def powerInitial : PowerRegister := (none,PowerProduct.initialState)
private def powerNext (label : PowerLabel) : PowerProgram := load (fun _ => powerInitial) (goto fun _ => label)
private def powerPop (slot : Fin 8) (code : PowerProgram) : PowerProgram :=
  pop slot (fun _ seen => (seen,PowerProduct.initialState)) code

private def powerTag : StackMachineTag Bool Bool PowerProduct.Λ PowerLabel PowerProduct.σ PowerRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .product
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def powerSlots : Fin 5 ↪ Fin 8 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) h)

private def powerProductReturn (addOne : Bool) : PowerLabel := if addOne then .addUnit else .next

private def powerProductCode (addOne : Bool) : PowerLabel → StackMachineTag.Program (Fin 5) Bool PowerLabel PowerRegister
  | .product label => powerTag.returningStatement (powerProductReturn addOne) (PowerProduct.m label)
  | _ => halt

private def powerStart : PowerLabel := .product PowerProduct.main

private def powerProgram (addOne : Bool) : PowerLabel → PowerProgram
  | .exponent => powerPop 0 <| branch (fun r => r.1 == some true)
      (push 7 (fun _ => true) (powerNext .exponent)) (powerNext .base)
  | .base => powerPop 0 <| branch (fun r => r.1.isSome)
      (push 5 (fun _ => true) (powerNext .base)) (push 4 (fun _ => true) (powerNext .next))
  | .next => powerPop 7 <| branch (fun r => r.1.isSome)
      (push 0 (fun _ => false) (powerNext .copy)) (powerNext .clear)
  | .copy => powerPop 5 <| branch (fun r => r.1.isSome)
      (push 0 (fun _ => true) <| push 6 (fun _ => true) (powerNext .copy)) (powerNext .restore)
  | .restore => powerPop 6 <| branch (fun r => r.1.isSome)
      (push 5 (fun _ => true) (powerNext .restore)) (push 0 (fun _ => false) (powerNext .previous))
  | .previous => powerPop 4 <| branch (fun r => r.1.isSome)
      (push 0 (fun _ => true) (powerNext .previous)) (powerNext powerStart)
  | .product label => StackIndexEmbedding.statement powerSlots (powerProductCode addOne (.product label))
  | .addUnit => push 4 (fun _ => true) (powerNext .next)
  | .clear => powerPop 5 <| branch (fun r => r.1.isSome)
      (powerNext .clear) (load (fun _ => powerInitial) halt)

private abbrev unaryRepeatedProductMachine (addOne : Bool) : FinTM2 where
  K := Fin 8
  k₀ := 0
  k₁ := 4
  Γ _ := Bool
  Λ := PowerLabel
  main := .exponent
  σ := PowerRegister
  initialState := powerInitial
  m := powerProgram addOne

/-- Multiply by the archived base once per unary exponent tally.
The zero exponent starts with a single tally, including at base zero. -/
abbrev steinerUnaryPowerMachine : FinTM2 := unaryRepeatedProductMachine false

/-- Start at one and add a unit after each multiplication by the base. -/
abbrev steinerUnaryHistoryCountMachine : FinTM2 := unaryRepeatedProductMachine true

private def powerTallies (n : ℕ) : List Bool := List.replicate n true

private def powerTapes (word result base work count : List Bool) : Fin 8 → List Bool :=
  ![word,[],[],[],result,base,work,count]

private def powerCfg (label : Option PowerLabel) (word result base work count : List Bool) :
    steinerUnaryPowerMachine.Cfg := ⟨label,powerInitial,powerTapes word result base work count⟩

private theorem powerUpdate0 (word result base work count newWord : List Bool) :
    Function.update (powerTapes word result base work count) 0 newWord = powerTapes newWord result base work count := by
  funext i
  fin_cases i <;> simp [powerTapes,Function.update]

private theorem powerUpdate4 (word result base work count newWord : List Bool) :
    Function.update (powerTapes word result base work count) 4 newWord = powerTapes word newWord base work count := by
  funext i
  fin_cases i <;> simp [powerTapes,Function.update]

private theorem powerUpdate5 (word result base work count newWord : List Bool) :
    Function.update (powerTapes word result base work count) 5 newWord = powerTapes word result newWord work count := by
  funext i
  fin_cases i <;> simp [powerTapes,Function.update]

private theorem powerUpdate6 (word result base work count newWord : List Bool) :
    Function.update (powerTapes word result base work count) 6 newWord = powerTapes word result base newWord count := by
  funext i
  fin_cases i <;> simp [powerTapes,Function.update]

private theorem powerUpdate7 (word result base work count newWord : List Bool) :
    Function.update (powerTapes word result base work count) 7 newWord = powerTapes word result base work newWord := by
  funext i
  fin_cases i <;> simp [powerTapes,Function.update]

private abbrev PowerRun (addOne : Bool) (a b : steinerUnaryPowerMachine.Cfg) (time : ℕ) :=
  EvalsToInTime (unaryRepeatedProductMachine addOne).step a (some b) time

private def powerOne (addOne : Bool) {a b : steinerUnaryPowerMachine.Cfg}
    (move : (unaryRepeatedProductMachine addOne).step a = some b) : PowerRun addOne a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def powerThen (addOne : Bool) {a b c : steinerUnaryPowerMachine.Cfg} {x y : ℕ}
    (first : PowerRun addOne a b x) (second : PowerRun addOne b c y) : PowerRun addOne a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def powerRelax (addOne : Bool) {a b : steinerUnaryPowerMachine.Cfg} {x y : ℕ}
    (run : PowerRun addOne a b x) (bound : x ≤ y) : PowerRun addOne a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem powerAppend_push (n : ℕ) (tail : List Bool) :
    powerTallies n++true::tail = powerTallies (n+1)++tail := by
  simp only [powerTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem powerExponent_push (addOne : Bool) (word count : List Bool) :
    (unaryRepeatedProductMachine addOne).step (powerCfg (some .exponent) (true::word) [] [] [] count) =
      some (powerCfg (some .exponent) word [] [] [] (true::count)) := by
  simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerPop,
    powerNext,powerUpdate0,powerUpdate7]
  rfl

private theorem powerExponent_end (addOne : Bool) (word count : List Bool) :
    (unaryRepeatedProductMachine addOne).step (powerCfg (some .exponent) (false::word) [] [] [] count) =
      some (powerCfg (some .base) word [] [] [] count) := by
  simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerPop,
    powerNext,powerUpdate0]
  rfl

private def powerExponent (addOne : Bool) (e : ℕ) (word count : List Bool) :
    PowerRun addOne (powerCfg (some .exponent) (powerTallies e++false::word) [] [] [] count)
      (powerCfg (some .base) word [] [] [] (powerTallies e++count)) (e+1) := by
  induction e generalizing count with
  | zero => exact powerOne addOne (powerExponent_end addOne word count)
  | succ e ih =>
    have run := powerThen addOne (powerOne addOne (powerExponent_push addOne _ count)) (ih (true::count))
    rw [powerAppend_push] at run
    exact powerRelax addOne run (by omega)

private theorem powerBase_push (addOne : Bool) (word base count : List Bool) :
    (unaryRepeatedProductMachine addOne).step (powerCfg (some .base) (true::word) [] base [] count) =
      some (powerCfg (some .base) word [] (true::base) [] count) := by
  simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerPop,
    powerNext,powerUpdate0,powerUpdate5,powerUpdate4]
  rfl

private theorem powerBase_end (addOne : Bool) (base count : List Bool) :
    (unaryRepeatedProductMachine addOne).step (powerCfg (some .base) [] [] base [] count) =
      some (powerCfg (some .next) [] [true] base [] count) := by
  simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerPop,
    powerNext,powerUpdate0,powerUpdate5,powerUpdate4]
  rfl

private def powerBase (addOne : Bool) (n : ℕ) (base count : List Bool) :
    PowerRun addOne (powerCfg (some .base) (powerTallies n) [] base [] count)
      (powerCfg (some .next) [] [true] (powerTallies n++base) [] count) (n+1) := by
  induction n generalizing base with
  | zero => exact powerOne addOne (powerBase_end addOne base count)
  | succ n ih =>
    have run := powerThen addOne (powerOne addOne (powerBase_push addOne _ base count)) (ih (true::base))
    rw [powerAppend_push] at run
    exact powerRelax addOne run (by omega)

private theorem powerNext_more (addOne : Bool) (result base count : List Bool) :
    (unaryRepeatedProductMachine addOne).step (powerCfg (some .next) [] result base [] (true::count)) =
      some (powerCfg (some .copy) [false] result base [] count) := by
  simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerPop,
    powerNext,powerUpdate0,powerUpdate7]
  rfl

private theorem powerNext_done (addOne : Bool) (result base : List Bool) :
    (unaryRepeatedProductMachine addOne).step (powerCfg (some .next) [] result base [] []) =
      some (powerCfg (some .clear) [] result base [] []) := by
  simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerPop,
    powerNext,powerUpdate0,powerUpdate7]
  rfl

private theorem powerCopy_push (addOne : Bool) (word result base work count : List Bool) :
    (unaryRepeatedProductMachine addOne).step (powerCfg (some .copy) word result (true::base) work count) =
      some (powerCfg (some .copy) (true::word) result base (true::work) count) := by
  simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerPop,
    powerNext,powerUpdate0,powerUpdate5,powerUpdate6]
  rfl

private theorem powerCopy_end (addOne : Bool) (word result work count : List Bool) :
    (unaryRepeatedProductMachine addOne).step (powerCfg (some .copy) word result [] work count) =
      some (powerCfg (some .restore) word result [] work count) := by
  simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerPop,
    powerNext,powerUpdate0,powerUpdate5,powerUpdate6]
  rfl

private def powerCopy (addOne : Bool) (n : ℕ) (word result work count : List Bool) :
    PowerRun addOne (powerCfg (some .copy) word result (powerTallies n) work count)
      (powerCfg (some .restore) (powerTallies n++word) result [] (powerTallies n++work) count) (n+1) := by
  induction n generalizing word work with
  | zero => exact powerOne addOne (powerCopy_end addOne word result work count)
  | succ n ih =>
    have run := powerThen addOne (powerOne addOne (powerCopy_push addOne word result _ work count)) (ih (true::word) (true::work))
    rw [powerAppend_push,powerAppend_push] at run
    exact powerRelax addOne run (by omega)

private theorem powerRestore_push (addOne : Bool) (word result base work count : List Bool) :
    (unaryRepeatedProductMachine addOne).step (powerCfg (some .restore) word result base (true::work) count) =
      some (powerCfg (some .restore) word result (true::base) work count) := by
  simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerPop,
    powerNext,powerUpdate0,powerUpdate5,powerUpdate6]
  rfl

private theorem powerRestore_end (addOne : Bool) (word result base count : List Bool) :
    (unaryRepeatedProductMachine addOne).step (powerCfg (some .restore) word result base [] count) =
      some (powerCfg (some .previous) (false::word) result base [] count) := by
  simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerPop,
    powerNext,powerUpdate0,powerUpdate5,powerUpdate6]
  rfl

private def powerRestore (addOne : Bool) (n : ℕ) (word result base count : List Bool) :
    PowerRun addOne (powerCfg (some .restore) word result base (powerTallies n) count)
      (powerCfg (some .previous) (false::word) result (powerTallies n++base) [] count) (n+1) := by
  induction n generalizing base with
  | zero => exact powerOne addOne (powerRestore_end addOne word result base count)
  | succ n ih =>
    have run := powerThen addOne (powerOne addOne (powerRestore_push addOne word result base _ count)) (ih (true::base))
    rw [powerAppend_push] at run
    exact powerRelax addOne run (by omega)

private theorem powerPrevious_push (addOne : Bool) (word result base count : List Bool) :
    (unaryRepeatedProductMachine addOne).step (powerCfg (some .previous) word (true::result) base [] count) =
      some (powerCfg (some .previous) (true::word) result base [] count) := by
  simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerPop,
    powerNext,powerUpdate0,powerUpdate4]
  rfl

private theorem powerPrevious_end (addOne : Bool) (word base count : List Bool) :
    (unaryRepeatedProductMachine addOne).step (powerCfg (some .previous) word [] base [] count) =
      some (powerCfg (some powerStart) word [] base [] count) := by
  simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerPop,
    powerNext,powerUpdate4]
  rfl

private def powerPrevious (addOne : Bool) (q : ℕ) (word base count : List Bool) :
    PowerRun addOne (powerCfg (some .previous) word (powerTallies q) base [] count)
      (powerCfg (some powerStart) (powerTallies q++word) [] base [] count) (q+1) := by
  induction q generalizing word with
  | zero => exact powerOne addOne (powerPrevious_end addOne word base count)
  | succ q ih =>
    have run := powerThen addOne (powerOne addOne (powerPrevious_push addOne word _ base count)) (ih (true::word))
    rw [powerAppend_push] at run
    exact powerRelax addOne run (by omega)

private noncomputable def powerProductMounted (addOne : Bool) (base count : List Bool) (c : PowerProduct.Cfg) :
    steinerUnaryPowerMachine.Cfg :=
  StackIndexEmbedding.configuration powerSlots (powerTapes [] [] base [] count)
    (powerTag.returningConfiguration (powerProductReturn addOne) c)

private theorem powerProduct_step (addOne : Bool) (base count : List Bool) {a b : PowerProduct.Cfg}
    (move : PowerProduct.step a = some b) :
    (unaryRepeatedProductMachine addOne).step (powerProductMounted addOne base count a) =
      some (powerProductMounted addOne base count b) := by
  have tagged := powerTag.step_embedded_return (powerProductReturn addOne) (base := PowerProduct.m)
    (host := powerProductCode addOne) (fun _ => rfl) move
  have mounted := StackIndexEmbedding.step_on powerSlots (base := powerProductCode addOne)
    (powerTapes [] [] base [] count) (powerTag.returningConfiguration (powerProductReturn addOne) a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem powerProduct_tapes (addOne : Bool) (word result base count : List Bool) (c : PowerProduct.Cfg)
    (shape : c.stk = ![word,[],[],[],result]) :
    (powerProductMounted addOne base count c).stk = powerTapes word result base [] count := by
  change StackIndexEmbedding.tapesAt powerSlots (fun k => (c.stk k).map id)
    (powerTapes [] [] base [] count) = _
  funext j
  by_cases found : ∃ i, powerSlots i = j
  · obtain ⟨i,rfl⟩ := found
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have absent : ∀ i, powerSlots i ≠ j := fun i same => found ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra powerSlots _ _ absent]
    have outside0 : j ≠ 0 := fun same => absent 0 same.symm
    have outside4 : j ≠ 4 := fun same => absent 4 same.symm
    have same0 := congrFun (powerUpdate0 [] [] base [] count word) j
    have same4 := congrFun (powerUpdate4 word [] base [] count result) j
    rw [Function.update_of_ne outside0] at same0
    rw [Function.update_of_ne outside4] at same4
    exact same0.trans same4

private theorem powerProduct_init (addOne : Bool) (word base count : List Bool) :
    powerProductMounted addOne base count (initList PowerProduct word) =
      powerCfg (some powerStart) word [] base [] count := by
  apply congrArg (fun tapes : Fin 8 → List Bool =>
    (⟨some powerStart,powerInitial,tapes⟩ : steinerUnaryPowerMachine.Cfg))
  exact powerProduct_tapes addOne word [] base count _ (by funext j; fin_cases j <;> rfl)

private theorem powerProduct_halt (addOne : Bool) (result base count : List Bool) :
    powerProductMounted addOne base count (haltList PowerProduct result) =
      powerCfg (some (powerProductReturn addOne)) [] result base [] count := by
  apply congrArg (fun tapes : Fin 8 → List Bool =>
    (⟨some (powerProductReturn addOne),powerInitial,tapes⟩ : steinerUnaryPowerMachine.Cfg))
  exact powerProduct_tapes addOne [] result base count _ (by funext j; fin_cases j <;> rfl)

private theorem powerProductInput (q n : ℕ) :
    encodeSteinerUnaryProductRequests [(q,n)] = powerTallies q++false::(powerTallies n++[false]) := by
  change (powerTallies q++false::(powerTallies n++[false]))++[] = _
  exact List.append_nil _

private noncomputable def powerProductRun (addOne : Bool) (q n : ℕ) (count : List Bool) :
    let Y := q+n+2
    PowerRun addOne (powerCfg (some powerStart) (powerTallies q++false::(powerTallies n++[false])) [] (powerTallies n) [] count)
      (powerCfg (some (powerProductReturn addOne)) [] (powerTallies (q*n)) (powerTallies n) [] count) (Y^2+4*Y+1) := by
  let run := steinerUnaryProductMachine_run [(q,n)]
  let steps := run.steps
  have moved := iterate_map_some (powerProductMounted addOne (powerTallies n) count)
    (fun move => powerProduct_step addOne (powerTallies n) count move) steps run.evals_in_steps
  rw [powerProduct_init addOne,powerProduct_halt addOne,powerProductInput] at moved
  have cost := steinerUnaryProductSteps_le [(q,n)]
  rw [powerProductInput] at cost
  simp only [powerTallies,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at cost
  have length_eq : q+(n+1+1) = q+n+2 := by omega
  rw [length_eq] at cost
  have output (a : ℕ) : encodeSteinerUnaryProductCount a = powerTallies a := rfl
  simp only [output,steinerUnaryProductSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at moved
  exact ⟨⟨steps,moved⟩,run.steps_le_m.trans cost⟩

private theorem powerClear_push (addOne : Bool) (result base : List Bool) :
    (unaryRepeatedProductMachine addOne).step (powerCfg (some .clear) [] result (true::base) [] []) =
      some (powerCfg (some .clear) [] result base [] []) := by
  simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerPop,
    powerNext,powerUpdate5]
  rfl

private theorem powerClear_end (addOne : Bool) (result : List Bool) :
    (unaryRepeatedProductMachine addOne).step (powerCfg (some .clear) [] result [] [] []) =
      some (powerCfg none [] result [] [] []) := by
  simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerPop,
    powerUpdate5]
  rfl

private def powerClear (addOne : Bool) (result : List Bool) (n : ℕ) :
    PowerRun addOne (powerCfg (some .clear) [] result (powerTallies n) [] [])
      (powerCfg none [] result [] [] []) (n+1) := by
  induction n with
  | zero => exact powerOne addOne (powerClear_end addOne result)
  | succ n ih => exact powerRelax addOne (powerThen addOne (powerOne addOne (powerClear_push addOne result _)) ih) (by omega)

private def powerStepIncrement (addOne : Bool) : ℕ := if addOne then 1 else 0

private def repeatedProductValue (addOne : Bool) (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => repeatedProductValue addOne n e*n+powerStepIncrement addOne

private theorem repeatedProductValue_bound (addOne : Bool) (n e : ℕ) :
    repeatedProductValue addOne n e ≤ (n+1)^e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have unit : powerStepIncrement addOne ≤ 1 := by cases addOne <;> decide
    have positive : 0 < (n+1)^e := pow_pos (by omega) _
    calc
      _ ≤ (n+1)^e*n+1 := Nat.add_le_add (Nat.mul_le_mul_right n ih) unit
      _ ≤ (n+1)^e*(n+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ = _ := (pow_succ _ _).symm

private theorem repeatedProductValue_power (n e : ℕ) : repeatedProductValue false n e = n^e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [repeatedProductValue,ih,powerStepIncrement,Bool.false_eq_true,ite_false,Nat.add_zero,pow_succ]

private theorem repeatedProductValue_histories (n h : ℕ) :
    repeatedProductValue true n h = heightLexBlockCount n h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [repeatedProductValue,ih,powerStepIncrement,ite_true,heightLexBlockCount,Nat.mul_comm]

private def powerAddUnit (addOne : Bool) (q n : ℕ) (count : List Bool) :
    PowerRun addOne (powerCfg (some (powerProductReturn addOne)) [] (powerTallies q) (powerTallies n) [] count)
      (powerCfg (some .next) [] (powerTallies (q+powerStepIncrement addOne)) (powerTallies n) [] count) (powerStepIncrement addOne) := by
  cases addOne with
  | false => exact ⟨⟨0,rfl⟩,le_rfl⟩
  | true =>
    apply powerOne true
    simp only [FinTM2.step,unaryRepeatedProductMachine,powerCfg,TM2.step,TM2.stepAux,powerProgram,powerProductReturn,
      powerNext,powerUpdate4,ite_true]
    rfl

private noncomputable def powerCycle (addOne : Bool) (q n count : ℕ) :
    let Y := q+n+2
    PowerRun addOne (powerCfg (some .next) [] (powerTallies q) (powerTallies n) [] (powerTallies (count+1)))
      (powerCfg (some .next) [] (powerTallies (q*n+powerStepIncrement addOne)) (powerTallies n) [] (powerTallies count))
      (Y^2+6*Y+8+powerStepIncrement addOne) := by
  have start := powerOne addOne (powerNext_more addOne (powerTallies q) (powerTallies n) (powerTallies count))
  have copy := powerCopy addOne n [false] (powerTallies q) [] (powerTallies count)
  rw [List.append_nil] at copy
  have restore := powerRestore addOne n (powerTallies n++[false]) (powerTallies q) [] (powerTallies count)
  rw [List.append_nil] at restore
  have previous := powerPrevious addOne q (false::(powerTallies n++[false])) (powerTallies n) (powerTallies count)
  have frame := powerThen addOne (powerThen addOne (powerThen addOne start copy) restore) previous
  have product := powerThen addOne (powerProductRun addOne q n (powerTallies count))
    (powerAddUnit addOne (q*n) n (powerTallies count))
  have run := powerThen addOne frame product
  change PowerRun addOne _ _ ((q+n+2)^2+6*(q+n+2)+8+powerStepIncrement addOne)
  exact powerRelax addOne run (by omega)

private noncomputable def powerRounds (addOne : Bool) (n past remaining P : ℕ)
    (wordBound : ∀ k, k < remaining → repeatedProductValue addOne n (past+k)+n+2 ≤ P) :
    PowerRun addOne (powerCfg (some .next) [] (powerTallies (repeatedProductValue addOne n past))
      (powerTallies n) [] (powerTallies remaining))
      (powerCfg (some .next) [] (powerTallies (repeatedProductValue addOne n (past+remaining))) (powerTallies n) [] [])
      (remaining*(P^2+6*P+8+powerStepIncrement addOne)) := by
  induction remaining generalizing past with
  | zero =>
    simp only [Nat.add_zero,Nat.zero_mul]
    exact ⟨⟨0,rfl⟩,le_rfl⟩
  | succ remaining ih =>
    have first := powerCycle addOne (repeatedProductValue addOne n past) n remaining
    have stepValue : repeatedProductValue addOne n past*n+powerStepIncrement addOne =
      repeatedProductValue addOne n (past+1) := rfl
    rw [stepValue] at first
    have nextBound : ∀ k, k < remaining → repeatedProductValue addOne n (past+1+k)+n+2 ≤ P := by
      intro k small
      rw [show past+1+k = past+(k+1) by omega]
      exact wordBound (k+1) (by omega)
    have rest := ih (past+1) nextBound
    have run := powerThen addOne first rest
    rw [show past+1+remaining = past+(remaining+1) by omega] at run
    refine powerRelax addOne run ?_
    have firstLength : repeatedProductValue addOne n past+n+2 ≤ P := by
      simpa only [Nat.add_zero] using wordBound 0 (by omega)
    have square := Nat.pow_le_pow_left firstLength 2
    rw [Nat.succ_mul remaining (P^2+6*P+8+powerStepIncrement addOne)]
    omega

/-- Encode the exponent first, then its false delimiter, and finally the base. -/
def encodeSteinerUnaryPowerInput (e n : ℕ) : List Bool := powerTallies e++false::powerTallies n

/-- The output has one tally for each unit of the power. -/
def steinerUnaryPowerAnswer (e n : ℕ) : List Bool := powerTallies (n^e)

/-- The output counts the histories of length at most the supplied height. -/
def steinerUnaryHistoryCountAnswer (h n : ℕ) : List Bool := powerTallies (heightLexBlockCount n h)

private def repeatedProductTime (addOne : Bool) (e X : ℕ) : ℕ :=
  let P := (X+1)^e+X+2
  e*(P^2+6*P+8+powerStepIncrement addOne)+2*X+2

/-- This bound is polynomial in the input length when the exponent is fixed. -/
def steinerUnaryPowerTime (e X : ℕ) : ℕ :=
  let P := (X+1)^e+X+2
  e*(P^2+6*P+8)+2*X+2

/-- The block count has one extra transition after each multiplication. -/
def steinerUnaryHistoryCountTime (h X : ℕ) : ℕ :=
  let P := (X+1)^h+X+2
  h*(P^2+6*P+9)+2*X+2

private theorem power_init (addOne : Bool) (word : List Bool) :
    initList (unaryRepeatedProductMachine addOne) word = powerCfg (some .exponent) word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 8 → List Bool =>
    (⟨some .exponent,powerInitial,tapes⟩ : steinerUnaryPowerMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem power_halt (addOne : Bool) (result : List Bool) :
    haltList (unaryRepeatedProductMachine addOne) result = powerCfg none [] result [] [] [] := by
  apply congrArg (fun tapes : Fin 8 → List Bool =>
    (⟨none,powerInitial,tapes⟩ : steinerUnaryPowerMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private noncomputable def repeatedProductRun (addOne : Bool) (e n : ℕ) :
    let input := encodeSteinerUnaryPowerInput e n
    TM2OutputsInTime (unaryRepeatedProductMachine addOne) input (some (powerTallies (repeatedProductValue addOne n e)))
      (repeatedProductTime addOne e input.length) := by
  let X := (encodeSteinerUnaryPowerInput e n).length
  let P := (X+1)^e+X+2
  have xlen : X = e+1+n := by
    simp only [X,encodeSteinerUnaryPowerInput,powerTallies,List.length_append,List.length_cons,List.length_replicate]
    omega
  have stage := powerExponent addOne e (powerTallies n) []
  rw [List.append_nil] at stage
  have base := powerBase addOne n [] (powerTallies e)
  rw [List.append_nil] at base
  have wordBound : ∀ k, k < e → repeatedProductValue addOne n (0+k)+n+2 ≤ P := by
    intro k small
    have baseLe : n+1 ≤ X+1 := by omega
    have exponentLe : 0+k ≤ e := by omega
    have powerLe := (Nat.pow_le_pow_left baseLe (0+k)).trans
      (Nat.pow_le_pow_right (by omega : 0 < X+1) exponentLe)
    have valueLe := (repeatedProductValue_bound addOne n (0+k)).trans powerLe
    dsimp only [P]
    omega
  have rounds := powerRounds addOne n 0 e P wordBound
  rw [Nat.zero_add] at rounds
  let value := repeatedProductValue addOne n e
  have clear := powerThen addOne (powerOne addOne (powerNext_done addOne (powerTallies value) (powerTallies n)))
    (powerClear addOne _ n)
  have run := powerThen addOne (powerThen addOne (powerThen addOne stage base) rounds) clear
  change PowerRun addOne (initList (unaryRepeatedProductMachine addOne) (encodeSteinerUnaryPowerInput e n))
    (haltList (unaryRepeatedProductMachine addOne) (powerTallies value)) (repeatedProductTime addOne e X)
  rw [power_init,power_halt]
  refine powerRelax addOne run ?_
  change (e+1+(n+1))+e*(P^2+6*P+8+powerStepIncrement addOne)+(1+(n+1)) ≤
    e*(P^2+6*P+8+powerStepIncrement addOne)+2*X+2
  omega

/-- The native machine returns the exact natural power, with empty work stacks. -/
noncomputable def steinerUnaryPowerMachine_run (e n : ℕ) :
    let input := encodeSteinerUnaryPowerInput e n
    TM2OutputsInTime steinerUnaryPowerMachine input (some (steinerUnaryPowerAnswer e n))
      (steinerUnaryPowerTime e input.length) := by
  simpa only [repeatedProductValue_power,repeatedProductTime,steinerUnaryPowerTime,powerStepIncrement,Bool.false_eq_true,
    ite_false,Nat.add_zero,steinerUnaryPowerAnswer] using repeatedProductRun false e n

/-- The native history count uses the same archived base and exact products. -/
noncomputable def steinerUnaryHistoryCountMachine_run (h n : ℕ) :
    let input := encodeSteinerUnaryPowerInput h n
    TM2OutputsInTime steinerUnaryHistoryCountMachine input (some (steinerUnaryHistoryCountAnswer h n))
      (steinerUnaryHistoryCountTime h input.length) := by
  simpa only [repeatedProductValue_histories,repeatedProductTime,steinerUnaryHistoryCountTime,powerStepIncrement,ite_true,
    steinerUnaryHistoryCountAnswer] using repeatedProductRun true h n

/-- Each fixed natural exponent has a polynomial native transition certificate. -/
noncomputable def steinerUnaryPowerMachine_polytime (e : ℕ) :
    TM2ComputableInPolyTime (encodeSteinerUnaryPowerInput e) id (steinerUnaryPowerAnswer e) where
  tm := steinerUnaryPowerMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let P := (X+Polynomial.C 1)^e+X+Polynomial.C 2
    Polynomial.C e*(P^2+Polynomial.C 6*P+Polynomial.C 8)+Polynomial.C 2*X+Polynomial.C 2
  outputsFun n := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryPowerTime] using steinerUnaryPowerMachine_run e n

/-- The polynomial evaluates to the transition budget used in the exact run. -/
theorem steinerUnaryPowerTime_eval (e X : ℕ) :
    (steinerUnaryPowerMachine_polytime e).time.eval X = steinerUnaryPowerTime e X := by
  simp only [steinerUnaryPowerMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,steinerUnaryPowerTime]

/-- Enlarging the input-length cap preserves the fixed-exponent bound. -/
theorem steinerUnaryPowerTime_mono (e : ℕ) : Monotone (steinerUnaryPowerTime e) := by
  intro a b bound
  dsimp only [steinerUnaryPowerTime]
  gcongr

/-- At fixed height the native history count has a polynomial certificate. -/
noncomputable def steinerUnaryHistoryCountMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime (encodeSteinerUnaryPowerInput h) id (steinerUnaryHistoryCountAnswer h) where
  tm := steinerUnaryHistoryCountMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let P := (X+Polynomial.C 1)^h+X+Polynomial.C 2
    Polynomial.C h*(P^2+Polynomial.C 6*P+Polynomial.C 9)+Polynomial.C 2*X+Polynomial.C 2
  outputsFun n := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryHistoryCountTime] using steinerUnaryHistoryCountMachine_run h n

/-- The output length has the standard fixed-height history-count bound. -/
theorem steinerUnaryHistoryCountAnswer_length_le (h n : ℕ) :
    (steinerUnaryHistoryCountAnswer h n).length ≤ (n+1)^h := by
  simpa only [steinerUnaryHistoryCountAnswer,powerTallies,List.length_replicate] using heightLexBlockCount_le_pow n h

/-- The certificate evaluates to the explicit transition bound. -/
theorem steinerUnaryHistoryCountTime_eval (h X : ℕ) :
    (steinerUnaryHistoryCountMachine_polytime h).time.eval X = steinerUnaryHistoryCountTime h X := by
  simp only [steinerUnaryHistoryCountMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,steinerUnaryHistoryCountTime]

end OnlineReachabilityPreservers
