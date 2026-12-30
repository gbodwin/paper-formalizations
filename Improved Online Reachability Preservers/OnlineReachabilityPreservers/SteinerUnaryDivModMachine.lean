import OnlineReachabilityPreservers.SteinerUnaryQuotientMachine
import OnlineReachabilityPreservers.SteinerUnaryProductMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Use the native quotient and product to return the quotient and remainder together. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev DivModSymbol := Option Bool
private def divModTally : DivModSymbol := some true
private def divModTallies (n : ℕ) : List DivModSymbol := List.replicate n divModTally
private def divModProductEnd : DivModSymbol := some false

/-- The divisor, a delimiter, and the dividend use the existing quotient frame. -/
abbrev encodeSteinerUnaryDivMod (operands : ℕ × ℕ) : List (Option Bool) :=
  encodeSteinerUnaryQuotient operands

/-- The quotient word precedes the remainder word. -/
def steinerUnaryDivModAnswer (operands : ℕ × ℕ) : List (Option Bool) :=
  divModTallies (operands.1/operands.2)++none::divModTallies (operands.1%operands.2)

private abbrev DivModQuotient := steinerUnaryQuotientMachine
private abbrev DivModProduct := steinerUnaryProductMachine

private instance : Fintype DivModQuotient.Λ := DivModQuotient.ΛFin
private instance : Fintype DivModQuotient.σ := DivModQuotient.σFin
private instance : Fintype DivModProduct.Λ := DivModProduct.ΛFin
private instance : Fintype DivModProduct.σ := DivModProduct.σFin

private inductive DivModRead where
  | divisor | dividend | quotient
  deriving DecidableEq

private instance : Fintype DivModRead where
  elems := {.divisor,.dividend,.quotient}
  complete part := by cases part <;> decide

private inductive DivModMove where
  | quotientDivisor | productQuotient | productDivisor | remainder | outputQuotient
  deriving DecidableEq

private instance : Fintype DivModMove where
  elems := {.quotientDivisor,.productQuotient,.productDivisor,.remainder,.outputQuotient}
  complete part := by cases part <;> decide

private inductive DivModLabel where
  | read (part : DivModRead) | move (part : DivModMove)
  | quotient (label : DivModQuotient.Λ) | product (label : DivModProduct.Λ) | subtract
  deriving Fintype

private abbrev DivModRegister := Option DivModSymbol × DivModQuotient.σ × DivModProduct.σ
private abbrev DivModCode := StackMachineTag.Program (Fin 11) DivModSymbol DivModLabel DivModRegister
private abbrev DivModTapes := Fin 11 → List DivModSymbol

private def divModInitial : DivModRegister := (none,DivModQuotient.initialState,DivModProduct.initialState)
private def divModGoto (label : DivModLabel) : DivModCode := load (fun _ => divModInitial) (goto fun _ => label)
private def divModHalt : DivModCode := load (fun _ => divModInitial) halt
private def divModPop (slot : Fin 11) (rest : DivModCode) : DivModCode :=
  pop slot (fun _ seen => (seen,DivModQuotient.initialState,DivModProduct.initialState)) rest
private def divModPush (slot : Fin 11) (word : DivModSymbol) (rest : DivModCode) : DivModCode :=
  push slot (fun _ => word) rest

private def divModQuotientSlots : Fin 4 ↪ Fin 11 where
  toFun i := i.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 11 → ℕ) same)

private def divModProductSlots : Fin 5 ↪ Fin 11 where
  toFun i := i.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 11 → ℕ) same)

private def divModQuotientTag :
    StackMachineTag DivModSymbol DivModSymbol DivModQuotient.Λ DivModLabel DivModQuotient.σ DivModRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .quotient
  writeRegister r := (none,r,DivModProduct.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def divModProductTag :
    StackMachineTag Bool DivModSymbol DivModProduct.Λ DivModLabel DivModProduct.σ DivModRegister where
  writeSymbol := some
  readSymbol := id
  writeLabel := .product
  writeRegister r := (none,DivModQuotient.initialState,r)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def divModReadSource : DivModRead → Fin 11
  | .divisor | .dividend => 6
  | .quotient => 0

private def divModReadFirst : DivModRead → Fin 11
  | .divisor | .quotient => 7
  | .dividend => 0

private def divModReadSecond : DivModRead → Fin 11
  | .divisor => 8
  | .dividend => 9
  | .quotient => 5

private def divModReadAfter : DivModRead → DivModLabel
  | .divisor => .read .dividend
  | .dividend => .move .quotientDivisor
  | .quotient => .move .productQuotient

private def divModReadEnd (part : DivModRead) : DivModCode :=
  match part with
  | .divisor => divModGoto (divModReadAfter part)
  | .dividend => divModPush 0 none (divModGoto (divModReadAfter part))
  | .quotient => divModPush 0 divModProductEnd (divModGoto (divModReadAfter part))

private def divModMoveSource : DivModMove → Fin 11
  | .quotientDivisor | .productQuotient => 7
  | .productDivisor => 8
  | .remainder => 9
  | .outputQuotient => 5

private def divModMoveDest : DivModMove → Fin 11
  | .quotientDivisor | .productQuotient | .productDivisor => 0
  | .remainder | .outputQuotient => 10

private def divModMoveAfter : DivModMove → Option DivModLabel
  | .quotientDivisor => some (.quotient DivModQuotient.main)
  | .productQuotient => some (.move .productDivisor)
  | .productDivisor => some (.product DivModProduct.main)
  | .remainder => some (.move .outputQuotient)
  | .outputQuotient => none

private def divModMoveEnd : DivModMove → DivModCode
  | .productQuotient => divModPush 0 divModProductEnd (divModGoto (.move .productDivisor))
  | .remainder => divModPush 10 none (divModGoto (.move .outputQuotient))
  | .quotientDivisor => divModGoto (.quotient DivModQuotient.main)
  | .productDivisor => divModGoto (.product DivModProduct.main)
  | .outputQuotient => divModHalt

private def divModProgram : DivModLabel → DivModCode
  | .read part => divModPop (divModReadSource part) <| branch (fun r => r.1 == some divModTally)
    (divModPush (divModReadFirst part) divModTally <| divModPush (divModReadSecond part) divModTally
      (divModGoto (.read part))) (divModReadEnd part)
  | .move part => divModPop (divModMoveSource part) <| branch (fun r => r.1.isSome)
    (divModPush (divModMoveDest part) divModTally (divModGoto (.move part))) (divModMoveEnd part)
  | .quotient label => StackIndexEmbedding.statement divModQuotientSlots
      (divModQuotientTag.returningStatement (.read .quotient) (DivModQuotient.m label))
  | .product label => StackIndexEmbedding.statement divModProductSlots
      (divModProductTag.returningStatement .subtract (DivModProduct.m label))
  | .subtract => divModPop 4 <| branch (fun r => r.1.isSome)
      (divModPop 9 (divModGoto .subtract)) (divModGoto (.move .remainder))

/-- Compute the unary quotient and exact remainder, including the natural-number convention at divisor zero. -/
abbrev steinerUnaryDivModMachine : FinTM2 where
  K := Fin 11
  k₀ := 6
  k₁ := 10
  Γ _ := DivModSymbol
  Λ := DivModLabel
  σ := DivModRegister
  m := divModProgram
  main := .read .divisor
  initialState := divModInitial

private def divModCfg (label : Option DivModLabel) (tapes : DivModTapes) : steinerUnaryDivModMachine.Cfg :=
  ⟨label,divModInitial,tapes⟩

private def divModEmpty : DivModTapes := fun _ => []

private abbrev DivModRun (a b : steinerUnaryDivModMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryDivModMachine.step a (some b) clock
private def divModOne {a b : steinerUnaryDivModMachine.Cfg}
    (step : steinerUnaryDivModMachine.step a = some b) : DivModRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩
private def divModThen {a b c : steinerUnaryDivModMachine.Cfg} {x y : ℕ}
    (first : DivModRun a b x) (next : DivModRun b c y) : DivModRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next
private def divModWithin {a b : steinerUnaryDivModMachine.Cfg} {x y : ℕ}
    (run : DivModRun a b x) (fits : x ≤ y) : DivModRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private def divModMoveClose (part : DivModMove) (tapes : DivModTapes) : DivModTapes :=
  match part with
  | .productQuotient => Function.update tapes 0 (divModProductEnd::tapes 0)
  | .remainder => Function.update tapes 10 (none::tapes 10)
  | _ => tapes

private theorem divModMoveApart (part : DivModMove) : divModMoveSource part ≠ divModMoveDest part := by
  cases part <;> decide

private theorem divModMoveOne (part : DivModMove) (word : List DivModSymbol) (tapes : DivModTapes) :
    steinerUnaryDivModMachine.step (divModCfg (some (.move part))
      (Function.update tapes (divModMoveSource part) (divModTally::word))) =
      some (divModCfg (some (.move part))
        (Function.update (Function.update tapes (divModMoveDest part) (divModTally::tapes (divModMoveDest part)))
          (divModMoveSource part) word)) := by
  change some (TM2.stepAux (divModProgram (.move part)) divModInitial
    (Function.update tapes (divModMoveSource part) (divModTally::word))) = _
  simp only [divModProgram,divModPop,divModPush,divModGoto,TM2.stepAux,Function.update_self,Function.update_idem,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true]
  rw [Function.update_of_ne (divModMoveApart part).symm,Function.update_comm (divModMoveApart part)]
  rfl

private theorem divModMoveDone (part : DivModMove) (tapes : DivModTapes) :
    steinerUnaryDivModMachine.step (divModCfg (some (.move part)) (Function.update tapes (divModMoveSource part) [])) =
      some (divModCfg (divModMoveAfter part) (divModMoveClose part (Function.update tapes (divModMoveSource part) []))) := by
  change some (TM2.stepAux (divModProgram (.move part)) divModInitial (Function.update tapes (divModMoveSource part) [])) = _
  simp only [divModProgram,divModPop,TM2.stepAux,Function.update_self,Function.update_idem,List.head?_nil,List.tail_nil,
    Option.isSome_none,Bool.cond_false]
  cases part <;> rfl

private theorem divModTallies_addOne (n : ℕ) (tail : List DivModSymbol) :
    divModTallies (n+1)++tail = divModTallies n++divModTally::tail := by
  simp only [divModTallies,List.replicate_add,List.replicate_one,List.append_assoc,List.singleton_append]

private def divModMoveCount (part : DivModMove) (count : ℕ) (tapes : DivModTapes) :
    DivModRun (divModCfg (some (.move part)) (Function.update tapes (divModMoveSource part) (divModTallies count)))
      (divModCfg (divModMoveAfter part) (divModMoveClose part (Function.update
        (Function.update tapes (divModMoveDest part) (divModTallies count++tapes (divModMoveDest part)))
        (divModMoveSource part) []))) (count+1) := by
  induction count generalizing tapes with
  | zero => simpa only [divModTallies,List.replicate_zero,List.nil_append,Nat.zero_add,Function.update_eq_self] using
      divModOne (divModMoveDone part tapes)
  | succ count ih =>
    have first := divModOne (divModMoveOne part (divModTallies count) tapes)
    have next := ih (Function.update tapes (divModMoveDest part) (divModTally::tapes (divModMoveDest part)))
    have all := divModThen first next
    rw [divModTallies_addOne]
    simpa only [divModTallies,List.replicate_succ,Function.update_self,Function.update_idem,Nat.add_comm] using all

private def divModMoveFromEmpty (part : DivModMove) (count : ℕ) (tapes : DivModTapes)
    (blank : tapes (divModMoveSource part) = []) :
    DivModRun (divModCfg (some (.move part)) (Function.update tapes (divModMoveSource part) (divModTallies count)))
      (divModCfg (divModMoveAfter part) (divModMoveClose part (Function.update tapes
        (divModMoveDest part) (divModTallies count++tapes (divModMoveDest part))))) (count+1) := by
  let after := Function.update tapes (divModMoveDest part) (divModTallies count++tapes (divModMoveDest part))
  have clean : after (divModMoveSource part) = [] := (Function.update_of_ne (divModMoveApart part) _ _).trans blank
  have same : Function.update after (divModMoveSource part) [] = after :=
    (congrArg (Function.update after (divModMoveSource part)) clean.symm).trans (Function.update_eq_self _ _)
  have run := divModMoveCount part count tapes
  change DivModRun _ (divModCfg (divModMoveAfter part) (divModMoveClose part (Function.update after (divModMoveSource part) []))) _ at run
  rw [same] at run
  exact run

private def divModReadTail (part : DivModRead) (rest : List DivModSymbol) : List DivModSymbol :=
  match part with
  | .divisor => none::rest
  | _ => []

private def divModReadClose (part : DivModRead) (tapes : DivModTapes) : DivModTapes :=
  match part with
  | .divisor => tapes
  | .dividend => Function.update tapes 0 (none::tapes 0)
  | .quotient => Function.update tapes 0 (divModProductEnd::tapes 0)

private theorem divModReadApartFirst (part : DivModRead) : divModReadSource part ≠ divModReadFirst part := by
  cases part <;> decide

private theorem divModReadApartSecond (part : DivModRead) : divModReadSource part ≠ divModReadSecond part := by
  cases part <;> decide

private theorem divModReadDestApart (part : DivModRead) : divModReadFirst part ≠ divModReadSecond part := by
  cases part <;> decide

private def divModKeepTwo (part : DivModRead) (count : ℕ) (tapes : DivModTapes) : DivModTapes :=
  Function.update (Function.update tapes (divModReadFirst part) (divModTallies count++tapes (divModReadFirst part)))
    (divModReadSecond part) (divModTallies count++tapes (divModReadSecond part))

private theorem divModReadOne (part : DivModRead) (word : List DivModSymbol) (tapes : DivModTapes) :
    steinerUnaryDivModMachine.step (divModCfg (some (.read part))
      (Function.update tapes (divModReadSource part) (divModTally::word))) =
      some (divModCfg (some (.read part)) (Function.update (divModKeepTwo part 1 tapes) (divModReadSource part) word)) := by
  change some (TM2.stepAux (divModProgram (.read part)) divModInitial
    (Function.update tapes (divModReadSource part) (divModTally::word))) = _
  simp only [divModProgram,divModPop,divModPush,divModGoto,TM2.stepAux,Function.update_self,Function.update_idem,
    List.head?_cons,List.tail_cons,BEq.refl,Bool.cond_true,
    Function.update_of_ne (divModReadApartFirst part).symm,Function.update_of_ne (divModReadApartSecond part).symm,
    Function.update_of_ne (divModReadDestApart part).symm]
  rw [Function.update_comm (divModReadApartFirst part),Function.update_comm (divModReadApartSecond part)]
  rfl

private theorem divModReadDone (part : DivModRead) (rest : List DivModSymbol) (tapes : DivModTapes) :
    steinerUnaryDivModMachine.step
      (divModCfg (some (.read part)) (Function.update tapes (divModReadSource part) (divModReadTail part rest))) =
      some (divModCfg (some (divModReadAfter part))
        (divModReadClose part (Function.update tapes (divModReadSource part) (divModReadTail part rest).tail))) := by
  change some (TM2.stepAux (divModProgram (.read part)) divModInitial
    (Function.update tapes (divModReadSource part) (divModReadTail part rest))) = _
  cases part <;> simp only [divModProgram,divModReadSource,divModPop,divModReadTail,TM2.stepAux,Function.update_self,
    Function.update_idem,List.head?_nil,List.head?_cons,List.tail_nil,List.tail_cons] <;> rfl

private theorem divModKeepTwo_zero (part : DivModRead) (tapes : DivModTapes) : divModKeepTwo part 0 tapes = tapes := by
  simp only [divModKeepTwo,divModTallies,List.replicate_zero,List.nil_append,Function.update_eq_self]

private theorem divModKeepTwo_succ (part : DivModRead) (count : ℕ) (tapes : DivModTapes) :
    divModKeepTwo part count (divModKeepTwo part 1 tapes) = divModKeepTwo part (count+1) tapes := by
  unfold divModKeepTwo
  simp only [Function.update_self,Function.update_of_ne (divModReadDestApart part),List.replicate_one,divModTallies,
    List.singleton_append]
  rw [Function.update_comm (divModReadDestApart part).symm,Function.update_idem,Function.update_idem]
  simp only [List.replicate_add,List.replicate_one,List.append_assoc,List.singleton_append]

private def divModScan (part : DivModRead) (count : ℕ) (rest : List DivModSymbol) (tapes : DivModTapes) :
    DivModRun (divModCfg (some (.read part))
        (Function.update tapes (divModReadSource part) (divModTallies count++divModReadTail part rest)))
      (divModCfg (some (divModReadAfter part)) (divModReadClose part
        (Function.update (divModKeepTwo part count tapes) (divModReadSource part) (divModReadTail part rest).tail))) (count+1) := by
  induction count generalizing tapes with
  | zero =>
    simpa only [divModTallies,List.replicate_zero,List.nil_append,Nat.zero_add,divModKeepTwo_zero] using
      divModOne (divModReadDone part rest tapes)
  | succ count ih =>
    have first := divModOne (divModReadOne part (divModTallies count++divModReadTail part rest) tapes)
    have next := ih (divModKeepTwo part 1 tapes)
    have all := divModThen first next
    rw [divModKeepTwo_succ] at all
    simpa only [divModTallies,List.replicate_succ,List.cons_append,Nat.add_comm] using all

private def divModHeldQuotient (d n : ℕ) : DivModTapes :=
  Function.update (Function.update divModEmpty 8 (divModTallies d)) 9 (divModTallies n)

private def divModHeldProduct (q n : ℕ) : DivModTapes :=
  Function.update (Function.update divModEmpty 5 (divModTallies q)) 9 (divModTallies n)

private theorem divModInputShape (n d : ℕ) :
    encodeSteinerUnaryDivMod (n,d) = divModTallies d++none::divModTallies n := rfl

private def divModPrepareQuotient (n d : ℕ) :
    DivModRun (divModCfg (some (.read .divisor)) (Function.update divModEmpty 6 (encodeSteinerUnaryDivMod (n,d))))
      (divModCfg (some (.quotient DivModQuotient.main))
        (Function.update (divModHeldQuotient d n) 0 (encodeSteinerUnaryDivMod (n,d)))) (2*d+n+3) := by
  let D := divModTallies d
  let N := divModTallies n
  let staged := Function.update (Function.update divModEmpty 7 D) 8 D
  let held := divModHeldQuotient d n
  let ready := Function.update held 0 (none::N)
  have first := divModScan .divisor d N divModEmpty
  have putDivisor : divModKeepTwo .divisor d divModEmpty = staged := by
    simp only [divModKeepTwo,divModReadFirst,divModReadSecond,divModEmpty,List.append_nil,staged,D]
  change DivModRun (divModCfg (some (.read .divisor)) (Function.update divModEmpty 6 (D++none::N)))
    (divModCfg (some (.read .dividend)) (Function.update (divModKeepTwo .divisor d divModEmpty) 6 N)) _ at first
  rw [putDivisor] at first
  have second := divModScan .dividend n [] staged
  have putDividend : divModReadClose .dividend (Function.update (divModKeepTwo .dividend n staged) 6 []) =
      Function.update ready 7 D := by
    funext slot
    fin_cases slot <;>
      simp [divModReadClose,divModKeepTwo,divModReadFirst,divModReadSecond,staged,ready,held,divModHeldQuotient,divModEmpty,D,N,Function.update]
  change DivModRun (divModCfg (some (.read .dividend)) (Function.update staged 6 (N++[])))
    (divModCfg (some (.move .quotientDivisor)) (divModReadClose .dividend
      (Function.update (divModKeepTwo .dividend n staged) 6 []))) _ at second
  simp only [List.append_nil,putDividend] at second
  have third := divModMoveFromEmpty .quotientDivisor d ready rfl
  change DivModRun (divModCfg (some (.move .quotientDivisor)) (Function.update ready 7 D))
    (divModCfg (some (.quotient DivModQuotient.main)) (Function.update ready 0 (D++ready 0))) _ at third
  have suffix : ready 0 = none::N := Function.update_self ..
  rw [suffix] at third
  simp only [ready,Function.update_idem] at third
  rw [divModInputShape]
  exact divModWithin (divModThen (divModThen first second) third) (by omega)

private theorem divModMount {K A L S : Type} [DecidableEq K] (slots : K ↪ Fin 11)
    (tag : StackMachineTag A DivModSymbol L DivModLabel S DivModRegister) (returnTo : DivModLabel)
    (passive : DivModTapes) (vacant : ∀ i, passive (slots i) = [])
    (cfg : TM2.Cfg (fun _ : K => A) L S) (port : K) (word : List A) (label : DivModLabel)
    (atLabel : (tag.returningConfiguration returnTo cfg).l = some label)
    (atReg : tag.writeRegister cfg.var = divModInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn slots tag returnTo passive cfg =
      divModCfg (some label) (Function.update passive (slots port) (word.map tag.writeSymbol)) :=
  StackIndexEmbedding.mountedReturn_mappedSingleton slots tag returnTo passive vacant cfg port word label _
    atLabel atReg atTapes

private noncomputable def divModRunQuotient (n d : ℕ) :
    let input := encodeSteinerUnaryDivMod (n,d)
    let passive := divModHeldQuotient d n
    DivModRun (divModCfg (some (.quotient DivModQuotient.main)) (Function.update passive 0 input))
      (divModCfg (some (.read .quotient)) (Function.update passive 0 (divModTallies (n/d)))) (6*input.length+8) := by
  let input := encodeSteinerUnaryDivMod (n,d)
  let output := steinerUnaryQuotientAnswer (n,d)
  let passive := divModHeldQuotient d n
  have vacant (i : Fin 4) : passive (divModQuotientSlots i) = [] := by
    fin_cases i <;> rfl
  have start := divModMount divModQuotientSlots divModQuotientTag (.read .quotient) passive vacant
    (initList DivModQuotient input) 0 input (.quotient DivModQuotient.main) rfl rfl (fun _ => rfl)
  have finish := divModMount divModQuotientSlots divModQuotientTag (.read .quotient) passive vacant
    (haltList DivModQuotient output) 0 output (.read .quotient) rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run divModQuotientSlots divModQuotientTag (.read .quotient) passive
    (base := DivModQuotient.m) (host := divModProgram) (fun _ => rfl) (steinerUnaryQuotientMachine_run (n,d))
  rw [start,finish] at run
  change DivModRun (divModCfg (some (.quotient DivModQuotient.main)) (Function.update passive 0 (input.map id)))
    (divModCfg (some (.read .quotient)) (Function.update passive 0 (output.map id))) (6*input.length+8) at run
  simp only [List.map_id] at run
  exact run

private theorem divModProductShape (d q : ℕ) :
    (encodeSteinerUnaryProductRequests [(d,q)]).map some =
      divModTallies d++divModProductEnd::(divModTallies q++[divModProductEnd]) := by
  change ((List.replicate d true++false::(List.replicate q true++[false]))++[]).map some = _
  simp only [List.append_nil,List.map_append,List.map_replicate,List.map_cons,List.map_nil,
    divModTallies,divModTally,divModProductEnd]

private def divModPrepareProduct (n d q : ℕ) :
    DivModRun (divModCfg (some (.read .quotient)) (Function.update (divModHeldQuotient d n) 0 (divModTallies q)))
      (divModCfg (some (.product DivModProduct.main)) (Function.update (divModHeldProduct q n) 0
        ((encodeSteinerUnaryProductRequests [(d,q)]).map some))) (2*q+d+3) := by
  let D := divModTallies d
  let Q := divModTallies q
  let passive := divModHeldProduct q n
  let ready := Function.update passive 8 D
  let marked := Function.update ready 0 [divModProductEnd]
  let fed := Function.update passive 0 (divModProductEnd::(Q++[divModProductEnd]))
  have copy := divModScan .quotient q [] (divModHeldQuotient d n)
  have put : divModReadClose .quotient (Function.update (divModKeepTwo .quotient q (divModHeldQuotient d n)) 0 []) =
      Function.update marked 7 Q := by
    funext slot
    fin_cases slot <;>
      simp [divModReadClose,divModKeepTwo,divModReadFirst,divModReadSecond,divModHeldQuotient,
        divModHeldProduct,divModEmpty,passive,ready,marked,D,Q,Function.update]
  change DivModRun (divModCfg (some (.read .quotient)) (Function.update (divModHeldQuotient d n) 0 (Q++[])))
    (divModCfg (some (.move .productQuotient)) (divModReadClose .quotient
      (Function.update (divModKeepTwo .quotient q (divModHeldQuotient d n)) 0 []))) _ at copy
  simp only [List.append_nil,put] at copy
  have first := divModMoveFromEmpty .productQuotient q marked rfl
  change DivModRun (divModCfg (some (.move .productQuotient)) (Function.update marked 7 Q))
    (divModCfg (some (.move .productDivisor)) (divModMoveClose .productQuotient
      (Function.update marked 0 (Q++marked 0)))) _ at first
  have rearrange : divModMoveClose .productQuotient (Function.update marked 0 (Q++marked 0)) = Function.update fed 8 D := by
    funext i
    fin_cases i <;> rfl
  rw [rearrange] at first
  have second := divModMoveFromEmpty .productDivisor d fed rfl
  change DivModRun (divModCfg (some (.move .productDivisor)) (Function.update fed 8 D))
    (divModCfg (some (.product DivModProduct.main)) (Function.update fed 0 (D++fed 0))) _ at second
  have suffix : fed 0 = divModProductEnd::(Q++[divModProductEnd]) := Function.update_self ..
  rw [suffix] at second
  simp only [fed,Function.update_idem] at second
  rw [divModProductShape]
  exact divModWithin (divModThen (divModThen copy first) second) (by omega)

private noncomputable def divModRunProduct (n d q : ℕ) :
    let passive := divModHeldProduct q n
    DivModRun (divModCfg (some (.product DivModProduct.main)) (Function.update passive 0
        ((encodeSteinerUnaryProductRequests [(d,q)]).map some)))
      (divModCfg (some .subtract) (Function.update passive 4 (divModTallies (d*q)))) (2*d*q+4*d+2*q+5) := by
  let input := encodeSteinerUnaryProductRequests [(d,q)]
  let output := encodeSteinerUnaryProductCount (steinerUnaryProductSum [(d,q)])
  let passive := divModHeldProduct q n
  have vacant (i : Fin 5) : passive (divModProductSlots i) = [] := by
    fin_cases i <;> rfl
  have start := divModMount divModProductSlots divModProductTag .subtract passive vacant
    (initList DivModProduct input) 0 input (.product DivModProduct.main) rfl rfl (fun _ => rfl)
  have finish := divModMount divModProductSlots divModProductTag .subtract passive vacant
    (haltList DivModProduct output) 4 output .subtract rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run divModProductSlots divModProductTag .subtract passive
    (base := DivModProduct.m) (host := divModProgram) (fun _ => rfl) (steinerUnaryProductMachine_run [(d,q)])
  rw [start,finish] at run
  change DivModRun (divModCfg (some (.product DivModProduct.main)) (Function.update passive 0 (input.map some)))
    (divModCfg (some .subtract) (Function.update passive 4 (output.map some))) _ at run
  have marks : output.map some = divModTallies (d*q) := by
    simp only [output,steinerUnaryProductSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      encodeSteinerUnaryProductCount,List.map_replicate,divModTallies,divModTally]
  rw [marks] at run
  apply divModWithin run
  simp only [steinerUnaryProductSteps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,steinerUnaryProductPairSteps]
  omega

private theorem divModSubtractOne (product dividend : List DivModSymbol) (tapes : DivModTapes) :
    steinerUnaryDivModMachine.step (divModCfg (some .subtract)
      (Function.update (Function.update tapes 4 (divModTally::product)) 9 (divModTally::dividend))) =
      some (divModCfg (some .subtract) (Function.update (Function.update tapes 4 product) 9 dividend)) := by
  change some (TM2.stepAux (divModProgram .subtract) divModInitial
    (Function.update (Function.update tapes 4 (divModTally::product)) 9 (divModTally::dividend))) = _
  have apart : (4 : Fin 11) ≠ 9 := by decide
  simp only [divModProgram,divModPop,divModGoto,TM2.stepAux,Function.update_of_ne apart,Function.update_self,
    Function.update_comm apart.symm,Function.update_idem,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true]
  rfl

private theorem divModSubtractDone (dividend : List DivModSymbol) (tapes : DivModTapes) :
    steinerUnaryDivModMachine.step (divModCfg (some .subtract) (Function.update (Function.update tapes 4 []) 9 dividend)) =
      some (divModCfg (some (.move .remainder)) (Function.update (Function.update tapes 4 []) 9 dividend)) := by
  change some (TM2.stepAux (divModProgram .subtract) divModInitial (Function.update (Function.update tapes 4 []) 9 dividend)) = _
  have apart : (4 : Fin 11) ≠ 9 := by decide
  simp only [divModProgram,divModPop,divModGoto,TM2.stepAux,Function.update_of_ne apart,
    Function.update_comm apart.symm,Function.update_idem,Function.update_self,List.head?_nil,List.tail_nil,
    Option.isSome_none,Bool.cond_false]
  rfl

private def divModCancel (product remainder : ℕ) (tapes : DivModTapes) :
    DivModRun (divModCfg (some .subtract)
      (Function.update (Function.update tapes 4 (divModTallies product)) 9 (divModTallies (product+remainder))))
      (divModCfg (some (.move .remainder)) (Function.update (Function.update tapes 4 []) 9 (divModTallies remainder)))
      (product+1) := by
  induction product with
  | zero =>
    simpa only [Nat.zero_add,divModTallies,List.replicate_zero] using divModOne (divModSubtractDone (divModTallies remainder) tapes)
  | succ product ih =>
    have first := divModOne (divModSubtractOne (divModTallies product) (divModTallies (product+remainder)) tapes)
    simpa only [Nat.succ_add,divModTallies,List.replicate_succ,Nat.zero_add,Nat.add_comm] using divModThen first ih

private def divModFinish (q product remainder : ℕ) :
    DivModRun (divModCfg (some .subtract) (Function.update (divModHeldProduct q (product+remainder)) 4 (divModTallies product)))
      (divModCfg none (Function.update divModEmpty 10 (divModTallies q++none::divModTallies remainder)))
      (product+remainder+q+3) := by
  let Q := divModTallies q
  let R := divModTallies remainder
  let held := Function.update divModEmpty 5 Q
  have cancel := divModCancel product remainder held
  have apart : (4 : Fin 11) ≠ 9 := by decide
  have blank : held 4 = [] := rfl
  have erased : Function.update held 4 [] = held :=
    (congrArg (Function.update held 4) blank.symm).trans (Function.update_eq_self _ _)
  rw [Function.update_comm apart (divModTallies product) (divModTallies (product+remainder)) held,erased] at cancel
  have copy := divModMoveFromEmpty .remainder remainder held rfl
  change DivModRun (divModCfg (some (.move .remainder)) (Function.update held 9 R))
    (divModCfg (some (.move .outputQuotient)) (divModMoveClose .remainder (Function.update held 10 (R++[])))) _ at copy
  have closing : divModMoveClose .remainder (Function.update held 10 (R++[])) = Function.update held 10 (none::R) := by
    simp only [divModMoveClose,List.append_nil,Function.update_self,Function.update_idem]
  rw [closing] at copy
  let answer := Function.update divModEmpty 10 (none::R)
  have copyQ := divModMoveFromEmpty .outputQuotient q answer rfl
  change DivModRun (divModCfg (some (.move .outputQuotient)) (Function.update answer 5 Q))
    (divModCfg none (Function.update answer 10 (Q++answer 10))) _ at copyQ
  have order : Function.update held 10 (none::R) = Function.update answer 5 Q := Function.update_comm (by decide) _ _ _
  rw [order] at copy
  have answerRead : answer 10 = none::R := Function.update_self ..
  rw [answerRead] at copyQ
  simp only [answer,Function.update_idem] at copyQ
  exact divModWithin (divModThen (divModThen cancel copy) copyQ) (by omega)

private theorem divModInit (word : List DivModSymbol) :
    initList steinerUnaryDivModMachine word = divModCfg (some (.read .divisor)) (Function.update divModEmpty 6 word) := by
  apply congrArg (fun tapes : DivModTapes => (⟨some (.read .divisor),divModInitial,tapes⟩ : steinerUnaryDivModMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem divModDone (word : List DivModSymbol) :
    haltList steinerUnaryDivModMachine word = divModCfg none (Function.update divModEmpty 10 word) := by
  apply congrArg (fun tapes : DivModTapes => (⟨none,divModInitial,tapes⟩ : steinerUnaryDivModMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem divModInputLength (n d : ℕ) : (encodeSteinerUnaryDivMod (n,d)).length = d+n+1 := by
  rw [divModInputShape]
  simp only [divModTallies,List.length_append,List.length_cons,List.length_replicate]
  omega

/-- Both output fields together fit within the original unary frame. -/
theorem steinerUnaryDivModAnswer_length_le (operands : ℕ × ℕ) :
    (steinerUnaryDivModAnswer operands).length ≤ (encodeSteinerUnaryDivMod operands).length := by
  rcases operands with ⟨n,d⟩
  rw [divModInputLength]
  simp only [steinerUnaryDivModAnswer,divModTallies,List.length_append,List.length_cons,List.length_replicate]
  cases d with
  | zero => simp [Nat.div_zero,Nat.mod_zero]
  | succ d =>
    have partition := Nat.div_add_mod n (d+1)
    rw [Nat.succ_mul] at partition
    omega

/-- The native machine returns both exact operands of natural division's quotient-remainder decomposition. -/
noncomputable def steinerUnaryDivModMachine_run (operands : ℕ × ℕ) :
    let word := encodeSteinerUnaryDivMod operands
    TM2OutputsInTime steinerUnaryDivModMachine word (some (steinerUnaryDivModAnswer operands)) (16*word.length+12) := by
  rcases operands with ⟨n,d⟩
  let X := (encodeSteinerUnaryDivMod (n,d)).length
  let q := n/d
  let r := n%d
  have decomposition : d*q+r = n := Nat.div_add_mod n d
  have quotientFits : q ≤ n := Nat.div_le_self n d
  have setup := divModPrepareQuotient n d
  have quotient := divModRunQuotient n d
  have frame := divModPrepareProduct n d q
  have product := divModRunProduct n d q
  have finish := divModFinish q (d*q) r
  rw [decomposition] at finish
  have all := divModThen (divModThen (divModThen (divModThen setup quotient) frame) product) finish
  change DivModRun (initList _ _) (haltList _ _) _
  rw [divModInit,divModDone]
  apply divModWithin all
  change 2*d+n+3+(6*X+8)+(2*q+d+3)+(2*d*q+4*d+2*q+5)+(n+q+3) ≤ 16*X+12
  have shape : X = d+n+1 := divModInputLength n d
  rw [Nat.mul_assoc 2 d q]
  omega

/-- The composed quotient and remainder have a uniform linear transition polynomial. -/
noncomputable def steinerUnaryDivModMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryDivMod id steinerUnaryDivModAnswer where
  tm := steinerUnaryDivModMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 16*Polynomial.X+Polynomial.C 12
  outputsFun operands := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryDivModMachine_run operands

end OnlineReachabilityPreservers
