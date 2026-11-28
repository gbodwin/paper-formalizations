import OnlineReachabilityPreservers.SteinerSeedEarlyValuesMachine

/-! Decode a native hub or arc index field to unary values while keeping
the rejection counts and the following fields verbatim. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SeedIndexValueSymbol := SteinerGraphSeedStartSymbol
private abbrev SeedIndexValueConvert := steinerBinaryToUnaryMachine
private instance : Fintype SeedIndexValueConvert.Λ := SeedIndexValueConvert.ΛFin
private instance : Fintype SeedIndexValueConvert.σ := SeedIndexValueConvert.σFin

private inductive SeedIndexValueLabel where
  | word | convert (label : SeedIndexValueConvert.Λ) | record | rejections | finish
  deriving Fintype

private abbrev SeedIndexValueRegister := Option SeedIndexValueSymbol × SeedIndexValueConvert.σ
private abbrev SeedIndexValueCode := StackMachineTag.Program (Fin 6) SeedIndexValueSymbol SeedIndexValueLabel SeedIndexValueRegister

private def seedIndexValueInitial : SeedIndexValueRegister := (none,SeedIndexValueConvert.initialState)
private def seedIndexValueBit (bit : Bool) : SeedIndexValueSymbol := steinerGraphSeedWordSymbol (some bit)
private def seedIndexValueMark : SeedIndexValueSymbol := steinerGraphSeedWordSymbol none
private def seedIndexValueRowEnd : SeedIndexValueSymbol := Sum.inr (Sum.inr (Sum.inl false))

/-- The unchanged outer hub delimiter and inner arc batch delimiter. -/
def steinerSeedIndexFieldEnd (arcField : Bool) : SeedIndexValueSymbol :=
  if arcField then Sum.inr (Sum.inr (Sum.inl true)) else Sum.inr (Sum.inl true)

private def seedIndexValueNext (label : SeedIndexValueLabel) : SeedIndexValueCode :=
  load (fun _ => seedIndexValueInitial) (goto fun _ => label)
private def seedIndexValueStop : SeedIndexValueCode := load (fun _ => seedIndexValueInitial) halt
private def seedIndexValuePop (slot : Fin 6) (rest : SeedIndexValueCode) : SeedIndexValueCode :=
  pop slot (fun _ symbol => (symbol,SeedIndexValueConvert.initialState)) rest
private def seedIndexValueKeep (slot : Fin 6) (rest : SeedIndexValueCode) : SeedIndexValueCode :=
  push slot (fun r => r.1.getD seedIndexValueMark) rest
private def seedIndexValueCopy (src dst : Fin 6) (again : SeedIndexValueLabel)
    (last : SeedIndexValueCode) : SeedIndexValueCode :=
  seedIndexValuePop src <| branch (fun r => r.1.isSome) (seedIndexValueKeep dst (seedIndexValueNext again)) last

private def seedIndexValueSymbolRead : SeedIndexValueSymbol → Option Bool
  | Sum.inr (Sum.inr (Sum.inr (some bit))) => some bit
  | _ => none

private def seedIndexValueTag : StackMachineTag Bool SeedIndexValueSymbol SeedIndexValueConvert.Λ SeedIndexValueLabel
    SeedIndexValueConvert.σ SeedIndexValueRegister where
  writeSymbol := seedIndexValueBit
  readSymbol := seedIndexValueSymbolRead
  writeRegister r := (none,r)
  readRegister r := r.2
  writeLabel := .convert
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedIndexValueSlots : Fin 4 ↪ Fin 6 where
  toFun i := ⟨i.val+1,by omega⟩
  inj' := by
    intro a b same
    apply Fin.ext
    have numbers := congrArg (Fin.val : Fin 6 → ℕ) same
    change a.val+1 = b.val+1 at numbers
    omega

private def seedIndexValueStart : SeedIndexValueLabel := .convert SeedIndexValueConvert.main

private def seedIndexValueInner : SeedIndexValueLabel →
    StackMachineTag.Program (Fin 4) SeedIndexValueSymbol SeedIndexValueLabel SeedIndexValueRegister
  | .convert label => seedIndexValueTag.returningStatement .record (SeedIndexValueConvert.m label)
  | _ => halt

private def seedIndexValueProgram : SeedIndexValueLabel → SeedIndexValueCode
  | .word => seedIndexValuePop 0 <| branch (fun r => (r.1.bind seedIndexValueSymbolRead).isSome)
      (seedIndexValueKeep 1 (seedIndexValueNext .word))
      (branch (fun r => r.1 == some seedIndexValueMark) (seedIndexValueNext seedIndexValueStart)
        (branch (fun r => r.1.isSome) (seedIndexValueKeep 0 (seedIndexValueNext .finish)) seedIndexValueStop))
  | .convert label => StackIndexEmbedding.statement seedIndexValueSlots (seedIndexValueInner (.convert label))
  | .record => seedIndexValueCopy 3 5 .record (push 5 (fun _ => seedIndexValueMark) (seedIndexValueNext .rejections))
  | .rejections => seedIndexValuePop 0 <| branch (fun r => r.1 == some seedIndexValueMark)
      (seedIndexValueKeep 5 (seedIndexValueNext .rejections))
      (seedIndexValueKeep 5 (seedIndexValueNext .word))
  | .finish => seedIndexValueCopy 5 0 .finish seedIndexValueStop

/-- Reverse the selected word onto the low-first converter's input.
Restore the exact unary value and rejection count before the next row. -/
abbrev steinerSeedIndexValuesMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 0
  Γ _ := SeedIndexValueSymbol
  Λ := SeedIndexValueLabel
  main := .word
  σ := SeedIndexValueRegister
  initialState := seedIndexValueInitial
  m := seedIndexValueProgram

private def seedIndexWord {N : ℕ} (value : Fin N) : List Bool :=
  List.ofFn ((uniformBitsEquiv (uniformProposalWidth N)).symm
    ⟨value.val,value.isLt.trans_le (uniformProposalSize_bounds (Nat.zero_lt_of_lt value.isLt)).1⟩)

private theorem seedIndexWord_value {N : ℕ} (value : Fin N) :
    binaryWordValue (seedIndexWord value).reverse = value.val := by
  simp only [seedIndexWord,binaryWordValue_reverse_uniformBits,Equiv.apply_symm_apply]

/-- The native index field consists of the exact accepted words and rejection counts. -/
def encodeSteinerSeedIndexHighField {N : ℕ} (rows : List (Fin N × ℕ)) : List SeedIndexValueSymbol :=
  (rows.flatMap encodeSteinerSeedIndexRow).map (fun symbol => Sum.inr (Sum.inr symbol))

/-- Make each accepted index unary, preserving its count and row boundary. -/
def encodeSteinerSeedIndexUnaryField {N : ℕ} (rows : List (Fin N × ℕ)) : List SeedIndexValueSymbol :=
  rows.flatMap fun (value,rejections) =>
    List.replicate value.val (seedIndexValueBit true)++seedIndexValueMark::
      (List.replicate rejections seedIndexValueMark++[seedIndexValueRowEnd])

private theorem seedIndexHigh_cons {N : ℕ} (value : Fin N) (rejections : ℕ) (rows : List (Fin N × ℕ)) :
    encodeSteinerSeedIndexHighField ((value,rejections)::rows) =
      (seedIndexWord value).map seedIndexValueBit++seedIndexValueMark::
        (List.replicate rejections seedIndexValueMark++seedIndexValueRowEnd::encodeSteinerSeedIndexHighField rows) := by
  simp only [encodeSteinerSeedIndexHighField,List.flatMap_cons,List.map_append]
  change (((seedIndexWord value).map (fun b => (Sum.inr (some b) : SteinerSeedWordsSymbol))++
      Sum.inr none::List.replicate rejections (Sum.inr none))++[Sum.inl false]).map
        (fun symbol => Sum.inr (Sum.inr symbol))++_ = _
  simp only [List.map_append,List.map_cons,List.map_replicate,List.map_map,Function.comp_def,
    List.append_assoc,List.cons_append]
  rfl

private theorem seedIndexUnary_cons {N : ℕ} (value : Fin N) (rejections : ℕ) (rows : List (Fin N × ℕ)) :
    encodeSteinerSeedIndexUnaryField ((value,rejections)::rows) =
      List.replicate value.val (seedIndexValueBit true)++seedIndexValueMark::
        (List.replicate rejections seedIndexValueMark++seedIndexValueRowEnd::encodeSteinerSeedIndexUnaryField rows) := by
  simp only [encodeSteinerSeedIndexUnaryField,List.flatMap_cons,List.append_assoc,List.cons_append,List.nil_append]

private def seedIndexValueTapes (live digits unary archive : List SeedIndexValueSymbol) : Fin 6 → List SeedIndexValueSymbol :=
  ![live,digits,[],unary,[],archive]

private def seedIndexValueCfg (label : Option SeedIndexValueLabel) (live digits unary archive : List SeedIndexValueSymbol) :
    steinerSeedIndexValuesMachine.Cfg := ⟨label,seedIndexValueInitial,seedIndexValueTapes live digits unary archive⟩

private abbrev SeedIndexValueRun (a b : steinerSeedIndexValuesMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerSeedIndexValuesMachine.step a (some b) time

private def seedIndexValueOne {a b : steinerSeedIndexValuesMachine.Cfg}
    (move : steinerSeedIndexValuesMachine.step a = some b) : SeedIndexValueRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def seedIndexValueThen {a b c : steinerSeedIndexValuesMachine.Cfg} {x y : ℕ}
    (first : SeedIndexValueRun a b x) (second : SeedIndexValueRun b c y) :
    SeedIndexValueRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem seedIndexValueUpdate0 (live digits unary archive new : List SeedIndexValueSymbol) :
    Function.update (seedIndexValueTapes live digits unary archive) 0 new =
      seedIndexValueTapes new digits unary archive := by
  funext i
  fin_cases i <;> rfl

private theorem seedIndexValueUpdate1 (live digits unary archive new : List SeedIndexValueSymbol) :
    Function.update (seedIndexValueTapes live digits unary archive) 1 new =
      seedIndexValueTapes live new unary archive := by
  funext i
  fin_cases i <;> rfl

private theorem seedIndexValueUpdate3 (live digits unary archive new : List SeedIndexValueSymbol) :
    Function.update (seedIndexValueTapes live digits unary archive) 3 new =
      seedIndexValueTapes live digits new archive := by
  funext i
  fin_cases i <;> rfl

private theorem seedIndexValueUpdate5 (live digits unary archive new : List SeedIndexValueSymbol) :
    Function.update (seedIndexValueTapes live digits unary archive) 5 new =
      seedIndexValueTapes live digits unary new := by
  funext i
  fin_cases i <;> rfl

private theorem seedIndexValueReadBit (bit : Bool) (input digits archive : List SeedIndexValueSymbol) :
    steinerSeedIndexValuesMachine.step (seedIndexValueCfg (some .word) (seedIndexValueBit bit::input) digits [] archive) =
      some (seedIndexValueCfg (some .word) input (seedIndexValueBit bit::digits) [] archive) := by
  simp only [FinTM2.step,steinerSeedIndexValuesMachine,seedIndexValueCfg,TM2.step,TM2.stepAux,seedIndexValueProgram,
    seedIndexValuePop,seedIndexValueKeep,seedIndexValueNext,seedIndexValueUpdate0,seedIndexValueUpdate1]
  rfl

private theorem seedIndexValueReadMark (input digits archive : List SeedIndexValueSymbol) :
    steinerSeedIndexValuesMachine.step (seedIndexValueCfg (some .word) (seedIndexValueMark::input) digits [] archive) =
      some (seedIndexValueCfg (some seedIndexValueStart) input digits [] archive) := by
  simp only [FinTM2.step,steinerSeedIndexValuesMachine,seedIndexValueCfg,TM2.step,TM2.stepAux,seedIndexValueProgram,
    seedIndexValuePop,seedIndexValueKeep,seedIndexValueNext,seedIndexValueUpdate0]
  rfl

private theorem seedIndexValueReadEnd (arcField : Bool) (tail archive : List SeedIndexValueSymbol) :
    steinerSeedIndexValuesMachine.step (seedIndexValueCfg (some .word) (steinerSeedIndexFieldEnd arcField::tail) [] [] archive) =
      some (seedIndexValueCfg (some .finish) (steinerSeedIndexFieldEnd arcField::tail) [] [] archive) := by
  cases arcField <;>
    simp only [FinTM2.step,steinerSeedIndexValuesMachine,seedIndexValueCfg,TM2.step,TM2.stepAux,seedIndexValueProgram,
      seedIndexValuePop,seedIndexValueKeep,seedIndexValueNext,seedIndexValueUpdate0] <;> rfl

private def seedIndexValueReadWord (word : List Bool) (input digits archive : List SeedIndexValueSymbol) :
    SeedIndexValueRun (seedIndexValueCfg (some .word) (word.map seedIndexValueBit++seedIndexValueMark::input) digits [] archive)
      (seedIndexValueCfg (some seedIndexValueStart) input ((word.map seedIndexValueBit).reverse++digits) [] archive) (word.length+1) := by
  induction word generalizing digits with
  | nil => exact seedIndexValueOne (seedIndexValueReadMark input digits archive)
  | cons bit tail ih =>
    have first := seedIndexValueOne (seedIndexValueReadBit bit (tail.map seedIndexValueBit++seedIndexValueMark::input) digits archive)
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.nil_append,List.length_cons,Nat.add_comm] using seedIndexValueThen first (ih (seedIndexValueBit bit::digits))

private theorem seedIndexValueRecordStep (symbol : SeedIndexValueSymbol) (input values archive : List SeedIndexValueSymbol) :
    steinerSeedIndexValuesMachine.step (seedIndexValueCfg (some .record) input [] (symbol::values) archive) =
      some (seedIndexValueCfg (some .record) input [] values (symbol::archive)) := by
  simp only [FinTM2.step,steinerSeedIndexValuesMachine,seedIndexValueCfg,TM2.step,TM2.stepAux,seedIndexValueProgram,
    seedIndexValueCopy,seedIndexValuePop,seedIndexValueKeep,seedIndexValueNext,seedIndexValueUpdate3,seedIndexValueUpdate5]
  rfl

private theorem seedIndexValueRecordEnd (input archive : List SeedIndexValueSymbol) :
    steinerSeedIndexValuesMachine.step (seedIndexValueCfg (some .record) input [] [] archive) =
      some (seedIndexValueCfg (some .rejections) input [] [] (seedIndexValueMark::archive)) := by
  simp only [FinTM2.step,steinerSeedIndexValuesMachine,seedIndexValueCfg,TM2.step,TM2.stepAux,seedIndexValueProgram,
    seedIndexValueCopy,seedIndexValuePop,seedIndexValueKeep,seedIndexValueNext,seedIndexValueUpdate3,seedIndexValueUpdate5]
  rfl

private def seedIndexValueRecord (values input archive : List SeedIndexValueSymbol) :
    SeedIndexValueRun (seedIndexValueCfg (some .record) input [] values archive)
      (seedIndexValueCfg (some .rejections) input [] [] (seedIndexValueMark::(values.reverse++archive))) (values.length+1) := by
  induction values generalizing archive with
  | nil => exact seedIndexValueOne (seedIndexValueRecordEnd input archive)
  | cons value values ih =>
    have step := seedIndexValueOne (seedIndexValueRecordStep value input values archive)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      seedIndexValueThen step (ih (value::archive))

private theorem seedIndexValueRejectionStep (input archive : List SeedIndexValueSymbol) :
    steinerSeedIndexValuesMachine.step (seedIndexValueCfg (some .rejections) (seedIndexValueMark::input) [] [] archive) =
      some (seedIndexValueCfg (some .rejections) input [] [] (seedIndexValueMark::archive)) := by
  simp only [FinTM2.step,steinerSeedIndexValuesMachine,seedIndexValueCfg,TM2.step,TM2.stepAux,seedIndexValueProgram,
    seedIndexValuePop,seedIndexValueKeep,seedIndexValueNext,seedIndexValueUpdate0,seedIndexValueUpdate5]
  rfl

private theorem seedIndexValueRejectionEnd (input archive : List SeedIndexValueSymbol) :
    steinerSeedIndexValuesMachine.step (seedIndexValueCfg (some .rejections) (seedIndexValueRowEnd::input) [] [] archive) =
      some (seedIndexValueCfg (some .word) input [] [] (seedIndexValueRowEnd::archive)) := by
  simp only [FinTM2.step,steinerSeedIndexValuesMachine,seedIndexValueCfg,TM2.step,TM2.stepAux,seedIndexValueProgram,
    seedIndexValuePop,seedIndexValueKeep,seedIndexValueNext,seedIndexValueUpdate0,seedIndexValueUpdate5]
  rfl

private def seedIndexValueRejections (rejections : ℕ) (input archive : List SeedIndexValueSymbol) :
    SeedIndexValueRun
      (seedIndexValueCfg (some .rejections) (List.replicate rejections seedIndexValueMark++seedIndexValueRowEnd::input) [] [] archive)
      (seedIndexValueCfg (some .word) input [] [] (seedIndexValueRowEnd::(List.replicate rejections seedIndexValueMark++archive)))
      (rejections+1) := by
  induction rejections generalizing archive with
  | zero => exact seedIndexValueOne (seedIndexValueRejectionEnd input archive)
  | succ rejections ih =>
    let marks := List.replicate rejections seedIndexValueMark
    have first := seedIndexValueOne (seedIndexValueRejectionStep (marks++seedIndexValueRowEnd::input) archive)
    have run := seedIndexValueThen first (ih (seedIndexValueMark::archive))
    have tally : marks++seedIndexValueMark::archive = List.replicate (rejections+1) seedIndexValueMark++archive := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    change SeedIndexValueRun _ (seedIndexValueCfg (some .word) input [] [] (seedIndexValueRowEnd::(marks++seedIndexValueMark::archive))) _ at run
    rw [tally] at run
    simpa only [List.replicate_succ,List.cons_append,Nat.add_comm] using run

private theorem seedIndexValueFinishStep (symbol : SeedIndexValueSymbol) (live archive : List SeedIndexValueSymbol) :
    steinerSeedIndexValuesMachine.step (seedIndexValueCfg (some .finish) live [] [] (symbol::archive)) =
      some (seedIndexValueCfg (some .finish) (symbol::live) [] [] archive) := by
  simp only [FinTM2.step,steinerSeedIndexValuesMachine,seedIndexValueCfg,TM2.step,TM2.stepAux,seedIndexValueProgram,
    seedIndexValueCopy,seedIndexValuePop,seedIndexValueKeep,seedIndexValueNext,seedIndexValueUpdate5,seedIndexValueUpdate0]
  rfl

private theorem seedIndexValueFinishEnd (live : List SeedIndexValueSymbol) :
    steinerSeedIndexValuesMachine.step (seedIndexValueCfg (some .finish) live [] [] []) =
      some (seedIndexValueCfg none live [] [] []) := by
  simp only [FinTM2.step,steinerSeedIndexValuesMachine,seedIndexValueCfg,TM2.step,TM2.stepAux,seedIndexValueProgram,
    seedIndexValueCopy,seedIndexValuePop,seedIndexValueKeep,seedIndexValueNext,seedIndexValueStop,seedIndexValueUpdate5]
  rfl

private def seedIndexValueFinish (archive live : List SeedIndexValueSymbol) :
    SeedIndexValueRun (seedIndexValueCfg (some .finish) live [] [] archive)
      (seedIndexValueCfg none (archive.reverse++live) [] [] []) (archive.length+1) := by
  induction archive generalizing live with
  | nil => exact seedIndexValueOne (seedIndexValueFinishEnd live)
  | cons symbol archive ih =>
    have step := seedIndexValueOne (seedIndexValueFinishStep symbol live archive)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      seedIndexValueThen step (ih (symbol::live))

private theorem seedIndexValueMountedTapes (first : Fin 4) (live archive word : List SeedIndexValueSymbol)
    (active : Fin 4 → List SeedIndexValueSymbol) (shape : ∀ i, active i = if i = first then word else []) :
    StackIndexEmbedding.tapesAt seedIndexValueSlots active (seedIndexValueTapes live [] [] archive) =
      Function.update (seedIndexValueTapes live [] [] archive) (seedIndexValueSlots first) word := by
  funext j
  by_cases mounted : ∃ i, seedIndexValueSlots i = j
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases same : i = first
    · subst i
      simp
    · rw [ite_eq_right same,Function.update_of_ne (seedIndexValueSlots.injective.ne same)]
      fin_cases i <;> rfl
  · have outside : ∀ i, seedIndexValueSlots i ≠ j := fun i eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne ((outside first).symm)]

private noncomputable def seedIndexValueMount (live archive : List SeedIndexValueSymbol) (c : SeedIndexValueConvert.Cfg) :
    steinerSeedIndexValuesMachine.Cfg :=
  StackIndexEmbedding.configuration seedIndexValueSlots (seedIndexValueTapes live [] [] archive)
    (seedIndexValueTag.returningConfiguration .record c)

private theorem seedIndexValueMountStep (live archive : List SeedIndexValueSymbol) {a b : SeedIndexValueConvert.Cfg}
    (move : SeedIndexValueConvert.step a = some b) :
    steinerSeedIndexValuesMachine.step (seedIndexValueMount live archive a) = some (seedIndexValueMount live archive b) := by
  have tagged := seedIndexValueTag.step_embedded_return .record (base := SeedIndexValueConvert.m)
    (host := seedIndexValueInner) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on seedIndexValueSlots (base := seedIndexValueInner)
    (seedIndexValueTapes live [] [] archive) (seedIndexValueTag.returningConfiguration .record a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem seedIndexValueMountInit (live archive : List SeedIndexValueSymbol) (word : List Bool) :
    seedIndexValueMount live archive (initList SeedIndexValueConvert word) =
      seedIndexValueCfg (some seedIndexValueStart) live (word.map seedIndexValueBit) [] archive := by
  apply congrArg (fun stk : Fin 6 → List SeedIndexValueSymbol =>
    (⟨some seedIndexValueStart,seedIndexValueInitial,stk⟩ : steinerSeedIndexValuesMachine.Cfg))
  refine (seedIndexValueMountedTapes 0 live archive (word.map seedIndexValueBit) _ ?_).trans
    (seedIndexValueUpdate1 live [] [] archive (word.map seedIndexValueBit))
  intro i
  change ((initList SeedIndexValueConvert word).stk i).map seedIndexValueBit = _
  fin_cases i <;> rfl

private theorem seedIndexValueMountHalt (live archive : List SeedIndexValueSymbol) (word : List Bool) :
    seedIndexValueMount live archive (haltList SeedIndexValueConvert word) =
      seedIndexValueCfg (some .record) live [] (word.map seedIndexValueBit) archive := by
  apply congrArg (fun stk : Fin 6 → List SeedIndexValueSymbol =>
    (⟨some .record,seedIndexValueInitial,stk⟩ : steinerSeedIndexValuesMachine.Cfg))
  refine (seedIndexValueMountedTapes 2 live archive (word.map seedIndexValueBit) _ ?_).trans
    (seedIndexValueUpdate3 live [] [] archive (word.map seedIndexValueBit))
  intro i
  change ((haltList SeedIndexValueConvert word).stk i).map seedIndexValueBit = _
  fin_cases i <;> rfl

private noncomputable def seedIndexValueRunChild {N : ℕ} (value : Fin N) (live archive : List SeedIndexValueSymbol) :
    SeedIndexValueRun (seedIndexValueCfg (some seedIndexValueStart) live ((seedIndexWord value).map seedIndexValueBit).reverse [] archive)
      (seedIndexValueCfg (some .record) live [] (List.replicate value.val (seedIndexValueBit true)) archive)
      (4*(seedIndexWord value).length+3*value.val+2) := by
  let word := (seedIndexWord value).reverse
  let run := steinerBinaryToUnaryMachine_value_time word
  have trace := iterate_map_some (base := SeedIndexValueConvert.step) (seedIndexValueMount live archive)
    (fun move => seedIndexValueMountStep live archive move) run.steps run.evals_in_steps
  change (flip bind steinerSeedIndexValuesMachine.step)^[run.steps]
      (some (seedIndexValueMount live archive (initList SeedIndexValueConvert word))) =
    some (seedIndexValueMount live archive (haltList SeedIndexValueConvert (encodeSteinerUnaryProductCount (binaryWordValue word)))) at trace
  rw [seedIndexValueMountInit,seedIndexValueMountHalt] at trace
  dsimp only [word] at trace
  simp only [List.map_reverse,seedIndexWord_value,encodeSteinerUnaryProductCount,List.map_replicate] at trace
  refine ⟨⟨run.steps,trace⟩,?_⟩
  simpa only [word,List.length_reverse,seedIndexWord_value] using run.steps_le_m

private theorem seedIndexValueInit (word : List SeedIndexValueSymbol) :
    initList steinerSeedIndexValuesMachine word = seedIndexValueCfg (some .word) word [] [] [] := by
  apply congrArg (fun stk : Fin 6 → List SeedIndexValueSymbol =>
    (⟨some .word,seedIndexValueInitial,stk⟩ : steinerSeedIndexValuesMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem seedIndexValueHalt (word : List SeedIndexValueSymbol) :
    haltList steinerSeedIndexValuesMachine word = seedIndexValueCfg none word [] [] [] := by
  apply congrArg (fun stk : Fin 6 → List SeedIndexValueSymbol =>
    (⟨none,seedIndexValueInitial,stk⟩ : steinerSeedIndexValuesMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def seedIndexValueSum {N : ℕ} (rows : List (Fin N × ℕ)) : ℕ :=
  (rows.map fun row => row.1.val).sum

private theorem seedIndexHigh_length_cons {N : ℕ} (value : Fin N) (rejections : ℕ) (rows : List (Fin N × ℕ)) :
    (encodeSteinerSeedIndexHighField ((value,rejections)::rows)).length =
      (seedIndexWord value).length+rejections+2+(encodeSteinerSeedIndexHighField rows).length := by
  rw [seedIndexHigh_cons]
  simp only [List.length_append,List.length_cons,List.length_map,List.length_replicate]
  omega

private theorem seedIndexUnary_length_cons {N : ℕ} (value : Fin N) (rejections : ℕ) (rows : List (Fin N × ℕ)) :
    (encodeSteinerSeedIndexUnaryField ((value,rejections)::rows)).length =
      value.val+rejections+2+(encodeSteinerSeedIndexUnaryField rows).length := by
  rw [seedIndexUnary_cons]
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem seedIndexUnary_length_le {N : ℕ} (rows : List (Fin N × ℕ)) :
    (encodeSteinerSeedIndexUnaryField rows).length ≤ (encodeSteinerSeedIndexHighField rows).length+seedIndexValueSum rows := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons row rows ih =>
    obtain ⟨value,rejections⟩ := row
    rw [seedIndexHigh_length_cons,seedIndexUnary_length_cons]
    simp only [seedIndexValueSum,List.map_cons,List.sum_cons] at ih ⊢
    omega

private noncomputable def seedIndexValueRows {N : ℕ} (rows : List (Fin N × ℕ)) (arcField : Bool)
    (trailer archive : List SeedIndexValueSymbol) :
    SeedIndexValueRun
      (seedIndexValueCfg (some .word) (encodeSteinerSeedIndexHighField rows++steinerSeedIndexFieldEnd arcField::trailer) [] [] archive)
      (seedIndexValueCfg (some .finish) (steinerSeedIndexFieldEnd arcField::trailer)
        [] [] ((encodeSteinerSeedIndexUnaryField rows).reverse++archive))
      (5*(encodeSteinerSeedIndexHighField rows).length+4*seedIndexValueSum rows+1) := by
  induction rows generalizing archive with
  | nil => exact seedIndexValueOne (seedIndexValueReadEnd arcField trailer archive)
  | cons row rows ih =>
    obtain ⟨value,rejections⟩ := row
    let word := seedIndexWord value
    let ticks := List.replicate value.val (seedIndexValueBit true)
    let marks := List.replicate rejections seedIndexValueMark
    let input := encodeSteinerSeedIndexHighField rows++steinerSeedIndexFieldEnd arcField::trailer
    let counted := marks++seedIndexValueRowEnd::input
    let saved := seedIndexValueMark::(ticks.reverse++archive)
    have read := seedIndexValueReadWord word counted [] archive
    rw [List.append_nil] at read
    have first := seedIndexValueThen read (seedIndexValueRunChild value counted archive)
    have record := seedIndexValueRecord ticks counted archive
    have next := seedIndexValueThen (seedIndexValueThen first record) (seedIndexValueRejections rejections input saved)
    have all := seedIndexValueThen next (ih (seedIndexValueRowEnd::(marks++saved)))
    have left : encodeSteinerSeedIndexHighField ((value,rejections)::rows)++steinerSeedIndexFieldEnd arcField::trailer =
        word.map seedIndexValueBit++seedIndexValueMark::counted := by
      simp only [seedIndexHigh_cons,List.append_assoc,List.cons_append,word,counted,input,marks]
    have right : (encodeSteinerSeedIndexUnaryField ((value,rejections)::rows)).reverse++archive =
        (encodeSteinerSeedIndexUnaryField rows).reverse++seedIndexValueRowEnd::(marks++saved) := by
      simp only [seedIndexUnary_cons,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc,List.nil_append,
        List.cons_append,ticks,marks,saved]
    rw [left,right]
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    rw [seedIndexHigh_length_cons]
    simp only [ticks,List.length_replicate,seedIndexValueSum,List.map_cons,List.sum_cons,word]
    omega

/-- Convert either complete index field. Preserve the exact rejection
counts, the field delimiter and every symbol after it. -/
noncomputable def steinerSeedIndexValuesMachine_run {N : ℕ} (rows : List (Fin N × ℕ)) (arcField : Bool)
    (trailer : List SeedIndexValueSymbol) :
    TM2OutputsInTime steinerSeedIndexValuesMachine
      (encodeSteinerSeedIndexHighField rows++steinerSeedIndexFieldEnd arcField::trailer)
      (some (encodeSteinerSeedIndexUnaryField rows++steinerSeedIndexFieldEnd arcField::trailer))
      (6*(encodeSteinerSeedIndexHighField rows).length+5*seedIndexValueSum rows+2) := by
  have archived := seedIndexValueRows rows arcField trailer []
  rw [List.append_nil] at archived
  have finish := seedIndexValueFinish (encodeSteinerSeedIndexUnaryField rows).reverse (steinerSeedIndexFieldEnd arcField::trailer)
  rw [List.reverse_reverse,List.length_reverse] at finish
  have all := seedIndexValueThen archived finish
  change EvalsToInTime steinerSeedIndexValuesMachine.step (initList steinerSeedIndexValuesMachine _)
    (some (haltList steinerSeedIndexValuesMachine _)) _
  rw [seedIndexValueInit,seedIndexValueHalt]
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  have outLength := seedIndexUnary_length_le rows
  omega

private theorem seedIndexHigh_length_ge_rows {N : ℕ} (rows : List (Fin N × ℕ)) :
    rows.length ≤ (encodeSteinerSeedIndexHighField rows).length := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨value,rejections⟩ := row
    rw [seedIndexHigh_length_cons,List.length_cons]
    omega

private theorem seedIndexValueSum_le {N : ℕ} (rows : List (Fin N × ℕ)) :
    seedIndexValueSum rows ≤ (encodeSteinerSeedIndexHighField rows).length*N := by
  have terms : ∀ value ∈ rows.map (fun row => row.1.val), value ≤ N := by
    intro value inside
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp inside
    exact row.1.isLt.le
  have sum : seedIndexValueSum rows ≤ rows.length*N := by
    simpa only [List.length_map,Nat.nsmul_eq_mul,seedIndexValueSum] using
      List.sum_le_length_nsmul (rows.map fun row => row.1.val) N terms
  exact sum.trans (Nat.mul_le_mul_right N (seedIndexHigh_length_ge_rows rows))

/-- The complete unary field length is bounded by the old field and its population. -/
theorem encodeSteinerSeedIndexUnaryField_length_le {N : ℕ} (rows : List (Fin N × ℕ)) :
    (encodeSteinerSeedIndexUnaryField rows).length ≤
      (N+1)*(encodeSteinerSeedIndexHighField rows).length := by
  have original := seedIndexUnary_length_le rows
  have sum := seedIndexValueSum_le rows
  rw [Nat.add_mul,one_mul,Nat.mul_comm N]
  omega

/-- The population and the original field length bound conversion time.
The bound is independent of the rest of the supplied tape. -/
noncomputable def steinerSeedIndexValuesMachine_bounded {N : ℕ} (rows : List (Fin N × ℕ)) (arcField : Bool)
    (trailer : List SeedIndexValueSymbol) :
    let length := (encodeSteinerSeedIndexHighField rows).length
    TM2OutputsInTime steinerSeedIndexValuesMachine
      (encodeSteinerSeedIndexHighField rows++steinerSeedIndexFieldEnd arcField::trailer)
      (some (encodeSteinerSeedIndexUnaryField rows++steinerSeedIndexFieldEnd arcField::trailer))
      ((6+5*N)*length+2) := by
  dsimp only
  have run := steinerSeedIndexValuesMachine_run rows arcField trailer
  have bound := seedIndexValueSum_le rows
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm N]
  omega

/-- After unary early conversion the remaining native packet still
contains the original two index fields, their delimiters, and both tails. -/
theorem encodeSteinerGraphSeedEarlyValuesPacket_indexFields {w n m : ℕ} (fields : SteinerSeedFieldLists w n m)
    (trailer : List SeedIndexValueSymbol) :
    encodeSteinerGraphSeedEarlyValuesPacket fields trailer =
      encodeSteinerGraphSeedEarlyValues fields.1++steinerGraphSeedEarlyDivider::
        (encodeSteinerSeedIndexHighField fields.2.1++steinerSeedIndexFieldEnd false::
          (encodeSteinerSeedIndexHighField fields.2.2.1++steinerSeedIndexFieldEnd true::
            (fields.2.2.2.map seedIndexValueBit++trailer))) := by
  obtain ⟨early,hubs,arcs,saved⟩ := fields
  let raw : List SeedIndexValueSymbol := (encodeSteinerPreparedSeedFields (early,hubs,arcs,saved)).map Sum.inr
  let header := encodeSteinerGraphSeedEarlyWords early
  let rest := encodeSteinerSeedIndexHighField hubs++steinerSeedIndexFieldEnd false::
    (encodeSteinerSeedIndexHighField arcs++steinerSeedIndexFieldEnd true::saved.map seedIndexValueBit)
  have rawShape : raw = header++steinerGraphSeedEarlyDivider::rest := by
    dsimp only [raw,header,rest]
    simp only [encodeSteinerPreparedSeedFields,List.map_append,List.map_cons,List.map_map,Function.comp_def]
    congr 1
    change (early.flatMap (fun value =>
      (List.ofFn ((uniformBitsEquiv w).symm value)).map
        (fun bit : Bool => (Sum.inr (some bit) : SteinerSeedWordsSymbol))++[Sum.inr none])).map
        (fun symbol => (Sum.inr (Sum.inr symbol) : SeedIndexValueSymbol)) = encodeSteinerGraphSeedEarlyWords early
    simp only [encodeSteinerGraphSeedEarlyWords,List.map_flatMap,List.map_append,List.map_map,List.map_singleton,
      Function.comp_def,steinerGraphSeedWordSymbol]
  change encodeSteinerGraphSeedEarlyValues early++steinerGraphSeedEarlyDivider::
    (raw.drop (header.length+1)++trailer) = _
  rw [rawShape]
  simp [List.drop_append,List.drop,rest]

end OnlineReachabilityPreservers
