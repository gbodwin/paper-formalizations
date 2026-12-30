import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackPrefixMove

/-! Prefix an ordinal to each row in an ordered Cartesian product. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- A unary ordinal bound and the rows to repeat at each ordinal. -/
structure SteinerUnaryRoundingRows where
  count : ℕ
  rows : List (List (Option Bool))
  deriving DecidableEq

abbrev SteinerUnaryRoundingRowSymbol := Bool ⊕ Option Bool

private abbrev RoundingRowsSymbol := SteinerUnaryRoundingRowSymbol
private def roundingRowsBoundary : RoundingRowsSymbol := Sum.inl false
private def roundingRowsControl : RoundingRowsSymbol := Sum.inl true
private def roundingRowsTally : RoundingRowsSymbol := Sum.inr (some true)
private def roundingRowsField : RoundingRowsSymbol := Sum.inr none
private abbrev roundingRowsTallies (count : ℕ) : List RoundingRowsSymbol := List.replicate count roundingRowsTally

/-- Each row ends with a dedicated marker, distinct from every symbol in its fields. -/
def encodeSteinerUnaryRoundingRows (rows : List (List (Option Bool))) : List SteinerUnaryRoundingRowSymbol :=
  rows.flatMap fun row => row.map Sum.inr++[roundingRowsBoundary]

/-- Numerically prefix one unary ordinal and its field separator. -/
def steinerUnaryRoundingPrefixRow (ordinal : ℕ) (row : List (Option Bool)) : List (Option Bool) :=
  List.replicate ordinal (some true)++none::row

/-- Enumerate the pairs in increasing ordinal order and retain the input order inside each group. -/
def steinerUnaryRoundingPrefixRows (count : ℕ) (rows : List (List (Option Bool))) : List (List (Option Bool)) :=
  (List.range count).flatMap fun ordinal => rows.map (steinerUnaryRoundingPrefixRow ordinal)

/-- The finite product has one row at every valid ordinal for every input row. -/
theorem steinerUnaryRoundingPrefixRows_length (count : ℕ) (rows : List (List (Option Bool))) :
    (steinerUnaryRoundingPrefixRows count rows).length = count*rows.length := by
  unfold steinerUnaryRoundingPrefixRows
  simp [List.length_flatMap]

/-- Membership is exactly membership in an ordinal group and its original row list. -/
theorem mem_steinerUnaryRoundingPrefixRows {count : ℕ} {rows : List (List (Option Bool))} {row : List (Option Bool)} :
    row ∈ steinerUnaryRoundingPrefixRows count rows ↔
      ∃ ordinal < count, ∃ original ∈ rows, steinerUnaryRoundingPrefixRow ordinal original = row := by
  simp only [steinerUnaryRoundingPrefixRows,List.mem_flatMap,List.mem_range,List.mem_map]

/-- The unary bound precedes the rows. -/
def encodeSteinerUnaryRoundingPrefixRows (input : SteinerUnaryRoundingRows) : List SteinerUnaryRoundingRowSymbol :=
  roundingRowsTallies input.count++roundingRowsControl::encodeSteinerUnaryRoundingRows input.rows

/-- The complete ordered row stream. -/
def steinerUnaryRoundingPrefixRowsAnswer (input : SteinerUnaryRoundingRows) : List SteinerUnaryRoundingRowSymbol :=
  encodeSteinerUnaryRoundingRows (steinerUnaryRoundingPrefixRows input.count input.rows)

private inductive RoundingRowsLabel where
  | loadBound | saveRows | nextOrdinal | nextRow | copyPayload | copyOrdinal | restoreOrdinal | restoreRows | clearRows
  deriving DecidableEq

private instance : Fintype RoundingRowsLabel where
  elems := {.loadBound,.saveRows,.nextOrdinal,.nextRow,.copyPayload,.copyOrdinal,.restoreOrdinal,.restoreRows,.clearRows}
  complete label := by cases label <;> decide

private abbrev RoundingRowsRegister := Option RoundingRowsSymbol
private abbrev RoundingRowsCode := StackMachineTag.Program (Fin 6) RoundingRowsSymbol RoundingRowsLabel RoundingRowsRegister

private def roundingRowsNext (label : RoundingRowsLabel) : RoundingRowsCode := load (fun _ => none) (goto fun _ => label)
private def roundingRowsPut (port : Fin 6) (token : RoundingRowsSymbol) (rest : RoundingRowsCode) : RoundingRowsCode := push port (fun _ => token) rest
private def roundingRowsPutRead (port : Fin 6) (rest : RoundingRowsCode) : RoundingRowsCode := push port (fun seen => seen.getD roundingRowsBoundary) rest
private def roundingRowsPop (port : Fin 6) (rest : RoundingRowsCode) : RoundingRowsCode := pop port (fun _ seen => seen) rest
private def roundingRowsEmitField : RoundingRowsCode := roundingRowsPut 4 roundingRowsField (roundingRowsNext .copyOrdinal)

private def roundingRowsMove (source destination : Fin 6) (apart : source ≠ destination)
    (again after : RoundingRowsLabel) : StackPrefixMove (Fin 6) RoundingRowsSymbol RoundingRowsLabel RoundingRowsRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := none
  insert := []
  again := again
  after := some after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def roundingRowsSave := roundingRowsMove 0 2 (by decide) .saveRows .nextOrdinal
private def roundingRowsRestore := roundingRowsMove 3 2 (by decide) .restoreRows .nextOrdinal

private def roundingRowsProgram : RoundingRowsLabel → RoundingRowsCode
  | .loadBound => roundingRowsPop 0 <| branch (fun seen => decide (seen = some roundingRowsTally))
      (roundingRowsPut 1 roundingRowsTally (roundingRowsNext .loadBound)) (roundingRowsNext .saveRows)
  | .saveRows => roundingRowsSave.code
  | .nextOrdinal => roundingRowsPop 1 <| branch Option.isSome (roundingRowsNext .nextRow) (roundingRowsNext .clearRows)
  | .nextRow => roundingRowsPop 2 <| branch Option.isSome
      (roundingRowsPut 4 roundingRowsBoundary (roundingRowsPut 3 roundingRowsBoundary (roundingRowsNext .copyPayload)))
      (roundingRowsNext .restoreRows)
  | .copyPayload => roundingRowsPop 2 <| branch Option.isSome
      (branch (fun seen => decide (seen = some roundingRowsBoundary))
        (roundingRowsPut 2 roundingRowsBoundary roundingRowsEmitField)
        (roundingRowsPutRead 4 (roundingRowsPutRead 3 (roundingRowsNext .copyPayload)))) roundingRowsEmitField
  | .copyOrdinal => roundingRowsPop 1 <| branch Option.isSome
      (roundingRowsPut 4 roundingRowsTally (roundingRowsPut 5 roundingRowsTally (roundingRowsNext .copyOrdinal)))
      (roundingRowsNext .restoreOrdinal)
  | .restoreOrdinal => roundingRowsPop 5 <| branch Option.isSome
      (roundingRowsPut 1 roundingRowsTally (roundingRowsNext .restoreOrdinal)) (roundingRowsNext .nextRow)
  | .restoreRows => roundingRowsRestore.code
  | .clearRows => roundingRowsPop 2 <| branch Option.isSome (roundingRowsNext .clearRows) (load (fun _ => none) halt)

/-- Count down the ordinals and prepend each group, preserving the original row stream for the next ordinal. -/
abbrev steinerUnaryRoundingPrefixRowsMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 4
  Γ _ := RoundingRowsSymbol
  Λ := RoundingRowsLabel
  σ := RoundingRowsRegister
  m := roundingRowsProgram
  initialState := none
  main := .loadBound

private abbrev RoundingRowsHost := steinerUnaryRoundingPrefixRowsMachine

private def roundingRowsTapes (input : List RoundingRowsSymbol) (count : ℕ)
    (active saved out : List RoundingRowsSymbol) (used : ℕ) : Fin 6 → List RoundingRowsSymbol :=
  ![input,roundingRowsTallies count,active,saved,out,roundingRowsTallies used]

private def roundingRowsCfg (label : Option RoundingRowsLabel) (input : List RoundingRowsSymbol) (count : ℕ)
    (active saved out : List RoundingRowsSymbol) (used : ℕ) : RoundingRowsHost.Cfg :=
  ⟨label,none,roundingRowsTapes input count active saved out used⟩

private abbrev RoundingRowsRun (a b : RoundingRowsHost.Cfg) (time : ℕ) := EvalsToInTime RoundingRowsHost.step a (some b) time

private def roundingRowsTick (label : RoundingRowsLabel) (tapes : Fin 6 → List RoundingRowsSymbol) (after : RoundingRowsHost.Cfg)
    (step : TM2.stepAux (roundingRowsProgram label) none tapes = after) :
    RoundingRowsRun ⟨some label,none,tapes⟩ after 1 := ⟨⟨1,congrArg some step⟩,le_rfl⟩

private def roundingRowsThen {a b c : RoundingRowsHost.Cfg} {x y : ℕ}
    (first : RoundingRowsRun a b x) (second : RoundingRowsRun b c y) : RoundingRowsRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def roundingRowsLoadBound (count used : ℕ) (rows : List RoundingRowsSymbol) :
    RoundingRowsRun (roundingRowsCfg (some .loadBound) (roundingRowsTallies count++roundingRowsControl::rows) used [] [] [] 0)
      (roundingRowsCfg (some .saveRows) rows (used+count) [] [] [] 0) (count+1) := by
  induction count generalizing used with
  | zero =>
    refine roundingRowsTick .loadBound _ _ ?_
    apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.saveRows) none)
    funext slot
    fin_cases slot <;> rfl
  | succ count ih =>
    let rest := roundingRowsTallies count++roundingRowsControl::rows
    have tick : RoundingRowsRun (roundingRowsCfg (some .loadBound) (roundingRowsTally::rest) used [] [] [] 0)
        (roundingRowsCfg (some .loadBound) rest (used+1) [] [] [] 0) 1 := by
      refine roundingRowsTick .loadBound _ _ ?_
      apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.loadBound) none)
      funext slot
      fin_cases slot <;> rfl
    have run := roundingRowsThen tick (ih (used+1))
    rw [show used+(count+1) = used+1+count by omega]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def roundingRowsSaveRun (count : ℕ) (rows : List RoundingRowsSymbol) :
    RoundingRowsRun (roundingRowsCfg (some .saveRows) rows count [] [] [] 0)
      (roundingRowsCfg (some .nextOrdinal) [] count rows.reverse [] [] 0) (rows.length+1) := by
  let before := roundingRowsTapes rows count [] [] [] 0
  have run := roundingRowsSave.runAll (host := roundingRowsProgram) rfl rows before rfl rfl
  have shape : roundingRowsSave.afterTapes rows [] before = roundingRowsTapes [] count rows.reverse [] [] 0 := by
    change Function.update (Function.update before 2 ([]++rows.reverse++[])) 0 [] = _
    simp only [List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  rw [shape] at run
  exact run

private def roundingRowsCopyOrdinal (count used : ℕ) (active saved out : List RoundingRowsSymbol) :
    RoundingRowsRun (roundingRowsCfg (some .copyOrdinal) [] count active saved out used)
      (roundingRowsCfg (some .restoreOrdinal) [] 0 active saved (roundingRowsTallies count++out) (used+count)) (count+1) := by
  induction count generalizing out used with
  | zero =>
    refine roundingRowsTick .copyOrdinal _ _ ?_
    apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.restoreOrdinal) none)
    funext slot
    fin_cases slot <;> rfl
  | succ count ih =>
    have tick : RoundingRowsRun (roundingRowsCfg (some .copyOrdinal) [] (count+1) active saved out used)
        (roundingRowsCfg (some .copyOrdinal) [] count active saved (roundingRowsTally::out) (used+1)) 1 := by
      refine roundingRowsTick .copyOrdinal _ _ ?_
      apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.copyOrdinal) none)
      funext slot
      fin_cases slot <;> rfl
    have run := roundingRowsThen tick (ih (used+1) (roundingRowsTally::out))
    rw [show used+(count+1) = used+1+count by omega]
    simp only [roundingRowsTallies,List.replicate_succ',List.append_assoc,List.singleton_append]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def roundingRowsRestoreOrdinal (count used : ℕ) (active saved out : List RoundingRowsSymbol) :
    RoundingRowsRun (roundingRowsCfg (some .restoreOrdinal) [] count active saved out used)
      (roundingRowsCfg (some .nextRow) [] (count+used) active saved out 0) (used+1) := by
  induction used generalizing count with
  | zero =>
    refine roundingRowsTick .restoreOrdinal _ _ ?_
    apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.nextRow) none)
    funext slot
    fin_cases slot <;> rfl
  | succ used ih =>
    have tick : RoundingRowsRun (roundingRowsCfg (some .restoreOrdinal) [] count active saved out (used+1))
        (roundingRowsCfg (some .restoreOrdinal) [] (count+1) active saved out used) 1 := by
      refine roundingRowsTick .restoreOrdinal _ _ ?_
      apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.restoreOrdinal) none)
      funext slot
      fin_cases slot <;> rfl
    have run := roundingRowsThen tick (ih (count+1))
    rw [show count+(used+1) = count+1+used by omega]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private theorem roundingRowsEncode_append (a b : List (List (Option Bool))) :
    encodeSteinerUnaryRoundingRows (a++b) = encodeSteinerUnaryRoundingRows a++encodeSteinerUnaryRoundingRows b := by
  unfold encodeSteinerUnaryRoundingRows
  exact List.flatMap_append

private theorem roundingRowsEncode_row (row : List (Option Bool)) :
    encodeSteinerUnaryRoundingRows [row] = row.map Sum.inr++[roundingRowsBoundary] := by
  simp only [encodeSteinerUnaryRoundingRows,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private theorem roundingRowsReverse_snoc (rows : List (List (Option Bool))) (row : List (Option Bool)) :
    (encodeSteinerUnaryRoundingRows (rows++[row])).reverse =
      roundingRowsBoundary::(row.reverse.map Sum.inr++(encodeSteinerUnaryRoundingRows rows).reverse) := by
  rw [roundingRowsEncode_append,List.reverse_append,roundingRowsEncode_row,List.reverse_append,List.reverse_singleton,← List.map_reverse]
  rfl

private theorem roundingRowsReverse_head (rows : List (List (Option Bool))) :
    (encodeSteinerUnaryRoundingRows rows).reverse.head? = none ∨
      (encodeSteinerUnaryRoundingRows rows).reverse.head? = some roundingRowsBoundary := by
  induction rows using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton prior row _ => rw [roundingRowsReverse_snoc]; exact Or.inr rfl

private def roundingRowsReadPayload (count : ℕ) (scanned : List (Option Bool)) (active saved out : List RoundingRowsSymbol)
    (next : active.head? = none ∨ active.head? = some roundingRowsBoundary) :
    RoundingRowsRun (roundingRowsCfg (some .copyPayload) [] count (scanned.map Sum.inr++active) saved out 0)
      (roundingRowsCfg (some .copyOrdinal) [] count active (scanned.reverse.map Sum.inr++saved)
        (roundingRowsField::(scanned.reverse.map Sum.inr++out)) 0) (scanned.length+1) := by
  induction scanned generalizing saved out with
  | nil =>
    cases active with
    | nil =>
      refine roundingRowsTick .copyPayload _ _ ?_
      apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.copyOrdinal) none)
      funext slot
      fin_cases slot <;> rfl
    | cons marker rest =>
      have isMarker : marker = roundingRowsBoundary := by simpa only [List.head?_cons,Option.some.injEq,Option.some_ne_none,false_or] using next
      subst marker
      refine roundingRowsTick .copyPayload _ _ ?_
      apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.copyOrdinal) none)
      funext slot
      fin_cases slot <;> rfl
  | cons token rest ih =>
    let after := rest.map (Sum.inr : Option Bool → RoundingRowsSymbol)++active
    have tick : RoundingRowsRun (roundingRowsCfg (some .copyPayload) [] count (Sum.inr token::after) saved out 0)
        (roundingRowsCfg (some .copyPayload) [] count after (Sum.inr token::saved) (Sum.inr token::out) 0) 1 := by
      refine roundingRowsTick .copyPayload _ _ ?_
      apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.copyPayload) none)
      funext slot
      fin_cases slot <;> rfl
    have run := roundingRowsThen tick (ih (Sum.inr token::saved) (Sum.inr token::out))
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by simp only [List.length_cons]; omega)⟩

private theorem roundingRowsPrefixEncoded (count : ℕ) (row : List (Option Bool)) :
    encodeSteinerUnaryRoundingRows [steinerUnaryRoundingPrefixRow count row] =
      roundingRowsTallies count++roundingRowsField::(row.map Sum.inr++[roundingRowsBoundary]) := by
  rw [roundingRowsEncode_row]
  simp only [steinerUnaryRoundingPrefixRow,List.map_append,List.map_cons,List.map_replicate,List.append_assoc,List.cons_append]
  rfl

private def roundingRowsRunOne (count : ℕ) (prior : List (List (Option Bool))) (row : List (Option Bool))
    (saved out : List RoundingRowsSymbol) :
    RoundingRowsRun (roundingRowsCfg (some .nextRow) [] count (encodeSteinerUnaryRoundingRows (prior++[row])).reverse saved out 0)
      (roundingRowsCfg (some .nextRow) [] count (encodeSteinerUnaryRoundingRows prior).reverse
        (encodeSteinerUnaryRoundingRows [row]++saved) (encodeSteinerUnaryRoundingRows [steinerUnaryRoundingPrefixRow count row]++out) 0)
      (row.length+2*count+4) := by
  let active := (encodeSteinerUnaryRoundingRows prior).reverse
  let pending := row.reverse.map (Sum.inr : Option Bool → RoundingRowsSymbol)++active
  let savedWithBoundary := roundingRowsBoundary::saved
  let outWithBoundary := roundingRowsBoundary::out
  have start : RoundingRowsRun (roundingRowsCfg (some .nextRow) [] count (roundingRowsBoundary::pending) saved out 0)
      (roundingRowsCfg (some .copyPayload) [] count pending savedWithBoundary outWithBoundary 0) 1 := by
    refine roundingRowsTick .nextRow _ _ ?_
    apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.copyPayload) none)
    funext slot
    fin_cases slot <;> rfl
  have payload := roundingRowsReadPayload count row.reverse active savedWithBoundary outWithBoundary (roundingRowsReverse_head prior)
  rw [List.reverse_reverse,List.length_reverse] at payload
  let rowSaved := row.map (Sum.inr : Option Bool → RoundingRowsSymbol)++savedWithBoundary
  let rowOut := roundingRowsField::(row.map (Sum.inr : Option Bool → RoundingRowsSymbol)++outWithBoundary)
  have ordinal := roundingRowsCopyOrdinal count 0 active rowSaved rowOut
  have restore := roundingRowsRestoreOrdinal 0 count active rowSaved (roundingRowsTallies count++rowOut)
  simp only [Nat.zero_add] at ordinal restore
  have run := roundingRowsThen (roundingRowsThen (roundingRowsThen start payload) ordinal) restore
  have sameSaved : rowSaved = encodeSteinerUnaryRoundingRows [row]++saved := by
    rw [roundingRowsEncode_row]
    simp only [rowSaved,savedWithBoundary,List.append_assoc,List.singleton_append]
  have sameOut : roundingRowsTallies count++rowOut = encodeSteinerUnaryRoundingRows [steinerUnaryRoundingPrefixRow count row]++out := by
    rw [roundingRowsPrefixEncoded]
    simp only [rowOut,outWithBoundary,List.append_assoc,List.cons_append,List.nil_append]
  change RoundingRowsRun (roundingRowsCfg (some .nextRow) [] count (roundingRowsBoundary::pending) saved out 0)
    (roundingRowsCfg (some .nextRow) [] count active rowSaved (roundingRowsTallies count++rowOut) 0) _ at run
  rw [sameSaved,sameOut] at run
  rw [roundingRowsReverse_snoc]
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def roundingRowsRunGroup (count : ℕ) (rows : List (List (Option Bool))) (saved out : List RoundingRowsSymbol) :
    RoundingRowsRun (roundingRowsCfg (some .nextRow) [] count (encodeSteinerUnaryRoundingRows rows).reverse saved out 0)
      (roundingRowsCfg (some .restoreRows) [] count [] (encodeSteinerUnaryRoundingRows rows++saved)
        (encodeSteinerUnaryRoundingRows (rows.map (steinerUnaryRoundingPrefixRow count))++out) 0)
      ((2*count+4)*(encodeSteinerUnaryRoundingRows rows).length+1) := by
  induction rows using List.reverseRecOn generalizing saved out with
  | nil =>
    refine roundingRowsTick .nextRow _ _ ?_
    apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.restoreRows) none)
    funext slot
    fin_cases slot <;> rfl
  | append_singleton prior row ih =>
    let rowSaved := encodeSteinerUnaryRoundingRows [row]++saved
    let rowOut := encodeSteinerUnaryRoundingRows [steinerUnaryRoundingPrefixRow count row]++out
    have one := roundingRowsRunOne count prior row saved out
    have earlier := ih rowSaved rowOut
    have run := roundingRowsThen one earlier
    rw [roundingRowsEncode_append] at run
    rw [List.map_append,List.map_cons,List.map_nil,roundingRowsEncode_append,roundingRowsEncode_append,List.append_assoc,List.append_assoc]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    simp only [List.length_append,roundingRowsEncode_row,List.length_map,List.length_singleton]
    have paid : row.length ≤ (2*count+4)*row.length := by
      have times := Nat.mul_le_mul_right row.length (show 1 ≤ 2*count+4 by omega)
      simpa only [Nat.one_mul] using times
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega

private def roundingRowsRestoreGroup (count : ℕ) (rows out : List RoundingRowsSymbol) :
    RoundingRowsRun (roundingRowsCfg (some .restoreRows) [] count [] rows out 0)
      (roundingRowsCfg (some .nextOrdinal) [] count rows.reverse [] out 0) (rows.length+1) := by
  let before := roundingRowsTapes [] count [] rows out 0
  have run := roundingRowsRestore.runAll (host := roundingRowsProgram) rfl rows before rfl rfl
  have shape : roundingRowsRestore.afterTapes rows [] before = roundingRowsTapes [] count rows.reverse [] out 0 := by
    change Function.update (Function.update before 2 ([]++rows.reverse++[])) 3 [] = _
    simp only [List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  rw [shape] at run
  exact run

private def roundingRowsClear (rows out : List RoundingRowsSymbol) :
    RoundingRowsRun (roundingRowsCfg (some .clearRows) [] 0 rows [] out 0)
      (roundingRowsCfg none [] 0 [] [] out 0) (rows.length+1) := by
  induction rows with
  | nil =>
    refine roundingRowsTick .clearRows _ _ ?_
    apply congrArg (TM2.Cfg.mk none none)
    funext slot
    fin_cases slot <;> rfl
  | cons token rest ih =>
    have tick : RoundingRowsRun (roundingRowsCfg (some .clearRows) [] 0 (token::rest) [] out 0)
        (roundingRowsCfg (some .clearRows) [] 0 rest [] out 0) 1 := by
      refine roundingRowsTick .clearRows _ _ ?_
      apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.clearRows) none)
      funext slot
      fin_cases slot <;> rfl
    have run := roundingRowsThen tick ih
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    simp only [List.length_cons]
    omega

private theorem roundingRowsPrefix_succ (count : ℕ) (rows : List (List (Option Bool))) :
    steinerUnaryRoundingPrefixRows (count+1) rows =
      steinerUnaryRoundingPrefixRows count rows++rows.map (steinerUnaryRoundingPrefixRow count) := by
  simp only [steinerUnaryRoundingPrefixRows,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private def roundingRowsIterate (count : ℕ) (rows : List (List (Option Bool))) (out : List RoundingRowsSymbol) :
    let raw := encodeSteinerUnaryRoundingRows rows
    let S := raw.length
    RoundingRowsRun (roundingRowsCfg (some .nextOrdinal) [] count raw.reverse [] out 0)
      (roundingRowsCfg none [] 0 [] [] (encodeSteinerUnaryRoundingRows (steinerUnaryRoundingPrefixRows count rows)++out) 0)
      (count*((2*count+5)*S+3)+S+2) := by
  let raw := encodeSteinerUnaryRoundingRows rows
  let S := raw.length
  induction count generalizing out with
  | zero =>
    have tick : RoundingRowsRun (roundingRowsCfg (some .nextOrdinal) [] 0 raw.reverse [] out 0)
        (roundingRowsCfg (some .clearRows) [] 0 raw.reverse [] out 0) 1 := by
      refine roundingRowsTick .nextOrdinal _ _ ?_
      apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.clearRows) none)
      funext slot
      fin_cases slot <;> rfl
    have run := roundingRowsThen tick (roundingRowsClear raw.reverse out)
    rw [List.length_reverse] at run
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change 1+(S+1) ≤ 0*((2*0+5)*S+3)+S+2
    omega
  | succ count ih =>
    let group := encodeSteinerUnaryRoundingRows (rows.map (steinerUnaryRoundingPrefixRow count))++out
    have tick : RoundingRowsRun (roundingRowsCfg (some .nextOrdinal) [] (count+1) raw.reverse [] out 0)
        (roundingRowsCfg (some .nextRow) [] count raw.reverse [] out 0) 1 := by
      refine roundingRowsTick .nextOrdinal _ _ ?_
      apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.nextRow) none)
      funext slot
      fin_cases slot <;> rfl
    have evaluated := roundingRowsRunGroup count rows [] out
    rw [List.append_nil] at evaluated
    have restored := roundingRowsRestoreGroup count raw group
    have remaining := ih group
    have run := roundingRowsThen (roundingRowsThen (roundingRowsThen tick evaluated) restored) remaining
    dsimp only
    rw [roundingRowsPrefix_succ,roundingRowsEncode_append,List.append_assoc]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change 1+((2*count+4)*S+1)+(S+1)+(count*((2*count+5)*S+3)+S+2) ≤ (count+1)*((2*(count+1)+5)*S+3)+S+2
    calc
      _ = (count+1)*((2*count+5)*S+3)+S+2 := by ring
      _ ≤ _ := by gcongr; omega

private theorem roundingRowsInputSize (input : SteinerUnaryRoundingRows) :
    (encodeSteinerUnaryRoundingPrefixRows input).length = input.count+(encodeSteinerUnaryRoundingRows input.rows).length+1 := by
  simp only [encodeSteinerUnaryRoundingPrefixRows,roundingRowsTallies,List.length_append,List.length_cons,List.length_replicate]
  omega

/-- The bound includes copying the input once and running each bounded ordinal group. -/
def steinerUnaryRoundingPrefixRowsTime (inputLength : ℕ) : ℕ := 8*(inputLength+1)^3

/-- The output is in increasing ordinal order, preserving the input row order within each group. -/
def steinerUnaryRoundingPrefixRowsMachine_run (input : SteinerUnaryRoundingRows) :
    let raw := encodeSteinerUnaryRoundingPrefixRows input
    TM2OutputsInTime steinerUnaryRoundingPrefixRowsMachine raw (some (steinerUnaryRoundingPrefixRowsAnswer input))
      (steinerUnaryRoundingPrefixRowsTime raw.length) := by
  let raw := encodeSteinerUnaryRoundingPrefixRows input
  let rows := encodeSteinerUnaryRoundingRows input.rows
  let out := steinerUnaryRoundingPrefixRowsAnswer input
  let X := raw.length
  let S := rows.length
  have count := roundingRowsLoadBound input.count 0 rows
  rw [Nat.zero_add] at count
  have save := roundingRowsSaveRun input.count rows
  have loop := roundingRowsIterate input.count input.rows []
  rw [List.append_nil] at loop
  have run := roundingRowsThen (roundingRowsThen count save) loop
  have started : roundingRowsCfg (some .loadBound) raw 0 [] [] [] 0 = initList RoundingRowsHost raw := by
    apply congrArg (TM2.Cfg.mk (some RoundingRowsLabel.loadBound) none)
    funext slot
    fin_cases slot <;> rfl
  have finished : roundingRowsCfg none [] 0 [] [] out 0 = haltList RoundingRowsHost out := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot
    fin_cases slot <;> rfl
  change RoundingRowsRun (roundingRowsCfg (some .loadBound) raw 0 [] [] [] 0) (roundingRowsCfg none [] 0 [] [] out 0) _ at run
  rw [started,finished] at run
  have size : X = input.count+S+1 := roundingRowsInputSize input
  have countFits : input.count ≤ X := by omega
  have rowsFit : S ≤ X := by omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change input.count+1+(S+1)+(input.count*((2*input.count+5)*S+3)+S+2) ≤ 8*(X+1)^3
  calc
    _ = X+1+(input.count*((2*input.count+5)*S+3)+S+2) := by omega
    _ ≤ X+1+(X*((2*X+5)*X+3)+X+2) := by gcongr
    _ ≤ _ := by ring_nf; omega

noncomputable def steinerUnaryRoundingPrefixRowsMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryRoundingPrefixRows id steinerUnaryRoundingPrefixRowsAnswer where
  tm := steinerUnaryRoundingPrefixRowsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 8*(Polynomial.X+Polynomial.C 1)^3
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_C_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C,steinerUnaryRoundingPrefixRowsTime] using steinerUnaryRoundingPrefixRowsMachine_run input

private theorem roundingRowsGroupSize (count : ℕ) (rows : List (List (Option Bool))) :
    (encodeSteinerUnaryRoundingRows (rows.map (steinerUnaryRoundingPrefixRow count))).length ≤
      (count+2)*(encodeSteinerUnaryRoundingRows rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rest ih =>
    change (encodeSteinerUnaryRoundingRows ([steinerUnaryRoundingPrefixRow count row]++rest.map (steinerUnaryRoundingPrefixRow count))).length ≤
      (count+2)*(encodeSteinerUnaryRoundingRows ([row]++rest)).length
    rw [roundingRowsEncode_append,roundingRowsEncode_append,List.length_append,List.length_append,Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    rw [roundingRowsPrefixEncoded,roundingRowsEncode_row]
    simp only [roundingRowsTallies,List.length_append,List.length_cons,List.length_replicate,List.length_map,
      List.length_nil,Nat.zero_add]
    have enough := Nat.mul_le_mul_right row.length (show 1 ≤ count+2 by omega)
    simp only [Nat.one_mul] at enough
    rw [Nat.mul_add,Nat.mul_one]
    omega

private theorem roundingRowsAnswerSize (count : ℕ) (rows : List (List (Option Bool))) :
    (encodeSteinerUnaryRoundingRows (steinerUnaryRoundingPrefixRows count rows)).length ≤ count*(count+2)*(encodeSteinerUnaryRoundingRows rows).length := by
  let S := (encodeSteinerUnaryRoundingRows rows).length
  induction count with
  | zero => exact Nat.zero_le _
  | succ count ih =>
    rw [roundingRowsPrefix_succ,roundingRowsEncode_append,List.length_append]
    have size := Nat.add_le_add ih (roundingRowsGroupSize count rows)
    refine size.trans ?_
    change count*(count+2)*S+(count+2)*S ≤ (count+1)*(count+1+2)*S
    calc
      _ = (count+1)*(count+2)*S := by ring
      _ ≤ _ := by gcongr; omega

/-- The row stream has polynomial size in the input bound and original row lengths. -/
theorem steinerUnaryRoundingPrefixRowsAnswer_length_le (input : SteinerUnaryRoundingRows) :
    let X := (encodeSteinerUnaryRoundingPrefixRows input).length
    (steinerUnaryRoundingPrefixRowsAnswer input).length ≤ (X+2)^3 := by
  let X := (encodeSteinerUnaryRoundingPrefixRows input).length
  let S := (encodeSteinerUnaryRoundingRows input.rows).length
  have size : X = input.count+S+1 := roundingRowsInputSize input
  have countFit : input.count ≤ X+2 := by omega
  have secondFit : input.count+2 ≤ X+2 := by omega
  have rowsFit : S ≤ X+2 := by omega
  refine (roundingRowsAnswerSize input.count input.rows).trans ?_
  rw [pow_succ,pow_succ,pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul countFit secondFit) rowsFit

end OnlineReachabilityPreservers
