import OnlineReachabilityPreservers.SteinerUnaryCutRowsMachine
import OnlineReachabilityPreservers.SteinerStackPrefixMove

/-! Restore chronology from newest-first unary rows, keeping both endpoints in their original order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RowFlipSymbol := SteinerGraphSeedStartSymbol
private abbrev RowFlipWord := List RowFlipSymbol
private abbrev RowFlipPorts := Fin 3
private abbrev RowFlipTapes := RowFlipPorts → RowFlipWord
private instance : Fintype RowFlipSymbol := steinerUnaryCutRowsMachine.Γk₀Fin
private instance : DecidableEq RowFlipSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))

private def rowFlipEnd : RowFlipSymbol := steinerGraphSeedWordSymbol none
private def rowFlipTally : RowFlipSymbol := steinerGraphSeedWordSymbol (some true)
private def rowFlipKey (value : ℕ) : RowFlipWord := List.replicate value rowFlipTally ++ [rowFlipEnd]

private inductive RowFlipLabel where
  | next | readEndpoint (target : Bool) | restore
  deriving Fintype

private abbrev RowFlipRegister := Option RowFlipSymbol
private abbrev RowFlipCode := StackMachineTag.Program RowFlipPorts RowFlipSymbol RowFlipLabel RowFlipRegister

private def rowFlipEndpoint (target : Bool) : StackPrefixMove RowFlipPorts RowFlipSymbol RowFlipLabel RowFlipRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some rowFlipEnd
  insert := [rowFlipEnd]
  again := .readEndpoint target
  after := some (if target then .restore else .readEndpoint true)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def rowFlipRestore : StackPrefixMove RowFlipPorts RowFlipSymbol RowFlipLabel RowFlipRegister where
  source := 1
  destination := 2
  apart := by decide
  delimiter := none
  insert := []
  again := .restore
  after := some .next
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def rowFlipProgram : RowFlipLabel → RowFlipCode
  | .next => peek 0 (fun _ seen => seen) <|
      branch Option.isSome (load (fun _ => none) (goto fun _ => .readEndpoint false)) (load (fun _ => none) halt)
  | .readEndpoint target => (rowFlipEndpoint target).code
  | .restore => rowFlipRestore.code

/-- Reverse the sequence of rows by transferring each complete row onto the front of the output. -/
abbrev steinerUnaryReverseCutRowsMachine : FinTM2 where
  K := RowFlipPorts
  k₀ := 0
  k₁ := 2
  Γ _ := RowFlipSymbol
  Λ := RowFlipLabel
  σ := RowFlipRegister
  main := .next
  initialState := none
  m := rowFlipProgram

private abbrev RowFlipHost := steinerUnaryReverseCutRowsMachine
private def rowFlipTapes (input scratch output : RowFlipWord) : RowFlipTapes := ![input,scratch,output]
private def rowFlipCfg (label : Option RowFlipLabel) (input scratch output : RowFlipWord) : RowFlipHost.Cfg :=
  ⟨label,none,rowFlipTapes input scratch output⟩
private abbrev RowFlipRun (first last : RowFlipHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime RowFlipHost.step first (some last) ticks

private theorem rowFlipSetInput (input scratch output word : RowFlipWord) :
    Function.update (rowFlipTapes input scratch output) 0 word = rowFlipTapes word scratch output := by
  funext i
  fin_cases i <;> rfl

private theorem rowFlipSetScratch (input scratch output word : RowFlipWord) :
    Function.update (rowFlipTapes input scratch output) 1 word = rowFlipTapes input word output := by
  funext i
  fin_cases i <;> rfl

private theorem rowFlipSetOutput (input scratch output word : RowFlipWord) :
    Function.update (rowFlipTapes input scratch output) 2 word = rowFlipTapes input scratch word := by
  funext i
  fin_cases i <;> rfl

private def rowFlipThen {first middle last : RowFlipHost.Cfg} {x y : ℕ}
    (before : RowFlipRun first middle x) (after : RowFlipRun middle last y) : RowFlipRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem rowFlipRowsCons {n : ℕ} (row : Fin n × Fin n) (rest : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (row::rest) =
      (rowFlipKey row.1.val ++ rowFlipKey row.2.val) ++ encodeSteinerUnaryCutRowStream rest := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
    List.map_append,List.map_replicate,rowFlipKey,rowFlipTally,rowFlipEnd,List.append_assoc,List.cons_append,List.nil_append]

private theorem rowFlipRowsAppend {n : ℕ} (first second : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (first++second) =
      encodeSteinerUnaryCutRowStream first ++ encodeSteinerUnaryCutRowStream second := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append]

private theorem rowFlipKeyLength (value : ℕ) : (rowFlipKey value).length = value+1 := by
  simp [rowFlipKey]

private def rowFlipEndpointRun (target : Bool) (value : ℕ) (input scratch output : RowFlipWord) :
    RowFlipRun (rowFlipCfg (some (.readEndpoint target)) (rowFlipKey value++input) scratch output)
      (rowFlipCfg (some (if target then .restore else .readEndpoint true))
        input ((rowFlipKey value).reverse++scratch) output) (value+1) := by
  let start := rowFlipTapes (rowFlipKey value++input) scratch output
  have run := (rowFlipEndpoint target).runUnary (host := rowFlipProgram) rfl rowFlipTally value
    (rowFlipEnd::input) start (by
      change rowFlipKey value++input=List.replicate value rowFlipTally++rowFlipEnd::input
      simp [rowFlipKey,List.append_assoc]) rfl rfl
  change RowFlipRun (rowFlipCfg (some (.readEndpoint target)) (rowFlipKey value++input) scratch output)
    ⟨some (if target then .restore else .readEndpoint true),none,
      Function.update (Function.update start 1 ([rowFlipEnd]++(List.replicate value rowFlipTally).reverse++scratch))
        0 input⟩ _ at run
  simpa only [start,rowFlipCfg,rowFlipKey,List.reverse_append,List.reverse_singleton,rowFlipSetScratch,rowFlipSetInput,
    List.append_assoc] using run

private def rowFlipRestoreRun (row input output : RowFlipWord) :
    RowFlipRun (rowFlipCfg (some .restore) input row.reverse output)
      (rowFlipCfg (some .next) input [] (row++output)) (row.length+1) := by
  let start := rowFlipTapes input row.reverse output
  have run := rowFlipRestore.runAll (host := rowFlipProgram) rfl row.reverse start rfl rfl
  change RowFlipRun (rowFlipCfg (some .restore) input row.reverse output)
    ⟨some .next,none,Function.update (Function.update start 2 ([]++row.reverse.reverse++output)) 1 []⟩
    (row.reverse.length+1) at run
  simpa only [start,rowFlipCfg,List.nil_append,List.reverse_reverse,List.length_reverse,rowFlipSetOutput,rowFlipSetScratch] using run

private def rowFlipOne (source target : ℕ) (input output : RowFlipWord) :
    let row := rowFlipKey source++rowFlipKey target
    RowFlipRun (rowFlipCfg (some .next) (row++input) [] output)
      (rowFlipCfg (some .next) input [] (row++output)) (2*row.length+2) := by
  intro row
  have gate : RowFlipRun (rowFlipCfg (some .next) (row++input) [] output)
      (rowFlipCfg (some (.readEndpoint false)) (row++input) [] output) 1 := by
    have nonempty : row++input≠[] := by simp [row,rowFlipKey]
    cases equation : row++input with
    | nil => exact (nonempty equation).elim
    | cons head tail => exact ⟨⟨1,rfl⟩,le_rfl⟩
  have first := rowFlipEndpointRun false source (rowFlipKey target++input) [] output
  have second := rowFlipEndpointRun true target input (rowFlipKey source).reverse output
  have restore := rowFlipRestoreRun row input output
  rw [List.append_nil] at first
  change RowFlipRun (rowFlipCfg (some .next) ((rowFlipKey source++rowFlipKey target)++input) [] output)
    (rowFlipCfg (some (.readEndpoint false)) ((rowFlipKey source++rowFlipKey target)++input) [] output) 1 at gate
  rw [List.append_assoc] at gate
  change RowFlipRun (rowFlipCfg (some .restore) input (rowFlipKey source++rowFlipKey target).reverse output)
    (rowFlipCfg (some .next) input [] (row++output)) (row.length+1) at restore
  rw [List.reverse_append] at restore
  have run := rowFlipThen (rowFlipThen (rowFlipThen gate first) second) restore
  have associated : row++input=rowFlipKey source++(rowFlipKey target++input) := List.append_assoc _ _ _
  rw [associated]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have bytes : row.length=source+target+2 := by simp only [row,List.length_append,rowFlipKeyLength]; omega
  omega

private def rowFlipFrom {n : ℕ} (rows : List (Fin n × Fin n)) (output : RowFlipWord) :
    RowFlipRun (rowFlipCfg (some .next) (encodeSteinerUnaryCutRowStream rows) [] output)
      (rowFlipCfg none [] [] (encodeSteinerUnaryCutRowStream rows.reverse++output))
      (2*(encodeSteinerUnaryCutRowStream rows).length+2*rows.length+1) := by
  induction rows generalizing output with
  | nil => exact ⟨⟨1,rfl⟩,le_rfl⟩
  | cons row rest ih =>
    let word := rowFlipKey row.1.val++rowFlipKey row.2.val
    have first := rowFlipOne row.1.val row.2.val (encodeSteinerUnaryCutRowStream rest) output
    have last := ih (word++output)
    have single : encodeSteinerUnaryCutRowStream [row] = word := by
      rw [rowFlipRowsCons,show (encodeSteinerUnaryCutRowStream ([] : List (Fin n × Fin n)))=[] from rfl,List.append_nil]
    change RowFlipRun (rowFlipCfg (some .next) (word++encodeSteinerUnaryCutRowStream rest) [] output)
      (rowFlipCfg (some .next) (encodeSteinerUnaryCutRowStream rest) [] (word++output)) (2*word.length+2) at first
    have all := rowFlipThen first last
    let cost := 2*word.length+2+(2*(encodeSteinerUnaryCutRowStream rest).length+2*rest.length+1)
    have composed : RowFlipRun (rowFlipCfg (some .next) (encodeSteinerUnaryCutRowStream (row::rest)) [] output)
        (rowFlipCfg none [] [] (encodeSteinerUnaryCutRowStream (row::rest).reverse++output)) cost := by
      rw [rowFlipRowsCons,List.reverse_cons,rowFlipRowsAppend,single]
      simpa only [List.append_assoc,word,cost] using all
    refine ⟨composed.toEvalsTo,composed.steps_le_m.trans ?_⟩
    rw [rowFlipRowsCons]
    change cost≤2*(word++encodeSteinerUnaryCutRowStream rest).length+2*(row::rest).length+1
    simp only [cost,List.length_append,List.length_cons]
    omega

private theorem rowFlipRowCount {n : ℕ} (rows : List (Fin n × Fin n)) :
    2*rows.length≤(encodeSteinerUnaryCutRowStream rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rest ih =>
    rw [rowFlipRowsCons,List.length_append,List.length_append,rowFlipKeyLength,rowFlipKeyLength,List.length_cons]
    omega

/-- Reverse the row order in linear time while retaining an arbitrary existing output suffix. -/
def steinerUnaryReverseCutRowsMachine_frame {n : ℕ} (rows : List (Fin n × Fin n)) (suffix : RowFlipWord) :
    RowFlipRun (rowFlipCfg (some .next) (encodeSteinerUnaryCutRowStream rows) [] suffix)
      (rowFlipCfg none [] [] (encodeSteinerUnaryCutRowStream rows.reverse++suffix))
      (3*(encodeSteinerUnaryCutRowStream rows).length+1) := by
  have run := rowFlipFrom rows suffix
  have count := rowFlipRowCount rows
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

/-- On a bare input, the output is exactly the same directed rows in reverse order. -/
def steinerUnaryReverseCutRowsMachine_run {n : ℕ} (rows : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryCutRowStream rows
    TM2OutputsInTime RowFlipHost input (some (encodeSteinerUnaryCutRowStream rows.reverse)) (3*input.length+1) := by
  intro input
  have run := steinerUnaryReverseCutRowsMachine_frame rows []
  rw [List.append_nil] at run
  have entry : initList RowFlipHost input = rowFlipCfg (some .next) input [] [] := by
    apply congrArg (fun tapes : RowFlipTapes => (⟨some .next,none,tapes⟩ : RowFlipHost.Cfg))
    funext i
    fin_cases i <;> rfl
  have exit : haltList RowFlipHost (encodeSteinerUnaryCutRowStream rows.reverse) =
      rowFlipCfg none [] [] (encodeSteinerUnaryCutRowStream rows.reverse) := by
    apply congrArg (fun tapes : RowFlipTapes => (⟨none,none,tapes⟩ : RowFlipHost.Cfg))
    funext i
    fin_cases i <;> rfl
  change EvalsToInTime RowFlipHost.step (initList RowFlipHost input)
    (some (haltList RowFlipHost (encodeSteinerUnaryCutRowStream rows.reverse))) (3*input.length+1)
  rw [entry,exit]
  exact run

end OnlineReachabilityPreservers
