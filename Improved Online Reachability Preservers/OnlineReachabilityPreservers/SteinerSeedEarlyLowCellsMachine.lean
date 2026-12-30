import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerSeedWordValues
import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryBitWordLookupMachine

/-! Turn the prepared early seed words into low-first lookup cells. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Read a tagged binary digit or its inner row boundary. -/
def steinerSeedWordSymbol? : SteinerGraphSeedStartSymbol → Option (Option Bool)
  | .inr (.inr (.inr bit)) => some bit
  | _ => none

/-- Tag the delimited binary cells for use in a prepared seed packet. -/
def encodeSteinerSeedBinaryCells (words : List (List Bool)) : List SteinerGraphSeedStartSymbol :=
  (encodeSteinerUnaryBitCells words).map steinerGraphSeedWordSymbol

private def earlyLowDigit (bit : Bool) := steinerGraphSeedWordSymbol (some bit)
private def earlyLowBoundary := steinerGraphSeedWordSymbol none

private theorem earlyLowCells_cons (word : List Bool) (rest : List (List Bool)) :
    encodeSteinerSeedBinaryCells (word::rest) =
      word.map earlyLowDigit++earlyLowBoundary::encodeSteinerSeedBinaryCells rest := by
  simp only [encodeSteinerSeedBinaryCells,encodeSteinerUnaryBitCells,List.flatMap_cons,List.map_append,List.map_map,
    List.map_cons,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private theorem earlyLowCells_cons_length (word : List Bool) (rest : List (List Bool)) :
    (encodeSteinerSeedBinaryCells (word::rest)).length =
      word.length+1+(encodeSteinerSeedBinaryCells rest).length := by
  rw [earlyLowCells_cons]
  simp only [List.length_append,List.length_map,List.length_cons]
  omega

/-- The tagged high-first field is exactly the original packet prefix. -/
theorem encodeSteinerSeedBinaryCells_high {w : ℕ} (values : List (Fin (2^w))) :
    encodeSteinerSeedBinaryCells (values.map fun value => List.ofFn ((uniformBitsEquiv w).symm value)) =
      encodeSteinerGraphSeedEarlyWords values := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
    simp only [List.map_cons,earlyLowCells_cons,encodeSteinerGraphSeedEarlyWords,List.flatMap_cons,
      List.append_assoc,List.cons_append,List.nil_append] at ih ⊢
    rw [ih]
    rfl

/-- Reversal changes the order of digits within each cell and preserves the packet suffix. -/
def steinerSeedEarlyLowCellsAnswer (words : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol) :
    List SteinerGraphSeedStartSymbol :=
  encodeSteinerSeedBinaryCells (words.map List.reverse)++suffix

theorem encodeSteinerSeedBinaryCells_reverse_length (words : List (List Bool)) :
    (encodeSteinerSeedBinaryCells (words.map List.reverse)).length = (encodeSteinerSeedBinaryCells words).length := by
  induction words with
  | nil => rfl
  | cons word rest ih =>
    simp only [List.map_cons,earlyLowCells_cons_length,List.length_reverse,ih]

private inductive EarlyLowLabel where
  | read | row | restore
  deriving DecidableEq

private instance : Fintype EarlyLowLabel where
  elems := {.read,.row,.restore}
  complete label := by cases label <;> decide

private abbrev EarlyLowSymbol := SteinerGraphSeedStartSymbol
private abbrev EarlyLowRegister := Option EarlyLowSymbol
private abbrev EarlyLowCode := StackMachineTag.Program (Fin 3) EarlyLowSymbol EarlyLowLabel EarlyLowRegister

private def earlyLowNext (label : EarlyLowLabel) : EarlyLowCode :=
  load (fun _ => none) (goto fun _ => label)

private def earlyLowRow : StackPrefixMove (Fin 3) EarlyLowSymbol EarlyLowLabel EarlyLowRegister where
  source := 1
  destination := 2
  apart := by decide
  delimiter := none
  insert := [earlyLowBoundary]
  again := .row
  after := some .read
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def earlyLowRestore : StackPrefixMove (Fin 3) EarlyLowSymbol EarlyLowLabel EarlyLowRegister where
  source := 2
  destination := 0
  apart := by decide
  delimiter := none
  insert := []
  again := .restore
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def earlyLowProgram : EarlyLowLabel → EarlyLowCode
  | .read => pop 0 (fun _ seen => seen) <|
      branch (fun seen => (seen.bind steinerSeedWordSymbol?).isSome)
        (branch (fun seen => (seen.bind steinerSeedWordSymbol?).join.isSome)
          (push 1 (fun seen => seen.getD earlyLowBoundary) (earlyLowNext .read))
          (earlyLowNext .row))
        (branch Option.isSome (push 0 (fun seen => seen.getD earlyLowBoundary) (earlyLowNext .restore))
          (earlyLowNext .restore))
  | .row => earlyLowRow.code
  | .restore => earlyLowRestore.code

/-- Reverse the early cells in order and keep the remaining prepared fields on the live tape. -/
abbrev steinerSeedEarlyLowCellsMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := EarlyLowSymbol
  Λ := EarlyLowLabel
  σ := EarlyLowRegister
  main := .read
  initialState := none
  m := earlyLowProgram

private def earlyLowTapes (live row output : List EarlyLowSymbol) : Fin 3 → List EarlyLowSymbol :=
  ![live,row,output]

private def earlyLowCfg (label : Option EarlyLowLabel) (tapes : Fin 3 → List EarlyLowSymbol) :
    steinerSeedEarlyLowCellsMachine.Cfg :=
  ⟨label,none,tapes⟩

private abbrev EarlyLowRun (a b : steinerSeedEarlyLowCellsMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerSeedEarlyLowCellsMachine.step a (some b) clock

private def earlyLowOne {a b : steinerSeedEarlyLowCellsMachine.Cfg}
    (transition : steinerSeedEarlyLowCellsMachine.step a = some b) : EarlyLowRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩

private def earlyLowThen {a b c : steinerSeedEarlyLowCellsMachine.Cfg} {x y : ℕ}
    (first : EarlyLowRun a b x) (second : EarlyLowRun b c y) : EarlyLowRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def earlyLowReadOne (bit : Bool) (rest row output : List EarlyLowSymbol) :
    EarlyLowRun (earlyLowCfg (some .read) (earlyLowTapes (earlyLowDigit bit::rest) row output))
      (earlyLowCfg (some .read) (earlyLowTapes rest (earlyLowDigit bit::row) output)) 1 := by
  apply earlyLowOne
  change some (TM2.stepAux (earlyLowProgram .read) none _) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some EarlyLowLabel.read) none)
  funext port
  fin_cases port <;> rfl

private def earlyLowReadEnd (rest row output : List EarlyLowSymbol) :
    EarlyLowRun (earlyLowCfg (some .read) (earlyLowTapes (earlyLowBoundary::rest) row output))
      (earlyLowCfg (some .row) (earlyLowTapes rest row output)) 1 := by
  apply earlyLowOne
  change some (TM2.stepAux (earlyLowProgram .read) none _) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some EarlyLowLabel.row) none)
  funext port
  fin_cases port <;> rfl

private def earlyLowReadRow (word : List Bool) (tail row output : List EarlyLowSymbol) :
    EarlyLowRun (earlyLowCfg (some .read)
        (earlyLowTapes (word.map earlyLowDigit++earlyLowBoundary::tail) row output))
      (earlyLowCfg (some .row) (earlyLowTapes tail ((word.map earlyLowDigit).reverse++row) output))
      (word.length+1) := by
  induction word generalizing row with
  | nil => simpa only [List.map_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add] using
      earlyLowReadEnd tail row output
  | cons bit rest ih =>
    have first := earlyLowReadOne bit (rest.map earlyLowDigit++earlyLowBoundary::tail) row output
    have later := ih (earlyLowDigit bit::row)
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.length_cons,Nat.add_comm,Nat.add_assoc] using earlyLowThen first later

private def earlyLowOneRow (word : List Bool) (tail output : List EarlyLowSymbol) :
    EarlyLowRun (earlyLowCfg (some .read)
        (earlyLowTapes (word.map earlyLowDigit++earlyLowBoundary::tail) [] output))
      (earlyLowCfg (some .read) (earlyLowTapes tail []
        ((word.reverse.map earlyLowDigit++[earlyLowBoundary]).reverse++output))) (2*word.length+2) := by
  let bits := word.map earlyLowDigit
  let before := earlyLowTapes tail bits.reverse output
  let after := earlyLowTapes tail [] ((word.reverse.map earlyLowDigit++[earlyLowBoundary]).reverse++output)
  have read := earlyLowReadRow word tail [] output
  rw [List.append_nil] at read
  have move := earlyLowRow.runAll (host := earlyLowProgram) rfl bits.reverse before rfl rfl
  have shape : earlyLowRow.afterTapes bits.reverse [] before = after := by
    change Function.update (Function.update before (2 : Fin 3) ([earlyLowBoundary]++bits.reverse.reverse++before 2)) 1 [] = _
    have there : before 2 = output := rfl
    rw [there,List.reverse_reverse,List.append_assoc,List.singleton_append]
    unfold after
    simp only [List.reverse_append,List.reverse_singleton,List.map_reverse,List.reverse_reverse,List.singleton_append,bits]
    funext port
    fin_cases port <;> rfl
  rw [shape] at move
  have run := earlyLowThen read move
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change word.length+1+(bits.reverse.length+1) ≤ 2*word.length+2
  simp only [bits,List.length_reverse,List.length_map]
  omega

private def earlyLowRows (words : List (List Bool)) (tail output : List EarlyLowSymbol) :
    EarlyLowRun
      (earlyLowCfg (some .read) (earlyLowTapes (encodeSteinerSeedBinaryCells words++tail) [] output))
      (earlyLowCfg (some .read)
        (earlyLowTapes tail [] ((encodeSteinerSeedBinaryCells (words.map List.reverse)).reverse++output)))
      (2*(encodeSteinerSeedBinaryCells words).length) := by
  induction words generalizing output with
  | nil =>
    change EarlyLowRun (earlyLowCfg (some .read) (earlyLowTapes tail [] output))
      (earlyLowCfg (some .read) (earlyLowTapes tail [] output)) 0
    exact ⟨⟨0,rfl⟩,le_rfl⟩
  | cons word rest ih =>
    let restHigh := encodeSteinerSeedBinaryCells rest
    let restLow := encodeSteinerSeedBinaryCells (rest.map List.reverse)
    let next := (word.reverse.map earlyLowDigit++[earlyLowBoundary]).reverse++output
    have row := earlyLowOneRow word (restHigh++tail) output
    have more := ih next
    have run := earlyLowThen row more
    have shape : (encodeSteinerSeedBinaryCells (List.map List.reverse (word::rest))).reverse++output =
        restLow.reverse++next := by
      simp only [restLow,next,List.map_cons,earlyLowCells_cons,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.append_assoc,List.cons_append,List.nil_append]
    rw [shape,earlyLowCells_cons_length word rest,earlyLowCells_cons word rest]
    simp only [List.append_assoc,List.cons_append]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    omega

private def earlyLowStopRun (tail output : List EarlyLowSymbol) (stop : tail.head?.bind steinerSeedWordSymbol? = none) :
    EarlyLowRun (earlyLowCfg (some .read) (earlyLowTapes tail [] output))
      (earlyLowCfg (some .restore) (earlyLowTapes tail [] output)) 1 := by
  apply earlyLowOne
  cases tail with
  | nil =>
    change some (TM2.stepAux (earlyLowProgram .read) none _) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some EarlyLowLabel.restore) none)
    funext port
    fin_cases port <;> rfl
  | cons first rest =>
    have other : steinerSeedWordSymbol? first = none := stop
    change some (TM2.stepAux (earlyLowProgram .read) none _) = _
    simp only [earlyLowProgram,TM2.stepAux,show earlyLowTapes (first::rest) [] output 0 = first::rest from rfl,
      List.head?_cons,List.tail_cons,Option.bind_some,other,Option.isSome_none,Bool.cond_false,
      Option.isSome_some,Bool.cond_true,Option.getD_some,Function.update_self,Function.update_idem,
      earlyLowNext]
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some EarlyLowLabel.restore) none)
    funext port
    fin_cases port <;> rfl

/-- Convert every early word to low-first order with a linear clock. The suffix is exactly preserved. -/
def steinerSeedEarlyLowCellsMachine_run (words : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol)
    (stop : suffix.head?.bind steinerSeedWordSymbol? = none) :
    TM2OutputsInTime steinerSeedEarlyLowCellsMachine (encodeSteinerSeedBinaryCells words++suffix)
      (some (steinerSeedEarlyLowCellsAnswer words suffix)) (3*(encodeSteinerSeedBinaryCells words).length+2) := by
  let high := encodeSteinerSeedBinaryCells words
  let low := encodeSteinerSeedBinaryCells (words.map List.reverse)
  let answer := steinerSeedEarlyLowCellsAnswer words suffix
  let before := earlyLowTapes suffix [] low.reverse
  have rows := earlyLowRows words suffix []
  rw [List.append_nil] at rows
  have delimiter := earlyLowStopRun suffix low.reverse stop
  have restore := earlyLowRestore.runAll (host := earlyLowProgram) rfl low.reverse before rfl rfl
  have finish : earlyLowRestore.afterTapes low.reverse [] before = (haltList steinerSeedEarlyLowCellsMachine answer).stk := by
    change Function.update (Function.update before (0 : Fin 3) ([]++low.reverse.reverse++before 0)) 2 [] = _
    have live : before 0 = suffix := rfl
    rw [live,List.nil_append,List.reverse_reverse]
    funext port
    fin_cases port <;> rfl
  rw [finish,List.length_reverse] at restore
  have run := earlyLowThen (earlyLowThen rows delimiter) restore
  have initial : initList steinerSeedEarlyLowCellsMachine (high++suffix) =
      earlyLowCfg (some .read) (earlyLowTapes (high++suffix) [] []) := by
    apply congrArg (TM2.Cfg.mk (some EarlyLowLabel.read) none)
    funext port
    fin_cases port <;> rfl
  change EvalsToInTime _ (initList steinerSeedEarlyLowCellsMachine (high++suffix)) (some (haltList _ answer)) (3*high.length+2)
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 2*high.length+1+(low.length+1) ≤ 3*high.length+2
  have width : low.length = high.length := encodeSteinerSeedBinaryCells_reverse_length words
  omega

/-- The native rewrite of the successful packet keeps the early divider and all later data. -/
def steinerSeedEarlyLowCellsMachine_prepared {w n m : ℕ} (fields : SteinerSeedFieldLists w n m)
    (trailer : List SteinerGraphSeedStartSymbol) :
    let packet : List SteinerGraphSeedStartSymbol := (encodeSteinerPreparedSeedFields fields).map Sum.inr
    let early := encodeSteinerGraphSeedEarlyWords fields.1
    TM2OutputsInTime steinerSeedEarlyLowCellsMachine (packet++trailer)
      (some (encodeSteinerSeedBinaryCells (fields.1.map steinerSeedValueWord)++
        steinerGraphSeedEarlyDivider::(packet.drop (early.length+1)++trailer))) (3*early.length+2) := by
  let packet : List SteinerGraphSeedStartSymbol := (encodeSteinerPreparedSeedFields fields).map Sum.inr
  let early := encodeSteinerGraphSeedEarlyWords fields.1
  let words := fields.1.map fun value => List.ofFn ((uniformBitsEquiv w).symm value)
  let suffix := steinerGraphSeedEarlyDivider::(packet.drop (early.length+1)++trailer)
  have run := steinerSeedEarlyLowCellsMachine_run words suffix rfl
  have input : encodeSteinerSeedBinaryCells words = early := encodeSteinerSeedBinaryCells_high fields.1
  have output : steinerSeedEarlyLowCellsAnswer words suffix =
      encodeSteinerSeedBinaryCells (fields.1.map steinerSeedValueWord)++suffix := by
    simp only [steinerSeedEarlyLowCellsAnswer,words,List.map_map,Function.comp_def]
    rfl
  rw [input,output] at run
  change TM2OutputsInTime steinerSeedEarlyLowCellsMachine (packet++trailer)
    (some (encodeSteinerSeedBinaryCells (fields.1.map steinerSeedValueWord)++suffix)) (3*early.length+2)
  have frame : packet++trailer = early++suffix := by
    have split := encodeSteinerPreparedSeedFields_earlyPrefix fields
    dsimp only at split
    have shape := congrArg (fun prior : List SteinerGraphSeedStartSymbol => prior++trailer) split
    simpa only [packet,early,suffix,List.append_assoc,List.cons_append] using shape
  rw [frame]
  exact run

/-- The rewrite takes two transitions when there is no decoded packet. -/
def steinerSeedEarlyLowCellsMachine_exhausted (suffix : List SteinerGraphSeedStartSymbol)
    (stop : suffix.head?.bind steinerSeedWordSymbol? = none) :
    TM2OutputsInTime steinerSeedEarlyLowCellsMachine suffix (some suffix) 2 :=
  steinerSeedEarlyLowCellsMachine_run [] suffix stop

end OnlineReachabilityPreservers
