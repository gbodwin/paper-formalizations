import OnlineReachabilityPreservers.SteinerUnaryForestPriceTableMachine

/-! Construct the weighted price fields directly from an original graph and its dimensions. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ForestFieldsSymbol := SteinerForestPriceTableSymbol
private abbrev ForestFieldsEnum := steinerUnaryForestPairEnumerationMachine
private abbrev ForestFieldsWeights := steinerUnaryForestWeightsMachine
private abbrev ForestFieldsTable := steinerUnaryForestPriceTableMachine

private instance : Fintype ForestFieldsEnum.Λ := ForestFieldsEnum.ΛFin
private instance : Fintype ForestFieldsEnum.σ := ForestFieldsEnum.σFin
private instance : Fintype ForestFieldsWeights.Λ := ForestFieldsWeights.ΛFin
private instance : Fintype ForestFieldsWeights.σ := ForestFieldsWeights.σFin
private instance : Fintype ForestFieldsTable.Λ := ForestFieldsTable.ΛFin
private instance : Fintype ForestFieldsTable.σ := ForestFieldsTable.σFin

private def forestFieldsBoundary : ForestFieldsSymbol := .inl ()
private def forestFieldsCardEnd : ForestFieldsSymbol := steinerForestPriceTableInputSymbol (.inl ())
private def forestFieldsCard (height n : ℕ) : List ForestFieldsSymbol :=
  (encodeSteinerUnaryForestCardinality height n).map steinerForestPriceTableRankSymbol
private def forestFieldsGraph {n : ℕ} (graph : List (Fin n × Fin n)) : List ForestFieldsSymbol :=
  (encodeSteinerUnaryForestPriceGraphShared graph).map (fun symbol => steinerForestPriceTableInputSymbol (.inr symbol))

/-- One original graph word with its vertex count and fixed forest height. -/
def encodeSteinerUnaryForestPriceFields {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    List SteinerForestPriceTableSymbol :=
  (encodeSteinerUnaryForestPriceInput height graph).map steinerForestPriceTableInputSymbol

private theorem forestFieldsInputShape {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    encodeSteinerUnaryForestPriceFields height graph = forestFieldsCard height n++forestFieldsCardEnd::forestFieldsGraph graph := by
  simp only [encodeSteinerUnaryForestPriceFields,encodeSteinerUnaryForestPriceInput,List.map_append,List.map_cons,List.map_map]
  change forestFieldsCard height n++forestFieldsCardEnd::
    (((encodeSteinerUnaryForestPriceGraphShared graph).map (Sum.inr : SteinerForestArcPriceSymbol → SteinerForestPriceFramesSymbol)).map
      steinerForestPriceTableInputSymbol) = _
  rw [List.map_map]
  rfl

private inductive ForestFieldsLabel where
  | readCard | restoreMark | copyCard | keepCard | armEnum | enumerate (state : ForestFieldsEnum.Λ)
  | saveRows | weights (state : ForestFieldsWeights.Λ) | reverseValues | prependValues | prependKeys
  | table (state : ForestFieldsTable.Λ) | finish
  deriving Fintype

private abbrev ForestFieldsRegister := Option ForestFieldsSymbol × ForestFieldsEnum.σ × ForestFieldsWeights.σ × ForestFieldsTable.σ
private abbrev ForestFieldsTapes := Fin 38 → List ForestFieldsSymbol
private abbrev ForestFieldsCode := StackMachineTag.Program (Fin 38) ForestFieldsSymbol ForestFieldsLabel ForestFieldsRegister

private def forestFieldsRegister (symbol : Option ForestFieldsSymbol) : ForestFieldsRegister :=
  (symbol,ForestFieldsEnum.initialState,ForestFieldsWeights.initialState,ForestFieldsTable.initialState)
private def forestFieldsInitial : ForestFieldsRegister := forestFieldsRegister none
private def forestFieldsEnumSlots : Fin 11 ↪ Fin 38 := Fin.castLEEmb (by decide)
private def forestFieldsWeightSlots : Fin 35 ↪ Fin 38 := Fin.castLEEmb (by decide)
private def forestFieldsTableSlots : Fin 7 ↪ Fin 38 := Fin.castLEEmb (by decide)

private def forestFieldsReadRank : ForestFieldsSymbol → Option (Option Bool)
  | .inr (.inl (.inr symbol)) => (readSteinerUnaryForestRankSymbol symbol).bind Sum.getRight?
  | _ => none

private def forestFieldsReadWeight : ForestFieldsSymbol → Option SteinerForestPriceFramesSymbol
  | .inr (.inl symbol) => some symbol
  | _ => none

private def forestFieldsEnumTag :
    StackMachineTag (Option Bool) ForestFieldsSymbol ForestFieldsEnum.Λ ForestFieldsLabel ForestFieldsEnum.σ ForestFieldsRegister where
  writeSymbol := steinerForestPriceTableRankSymbol
  readSymbol := forestFieldsReadRank
  writeLabel := .enumerate
  writeRegister state := (none,state,ForestFieldsWeights.initialState,ForestFieldsTable.initialState)
  readRegister state := state.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def forestFieldsWeightTag :
    StackMachineTag SteinerForestPriceFramesSymbol ForestFieldsSymbol ForestFieldsWeights.Λ ForestFieldsLabel
      ForestFieldsWeights.σ ForestFieldsRegister where
  writeSymbol := steinerForestPriceTableInputSymbol
  readSymbol := forestFieldsReadWeight
  writeLabel := .weights
  writeRegister state := (none,ForestFieldsEnum.initialState,state,ForestFieldsTable.initialState)
  readRegister state := state.2.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def forestFieldsTableTag :
    StackMachineTag ForestFieldsSymbol ForestFieldsSymbol ForestFieldsTable.Λ ForestFieldsLabel
      ForestFieldsTable.σ ForestFieldsRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .table
  writeRegister state := (none,ForestFieldsEnum.initialState,ForestFieldsWeights.initialState,state)
  readRegister state := state.2.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def forestFieldsMove (source destination : Fin 38) (apart : source ≠ destination)
    (delimiter : Option ForestFieldsSymbol) (insert : List ForestFieldsSymbol)
    (again : ForestFieldsLabel) (after : ForestFieldsLabel) :
    StackPrefixMove (Fin 38) ForestFieldsSymbol ForestFieldsLabel ForestFieldsRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := some after
  initial := forestFieldsInitial
  record := forestFieldsRegister
  read := Prod.fst
  read_record _ := rfl

private def forestFieldsReadCard := forestFieldsMove 11 37 (by decide) (some forestFieldsCardEnd) [] .readCard .restoreMark
private def forestFieldsArmEnum := forestFieldsMove 37 8 (by decide) none [] .armEnum (.enumerate ForestFieldsEnum.main)
private def forestFieldsSaveRows := forestFieldsMove 4 36 (by decide) none [] .saveRows (.weights ForestFieldsWeights.main)
private def forestFieldsReverseValues := forestFieldsMove 34 37 (by decide) none [] .reverseValues .prependValues
private def forestFieldsPrependValues := forestFieldsMove 37 0 (by decide) none [forestFieldsBoundary] .prependValues .prependKeys
private def forestFieldsPrependKeys := forestFieldsMove 36 0 (by decide) none [] .prependKeys (.table ForestFieldsTable.main)

private def forestFieldsCopyCard : StackWordCopy (Fin 38) ForestFieldsSymbol ForestFieldsLabel ForestFieldsRegister where
  source := 37
  scratch := 35
  destination := 11
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyCard
  restore := .keepCard
  after := some .armEnum
  initial := forestFieldsInitial
  record := forestFieldsRegister
  read := Prod.fst
  read_record _ := rfl

private def forestFieldsProgram : ForestFieldsLabel → ForestFieldsCode
  | .readCard => forestFieldsReadCard.code
  | .restoreMark => push 11 (fun _ => forestFieldsCardEnd) <|
    load (fun _ => forestFieldsInitial) (goto fun _ => .copyCard)
  | .copyCard => forestFieldsCopyCard.scanCode
  | .keepCard => forestFieldsCopyCard.restorePart.code
  | .armEnum => forestFieldsArmEnum.code
  | .enumerate state => StackIndexEmbedding.statement forestFieldsEnumSlots
    (forestFieldsEnumTag.returningStatement .saveRows (ForestFieldsEnum.m state))
  | .saveRows => forestFieldsSaveRows.code
  | .weights state => StackIndexEmbedding.statement forestFieldsWeightSlots
    (forestFieldsWeightTag.returningStatement .reverseValues (ForestFieldsWeights.m state))
  | .reverseValues => forestFieldsReverseValues.code
  | .prependValues => forestFieldsPrependValues.code
  | .prependKeys => forestFieldsPrependKeys.code
  | .table state => StackIndexEmbedding.statement forestFieldsTableSlots
    (forestFieldsTableTag.returningStatement .finish (ForestFieldsTable.m state))
  | .finish => load (fun _ => forestFieldsInitial) halt

/-- Enumerate the keys, compute the copied weights, and prepare the complete fixed price fields. -/
abbrev steinerUnaryForestPriceFieldsMachine : FinTM2 where
  K := Fin 38
  k₀ := 11
  k₁ := 6
  Γ _ := ForestFieldsSymbol
  Λ := ForestFieldsLabel
  σ := ForestFieldsRegister
  m := forestFieldsProgram
  main := .readCard
  initialState := forestFieldsInitial

private structure ForestFieldsWords where
  raw : List ForestFieldsSymbol := []
  card : List ForestFieldsSymbol := []
  rows : List ForestFieldsSymbol := []
  archive : List ForestFieldsSymbol := []
  passage : List ForestFieldsSymbol := []
  values : List ForestFieldsSymbol := []
  table : List ForestFieldsSymbol := []
  output : List ForestFieldsSymbol := []

private def forestFieldsTapes (words : ForestFieldsWords) (slot : Fin 38) : List ForestFieldsSymbol :=
  match slot.val with
  | 11 => words.raw
  | 8 => words.card
  | 4 => words.rows
  | 36 => words.archive
  | 37 => words.passage
  | 34 => words.values
  | 0 => words.table
  | 6 => words.output
  | _ => []

private def forestFieldsCfg (state : Option ForestFieldsLabel) (words : ForestFieldsWords) : steinerUnaryForestPriceFieldsMachine.Cfg :=
  ⟨state,forestFieldsInitial,forestFieldsTapes words⟩

private abbrev ForestFieldsRun (a b : steinerUnaryForestPriceFieldsMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestPriceFieldsMachine.step a (some b) clock

private def forestFieldsOne {a b : steinerUnaryForestPriceFieldsMachine.Cfg}
    (step : steinerUnaryForestPriceFieldsMachine.step a = some b) : ForestFieldsRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def forestFieldsThen {a b c : steinerUnaryForestPriceFieldsMachine.Cfg} {x y : ℕ}
    (first : ForestFieldsRun a b x) (next : ForestFieldsRun b c y) : ForestFieldsRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private theorem forestFieldsInit (word : List ForestFieldsSymbol) :
    initList steinerUnaryForestPriceFieldsMachine word = forestFieldsCfg (some .readCard) {raw := word} := by
  apply congrArg (fun stk : ForestFieldsTapes => (⟨some .readCard,forestFieldsInitial,stk⟩ : steinerUnaryForestPriceFieldsMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem forestFieldsHalt (word : List ForestFieldsSymbol) :
    haltList steinerUnaryForestPriceFieldsMachine word = forestFieldsCfg none {output := word} := by
  apply congrArg (fun stk : ForestFieldsTapes => (⟨none,forestFieldsInitial,stk⟩ : steinerUnaryForestPriceFieldsMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private def forestFieldsPrepareCard (height n : ℕ) (graph : List ForestFieldsSymbol) :
    let card := forestFieldsCard height n
    let raw := card++forestFieldsCardEnd::graph
    ForestFieldsRun (forestFieldsCfg (some .readCard) {raw := raw})
      (forestFieldsCfg (some (.enumerate ForestFieldsEnum.main)) {raw := raw,card := card})
      (4*card.length+5) := by
  let card := forestFieldsCard height n
  let raw := card++forestFieldsCardEnd::graph
  let first : ForestFieldsWords := {raw := raw}
  let read : ForestFieldsWords := {raw := graph,passage := card.reverse}
  let marked : ForestFieldsWords := {read with raw := forestFieldsCardEnd::graph}
  let restored : ForestFieldsWords := {read with raw := raw}
  let armed : ForestFieldsWords := {raw := raw,card := card}
  have allowed (symbol : ForestFieldsSymbol) (present : symbol ∈ card) : forestFieldsReadCard.accept (some symbol) = true := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
    rfl
  have peel := forestFieldsReadCard.run (host := forestFieldsProgram) rfl card (forestFieldsCardEnd::graph)
    (forestFieldsTapes first) rfl allowed rfl
  have peelTapes : forestFieldsReadCard.afterTapes card (forestFieldsCardEnd::graph) (forestFieldsTapes first) =
      forestFieldsTapes read := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,forestFieldsReadCard,forestFieldsMove,forestFieldsTapes,first,read]
  rw [peelTapes] at peel
  have mark : ForestFieldsRun (forestFieldsCfg (some .restoreMark) read) (forestFieldsCfg (some .copyCard) marked) 1 := by
    apply forestFieldsOne
    change some (⟨some .copyCard,forestFieldsInitial,
      Function.update (forestFieldsTapes read) 11 (forestFieldsCardEnd::graph)⟩ : steinerUnaryForestPriceFieldsMachine.Cfg) =
        some ⟨some .copyCard,forestFieldsInitial,forestFieldsTapes marked⟩
    apply congrArg (fun stk : ForestFieldsTapes =>
      some (⟨some .copyCard,forestFieldsInitial,stk⟩ : steinerUnaryForestPriceFieldsMachine.Cfg))
    funext slot
    fin_cases slot <;> rfl
  have clone := forestFieldsCopyCard.run (host := forestFieldsProgram) rfl rfl card.reverse (forestFieldsTapes marked) rfl rfl
  have cloneTapes : Function.update (forestFieldsTapes marked) 11 (card.reverse.reverse++forestFieldsCardEnd::graph) =
      forestFieldsTapes restored := by
    rw [List.reverse_reverse]
    funext slot
    fin_cases slot <;> rfl
  change ForestFieldsRun (forestFieldsCfg (some .copyCard) marked)
    ⟨some .armEnum,forestFieldsInitial,Function.update (forestFieldsTapes marked) 11
      (card.reverse.reverse++forestFieldsCardEnd::graph)⟩ (2*card.reverse.length+2) at clone
  rw [cloneTapes,List.length_reverse] at clone
  have arm := forestFieldsArmEnum.runAll (host := forestFieldsProgram) rfl card.reverse (forestFieldsTapes restored) rfl rfl
  have armTapes : forestFieldsArmEnum.afterTapes card.reverse [] (forestFieldsTapes restored) = forestFieldsTapes armed := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,forestFieldsArmEnum,forestFieldsMove,forestFieldsTapes,restored,armed,read]
  rw [armTapes,List.length_reverse] at arm
  have all := forestFieldsThen (forestFieldsThen (forestFieldsThen peel mark) clone) arm
  change ForestFieldsRun (forestFieldsCfg (some .readCard) first)
    (forestFieldsCfg (some (.enumerate ForestFieldsEnum.main)) armed) (card.length+1+1+(2*card.length+2)+(card.length+1)) at all
  simpa only [first,armed,show card.length+1+1+(2*card.length+2)+(card.length+1) = 4*card.length+5 by omega] using all

private noncomputable def forestFieldsEnumerate (height n : ℕ) (raw : List ForestFieldsSymbol) :
    let card := encodeSteinerUnaryForestCardinality height n
    let answer := steinerUnaryForestPairEnumerationAnswer height n
    ForestFieldsRun (forestFieldsCfg (some (.enumerate ForestFieldsEnum.main))
        {raw := raw,card := card.map steinerForestPriceTableRankSymbol})
      (forestFieldsCfg (some .saveRows) {raw := raw,rows := answer.map steinerForestPriceTableRankSymbol})
      (steinerUnaryForestPairEnumerationTime height card.length) := by
  let card := encodeSteinerUnaryForestCardinality height n
  let answer := steinerUnaryForestPairEnumerationAnswer height n
  let passive := forestFieldsTapes {raw := raw}
  have vacant (slot : Fin 11) : passive (forestFieldsEnumSlots slot) = [] := by fin_cases slot <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton forestFieldsEnumSlots forestFieldsEnumTag .saveRows passive
    vacant (initList ForestFieldsEnum card) 8 card (.enumerate ForestFieldsEnum.main) forestFieldsInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton forestFieldsEnumSlots forestFieldsEnumTag .saveRows passive
    vacant (haltList ForestFieldsEnum answer) 4 answer .saveRows forestFieldsInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run forestFieldsEnumSlots forestFieldsEnumTag .saveRows passive
    (base := ForestFieldsEnum.m) (host := forestFieldsProgram) (fun _ => rfl)
    (steinerUnaryForestPairEnumerationMachine_run height n)
  rw [first,last] at run
  have firstTapes : Function.update passive 8 (card.map steinerForestPriceTableRankSymbol) =
      forestFieldsTapes {raw := raw,card := card.map steinerForestPriceTableRankSymbol} := by
    funext slot
    fin_cases slot <;> rfl
  have lastTapes : Function.update passive 4 (answer.map steinerForestPriceTableRankSymbol) =
      forestFieldsTapes {raw := raw,rows := answer.map steinerForestPriceTableRankSymbol} := by
    funext slot
    fin_cases slot <;> rfl
  change ForestFieldsRun
    ⟨some (.enumerate ForestFieldsEnum.main),forestFieldsInitial,Function.update passive 8 (card.map steinerForestPriceTableRankSymbol)⟩
    ⟨some .saveRows,forestFieldsInitial,Function.update passive 4 (answer.map steinerForestPriceTableRankSymbol)⟩ _ at run
  rw [firstTapes,lastTapes] at run
  exact run

private def forestFieldsArchive (raw keys : List ForestFieldsSymbol) :
    ForestFieldsRun (forestFieldsCfg (some .saveRows) {raw := raw,rows := keys})
      (forestFieldsCfg (some (.weights ForestFieldsWeights.main)) {raw := raw,archive := keys.reverse}) (keys.length+1) := by
  let first : ForestFieldsWords := {raw := raw,rows := keys}
  have transfer := forestFieldsSaveRows.runAll (host := forestFieldsProgram) rfl keys (forestFieldsTapes first) rfl rfl
  have tapes : forestFieldsSaveRows.afterTapes keys [] (forestFieldsTapes first) =
      forestFieldsTapes {raw := raw,archive := keys.reverse} := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,forestFieldsSaveRows,forestFieldsMove,forestFieldsTapes,first]
  rw [tapes] at transfer
  exact transfer

private noncomputable def forestFieldsEvaluate {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) (saved : List ForestFieldsSymbol) :
    let raw := encodeSteinerUnaryForestPriceInput height graph
    let values := steinerUnaryForestPriceRowsAnswer (steinerUnaryForestPriceRowsForGraph height graph)
    ForestFieldsRun (forestFieldsCfg (some (.weights ForestFieldsWeights.main))
        {raw := raw.map steinerForestPriceTableInputSymbol,archive := saved})
      (forestFieldsCfg (some .reverseValues) {values := values.map steinerForestPriceTableInputSymbol,archive := saved})
      (steinerUnaryForestWeightsTime height raw.length) := by
  let raw := encodeSteinerUnaryForestPriceInput height graph
  let values := steinerUnaryForestPriceRowsAnswer (steinerUnaryForestPriceRowsForGraph height graph)
  let passive := forestFieldsTapes {archive := saved}
  have vacant (slot : Fin 35) : passive (forestFieldsWeightSlots slot) = [] := by fin_cases slot <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton forestFieldsWeightSlots forestFieldsWeightTag .reverseValues
    passive vacant (initList ForestFieldsWeights raw) 11 raw (.weights ForestFieldsWeights.main) forestFieldsInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton forestFieldsWeightSlots forestFieldsWeightTag .reverseValues
    passive vacant (haltList ForestFieldsWeights values) 34 values .reverseValues forestFieldsInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run forestFieldsWeightSlots forestFieldsWeightTag .reverseValues passive
    (base := ForestFieldsWeights.m) (host := forestFieldsProgram) (fun _ => rfl) (steinerUnaryForestWeightsMachine_run height graph)
  rw [first,last] at run
  have firstTapes : Function.update passive 11 (raw.map steinerForestPriceTableInputSymbol) =
      forestFieldsTapes {raw := raw.map steinerForestPriceTableInputSymbol,archive := saved} := by
    funext slot
    fin_cases slot <;> rfl
  have lastTapes : Function.update passive 34 (values.map steinerForestPriceTableInputSymbol) =
      forestFieldsTapes {values := values.map steinerForestPriceTableInputSymbol,archive := saved} := by
    funext slot
    fin_cases slot <;> rfl
  change ForestFieldsRun
    ⟨some (.weights ForestFieldsWeights.main),forestFieldsInitial,Function.update passive 11 (raw.map steinerForestPriceTableInputSymbol)⟩
    ⟨some .reverseValues,forestFieldsInitial,Function.update passive 34 (values.map steinerForestPriceTableInputSymbol)⟩ _ at run
  rw [firstTapes,lastTapes] at run
  exact run

private def forestFieldsPack (keys values : List ForestFieldsSymbol) :
    ForestFieldsRun (forestFieldsCfg (some .reverseValues) {values := values,archive := keys.reverse})
      (forestFieldsCfg (some (.table ForestFieldsTable.main)) {table := keys++forestFieldsBoundary::values})
      (2*values.length+keys.length+3) := by
  let first : ForestFieldsWords := {values := values,archive := keys.reverse}
  let second : ForestFieldsWords := {passage := values.reverse,archive := keys.reverse}
  let third : ForestFieldsWords := {table := forestFieldsBoundary::values,archive := keys.reverse}
  let last : ForestFieldsWords := {table := keys++forestFieldsBoundary::values}
  have reverseValues := forestFieldsReverseValues.runAll (host := forestFieldsProgram) rfl values (forestFieldsTapes first) rfl rfl
  have reversed : forestFieldsReverseValues.afterTapes values [] (forestFieldsTapes first) = forestFieldsTapes second := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,forestFieldsReverseValues,forestFieldsMove,forestFieldsTapes,first,second]
  rw [reversed] at reverseValues
  have attachValues := forestFieldsPrependValues.runAll (host := forestFieldsProgram) rfl values.reverse
    (forestFieldsTapes second) rfl rfl
  have attachedValues : forestFieldsPrependValues.afterTapes values.reverse [] (forestFieldsTapes second) =
      forestFieldsTapes third := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,forestFieldsPrependValues,forestFieldsMove,forestFieldsTapes,second,third]
  rw [attachedValues,List.length_reverse] at attachValues
  have attachKeys := forestFieldsPrependKeys.runAll (host := forestFieldsProgram) rfl keys.reverse (forestFieldsTapes third) rfl rfl
  have attachedKeys : forestFieldsPrependKeys.afterTapes keys.reverse [] (forestFieldsTapes third) = forestFieldsTapes last := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,forestFieldsPrependKeys,forestFieldsMove,forestFieldsTapes,third,last]
  rw [attachedKeys,List.length_reverse] at attachKeys
  have run := forestFieldsThen (forestFieldsThen reverseValues attachValues) attachKeys
  change ForestFieldsRun (forestFieldsCfg (some .reverseValues) first) (forestFieldsCfg (some (.table ForestFieldsTable.main)) last)
    (values.length+1+(values.length+1)+(keys.length+1)) at run
  simpa only [first,last,show values.length+1+(values.length+1)+(keys.length+1) = 2*values.length+keys.length+3 by omega]
    using run

/-- Encode the native weighted startup fields and the intrinsic free column for the typed forest. -/
noncomputable def steinerUnaryForestPriceFieldsAnswer {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    List SteinerForestPriceTableSymbol :=
  let prepared := steinerUnaryWeightedForestInput graph.toFinset height []
  let zeros := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights graph.toFinset height)
  encodeSteinerUnaryForestWeightedFields prepared.prices prepared.paid zeros

private noncomputable def forestFieldsAssemble {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestPriceTable (steinerUnaryForestPriceTableGraphRows graph.toFinset height)
    ForestFieldsRun (forestFieldsCfg (some (.table ForestFieldsTable.main)) {table := raw})
      (forestFieldsCfg (some .finish) {output := steinerUnaryForestPriceFieldsAnswer height graph})
      (steinerUnaryForestPriceTableTime raw.length) := by
  let raw := encodeSteinerUnaryForestPriceTable (steinerUnaryForestPriceTableGraphRows graph.toFinset height)
  let answer := steinerUnaryForestPriceFieldsAnswer height graph
  let passive := forestFieldsTapes {}
  have vacant (slot : Fin 7) : passive (forestFieldsTableSlots slot) = [] := by fin_cases slot <;> rfl
  have first := StackIndexEmbedding.mountedReturn_singleton forestFieldsTableSlots forestFieldsTableTag .finish passive
    vacant rfl (initList ForestFieldsTable raw) 0 raw (.table ForestFieldsTable.main) forestFieldsInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton forestFieldsTableSlots forestFieldsTableTag .finish passive
    vacant rfl (haltList ForestFieldsTable answer) 6 answer .finish forestFieldsInitial rfl rfl (fun _ => rfl)
  have phase : TM2OutputsInTime ForestFieldsTable raw (some answer) (steinerUnaryForestPriceTableTime raw.length) :=
    steinerUnaryForestPriceTableMachine_run_graph graph.toFinset height []
  have run := StackIndexEmbedding.mountedReturn_run forestFieldsTableSlots forestFieldsTableTag .finish passive
    (base := ForestFieldsTable.m) (host := forestFieldsProgram) (fun _ => rfl) phase
  rw [first,last] at run
  have firstTapes : Function.update passive 0 raw = forestFieldsTapes {table := raw} := by
    funext slot
    fin_cases slot <;> rfl
  have lastTapes : Function.update passive 6 answer = forestFieldsTapes {output := answer} := by
    funext slot
    fin_cases slot <;> rfl
  change ForestFieldsRun ⟨some (.table ForestFieldsTable.main),forestFieldsInitial,Function.update passive 0 raw⟩
    ⟨some .finish,forestFieldsInitial,Function.update passive 6 answer⟩ _ at run
  rw [firstTapes,lastTapes] at run
  exact run

private def forestFieldsFinish (output : List ForestFieldsSymbol) :
    ForestFieldsRun (forestFieldsCfg (some .finish) {output := output}) (forestFieldsCfg none {output := output}) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private theorem forestFieldsEnumTime_mono (height : ℕ) : Monotone (steinerUnaryForestPairEnumerationTime height) := by
  intro a b fits
  unfold steinerUnaryForestPairEnumerationTime steinerUnaryForestCardinalityTime steinerUnaryHistoryCountTime
  dsimp only
  gcongr

private theorem forestFieldsKeys_length_le {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryForestPriceFields height graph).length
    (steinerUnaryForestPairEnumerationAnswer height n).length ≤ steinerUnaryForestPriceInputSizeBound height X := by
  simp only [encodeSteinerUnaryForestPriceFields,List.length_map]
  refine Nat.le_trans ?_ (steinerUnaryForestPriceInputAnswer_length_le height graph)
  rw [encodeSteinerUnaryForestPriceFramesForGraph_eq]
  simp only [List.length_append,List.length_cons,List.length_map]
  omega

private theorem forestFieldsPairStream_length_le {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryForestPriceFields height graph).length
    let B := steinerUnaryForestPriceInputSizeBound height X
    (encodeSteinerUnaryForestPriceTable (steinerUnaryForestPriceTableGraphRows graph.toFinset height)).length ≤ B+(B^2+B)+1 := by
  have keys := forestFieldsKeys_length_le height graph
  have weights := steinerUnaryForestWeightsAnswer_length_le height graph
  have sameLength : (encodeSteinerUnaryForestPriceFields height graph).length =
      (encodeSteinerUnaryForestPriceInput height graph).length := List.length_map ..
  rw [← sameLength] at weights
  rw [encodeSteinerUnaryForestPriceTableGraphRows_eq]
  simp only [List.length_append,List.length_cons,List.length_map] at *
  omega

/-- The complete weighted startup fields and free flags have polynomial length at fixed height. -/
theorem steinerUnaryForestPriceFieldsAnswer_length_le {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryForestPriceFields height graph).length
    let B := steinerUnaryForestPriceInputSizeBound height X
    (steinerUnaryForestPriceFieldsAnswer height graph).length ≤ 3*(B+(B^2+B)+1) := by
  have size := steinerUnaryForestPriceTableAnswer_length_le (steinerUnaryForestPriceTableGraphRows graph.toFinset height)
  change (steinerUnaryForestPriceTableAnswer _).length ≤ _ at size
  unfold steinerUnaryForestPriceTableGraphRows at size
  rw [steinerUnaryForestPriceTableAnswer_indexed,steinerForestOrderedCopiedWeights_prices _ _ [],
    steinerForestOrderedCopiedWeights_paid _ _ []] at size
  exact size.trans (Nat.mul_le_mul_left 3 (forestFieldsPairStream_length_le height graph))

/-- The price generation and ordered table preparation clocks compose at their proved sizes. -/
def steinerUnaryForestPriceFieldsTime (height X : ℕ) : ℕ :=
  let B := steinerUnaryForestPriceInputSizeBound height X
  steinerUnaryForestPriceInputTime height X+steinerUnaryForestWeightsTime height X+7*(B+(B^2+B))+11

/-- No precomputed weighted data is needed for the original graph's fixed startup fields. -/
noncomputable def steinerUnaryForestPriceFieldsMachine_run {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestPriceFields height graph
    TM2OutputsInTime steinerUnaryForestPriceFieldsMachine raw (some (steinerUnaryForestPriceFieldsAnswer height graph))
      (steinerUnaryForestPriceFieldsTime height raw.length) := by
  let raw := encodeSteinerUnaryForestPriceFields height graph
  let card := forestFieldsCard height n
  let graphWord := forestFieldsGraph graph
  let keys := (steinerUnaryForestPairEnumerationAnswer height n).map steinerForestPriceTableRankSymbol
  let values := (steinerUnaryForestPriceRowsAnswer (steinerUnaryForestPriceRowsForGraph height graph)).map
    steinerForestPriceTableInputSymbol
  let output := steinerUnaryForestPriceFieldsAnswer height graph
  let table := encodeSteinerUnaryForestPriceTable (steinerUnaryForestPriceTableGraphRows graph.toFinset height)
  let X := raw.length
  let B := steinerUnaryForestPriceInputSizeBound height X
  have rawShape : raw = card++forestFieldsCardEnd::graphWord := forestFieldsInputShape height graph
  have tableShape : table = keys++forestFieldsBoundary::values := encodeSteinerUnaryForestPriceTableGraphRows_eq height graph
  have prepare := forestFieldsPrepareCard height n graphWord
  change ForestFieldsRun (forestFieldsCfg (some .readCard) {raw := card++forestFieldsCardEnd::graphWord})
    (forestFieldsCfg (some (.enumerate ForestFieldsEnum.main)) {raw := card++forestFieldsCardEnd::graphWord,card := card})
    (4*card.length+5) at prepare
  rw [← rawShape] at prepare
  have enumerate := forestFieldsEnumerate height n raw
  have archive := forestFieldsArchive raw keys
  have weight := forestFieldsEvaluate height graph keys.reverse
  have pack := forestFieldsPack keys values
  rw [← tableShape] at pack
  have assemble := forestFieldsAssemble height graph
  have finish := forestFieldsFinish output
  have run := forestFieldsThen (forestFieldsThen (forestFieldsThen (forestFieldsThen (forestFieldsThen
    (forestFieldsThen prepare enumerate) archive) weight) pack) assemble) finish
  change ForestFieldsRun (initList _ raw) (haltList _ output) _
  rw [forestFieldsInit,forestFieldsHalt]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have cardSize : card.length ≤ X := by rw [show X = raw.length from rfl,rawShape,List.length_append]; omega
  have cardLength : card.length = (encodeSteinerUnaryForestCardinality height n).length := List.length_map ..
  have count := forestFieldsEnumTime_mono height cardSize
  have k : keys.length ≤ B := by
    simpa only [keys,List.length_map] using forestFieldsKeys_length_le height graph
  have v : values.length ≤ B^2+B := by
    simpa only [values,List.length_map,B,X,raw,encodeSteinerUnaryForestPriceFields] using
      steinerUnaryForestWeightsAnswer_length_le height graph
  have tableLength : table.length = keys.length+values.length+1 := by
    rw [tableShape,List.length_append,List.length_cons]
    omega
  change 4*card.length+5+steinerUnaryForestPairEnumerationTime height (encodeSteinerUnaryForestCardinality height n).length+
    (keys.length+1)+steinerUnaryForestWeightsTime height (encodeSteinerUnaryForestPriceInput height graph).length+
    (2*values.length+keys.length+3)+steinerUnaryForestPriceTableTime table.length+1 ≤ steinerUnaryForestPriceFieldsTime height X
  rw [← cardLength,show (encodeSteinerUnaryForestPriceInput height graph).length = X from (List.length_map ..).symm,tableLength]
  change _ ≤ steinerUnaryForestPriceInputTime height X+steinerUnaryForestWeightsTime height X+7*(B+(B^2+B))+11
  unfold steinerUnaryForestPriceInputTime steinerUnaryForestPriceTableTime
  omega

private theorem forestFieldsWeightTime_eval (height X : ℕ) :
    (steinerUnaryForestWeightsMachine_polytime height).time.eval X = steinerUnaryForestWeightsTime height X := by
  simp only [steinerUnaryForestWeightsMachine_polytime,steinerUnaryForestPriceFramesMachine_polytime,
    steinerUnaryForestPriceRowsMachine_polytime,steinerUnaryForestRankPriceMachine_polytime,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,
    steinerUnaryForestPriceInputTime_eval,steinerUnaryForestRankPairTime_eval,steinerUnaryForestDecodedPriceTime_eval,
    steinerUnaryForestWeightsTime,steinerUnaryForestPriceInputSizeBound,steinerUnaryForestPriceFramesTime,
    steinerUnaryForestPriceRowsTime,steinerUnaryForestRankPriceTime]

/-- The native construction of the fixed weighted fields has a uniform polynomial at each height. -/
noncomputable def steinerUnaryForestPriceFieldsMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime
      (fun graph : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryForestPriceFields height graph.2)
      id (fun graph => steinerUnaryForestPriceFieldsAnswer height graph.2) where
  tm := steinerUnaryForestPriceFieldsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let N := Polynomial.C 6*X*(X+Polynomial.C 1)^height
    let B := Polynomial.C 3*X+Polynomial.C 11+N^3+N^2
    (steinerUnaryForestPriceInputMachine_polytime height).time+
      (steinerUnaryForestWeightsMachine_polytime height).time+Polynomial.C 7*(B+(B^2+B))+Polynomial.C 11
  outputsFun graph := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryForestPriceInputTime_eval,forestFieldsWeightTime_eval,
      steinerUnaryForestPriceFieldsTime,steinerUnaryForestPriceInputSizeBound] using
      steinerUnaryForestPriceFieldsMachine_run height graph.2

/-- The fixed fields agree with the weighted instance for every demand list over the same graph. -/
theorem steinerUnaryForestPriceFieldsAnswer_requests {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (requests : List (Fin n × Fin n)) :
    let prepared := steinerUnaryWeightedForestInput graph.toFinset height requests
    let zeros := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights graph.toFinset height)
    steinerUnaryForestPriceFieldsAnswer height graph =
      encodeSteinerUnaryForestWeightedFields prepared.prices prepared.paid zeros := rfl

end OnlineReachabilityPreservers
