import OnlineReachabilityPreservers.SccListWork
import OnlineReachabilityPreservers.SteinerUnarySccLabelRowMachine

/-! Build the canonical SCC label table from one original graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccTableSymbol := SteinerGraphSeedStartSymbol
private abbrev SccTableWord := List SccTableSymbol
private abbrev SccTableDimension := steinerUnaryLateGraphDimensionMachine
private abbrev SccTableOrdinals := steinerUnaryRoundingOrdinalMachine
private abbrev SccTableRow := steinerUnarySccLabelRowMachine
private def sccTableDivider : SccTableSymbol := steinerGraphSeedEarlyDivider
private def sccTableEnd : SccTableSymbol := steinerGraphSeedWordSymbol none
private def sccTableTally : SccTableSymbol := steinerGraphSeedWordSymbol (some true)
private def sccTableKey (rank : ℕ) : SccTableWord := List.replicate rank sccTableTally ++ [sccTableEnd]

/-- The original graph and its boundary are followed by an opaque suffix. -/
def encodeSteinerUnarySccLabelTable {n : ℕ} (graph : List (Fin n × Fin n)) (suffix : SccTableWord) : SccTableWord :=
  encodeSteinerUnaryLateGraphDimension graph suffix

/-- The original graph's canonical labels in vertex order, using the native row code. -/
def steinerUnarySccLabelTableAnswer {n : ℕ} (graph : List (Fin n × Fin n)) : SccTableWord :=
  encodeSteinerUnaryCutRowStream ((List.finRange n).map (fun v => (v,componentLabel graph.toFinset v)))

/-- The native table has the exact rows consumed by the list-backed SCC lift. -/
theorem steinerUnarySccLabelTableAnswer_source {n : ℕ} (graph : List (Fin n × Fin n)) :
    steinerUnarySccLabelTableAnswer graph =
      encodeSteinerUnaryCutRowStream (componentLabelTableWithWordWork graph (List.finRange n)).1 := by
  rw [(componentLabelTableWithWordWork_spec graph (List.finRange n) (List.nodup_finRange n) (by simp)).1]
  rfl

private def sccTableSchedule {n : ℕ} (vertices : List (Fin n)) : SccTableWord :=
  encodeSteinerUnaryVertexRanks (vertices.map Fin.val)

private theorem sccTableSchedule_cons {n : ℕ} (v : Fin n) (vertices : List (Fin n)) :
    sccTableSchedule (v::vertices) = sccTableKey v.val ++ sccTableSchedule vertices := rfl

private theorem sccTableOrdinalWord (n : ℕ) :
    (steinerUnaryRoundingOrdinals n).map steinerGraphSeedWordSymbol = sccTableSchedule (List.finRange n) := by
  have ranks : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro index inside _
      simp [List.getElem_range]
  rw [sccTableSchedule,ranks]
  unfold steinerUnaryRoundingOrdinals encodeSteinerUnaryVertexRanks
  rw [List.map_flatMap]
  congr 1
  funext rank
  simp only [encodeSteinerUnaryRoundingOrdinal,List.map_append,List.map_replicate,List.map_singleton]
  rfl

private instance : DecidableEq SccTableSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccTableSymbol := SccTableRow.Γk₀Fin
private instance : Fintype SccTableDimension.Λ := SccTableDimension.ΛFin
private instance : Fintype SccTableDimension.σ := SccTableDimension.σFin
private instance : Fintype SccTableOrdinals.Λ := SccTableOrdinals.ΛFin
private instance : Fintype SccTableOrdinals.σ := SccTableOrdinals.σFin
private instance : Fintype SccTableRow.Λ := SccTableRow.ΛFin
private instance : Fintype SccTableRow.σ := SccTableRow.σFin

private inductive SccTableLabel where
  | graph (state : SccTableDimension.Λ)
  | clearDimension
  | enumerate (state : SccTableOrdinals.Λ)
  | next | takeKey | markKey | placeKey | markGraph | copyGraph | restoreGraph
  | row (state : SccTableRow.Λ)
  | saveRow | clearGraph | clearKey | finish
  deriving Fintype

private abbrev SccTableRegister := Option SccTableSymbol × SccTableDimension.σ × SccTableOrdinals.σ × SccTableRow.σ
private abbrev SccTableCode := StackMachineTag.Program (Fin 58) SccTableSymbol SccTableLabel SccTableRegister
private def sccTableInitial : SccTableRegister :=
  (none,SccTableDimension.initialState,SccTableOrdinals.initialState,SccTableRow.initialState)
private def sccTableRecord (seen : Option SccTableSymbol) : SccTableRegister := (seen,sccTableInitial.2)
private def sccTableNext (state : SccTableLabel) : SccTableCode := load (fun _ => sccTableInitial) (goto fun _ => state)
private def sccTableClear (slot : Fin 58) (again after : SccTableLabel) : SccTableCode :=
  pop slot (fun _ => sccTableRecord) <|
    branch (fun r => r.1.isSome) (sccTableNext again) (sccTableNext after)

private def sccTableGraphSlots : Fin 4 ↪ Fin 58 where
  toFun := ![52,53,54,57]
  inj' := by
    intro a b equal
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def sccTableOrdinalSlots : Fin 3 ↪ Fin 58 where
  toFun := ![54,55,57]
  inj' := by
    intro a b equal
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def sccTableRowSlots : Fin 52 ↪ Fin 58 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ equal => Fin.ext (congrArg (Fin.val : Fin 58 → ℕ) equal)

private def sccTableGraphTag : StackMachineTag SccTableSymbol SccTableSymbol SccTableDimension.Λ SccTableLabel
    SccTableDimension.σ SccTableRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,SccTableOrdinals.initialState,SccTableRow.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .graph
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccTableReadOrdinal : SccTableSymbol → Option (Option Bool)
  | .inr (.inr (.inr word)) => some word
  | _ => none

private def sccTableOrdinalTag : StackMachineTag (Option Bool) SccTableSymbol SccTableOrdinals.Λ SccTableLabel
    SccTableOrdinals.σ SccTableRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol := sccTableReadOrdinal
  writeRegister r := (none,SccTableDimension.initialState,r,SccTableRow.initialState)
  readRegister := fun r => r.2.2.1
  writeLabel := .enumerate
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccTableRowTag : StackMachineTag SccTableSymbol SccTableSymbol SccTableRow.Λ SccTableLabel
    SccTableRow.σ SccTableRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,SccTableDimension.initialState,SccTableOrdinals.initialState,r)
  readRegister := fun r => r.2.2.2
  writeLabel := .row
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccTableMove (source destination : Fin 58) (apart : source ≠ destination)
    (delimiter : Option SccTableSymbol) (again : SccTableLabel) (after : Option SccTableLabel) :
    StackPrefixMove (Fin 58) SccTableSymbol SccTableLabel SccTableRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := again
  after := after
  initial := sccTableInitial
  record := sccTableRecord
  read := Prod.fst
  read_record _ := rfl

private def sccTableTakeKey := sccTableMove 55 57 (by decide) (some sccTableEnd) .takeKey (some .markKey)
private def sccTablePlaceKey := sccTableMove 57 46 (by decide) none .placeKey (some .markGraph)
private def sccTableSaveRow := sccTableMove 45 56 (by decide) none .saveRow (some .clearGraph)
private def sccTableFinish := sccTableMove 56 45 (by decide) none .finish none

private def sccTableCopyGraph : StackWordCopy (Fin 58) SccTableSymbol SccTableLabel SccTableRegister where
  source := 53
  scratch := 57
  destination := 46
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyGraph
  restore := .restoreGraph
  after := some (.row SccTableRow.main)
  initial := sccTableInitial
  record := sccTableRecord
  read := Prod.fst
  read_record _ := rfl

private def sccTableProgram : SccTableLabel → SccTableCode
  | .graph state => StackIndexEmbedding.statement sccTableGraphSlots
      (sccTableGraphTag.returningStatement .clearDimension (SccTableDimension.m state))
  | .clearDimension => sccTableClear 57 .clearDimension (.enumerate SccTableOrdinals.main)
  | .enumerate state => StackIndexEmbedding.statement sccTableOrdinalSlots
      (sccTableOrdinalTag.returningStatement .next (SccTableOrdinals.m state))
  | .next => peek 55 (fun _ => sccTableRecord) <|
      branch (fun r => r.1.isSome) (sccTableNext .takeKey) (sccTableNext .finish)
  | .takeKey => sccTableTakeKey.code
  | .markKey => push 46 (fun _ => sccTableDivider) (push 46 (fun _ => sccTableEnd) (sccTableNext .placeKey))
  | .placeKey => sccTablePlaceKey.code
  | .markGraph => push 46 (fun _ => sccTableDivider) (sccTableNext .copyGraph)
  | .copyGraph => sccTableCopyGraph.scanCode
  | .restoreGraph => sccTableCopyGraph.restorePart.code
  | .row state => StackIndexEmbedding.statement sccTableRowSlots
      (sccTableRowTag.returningStatement .saveRow (SccTableRow.m state))
  | .saveRow => sccTableSaveRow.code
  | .clearGraph => sccTableClear 47 .clearGraph .clearKey
  | .clearKey => sccTableClear 48 .clearKey .next
  | .finish => sccTableFinish.code

/-- Read the original dimension, enumerate those vertices, and query each canonical SCC label. -/
abbrev steinerUnarySccLabelTableMachine : FinTM2 where
  K := Fin 58
  k₀ := 52
  k₁ := 45
  Γ _ := SccTableSymbol
  Λ := SccTableLabel
  σ := SccTableRegister
  main := .graph SccTableDimension.main
  initialState := sccTableInitial
  m := sccTableProgram

private abbrev SccTableHost := steinerUnarySccLabelTableMachine
private abbrev SccTableTapes := Fin 58 → SccTableWord

private structure SccTableFields where
  row : SccTableWord := []
  input : SccTableWord := []
  graphCopy : SccTableWord := []
  keyCopy : SccTableWord := []
  suffix : SccTableWord := []
  graph : SccTableWord := []
  dimension : SccTableWord := []
  queue : SccTableWord := []
  reversed : SccTableWord := []
  scratch : SccTableWord := []

private def sccTableTapes (fields : SccTableFields) : SccTableTapes :=
  fun port => if port = 45 then fields.row else if port = 46 then fields.input
    else if port = 47 then fields.graphCopy else if port = 48 then fields.keyCopy
    else if port = 52 then fields.suffix else if port = 53 then fields.graph
    else if port = 54 then fields.dimension else if port = 55 then fields.queue
    else if port = 56 then fields.reversed else if port = 57 then fields.scratch else []

private def sccTableCfg (label : Option SccTableLabel) (fields : SccTableFields) : SccTableHost.Cfg :=
  ⟨label,sccTableInitial,sccTableTapes fields⟩

private abbrev SccTableRun (first last : SccTableHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccTableHost.step first (some last) ticks

/-- The label table is on port 45. The suffix and reversed original graph
stay on ports 52 and 53, with all other tapes empty. -/
def steinerUnarySccLabelTableHalted (rows suffix graph : SccTableWord) : steinerUnarySccLabelTableMachine.Cfg :=
  sccTableCfg none {row:=rows,suffix:=suffix,graph:=graph}

private def sccTableOne {first last : SccTableHost.Cfg} (step : SccTableHost.step first = some last) :
    SccTableRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def sccTableThen {first middle last : SccTableHost.Cfg} {x y : ℕ}
    (before : SccTableRun first middle x) (after : SccTableRun middle last y) :
    SccTableRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccTableUpdateRow (fields : SccTableFields) (word : SccTableWord) :
    Function.update (sccTableTapes fields) 45 word = sccTableTapes {fields with row:=word} := by
  funext port
  by_cases same : port = 45 <;> simp [sccTableTapes,same]

private theorem sccTableUpdateInput (fields : SccTableFields) (word : SccTableWord) :
    Function.update (sccTableTapes fields) 46 word = sccTableTapes {fields with input:=word} := by
  funext port
  by_cases same : port = 46 <;> simp [sccTableTapes,same]

private theorem sccTableUpdateGraphCopy (fields : SccTableFields) (word : SccTableWord) :
    Function.update (sccTableTapes fields) 47 word = sccTableTapes {fields with graphCopy:=word} := by
  funext port
  by_cases same : port = 47 <;> simp [sccTableTapes,same]

private theorem sccTableUpdateKeyCopy (fields : SccTableFields) (word : SccTableWord) :
    Function.update (sccTableTapes fields) 48 word = sccTableTapes {fields with keyCopy:=word} := by
  funext port
  by_cases same : port = 48 <;> simp [sccTableTapes,same]

private theorem sccTableUpdateDimension (fields : SccTableFields) (word : SccTableWord) :
    Function.update (sccTableTapes fields) 54 word = sccTableTapes {fields with dimension:=word} := by
  funext port
  by_cases same : port = 54 <;> simp [sccTableTapes,same]

private theorem sccTableUpdateQueue (fields : SccTableFields) (word : SccTableWord) :
    Function.update (sccTableTapes fields) 55 word = sccTableTapes {fields with queue:=word} := by
  funext port
  by_cases same : port = 55 <;> simp [sccTableTapes,same]

private theorem sccTableUpdateReversed (fields : SccTableFields) (word : SccTableWord) :
    Function.update (sccTableTapes fields) 56 word = sccTableTapes {fields with reversed:=word} := by
  funext port
  by_cases same : port = 56 <;> simp [sccTableTapes,same]

private theorem sccTableUpdateScratch (fields : SccTableFields) (word : SccTableWord) :
    Function.update (sccTableTapes fields) 57 word = sccTableTapes {fields with scratch:=word} := by
  funext port
  by_cases same : port = 57 <;> simp [sccTableTapes,same]

private def sccTableClearRun (slot : Fin 58) (again after : SccTableLabel) (origin : SccTableTapes)
    (word : SccTableWord) (on : sccTableProgram again = sccTableClear slot again after) :
    SccTableRun ⟨some again,sccTableInitial,Function.update origin slot word⟩
      ⟨some after,sccTableInitial,Function.update origin slot []⟩ (word.length+1) := by
  induction word with
  | nil =>
    apply sccTableOne
    change some (TM2.stepAux (sccTableProgram again) sccTableInitial (Function.update origin slot [])) = _
    rw [on]
    simp only [sccTableClear,TM2.stepAux,Function.update_self,List.head?_nil,List.tail_nil,sccTableRecord,
      Option.isSome_none,Bool.cond_false,Function.update_idem,sccTableNext]
    rfl
  | cons symbol word previous =>
    have advance : SccTableRun ⟨some again,sccTableInitial,Function.update origin slot (symbol::word)⟩
        ⟨some again,sccTableInitial,Function.update origin slot word⟩ 1 := by
      apply sccTableOne
      change some (TM2.stepAux (sccTableProgram again) sccTableInitial (Function.update origin slot (symbol::word))) = _
      rw [on]
      simp only [sccTableClear,TM2.stepAux,Function.update_self,List.head?_cons,List.tail_cons,sccTableRecord,
        Option.isSome_some,Bool.cond_true,Function.update_idem,sccTableNext]
      rfl
    simpa only [List.length_cons,Nat.add_comm 1] using sccTableThen advance previous

private theorem sccTableDimensionTapes (suffix graph count spare : SccTableWord) :
    StackIndexEmbedding.tapesAt sccTableGraphSlots (![suffix,graph,count,spare] : Fin 4 → SccTableWord) (fun _ => []) =
      sccTableTapes {suffix:=suffix,graph:=graph,dimension:=count,scratch:=spare} := by
  funext port
  by_cases mounted : ∃ j, sccTableGraphSlots j = port
  · obtain ⟨j,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases j <;> rfl
  · have outside : ∀ j, sccTableGraphSlots j ≠ port := fun j eq => mounted ⟨j,eq⟩
    have notSuffix : port ≠ 52 := (outside 0).symm
    have notGraph : port ≠ 53 := (outside 1).symm
    have notCount : port ≠ 54 := (outside 2).symm
    have notSpare : port ≠ 57 := (outside 3).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp [sccTableTapes,notSuffix,notGraph,notCount,notSpare]

private noncomputable def sccTableOpenGraph {n : ℕ} (graph : List (Fin n × Fin n)) (suffix : SccTableWord) :
    let input := encodeSteinerUnarySccLabelTable graph suffix
    let graphWord := steinerUnaryOriginalLateGraph graph
    let count := encodeSteinerUnaryAllVertexCandidates n
    SccTableRun (initList SccTableHost input)
      (sccTableCfg (some .clearDimension) {suffix:=suffix,graph:=graphWord.reverse,dimension:=count,scratch:=count})
      (graphWord.length+1) := by
  intro input graphWord count
  let childStart := initList SccTableDimension input
  let childStop : SccTableDimension.Cfg := ⟨none,none,![suffix,graphWord.reverse,count,count]⟩
  let mount := StackIndexEmbedding.mountedReturn sccTableGraphSlots sccTableGraphTag .clearDimension (fun _ => [])
  have source := steinerUnaryLateGraphDimensionMachine_run graph suffix
  have lifted := StackIndexEmbedding.mountedReturn_run sccTableGraphSlots sccTableGraphTag .clearDimension (fun _ => [])
    (base := SccTableDimension.m) (host := sccTableProgram) (fun _ => rfl) source
  have enter : mount childStart = initList SccTableHost input := by
    apply congrArg (fun tapes : SccTableTapes => (⟨some (.graph SccTableDimension.main),sccTableInitial,tapes⟩ : SccTableHost.Cfg))
    change StackIndexEmbedding.tapesAt sccTableGraphSlots (fun i => ((initList SccTableDimension input).stk i).map id)
      (fun _ => []) = _
    have children : (fun i => ((initList SccTableDimension input).stk i).map id) =
        (![input,[],[],[]] : Fin 4 → SccTableWord) := by
      funext i
      rw [List.map_id]
      fin_cases i <;> rfl
    rw [children,sccTableDimensionTapes]
    funext port
    change _ = if port = 52 then input else []
    by_cases same : port = 52
    · subst port; rfl
    · simp [sccTableTapes,same]
  have leave : mount childStop = sccTableCfg (some .clearDimension)
      {suffix:=suffix,graph:=graphWord.reverse,dimension:=count,scratch:=count} := by
    apply congrArg (fun tapes : SccTableTapes => (⟨some .clearDimension,sccTableInitial,tapes⟩ : SccTableHost.Cfg))
    change StackIndexEmbedding.tapesAt sccTableGraphSlots
      (fun i => ((![suffix,graphWord.reverse,count,count] : Fin 4 → SccTableWord) i).map id) (fun _ => []) = _
    simp only [List.map_id]
    exact sccTableDimensionTapes suffix graphWord.reverse count count
  change EvalsToInTime SccTableHost.step (mount childStart) (some (mount childStop)) _ at lifted
  rw [enter,leave] at lifted
  exact lifted

private noncomputable def sccTableEnumerate (n : ℕ) (suffix graph : SccTableWord) :
    let count := encodeSteinerUnaryAllVertexCandidates n
    let queue := sccTableSchedule (List.finRange n)
    SccTableRun (sccTableCfg (some (.enumerate SccTableOrdinals.main)) {suffix:=suffix,graph:=graph,dimension:=count})
      (sccTableCfg (some .next) {suffix:=suffix,graph:=graph,queue:=queue}) (n^2+2*n+1) := by
  intro count queue
  let extra := sccTableTapes {suffix:=suffix,graph:=graph}
  let childStart := initList SccTableOrdinals (encodeSteinerUnaryRoundingOrdinalCount n)
  let childStop := haltList SccTableOrdinals (steinerUnaryRoundingOrdinals n)
  let mount := StackIndexEmbedding.mountedReturn sccTableOrdinalSlots sccTableOrdinalTag .next extra
  have input : (encodeSteinerUnaryRoundingOrdinalCount n).map steinerGraphSeedWordSymbol = count := by
    simp only [encodeSteinerUnaryRoundingOrdinalCount,count,encodeSteinerUnaryAllVertexCandidates,List.map_replicate]
    rfl
  have vacant (port : Fin 3) : extra (sccTableOrdinalSlots port) = [] := by fin_cases port <;> rfl
  have native : EvalsToInTime SccTableOrdinals.step childStart (some childStop) (n^2+2*n+1) :=
    steinerUnaryRoundingOrdinalMachine_run n
  have lifted := StackIndexEmbedding.mountedReturn_run sccTableOrdinalSlots sccTableOrdinalTag .next extra
    (base := SccTableOrdinals.m) (host := sccTableProgram) (fun _ => rfl) native
  have enter := StackIndexEmbedding.mountedReturn_mappedSingleton sccTableOrdinalSlots sccTableOrdinalTag
    .next extra vacant childStart 0 (encodeSteinerUnaryRoundingOrdinalCount n) (.enumerate SccTableOrdinals.main)
    sccTableInitial rfl rfl (fun _ => rfl)
  have leave := StackIndexEmbedding.mountedReturn_mappedSingleton sccTableOrdinalSlots sccTableOrdinalTag
    .next extra vacant childStop 1 (steinerUnaryRoundingOrdinals n) .next sccTableInitial rfl rfl (fun _ => rfl)
  change mount childStart = ⟨some (.enumerate SccTableOrdinals.main),sccTableInitial,
    Function.update extra 54 ((encodeSteinerUnaryRoundingOrdinalCount n).map steinerGraphSeedWordSymbol)⟩ at enter
  change mount childStop = ⟨some .next,sccTableInitial,
    Function.update extra 55 ((steinerUnaryRoundingOrdinals n).map steinerGraphSeedWordSymbol)⟩ at leave
  rw [input] at enter
  rw [sccTableOrdinalWord] at leave
  simp only [extra,sccTableUpdateDimension] at enter
  simp only [extra,sccTableUpdateQueue] at leave
  change EvalsToInTime SccTableHost.step (mount childStart) (some (mount childStop)) _ at lifted
  rw [enter,leave] at lifted
  exact lifted

private def sccTablePrepareRow (graph : SccTableWord) (rank : ℕ) (rest suffix reversed : SccTableWord) :
    let savedGraph := graph.reverse
    let state : SccTableFields := {suffix:=suffix,graph:=savedGraph,queue:=rest,reversed:=reversed}
    let key := sccTableKey rank
    let input := graph ++ sccTableDivider :: (key ++ [sccTableDivider])
    SccTableRun (sccTableCfg (some .next) {state with queue:=key++rest})
      (sccTableCfg (some (.row SccTableRow.main)) {state with input:=input})
      (2*graph.length+2*rank+7) := by
  intro savedGraph state key input
  let tallies := List.replicate rank sccTableTally
  have queueShape : key ++ rest = tallies ++ sccTableEnd :: rest := by
    simp only [key,sccTableKey,tallies,List.append_assoc,List.singleton_append]
  have present : (key++rest).head?.isSome = true := by
    rw [queueShape]
    cases rank <;> rfl
  have begin : SccTableRun (sccTableCfg (some .next) {state with queue:=key++rest})
      (sccTableCfg (some .takeKey) {state with queue:=key++rest}) 1 := by
    apply sccTableOne
    change some (TM2.stepAux (sccTableProgram .next) sccTableInitial (sccTableTapes {state with queue:=key++rest})) = _
    simp only [sccTableProgram,TM2.stepAux,show sccTableTapes {state with queue:=key++rest} 55 = key++rest from rfl,
      sccTableRecord,present,Bool.cond_true,sccTableNext]
    rfl
  let keyTapes := sccTableTapes {state with queue:=key++rest}
  have taken := sccTableTakeKey.runUnary (host := sccTableProgram) rfl sccTableTally rank
    (sccTableEnd :: rest) keyTapes queueShape rfl rfl
  change SccTableRun (sccTableCfg (some .takeKey) {state with queue:=key++rest})
    (⟨some .markKey,sccTableInitial,Function.update (Function.update keyTapes 57 (tallies.reverse++[])) 55 rest⟩ : SccTableHost.Cfg)
    (rank+1) at taken
  simp only [keyTapes,tallies,List.reverse_replicate,List.append_nil,sccTableUpdateScratch,sccTableUpdateQueue] at taken
  let marked := [sccTableEnd,sccTableDivider]
  have mark : SccTableRun (sccTableCfg (some .markKey) {state with scratch:=tallies})
      (sccTableCfg (some .placeKey) {state with input:=marked,scratch:=tallies}) 1 := by
    apply sccTableOne
    change some (⟨some .placeKey,sccTableInitial,Function.update (Function.update
      (sccTableTapes {state with scratch:=tallies}) 46 [sccTableDivider]) 46 marked⟩ : SccTableHost.Cfg) = _
    rw [Function.update_idem,sccTableUpdateInput]
    rfl
  let placeTapes := sccTableTapes {state with input:=marked,scratch:=tallies}
  have placed := sccTablePlaceKey.runAll (host := sccTableProgram) rfl tallies placeTapes rfl rfl
  change SccTableRun (sccTableCfg (some .placeKey) {state with input:=marked,scratch:=tallies})
    (⟨some .markGraph,sccTableInitial,Function.update (Function.update placeTapes 46 (tallies.reverse++marked)) 57 []⟩ :
      SccTableHost.Cfg) (tallies.length+1) at placed
  simp only [placeTapes,tallies,List.reverse_replicate,List.length_replicate,sccTableUpdateInput,sccTableUpdateScratch] at placed
  let framed := key ++ [sccTableDivider]
  have frameShape : tallies ++ marked = framed := by
    simp only [tallies,marked,framed,key,sccTableKey,List.append_assoc,List.singleton_append]
  rw [← show tallies = List.replicate rank sccTableTally from rfl,frameShape] at placed
  have graphMark : SccTableRun (sccTableCfg (some .markGraph) {state with input:=framed})
      (sccTableCfg (some .copyGraph) {state with input:=sccTableDivider::framed}) 1 := by
    apply sccTableOne
    change some (⟨some .copyGraph,sccTableInitial,Function.update
      (sccTableTapes {state with input:=framed}) 46 (sccTableDivider::framed)⟩ : SccTableHost.Cfg) = _
    rw [sccTableUpdateInput]
    rfl
  let graphTapes := sccTableTapes {state with input:=sccTableDivider::framed}
  have copied := sccTableCopyGraph.run (host := sccTableProgram) rfl rfl savedGraph graphTapes rfl rfl
  change SccTableRun (sccTableCfg (some .copyGraph) {state with input:=sccTableDivider::framed})
    (⟨some (.row SccTableRow.main),sccTableInitial,Function.update graphTapes 46
      (graph.reverse.reverse ++ sccTableDivider::framed)⟩ : SccTableHost.Cfg) (2*graph.reverse.length+2) at copied
  simp only [graphTapes,List.reverse_reverse,List.length_reverse,sccTableUpdateInput] at copied
  have ready := sccTableThen (sccTableThen (sccTableThen (sccTableThen (sccTableThen begin taken) mark) placed) graphMark) copied
  change SccTableRun (sccTableCfg (some .next) {state with queue:=key++rest})
    (sccTableCfg (some (.row SccTableRow.main)) {state with input:=input})
    (1+(rank+1)+1+(rank+1)+1+(2*graph.length+2)) at ready
  have time : 1+(rank+1)+1+(rank+1)+1+(2*graph.length+2) = 2*graph.length+2*rank+7 := by omega
  rw [time] at ready
  exact ready

private theorem sccTableRowTapes (state : SccTableFields) (input row graph key : SccTableWord)
    (native : Fin 52 → SccTableWord)
    (shape : ∀ i, native i = if i=45 then row else if i=46 then input else if i=47 then graph else if i=48 then key else []) :
    StackIndexEmbedding.tapesAt sccTableRowSlots (fun i => (native i).map id) (sccTableTapes state) =
      sccTableTapes {state with input:=input,row:=row,graphCopy:=graph,keyCopy:=key} := by
  funext port
  by_cases mounted : ∃ i, sccTableRowSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccTableRowSlots i ≠ port := fun i eq => mounted ⟨i,eq⟩
    have notRow : port ≠ 45 := (outside 45).symm
    have notInput : port ≠ 46 := (outside 46).symm
    have notGraph : port ≠ 47 := (outside 47).symm
    have notKey : port ≠ 48 := (outside 48).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccTableTapes,notRow,notInput,notGraph,notKey,ite_false]

private noncomputable def sccTableComputeRow {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n)
    (suffix queue reversed : SccTableWord) :
    let input := encodeSteinerUnarySccRepresentative graph v []
    let graphWord := (steinerUnaryOriginalLateGraph graph).reverse
    let key := (sccTableKey v.val).reverse
    let row := steinerUnarySccLabelRow graph v
    let state : SccTableFields := {suffix:=suffix,graph:=graphWord,queue:=queue,reversed:=reversed}
    SccTableRun (sccTableCfg (some (.row SccTableRow.main)) {state with input:=input})
      (sccTableCfg (some .saveRow) {state with row:=row,graphCopy:=graphWord,keyCopy:=key})
      (steinerUnarySccLabelRowClock.eval input.length) := by
  intro input graphWord key row state
  let extra := sccTableTapes state
  let childStart := initList SccTableRow input
  let childStop := steinerUnarySccLabelRowHalted row [] graphWord key
  let mount := StackIndexEmbedding.mountedReturn sccTableRowSlots sccTableRowTag .saveRow extra
  have source := steinerUnarySccLabelRowMachine_run graph v []
  have lifted := StackIndexEmbedding.mountedReturn_run sccTableRowSlots sccTableRowTag .saveRow extra
    (base := SccTableRow.m) (host := sccTableProgram) (fun _ => rfl) source
  have enter : mount childStart = sccTableCfg (some (.row SccTableRow.main)) {state with input:=input} := by
    apply congrArg (fun tapes : SccTableTapes => (⟨some (.row SccTableRow.main),sccTableInitial,tapes⟩ : SccTableHost.Cfg))
    apply sccTableRowTapes state input [] [] [] _
    intro i
    change (if i=46 then input else []) = if i=45 then [] else if i=46 then input else if i=47 then [] else if i=48 then [] else []
    by_cases same : i = 46
    · subst i; rfl
    · simp [same]
  have leave : mount childStop = sccTableCfg (some .saveRow) {state with row:=row,graphCopy:=graphWord,keyCopy:=key} := by
    apply congrArg (fun tapes : SccTableTapes => (⟨some .saveRow,sccTableInitial,tapes⟩ : SccTableHost.Cfg))
    exact sccTableRowTapes state [] row graphWord key _ (fun _ => rfl)
  change EvalsToInTime SccTableHost.step (mount childStart) (some (mount childStop)) _ at lifted
  rw [enter,leave] at lifted
  exact lifted

private def sccTableStoreRow (row graph key suffix queue reversed : SccTableWord) :
    let state : SccTableFields := {suffix:=suffix,graph:=graph,queue:=queue,reversed:=reversed}
    SccTableRun (sccTableCfg (some .saveRow) {state with row:=row,graphCopy:=graph,keyCopy:=key})
      (sccTableCfg (some .next) {state with reversed:=row.reverse++reversed})
      (row.length+graph.length+key.length+3) := by
  intro state
  let marked := row.reverse++reversed
  let rowTapes := sccTableTapes {state with row:=row,graphCopy:=graph,keyCopy:=key}
  have stored := sccTableSaveRow.runAll (host := sccTableProgram) rfl row rowTapes rfl rfl
  change SccTableRun (sccTableCfg (some .saveRow) {state with row:=row,graphCopy:=graph,keyCopy:=key})
    (⟨some .clearGraph,sccTableInitial,Function.update (Function.update rowTapes 56 marked) 45 []⟩ : SccTableHost.Cfg)
    (row.length+1) at stored
  simp only [rowTapes,sccTableUpdateReversed,sccTableUpdateRow] at stored
  have clearGraph := sccTableClearRun 47 .clearGraph .clearKey
    (sccTableTapes {state with keyCopy:=key,reversed:=marked}) graph rfl
  simp only [sccTableUpdateGraphCopy] at clearGraph
  have clearKey := sccTableClearRun 48 .clearKey .next (sccTableTapes {state with reversed:=marked}) key rfl
  simp only [sccTableUpdateKeyCopy] at clearKey
  have done := sccTableThen (sccTableThen stored clearGraph) clearKey
  have time : row.length+1+(graph.length+1)+(key.length+1) = row.length+graph.length+key.length+3 := by omega
  rw [time] at done
  exact done

private def sccTableRows {n : ℕ} (graph : List (Fin n × Fin n)) (vertices : List (Fin n)) : SccTableWord :=
  encodeSteinerUnaryCutRowStream (vertices.map fun v => (v,componentLabel graph.toFinset v))

private theorem sccTableRows_cons {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n) (vertices : List (Fin n)) :
    sccTableRows graph (v::vertices) = steinerUnarySccLabelRow graph v ++ sccTableRows graph vertices := by
  unfold sccTableRows steinerUnarySccLabelRow encodeSteinerUnaryCutRowStream
  simp only [List.map_cons,List.map_nil]
  change (encodeSteinerUnaryArcRows ([steinerUnaryArcValues (v,componentLabel graph.toFinset v)]++
    List.map steinerUnaryArcValues (vertices.map fun u => (u,componentLabel graph.toFinset u)))).map
      steinerGraphSeedWordSymbol = _
  rw [encodeSteinerUnaryArcRows_append,List.map_append]

private theorem sccTableRowLength {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n) :
    (steinerUnarySccLabelRow graph v).length ≤ 2*n := by
  let label := componentLabel graph.toFinset v
  change ((encodeSteinerUnaryArcRows [(v.val,label.val)]).map steinerGraphSeedWordSymbol).length ≤ _
  rw [List.length_map,encodeSteinerUnaryArcRows_cons]
  have first := v.isLt
  have last := label.isLt
  simp only [List.length_append,List.length_replicate,List.length_cons,
    show encodeSteinerUnaryArcRows [] = [] from rfl,List.length_nil]
  omega

private theorem sccTableRowsLength {n : ℕ} (graph : List (Fin n × Fin n)) (vertices : List (Fin n)) :
    (sccTableRows graph vertices).length ≤ 2*n*vertices.length := by
  induction vertices with
  | nil => simp [sccTableRows,encodeSteinerUnaryCutRowStream,encodeSteinerUnaryArcRows,encodeSteinerUnaryEndpointValues]
  | cons v rest shorter =>
    rw [sccTableRows_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have first := sccTableRowLength graph v
    omega

private theorem sccTableDimensionFits {n : ℕ} (graph : List (Fin n × Fin n)) :
    n ≤ (steinerUnaryOriginalLateGraph graph).length := by
  rw [steinerUnaryOriginalLateGraph_dimension_and_rows,List.length_append]
  simp only [encodeSteinerUnaryAllVertexCandidates,List.length_replicate]
  exact Nat.le_add_right _ _

private theorem sccTableSize {n : ℕ} (graph : List (Fin n × Fin n)) :
    (encodeSteinerUnarySccLabelTable graph []).length = (steinerUnaryOriginalLateGraph graph).length+1 := by
  change (steinerUnaryOriginalLateGraph graph ++ [sccTableDivider]).length = _
  simp only [List.length_append,List.length_cons,List.length_nil]

private theorem sccTableQuerySize {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n) :
    (encodeSteinerUnarySccRepresentative graph v []).length = (steinerUnaryOriginalLateGraph graph).length+v.val+3 := by
  change (steinerUnaryOriginalLateGraph graph ++ sccTableDivider :: (sccTableKey v.val ++ [sccTableDivider])).length = _
  simp only [sccTableKey,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

private theorem sccTableClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private noncomputable def sccTableRowClock : Polynomial ℕ :=
  steinerUnarySccLabelRowClock.comp (Polynomial.C 2*Polynomial.X+Polynomial.C 2) +
    Polynomial.C 8*Polynomial.X+Polynomial.C 12

private noncomputable def sccTableOneRow {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n)
    (suffix : SccTableWord) (vertices : List (Fin n)) (reversed : SccTableWord) :
    let graphWord := steinerUnaryOriginalLateGraph graph
    let row := steinerUnarySccLabelRow graph v
    let size := (encodeSteinerUnarySccLabelTable graph []).length
    let state : SccTableFields := {suffix:=suffix,graph:=graphWord.reverse,queue:=sccTableSchedule vertices,reversed:=reversed}
    SccTableRun (sccTableCfg (some .next) {state with queue:=sccTableSchedule (v::vertices)})
      (sccTableCfg (some .next) {state with reversed:=row.reverse++reversed}) (sccTableRowClock.eval size) := by
  intro graphWord row size state
  have prepare := sccTablePrepareRow graphWord v.val (sccTableSchedule vertices) suffix reversed
  change SccTableRun (sccTableCfg (some .next) {state with queue:=sccTableSchedule (v::vertices)})
    (sccTableCfg (some (.row SccTableRow.main)) {state with input:=encodeSteinerUnarySccRepresentative graph v []})
    (2*graphWord.length+2*v.val+7) at prepare
  have run := sccTableComputeRow graph v suffix (sccTableSchedule vertices) reversed
  have save := sccTableStoreRow row graphWord.reverse (sccTableKey v.val).reverse suffix (sccTableSchedule vertices) reversed
  have whole := sccTableThen (sccTableThen prepare run) save
  let input := encodeSteinerUnarySccRepresentative graph v []
  have inputLength : input.length = graphWord.length+v.val+3 := sccTableQuerySize graph v
  have prefixLength : size = graphWord.length+1 := sccTableSize graph
  have rank := v.isLt
  have dimension : n ≤ graphWord.length := sccTableDimensionFits graph
  have room : input.length ≤ 2*size+2 := by omega
  have time : steinerUnarySccLabelRowClock.eval input.length ≤ steinerUnarySccLabelRowClock.eval (2*size+2) :=
    sccTableClockMono steinerUnarySccLabelRowClock room
  have rowLength : row.length ≤ 2*n := sccTableRowLength graph v
  have keyLength : (sccTableKey v.val).reverse.length = v.val+1 := by
    simp only [sccTableKey,List.length_reverse,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  change SccTableRun _ _ (2*graphWord.length+2*v.val+7+steinerUnarySccLabelRowClock.eval input.length+
    (row.length+graphWord.reverse.length+(sccTableKey v.val).reverse.length+3)) at whole
  refine ⟨whole.toEvalsTo, whole.steps_le_m.trans ?_⟩
  simp only [sccTableRowClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    keyLength,List.length_reverse]
  omega

private noncomputable def sccTableLoop {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : SccTableWord) (vertices : List (Fin n)) (reversed : SccTableWord) :
    let graphWord := (steinerUnaryOriginalLateGraph graph).reverse
    let budget := sccTableRowClock.eval (encodeSteinerUnarySccLabelTable graph []).length
    SccTableRun (sccTableCfg (some .next) {suffix:=suffix,graph:=graphWord,queue:=sccTableSchedule vertices,reversed:=reversed})
      (sccTableCfg (some .finish) {suffix:=suffix,graph:=graphWord,reversed:=(sccTableRows graph vertices).reverse++reversed})
      (vertices.length*budget+1) := by
  induction vertices generalizing reversed with
  | nil =>
    simp only [show sccTableSchedule ([] : List (Fin n)) = [] from rfl,show sccTableRows graph [] = [] from rfl,
      List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact sccTableOne rfl
  | cons v rest next =>
    have first := sccTableOneRow graph v suffix rest reversed
    have remaining := next ((steinerUnarySccLabelRow graph v).reverse++reversed)
    have run := sccTableThen first remaining
    simpa only [sccTableRows_cons,List.reverse_append,List.append_assoc,List.length_cons,Nat.succ_mul,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using run

private def sccTableReverseOutput (rows suffix graph : SccTableWord) :
    SccTableRun (sccTableCfg (some .finish) {suffix:=suffix,graph:=graph,reversed:=rows.reverse})
      (steinerUnarySccLabelTableHalted rows suffix graph) (rows.length+1) := by
  let fields : SccTableFields := {suffix:=suffix,graph:=graph,reversed:=rows.reverse}
  let tapes := sccTableTapes fields
  have run := sccTableFinish.runAll (host := sccTableProgram) rfl rows.reverse tapes rfl rfl
  change SccTableRun (sccTableCfg (some .finish) fields)
    (⟨none,sccTableInitial,Function.update (Function.update tapes 45 (rows.reverse.reverse++[])) 56 []⟩ : SccTableHost.Cfg)
    (rows.reverse.length+1) at run
  simpa only [tapes,fields,List.reverse_reverse,List.append_nil,List.length_reverse,sccTableUpdateRow,sccTableUpdateReversed,
    steinerUnarySccLabelTableHalted,sccTableCfg] using run

/-- The graph prefix pays for vertex enumeration, one exact row per
vertex and the final reversal of the output table. -/
noncomputable def steinerUnarySccLabelTableClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  sccTableRowClock*X + Polynomial.C 3*X^2+Polynomial.C 4*X+Polynomial.C 5

set_option maxHeartbeats 1800000 in
/-- Build the complete canonical SCC table from the original graph.
The exact polynomial bound excludes the opaque following word. -/
noncomputable def steinerUnarySccLabelTableMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : SccTableWord) :
    let input := encodeSteinerUnarySccLabelTable graph suffix
    let size := (encodeSteinerUnarySccLabelTable graph []).length
    SccTableRun (initList steinerUnarySccLabelTableMachine input)
      (steinerUnarySccLabelTableHalted (steinerUnarySccLabelTableAnswer graph) suffix (steinerUnaryOriginalLateGraph graph).reverse)
      (steinerUnarySccLabelTableClock.eval size) := by
  intro input size
  let graphWord := steinerUnaryOriginalLateGraph graph
  let count := encodeSteinerUnaryAllVertexCandidates n
  let output := steinerUnarySccLabelTableAnswer graph
  let budget := sccTableRowClock.eval size
  have opened := sccTableOpenGraph graph suffix
  have clear := sccTableClearRun 57 .clearDimension (.enumerate SccTableOrdinals.main)
    (sccTableTapes {suffix:=suffix,graph:=graphWord.reverse,dimension:=count}) count rfl
  simp only [sccTableUpdateScratch] at clear
  have enumerated := sccTableEnumerate n suffix graphWord.reverse
  have loop := sccTableLoop graph suffix (List.finRange n) []
  change SccTableRun
    (sccTableCfg (some .next) {suffix:=suffix,graph:=graphWord.reverse,queue:=sccTableSchedule (List.finRange n)})
    (sccTableCfg (some .finish) {suffix:=suffix,graph:=graphWord.reverse,reversed:=output.reverse++[]})
    ((List.finRange n).length*budget+1) at loop
  rw [List.length_finRange,List.append_nil] at loop
  have finish := sccTableReverseOutput output suffix graphWord.reverse
  have all := sccTableThen (sccTableThen (sccTableThen (sccTableThen opened clear) enumerated) loop) finish
  have dimLength : count.length = n := by simp [count,encodeSteinerUnaryAllVertexCandidates]
  have inputLength : size = graphWord.length+1 := sccTableSize graph
  have dimension : n ≤ graphWord.length := sccTableDimensionFits graph
  have power : n^2 ≤ size^2 := Nat.pow_le_pow_left (by omega) _
  have totalRows : output.length ≤ 2*n^2 := by
    have bound := sccTableRowsLength graph (List.finRange n)
    rw [List.length_finRange] at bound
    rw [pow_two,← Nat.mul_assoc]
    exact bound
  have rowsBound : output.length ≤ 2*size^2 := totalRows.trans (Nat.mul_le_mul_left 2 power)
  have unitBound : n*budget ≤ budget*size :=
    (Nat.mul_le_mul_right budget (show n ≤ size by omega)).trans_eq (Nat.mul_comm _ _)
  change SccTableRun (initList SccTableHost input) _ (graphWord.length+1+(count.length+1)+(n^2+2*n+1)+
    (n*budget+1)+(output.length+1)) at all
  refine ⟨all.toEvalsTo, all.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccLabelTableClock,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_pow,Polynomial.eval_C,← show budget = sccTableRowClock.eval size from rfl]
  omega

end OnlineReachabilityPreservers
