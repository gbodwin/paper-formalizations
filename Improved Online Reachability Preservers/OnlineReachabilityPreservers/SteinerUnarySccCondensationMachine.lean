import OnlineReachabilityPreservers.SteinerUnarySccAdjacencyRowsMachine
import OnlineReachabilityPreservers.SteinerUnarySccGraphCrossingMachine
import OnlineReachabilityPreservers.SteinerUnarySccProjectedArcsMachine

/-! Prepare the exact directed quotient while preserving the original SCC data for lifting. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccCondensationSymbol := SteinerGraphSeedStartSymbol
private abbrev SccCondensationWord := List SccCondensationSymbol

/-- Use the crossing occurrences of the original directed graph. -/
def steinerUnarySccCondensationCrossings {n : ℕ} (graph : List (Fin n × Fin n)) :
    List ((Fin n × Fin n) × (Fin n × Fin n)) :=
  steinerUnarySccCrossingRecords (steinerUnarySccProjectionRecords graph graph)

/-- Deduplicate the projected crossing pairs using the source insertion order. -/
def steinerUnarySccCondensationRows {n : ℕ} (graph : List (Fin n × Fin n)) :
    List (Fin n × Fin n) :=
  (insertListWithChecks ((steinerUnarySccCondensationCrossings graph).map Prod.snd) []).1

/-- The exact directed adjacency is the list used by the source condensation pass. -/
theorem steinerUnarySccCondensationRows_source {n : ℕ} (graph : List (Fin n × Fin n)) :
    steinerUnarySccCondensationRows graph =
      (condensationListWithChecks (componentLabelTableWithWordWork graph (List.finRange n)).1 graph).1 := by
  let label := componentLabel graph.toFinset
  have table := (componentLabelTableWithWordWork_spec graph (List.finRange n) (List.nodup_finRange n) (by simp)).1
  have projected := (projectPairsWithChecks_spec label (List.finRange n) graph (by simp)).1
  have filterProjection (rows : List ((Fin n × Fin n) × (Fin n × Fin n))) :
      (steinerUnarySccCrossingRecords rows).map Prod.snd =
        (rows.map Prod.snd).filter (fun e => decide (e.1 ≠ e.2)) := by
    rw [List.filter_map]
    rfl
  unfold steinerUnarySccCondensationRows steinerUnarySccCondensationCrossings
  rw [filterProjection]
  simp only [steinerUnarySccProjectionRecords,List.map_map,Function.comp_def,
    condensationListWithChecks,table,projected,label]

/-- The table contains no repeated edge and has exactly the condensation's directed edge set. -/
theorem steinerUnarySccCondensationRows_exact {n : ℕ} (graph : List (Fin n × Fin n)) :
    (steinerUnarySccCondensationRows graph).Nodup ∧
      (steinerUnarySccCondensationRows graph).toFinset = condensation graph.toFinset := by
  rw [steinerUnarySccCondensationRows_source,
    (componentLabelTableWithWordWork_spec graph (List.finRange n) (List.nodup_finRange n) (by simp)).1]
  have exactRows := condensationListWithChecks_spec graph (List.finRange n) (by simp)
  exact ⟨exactRows.1,exactRows.2.1⟩

/-- The original graph is the only explicit graph input, followed by the opaque suffix. -/
def encodeSteinerUnarySccCondensation {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : SccCondensationWord) : SccCondensationWord :=
  encodeSteinerUnarySccGraphCrossing graph suffix

private abbrev SccCondensationBuild := steinerUnarySccGraphCrossingMachine
private abbrev SccCondensationExtract := steinerUnarySccProjectedArcsMachine
private abbrev SccCondensationDedupe := steinerUnarySccAdjacencyRowsMachine
private def sccCondensationDivider : SccCondensationSymbol := steinerGraphSeedEarlyDivider

private instance : DecidableEq SccCondensationSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccCondensationSymbol := SccCondensationBuild.Γk₀Fin
private instance : Fintype SccCondensationBuild.Λ := SccCondensationBuild.ΛFin
private instance : Fintype SccCondensationBuild.σ := SccCondensationBuild.σFin
private instance : Fintype SccCondensationExtract.Λ := SccCondensationExtract.ΛFin
private instance : Fintype SccCondensationExtract.σ := SccCondensationExtract.σFin
private instance : Fintype SccCondensationDedupe.Λ := SccCondensationDedupe.ΛFin
private instance : Fintype SccCondensationDedupe.σ := SccCondensationDedupe.σFin

private inductive SccCondensationTransfer where
  | reverseRecords | placeRecords | carryMarker | reversePairs | placePairs
  deriving DecidableEq

private instance : Fintype SccCondensationTransfer where
  elems := {.reverseRecords,.placeRecords,.carryMarker,.reversePairs,.placePairs}
  complete phase := by cases phase <;> decide

private inductive SccCondensationLabel where
  | build (state : SccCondensationBuild.Λ)
  | transfer (phase : SccCondensationTransfer)
  | markRecords
  | extract (state : SccCondensationExtract.Λ)
  | dedupe (state : SccCondensationDedupe.Λ)
  | finish
  deriving Fintype

private abbrev SccCondensationRegister :=
  Option SccCondensationSymbol × SccCondensationBuild.σ × SccCondensationExtract.σ × SccCondensationDedupe.σ
private abbrev SccCondensationCode :=
  StackMachineTag.Program (Fin 63) SccCondensationSymbol SccCondensationLabel SccCondensationRegister
private def sccCondensationInitial : SccCondensationRegister :=
  (none,SccCondensationBuild.initialState,SccCondensationExtract.initialState,SccCondensationDedupe.initialState)
private def sccCondensationRecord (seen : Option SccCondensationSymbol) : SccCondensationRegister :=
  (seen,sccCondensationInitial.2)
private def sccCondensationNext (label : SccCondensationLabel) : SccCondensationCode :=
  load (fun _ => sccCondensationInitial) (goto fun _ => label)

private def sccCondensationBuildTag : StackMachineTag SccCondensationSymbol SccCondensationSymbol
    SccCondensationBuild.Λ SccCondensationLabel SccCondensationBuild.σ SccCondensationRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,SccCondensationExtract.initialState,SccCondensationDedupe.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .build
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccCondensationExtractSlots : Fin 4 ↪ Fin 63 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 63 → ℕ) same)

private def sccCondensationExtractTag : StackMachineTag SccCondensationSymbol SccCondensationSymbol
    SccCondensationExtract.Λ SccCondensationLabel SccCondensationExtract.σ SccCondensationRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,SccCondensationBuild.initialState,r,SccCondensationDedupe.initialState)
  readRegister := fun r => r.2.2.1
  writeLabel := .extract
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccCondensationDedupeSlots : Fin 11 ↪ Fin 63 where
  toFun i := if i=2 then 61 else ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := by
    intro a b same
    change (if a=2 then (61 : Fin 63) else ⟨a.val,_⟩) =
      (if b=2 then 61 else ⟨b.val,_⟩) at same
    split at same <;> split at same
    all_goals
      have rank := congrArg (Fin.val : Fin 63 → ℕ) same
      try norm_num at rank
    all_goals first | exact Fin.ext rank | omega

private def sccCondensationDedupeTag : StackMachineTag SccCondensationSymbol SccCondensationSymbol
    SccCondensationDedupe.Λ SccCondensationLabel SccCondensationDedupe.σ SccCondensationRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,SccCondensationBuild.initialState,SccCondensationExtract.initialState,r)
  readRegister := fun r => r.2.2.2
  writeLabel := .dedupe
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccCondensationMove (source destination : Fin 63) (apart : source ≠ destination)
    (phase : SccCondensationTransfer) (after : SccCondensationLabel) :
    StackPrefixMove (Fin 63) SccCondensationSymbol SccCondensationLabel SccCondensationRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := none
  insert := []
  again := .transfer phase
  after := some after
  initial := sccCondensationInitial
  record := sccCondensationRecord
  read := Prod.fst
  read_record _ := rfl

private def sccCondensationPart : SccCondensationTransfer →
    StackPrefixMove (Fin 63) SccCondensationSymbol SccCondensationLabel SccCondensationRegister
  | .reverseRecords => sccCondensationMove 1 60 (by decide) .reverseRecords .markRecords
  | .placeRecords => sccCondensationMove 60 0 (by decide) .placeRecords (.extract SccCondensationExtract.main)
  | .carryMarker => sccCondensationMove 0 8 (by decide) .carryMarker (.transfer .reversePairs)
  | .reversePairs => sccCondensationMove 1 60 (by decide) .reversePairs (.transfer .placePairs)
  | .placePairs => sccCondensationMove 60 8 (by decide) .placePairs (.dedupe SccCondensationDedupe.main)

private def sccCondensationProgram : SccCondensationLabel → SccCondensationCode
  | .build state => sccCondensationBuildTag.returningStatement (.transfer .reverseRecords) (SccCondensationBuild.m state)
  | .transfer phase => (sccCondensationPart phase).code
  | .markRecords => push 0 (fun _ => sccCondensationDivider) (sccCondensationNext (.transfer .placeRecords))
  | .extract state => StackIndexEmbedding.statement sccCondensationExtractSlots
      (sccCondensationExtractTag.returningStatement (.transfer .carryMarker) (SccCondensationExtract.m state))
  | .dedupe state => StackIndexEmbedding.statement sccCondensationDedupeSlots
      (sccCondensationDedupeTag.returningStatement .finish (SccCondensationDedupe.m state))
  | .finish => pop 8 (fun _ _ => sccCondensationInitial) halt

/-- Compute the original graph's exact directed SCC quotient and retain the data needed to lift arcs. -/
abbrev steinerUnarySccCondensationMachine : FinTM2 where
  K := Fin 63
  k₀ := 52
  k₁ := 7
  Γ _ := SccCondensationSymbol
  Λ := SccCondensationLabel
  σ := SccCondensationRegister
  main := .build SccCondensationBuild.main
  initialState := sccCondensationInitial
  m := sccCondensationProgram

private abbrev SccCondensationHost := steinerUnarySccCondensationMachine
private abbrev SccCondensationTapes := Fin 63 → SccCondensationWord

private structure SccCondensationFields where
  input : SccCondensationWord := []
  rows : SccCondensationWord := []
  archive : SccCondensationWord := []
  edges : SccCondensationWord := []
  queue : SccCondensationWord := []
  table : SccCondensationWord := []
  graph : SccCondensationWord := []
  scratch : SccCondensationWord := []

private def sccCondensationTapes (f : SccCondensationFields) : SccCondensationTapes :=
  fun port => if port=0 then f.input else if port=1 then f.rows else if port=2 then f.archive else if port=7 then f.edges
    else if port=8 then f.queue else if port=52 then f.table else if port=53 then f.graph else if port=60 then f.scratch else []

private def sccCondensationCfg (label : Option SccCondensationLabel) (f : SccCondensationFields) : SccCondensationHost.Cfg :=
  ⟨label,sccCondensationInitial,sccCondensationTapes f⟩

private abbrev SccCondensationRun (first last : SccCondensationHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccCondensationHost.step first (some last) ticks

/-- Return the quotient on tape seven, the complete reversed crossing archive on tape two,
the component table and suffix on tape 52, and the reversed original graph on tape 53. -/
def steinerUnarySccCondensationHalted (edges archive table graph : SccCondensationWord) :
    steinerUnarySccCondensationMachine.Cfg :=
  sccCondensationCfg none {edges,archive,table,graph}

private def sccCondensationOne {first last : SccCondensationHost.Cfg}
    (step : SccCondensationHost.step first = some last) : SccCondensationRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def sccCondensationThen {first middle last : SccCondensationHost.Cfg} {x y : ℕ}
    (before : SccCondensationRun first middle x) (after : SccCondensationRun middle last y) :
    SccCondensationRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccCondensationSetInput (f : SccCondensationFields) (word : SccCondensationWord) :
    Function.update (sccCondensationTapes f) 0 word = sccCondensationTapes { f with input := word } := by
  funext port
  by_cases same : port=0 <;> simp [sccCondensationTapes,same]

private theorem sccCondensationSetRows (f : SccCondensationFields) (word : SccCondensationWord) :
    Function.update (sccCondensationTapes f) 1 word = sccCondensationTapes { f with rows := word } := by
  funext port
  by_cases same : port=1
  · subst port; rfl
  · simp [sccCondensationTapes,same]

private theorem sccCondensationSetQueue (f : SccCondensationFields) (word : SccCondensationWord) :
    Function.update (sccCondensationTapes f) 8 word = sccCondensationTapes { f with queue := word } := by
  funext port
  by_cases same : port=8
  · subst port; rfl
  · simp [sccCondensationTapes,same]

private theorem sccCondensationSetScratch (f : SccCondensationFields) (word : SccCondensationWord) :
    Function.update (sccCondensationTapes f) 60 word = sccCondensationTapes { f with scratch := word } := by
  funext port
  by_cases same : port=60
  · subst port; rfl
  · simp [sccCondensationTapes,same]

private noncomputable def sccCondensationRunBuild {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : SccCondensationWord) :
    let input := encodeSteinerUnarySccCondensation graph suffix
    let size := (encodeSteinerUnarySccCondensation graph []).length
    let rows := steinerUnarySccGraphCrossingAnswer graph
    let table := steinerUnarySccLabelTableAnswer graph++sccCondensationDivider::suffix
    let archived := (steinerUnaryOriginalLateGraph graph).reverse
    SccCondensationRun (initList SccCondensationHost input)
      (sccCondensationCfg (some (.transfer .reverseRecords)) {rows,table,graph := archived})
      (steinerUnarySccGraphCrossingClock.eval size) := by
  intro input size rows table archived
  let childStart := initList SccCondensationBuild input
  let childStop := steinerUnarySccGraphCrossingHalted rows table archived
  let mount := sccCondensationBuildTag.returningConfiguration (K := Fin 63) (.transfer .reverseRecords)
  have traced := sccCondensationBuildTag.evaluationReturning (.transfer .reverseRecords)
    (base := SccCondensationBuild.m) (host := sccCondensationProgram) (fun _ => rfl)
    (steinerUnarySccGraphCrossingMachine_run graph suffix)
  have entered : mount childStart = initList SccCondensationHost input := by
    apply congrArg (fun tapes : SccCondensationTapes =>
      (⟨some (.build SccCondensationBuild.main),sccCondensationInitial,tapes⟩ : SccCondensationHost.Cfg))
    funext port
    change (childStart.stk port).map id = if port=52 then input else []
    rw [List.map_id]
    rfl
  have returned : mount childStop = sccCondensationCfg (some (.transfer .reverseRecords))
      {rows,table,graph := archived} := by
    apply congrArg (fun tapes : SccCondensationTapes =>
      (⟨some (.transfer .reverseRecords),sccCondensationInitial,tapes⟩ : SccCondensationHost.Cfg))
    funext port
    change (childStop.stk port).map id = _
    rw [List.map_id]
    fin_cases port <;> rfl
  change SccCondensationRun (mount childStart) (mount childStop) (steinerUnarySccGraphCrossingClock.eval size) at traced
  rw [entered,returned] at traced
  exact traced

private def sccCondensationFrameRecords (rows table graph : SccCondensationWord) :
    SccCondensationRun (sccCondensationCfg (some (.transfer .reverseRecords)) {rows,table,graph})
      (sccCondensationCfg (some (.extract SccCondensationExtract.main))
        {input := rows++[sccCondensationDivider],table,graph}) (2*rows.length+3) := by
  let initial := sccCondensationTapes {rows,table,graph}
  have reverse := (sccCondensationPart .reverseRecords).runAll (host := sccCondensationProgram) rfl rows initial rfl rfl
  change SccCondensationRun (sccCondensationCfg (some (.transfer .reverseRecords)) {rows,table,graph})
    ⟨some .markRecords,sccCondensationInitial,
      Function.update (Function.update initial 60 ([]++rows.reverse++[])) 1 []⟩ (rows.length+1) at reverse
  simp only [initial,List.nil_append,List.append_nil,sccCondensationSetRows,sccCondensationSetScratch] at reverse
  have mark : SccCondensationRun (sccCondensationCfg (some .markRecords) {table,graph,scratch := rows.reverse})
      (sccCondensationCfg (some (.transfer .placeRecords))
        {input := [sccCondensationDivider],table,graph,scratch := rows.reverse}) 1 := by
    apply sccCondensationOne
    change some (⟨some (.transfer .placeRecords),sccCondensationInitial,
      Function.update (sccCondensationTapes {table,graph,scratch := rows.reverse}) 0 [sccCondensationDivider]⟩ :
        SccCondensationHost.Cfg) = _
    rw [sccCondensationSetInput]
    rfl
  let prepared : SccCondensationFields :=
    {input := [sccCondensationDivider],table,graph,scratch := rows.reverse}
  let tapes := sccCondensationTapes prepared
  have place := (sccCondensationPart .placeRecords).runAll (host := sccCondensationProgram) rfl rows.reverse tapes rfl rfl
  change SccCondensationRun (sccCondensationCfg (some (.transfer .placeRecords)) prepared)
    ⟨some (.extract SccCondensationExtract.main),sccCondensationInitial,
      Function.update (Function.update tapes 0 ([]++rows.reverse.reverse++[sccCondensationDivider])) 60 []⟩
    (rows.reverse.length+1) at place
  simp only [tapes,prepared,List.nil_append,List.reverse_reverse,List.length_reverse,
    sccCondensationSetInput,sccCondensationSetScratch] at place
  have run := sccCondensationThen (sccCondensationThen reverse mark) place
  have time : rows.length+1+1+(rows.length+1) = 2*rows.length+3 := by omega
  rw [time] at run
  exact run

private theorem sccCondensationExtractTapes (input rows archive table graph : SccCondensationWord)
    (tapes : Fin 4 → SccCondensationWord)
    (shape : ∀ i, tapes i = if i=0 then input else if i=1 then rows else if i=2 then archive else []) :
    StackIndexEmbedding.tapesAt sccCondensationExtractSlots (fun i => (tapes i).map id)
        (sccCondensationTapes {table,graph}) =
      sccCondensationTapes {input,rows,archive,table,graph} := by
  funext port
  by_cases mounted : ∃ i, sccCondensationExtractSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccCondensationExtractSlots i ≠ port := fun i eq => mounted ⟨i,eq⟩
    have inputFree : port ≠ 0 := (outside 0).symm
    have rowsFree : port ≠ 1 := (outside 1).symm
    have archiveFree : port ≠ 2 := (outside 2).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccCondensationTapes,inputFree,rowsFree,archiveFree,ite_false]

private noncomputable def sccCondensationRunExtract {n : ℕ} (records : List ((Fin n × Fin n) × (Fin n × Fin n)))
    (table graph : SccCondensationWord) :
    let word := encodeSteinerUnarySccProjectionRecords records
    let input := encodeSteinerUnarySccCrossingStream records []
    let reply := steinerUnarySccProjectedArcsAnswer records
    SccCondensationRun (sccCondensationCfg (some (.extract SccCondensationExtract.main)) {input,table,graph})
      (sccCondensationCfg (some (.transfer .carryMarker))
        {input := [sccCondensationDivider],rows := reply,archive := word.reverse,table,graph})
      (steinerUnarySccProjectedArcsClock.eval word.length) := by
  intro word input reply
  let first := initList SccCondensationExtract input
  let last := steinerUnarySccProjectedArcsHalted [sccCondensationDivider] reply word.reverse
  let extra := sccCondensationTapes {table,graph}
  let mount := StackIndexEmbedding.mountedReturn sccCondensationExtractSlots sccCondensationExtractTag
    (.transfer .carryMarker) extra
  have native := StackIndexEmbedding.mountedReturn_run sccCondensationExtractSlots sccCondensationExtractTag
    (.transfer .carryMarker) extra (base := SccCondensationExtract.m) (host := sccCondensationProgram) (fun _ => rfl)
    (steinerUnarySccProjectedArcsMachine_run records [])
  have entered : mount first = sccCondensationCfg (some (.extract SccCondensationExtract.main)) {input,table,graph} := by
    apply congrArg (fun tapes : SccCondensationTapes =>
      (⟨some (.extract SccCondensationExtract.main),sccCondensationInitial,tapes⟩ : SccCondensationHost.Cfg))
    apply sccCondensationExtractTapes
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccCondensationCfg (some (.transfer .carryMarker))
      {input := [sccCondensationDivider],rows := reply,archive := word.reverse,table,graph} := by
    apply congrArg (fun tapes : SccCondensationTapes =>
      (⟨some (.transfer .carryMarker),sccCondensationInitial,tapes⟩ : SccCondensationHost.Cfg))
    apply sccCondensationExtractTapes
    intro i
    fin_cases i <;> rfl
  change SccCondensationRun (mount first) (mount last) (steinerUnarySccProjectedArcsClock.eval word.length) at native
  rw [entered,returned] at native
  exact native

private def sccCondensationFramePairs (rows archive table graph : SccCondensationWord) :
    SccCondensationRun (sccCondensationCfg (some (.transfer .carryMarker))
      {input := [sccCondensationDivider],rows,archive,table,graph})
      (sccCondensationCfg (some (.dedupe SccCondensationDedupe.main))
        {queue := rows++[sccCondensationDivider],archive,table,graph}) (2*rows.length+4) := by
  let initial := sccCondensationTapes {input := [sccCondensationDivider],rows,archive,table,graph}
  have carried := (sccCondensationPart .carryMarker).runAll (host := sccCondensationProgram)
    rfl [sccCondensationDivider] initial rfl rfl
  change SccCondensationRun
    (sccCondensationCfg (some (.transfer .carryMarker)) {input := [sccCondensationDivider],rows,archive,table,graph})
    ⟨some (.transfer .reversePairs),sccCondensationInitial,
      Function.update (Function.update initial 8 [sccCondensationDivider]) 0 []⟩ 2 at carried
  simp only [initial,sccCondensationSetInput,sccCondensationSetQueue] at carried
  let withBoundary : SccCondensationFields := {rows,archive,queue := [sccCondensationDivider],table,graph}
  let tapes := sccCondensationTapes withBoundary
  have reversed := (sccCondensationPart .reversePairs).runAll (host := sccCondensationProgram) rfl rows tapes rfl rfl
  change SccCondensationRun (sccCondensationCfg (some (.transfer .reversePairs)) withBoundary)
    ⟨some (.transfer .placePairs),sccCondensationInitial,
      Function.update (Function.update tapes 60 ([]++rows.reverse++[])) 1 []⟩ (rows.length+1) at reversed
  simp only [tapes,withBoundary,List.nil_append,List.append_nil,sccCondensationSetScratch,sccCondensationSetRows] at reversed
  let prepared : SccCondensationFields := {archive,queue := [sccCondensationDivider],table,graph,scratch := rows.reverse}
  let placing := sccCondensationTapes prepared
  have placed := (sccCondensationPart .placePairs).runAll (host := sccCondensationProgram) rfl rows.reverse placing rfl rfl
  change SccCondensationRun (sccCondensationCfg (some (.transfer .placePairs)) prepared)
    ⟨some (.dedupe SccCondensationDedupe.main),sccCondensationInitial,
      Function.update (Function.update placing 8 ([]++rows.reverse.reverse++[sccCondensationDivider])) 60 []⟩
      (rows.reverse.length+1) at placed
  simp only [placing,prepared,List.nil_append,List.reverse_reverse,List.length_reverse,
    sccCondensationSetQueue,sccCondensationSetScratch] at placed
  have run := sccCondensationThen (sccCondensationThen carried reversed) placed
  have time : 2+(rows.length+1)+(rows.length+1) = 2*rows.length+4 := by omega
  rw [time] at run
  exact run

private theorem sccCondensationDedupeTapes (edges queue archive table graph : SccCondensationWord)
    (tapes : Fin 11 → SccCondensationWord)
    (shape : ∀ i, tapes i = if i=7 then edges else if i=8 then queue else []) :
    StackIndexEmbedding.tapesAt sccCondensationDedupeSlots (fun i => (tapes i).map id)
        (sccCondensationTapes {archive,table,graph}) =
      sccCondensationTapes {edges,queue,archive,table,graph} := by
  funext port
  by_cases mounted : ∃ i, sccCondensationDedupeSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccCondensationDedupeSlots i ≠ port := fun i eq => mounted ⟨i,eq⟩
    have edgesFree : port ≠ 7 := (outside 7).symm
    have queueFree : port ≠ 8 := (outside 8).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccCondensationTapes,edgesFree,queueFree,ite_false]

private noncomputable def sccCondensationRunDedupe {n : ℕ} (rows : List (Fin n × Fin n))
    (archive table graph : SccCondensationWord) :
    let input := encodeSteinerUnarySccAdjacencyRows rows []
    let size := (encodeSteinerUnaryCutRowStream rows).length
    let edges := steinerUnarySccAdjacencyRowsAnswer rows
    SccCondensationRun (sccCondensationCfg (some (.dedupe SccCondensationDedupe.main)) {queue := input,archive,table,graph})
      (steinerUnarySccCondensationHalted edges archive table graph) (steinerUnarySccAdjacencyRowsClock.eval size+1) := by
  intro input size edges
  let first := initList SccCondensationDedupe input
  let last := steinerUnarySccAdjacencyRowsHalted [sccCondensationDivider] edges
  let extra := sccCondensationTapes {archive,table,graph}
  let mount := StackIndexEmbedding.mountedReturn sccCondensationDedupeSlots sccCondensationDedupeTag .finish extra
  have native := StackIndexEmbedding.mountedReturn_run sccCondensationDedupeSlots sccCondensationDedupeTag .finish extra
    (base := SccCondensationDedupe.m) (host := sccCondensationProgram) (fun _ => rfl)
    (steinerUnarySccAdjacencyRowsMachine_run rows [])
  have entered : mount first =
      sccCondensationCfg (some (.dedupe SccCondensationDedupe.main)) {queue := input,archive,table,graph} := by
    apply congrArg (fun tapes : SccCondensationTapes =>
      (⟨some (.dedupe SccCondensationDedupe.main),sccCondensationInitial,tapes⟩ : SccCondensationHost.Cfg))
    apply sccCondensationDedupeTapes
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccCondensationCfg (some .finish)
      {edges,queue := [sccCondensationDivider],archive,table,graph} := by
    apply congrArg (fun tapes : SccCondensationTapes =>
      (⟨some .finish,sccCondensationInitial,tapes⟩ : SccCondensationHost.Cfg))
    apply sccCondensationDedupeTapes
    intro i
    fin_cases i <;> rfl
  change SccCondensationRun (mount first) (mount last) (steinerUnarySccAdjacencyRowsClock.eval size) at native
  rw [entered,returned] at native
  have finish : SccCondensationRun (sccCondensationCfg (some .finish)
      {edges,queue := [sccCondensationDivider],archive,table,graph})
      (steinerUnarySccCondensationHalted edges archive table graph) 1 := by
    apply sccCondensationOne
    change some (⟨none,sccCondensationInitial,Function.update
      (sccCondensationTapes {edges,queue := [sccCondensationDivider],archive,table,graph}) 8 []⟩ :
      SccCondensationHost.Cfg) = _
    rw [sccCondensationSetQueue]
    rfl
  exact sccCondensationThen native finish

private theorem sccCondensationProjectedLength {n : ℕ} (records : List ((Fin n × Fin n) × (Fin n × Fin n))) :
    (steinerUnarySccProjectedArcsAnswer records).length ≤
      (encodeSteinerUnarySccProjectionRecords records).length := by
  induction records with
  | nil => exact Nat.le_refl _
  | cons row rest induction =>
    rcases row with ⟨arc,projected⟩
    have front : steinerUnarySccProjectedArcsAnswer ((arc,projected)::rest) =
        encodeSteinerUnaryCutRowStream [projected]++steinerUnarySccProjectedArcsAnswer rest := by
      unfold steinerUnarySccProjectedArcsAnswer encodeSteinerUnaryCutRowStream
      rw [List.map_cons,List.map_cons,show steinerUnaryArcValues projected::(rest.map Prod.snd).map steinerUnaryArcValues =
        [steinerUnaryArcValues projected]++(rest.map Prod.snd).map steinerUnaryArcValues from rfl,
        encodeSteinerUnaryArcRows_append,List.map_append]
      rfl
    rw [front]
    change (encodeSteinerUnaryCutRowStream [projected]++steinerUnarySccProjectedArcsAnswer rest).length ≤
      ((encodeSteinerUnaryCutRowStream [arc]++encodeSteinerUnaryCutRowStream [projected])++
        encodeSteinerUnarySccProjectionRecords rest).length
    simp only [List.length_append]
    omega

private theorem sccCondensationClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- The original-graph projection is followed by linear framing and native adjacency deduplication. -/
noncomputable def steinerUnarySccCondensationClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let R := X+Polynomial.C 2*X^2
  steinerUnarySccGraphCrossingClock+steinerUnarySccAdjacencyRowsClock.comp R+Polynomial.C 7*R+Polynomial.C 10

set_option maxHeartbeats 1300000 in
/-- Compute the exact source condensation list from one original graph,
keeping its full crossing archive, component table, and original graph. -/
noncomputable def steinerUnarySccCondensationMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : SccCondensationWord) :
    let input := encodeSteinerUnarySccCondensation graph suffix
    let size := (encodeSteinerUnarySccCondensation graph []).length
    let edges := encodeSteinerUnaryCutRowStream (steinerUnarySccCondensationRows graph)
    let archive := (steinerUnarySccGraphCrossingAnswer graph).reverse
    let table := steinerUnarySccLabelTableAnswer graph++sccCondensationDivider::suffix
    SccCondensationRun (initList steinerUnarySccCondensationMachine input)
      (steinerUnarySccCondensationHalted edges archive table (steinerUnaryOriginalLateGraph graph).reverse)
      (steinerUnarySccCondensationClock.eval size) := by
  intro input size edges archive table
  let crossing := steinerUnarySccCondensationCrossings graph
  let raw := encodeSteinerUnarySccProjectionRecords crossing
  let pairs := crossing.map Prod.snd
  let word := encodeSteinerUnaryCutRowStream pairs
  let original := (steinerUnaryOriginalLateGraph graph).reverse
  have built := sccCondensationRunBuild graph suffix
  have framed := sccCondensationFrameRecords raw table original
  have extracted := sccCondensationRunExtract crossing table original
  have ready := sccCondensationFramePairs word archive table original
  have deduped := sccCondensationRunDedupe pairs archive table original
  have run := sccCondensationThen (sccCondensationThen (sccCondensationThen (sccCondensationThen built framed) extracted)
    ready) deduped
  have rawBound : raw.length ≤ size+2*size^2 := steinerUnarySccGraphCrossingAnswer_length_le graph
  have projectedBound : word.length ≤ raw.length := sccCondensationProjectedLength crossing
  have membership := sccCondensationClockMono steinerUnarySccAdjacencyRowsClock (projectedBound.trans rawBound)
  change steinerUnarySccAdjacencyRowsClock.eval word.length ≤
    steinerUnarySccAdjacencyRowsClock.eval (size+2*size^2) at membership
  change SccCondensationRun (initList SccCondensationHost input)
    (steinerUnarySccCondensationHalted edges archive table original)
    (steinerUnarySccGraphCrossingClock.eval size+(2*raw.length+3)+steinerUnarySccProjectedArcsClock.eval raw.length+
      (2*word.length+4)+(steinerUnarySccAdjacencyRowsClock.eval word.length+1)) at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccCondensationClock,steinerUnarySccProjectedArcsClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp]
  omega

end OnlineReachabilityPreservers
