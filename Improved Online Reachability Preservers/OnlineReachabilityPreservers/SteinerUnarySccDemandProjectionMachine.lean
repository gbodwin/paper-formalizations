import OnlineReachabilityPreservers.SteinerUnarySccProjectedArcsMachine

/-! Project chronological demands with the component table already built for the graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev DemandProjectionArc (n : ℕ) := Fin n × Fin n
private abbrev DemandProjectionSymbol := SteinerGraphSeedStartSymbol
private abbrev DemandProjectionWord := List DemandProjectionSymbol
private abbrev DemandProjectionRecords := steinerUnarySccProjectionStreamMachine
private abbrev DemandProjectionPairs := steinerUnarySccProjectedArcsMachine
private def demandProjectionDivider : DemandProjectionSymbol := steinerGraphSeedEarlyDivider

private instance : DecidableEq DemandProjectionSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype DemandProjectionSymbol := DemandProjectionRecords.Γk₀Fin
private instance : Fintype DemandProjectionRecords.Λ := DemandProjectionRecords.ΛFin
private instance : Fintype DemandProjectionRecords.σ := DemandProjectionRecords.σFin
private instance : Fintype DemandProjectionPairs.Λ := DemandProjectionPairs.ΛFin
private instance : Fintype DemandProjectionPairs.σ := DemandProjectionPairs.σFin

private inductive DemandProjectionLabel where
  | move (records restore : Bool)
  | mark (records : Bool)
  | project (state : DemandProjectionRecords.Λ)
  | extract (state : DemandProjectionPairs.Λ)
  | finish
  deriving Fintype

private abbrev DemandProjectionRegister := Option DemandProjectionSymbol × DemandProjectionRecords.σ × DemandProjectionPairs.σ
private abbrev DemandProjectionCode := StackMachineTag.Program (Fin 17) DemandProjectionSymbol DemandProjectionLabel DemandProjectionRegister
private def demandProjectionInitial : DemandProjectionRegister :=
  (none,DemandProjectionRecords.initialState,DemandProjectionPairs.initialState)
private def demandProjectionRecord (seen : Option DemandProjectionSymbol) : DemandProjectionRegister := (seen,demandProjectionInitial.2)

private def demandProjectionMoveSource (records : Bool) : Fin 17 := if records then 1 else 13
private def demandProjectionMoveTarget (records : Bool) : Fin 17 := if records then 14 else 0

private def demandProjectionTransfer (records restore : Bool) :
    StackPrefixMove (Fin 17) DemandProjectionSymbol DemandProjectionLabel DemandProjectionRegister where
  source := if restore then 12 else demandProjectionMoveSource records
  destination := if restore then demandProjectionMoveTarget records else 12
  apart := by cases records <;> cases restore <;> decide
  delimiter := none
  insert := []
  again := .move records restore
  after := some (if restore then
    if records then .extract DemandProjectionPairs.main else .project DemandProjectionRecords.main
    else .mark records)
  initial := demandProjectionInitial
  record := demandProjectionRecord
  read := Prod.fst
  read_record _ := rfl

private def demandProjectionRecordsSlots : Fin 12 ↪ Fin 17 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 17 → ℕ) eq)

private def demandProjectionPairsPorts (p : Fin 4) : Fin 17 := ![14,13,15,16] p
private def demandProjectionPairsSlots : Fin 4 ↪ Fin 17 where
  toFun := demandProjectionPairsPorts
  inj' := by
    change ∀ a b : Fin 4, demandProjectionPairsPorts a=demandProjectionPairsPorts b → a=b
    decide

private def demandProjectionRecordsTag : StackMachineTag DemandProjectionSymbol DemandProjectionSymbol
    DemandProjectionRecords.Λ DemandProjectionLabel DemandProjectionRecords.σ DemandProjectionRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,s,DemandProjectionPairs.initialState)
  readRegister := fun s => s.2.1
  writeLabel := .project
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def demandProjectionPairsTag : StackMachineTag DemandProjectionSymbol DemandProjectionSymbol
    DemandProjectionPairs.Λ DemandProjectionLabel DemandProjectionPairs.σ DemandProjectionRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,DemandProjectionRecords.initialState,s)
  readRegister := fun s => s.2.2
  writeLabel := .extract
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def demandProjectionProgram : DemandProjectionLabel → DemandProjectionCode
  | .move records restore => (demandProjectionTransfer records restore).code
  | .mark records => push (demandProjectionMoveTarget records) (fun _ => demandProjectionDivider) (goto fun _ => .move records true)
  | .project state => StackIndexEmbedding.statement demandProjectionRecordsSlots <|
      demandProjectionRecordsTag.returningStatement (.move true false) (DemandProjectionRecords.m state)
  | .extract state => StackIndexEmbedding.statement demandProjectionPairsSlots <|
      demandProjectionPairsTag.returningStatement .finish (DemandProjectionPairs.m state)
  | .finish => pop 14 (fun _ _ => demandProjectionInitial) halt

/-- Project both endpoints of every demand, preserving order, repeats, and diagonals. -/
abbrev steinerUnarySccDemandProjectionMachine : FinTM2 where
  K := Fin 17
  k₀ := 13
  k₁ := 13
  Γ _ := DemandProjectionSymbol
  Λ := DemandProjectionLabel
  σ := DemandProjectionRegister
  m := demandProjectionProgram
  main := .move false false
  initialState := demandProjectionInitial

private abbrev DemandProjectionHost := steinerUnarySccDemandProjectionMachine
private abbrev DemandProjectionTapes := Fin 17 → DemandProjectionWord
private structure DemandProjectionFields where
  table : DemandProjectionWord := []
  records : DemandProjectionWord := []
  reversed : DemandProjectionWord := []
  demands : DemandProjectionWord := []
  queue : DemandProjectionWord := []
  archive : DemandProjectionWord := []

private def demandProjectionTapes (f : DemandProjectionFields) : DemandProjectionTapes := fun p =>
  if p=0 then f.table else if p=1 then f.records else if p=12 then f.reversed else if p=13 then f.demands
    else if p=14 then f.queue else if p=15 then f.archive else []
private def demandProjectionCfg (label : Option DemandProjectionLabel) (f : DemandProjectionFields) : DemandProjectionHost.Cfg :=
  ⟨label,demandProjectionInitial,demandProjectionTapes f⟩
private abbrev DemandProjectionRun (first last : DemandProjectionHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime DemandProjectionHost.step first (some last) ticks

/-- The exact label table with its suffix and the bare demands enter on separate tapes. -/
def steinerUnarySccDemandProjectionStart (table demands : DemandProjectionWord) : DemandProjectionHost.Cfg :=
  demandProjectionCfg (some (.move false false)) {table,demands}

/-- Save both directed endpoints of each projected demand and the complete reversed record archive. -/
def steinerUnarySccDemandProjectionHalted (table demands archive : DemandProjectionWord) : DemandProjectionHost.Cfg :=
  demandProjectionCfg none {table,demands,archive}

/-- Project the original list through the canonical component labels without deduplication. -/
def steinerUnarySccProjectedDemandRows {n : ℕ} (graph demands : List (DemandProjectionArc n)) : List (DemandProjectionArc n) :=
  (steinerUnarySccProjectionRecords graph demands).map Prod.snd

/-- The projected demand sequence is the paper's component-label map in arrival order. -/
theorem steinerUnarySccProjectedDemandRows_eq {n : ℕ} (graph demands : List (DemandProjectionArc n)) :
    steinerUnarySccProjectedDemandRows graph demands =
      demands.map (fun d => (componentLabel graph.toFinset d.1,componentLabel graph.toFinset d.2)) := by
  simp only [steinerUnarySccProjectedDemandRows,steinerUnarySccProjectionRecords,List.map_map,Function.comp_def]

private def demandProjectionOne {first last : DemandProjectionHost.Cfg} (step : DemandProjectionHost.step first=some last) :
    DemandProjectionRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def demandProjectionThen {first middle last : DemandProjectionHost.Cfg} {x y : ℕ}
    (before : DemandProjectionRun first middle x) (after : DemandProjectionRun middle last y) :
    DemandProjectionRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def demandProjectionSetInput (records : Bool) (f : DemandProjectionFields) (word : DemandProjectionWord) : DemandProjectionFields :=
  if records then {f with records := word} else {f with demands := word}
private def demandProjectionSetDestination (records : Bool) (f : DemandProjectionFields) (word : DemandProjectionWord) : DemandProjectionFields :=
  if records then {f with queue := word} else {f with table := word}

private theorem demandProjectionInputUpdate (records : Bool) (f : DemandProjectionFields) (word : DemandProjectionWord) :
    Function.update (demandProjectionTapes f) (demandProjectionMoveSource records) word=
      demandProjectionTapes (demandProjectionSetInput records f word) := by
  funext p
  cases records <;> fin_cases p <;> rfl

private theorem demandProjectionDestinationUpdate (records : Bool) (f : DemandProjectionFields) (word : DemandProjectionWord) :
    Function.update (demandProjectionTapes f) (demandProjectionMoveTarget records) word=
      demandProjectionTapes (demandProjectionSetDestination records f word) := by
  funext p
  cases records <;> fin_cases p <;> rfl

private theorem demandProjectionScratchUpdate (f : DemandProjectionFields) (word : DemandProjectionWord) :
    Function.update (demandProjectionTapes f) 12 word=demandProjectionTapes {f with reversed := word} := by
  funext p
  fin_cases p <;> rfl

private def demandProjectionFrame (records : Bool) (f : DemandProjectionFields) (word base : DemandProjectionWord) :
    let fields := demandProjectionSetDestination records (demandProjectionSetInput records {f with reversed := []} word) base
    let resume := if records then DemandProjectionLabel.extract DemandProjectionPairs.main else .project DemandProjectionRecords.main
    DemandProjectionRun (demandProjectionCfg (some (.move records false)) fields)
      (demandProjectionCfg (some resume)
        (demandProjectionSetDestination records (demandProjectionSetInput records {f with reversed := []} [])
          (word++demandProjectionDivider::base))) (2*word.length+3) := by
  intro fields resume
  let mid := demandProjectionSetDestination records (demandProjectionSetInput records {f with reversed := word.reverse} []) base
  let marked := demandProjectionSetDestination records mid (demandProjectionDivider::base)
  have stash := (demandProjectionTransfer records false).runAll (host := demandProjectionProgram) rfl word (demandProjectionTapes fields)
    (by cases records <;> rfl) rfl
  change DemandProjectionRun (demandProjectionCfg (some (.move records false)) fields)
    ⟨some (.mark records),demandProjectionInitial,Function.update
      (Function.update (demandProjectionTapes fields) 12 ([]++word.reverse++
        demandProjectionTapes fields (demandProjectionTransfer records false).destination)) (demandProjectionMoveSource records) []⟩
    (word.length+1) at stash
  have blank : demandProjectionTapes fields (demandProjectionTransfer records false).destination=[] := by cases records <;> rfl
  simp only [blank,List.nil_append,List.append_nil,demandProjectionScratchUpdate,demandProjectionInputUpdate] at stash
  have stashShape : demandProjectionSetInput records {fields with reversed := word.reverse} []=mid := by cases records <;> rfl
  rw [stashShape] at stash
  have mark : DemandProjectionRun (demandProjectionCfg (some (.mark records)) mid)
      (demandProjectionCfg (some (.move records true)) marked) 1 := by
    apply demandProjectionOne
    change some (⟨some (.move records true),demandProjectionInitial,Function.update (demandProjectionTapes mid)
      (demandProjectionMoveTarget records) (demandProjectionDivider::demandProjectionTapes mid (demandProjectionMoveTarget records))⟩ :
      DemandProjectionHost.Cfg)=_
    rw [demandProjectionDestinationUpdate]
    cases records <;> rfl
  have restore := (demandProjectionTransfer records true).runAll (host := demandProjectionProgram) rfl word.reverse
    (demandProjectionTapes marked) (by cases records <;> rfl) rfl
  change DemandProjectionRun (demandProjectionCfg (some (.move records true)) marked)
    ⟨some resume,demandProjectionInitial,Function.update (Function.update (demandProjectionTapes marked) (demandProjectionMoveTarget records)
      ([]++word.reverse.reverse++demandProjectionTapes marked (demandProjectionMoveTarget records))) 12 []⟩ (word.reverse.length+1) at restore
  have markedWord : demandProjectionTapes marked (demandProjectionMoveTarget records)=demandProjectionDivider::base := by
    cases records <;> rfl
  simp only [markedWord,List.nil_append,List.reverse_reverse,List.length_reverse,demandProjectionDestinationUpdate,demandProjectionScratchUpdate] at restore
  have all := demandProjectionThen (demandProjectionThen stash mark) restore
  have shape : {demandProjectionSetDestination records marked (word++demandProjectionDivider::base) with reversed := []} =
      demandProjectionSetDestination records (demandProjectionSetInput records {f with reversed := []} [])
        (word++demandProjectionDivider::base) := by cases records <;> rfl
  rw [shape] at all
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem demandProjectionRecordsTapes (f : DemandProjectionFields) (t : Fin 12 → DemandProjectionWord)
    (atSlots : ∀ i, t i=demandProjectionTapes f (demandProjectionRecordsSlots i)) :
    StackIndexEmbedding.tapesAt demandProjectionRecordsSlots (fun i => (t i).map id)
      (demandProjectionTapes {f with table := [],records := []})=demandProjectionTapes f := by
  funext p
  by_cases low : p.val<12
  · let i : Fin 12 := ⟨p.val,low⟩
    have same : demandProjectionRecordsSlots i=p := Fin.ext rfl
    rw [←same,StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 12) : demandProjectionRecordsSlots i≠p := by
      intro same
      apply low
      rw [←same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [demandProjectionTapes,show p≠0 from (outside 0).symm,show p≠1 from (outside 1).symm,ite_false]

private noncomputable def demandProjectionRunRecords {n : ℕ} (graph demands : List (DemandProjectionArc n))
    (suffix : DemandProjectionWord) :
    let input := encodeSteinerUnarySccProjectionStream graph demands suffix
    let table := steinerUnarySccLabelTableAnswer graph++demandProjectionDivider::suffix
    let rows := steinerUnarySccProjectionStreamAnswer graph demands
    DemandProjectionRun (demandProjectionCfg (some (.project DemandProjectionRecords.main)) {table := input})
      (demandProjectionCfg (some (.move true false)) {table,records := rows})
      (steinerUnarySccProjectionStreamClock.eval (encodeSteinerUnarySccProjectionStream graph demands []).length) := by
  intro input table rows
  let first := initList DemandProjectionRecords input
  let last := steinerUnarySccProjectionStreamHalted table rows
  let extra := demandProjectionTapes {}
  let next := DemandProjectionLabel.move true false
  let mount := StackIndexEmbedding.mountedReturn demandProjectionRecordsSlots demandProjectionRecordsTag next extra
  have child := StackIndexEmbedding.mountedReturn_run demandProjectionRecordsSlots demandProjectionRecordsTag next extra
    (base := DemandProjectionRecords.m) (host := demandProjectionProgram) (fun _ => rfl)
    (steinerUnarySccProjectionStreamMachine_run graph demands suffix)
  have entered : mount first = demandProjectionCfg (some (.project DemandProjectionRecords.main)) {table := input} := by
    apply congrArg (fun t : DemandProjectionTapes =>
      (⟨some (.project DemandProjectionRecords.main),demandProjectionInitial,t⟩ : DemandProjectionHost.Cfg))
    apply demandProjectionRecordsTapes {table := input} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = demandProjectionCfg (some next) {table,records := rows} := by
    apply congrArg (fun t : DemandProjectionTapes => (⟨some next,demandProjectionInitial,t⟩ : DemandProjectionHost.Cfg))
    apply demandProjectionRecordsTapes {table,records := rows} last.stk
    intro i
    fin_cases i <;> rfl
  change DemandProjectionRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private theorem demandProjectionPairsTapes (f : DemandProjectionFields) (t : Fin 4 → DemandProjectionWord)
    (atSlots : ∀ i, t i=demandProjectionTapes f (demandProjectionPairsSlots i)) :
    StackIndexEmbedding.tapesAt demandProjectionPairsSlots (fun i => (t i).map id)
      (demandProjectionTapes {f with queue := [],demands := [],archive := []})=demandProjectionTapes f := by
  funext p
  by_cases used : ∃ i, demandProjectionPairsSlots i=p
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 4) : demandProjectionPairsSlots i≠p := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [demandProjectionTapes,show p≠14 from (outside 0).symm,show p≠13 from (outside 1).symm,
      show p≠15 from (outside 2).symm,ite_false]

private noncomputable def demandProjectionRunPairs {n : ℕ} (graph demands : List (DemandProjectionArc n))
    (table : DemandProjectionWord) :
    let rows := steinerUnarySccProjectionStreamAnswer graph demands
    let input := rows++[demandProjectionDivider]
    let output := encodeSteinerUnaryCutRowStream (steinerUnarySccProjectedDemandRows graph demands)
    DemandProjectionRun (demandProjectionCfg (some (.extract DemandProjectionPairs.main)) {table,queue := input})
      (demandProjectionCfg (some .finish) {table,demands := output,queue := [demandProjectionDivider],archive := rows.reverse})
      (steinerUnarySccProjectedArcsClock.eval rows.length) := by
  intro rows input output
  let pairs := steinerUnarySccProjectionRecords graph demands
  let first := initList DemandProjectionPairs input
  let last := steinerUnarySccProjectedArcsHalted [demandProjectionDivider] output rows.reverse
  let extra := demandProjectionTapes {table}
  let mount := StackIndexEmbedding.mountedReturn demandProjectionPairsSlots demandProjectionPairsTag .finish extra
  have child := StackIndexEmbedding.mountedReturn_run demandProjectionPairsSlots demandProjectionPairsTag .finish extra
    (base := DemandProjectionPairs.m) (host := demandProjectionProgram) (fun _ => rfl)
    (steinerUnarySccProjectedArcsMachine_run pairs [])
  have entered : mount first = demandProjectionCfg (some (.extract DemandProjectionPairs.main)) {table,queue := input} := by
    apply congrArg (fun t : DemandProjectionTapes =>
      (⟨some (.extract DemandProjectionPairs.main),demandProjectionInitial,t⟩ : DemandProjectionHost.Cfg))
    apply demandProjectionPairsTapes {table,queue := input} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = demandProjectionCfg (some .finish) {table,demands := output,queue := [demandProjectionDivider],archive := rows.reverse} := by
    apply congrArg (fun t : DemandProjectionTapes => (⟨some .finish,demandProjectionInitial,t⟩ : DemandProjectionHost.Cfg))
    apply demandProjectionPairsTapes {table,demands := output,queue := [demandProjectionDivider],archive := rows.reverse} last.stk
    intro i
    fin_cases i <;> rfl
  change DemandProjectionRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private theorem demandProjectionRowCons {n : ℕ} (row : DemandProjectionArc n) (rest : List (DemandProjectionArc n)) :
    encodeSteinerUnaryCutRowStream (row::rest)=encodeSteinerUnaryCutRowStream [row]++encodeSteinerUnaryCutRowStream rest := by
  unfold encodeSteinerUnaryCutRowStream
  rw [show (row::rest).map steinerUnaryArcValues=[steinerUnaryArcValues row]++rest.map steinerUnaryArcValues from rfl,
    encodeSteinerUnaryArcRows_append,List.map_append]
  rfl

private theorem demandProjectionOneRowLength {n : ℕ} (row : DemandProjectionArc n) :
    (encodeSteinerUnaryCutRowStream [row]).length=row.1.val+row.2.val+2 := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
    List.map_nil,show encodeSteinerUnaryArcRows []=[] from rfl,List.length_map,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega

private theorem demandProjectionCount {n : ℕ} (rows : List (DemandProjectionArc n)) :
    rows.length≤(encodeSteinerUnaryCutRowStream rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rest ih => rw [List.length_cons,demandProjectionRowCons,List.length_append,demandProjectionOneRowLength]; omega

private theorem demandProjectionRecordsLength {n : ℕ} (graph demands : List (DemandProjectionArc n)) :
    (steinerUnarySccProjectionStreamAnswer graph demands).length≤(encodeSteinerUnaryCutRowStream demands).length+2*n*demands.length := by
  induction demands with
  | nil => rfl
  | cons d rest ih =>
    let left := componentLabel graph.toFinset d.1
    let right := componentLabel graph.toFinset d.2
    change (encodeSteinerUnaryCutRowStream [d]++encodeSteinerUnaryCutRowStream [(left,right)]++
      steinerUnarySccProjectionStreamAnswer graph rest).length≤_
    rw [demandProjectionRowCons d rest,List.length_cons,Nat.mul_succ]
    simp only [List.length_append,demandProjectionOneRowLength]
    have u := left.isLt
    have v := right.isLt
    omega

/-- Bound the complete projection and the extraction of the directed demand rows. -/
noncomputable def steinerUnarySccDemandProjectionClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnarySccProjectionStreamClock.comp (X+Polynomial.C 2)+Polynomial.C 10*X^2+Polynomial.C 7*X+Polynomial.C 9

/-- With the shared canonical table, return every projected demand without changing the suffix. -/
noncomputable def steinerUnarySccDemandProjectionMachine_run {n : ℕ} (graph demands : List (DemandProjectionArc n))
    (suffix : DemandProjectionWord) :
    let labels := steinerUnarySccLabelTableAnswer graph
    let table := labels++demandProjectionDivider::suffix
    let pairs := encodeSteinerUnaryCutRowStream demands
    let records := steinerUnarySccProjectionStreamAnswer graph demands
    let answer := encodeSteinerUnaryCutRowStream (steinerUnarySccProjectedDemandRows graph demands)
    let size := pairs.length+labels.length
    DemandProjectionRun (steinerUnarySccDemandProjectionStart table pairs)
      (steinerUnarySccDemandProjectionHalted table answer records.reverse) (steinerUnarySccDemandProjectionClock.eval size) := by
  intro labels table pairs records answer size
  have frame := demandProjectionFrame false {} pairs table
  have project := demandProjectionRunRecords graph demands suffix
  have pass := demandProjectionFrame true {table} records []
  have extract := demandProjectionRunPairs graph demands table
  have finish : DemandProjectionRun (demandProjectionCfg (some .finish) {table,demands := answer,queue := [demandProjectionDivider],archive := records.reverse})
      (steinerUnarySccDemandProjectionHalted table answer records.reverse) 1 := by
    apply demandProjectionOne
    change some (⟨none,demandProjectionInitial,Function.update
      (demandProjectionTapes {table,demands := answer,queue := [demandProjectionDivider],archive := records.reverse})
      (demandProjectionMoveTarget true) []⟩ : DemandProjectionHost.Cfg)=_
    rw [demandProjectionDestinationUpdate]
    rfl
  have all := demandProjectionThen (demandProjectionThen (demandProjectionThen (demandProjectionThen frame project) pass) extract) finish
  have projectedSize : (encodeSteinerUnarySccProjectionStream graph demands []).length=size+2 := by
    simp only [size,encodeSteinerUnarySccProjectionStream,List.length_append,List.length_cons,List.length_nil,pairs,labels]
    omega
  have width : n≤labels.length := by
    have count := demandProjectionCount ((List.finRange n).map (fun v => (v,componentLabel graph.toFinset v)))
    change n≤(encodeSteinerUnaryCutRowStream ((List.finRange n).map (fun v => (v,componentLabel graph.toFinset v)))).length
    simpa only [List.length_map,List.length_finRange] using count
  have nFits : n≤size := by dsimp only [size]; omega
  have count : demands.length≤pairs.length := demandProjectionCount demands
  have pairFits : pairs.length≤size := by dsimp only [size]; omega
  have extra : 2*n*demands.length≤2*size^2 := by
    have fits := Nat.mul_le_mul (Nat.mul_le_mul_left 2 nFits) (count.trans pairFits)
    exact fits.trans_eq (by ring)
  have expanded : records.length≤pairs.length+2*n*demands.length := demandProjectionRecordsLength graph demands
  have recordsFit : records.length≤pairs.length+2*size^2 := by omega
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change 2*pairs.length+3+steinerUnarySccProjectionStreamClock.eval (encodeSteinerUnarySccProjectionStream graph demands []).length+
    (2*records.length+3)+steinerUnarySccProjectedArcsClock.eval records.length+1≤_
  simp only [steinerUnarySccDemandProjectionClock,steinerUnarySccProjectedArcsClock,Polynomial.eval_add,Polynomial.eval_comp,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,projectedSize]
  omega

end OnlineReachabilityPreservers
