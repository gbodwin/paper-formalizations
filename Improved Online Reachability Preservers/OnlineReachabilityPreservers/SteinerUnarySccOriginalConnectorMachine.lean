import OnlineReachabilityPreservers.SteinerUnarySccConnectorGraphMachine

/-! Build the label table and both connector tree families from one original graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccOriginalConnectorSymbol := SteinerGraphSeedStartSymbol
private abbrev SccOriginalConnectorWord := List SccOriginalConnectorSymbol
private abbrev SccOriginalConnectorLabels := steinerUnarySccLabelTableMachine
private abbrev SccOriginalConnectorTrees := steinerUnarySccConnectorGraphMachine
private def sccOriginalConnectorDivider : SccOriginalConnectorSymbol := steinerGraphSeedEarlyDivider

private instance : DecidableEq SccOriginalConnectorSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccOriginalConnectorSymbol := SccOriginalConnectorLabels.Γk₀Fin
private instance : Fintype SccOriginalConnectorLabels.Λ := SccOriginalConnectorLabels.ΛFin
private instance : Fintype SccOriginalConnectorLabels.σ := SccOriginalConnectorLabels.σFin
private instance : Fintype SccOriginalConnectorTrees.Λ := SccOriginalConnectorTrees.ΛFin
private instance : Fintype SccOriginalConnectorTrees.σ := SccOriginalConnectorTrees.σFin

private inductive SccOriginalConnectorLabel where
  | labels (state : SccOriginalConnectorLabels.Λ)
  | copy (table : Bool)
  | restore (table : Bool)
  | markTable | feedTable
  | trees (state : SccOriginalConnectorTrees.Λ)
  | finish
  deriving Fintype

private abbrev SccOriginalConnectorRegister := Option SccOriginalConnectorSymbol ×
  SccOriginalConnectorLabels.σ × SccOriginalConnectorTrees.σ
private abbrev SccOriginalConnectorCode := StackMachineTag.Program (Fin 58) SccOriginalConnectorSymbol
  SccOriginalConnectorLabel SccOriginalConnectorRegister
private def sccOriginalConnectorInitial : SccOriginalConnectorRegister :=
  (none,SccOriginalConnectorLabels.initialState,SccOriginalConnectorTrees.initialState)
private def sccOriginalConnectorRecord (seen : Option SccOriginalConnectorSymbol) : SccOriginalConnectorRegister :=
  (seen,SccOriginalConnectorLabels.initialState,SccOriginalConnectorTrees.initialState)

private def sccOriginalConnectorCopy (table : Bool) : StackWordCopy (Fin 58) SccOriginalConnectorSymbol
    SccOriginalConnectorLabel SccOriginalConnectorRegister where
  source := if table then 45 else 53
  scratch := 54
  destination := if table then 55 else 5
  source_scratch := by cases table <;> decide
  source_destination := by cases table <;> decide
  scratch_destination := by cases table <;> decide
  scan := .copy table
  restore := .restore table
  after := some (if table then .markTable else .copy true)
  initial := sccOriginalConnectorInitial
  record := sccOriginalConnectorRecord
  read := Prod.fst
  read_record _ := rfl

private def sccOriginalConnectorFeed : StackPrefixMove (Fin 58) SccOriginalConnectorSymbol
    SccOriginalConnectorLabel SccOriginalConnectorRegister where
  source := 55
  destination := 0
  apart := by decide
  delimiter := none
  insert := []
  again := .feedTable
  after := some (.trees SccOriginalConnectorTrees.main)
  initial := sccOriginalConnectorInitial
  record := sccOriginalConnectorRecord
  read := Prod.fst
  read_record _ := rfl

private def sccOriginalConnectorTreesSlots : Fin 44 ↪ Fin 58 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ equal => Fin.ext (congrArg (Fin.val : Fin 58 → ℕ) equal)

private def sccOriginalConnectorLabelsTag : StackMachineTag SccOriginalConnectorSymbol SccOriginalConnectorSymbol
    SccOriginalConnectorLabels.Λ SccOriginalConnectorLabel SccOriginalConnectorLabels.σ SccOriginalConnectorRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,SccOriginalConnectorTrees.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .labels
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccOriginalConnectorTreesTag : StackMachineTag SccOriginalConnectorSymbol SccOriginalConnectorSymbol
    SccOriginalConnectorTrees.Λ SccOriginalConnectorLabel SccOriginalConnectorTrees.σ SccOriginalConnectorRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,SccOriginalConnectorLabels.initialState,r)
  readRegister := fun r => r.2.2
  writeLabel := .trees
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccOriginalConnectorProgram : SccOriginalConnectorLabel → SccOriginalConnectorCode
  | .labels state => sccOriginalConnectorLabelsTag.returningStatement (.copy false) (SccOriginalConnectorLabels.m state)
  | .copy table => (sccOriginalConnectorCopy table).scanCode
  | .restore table => (sccOriginalConnectorCopy table).restorePart.code
  | .markTable => push 0 (fun _ => sccOriginalConnectorDivider) (goto fun _ => .feedTable)
  | .feedTable => sccOriginalConnectorFeed.code
  | .trees state => StackIndexEmbedding.statement sccOriginalConnectorTreesSlots <|
      sccOriginalConnectorTreesTag.returningStatement .finish (SccOriginalConnectorTrees.m state)
  | .finish => halt

/-- Build the canonical labels and all SCC connector rows from one original graph input. -/
abbrev steinerUnarySccOriginalConnectorMachine : FinTM2 where
  K := Fin 58
  k₀ := 52
  k₁ := 42
  Γ _ := SccOriginalConnectorSymbol
  Λ := SccOriginalConnectorLabel
  σ := SccOriginalConnectorRegister
  m := sccOriginalConnectorProgram
  main := .labels SccOriginalConnectorLabels.main
  initialState := sccOriginalConnectorInitial

private abbrev SccOriginalConnectorHost := steinerUnarySccOriginalConnectorMachine
private abbrev SccOriginalConnectorTapes := Fin 58 → SccOriginalConnectorWord
private structure SccOriginalConnectorFields where
  queue : SccOriginalConnectorWord := []
  forward : SccOriginalConnectorWord := []
  raw : SccOriginalConnectorWord := []
  backward : SccOriginalConnectorWord := []
  answer : SccOriginalConnectorWord := []
  table : SccOriginalConnectorWord := []
  suffix : SccOriginalConnectorWord := []
  original : SccOriginalConnectorWord := []
  savedTable : SccOriginalConnectorWord := []
private def sccOriginalConnectorTapes (f : SccOriginalConnectorFields) : SccOriginalConnectorTapes :=
  fun port => if port=0 then f.queue else if port=3 then f.forward else if port=5 then f.raw
    else if port=40 then f.backward else if port=42 then f.answer else if port=45 then f.table
    else if port=52 then f.suffix else if port=53 then f.original else if port=55 then f.savedTable else []
private def sccOriginalConnectorCfg (label : Option SccOriginalConnectorLabel) (f : SccOriginalConnectorFields) :
    SccOriginalConnectorHost.Cfg := ⟨label,sccOriginalConnectorInitial,sccOriginalConnectorTapes f⟩
private abbrev SccOriginalConnectorRun (first last : SccOriginalConnectorHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccOriginalConnectorHost.step first (some last) ticks

/-- Resume from a canonical label table and the reversed original graph. -/
def steinerUnarySccOriginalConnectorTableStart (table suffix original : SccOriginalConnectorWord) :
    steinerUnarySccOriginalConnectorMachine.Cfg :=
  sccOriginalConnectorCfg (some (.copy false)) {table,suffix,original}

/-- Return connectors, both canonical graph words, exact labels, original graph archive and following data. -/
def steinerUnarySccOriginalConnectorHalted (answer forward backward table suffix original : SccOriginalConnectorWord) :
    steinerUnarySccOriginalConnectorMachine.Cfg := sccOriginalConnectorCfg none {forward,backward,answer,table,suffix,original}

private def sccOriginalConnectorThen {first middle last : SccOriginalConnectorHost.Cfg} {x y : ℕ}
    (before : SccOriginalConnectorRun first middle x) (after : SccOriginalConnectorRun middle last y) :
    SccOriginalConnectorRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def sccOriginalConnectorRunLabels {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : SccOriginalConnectorWord) :
    let input := encodeSteinerUnarySccLabelTable graph suffix
    let table := steinerUnarySccLabelTableAnswer graph
    let original := (steinerUnaryOriginalLateGraph graph).reverse
    SccOriginalConnectorRun (initList SccOriginalConnectorHost input)
      (steinerUnarySccOriginalConnectorTableStart table suffix original)
      (steinerUnarySccLabelTableClock.eval (encodeSteinerUnarySccLabelTable graph []).length) := by
  intro input table original
  let first := initList SccOriginalConnectorLabels input
  let last := steinerUnarySccLabelTableHalted table suffix original
  let next := SccOriginalConnectorLabel.copy false
  let mount := sccOriginalConnectorLabelsTag.returningConfiguration (K := Fin 58) next
  have native := sccOriginalConnectorLabelsTag.evaluationReturning next (base := SccOriginalConnectorLabels.m)
    (host := sccOriginalConnectorProgram) (fun _ => rfl) (steinerUnarySccLabelTableMachine_run graph suffix)
  have entered : mount first=initList SccOriginalConnectorHost input := by
    apply congrArg (fun t : SccOriginalConnectorTapes =>
      (⟨some (.labels SccOriginalConnectorLabels.main),sccOriginalConnectorInitial,t⟩ : SccOriginalConnectorHost.Cfg))
    funext port
    change (first.stk port).map id = _
    rw [List.map_id]
    rfl
  have returned : mount last=sccOriginalConnectorCfg (some next) {table,suffix,original} := by
    apply congrArg (fun t : SccOriginalConnectorTapes => (⟨some next,sccOriginalConnectorInitial,t⟩ : SccOriginalConnectorHost.Cfg))
    funext port
    change (last.stk port).map id = _
    rw [List.map_id]
    fin_cases port <;> rfl
  change SccOriginalConnectorRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

private def sccOriginalConnectorCopyRun (table : Bool) (f : SccOriginalConnectorFields) :
    let word := if table then f.table else f.original
    let after := if table then {f with savedTable := word.reverse++f.savedTable} else {f with raw := word.reverse++f.raw}
    SccOriginalConnectorRun (sccOriginalConnectorCfg (some (.copy table)) f)
      (sccOriginalConnectorCfg (sccOriginalConnectorCopy table).after after) (2*word.length+2) := by
  intro word after
  let tapes := sccOriginalConnectorTapes f
  let part := sccOriginalConnectorCopy table
  have fromTape : tapes part.source=word := by cases table <;> rfl
  have copied := part.run (host := sccOriginalConnectorProgram) rfl rfl word tapes fromTape rfl
  have shape : Function.update tapes part.destination (word.reverse++tapes part.destination)=sccOriginalConnectorTapes after := by
    funext port
    cases table <;> fin_cases port <;> rfl
  change SccOriginalConnectorRun (sccOriginalConnectorCfg (some (.copy table)) f)
    ⟨part.after,sccOriginalConnectorInitial,Function.update tapes part.destination (word.reverse++tapes part.destination)⟩
    (2*word.length+2) at copied
  rw [shape] at copied
  exact copied

private theorem sccOriginalConnectorSetQueue (f : SccOriginalConnectorFields) (word : SccOriginalConnectorWord) :
    Function.update (sccOriginalConnectorTapes f) 0 word=sccOriginalConnectorTapes {f with queue := word} := by
  funext port
  by_cases same : port=0
  · subst port
    rfl
  · simp [sccOriginalConnectorTapes,same]
private theorem sccOriginalConnectorSetSaved (f : SccOriginalConnectorFields) (word : SccOriginalConnectorWord) :
    Function.update (sccOriginalConnectorTapes f) 55 word=sccOriginalConnectorTapes {f with savedTable := word} := by
  funext port
  by_cases same : port=55
  · subst port
    rfl
  · simp [sccOriginalConnectorTapes,same]

private def sccOriginalConnectorPrepare (table suffix original : SccOriginalConnectorWord) :
    SccOriginalConnectorRun (sccOriginalConnectorCfg (some (.copy false)) {table,suffix,original})
      (sccOriginalConnectorCfg (some (.trees SccOriginalConnectorTrees.main))
        {queue := table++[sccOriginalConnectorDivider],raw := original.reverse,table,suffix,original})
      (2*original.length+3*table.length+6) := by
  let f : SccOriginalConnectorFields := {table,suffix,original}
  let raw := original.reverse
  let archived : SccOriginalConnectorFields := {f with raw}
  let copied : SccOriginalConnectorFields := {archived with savedTable := table.reverse}
  let marked : SccOriginalConnectorFields := {copied with queue := [sccOriginalConnectorDivider]}
  have first := sccOriginalConnectorCopyRun false f
  change SccOriginalConnectorRun (sccOriginalConnectorCfg (some (.copy false)) f)
    (sccOriginalConnectorCfg (some (.copy true)) {f with raw := raw++[]}) (2*original.length+2) at first
  rw [List.append_nil] at first
  have second := sccOriginalConnectorCopyRun true archived
  change SccOriginalConnectorRun (sccOriginalConnectorCfg (some (.copy true)) archived)
    (sccOriginalConnectorCfg (some .markTable) {archived with savedTable := table.reverse++[]}) (2*table.length+2) at second
  rw [List.append_nil] at second
  have mark : SccOriginalConnectorRun (sccOriginalConnectorCfg (some .markTable) copied)
      (sccOriginalConnectorCfg (some .feedTable) marked) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some .feedTable,sccOriginalConnectorInitial,
      Function.update (sccOriginalConnectorTapes copied) 0 (sccOriginalConnectorDivider::[])⟩ : SccOriginalConnectorHost.Cfg) = _
    rw [sccOriginalConnectorSetQueue]
    rfl
  have move := sccOriginalConnectorFeed.runAll (host := sccOriginalConnectorProgram) rfl table.reverse (sccOriginalConnectorTapes marked) rfl rfl
  change SccOriginalConnectorRun (sccOriginalConnectorCfg (some .feedTable) marked)
    ⟨some (.trees SccOriginalConnectorTrees.main),sccOriginalConnectorInitial,Function.update
      (Function.update (sccOriginalConnectorTapes marked) 0 (table.reverse.reverse++[sccOriginalConnectorDivider])) 55 []⟩
    (table.reverse.length+1) at move
  simp only [sccOriginalConnectorSetQueue,sccOriginalConnectorSetSaved,List.reverse_reverse,List.length_reverse] at move
  have run := sccOriginalConnectorThen (sccOriginalConnectorThen (sccOriginalConnectorThen first second) mark) move
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  omega

private theorem sccOriginalConnectorTreesTapes (f : SccOriginalConnectorFields) (t : Fin 44 → SccOriginalConnectorWord)
    (active : ∀ i, t i=sccOriginalConnectorTapes f (sccOriginalConnectorTreesSlots i)) :
    StackIndexEmbedding.tapesAt sccOriginalConnectorTreesSlots (fun i => (t i).map id)
      (sccOriginalConnectorTapes {table := f.table,suffix := f.suffix,original := f.original,savedTable := f.savedTable}) =
      sccOriginalConnectorTapes f := by
  funext port
  by_cases low : port.val<44
  · let i : Fin 44 := ⟨port.val,low⟩
    have same : sccOriginalConnectorTreesSlots i=port := Fin.ext rfl
    rw [← same,StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 44) : sccOriginalConnectorTreesSlots i≠port := by
      intro same
      apply low
      rw [← same]
      exact i.isLt
    have noQueue : port≠0 := (outside 0).symm
    have noForward : port≠3 := (outside 3).symm
    have noRaw : port≠5 := (outside 5).symm
    have noBackward : port≠40 := (outside 40).symm
    have noAnswer : port≠42 := (outside 42).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccOriginalConnectorTapes,noQueue,noForward,noRaw,noBackward,noAnswer,ite_false]

private noncomputable def sccOriginalConnectorRunTrees {queue raw forward backward answer : SccOriginalConnectorWord} {ticks : ℕ}
    (run : EvalsToInTime SccOriginalConnectorTrees.step (steinerUnarySccConnectorGraphStart queue raw)
      (some (steinerUnarySccConnectorGraphHalted [] forward backward answer)) ticks)
    (table suffix original : SccOriginalConnectorWord) :
    SccOriginalConnectorRun (sccOriginalConnectorCfg (some (.trees SccOriginalConnectorTrees.main)) {queue,raw,table,suffix,original})
      (sccOriginalConnectorCfg (some .finish) {forward,backward,answer,table,suffix,original}) ticks := by
  let first := steinerUnarySccConnectorGraphStart queue raw
  let last := steinerUnarySccConnectorGraphHalted [] forward backward answer
  let extra := sccOriginalConnectorTapes {table,suffix,original}
  let mount := StackIndexEmbedding.mountedReturn sccOriginalConnectorTreesSlots sccOriginalConnectorTreesTag .finish extra
  have native := StackIndexEmbedding.mountedReturn_run sccOriginalConnectorTreesSlots sccOriginalConnectorTreesTag .finish extra
    (base := SccOriginalConnectorTrees.m) (host := sccOriginalConnectorProgram) (fun _ => rfl) run
  have entered : mount first=sccOriginalConnectorCfg (some (.trees SccOriginalConnectorTrees.main)) {queue,raw,table,suffix,original} := by
    apply congrArg (fun t : SccOriginalConnectorTapes =>
      (⟨some (.trees SccOriginalConnectorTrees.main),sccOriginalConnectorInitial,t⟩ : SccOriginalConnectorHost.Cfg))
    apply sccOriginalConnectorTreesTapes {queue,raw,table,suffix,original} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last=sccOriginalConnectorCfg (some .finish) {forward,backward,answer,table,suffix,original} := by
    apply congrArg (fun t : SccOriginalConnectorTapes => (⟨some .finish,sccOriginalConnectorInitial,t⟩ : SccOriginalConnectorHost.Cfg))
    apply sccOriginalConnectorTreesTapes {forward,backward,answer,table,suffix,original} last.stk
    intro i
    fin_cases i <;> rfl
  change SccOriginalConnectorRun (mount first) (mount last) ticks at native
  rw [entered,returned] at native
  exact native

/-- Reuse a canonical table already computed from the same original graph. -/
noncomputable def steinerUnarySccOriginalConnectorMachine_run_from_table {n : ℕ}
    (graph : List (Fin n × Fin n)) (suffix : SccOriginalConnectorWord) :
    let G := graph.toFinset
    let raw := steinerUnarySccConnectorGraphWord graph
    let table := steinerUnarySccLabelTableAnswer graph
    let original := (steinerUnaryOriginalLateGraph graph).reverse
    let forward := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries G)
    let backward := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries (reverseArcs G))
    let answer := encodeSteinerUnaryCutRowStream (steinerSccConnectorRows G)
    SccOriginalConnectorRun (steinerUnarySccOriginalConnectorTableStart table suffix original)
      (steinerUnarySccOriginalConnectorHalted answer forward backward table suffix original)
      (2*raw.length+3*table.length+steinerUnarySccConnectorGraphClock.eval (raw.length+table.length)+7) := by
  intro G raw table original forward backward answer
  have framed := sccOriginalConnectorPrepare table suffix original
  have originalWord : original.reverse=raw := by
    simp only [original,List.reverse_reverse]
    rfl
  rw [originalWord] at framed
  have native := sccOriginalConnectorRunTrees (steinerUnarySccConnectorGraphMachine_run graph []) table suffix original
  have stop : SccOriginalConnectorRun (sccOriginalConnectorCfg (some .finish) {forward,backward,answer,table,suffix,original})
      (steinerUnarySccOriginalConnectorHalted answer forward backward table suffix original) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := sccOriginalConnectorThen (sccOriginalConnectorThen framed native) stop
  have originalWidth : original.length=raw.length := by
    exact List.length_reverse.symm.trans (congrArg List.length originalWord)
  change SccOriginalConnectorRun (steinerUnarySccOriginalConnectorTableStart table suffix original)
    (steinerUnarySccOriginalConnectorHalted answer forward backward table suffix original)
    ((2*original.length+3*table.length+6)+steinerUnarySccConnectorGraphClock.eval (raw.length+table.length)+1) at all
  rw [originalWidth] at all
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem sccOriginalConnectorRowsBound {n : ℕ} (rows : List (Fin n × Fin n)) :
    (encodeSteinerUnaryCutRowStream rows).length ≤ (2*n)*rows.length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rows known =>
    have left := row.1.isLt
    have right := row.2.isLt
    simp only [encodeSteinerUnaryCutRowStream,List.length_map] at known ⊢
    rw [List.map_cons,show steinerUnaryArcValues row = (row.1.val,row.2.val) from rfl,encodeSteinerUnaryArcRows_cons]
    simp only [List.length_append,List.length_replicate,List.length_cons,Nat.mul_succ]
    omega

/-- Each of the n label rows has at most 2n symbols. -/
theorem steinerUnarySccOriginalConnectorTable_length_le {n : ℕ} (graph : List (Fin n × Fin n)) :
    (steinerUnarySccLabelTableAnswer graph).length ≤ 2*n^2 := by
  have width := sccOriginalConnectorRowsBound ((List.finRange n).map (fun v => (v,componentLabel graph.toFinset v)))
  simpa only [steinerUnarySccLabelTableAnswer,List.length_map,List.length_finRange,pow_two,Nat.mul_assoc] using width

private theorem sccOriginalConnectorClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- The original graph pays for labels, their copy and the two connector directions. -/
noncomputable def steinerUnarySccOriginalConnectorClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnarySccLabelTableClock+steinerUnarySccConnectorGraphClock.comp (X+Polynomial.C 2*X^2)+
    Polynomial.C 6*X^2+Polynomial.C 2*X+Polynomial.C 7

/-- Compute the exact connector edges and auxiliary data from one original graph and an opaque continuation. -/
noncomputable def steinerUnarySccOriginalConnectorMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : SccOriginalConnectorWord) :
    let G := graph.toFinset
    let input := encodeSteinerUnarySccLabelTable graph suffix
    let size := (encodeSteinerUnarySccLabelTable graph []).length
    let table := steinerUnarySccLabelTableAnswer graph
    let original := (steinerUnaryOriginalLateGraph graph).reverse
    let forward := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries G)
    let backward := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries (reverseArcs G))
    let answer := encodeSteinerUnaryCutRowStream (steinerSccConnectorRows G)
    SccOriginalConnectorRun (initList SccOriginalConnectorHost input)
      (steinerUnarySccOriginalConnectorHalted answer forward backward table suffix original)
      (steinerUnarySccOriginalConnectorClock.eval size) := by
  intro G input size table original forward backward answer
  let raw := steinerUnarySccConnectorGraphWord graph
  have labels := sccOriginalConnectorRunLabels graph suffix
  have all := sccOriginalConnectorThen labels (steinerUnarySccOriginalConnectorMachine_run_from_table graph suffix)
  have rawWidth : size=raw.length+1 := by
    change (steinerUnaryOriginalLateGraph graph++[steinerGraphSeedEarlyDivider]).length=raw.length+1
    simp only [List.length_append,List.length_singleton]
    rfl
  have rawFits : raw.length≤size := by omega
  have headers : n≤raw.length := by
    simp only [raw,steinerUnarySccConnectorGraphWord,encodeSteinerUnaryGraphHopCodes,List.length_map,
      encodeSteinerUnaryGraphQueryFrame_length]
    omega
  have tableBound : table.length≤2*n^2 := steinerUnarySccOriginalConnectorTable_length_le graph
  have square : n^2≤size^2 := Nat.pow_le_pow_left (headers.trans rawFits) _
  have tableFits : table.length≤2*size^2 := tableBound.trans (Nat.mul_le_mul_left 2 square)
  have clockFits : steinerUnarySccConnectorGraphClock.eval (raw.length+table.length) ≤
      steinerUnarySccConnectorGraphClock.eval (size+2*size^2) :=
    sccOriginalConnectorClockMono steinerUnarySccConnectorGraphClock (Nat.add_le_add rawFits tableFits)
  change SccOriginalConnectorRun (initList SccOriginalConnectorHost input)
    (steinerUnarySccOriginalConnectorHalted answer forward backward table suffix original)
    (steinerUnarySccLabelTableClock.eval size+(2*raw.length+3*table.length+
      steinerUnarySccConnectorGraphClock.eval (raw.length+table.length)+7)) at all
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccOriginalConnectorClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
