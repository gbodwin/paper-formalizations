import OnlineReachabilityPreservers.SteinerUnarySccInTreeMachine
import OnlineReachabilityPreservers.SteinerUnarySccSwapRowsMachine

/-! Build both SCC connector directions from one shared component table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccTreesSymbol := SteinerGraphSeedStartSymbol
private abbrev SccTreesWord := List SccTreesSymbol
private abbrev SccTreesChild := steinerUnarySccInTreeMachine
private abbrev SccTreesSwap := steinerUnarySccSwapRowsMachine
private def sccTreesDivider : SccTreesSymbol := steinerGraphSeedEarlyDivider

private instance : DecidableEq SccTreesSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccTreesSymbol := SccTreesChild.Γk₀Fin
private instance : Fintype SccTreesChild.Λ := SccTreesChild.ΛFin
private instance : Fintype SccTreesChild.σ := SccTreesChild.σFin
private instance : Fintype SccTreesSwap.Λ := SccTreesSwap.ΛFin
private instance : Fintype SccTreesSwap.σ := SccTreesSwap.σFin

private inductive SccTreesLabel where
  | splitTable | markTables | copyTable | restoreCopy | restoreTable
  | compute (outward : Bool) (state : SccTreesChild.Λ)
  | swap (state : SccTreesSwap.Λ)
  | append (emit : Bool)
  deriving Fintype

private abbrev SccTreesRegister := Option SccTreesSymbol × SccTreesChild.σ × SccTreesSwap.σ
private abbrev SccTreesCode := StackMachineTag.Program (Fin 44) SccTreesSymbol SccTreesLabel SccTreesRegister
private def sccTreesInitial : SccTreesRegister := (none,SccTreesChild.initialState,SccTreesSwap.initialState)
private def sccTreesRecord (seen : Option SccTreesSymbol) : SccTreesRegister :=
  (seen,SccTreesChild.initialState,SccTreesSwap.initialState)

private def sccTreesSplit : StackPrefixMove (Fin 44) SccTreesSymbol SccTreesLabel SccTreesRegister where
  source := 0
  destination := 39
  apart := by decide
  delimiter := some sccTreesDivider
  insert := []
  again := .splitTable
  after := some .markTables
  initial := sccTreesInitial
  record := sccTreesRecord
  read := Prod.fst
  read_record _ := rfl

private def sccTreesClone : StackWordCopy (Fin 44) SccTreesSymbol SccTreesLabel SccTreesRegister where
  source := 39
  scratch := 43
  destination := 41
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyTable
  restore := .restoreCopy
  after := some .restoreTable
  initial := sccTreesInitial
  record := sccTreesRecord
  read := Prod.fst
  read_record _ := rfl

private def sccTreesRestore : StackPrefixMove (Fin 44) SccTreesSymbol SccTreesLabel SccTreesRegister where
  source := 39
  destination := 0
  apart := by decide
  delimiter := none
  insert := []
  again := .restoreTable
  after := some (.compute false SccTreesChild.main)
  initial := sccTreesInitial
  record := sccTreesRecord
  read := Prod.fst
  read_record _ := rfl

private def sccTreesAppend (emit : Bool) : StackPrefixMove (Fin 44) SccTreesSymbol SccTreesLabel SccTreesRegister where
  source := if emit then 39 else 37
  destination := if emit then 42 else 39
  apart := by cases emit <;> decide
  delimiter := none
  insert := []
  again := .append emit
  after := if emit then none else some (.append true)
  initial := sccTreesInitial
  record := sccTreesRecord
  read := Prod.fst
  read_record _ := rfl

private def sccTreesPorts (outward : Bool) (port : Fin 39) : Fin 44 :=
  let low : Fin 44 := ⟨port.val,port.isLt.trans (by decide)⟩
  if outward then
    if port=0 then 41 else if port=3 then 40 else if port=37 then 42 else low
  else low
private def sccTreesSlots (outward : Bool) : Fin 39 ↪ Fin 44 where
  toFun := sccTreesPorts outward
  inj' := by
    change ∀ a b : Fin 39, sccTreesPorts outward a=sccTreesPorts outward b → a=b
    cases outward <;> decide

private def sccTreesSwapPorts : Fin 3 → Fin 44 := ![42,41,39]
private def sccTreesSwapSlots : Fin 3 ↪ Fin 44 where
  toFun := sccTreesSwapPorts
  inj' := by
    change ∀ a b : Fin 3, sccTreesSwapPorts a=sccTreesSwapPorts b → a=b
    decide

private def sccTreesTag (outward : Bool) : StackMachineTag SccTreesSymbol SccTreesSymbol
    SccTreesChild.Λ SccTreesLabel SccTreesChild.σ SccTreesRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,SccTreesSwap.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .compute outward
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccTreesSwapTag : StackMachineTag SccTreesSymbol SccTreesSymbol
    SccTreesSwap.Λ SccTreesLabel SccTreesSwap.σ SccTreesRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,SccTreesChild.initialState,r)
  readRegister := fun r => r.2.2
  writeLabel := .swap
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccTreesNext (outward : Bool) : SccTreesLabel :=
  if outward then .swap SccTreesSwap.main else .compute true SccTreesChild.main

private def sccTreesProgram : SccTreesLabel → SccTreesCode
  | .splitTable => sccTreesSplit.code
  | .markTables => push 0 (fun _ => sccTreesDivider) <| push 41 (fun _ => sccTreesDivider) (goto fun _ => .copyTable)
  | .copyTable => sccTreesClone.scanCode
  | .restoreCopy => sccTreesClone.restorePart.code
  | .restoreTable => sccTreesRestore.code
  | .compute outward state => StackIndexEmbedding.statement (sccTreesSlots outward) <|
      (sccTreesTag outward).returningStatement (sccTreesNext outward) (SccTreesChild.m state)
  | .swap state => StackIndexEmbedding.statement sccTreesSwapSlots <|
      sccTreesSwapTag.returningStatement (.append false) (SccTreesSwap.m state)
  | .append emit => (sccTreesAppend emit).code

/-- Build inward and outward connector rows using both prepared graph orientations. -/
abbrev steinerUnarySccConnectorTreesMachine : FinTM2 where
  K := Fin 44
  k₀ := 0
  k₁ := 42
  Γ _ := SccTreesSymbol
  Λ := SccTreesLabel
  σ := SccTreesRegister
  main := .splitTable
  initialState := sccTreesInitial
  m := sccTreesProgram

private abbrev SccTreesHost := steinerUnarySccConnectorTreesMachine
private abbrev SccTreesTapes := Fin 44 → SccTreesWord
private structure SccTreesFields where
  table : SccTreesWord := []
  inwardGraph : SccTreesWord := []
  outwardGraph : SccTreesWord := []
  scratch : SccTreesWord := []
  alternate : SccTreesWord := []
  inward : SccTreesWord := []
  outward : SccTreesWord := []
private def sccTreesTapes (f : SccTreesFields) : SccTreesTapes :=
  fun port => if port=0 then f.table else if port=3 then f.inwardGraph else if port=37 then f.inward
    else if port=39 then f.scratch else if port=40 then f.outwardGraph else if port=41 then f.alternate
    else if port=42 then f.outward else []
private def sccTreesCfg (label : Option SccTreesLabel) (f : SccTreesFields) : SccTreesHost.Cfg :=
  ⟨label,sccTreesInitial,sccTreesTapes f⟩
private abbrev SccTreesRun (first last : SccTreesHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccTreesHost.step first (some last) ticks

/-- Read one component table with two prepared canonical graph words. -/
def steinerUnarySccConnectorTreesStart (table inwardGraph outwardGraph : SccTreesWord) :
    steinerUnarySccConnectorTreesMachine.Cfg := sccTreesCfg (some .splitTable) {table,inwardGraph,outwardGraph}

/-- Return the inward and restored outward rows together, keeping both graph words and the table suffix. -/
def steinerUnarySccConnectorTreesHalted (table inwardGraph outwardGraph rows : SccTreesWord) :
    steinerUnarySccConnectorTreesMachine.Cfg := sccTreesCfg none {table,inwardGraph,outwardGraph,outward := rows}

private def sccTreesOne {first last : SccTreesHost.Cfg} (step : SccTreesHost.step first=some last) :
    SccTreesRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def sccTreesThen {first middle last : SccTreesHost.Cfg} {x y : ℕ}
    (before : SccTreesRun first middle x) (after : SccTreesRun middle last y) :
    SccTreesRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccTreesSetTable (f : SccTreesFields) (word : SccTreesWord) :
    Function.update (sccTreesTapes f) 0 word = sccTreesTapes {f with table := word} := by
  funext port
  by_cases same : port=0
  · subst port
    rfl
  · simp [sccTreesTapes,same]
private theorem sccTreesSetScratch (f : SccTreesFields) (word : SccTreesWord) :
    Function.update (sccTreesTapes f) 39 word = sccTreesTapes {f with scratch := word} := by
  funext port
  by_cases same : port=39
  · subst port
    rfl
  · simp [sccTreesTapes,same]
private theorem sccTreesSetAlternate (f : SccTreesFields) (word : SccTreesWord) :
    Function.update (sccTreesTapes f) 41 word = sccTreesTapes {f with alternate := word} := by
  funext port
  by_cases same : port=41
  · subst port
    rfl
  · simp [sccTreesTapes,same]
private theorem sccTreesSetInward (f : SccTreesFields) (word : SccTreesWord) :
    Function.update (sccTreesTapes f) 37 word = sccTreesTapes {f with inward := word} := by
  funext port
  by_cases same : port=37
  · subst port
    rfl
  · simp [sccTreesTapes,same]
private theorem sccTreesSetOutward (f : SccTreesFields) (word : SccTreesWord) :
    Function.update (sccTreesTapes f) 42 word = sccTreesTapes {f with outward := word} := by
  funext port
  by_cases same : port=42
  · subst port
    rfl
  · simp [sccTreesTapes,same]

private def sccTreesPrepare {n : ℕ} (rows : List (Fin n × Fin n)) (suffix inwardGraph outwardGraph : SccTreesWord) :
    let word := encodeSteinerUnaryCutRowStream rows
    SccTreesRun (steinerUnarySccConnectorTreesStart (word++sccTreesDivider::suffix) inwardGraph outwardGraph)
      (sccTreesCfg (some (.compute false SccTreesChild.main))
        {table := word++sccTreesDivider::suffix,inwardGraph,outwardGraph,alternate := word++[sccTreesDivider]})
      (4*word.length+5) := by
  intro word
  let first : SccTreesFields := {table := word++sccTreesDivider::suffix,inwardGraph,outwardGraph}
  let split : SccTreesFields := {first with table := suffix,scratch := word.reverse}
  let marked : SccTreesFields := {split with table := sccTreesDivider::suffix,alternate := [sccTreesDivider]}
  let duplicated : SccTreesFields := {marked with alternate := word++[sccTreesDivider]}
  have accepted : ∀ symbol ∈ word, sccTreesSplit.accept (some symbol)=true := by
    intro symbol member
    change symbol ∈ (encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol at member
    obtain ⟨tag,_,rfl⟩ := List.mem_map.mp member
    cases tag <;> rfl
  have capture := sccTreesSplit.run (host := sccTreesProgram) rfl word (sccTreesDivider::suffix) (sccTreesTapes first) rfl accepted rfl
  change SccTreesRun (steinerUnarySccConnectorTreesStart (word++sccTreesDivider::suffix) inwardGraph outwardGraph)
    ⟨some .markTables,sccTreesInitial,Function.update (Function.update (sccTreesTapes first) 39 ([]++word.reverse++[])) 0 suffix⟩
    (word.length+1) at capture
  simp only [List.nil_append,List.append_nil,sccTreesSetScratch,sccTreesSetTable,first] at capture
  have mark : SccTreesRun (sccTreesCfg (some .markTables) split) (sccTreesCfg (some .copyTable) marked) 1 := by
    apply sccTreesOne
    change some (⟨some .copyTable,sccTreesInitial,Function.update
      (Function.update (sccTreesTapes split) 0 (sccTreesDivider::suffix)) 41 [sccTreesDivider]⟩ : SccTreesHost.Cfg) = _
    rw [sccTreesSetTable,sccTreesSetAlternate]
    rfl
  have duplicate := sccTreesClone.run (host := sccTreesProgram) rfl rfl word.reverse (sccTreesTapes marked) rfl rfl
  change SccTreesRun (sccTreesCfg (some .copyTable) marked)
    ⟨some .restoreTable,sccTreesInitial,Function.update (sccTreesTapes marked) 41 (word.reverse.reverse++[sccTreesDivider])⟩
    (2*word.reverse.length+2) at duplicate
  simp only [List.reverse_reverse,List.length_reverse,sccTreesSetAlternate] at duplicate
  have restore := sccTreesRestore.runAll (host := sccTreesProgram) rfl word.reverse (sccTreesTapes duplicated) rfl rfl
  change SccTreesRun (sccTreesCfg (some .restoreTable) duplicated)
    ⟨some (.compute false SccTreesChild.main),sccTreesInitial,Function.update
      (Function.update (sccTreesTapes duplicated) 0 (word.reverse.reverse++sccTreesDivider::suffix)) 39 []⟩
    (word.reverse.length+1) at restore
  simp only [List.reverse_reverse,List.length_reverse,sccTreesSetTable,sccTreesSetScratch] at restore
  have assembled := sccTreesThen (sccTreesThen (sccTreesThen capture mark) duplicate) restore
  refine ⟨assembled.toEvalsTo,assembled.steps_le_m.trans ?_⟩
  omega

private def sccTreesDirectedFields (outward : Bool) (passive : SccTreesFields) (queue graph answer : SccTreesWord) :
    SccTreesFields :=
  if outward then {passive with alternate := queue,outwardGraph := graph,outward := answer}
  else {passive with table := queue,inwardGraph := graph,inward := answer}

private theorem sccTreesDirectedTapes (outward : Bool) (passive : SccTreesFields) (queue graph answer : SccTreesWord)
    (t : Fin 39 → SccTreesWord)
    (active : ∀ i, t i = sccTreesTapes (sccTreesDirectedFields outward passive queue graph answer) (sccTreesSlots outward i)) :
    StackIndexEmbedding.tapesAt (sccTreesSlots outward) (fun i => (t i).map id)
      (sccTreesTapes (sccTreesDirectedFields outward passive [] [] [])) =
      sccTreesTapes (sccTreesDirectedFields outward passive queue graph answer) := by
  funext port
  by_cases used : ∃ i, sccTreesSlots outward i=port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 39) : sccTreesSlots outward i≠port := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    cases outward with
    | false =>
      have noTable : port≠0 := (outside 0).symm
      have noGraph : port≠3 := (outside 3).symm
      have noAnswer : port≠37 := (outside 37).symm
      simp only [sccTreesTapes,sccTreesDirectedFields,noTable,noGraph,noAnswer,Bool.false_eq_true,ite_false]
    | true =>
      have noTable : port≠41 := (outside 0).symm
      have noGraph : port≠40 := (outside 3).symm
      have noAnswer : port≠42 := (outside 37).symm
      simp only [sccTreesTapes,sccTreesDirectedFields,noTable,noGraph,noAnswer,ite_true,ite_false]

set_option maxHeartbeats 800000 in
private noncomputable def sccTreesDirectedRun (outward : Bool) (passive : SccTreesFields)
    {that graph suffix rows : SccTreesWord} {bound : ℕ}
    (run : EvalsToInTime SccTreesChild.step (steinerUnarySccInTreeStart that graph)
      (some (steinerUnarySccInTreeHalted suffix graph rows)) bound) :
    SccTreesRun (sccTreesCfg (some (.compute outward SccTreesChild.main)) (sccTreesDirectedFields outward passive that graph []))
      (sccTreesCfg (some (sccTreesNext outward)) (sccTreesDirectedFields outward passive suffix graph rows)) bound := by
  let first := steinerUnarySccInTreeStart that graph
  let last := steinerUnarySccInTreeHalted suffix graph rows
  let extra := sccTreesTapes (sccTreesDirectedFields outward passive [] [] [])
  let next := sccTreesNext outward
  let mount := StackIndexEmbedding.mountedReturn (sccTreesSlots outward) (sccTreesTag outward) next extra
  have native := StackIndexEmbedding.mountedReturn_run (sccTreesSlots outward) (sccTreesTag outward) next extra
    (base := SccTreesChild.m) (host := sccTreesProgram) (fun _ => rfl) run
  have entered : mount first=sccTreesCfg (some (.compute outward SccTreesChild.main))
      (sccTreesDirectedFields outward passive that graph []) := by
    apply congrArg (fun tapes : SccTreesTapes => (⟨some (.compute outward SccTreesChild.main),sccTreesInitial,tapes⟩ : SccTreesHost.Cfg))
    apply sccTreesDirectedTapes outward passive that graph [] first.stk
    intro i
    cases outward <;> fin_cases i <;> rfl
  have returned : mount last=sccTreesCfg (some next) (sccTreesDirectedFields outward passive suffix graph rows) := by
    apply congrArg (fun tapes : SccTreesTapes => (⟨some next,sccTreesInitial,tapes⟩ : SccTreesHost.Cfg))
    apply sccTreesDirectedTapes outward passive suffix graph rows last.stk
    intro i
    cases outward <;> fin_cases i <;> rfl
  change SccTreesRun (mount first) (mount last) bound at native
  rw [entered,returned] at native
  exact native

private def sccTreesSwapFields (f : SccTreesFields) (rows : SccTreesWord) : SccTreesFields :=
  {f with outward := rows,scratch := [],alternate := []}

private theorem sccTreesSwapTapes (f : SccTreesFields) (rows : SccTreesWord) (t : Fin 3 → SccTreesWord)
    (active : ∀ i, t i = sccTreesTapes (sccTreesSwapFields f rows) (sccTreesSwapSlots i)) :
    StackIndexEmbedding.tapesAt sccTreesSwapSlots (fun i => (t i).map id) (sccTreesTapes (sccTreesSwapFields f [])) =
      sccTreesTapes (sccTreesSwapFields f rows) := by
  funext port
  by_cases used : ∃ i, sccTreesSwapSlots i=port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 3) : sccTreesSwapSlots i≠port := fun same => used ⟨i,same⟩
    have noAnswer : port≠42 := (outside 0).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccTreesTapes,sccTreesSwapFields,noAnswer,ite_false]

private noncomputable def sccTreesSwapRun {n : ℕ} (rows : List (Fin n × Fin n)) (f : SccTreesFields) :
    let before := encodeSteinerUnaryCutRowStream rows
    let after := encodeSteinerUnaryCutRowStream (rows.map Prod.swap)
    SccTreesRun (sccTreesCfg (some (.swap SccTreesSwap.main)) (sccTreesSwapFields f before))
      (sccTreesCfg (some (.append false)) (sccTreesSwapFields f after)) (steinerUnarySccSwapRowsClock.eval before.length) := by
  intro before after
  let first := initList SccTreesSwap before
  let last := haltList SccTreesSwap after
  let extra := sccTreesTapes (sccTreesSwapFields f [])
  let mount := StackIndexEmbedding.mountedReturn sccTreesSwapSlots sccTreesSwapTag (.append false) extra
  have native := StackIndexEmbedding.mountedReturn_run sccTreesSwapSlots sccTreesSwapTag (.append false) extra
    (base := SccTreesSwap.m) (host := sccTreesProgram) (fun _ => rfl) (steinerUnarySccSwapRowsMachine_run rows)
  have entered : mount first=sccTreesCfg (some (.swap SccTreesSwap.main)) (sccTreesSwapFields f before) := by
    apply congrArg (fun tapes : SccTreesTapes => (⟨some (.swap SccTreesSwap.main),sccTreesInitial,tapes⟩ : SccTreesHost.Cfg))
    apply sccTreesSwapTapes f before first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last=sccTreesCfg (some (.append false)) (sccTreesSwapFields f after) := by
    apply congrArg (fun tapes : SccTreesTapes => (⟨some (.append false),sccTreesInitial,tapes⟩ : SccTreesHost.Cfg))
    apply sccTreesSwapTapes f after last.stk
    intro i
    fin_cases i <;> rfl
  change SccTreesRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

private def sccTreesAppendRun (f : SccTreesFields) :
    SccTreesRun (sccTreesCfg (some (.append false)) {f with scratch := []})
      (sccTreesCfg none {f with inward := [],outward := f.inward++f.outward,scratch := []}) (2*f.inward.length+2) := by
  let first : SccTreesFields := {f with scratch := []}
  let ready : SccTreesFields := {f with inward := [],scratch := f.inward.reverse}
  have take := (sccTreesAppend false).runAll (host := sccTreesProgram) rfl f.inward (sccTreesTapes first) rfl rfl
  change SccTreesRun (sccTreesCfg (some (.append false)) first)
    ⟨some (.append true),sccTreesInitial,Function.update (Function.update (sccTreesTapes first) 39 (f.inward.reverse++[])) 37 []⟩
    (f.inward.length+1) at take
  simp only [List.append_nil,sccTreesSetScratch,sccTreesSetInward,first] at take
  have put := (sccTreesAppend true).runAll (host := sccTreesProgram) rfl f.inward.reverse (sccTreesTapes ready) rfl rfl
  change SccTreesRun (sccTreesCfg (some (.append true)) ready)
    ⟨none,sccTreesInitial,Function.update (Function.update (sccTreesTapes ready) 42 (f.inward.reverse.reverse++f.outward)) 39 []⟩
    (f.inward.reverse.length+1) at put
  simp only [List.reverse_reverse,List.length_reverse,sccTreesSetOutward,sccTreesSetScratch,ready] at put
  have both := sccTreesThen take put
  refine ⟨both.toEvalsTo,both.steps_le_m.trans ?_⟩
  omega

private theorem sccTreesClockMono {x y : ℕ} (fits : x≤y) : steinerUnarySccInTreeClock.eval x ≤ steinerUnarySccInTreeClock.eval y := by
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private theorem sccTreesGraphHeader {n : ℕ} (arcs : List (Fin n × Fin n)) : n≤(steinerUnarySccConnectorGraphWord arcs).length := by
  simp only [steinerUnarySccConnectorGraphWord,encodeSteinerUnaryGraphHopCodes,List.length_map,
    encodeSteinerUnaryGraphQueryFrame_length]
  omega

/-- Bound two passes, a shared table copy and the final row transfers. -/
noncomputable def steinerUnarySccConnectorTreesClock : Polynomial ℕ :=
  Polynomial.C 2*steinerUnarySccInTreeClock+Polynomial.C 10*Polynomial.X^2+Polynomial.C 4*Polynomial.X+Polynomial.C 14

/-- From the prepared original and transposed graph words and one component table, return exactly the two directed tree lists. -/
noncomputable def steinerUnarySccConnectorTreesMachine_run {n : ℕ} (G : Arcs (Fin n)) (suffix : SccTreesWord) :
    let vertices := List.finRange n
    let labels := vertices.map (fun v => (v,componentLabel G v))
    let body := encodeSteinerUnaryCutRowStream labels
    let inwardGraph := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries G)
    let outwardGraph := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries (reverseArcs G))
    let output := encodeSteinerUnaryCutRowStream (steinerSccConnectorRows G)
    let size := inwardGraph.length+outwardGraph.length+body.length
    SccTreesRun (steinerUnarySccConnectorTreesStart (body++sccTreesDivider::suffix) inwardGraph outwardGraph)
      (steinerUnarySccConnectorTreesHalted suffix inwardGraph outwardGraph output)
      (steinerUnarySccConnectorTreesClock.eval size) := by
  intro vertices labels body inwardGraph outwardGraph output size
  let inRows := vertices.filterMap (steinerSccInTreeArc G)
  let outRows := vertices.filterMap (steinerSccInTreeArc (reverseArcs G))
  let inward := encodeSteinerUnaryCutRowStream inRows
  let transposed := encodeSteinerUnaryCutRowStream outRows
  let outward := encodeSteinerUnaryCutRowStream (outRows.map Prod.swap)
  let spare := body++[sccTreesDivider]
  have prepared := sccTreesPrepare labels suffix inwardGraph outwardGraph
  have runIn := steinerUnarySccInTreeMachine_run G vertices suffix
  change EvalsToInTime SccTreesChild.step (steinerUnarySccInTreeStart (body++sccTreesDivider::suffix) inwardGraph)
    (some (steinerUnarySccInTreeHalted suffix inwardGraph inward)) (steinerUnarySccInTreeClock.eval (inwardGraph.length+body.length)) at runIn
  have direct := sccTreesDirectedRun false {outwardGraph,alternate := spare} runIn
  have sameLabels : vertices.map (fun v => (v,componentLabel (reverseArcs G) v))=labels := by
    simp only [labels,componentLabel_reverse]
  have runOut := steinerUnarySccInTreeMachine_run (reverseArcs G) vertices []
  dsimp only at runOut
  change EvalsToInTime SccTreesChild.step (steinerUnarySccInTreeStart
    (encodeSteinerUnaryCutRowStream (vertices.map (fun v => (v,componentLabel (reverseArcs G) v)))++[sccTreesDivider]) outwardGraph)
    (some (steinerUnarySccInTreeHalted [] outwardGraph transposed))
    (steinerUnarySccInTreeClock.eval (outwardGraph.length+
      (encodeSteinerUnaryCutRowStream (vertices.map (fun v => (v,componentLabel (reverseArcs G) v)))).length)) at runOut
  rw [sameLabels] at runOut
  have transposedRun := sccTreesDirectedRun true {table := suffix,inwardGraph,inward} runOut
  have swap := sccTreesSwapRun outRows {table := suffix,inwardGraph,outwardGraph,inward}
  have append := sccTreesAppendRun {table := suffix,inwardGraph,outwardGraph,inward,outward}
  have both := sccTreesThen (sccTreesThen (sccTreesThen (sccTreesThen prepared direct) transposedRun) swap) append
  have words : inward++outward=output := by
    simp only [inward,outward,inRows,outRows,output,steinerSccConnectorRows,vertices,encodeSteinerUnaryCutRowStream,
      List.map_append,encodeSteinerUnaryArcRows_append]
  change SccTreesRun (steinerUnarySccConnectorTreesStart (body++sccTreesDivider::suffix) inwardGraph outwardGraph)
    (steinerUnarySccConnectorTreesHalted suffix inwardGraph outwardGraph (inward++outward))
    (4*body.length+5+steinerUnarySccInTreeClock.eval (inwardGraph.length+body.length)+
      steinerUnarySccInTreeClock.eval (outwardGraph.length+body.length)+steinerUnarySccSwapRowsClock.eval transposed.length+
      (2*inward.length+2)) at both
  rw [words] at both
  have inSize : inwardGraph.length+body.length≤size := by dsimp only [size]; omega
  have outSize : outwardGraph.length+body.length≤size := by dsimp only [size]; omega
  have tableFits : body.length≤size := by dsimp only [size]; omega
  have nFits : n≤size := (sccTreesGraphHeader (steinerPresentArcQueries G)).trans ((Nat.le_add_right _ _).trans inSize)
  have cap : (2*n)*n≤2*size^2 := by
    rw [pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 nFits) nFits
  have inLength : inward.length≤2*size^2 := by
    apply Nat.le_trans (steinerUnarySccInTreeAnswer_length_le G vertices)
    simpa only [vertices,List.length_finRange] using cap
  have outLength : transposed.length≤2*size^2 := by
    apply Nat.le_trans (steinerUnarySccInTreeAnswer_length_le (reverseArcs G) vertices)
    simpa only [vertices,List.length_finRange] using cap
  have inTime := sccTreesClockMono inSize
  have outTime := sccTreesClockMono outSize
  refine ⟨both.toEvalsTo,both.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccConnectorTreesClock,steinerUnarySccSwapRowsClock,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
