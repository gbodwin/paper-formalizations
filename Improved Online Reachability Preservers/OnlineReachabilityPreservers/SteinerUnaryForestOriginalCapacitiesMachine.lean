import OnlineReachabilityPreservers.SteinerUnaryForestOriginalFinalTableMachine
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalRoundingContextMachine

/-! Compute the intrinsic rounding capacity table from one original graph and arrival word. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalCapacitiesSymbol := SteinerWeightedRoundingContextSymbol
private def originalCapacitiesGraphEnd : OriginalCapacitiesSymbol := .inl steinerForestWeightedStartupBoundary

/-- The original graph prefix and the chronological arrivals use the existing original-trace encoding. -/
abbrev encodeSteinerUnaryForestOriginalCapacities := @encodeSteinerUnaryForestOriginalFinalTable

/-- The result is the signed table of the original graph's intrinsic capacities after the full trace. -/
def steinerUnaryForestOriginalCapacitiesAnswer {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    List SteinerWeightedCapacityTableSymbol :=
  (encodeSteinerUnaryResidualGraph (steinerForestIntrinsicCapacityRows graph.toFinset h arrivals)).map Sum.inr

private theorem originalCapacitiesInputParts {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
    let graphWord := encodeSteinerUnaryForestOriginalRoundingContext h graph
    input = graphWord++originalCapacitiesGraphEnd::input.drop (graphWord.length+1) := by
  simp only [encodeSteinerUnaryForestOriginalCapacities,encodeSteinerUnaryForestOriginalFinalTable,
    encodeSteinerUnaryForestOriginalWeightedInput,encodeSteinerUnaryForestOriginalRoundingContext,originalCapacitiesGraphEnd,
    List.map_append,List.map_cons]
  simp [List.drop_append]

private theorem originalCapacitiesGraphClean {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    originalCapacitiesGraphEnd ∉ encodeSteinerUnaryForestOriginalRoundingContext h graph := by
  intro present
  simp only [encodeSteinerUnaryForestOriginalRoundingContext,encodeSteinerUnaryForestOriginalStartup,
    encodeSteinerUnaryForestPriceFields,List.map_map] at present
  obtain ⟨value,_,same⟩ := List.mem_map.mp present
  change Sum.inl (steinerForestOriginalStartupPriceSymbol (steinerForestPriceTableInputSymbol value)) = originalCapacitiesGraphEnd at same
  have wrong := Sum.inl.inj same
  unfold steinerForestOriginalStartupPriceSymbol at wrong
  split at wrong
  · contradiction
  · simp only [steinerForestPriceTableInputSymbol,steinerForestWeightedStartupBoundary,Sum.inr.injEq,reduceCtorEq] at wrong

private abbrev OriginalCapacitiesContext := steinerUnaryForestOriginalRoundingContextMachine
private abbrev OriginalCapacitiesTable := steinerUnaryForestOriginalFinalTableMachine
private abbrev OriginalCapacitiesEvaluate := steinerUnaryWeightedStoredCapacitiesMachine
private instance : Fintype OriginalCapacitiesContext.Λ := OriginalCapacitiesContext.ΛFin
private instance : Fintype OriginalCapacitiesContext.σ := OriginalCapacitiesContext.σFin
private instance : Fintype OriginalCapacitiesTable.Λ := OriginalCapacitiesTable.ΛFin
private instance : Fintype OriginalCapacitiesTable.σ := OriginalCapacitiesTable.σFin
private instance : Fintype OriginalCapacitiesEvaluate.Λ := OriginalCapacitiesEvaluate.ΛFin
private instance : Fintype OriginalCapacitiesEvaluate.σ := OriginalCapacitiesEvaluate.σFin

private inductive OriginalCapacitiesMove where
  | splitGraph | feedGraph | reverseContext | prependContext
  deriving DecidableEq
private instance : Fintype OriginalCapacitiesMove where
  elems := {.splitGraph,.feedGraph,.reverseContext,.prependContext}
  complete := by intro part; cases part <;> simp

private inductive OriginalCapacitiesLabel where
  | move (part : OriginalCapacitiesMove) | copyGraph | restoreGraphCopy | writeArrivalsMarker
  | context (state : OriginalCapacitiesContext.Λ) | table (state : OriginalCapacitiesTable.Λ)
  | evaluate (state : OriginalCapacitiesEvaluate.Λ) | finish
  deriving Fintype

private abbrev OriginalCapacitiesRegister := Option OriginalCapacitiesSymbol × OriginalCapacitiesContext.σ ×
  OriginalCapacitiesTable.σ × OriginalCapacitiesEvaluate.σ
private abbrev OriginalCapacitiesCode := StackMachineTag.Program (Fin 78) OriginalCapacitiesSymbol OriginalCapacitiesLabel OriginalCapacitiesRegister
private abbrev OriginalCapacitiesTapes := Fin 78 → List OriginalCapacitiesSymbol

private def originalCapacitiesRegister (seen : Option OriginalCapacitiesSymbol) : OriginalCapacitiesRegister :=
  (seen,OriginalCapacitiesContext.initialState,OriginalCapacitiesTable.initialState,OriginalCapacitiesEvaluate.initialState)
private def originalCapacitiesInitial := originalCapacitiesRegister none

private def originalCapacitiesContextSlots : Fin 42 ↪ Fin 78 := (Fin.castLEEmb (by decide)).trans (Equiv.swap (25 : Fin 78) 77).toEmbedding
private def originalCapacitiesTableSlots : Fin 75 ↪ Fin 78 := Fin.castLEEmb (by decide)
private def originalCapacitiesEvaluateSlots : Fin 24 ↪ Fin 78 := (Fin.castLEEmb (by decide)).trans (Equiv.swap (11 : Fin 78) 2).toEmbedding

private def originalCapacitiesContextTag : StackMachineTag OriginalCapacitiesSymbol OriginalCapacitiesSymbol
    OriginalCapacitiesContext.Λ OriginalCapacitiesLabel OriginalCapacitiesContext.σ OriginalCapacitiesRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .context
  writeRegister state := (none,state,OriginalCapacitiesTable.initialState,OriginalCapacitiesEvaluate.initialState)
  readRegister state := state.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalCapacitiesTableTag : StackMachineTag OriginalCapacitiesSymbol OriginalCapacitiesSymbol
    OriginalCapacitiesTable.Λ OriginalCapacitiesLabel OriginalCapacitiesTable.σ OriginalCapacitiesRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .table
  writeRegister state := (none,OriginalCapacitiesContext.initialState,state,OriginalCapacitiesEvaluate.initialState)
  readRegister state := state.2.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalCapacitiesEvaluateTag : StackMachineTag SteinerWeightedCapacityTableSymbol OriginalCapacitiesSymbol
    OriginalCapacitiesEvaluate.Λ OriginalCapacitiesLabel OriginalCapacitiesEvaluate.σ OriginalCapacitiesRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeLabel := .evaluate
  writeRegister state := (none,OriginalCapacitiesContext.initialState,OriginalCapacitiesTable.initialState,state)
  readRegister state := state.2.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalCapacitiesMove (source target : Fin 78) (apart : source ≠ target)
    (delimiter : Option OriginalCapacitiesSymbol) (part : OriginalCapacitiesMove) (after : OriginalCapacitiesLabel) :
    StackPrefixMove (Fin 78) OriginalCapacitiesSymbol OriginalCapacitiesLabel OriginalCapacitiesRegister where
  source := source
  destination := target
  apart := apart
  delimiter := delimiter
  insert := []
  again := .move part
  after := some after
  initial := originalCapacitiesInitial
  record := originalCapacitiesRegister
  read := Prod.fst
  read_record _ := rfl

private def originalCapacitiesTransfer : OriginalCapacitiesMove →
    StackPrefixMove (Fin 78) OriginalCapacitiesSymbol OriginalCapacitiesLabel OriginalCapacitiesRegister
  | .splitGraph => originalCapacitiesMove 45 75 (by decide) (some originalCapacitiesGraphEnd) .splitGraph .copyGraph
  | .feedGraph => originalCapacitiesMove 75 45 (by decide) none .feedGraph (.table OriginalCapacitiesTable.main)
  | .reverseContext => originalCapacitiesMove 77 75 (by decide) none .reverseContext (.move .prependContext)
  | .prependContext => originalCapacitiesMove 75 2 (by decide) none .prependContext (.evaluate OriginalCapacitiesEvaluate.main)

private def originalCapacitiesCopy : StackWordCopy (Fin 78) OriginalCapacitiesSymbol OriginalCapacitiesLabel OriginalCapacitiesRegister where
  source := 75
  scratch := 76
  destination := 38
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyGraph
  restore := .restoreGraphCopy
  after := some (.context OriginalCapacitiesContext.main)
  initial := originalCapacitiesInitial
  record := originalCapacitiesRegister
  read := Prod.fst
  read_record _ := rfl

private instance : DecidableEq OriginalCapacitiesSymbol :=
  @instDecidableEqSum _ _ instDecidableEqSteinerForestWeightedStartupSymbol
    (inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))))

private def originalCapacitiesProgram : OriginalCapacitiesLabel → OriginalCapacitiesCode
  | .move part => (originalCapacitiesTransfer part).code
  | .copyGraph => originalCapacitiesCopy.scanCode
  | .restoreGraphCopy => originalCapacitiesCopy.restorePart.code
  | .writeArrivalsMarker => push 45 (fun _ => originalCapacitiesGraphEnd)
    (load (fun _ => originalCapacitiesInitial) (goto fun _ => .move .feedGraph))
  | .context state => StackIndexEmbedding.statement originalCapacitiesContextSlots
    (originalCapacitiesContextTag.returningStatement .writeArrivalsMarker (OriginalCapacitiesContext.m state))
  | .table state => StackIndexEmbedding.statement originalCapacitiesTableSlots
    (originalCapacitiesTableTag.returningStatement (.move .reverseContext) (OriginalCapacitiesTable.m state))
  | .evaluate state => StackIndexEmbedding.statement originalCapacitiesEvaluateSlots
    (originalCapacitiesEvaluateTag.returningStatement .finish (OriginalCapacitiesEvaluate.m state))
  | .finish => load (fun _ => originalCapacitiesInitial) halt

/-- One original trace produces the permanent context and the final weighted table, then evaluates the capacities. -/
abbrev steinerUnaryForestOriginalCapacitiesMachine : FinTM2 where
  K := Fin 78
  k₀ := 45
  k₁ := 22
  Γ _ := OriginalCapacitiesSymbol
  Λ := OriginalCapacitiesLabel
  σ := OriginalCapacitiesRegister
  m := originalCapacitiesProgram
  main := .move .splitGraph
  initialState := originalCapacitiesInitial

private def originalCapacitiesTapes (fields : List (Fin 78 × List OriginalCapacitiesSymbol)) : OriginalCapacitiesTapes :=
  fields.foldr (fun field tapes => Function.update tapes field.1 field.2) (fun _ => [])

private def originalCapacitiesCfg (label : Option OriginalCapacitiesLabel) (tapes : OriginalCapacitiesTapes) :
    steinerUnaryForestOriginalCapacitiesMachine.Cfg := ⟨label,originalCapacitiesInitial,tapes⟩
private abbrev OriginalCapacitiesRun (a b : steinerUnaryForestOriginalCapacitiesMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestOriginalCapacitiesMachine.step a (some b) clock

private def originalCapacitiesOne {a b : steinerUnaryForestOriginalCapacitiesMachine.Cfg}
    (transition : steinerUnaryForestOriginalCapacitiesMachine.step a = some b) : OriginalCapacitiesRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩
private def originalCapacitiesThen {a b c : steinerUnaryForestOriginalCapacitiesMachine.Cfg} {x y : ℕ}
    (first : OriginalCapacitiesRun a b x) (last : OriginalCapacitiesRun b c y) : OriginalCapacitiesRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private def originalCapacitiesMoveAll (part :
      StackPrefixMove (Fin 78) OriginalCapacitiesSymbol OriginalCapacitiesLabel OriginalCapacitiesRegister)
    (on : originalCapacitiesProgram part.again = part.code) (word : List OriginalCapacitiesSymbol)
    (before after : OriginalCapacitiesTapes) (shape : before part.source = word) (delimiter : part.delimiter = none)
    (tapes : part.afterTapes word [] before = after) (reset : part.initial = originalCapacitiesInitial) :
    OriginalCapacitiesRun (originalCapacitiesCfg (some part.again) before) (originalCapacitiesCfg part.after after) (word.length+1) := by
  have run := part.runAll on word before shape delimiter
  rw [tapes,reset] at run
  exact run

private def originalCapacitiesReadGraph {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
    let graphWord := encodeSteinerUnaryForestOriginalRoundingContext h graph
    let rest := raw.drop (graphWord.length+1)
    OriginalCapacitiesRun (originalCapacitiesCfg (some (.move .splitGraph)) (originalCapacitiesTapes [(45,raw)]))
      (originalCapacitiesCfg (some (.context OriginalCapacitiesContext.main))
        (originalCapacitiesTapes [(38,graphWord),(45,rest),(75,graphWord.reverse)])) (graphWord.length+1+(2*graphWord.length+2)) := by
  let raw := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
  let graphWord := encodeSteinerUnaryForestOriginalRoundingContext h graph
  let rest := raw.drop (graphWord.length+1)
  let first := originalCapacitiesTapes [(45,raw)]
  let parked := originalCapacitiesTapes [(45,rest),(75,graphWord.reverse)]
  let move := originalCapacitiesTransfer .splitGraph
  have shape : first move.source = graphWord++originalCapacitiesGraphEnd::rest := originalCapacitiesInputParts h graph arrivals
  have allowed (symbol : OriginalCapacitiesSymbol) (member : symbol ∈ graphWord) : move.accept (some symbol) = true := by
    have distinct : symbol ≠ originalCapacitiesGraphEnd := fun same => originalCapacitiesGraphClean h graph (same ▸ member)
    simp [move,StackPrefixMove.accept,originalCapacitiesTransfer,originalCapacitiesMove,distinct]
  have extracted := move.run (host := originalCapacitiesProgram) rfl graphWord (originalCapacitiesGraphEnd::rest) first shape allowed rfl
  have next : move.afterTapes graphWord (originalCapacitiesGraphEnd::rest) first = parked := by
    change Function.update (Function.update first (75 : Fin 78) ([]++graphWord.reverse++first 75)) 45 rest = parked
    have empty : first 75 = [] := rfl
    rw [empty,List.nil_append,List.append_nil]
    unfold first parked originalCapacitiesTapes
    simp only [List.foldr_cons,List.foldr_nil]
    rw [Function.update_comm (by decide : (45 : Fin 78) ≠ 75),Function.update_idem]
  rw [next] at extracted
  have copy := originalCapacitiesCopy.run (host := originalCapacitiesProgram) rfl rfl graphWord.reverse parked rfl rfl
  have vacant : parked 38 = [] := rfl
  change OriginalCapacitiesRun (originalCapacitiesCfg (some .copyGraph) parked)
    (originalCapacitiesCfg (some (.context OriginalCapacitiesContext.main))
      (Function.update parked 38 (graphWord.reverse.reverse++parked 38))) (2*graphWord.reverse.length+2) at copy
  rw [List.reverse_reverse,vacant,List.append_nil,List.length_reverse] at copy
  exact originalCapacitiesThen (show OriginalCapacitiesRun _ _ _ from extracted) copy

private noncomputable def originalCapacitiesContextRun {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (rest : List OriginalCapacitiesSymbol) :
    let graphWord := encodeSteinerUnaryForestOriginalRoundingContext h graph
    let context := (steinerUnaryForestRoundingContextFromStartupAnswer h graph).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
    OriginalCapacitiesRun (originalCapacitiesCfg (some (.context OriginalCapacitiesContext.main))
      (originalCapacitiesTapes [(38,graphWord),(45,rest),(75,graphWord.reverse)]))
      (originalCapacitiesCfg (some .writeArrivalsMarker) (originalCapacitiesTapes [(77,context),(45,rest),(75,graphWord.reverse)]))
      ((steinerUnaryForestOriginalRoundingContextClock h).eval graphWord.length) := by
  let graphWord := encodeSteinerUnaryForestOriginalRoundingContext h graph
  let context := (steinerUnaryForestRoundingContextFromStartupAnswer h graph).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
  let spare := originalCapacitiesTapes [(45,rest),(75,graphWord.reverse)]
  have vacant (slot : Fin 42) : spare (originalCapacitiesContextSlots slot) = [] := by fin_cases slot <;> rfl
  have first := StackIndexEmbedding.mountedReturn_singleton originalCapacitiesContextSlots originalCapacitiesContextTag .writeArrivalsMarker
    spare vacant rfl (initList OriginalCapacitiesContext graphWord) 38 graphWord (.context OriginalCapacitiesContext.main)
    originalCapacitiesInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton originalCapacitiesContextSlots originalCapacitiesContextTag .writeArrivalsMarker
    spare vacant rfl (haltList OriginalCapacitiesContext context) 25 context .writeArrivalsMarker originalCapacitiesInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalCapacitiesContextSlots originalCapacitiesContextTag .writeArrivalsMarker spare
    (base := OriginalCapacitiesContext.m) (host := originalCapacitiesProgram) (fun _ => rfl)
    (steinerUnaryForestOriginalRoundingContextMachine_run h graph)
  rw [first,last] at run
  exact run

private def originalCapacitiesRestoreInput {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (context : List OriginalCapacitiesSymbol) :
    let raw := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
    let graphWord := encodeSteinerUnaryForestOriginalRoundingContext h graph
    let rest := raw.drop (graphWord.length+1)
    OriginalCapacitiesRun (originalCapacitiesCfg (some .writeArrivalsMarker)
      (originalCapacitiesTapes [(77,context),(45,rest),(75,graphWord.reverse)]))
      (originalCapacitiesCfg (some (.table OriginalCapacitiesTable.main)) (originalCapacitiesTapes [(45,raw),(77,context)])) (graphWord.length+2) := by
  let raw := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
  let graphWord := encodeSteinerUnaryForestOriginalRoundingContext h graph
  let rest := raw.drop (graphWord.length+1)
  let before := originalCapacitiesTapes [(77,context),(45,rest),(75,graphWord.reverse)]
  let marked := originalCapacitiesTapes [(45,originalCapacitiesGraphEnd::rest),(77,context),(75,graphWord.reverse)]
  have stamp : OriginalCapacitiesRun (originalCapacitiesCfg (some .writeArrivalsMarker) before)
      (originalCapacitiesCfg (some (.move .feedGraph)) marked) 1 := by
    apply originalCapacitiesOne
    change some (originalCapacitiesCfg (some (.move .feedGraph)) (Function.update before 45 (originalCapacitiesGraphEnd::before 45))) = _
    have here : before 45 = rest := rfl
    rw [here]
    unfold before marked originalCapacitiesTapes
    simp only [List.foldr_cons,List.foldr_nil]
    rw [Function.update_comm (by decide : (77 : Fin 78) ≠ 45),Function.update_idem]
    rw [Function.update_comm (by decide : (45 : Fin 78) ≠ 77)]
  let part := originalCapacitiesTransfer .feedGraph
  let target := originalCapacitiesTapes [(45,raw),(77,context)]
  have restored : part.afterTapes graphWord.reverse [] marked = target := by
    change Function.update (Function.update marked (45 : Fin 78) ([]++graphWord.reverse.reverse++marked 45)) 75 [] = _
    have tail : marked 45 = originalCapacitiesGraphEnd::rest := rfl
    rw [tail,List.nil_append,List.reverse_reverse,← originalCapacitiesInputParts h graph arrivals]
    unfold marked target
    funext slot
    by_cases active : slot = 45
    · subst slot; rfl
    · by_cases retained : slot = 77
      · subst slot; rfl
      · by_cases archive : slot = 75
        · subst slot; rfl
        · simp [originalCapacitiesTapes,Function.update_of_ne,active,retained,archive]
  have feed := originalCapacitiesMoveAll part rfl graphWord.reverse marked target rfl rfl restored rfl
  rw [List.length_reverse] at feed
  have run := originalCapacitiesThen stamp feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(graphWord.length+1) ≤ graphWord.length+2
  omega

private noncomputable def originalCapacitiesTableRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (context : List OriginalCapacitiesSymbol) :
    let raw := encodeSteinerUnaryForestOriginalFinalTable h graph arrivals
    let table := (steinerUnaryForestOriginalFinalTableAnswer h graph arrivals).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
    OriginalCapacitiesRun (originalCapacitiesCfg (some (.table OriginalCapacitiesTable.main)) (originalCapacitiesTapes [(45,raw),(77,context)]))
      (originalCapacitiesCfg (some (.move .reverseContext)) (originalCapacitiesTapes [(2,table),(77,context)]))
      ((steinerUnaryForestOriginalFinalTableClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalFinalTable h graph arrivals
  let table := (steinerUnaryForestOriginalFinalTableAnswer h graph arrivals).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
  let spare := originalCapacitiesTapes [(77,context)]
  have vacant (slot : Fin 75) : spare (originalCapacitiesTableSlots slot) = [] := by
    have outside : originalCapacitiesTableSlots slot ≠ 77 := by
      intro equal
      have width : (originalCapacitiesTableSlots slot).val < 75 := slot.isLt
      rw [equal] at width
      exact (by decide : ¬(77 : Fin 78).val < 75) width
    simp [spare,originalCapacitiesTapes,Function.update_of_ne,outside]
  have first := StackIndexEmbedding.mountedReturn_singleton originalCapacitiesTableSlots originalCapacitiesTableTag (.move .reverseContext)
    spare vacant rfl (initList OriginalCapacitiesTable raw) 45 raw (.table OriginalCapacitiesTable.main) originalCapacitiesInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton originalCapacitiesTableSlots originalCapacitiesTableTag (.move .reverseContext)
    spare vacant rfl (haltList OriginalCapacitiesTable table) 2 table (.move .reverseContext) originalCapacitiesInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalCapacitiesTableSlots originalCapacitiesTableTag (.move .reverseContext) spare
    (base := OriginalCapacitiesTable.m) (host := originalCapacitiesProgram) (fun _ => rfl)
    (steinerUnaryForestOriginalFinalTableMachine_run h graph arrivals)
  rw [first,last] at run
  exact run

private def originalCapacitiesJoin (context table : List OriginalCapacitiesSymbol) :
    OriginalCapacitiesRun (originalCapacitiesCfg (some (.move .reverseContext)) (originalCapacitiesTapes [(2,table),(77,context)]))
      (originalCapacitiesCfg (some (.evaluate OriginalCapacitiesEvaluate.main)) (originalCapacitiesTapes [(2,context++table)]))
      (2*context.length+2) := by
  let first := originalCapacitiesTransfer .reverseContext
  let second := originalCapacitiesTransfer .prependContext
  let before := originalCapacitiesTapes [(2,table),(77,context)]
  let reversed := originalCapacitiesTapes [(2,table),(75,context.reverse)]
  let packed := originalCapacitiesTapes [(2,context++table)]
  have firstTapes : first.afterTapes context [] before = reversed := by
    change Function.update (Function.update before (75 : Fin 78) ([]++context.reverse++before 75)) 77 [] = _
    have empty : before 75 = [] := rfl
    rw [empty,List.nil_append,List.append_nil]
    unfold before reversed
    funext slot
    by_cases active : slot = 2
    · subst slot; rfl
    · by_cases scratch : slot = 75
      · subst slot; rfl
      · by_cases stored : slot = 77
        · subst slot; rfl
        · simp [originalCapacitiesTapes,Function.update_of_ne,active,scratch,stored]
  have secondTapes : second.afterTapes context.reverse [] reversed = packed := by
    change Function.update (Function.update reversed (2 : Fin 78) ([]++context.reverse.reverse++reversed 2)) 75 [] = _
    have here : reversed 2 = table := rfl
    rw [here,List.nil_append,List.reverse_reverse]
    unfold reversed packed
    funext slot
    by_cases active : slot = 2
    · subst slot; rfl
    · by_cases scratch : slot = 75
      · subst slot; rfl
      · simp [originalCapacitiesTapes,Function.update_of_ne,active,scratch]
  have back := originalCapacitiesMoveAll first rfl context before reversed rfl rfl firstTapes rfl
  have joined := originalCapacitiesMoveAll second rfl context.reverse reversed packed rfl rfl secondTapes rfl
  rw [List.length_reverse] at joined
  have both := originalCapacitiesThen back joined
  exact ⟨both.toEvalsTo,both.steps_le_m.trans (by omega)⟩

private def originalCapacitiesPacked {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) : List SteinerWeightedCapacityTableSymbol :=
  let G := graph.toFinset
  let prepared := steinerUnaryWeightedForestInput G h arrivals
  let rows := (steinerWeightedStoredTraceFromZeroRows prepared.paid prepared.prices prepared.requests).1
  let scale := forestScale G h
  encodeSteinerUnaryWeightedStoredCapacities (steinerForestIndexedIntrinsicFreeRows G h) scale.bits scale rows

private theorem originalCapacitiesPackedParts {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    originalCapacitiesPacked h graph arrivals =
      steinerUnaryForestRoundingContextFromStartupAnswer h graph++steinerUnaryForestOriginalFinalTableAnswer h graph arrivals := by
  unfold originalCapacitiesPacked
  dsimp only
  rw [encodeSteinerUnaryWeightedStoredCapacities_context]
  rfl

private noncomputable def originalCapacitiesEvaluateRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    let input := originalCapacitiesPacked h graph arrivals
    let output := steinerUnaryForestOriginalCapacitiesAnswer h graph arrivals
    OriginalCapacitiesRun (originalCapacitiesCfg (some (.evaluate OriginalCapacitiesEvaluate.main))
      (originalCapacitiesTapes [(2,input.map Sum.inr)]))
      (originalCapacitiesCfg (some .finish) (originalCapacitiesTapes [(22,output.map Sum.inr)]))
      (steinerUnaryWeightedStoredCapacitiesClock.eval input.length) := by
  let G := graph.toFinset
  let prepared := steinerUnaryWeightedForestInput G h arrivals
  let rows := (steinerWeightedStoredTraceFromZeroRows prepared.paid prepared.prices prepared.requests).1
  let scale := forestScale G h
  let input := originalCapacitiesPacked h graph arrivals
  let output := steinerUnaryForestOriginalCapacitiesAnswer h graph arrivals
  let spare := originalCapacitiesTapes []
  have vacant (slot : Fin 24) : spare (originalCapacitiesEvaluateSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton originalCapacitiesEvaluateSlots originalCapacitiesEvaluateTag .finish
    spare vacant (initList OriginalCapacitiesEvaluate input) 11 input (.evaluate OriginalCapacitiesEvaluate.main)
    originalCapacitiesInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton originalCapacitiesEvaluateSlots originalCapacitiesEvaluateTag .finish
    spare vacant (haltList OriginalCapacitiesEvaluate output) 22 output .finish originalCapacitiesInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalCapacitiesEvaluate input (some output) (steinerUnaryWeightedStoredCapacitiesClock.eval input.length) :=
    steinerUnaryWeightedStoredCapacitiesMachine_run (steinerForestIndexedIntrinsicFreeRows G h) scale.bits scale rows
  have run := StackIndexEmbedding.mountedReturn_run originalCapacitiesEvaluateSlots originalCapacitiesEvaluateTag .finish spare
    (base := OriginalCapacitiesEvaluate.m) (host := originalCapacitiesProgram) (fun _ => rfl) child
  rw [first,last] at run
  exact run

private def originalCapacitiesFinish (word : List OriginalCapacitiesSymbol) :
    OriginalCapacitiesRun (originalCapacitiesCfg (some .finish) (originalCapacitiesTapes [(22,word)]))
      (haltList steinerUnaryForestOriginalCapacitiesMachine word) 1 := by
  apply originalCapacitiesOne
  change some (originalCapacitiesCfg none (originalCapacitiesTapes [(22,word)])) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk none originalCapacitiesInitial)
  funext slot
  by_cases here : slot = 22
  · subst slot; rfl
  · simp [originalCapacitiesTapes,here]

private noncomputable def originalCapacitiesContextBound (h : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let N := Polynomial.C 6*X*(X+Polynomial.C 1)^h
  let B := Polynomial.C 3*X+Polynomial.C 11+N^3+N^2
  let A := N+Polynomial.C 3*(B+(B^2+B)+Polynomial.C 1)+Polynomial.C 2
  A+(A^3+A^2)+(A^2+Polynomial.C 5*A+Polynomial.C 6)+Polynomial.C 2+Polynomial.C 4

private theorem originalCapacitiesContextBound_eval (h X : ℕ) :
    (originalCapacitiesContextBound h).eval X =
      steinerUnaryForestRoundingContextFrameBound (steinerUnaryForestOriginalWeightedFixedBound h X)+4 := by
  simp only [originalCapacitiesContextBound,steinerUnaryForestRoundingContextFrameBound,steinerUnaryForestOriginalWeightedFixedBound,
    steinerUnaryForestPriceInputSizeBound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]

private theorem originalCapacitiesPoly_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b lower
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower _))

private theorem originalCapacitiesGraphLength {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    (encodeSteinerUnaryForestOriginalRoundingContext h graph).length ≤ (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).length := by
  have shape := congrArg List.length (originalCapacitiesInputParts h graph arrivals)
  simp only [List.length_append,List.length_cons] at shape
  omega

private theorem originalCapacitiesContextLength {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    (steinerUnaryForestRoundingContextFromStartupAnswer h graph).length ≤
      (originalCapacitiesContextBound h).eval (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).length := by
  have first := steinerUnaryForestOriginalRoundingContextAnswer_length_le h graph
  let raw := encodeSteinerUnaryForestOriginalRoundingContext h graph
  change (steinerUnaryForestRoundingContextFromStartupAnswer h graph).length ≤
    steinerUnaryForestRoundingContextFrameBound (steinerUnaryForestOriginalWeightedFixedBound h raw.length)+4 at first
  rw [← originalCapacitiesContextBound_eval h raw.length] at first
  exact first.trans (originalCapacitiesPoly_mono _ (originalCapacitiesGraphLength h graph arrivals))

private theorem originalCapacitiesPackedLength {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    (originalCapacitiesPacked h graph arrivals).length ≤
      ((originalCapacitiesContextBound h)+(steinerUnaryForestOriginalFinalTableFrame h)).eval
        (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).length := by
  rw [originalCapacitiesPackedParts]
  simp only [List.length_append,Polynomial.eval_add]
  exact Nat.add_le_add (originalCapacitiesContextLength h graph arrivals) (steinerUnaryForestOriginalFinalTableAnswer_length_le h graph arrivals)

/-- A polynomial bound for the signed result word in terms of the original input length. -/
noncomputable def steinerUnaryForestOriginalCapacitiesFrame (h : ℕ) : Polynomial ℕ :=
  let X := originalCapacitiesContextBound h+steinerUnaryForestOriginalFinalTableFrame h
  Polynomial.C 2*(X+X*(Polynomial.C 2*X+Polynomial.C 6))

theorem steinerUnaryForestOriginalCapacitiesAnswer_length_le {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    (steinerUnaryForestOriginalCapacitiesAnswer h graph arrivals).length ≤
      (steinerUnaryForestOriginalCapacitiesFrame h).eval (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).length := by
  let G := graph.toFinset
  let prepared := steinerUnaryWeightedForestInput G h arrivals
  let rows := (steinerWeightedStoredTraceFromZeroRows prepared.paid prepared.prices prepared.requests).1
  let scale := forestScale G h
  let packed := (originalCapacitiesPacked h graph arrivals).length
  let bound := (originalCapacitiesContextBound h+steinerUnaryForestOriginalFinalTableFrame h).eval
    (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).length
  have answer := steinerUnaryWeightedStoredCapacitiesAnswer_length_le (steinerForestIndexedIntrinsicFreeRows G h) scale.bits scale rows
  change (steinerUnaryForestOriginalCapacitiesAnswer h graph arrivals).length ≤
    2*steinerUnaryWeightedStoredCapacitiesFrameBound packed at answer
  have fits : packed ≤ bound := originalCapacitiesPackedLength h graph arrivals
  have expanded : steinerUnaryWeightedStoredCapacitiesFrameBound packed ≤
      bound+bound*(2*bound+6) :=
    Nat.add_le_add fits (Nat.mul_le_mul fits (Nat.add_le_add_right (Nat.mul_le_mul_left 2 fits) 6))
  have final := answer.trans (Nat.mul_le_mul_left 2 expanded)
  simpa only [steinerUnaryForestOriginalCapacitiesFrame,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,bound] using final

/-- The native charged table and the permanent context both have polynomial size at fixed height. -/
noncomputable def steinerUnaryForestOriginalCapacitiesClock (h : ℕ) : Polynomial ℕ :=
  let C := originalCapacitiesContextBound h
  let F := steinerUnaryForestOriginalFinalTableFrame h
  steinerUnaryForestOriginalRoundingContextClock h+steinerUnaryForestOriginalFinalTableClock h+
    Polynomial.C 4*Polynomial.X+Polynomial.C 2*C+steinerUnaryWeightedStoredCapacitiesClock.comp (C+F)+Polynomial.C 8

/-- The complete native computation returns the exact signed clipping of the original forest's capacities. -/
noncomputable def steinerUnaryForestOriginalCapacitiesMachine_run {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
    TM2OutputsInTime steinerUnaryForestOriginalCapacitiesMachine raw
      (some ((steinerUnaryForestOriginalCapacitiesAnswer h graph arrivals).map Sum.inr)) ((steinerUnaryForestOriginalCapacitiesClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
  let graphWord := encodeSteinerUnaryForestOriginalRoundingContext h graph
  let suffix := raw.drop (graphWord.length+1)
  let context := (steinerUnaryForestRoundingContextFromStartupAnswer h graph).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
  let compact := (steinerUnaryForestOriginalFinalTableAnswer h graph arrivals).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
  let input := originalCapacitiesPacked h graph arrivals
  let output := (steinerUnaryForestOriginalCapacitiesAnswer h graph arrivals).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
  have split := originalCapacitiesReadGraph h graph arrivals
  have fixed := originalCapacitiesContextRun h graph suffix
  have restored := originalCapacitiesRestoreInput h graph arrivals context
  have table := originalCapacitiesTableRun h graph arrivals context
  have joined := originalCapacitiesJoin context compact
  have shape : input.map Sum.inr = context++compact := by
    change (originalCapacitiesPacked h graph arrivals).map Sum.inr = _
    rw [originalCapacitiesPackedParts,List.map_append]
  rw [← shape] at joined
  have evaluate := originalCapacitiesEvaluateRun h graph arrivals
  have finish := originalCapacitiesFinish output
  have run := originalCapacitiesThen (originalCapacitiesThen (originalCapacitiesThen (originalCapacitiesThen
    (originalCapacitiesThen (originalCapacitiesThen split fixed) restored) table) joined) evaluate) finish
  have initial : initList steinerUnaryForestOriginalCapacitiesMachine raw =
      originalCapacitiesCfg (some (.move .splitGraph)) (originalCapacitiesTapes [(45,raw)]) := by
    apply congrArg (TM2.Cfg.mk (some (OriginalCapacitiesLabel.move .splitGraph)) originalCapacitiesInitial)
    funext slot
    by_cases here : slot = 45
    · subst slot; rfl
    · simp [originalCapacitiesTapes,here]
  change EvalsToInTime _ (initList steinerUnaryForestOriginalCapacitiesMachine raw) (some (haltList _ output)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  let X := raw.length
  have graphSize : graphWord.length ≤ X := originalCapacitiesGraphLength h graph arrivals
  have contextSize : context.length ≤ (originalCapacitiesContextBound h).eval X := by
    simp only [context,List.length_map]
    exact originalCapacitiesContextLength h graph arrivals
  have fixedTime : (steinerUnaryForestOriginalRoundingContextClock h).eval graphWord.length ≤ (steinerUnaryForestOriginalRoundingContextClock h).eval X :=
    originalCapacitiesPoly_mono _ graphSize
  have evalTime : steinerUnaryWeightedStoredCapacitiesClock.eval input.length ≤
      steinerUnaryWeightedStoredCapacitiesClock.eval ((originalCapacitiesContextBound h+steinerUnaryForestOriginalFinalTableFrame h).eval X) :=
    originalCapacitiesPoly_mono _ (originalCapacitiesPackedLength h graph arrivals)
  change graphWord.length+1+(2*graphWord.length+2)+(steinerUnaryForestOriginalRoundingContextClock h).eval graphWord.length+
    (graphWord.length+2)+(steinerUnaryForestOriginalFinalTableClock h).eval X+(2*context.length+2)+
    steinerUnaryWeightedStoredCapacitiesClock.eval input.length+1 ≤ (steinerUnaryForestOriginalCapacitiesClock h).eval X
  simp only [steinerUnaryForestOriginalCapacitiesClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_X,Polynomial.eval_C]
  simp only [Polynomial.eval_add] at evalTime
  omega

/-- The intrinsic capacity table is computed natively in polynomial time at each fixed height. -/
noncomputable def steinerUnaryForestOriginalCapacitiesMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) => encodeSteinerUnaryForestOriginalCapacities h input.2.1 input.2.2)
      id (fun input => (steinerUnaryForestOriginalCapacitiesAnswer h input.2.1 input.2.2).map
        (Sum.inr : SteinerWeightedCapacityTableSymbol → OriginalCapacitiesSymbol)) where
  tm := steinerUnaryForestOriginalCapacitiesMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestOriginalCapacitiesClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestOriginalCapacitiesMachine_run h input.2.1 input.2.2

end OnlineReachabilityPreservers
