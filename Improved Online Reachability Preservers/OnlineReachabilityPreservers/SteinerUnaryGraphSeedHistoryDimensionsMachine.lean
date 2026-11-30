import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryGraphSeedBudgetMachine

/-! Count the histories using the vertex tally returned by the native graph dimension program. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SeedHistoryDimSymbol := SteinerUnaryCappedRowsSymbol
private abbrev SeedHistoryDimGraph (h : ℕ) := steinerUnaryGraphDimensionsMachine h
private abbrev SeedHistoryDimCount := steinerUnaryHistoryCountMachine
private abbrev SeedHistoryDimGraphLabel := (SeedHistoryDimGraph 0).Λ
private abbrev SeedHistoryDimGraphRegister := (SeedHistoryDimGraph 0).σ

private def seedHistDimWire (bit : Bool) : SeedHistoryDimSymbol := Sum.inr (some bit)
private def seedHistDimTally := seedHistDimWire true
private def seedHistDimBoundary : SeedHistoryDimSymbol := Sum.inr none
private def seedHistDimTallies (count : ℕ) : List SeedHistoryDimSymbol := List.replicate count seedHistDimTally

/-- Prefix the exact history count to the already prepared graph dimensions. -/
def steinerUnaryGraphSeedHistoryDimensionsAnswer (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) : List SteinerUnaryCappedRowsSymbol :=
  seedHistDimTallies (heightLexBlockCount n h)++seedHistDimBoundary::steinerUnaryGraphDimensionsAnswer h rows

private theorem seedHistDimThreeFields (vertices arcs width : ℕ) :
    (encodeSteinerUnaryDimensionSeedBudget (vertices,arcs,width)).map Sum.inr =
      seedHistDimTallies vertices++seedHistDimBoundary::(seedHistDimTallies arcs++seedHistDimBoundary::seedHistDimTallies width) := by
  change ((List.replicate vertices (some true)++none::(List.replicate arcs (some true)++none::
    List.replicate width (some true))).map Sum.inr) = _
  simp only [List.map_append,List.map_cons,List.map_replicate]
  rfl

/-- The output contains the exact history count, vertex count, distinct arc count, and proposal width. -/
theorem steinerUnaryGraphSeedHistoryDimensionsAnswer_fields (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    steinerUnaryGraphSeedHistoryDimensionsAnswer h rows =
      seedHistDimTallies (heightLexBlockCount n h)++seedHistDimBoundary::(seedHistDimTallies n++seedHistDimBoundary::
        (seedHistDimTallies rows.toFinset.card++seedHistDimBoundary::seedHistDimTallies ((forestScale rows.toFinset h).log2+1))) := by
  rw [steinerUnaryGraphSeedHistoryDimensionsAnswer,steinerUnaryGraphDimensionsAnswer,seedHistDimThreeFields]

private instance : Fintype SeedHistoryDimGraphLabel := (SeedHistoryDimGraph 0).ΛFin
private instance : Fintype SeedHistoryDimGraphRegister := (SeedHistoryDimGraph 0).σFin
private instance : Fintype SeedHistoryDimCount.Λ := SeedHistoryDimCount.ΛFin
private instance : Fintype SeedHistoryDimCount.σ := SeedHistoryDimCount.σFin

private inductive SeedHistoryDimMove where
  | saveVertex | countHeader | markVertex | restoreVertex | markBlock | restoreBlock
  deriving DecidableEq

private instance : Fintype SeedHistoryDimMove where
  elems := {.saveVertex,.countHeader,.markVertex,.restoreVertex,.markBlock,.restoreBlock}
  complete phase := by cases phase <;> decide

private inductive SeedHistoryDimLabel where
  | graph (label : SeedHistoryDimGraphLabel) | count (label : SeedHistoryDimCount.Λ)
  | move (phase : SeedHistoryDimMove) | copyVertex | restoreCopy
  deriving Fintype

private abbrev SeedHistoryDimRegister := Option SeedHistoryDimSymbol × SeedHistoryDimGraphRegister × SeedHistoryDimCount.σ
private abbrev SeedHistoryDimCode := StackMachineTag.Program (Fin 26) SeedHistoryDimSymbol SeedHistoryDimLabel SeedHistoryDimRegister

private def seedHistDimRegister (seen : Option SeedHistoryDimSymbol) : SeedHistoryDimRegister :=
  (seen,(SeedHistoryDimGraph 0).initialState,SeedHistoryDimCount.initialState)
private def seedHistDimInitial := seedHistDimRegister none
private def seedHistDimGraphLabel : SeedHistoryDimLabel := .graph (SeedHistoryDimGraph 0).main
private def seedHistDimCountLabel : SeedHistoryDimLabel := .count SeedHistoryDimCount.main

private def seedHistDimGraphSlots : Fin 26 ↪ Fin 26 := Fin.castLEEmb (by decide)
private def seedHistDimCountSlots : Fin 8 ↪ Fin 26 where
  toFun := fun slot => ⟨slot.val+8,by have := slot.isLt; omega⟩
  inj' := by
    intro i j equal
    apply Fin.ext
    have same := congrArg Fin.val equal
    change i.val+8 = j.val+8 at same
    omega

private def seedHistDimGraphTag : StackMachineTag SeedHistoryDimSymbol SeedHistoryDimSymbol SeedHistoryDimGraphLabel
    SeedHistoryDimLabel SeedHistoryDimGraphRegister SeedHistoryDimRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,SeedHistoryDimCount.initialState)
  readRegister r := r.2.1
  writeLabel := .graph
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedHistDimCountTag : StackMachineTag Bool SeedHistoryDimSymbol SeedHistoryDimCount.Λ SeedHistoryDimLabel
    SeedHistoryDimCount.σ SeedHistoryDimRegister where
  writeSymbol := seedHistDimWire
  readSymbol symbol := (Sum.getRight? symbol).join
  writeRegister r := (none,(SeedHistoryDimGraph 0).initialState,r)
  readRegister r := r.2.2
  writeLabel := .count
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedHistDimCopy : StackWordCopy (Fin 26) SeedHistoryDimSymbol SeedHistoryDimLabel SeedHistoryDimRegister where
  source := 16
  scratch := 17
  destination := 8
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyVertex
  restore := .restoreCopy
  after := some (.move .countHeader)
  initial := seedHistDimInitial
  record := seedHistDimRegister
  read := Prod.fst
  read_record _ := rfl

private def seedHistDimTransfer (source destination : Fin 26) (apart : source ≠ destination)
    (delimiter : Option SeedHistoryDimSymbol) (insert : List SeedHistoryDimSymbol) (phase : SeedHistoryDimMove)
    (after : Option SeedHistoryDimLabel) : StackPrefixMove (Fin 26) SeedHistoryDimSymbol SeedHistoryDimLabel SeedHistoryDimRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move phase
  after := after
  initial := seedHistDimInitial
  record := seedHistDimRegister
  read := Prod.fst
  read_record _ := rfl

private def seedHistDimHeader (h : ℕ) : List SeedHistoryDimSymbol := seedHistDimTallies h++[seedHistDimWire false]

private def seedHistDimMove (h : ℕ) : SeedHistoryDimMove → StackPrefixMove (Fin 26) SeedHistoryDimSymbol SeedHistoryDimLabel SeedHistoryDimRegister
  | .saveVertex => seedHistDimTransfer 0 16 (by decide) (some seedHistDimBoundary) [] .saveVertex (some .copyVertex)
  | .countHeader => seedHistDimTransfer 17 8 (by decide) none (seedHistDimHeader h) .countHeader (some seedHistDimCountLabel)
  | .markVertex => seedHistDimTransfer 17 0 (by decide) none [seedHistDimBoundary] .markVertex (some (.move .restoreVertex))
  | .restoreVertex => seedHistDimTransfer 16 0 (by decide) none [] .restoreVertex (some (.move .markBlock))
  | .markBlock => seedHistDimTransfer 17 0 (by decide) none [seedHistDimBoundary] .markBlock (some (.move .restoreBlock))
  | .restoreBlock => seedHistDimTransfer 12 0 (by decide) none [] .restoreBlock none

private def seedHistDimProgram (h : ℕ) : SeedHistoryDimLabel → SeedHistoryDimCode
  | .graph label => StackIndexEmbedding.statement seedHistDimGraphSlots
      (seedHistDimGraphTag.returningStatement (.move .saveVertex) ((SeedHistoryDimGraph h).m label))
  | .count label => StackIndexEmbedding.statement seedHistDimCountSlots
      (seedHistDimCountTag.returningStatement (.move .markVertex) (SeedHistoryDimCount.m label))
  | .move phase => (seedHistDimMove h phase).code
  | .copyVertex => seedHistDimCopy.scanCode
  | .restoreCopy => seedHistDimCopy.restorePart.code

/-- Compute graph-dependent dimensions and then count the histories from the live vertex tally. -/
abbrev steinerUnaryGraphSeedHistoryDimensionsMachine (h : ℕ) : FinTM2 where
  K := Fin 26
  k₀ := 5
  k₁ := 0
  Γ _ := SeedHistoryDimSymbol
  Λ := SeedHistoryDimLabel
  σ := SeedHistoryDimRegister
  m := seedHistDimProgram h
  main := seedHistDimGraphLabel
  initialState := seedHistDimInitial

private def seedHistDimTapes (fields : List (Fin 26 × List SeedHistoryDimSymbol)) : Fin 26 → List SeedHistoryDimSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def seedHistDimCfg (h : ℕ) (label : Option SeedHistoryDimLabel) (fields : List (Fin 26 × List SeedHistoryDimSymbol)) :
    (steinerUnaryGraphSeedHistoryDimensionsMachine h).Cfg := ⟨label,seedHistDimInitial,seedHistDimTapes fields⟩

private abbrev SeedHistDimRun {h : ℕ} (a b : (steinerUnaryGraphSeedHistoryDimensionsMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryGraphSeedHistoryDimensionsMachine h).step a (some b) time

private def seedHistDimThen {h : ℕ} {a b c : (steinerUnaryGraphSeedHistoryDimensionsMachine h).Cfg} {x y : ℕ}
    (first : SeedHistDimRun (h := h) a b x) (last : SeedHistDimRun (h := h) b c y) : SeedHistDimRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private def seedHistDimMoveAll (h : ℕ) (phase : SeedHistoryDimMove) (word : List SeedHistoryDimSymbol)
    (before after : List (Fin 26 × List SeedHistoryDimSymbol)) (delimiter : (seedHistDimMove h phase).delimiter = none)
    (input : seedHistDimTapes before (seedHistDimMove h phase).source = word)
    (ends : (seedHistDimMove h phase).afterTapes word [] (seedHistDimTapes before) = seedHistDimTapes after)
    (init : (seedHistDimMove h phase).initial = seedHistDimInitial) (start : (seedHistDimMove h phase).again = .move phase) :
    SeedHistDimRun (h := h) (seedHistDimCfg h (some (.move phase)) before) (seedHistDimCfg h (seedHistDimMove h phase).after after) (word.length+1) := by
  let part := seedHistDimMove h phase
  have on : seedHistDimProgram h part.again = part.code := by rw [show part.again = .move phase from start]; rfl
  have run := part.runAll (host := seedHistDimProgram h) on word (seedHistDimTapes before) input delimiter
  rw [show part.afterTapes _ _ _ = _ from ends,show part.initial = _ from init,show part.again = _ from start] at run
  exact run

private def seedHistDimTail (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) : List SeedHistoryDimSymbol :=
  seedHistDimTallies rows.toFinset.card++seedHistDimBoundary::seedHistDimTallies ((forestScale rows.toFinset h).log2+1)

private theorem seedHistDimGraphShape (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    steinerUnaryGraphDimensionsAnswer h rows = seedHistDimTallies n++seedHistDimBoundary::seedHistDimTail h rows := by
  exact seedHistDimThreeFields n rows.toFinset.card ((forestScale rows.toFinset h).log2+1)

private def seedHistDimInputCount (h n : ℕ) : List SeedHistoryDimSymbol := (encodeSteinerUnaryPowerInput h n).map seedHistDimWire
private def seedHistDimOutputCount (h n : ℕ) : List SeedHistoryDimSymbol := seedHistDimTallies (heightLexBlockCount n h)

private theorem seedHistDimInputCount_parts (h n : ℕ) :
    seedHistDimInputCount h n = seedHistDimHeader h++seedHistDimTallies n := by
  change ((List.replicate h true++false::List.replicate n true).map seedHistDimWire) = _
  simp only [List.map_append,List.map_cons,List.map_replicate,seedHistDimHeader,List.append_assoc,List.singleton_append]
  rfl

private theorem seedHistDimOutputCount_eq (h n : ℕ) :
    (steinerUnaryHistoryCountAnswer h n).map seedHistDimWire = seedHistDimOutputCount h n := by
  change (List.replicate (heightLexBlockCount n h) true).map seedHistDimWire = _
  rw [List.map_replicate]
  rfl

private noncomputable def seedHistDimRunGraph (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryGraphHopCodes rows
    let reply := seedHistDimTallies n++seedHistDimBoundary::seedHistDimTail h rows
    SeedHistDimRun (h := h) (seedHistDimCfg h (some seedHistDimGraphLabel) [(5,raw)])
      (seedHistDimCfg h (some (.move .saveVertex)) [(0,reply)]) (steinerUnaryGraphDimensionsTime h raw.length) := by
  let raw := encodeSteinerUnaryGraphHopCodes rows
  let out := steinerUnaryGraphDimensionsAnswer h rows
  let empty : Fin 26 → List SeedHistoryDimSymbol := fun _ => []
  let returned := SeedHistoryDimLabel.move SeedHistoryDimMove.saveVertex
  have entered := StackIndexEmbedding.mountedReturn_singleton seedHistDimGraphSlots seedHistDimGraphTag returned empty
    (fun _ => rfl) rfl (initList (SeedHistoryDimGraph h) raw) 5 raw seedHistDimGraphLabel seedHistDimInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_singleton seedHistDimGraphSlots seedHistDimGraphTag returned empty
    (fun _ => rfl) rfl (haltList (SeedHistoryDimGraph h) out) 0 out returned seedHistDimInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime (SeedHistoryDimGraph h) raw (some out) (steinerUnaryGraphDimensionsTime h raw.length) :=
    steinerUnaryGraphDimensionsMachine_run h rows
  have run := StackIndexEmbedding.mountedReturn_run seedHistDimGraphSlots seedHistDimGraphTag returned empty
    (base := (SeedHistoryDimGraph h).m) (host := seedHistDimProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  change SeedHistDimRun (h := h) (seedHistDimCfg h (some seedHistDimGraphLabel) [(5,raw)])
    (seedHistDimCfg h (some (.move .saveVertex)) [(0,out)]) _ at run
  rw [show out = _ from seedHistDimGraphShape h rows] at run
  exact run

private def seedHistDimPrepareCount (h n : ℕ) (tail : List SeedHistoryDimSymbol) :
    SeedHistDimRun (h := h) (seedHistDimCfg h (some (.move .saveVertex)) [(0,seedHistDimTallies n++seedHistDimBoundary::tail)])
      (seedHistDimCfg h (some seedHistDimCountLabel) [(0,tail),(8,seedHistDimInputCount h n),(16,seedHistDimTallies n)]) (3*n+4) := by
  let vertices := seedHistDimTallies n
  let before : List (Fin 26 × List SeedHistoryDimSymbol) := [(0,vertices++seedHistDimBoundary::tail)]
  let saved : List (Fin 26 × List SeedHistoryDimSymbol) := [(0,tail),(16,vertices)]
  let copied : List (Fin 26 × List SeedHistoryDimSymbol) := [(0,tail),(8,vertices),(16,vertices)]
  let framed : List (Fin 26 × List SeedHistoryDimSymbol) := [(0,tail),(8,seedHistDimInputCount h n),(16,vertices)]
  let move := seedHistDimMove h .saveVertex
  have reversible : vertices.reverse = vertices := by simp only [vertices,seedHistDimTallies,List.reverse_replicate]
  have allowed (symbol : SeedHistoryDimSymbol) (member : symbol ∈ vertices) : move.accept (some symbol) = true := by
    have same : symbol = seedHistDimTally := List.eq_of_mem_replicate member
    rw [same]
    rfl
  have start := move.run (host := seedHistDimProgram h) rfl vertices (seedHistDimBoundary::tail) (seedHistDimTapes before) rfl allowed rfl
  have savedEq : move.afterTapes vertices (seedHistDimBoundary::tail) (seedHistDimTapes before) = seedHistDimTapes saved := by
    change Function.update (Function.update (seedHistDimTapes before) (16 : Fin 26) ([]++vertices.reverse++[])) 0 tail = _
    rw [List.nil_append,List.append_nil,reversible]
    funext slot; fin_cases slot <;> rfl
  rw [savedEq] at start
  have copy := seedHistDimCopy.run (host := seedHistDimProgram h) rfl rfl vertices (seedHistDimTapes saved) rfl rfl
  have copiedEq : Function.update (seedHistDimTapes saved) (8 : Fin 26) (vertices.reverse++[]) = seedHistDimTapes copied := by
    rw [List.append_nil,reversible]
    funext slot; fin_cases slot <;> rfl
  change SeedHistDimRun (h := h) (seedHistDimCfg h (some .copyVertex) saved)
    ⟨some (.move .countHeader),seedHistDimInitial,Function.update (seedHistDimTapes saved) 8 (vertices.reverse++[])⟩ _ at copy
  rw [copiedEq] at copy
  have head := seedHistDimMoveAll h .countHeader [] copied framed rfl rfl (by
    change Function.update (Function.update (seedHistDimTapes copied) (8 : Fin 26) (seedHistDimHeader h++[]++vertices)) 17 [] = _
    rw [List.append_nil,← seedHistDimInputCount_parts]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := seedHistDimThen (seedHistDimThen start copy) head
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (vertices.length+1)+(2*vertices.length+2)+1 ≤ 3*n+4
  simp only [vertices,seedHistDimTallies,List.length_replicate]
  omega

private noncomputable def seedHistDimRunCount (h n : ℕ) (tail : List SeedHistoryDimSymbol) :
    let raw := encodeSteinerUnaryPowerInput h n
    let vertices := seedHistDimTallies n
    SeedHistDimRun (h := h) (seedHistDimCfg h (some seedHistDimCountLabel) [(0,tail),(8,seedHistDimInputCount h n),(16,vertices)])
      (seedHistDimCfg h (some (.move .markVertex)) [(0,tail),(12,seedHistDimOutputCount h n),(16,vertices)])
      (steinerUnaryHistoryCountTime h raw.length) := by
  let raw := encodeSteinerUnaryPowerInput h n
  let out := steinerUnaryHistoryCountAnswer h n
  let vertices := seedHistDimTallies n
  let passive := seedHistDimTapes [(0,tail),(16,vertices)]
  let returned := SeedHistoryDimLabel.move SeedHistoryDimMove.markVertex
  have spare (slot : Fin 8) : passive (seedHistDimCountSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton seedHistDimCountSlots seedHistDimCountTag returned passive spare
    (initList SeedHistoryDimCount raw) 0 raw seedHistDimCountLabel seedHistDimInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton seedHistDimCountSlots seedHistDimCountTag returned passive spare
    (haltList SeedHistoryDimCount out) 4 out returned seedHistDimInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime SeedHistoryDimCount raw (some out) (steinerUnaryHistoryCountTime h raw.length) :=
    steinerUnaryHistoryCountMachine_run h n
  have run := StackIndexEmbedding.mountedReturn_run seedHistDimCountSlots seedHistDimCountTag returned passive
    (base := SeedHistoryDimCount.m) (host := seedHistDimProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  have before : Function.update passive (seedHistDimCountSlots 0) (raw.map seedHistDimCountTag.writeSymbol) =
      seedHistDimTapes [(0,tail),(8,seedHistDimInputCount h n),(16,vertices)] := by funext slot; fin_cases slot <;> rfl
  have after : Function.update passive (seedHistDimCountSlots 4) (out.map seedHistDimCountTag.writeSymbol) =
      seedHistDimTapes [(0,tail),(12,seedHistDimOutputCount h n),(16,vertices)] := by
    change Function.update passive (12 : Fin 26) (out.map seedHistDimWire) = _
    rw [show out.map seedHistDimWire = _ from seedHistDimOutputCount_eq h n]
    funext slot; fin_cases slot <;> rfl
  rw [before,after] at run
  exact run

private def seedHistDimFinish (h n : ℕ) (tail : List SeedHistoryDimSymbol) :
    let vertices := seedHistDimTallies n
    let histories := seedHistDimOutputCount h n
    SeedHistDimRun (h := h) (seedHistDimCfg h (some (.move .markVertex)) [(0,tail),(12,histories),(16,vertices)])
      (seedHistDimCfg h none [(0,histories++seedHistDimBoundary::(vertices++seedHistDimBoundary::tail))]) (n+heightLexBlockCount n h+4) := by
  let vertices := seedHistDimTallies n
  let histories := seedHistDimOutputCount h n
  let dims := vertices++seedHistDimBoundary::tail
  let before : List (Fin 26 × List SeedHistoryDimSymbol) := [(0,tail),(12,histories),(16,vertices)]
  let marked : List (Fin 26 × List SeedHistoryDimSymbol) := [(0,seedHistDimBoundary::tail),(12,histories),(16,vertices)]
  let restored : List (Fin 26 × List SeedHistoryDimSymbol) := [(0,dims),(12,histories)]
  let ready : List (Fin 26 × List SeedHistoryDimSymbol) := [(0,seedHistDimBoundary::dims),(12,histories)]
  let after : List (Fin 26 × List SeedHistoryDimSymbol) := [(0,histories++seedHistDimBoundary::dims)]
  have vertexMark := seedHistDimMoveAll h .markVertex [] before marked rfl rfl (by funext slot; fin_cases slot <;> rfl) rfl rfl
  have vRev : vertices.reverse = vertices := by simp only [vertices,seedHistDimTallies,List.reverse_replicate]
  have restoreVertex := seedHistDimMoveAll h .restoreVertex vertices marked restored rfl rfl (by
    change Function.update (Function.update (seedHistDimTapes marked) (0 : Fin 26)
      ([]++vertices.reverse++(seedHistDimBoundary::tail))) 16 [] = _
    rw [List.nil_append,vRev]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have blockMark := seedHistDimMoveAll h .markBlock [] restored ready rfl rfl (by funext slot; fin_cases slot <;> rfl) rfl rfl
  have hRev : histories.reverse = histories := by simp only [histories,seedHistDimOutputCount,seedHistDimTallies,List.reverse_replicate]
  have restoreBlock := seedHistDimMoveAll h .restoreBlock histories ready after rfl rfl (by
    change Function.update (Function.update (seedHistDimTapes ready) (0 : Fin 26)
      ([]++histories.reverse++(seedHistDimBoundary::dims))) 12 [] = _
    rw [List.nil_append,hRev]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := seedHistDimThen (seedHistDimThen (seedHistDimThen vertexMark restoreVertex) blockMark) restoreBlock
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(vertices.length+1)+1+(histories.length+1) ≤ n+heightLexBlockCount n h+4
  simp only [vertices,histories,seedHistDimOutputCount,seedHistDimTallies,List.length_replicate]
  omega

private theorem seedHistDimVertices_le {n : ℕ} (rows : List (Fin n × Fin n)) : n ≤ (encodeSteinerUnaryGraphHopCodes rows).length := by
  simp only [encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,encodeSteinerUnaryArcEnumerationInput,
    List.length_map,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem seedHistDimCountLength (h n : ℕ) : (encodeSteinerUnaryPowerInput h n).length = h+n+1 := by
  change (List.replicate h true++false::List.replicate n true).length = _
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem seedHistDimPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro small big order
  change p.eval small ≤ p.eval big
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

private noncomputable def seedHistDimGraphClock (h : ℕ) : Polynomial ℕ := (steinerUnaryGraphDimensionsMachine_polytime h).time
private noncomputable def seedHistDimCountClock (h : ℕ) : Polynomial ℕ := (steinerUnaryHistoryCountMachine_polytime h).time

/-- Count the graph preparation, the history count, and each linear tape transfer. -/
noncomputable def steinerUnaryGraphSeedHistoryDimensionsClock (h : ℕ) : Polynomial ℕ :=
  seedHistDimGraphClock h+(seedHistDimCountClock h).comp (Polynomial.X+Polynomial.C (h+1))+
    Polynomial.C 4*Polynomial.X+(Polynomial.X+Polynomial.C 1)^h+Polynomial.C 8

/-- Obtain all four exact seed dimensions from the original unary graph in fixed-height polynomial time. -/
noncomputable def steinerUnaryGraphSeedHistoryDimensionsMachine_run (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryGraphHopCodes rows
    TM2OutputsInTime (steinerUnaryGraphSeedHistoryDimensionsMachine h) raw
      (some (steinerUnaryGraphSeedHistoryDimensionsAnswer h rows)) ((steinerUnaryGraphSeedHistoryDimensionsClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryGraphHopCodes rows
  let X := raw.length
  let tail := seedHistDimTail h rows
  let output := steinerUnaryGraphSeedHistoryDimensionsAnswer h rows
  have graph := seedHistDimRunGraph h rows
  have countFrame := seedHistDimPrepareCount h n tail
  have count := seedHistDimRunCount h n tail
  have finish := seedHistDimFinish h n tail
  have run := seedHistDimThen (seedHistDimThen (seedHistDimThen graph countFrame) count) finish
  have shape : output = seedHistDimOutputCount h n++seedHistDimBoundary::(seedHistDimTallies n++seedHistDimBoundary::tail) := by
    change steinerUnaryGraphSeedHistoryDimensionsAnswer h rows = _
    rw [steinerUnaryGraphSeedHistoryDimensionsAnswer,seedHistDimGraphShape]
    rfl
  have entered : seedHistDimCfg h (some seedHistDimGraphLabel) [(5,raw)] = initList (steinerUnaryGraphSeedHistoryDimensionsMachine h) raw := by
    apply congrArg (TM2.Cfg.mk (some seedHistDimGraphLabel) seedHistDimInitial)
    funext slot; fin_cases slot <;> rfl
  have returned : seedHistDimCfg h none [(0,output)] = haltList (steinerUnaryGraphSeedHistoryDimensionsMachine h) output := by
    apply congrArg (TM2.Cfg.mk none seedHistDimInitial)
    funext slot; fin_cases slot <;> rfl
  change SeedHistDimRun (h := h) (seedHistDimCfg h (some seedHistDimGraphLabel) [(5,raw)])
    (seedHistDimCfg h none [(0,seedHistDimOutputCount h n++seedHistDimBoundary::(seedHistDimTallies n++seedHistDimBoundary::tail))]) _ at run
  rw [entered,← shape,returned] at run
  have vFits : n ≤ X := seedHistDimVertices_le rows
  have hFits : heightLexBlockCount n h ≤ (X+1)^h := (heightLexBlockCount_le_pow n h).trans (Nat.pow_le_pow_left (by omega) _)
  have countLength : (encodeSteinerUnaryPowerInput h n).length ≤ X+(h+1) := by rw [seedHistDimCountLength]; omega
  have countTime : steinerUnaryHistoryCountTime h (encodeSteinerUnaryPowerInput h n).length ≤ (seedHistDimCountClock h).eval (X+(h+1)) := by
    rw [← steinerUnaryHistoryCountTime_eval]
    exact seedHistDimPolyMono _ countLength
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change steinerUnaryGraphDimensionsTime h X+(3*n+4)+steinerUnaryHistoryCountTime h (encodeSteinerUnaryPowerInput h n).length+
    (n+heightLexBlockCount n h+4) ≤ (steinerUnaryGraphSeedHistoryDimensionsClock h).eval X
  simp only [steinerUnaryGraphSeedHistoryDimensionsClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C,seedHistDimGraphClock,steinerUnaryGraphDimensionsTime_eval]
  omega

noncomputable def steinerUnaryGraphSeedHistoryDimensionsMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryGraphHopCodes input.2)
      id (fun input => steinerUnaryGraphSeedHistoryDimensionsAnswer h input.2) where
  tm := steinerUnaryGraphSeedHistoryDimensionsMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryGraphSeedHistoryDimensionsClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryGraphSeedHistoryDimensionsMachine_run h input.2

/-- The four returned fields can be passed on within a polynomial tape frame. -/
noncomputable def steinerUnaryGraphSeedHistoryDimensionsFrame (h : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  (X+Polynomial.C 1)^h+X+X^2+Polynomial.C 2*X*(X+Polynomial.C 1)^(h+1)+Polynomial.C 4

private theorem seedHistDimFrame_eval (h X : ℕ) : (steinerUnaryGraphSeedHistoryDimensionsFrame h).eval X =
    (X+1)^h+steinerUnaryGraphSeedBudgetFrameBound h X+1 := by
  simp only [steinerUnaryGraphSeedHistoryDimensionsFrame,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C]
  change (X+1)^h+X+X^2+2*X*(X+1)^(h+1)+4 = (X+1)^h+(X+X^2+(1+2*X*(X+1)^(h+1))+2)+1
  ring

theorem steinerUnaryGraphSeedHistoryDimensionsAnswer_length_le (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    (steinerUnaryGraphSeedHistoryDimensionsAnswer h rows).length ≤
      (steinerUnaryGraphSeedHistoryDimensionsFrame h).eval (encodeSteinerUnaryGraphHopCodes rows).length := by
  let X := (encodeSteinerUnaryGraphHopCodes rows).length
  have vFits : n ≤ X := seedHistDimVertices_le rows
  have histories : heightLexBlockCount n h ≤ (X+1)^h := (heightLexBlockCount_le_pow n h).trans (Nat.pow_le_pow_left (by omega) _)
  have dims : (steinerUnaryGraphDimensionsAnswer h rows).length ≤ steinerUnaryGraphSeedBudgetFrameBound h X :=
    steinerUnaryGraphDimensionsAnswer_length_le h rows
  change _ ≤ (steinerUnaryGraphSeedHistoryDimensionsFrame h).eval X
  rw [seedHistDimFrame_eval]
  simp only [steinerUnaryGraphSeedHistoryDimensionsAnswer,List.length_append,List.length_cons,seedHistDimTallies,List.length_replicate]
  omega

end OnlineReachabilityPreservers
