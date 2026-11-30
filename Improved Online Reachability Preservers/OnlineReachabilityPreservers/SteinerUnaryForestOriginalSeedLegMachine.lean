import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryForestSeedLegLookupMachine
import OnlineReachabilityPreservers.SteinerUnaryForestSeedQueryFrameMachine

/-! Compute the seed dimensions and read one tier's draws from the original graph and tape. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalSeedSymbol := SteinerForestSeedLegLookupSymbol
private abbrev OriginalSeedDims (h : ℕ) := steinerUnaryGraphSeedHistoryDimensionsMachine h
private abbrev OriginalSeedFrame (h : ℕ) := steinerUnaryForestSeedQueryFrameMachine h
private abbrev OriginalSeedLookup (h : ℕ) := steinerUnaryForestSeedLegLookupMachine h
private abbrev OriginalSeedDimsLabel := (OriginalSeedDims 0).Λ
private abbrev OriginalSeedDimsRegister := (OriginalSeedDims 0).σ
private abbrev OriginalSeedFrameLabel := (OriginalSeedFrame 0).Λ
private abbrev OriginalSeedFrameRegister := (OriginalSeedFrame 0).σ
private abbrev OriginalSeedLookupLabel := (OriginalSeedLookup 0).Λ
private abbrev OriginalSeedLookupRegister := (OriginalSeedLookup 0).σ

private def originalSeedBoundary : OriginalSeedSymbol := Sum.inl ()
private def originalSeedFrameBoundary : OriginalSeedSymbol := Sum.inr (Sum.inl ())
private def originalSeedTapeBoundary : OriginalSeedSymbol := Sum.inr (Sum.inr (Sum.inr (Sum.inl false)))

private def originalSeedGraphWire (symbol : SteinerUnaryCappedRowsSymbol) : OriginalSeedSymbol :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr symbol)))

private def originalSeedTapeBit (bit : Bool) : OriginalSeedSymbol := originalSeedGraphWire (Sum.inr (some bit))

private def originalSeedCoordinates (coords : SteinerForestSeedLegCoordinates) : List OriginalSeedSymbol :=
  (encodeSteinerForestSeedLegCoordinates coords).map Sum.inr

private def originalSeedGraph {n : ℕ} (graph : List (Fin n × Fin n)) : List OriginalSeedSymbol :=
  (encodeSteinerUnaryGraphHopCodes graph).map originalSeedGraphWire

private def originalSeedTape (tape : List Bool) : List OriginalSeedSymbol := tape.map originalSeedTapeBit

private def originalSeedLive {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) : List OriginalSeedSymbol :=
  (encodeSteinerUnaryGraphSeedStart graph tape).map (Sum.inr ∘ Sum.inr)

private theorem originalSeedLive_parts {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) :
    originalSeedLive graph tape = originalSeedGraph graph++originalSeedTapeBoundary::originalSeedTape tape := by
  simp only [originalSeedLive,encodeSteinerUnaryGraphSeedStart,encodeSteinerUnaryGraphSeedDecoder,
    List.map_map,List.map_append,List.map_cons]
  rfl

/-- Only leg coordinates, the original graph, and the supplied fair tape are given to the program. -/
def encodeSteinerUnaryForestOriginalSeedLeg {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) : List SteinerForestSeedLegLookupSymbol :=
  originalSeedCoordinates coords++originalSeedBoundary::originalSeedLive graph tape

/-- The exact query dimensions are functions of the same original graph. -/
def steinerForestOriginalSeedLegQuery (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) : SteinerForestSeedQueryInput :=
  steinerForestSeedQueryFromDimensions (heightLexBlockCount n h) n ((forestScale graph.toFinset h).log2+1) coords

/-- Compute the lookup reply on the original graph, tape, and direction-dependent positions. -/
def steinerUnaryForestOriginalSeedLegAnswer (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) : List SteinerForestSeedLegLookupSymbol :=
  steinerUnaryForestSeedLegLookupAnswer h graph tape (steinerForestOriginalSeedLegQuery h graph coords)

/-- The root draw and all nonroot prefix draws have their exact original positions. -/
theorem steinerUnaryForestOriginalSeedLegAnswer_original (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    steinerUnaryForestOriginalSeedLegAnswer h graph tape ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩ =
      (steinerUnaryGraphSeedLowCellLookupAnswer h graph tape
        (steinerForestTierSeedPositions h graph.toFinset trial root tier side node)).map Sum.inr := by
  have sideOffset : (if side then heightLexBlockCount n h else 0) = heightLexBlockCount n h*(if side then 1 else 0) := by
    cases side <;> simp
  change steinerUnaryForestSeedLegLookupAnswer h graph tape
    ⟨⟨n,heightLexBlockCount n h,(forestScale graph.toFinset h).log2+1,trial.val,root.val,tier.val⟩,
      (if side then heightLexBlockCount n h else 0),node.val.map Fin.val⟩ = _
  rw [sideOffset]
  exact steinerUnaryForestSeedLegLookupAnswer_original h graph tape trial root tier side node

private instance : Fintype OriginalSeedDimsLabel := (OriginalSeedDims 0).ΛFin
private instance : Fintype OriginalSeedDimsRegister := (OriginalSeedDims 0).σFin
private instance : Fintype OriginalSeedFrameLabel := (OriginalSeedFrame 0).ΛFin
private instance : Fintype OriginalSeedFrameRegister := (OriginalSeedFrame 0).σFin
private instance : Fintype OriginalSeedLookupLabel := (OriginalSeedLookup 0).ΛFin
private instance : Fintype OriginalSeedLookupRegister := (OriginalSeedLookup 0).σFin

private inductive OriginalSeedMove where
  | saveCoords | saveGraph | markTape | feedGraph
  | saveDims | feedCoords | feedDims | saveQuery | markQuery | feedQuery
  deriving DecidableEq

private instance : Fintype OriginalSeedMove where
  elems := {.saveCoords,.saveGraph,.markTape,.feedGraph,.saveDims,.feedCoords,.feedDims,.saveQuery,.markQuery,.feedQuery}
  complete phase := by cases phase <;> decide

private inductive OriginalSeedLabel where
  | move (phase : OriginalSeedMove) | copyGraph | restoreGraph
  | dimensions (label : OriginalSeedDimsLabel) | frame (label : OriginalSeedFrameLabel)
  | lookup (label : OriginalSeedLookupLabel) | finish
  deriving Fintype

private abbrev OriginalSeedRegister :=
  Option OriginalSeedSymbol × OriginalSeedDimsRegister × OriginalSeedFrameRegister × OriginalSeedLookupRegister
private abbrev OriginalSeedCode := StackMachineTag.Program (Fin 36) OriginalSeedSymbol OriginalSeedLabel OriginalSeedRegister

private def originalSeedRegister (seen : Option OriginalSeedSymbol) : OriginalSeedRegister :=
  (seen,(OriginalSeedDims 0).initialState,(OriginalSeedFrame 0).initialState,(OriginalSeedLookup 0).initialState)
private def originalSeedInitial := originalSeedRegister none

private def originalSeedDimsLabel : OriginalSeedLabel := .dimensions (OriginalSeedDims 0).main
private def originalSeedFrameLabel : OriginalSeedLabel := .frame (OriginalSeedFrame 0).main
private def originalSeedLookupLabel : OriginalSeedLabel := .lookup (OriginalSeedLookup 0).main

private def originalSeedDimsSlots : Fin 26 ↪ Fin 36 := Fin.castLEEmb (by decide)
private def originalSeedFrameSlots : Fin 9 ↪ Fin 36 := Fin.castLEEmb (by decide)
private def originalSeedLookupSlots : Fin 34 ↪ Fin 36 := Fin.castLEEmb (by decide)

private def originalSeedGraphRead : OriginalSeedSymbol → Option SteinerUnaryCappedRowsSymbol
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr symbol))) => some symbol
  | _ => none

private def originalSeedDimsTag : StackMachineTag SteinerUnaryCappedRowsSymbol OriginalSeedSymbol OriginalSeedDimsLabel
    OriginalSeedLabel OriginalSeedDimsRegister OriginalSeedRegister where
  writeSymbol := originalSeedGraphWire
  readSymbol := originalSeedGraphRead
  writeRegister r := (none,r,(OriginalSeedFrame 0).initialState,(OriginalSeedLookup 0).initialState)
  readRegister r := r.2.1
  writeLabel := .dimensions
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalSeedFrameTag : StackMachineTag SteinerSeedLowCellLookupSymbol OriginalSeedSymbol OriginalSeedFrameLabel
    OriginalSeedLabel OriginalSeedFrameRegister OriginalSeedRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeRegister r := (none,(OriginalSeedDims 0).initialState,r,(OriginalSeedLookup 0).initialState)
  readRegister r := r.2.2.1
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalSeedLookupTag : StackMachineTag OriginalSeedSymbol OriginalSeedSymbol OriginalSeedLookupLabel
    OriginalSeedLabel OriginalSeedLookupRegister OriginalSeedRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,(OriginalSeedDims 0).initialState,(OriginalSeedFrame 0).initialState,r)
  readRegister r := r.2.2.2
  writeLabel := .lookup
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalSeedTransfer (source destination : Fin 36) (apart : source ≠ destination) (delimiter : Option OriginalSeedSymbol)
    (insert : List OriginalSeedSymbol) (phase : OriginalSeedMove) (after : OriginalSeedLabel) :
    StackPrefixMove (Fin 36) OriginalSeedSymbol OriginalSeedLabel OriginalSeedRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move phase
  after := some after
  initial := originalSeedInitial
  record := originalSeedRegister
  read := Prod.fst
  read_record _ := rfl

private def originalSeedMove : OriginalSeedMove → StackPrefixMove (Fin 36) OriginalSeedSymbol OriginalSeedLabel OriginalSeedRegister
  | .saveCoords => originalSeedTransfer 32 34 (by decide) (some originalSeedBoundary) [] .saveCoords (.move .saveGraph)
  | .saveGraph => originalSeedTransfer 32 35 (by decide) (some originalSeedTapeBoundary) [] .saveGraph (.move .markTape)
  | .markTape => originalSeedTransfer 33 32 (by decide) none [originalSeedTapeBoundary] .markTape .copyGraph
  | .feedGraph => originalSeedTransfer 35 32 (by decide) none [] .feedGraph originalSeedDimsLabel
  | .saveDims => originalSeedTransfer 0 35 (by decide) none [] .saveDims (.move .feedCoords)
  | .feedCoords => originalSeedTransfer 34 0 (by decide) none [originalSeedFrameBoundary] .feedCoords (.move .feedDims)
  | .feedDims => originalSeedTransfer 35 0 (by decide) none [] .feedDims originalSeedFrameLabel
  | .saveQuery => originalSeedTransfer 7 35 (by decide) none [] .saveQuery (.move .markQuery)
  | .markQuery => originalSeedTransfer 34 32 (by decide) none [originalSeedBoundary] .markQuery (.move .feedQuery)
  | .feedQuery => originalSeedTransfer 35 32 (by decide) none [] .feedQuery originalSeedLookupLabel

private def originalSeedCopy : StackWordCopy (Fin 36) OriginalSeedSymbol OriginalSeedLabel OriginalSeedRegister where
  source := 35
  scratch := 33
  destination := 5
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyGraph
  restore := .restoreGraph
  after := some (.move .feedGraph)
  initial := originalSeedInitial
  record := originalSeedRegister
  read := Prod.fst
  read_record _ := rfl

private def originalSeedProgram (h : ℕ) : OriginalSeedLabel → OriginalSeedCode
  | .move phase => (originalSeedMove phase).code
  | .copyGraph => originalSeedCopy.scanCode
  | .restoreGraph => originalSeedCopy.restorePart.code
  | .dimensions label => StackIndexEmbedding.statement originalSeedDimsSlots
      (originalSeedDimsTag.returningStatement (.move .saveDims) ((OriginalSeedDims h).m label))
  | .frame label => StackIndexEmbedding.statement originalSeedFrameSlots
      (originalSeedFrameTag.returningStatement (.move .saveQuery) ((OriginalSeedFrame h).m label))
  | .lookup label => StackIndexEmbedding.statement originalSeedLookupSlots
      (originalSeedLookupTag.returningStatement .finish ((OriginalSeedLookup h).m label))
  | .finish => halt

/-- Derive the dimensions, assemble the address query, then run the original graph-and-tape reader. -/
abbrev steinerUnaryForestOriginalSeedLegMachine (h : ℕ) : FinTM2 where
  K := Fin 36
  k₀ := 32
  k₁ := 17
  Γ _ := OriginalSeedSymbol
  Λ := OriginalSeedLabel
  σ := OriginalSeedRegister
  m := originalSeedProgram h
  main := .move .saveCoords
  initialState := originalSeedInitial

private def originalSeedTapes (fields : List (Fin 36 × List OriginalSeedSymbol)) : Fin 36 → List OriginalSeedSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def originalSeedCfg (h : ℕ) (label : Option OriginalSeedLabel) (fields : List (Fin 36 × List OriginalSeedSymbol)) :
    (steinerUnaryForestOriginalSeedLegMachine h).Cfg := ⟨label,originalSeedInitial,originalSeedTapes fields⟩

private abbrev OriginalSeedRun {h : ℕ} (a b : (steinerUnaryForestOriginalSeedLegMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryForestOriginalSeedLegMachine h).step a (some b) time

private def originalSeedThen {h : ℕ} {a b c : (steinerUnaryForestOriginalSeedLegMachine h).Cfg} {x y : ℕ}
    (first : OriginalSeedRun (h := h) a b x) (last : OriginalSeedRun (h := h) b c y) :
    OriginalSeedRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private def originalSeedMoveAll (h : ℕ) (phase : OriginalSeedMove) (word : List OriginalSeedSymbol)
    (before after : List (Fin 36 × List OriginalSeedSymbol)) (mark : (originalSeedMove phase).delimiter = none)
    (input : originalSeedTapes before (originalSeedMove phase).source = word)
    (ends : (originalSeedMove phase).afterTapes word [] (originalSeedTapes before) = originalSeedTapes after)
    (init : (originalSeedMove phase).initial = originalSeedInitial) (start : (originalSeedMove phase).again = .move phase) :
    OriginalSeedRun (h := h) (originalSeedCfg h (some (.move phase)) before) (originalSeedCfg h (originalSeedMove phase).after after) (word.length+1) := by
  let part := originalSeedMove phase
  have on : originalSeedProgram h part.again = part.code := by rw [show part.again = .move phase from start]; rfl
  have run := part.runAll (host := originalSeedProgram h) on word (originalSeedTapes before) input mark
  rw [show part.afterTapes _ _ _ = _ from ends,show part.initial = _ from init,show part.again = _ from start] at run
  exact run

private def originalSeedSplit (h : ℕ) (phase : OriginalSeedMove) (word tail : List OriginalSeedSymbol) (boundary : OriginalSeedSymbol)
    (before after : List (Fin 36 × List OriginalSeedSymbol)) (mark : (originalSeedMove phase).delimiter = some boundary)
    (clean : boundary ∉ word) (input : originalSeedTapes before (originalSeedMove phase).source = word++boundary::tail)
    (ends : (originalSeedMove phase).afterTapes word (boundary::tail) (originalSeedTapes before) = originalSeedTapes after)
    (init : (originalSeedMove phase).initial = originalSeedInitial) (start : (originalSeedMove phase).again = .move phase) :
    OriginalSeedRun (h := h) (originalSeedCfg h (some (.move phase)) before) (originalSeedCfg h (originalSeedMove phase).after after) (word.length+1) := by
  let part := originalSeedMove phase
  have allowed (symbol : OriginalSeedSymbol) (member : symbol ∈ word) : part.accept (some symbol) = true := by
    have distinct : symbol ≠ boundary := fun same => clean (same ▸ member)
    simp [part,StackPrefixMove.accept,mark,distinct]
  have stop : part.accept (boundary::tail).head? = false := by simp [part,StackPrefixMove.accept,mark]
  have on : originalSeedProgram h part.again = part.code := by rw [show part.again = .move phase from start]; rfl
  have run := part.run (host := originalSeedProgram h) on word (boundary::tail) (originalSeedTapes before) input allowed stop
  rw [show part.afterTapes _ _ _ = _ from ends,show part.initial = _ from init,show part.again = _ from start] at run
  exact run

private def originalSeedPrepare (h : ℕ) (coords graph tape : List OriginalSeedSymbol)
    (coordsClean : originalSeedBoundary ∉ coords) (graphClean : originalSeedTapeBoundary ∉ graph) :
    OriginalSeedRun (h := h)
      (originalSeedCfg h (some (.move .saveCoords)) [(32,coords++originalSeedBoundary::(graph++originalSeedTapeBoundary::tape))])
      (originalSeedCfg h (some originalSeedDimsLabel) [(5,graph),(32,graph++originalSeedTapeBoundary::tape),(34,coords.reverse)])
      (coords.length+4*graph.length+6) := by
  let live := graph++originalSeedTapeBoundary::tape
  let first : List (Fin 36 × List OriginalSeedSymbol) := [(32,coords++originalSeedBoundary::live)]
  let coordsSaved : List (Fin 36 × List OriginalSeedSymbol) := [(32,live),(34,coords.reverse)]
  let saved : List (Fin 36 × List OriginalSeedSymbol) := [(32,tape),(34,coords.reverse),(35,graph.reverse)]
  let marked : List (Fin 36 × List OriginalSeedSymbol) := [(32,originalSeedTapeBoundary::tape),(34,coords.reverse),(35,graph.reverse)]
  let copied : List (Fin 36 × List OriginalSeedSymbol) :=
    [(5,graph),(32,originalSeedTapeBoundary::tape),(34,coords.reverse),(35,graph.reverse)]
  let ready : List (Fin 36 × List OriginalSeedSymbol) := [(5,graph),(32,live),(34,coords.reverse)]
  have moveCoords := originalSeedSplit h .saveCoords coords live originalSeedBoundary first coordsSaved rfl coordsClean rfl (by
    change Function.update (Function.update (originalSeedTapes first) (34 : Fin 36) ([]++coords.reverse++[])) 32 live = _
    rw [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have moveGraph := originalSeedSplit h .saveGraph graph tape originalSeedTapeBoundary coordsSaved saved rfl graphClean rfl (by
    change Function.update (Function.update (originalSeedTapes coordsSaved) (35 : Fin 36) ([]++graph.reverse++[])) 32 tape = _
    rw [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have markTape := originalSeedMoveAll h .markTape [] saved marked rfl rfl (by funext slot; fin_cases slot <;> rfl) rfl rfl
  have copy := originalSeedCopy.run (host := originalSeedProgram h) rfl rfl graph.reverse (originalSeedTapes marked) rfl rfl
  have exactCopy : Function.update (originalSeedTapes marked) originalSeedCopy.destination
      (graph.reverse.reverse++originalSeedTapes marked originalSeedCopy.destination) = originalSeedTapes copied := by
    change Function.update (originalSeedTapes marked) (5 : Fin 36) (graph.reverse.reverse++[]) = _
    rw [List.reverse_reverse,List.append_nil]
    rfl
  rw [exactCopy,List.length_reverse] at copy
  have copyStage : OriginalSeedRun (h := h) (originalSeedCfg h (some .copyGraph) marked)
      (originalSeedCfg h (some (.move .feedGraph)) copied) (2*graph.length+2) := copy
  have feed := originalSeedMoveAll h .feedGraph graph.reverse copied ready rfl rfl (by
    change Function.update (Function.update (originalSeedTapes copied) (32 : Fin 36)
      ([]++graph.reverse.reverse++originalSeedTapeBoundary::tape)) 35 [] = _
    rw [List.nil_append,List.reverse_reverse]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := originalSeedThen (originalSeedThen (originalSeedThen (originalSeedThen moveCoords moveGraph) markTape) copyStage) feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse,List.length_nil]
  omega

private def originalSeedDimWord (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) : List OriginalSeedSymbol :=
  (steinerUnaryGraphSeedHistoryDimensionsAnswer h graph).map originalSeedGraphWire

private noncomputable def originalSeedRunDims (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (live coords : List OriginalSeedSymbol) :
    let raw := encodeSteinerUnaryGraphHopCodes graph
    OriginalSeedRun (h := h)
      (originalSeedCfg h (some originalSeedDimsLabel) [(5,originalSeedGraph graph),(32,live),(34,coords)])
      (originalSeedCfg h (some (.move .saveDims)) [(0,originalSeedDimWord h graph),(32,live),(34,coords)])
      ((steinerUnaryGraphSeedHistoryDimensionsClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryGraphHopCodes graph
  let output := steinerUnaryGraphSeedHistoryDimensionsAnswer h graph
  let passive := originalSeedTapes [(32,live),(34,coords)]
  let returned := OriginalSeedLabel.move .saveDims
  have spare (slot : Fin 26) : passive (originalSeedDimsSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton originalSeedDimsSlots originalSeedDimsTag returned passive spare
    (initList (OriginalSeedDims h) raw) 5 raw originalSeedDimsLabel originalSeedInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton originalSeedDimsSlots originalSeedDimsTag returned passive spare
    (haltList (OriginalSeedDims h) output) 0 output returned originalSeedInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalSeedDimsSlots originalSeedDimsTag returned passive
    (base := (OriginalSeedDims h).m) (host := originalSeedProgram h) (fun _ => rfl)
    (steinerUnaryGraphSeedHistoryDimensionsMachine_run h graph)
  rw [entered,left] at run
  exact run

private def originalSeedFrameInput (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) : List SteinerSeedLowCellLookupSymbol :=
  encodeSteinerUnaryForestSeedQueryFrame (heightLexBlockCount n h) n graph.toFinset.card ((forestScale graph.toFinset h).log2+1) coords

private theorem originalSeedFrameInput_parts (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates) :
    (originalSeedFrameInput h graph coords).map Sum.inr =
      originalSeedDimWord h graph++originalSeedFrameBoundary::originalSeedCoordinates coords := by
  rw [originalSeedFrameInput,encodeSteinerUnaryForestSeedQueryFrame_graph]
  simp only [List.map_append,List.map_cons,List.map_map,originalSeedDimWord,originalSeedCoordinates]
  rw [steinerUnaryGraphSeedHistoryDimensionsAnswer_fields]
  change ((List.replicate _ (Sum.inr (some true) : SteinerUnaryCappedRowsSymbol)++Sum.inr none::
    (List.replicate _ (Sum.inr (some true))++Sum.inr none::(List.replicate _ (Sum.inr (some true))++Sum.inr none::
      List.replicate _ (Sum.inr (some true))))).map (Sum.inr ∘ steinerForestSeedQueryDimensionWire))++_ =
    ((List.replicate _ (Sum.inr (some true) : SteinerUnaryCappedRowsSymbol)++Sum.inr none::
    (List.replicate _ (Sum.inr (some true))++Sum.inr none::(List.replicate _ (Sum.inr (some true))++Sum.inr none::
      List.replicate _ (Sum.inr (some true))))).map originalSeedGraphWire)++_
  simp only [List.map_append,List.map_cons,List.map_replicate]
  rfl

private def originalSeedPrepareFrame (h : ℕ) (dims coords live : List OriginalSeedSymbol) :
    OriginalSeedRun (h := h)
      (originalSeedCfg h (some (.move .saveDims)) [(0,dims),(32,live),(34,coords.reverse)])
      (originalSeedCfg h (some originalSeedFrameLabel) [(0,dims++originalSeedFrameBoundary::coords),(32,live)])
      (2*dims.length+coords.length+3) := by
  let first : List (Fin 36 × List OriginalSeedSymbol) := [(0,dims),(32,live),(34,coords.reverse)]
  let saved : List (Fin 36 × List OriginalSeedSymbol) := [(32,live),(34,coords.reverse),(35,dims.reverse)]
  let labelled : List (Fin 36 × List OriginalSeedSymbol) := [(0,originalSeedFrameBoundary::coords),(32,live),(35,dims.reverse)]
  let ready : List (Fin 36 × List OriginalSeedSymbol) := [(0,dims++originalSeedFrameBoundary::coords),(32,live)]
  have save := originalSeedMoveAll h .saveDims dims first saved rfl rfl (by
    change Function.update (Function.update (originalSeedTapes first) (35 : Fin 36) ([]++dims.reverse++[])) 0 [] = _
    rw [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have feedCoords := originalSeedMoveAll h .feedCoords coords.reverse saved labelled rfl rfl (by
    change Function.update (Function.update (originalSeedTapes saved) (0 : Fin 36)
      ([originalSeedFrameBoundary]++coords.reverse.reverse++[])) 34 [] = _
    rw [List.reverse_reverse,List.append_nil,List.singleton_append]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have feedDims := originalSeedMoveAll h .feedDims dims.reverse labelled ready rfl rfl (by
    change Function.update (Function.update (originalSeedTapes labelled) (0 : Fin 36)
      ([]++dims.reverse.reverse++originalSeedFrameBoundary::coords)) 35 [] = _
    rw [List.nil_append,List.reverse_reverse]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := originalSeedThen (originalSeedThen save feedCoords) feedDims
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse]
  omega

private def originalSeedQuery (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) : List SteinerSeedLowCellLookupSymbol :=
  encodeSteinerUnaryForestSeedQuery h (steinerForestOriginalSeedLegQuery h graph coords)

private noncomputable def originalSeedRunFrame (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) (live : List OriginalSeedSymbol) :
    let raw := originalSeedFrameInput h graph coords
    OriginalSeedRun (h := h)
      (originalSeedCfg h (some originalSeedFrameLabel) [(0,raw.map Sum.inr),(32,live)])
      (originalSeedCfg h (some (.move .saveQuery)) [(7,(originalSeedQuery h graph coords).map Sum.inr),(32,live)])
      (steinerUnaryForestSeedQueryFrameClock.eval raw.length) := by
  let raw := originalSeedFrameInput h graph coords
  let output := originalSeedQuery h graph coords
  let passive := originalSeedTapes [(32,live)]
  let returned := OriginalSeedLabel.move .saveQuery
  have spare (slot : Fin 9) : passive (originalSeedFrameSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton originalSeedFrameSlots originalSeedFrameTag returned passive spare
    (initList (OriginalSeedFrame h) raw) 0 raw originalSeedFrameLabel originalSeedInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton originalSeedFrameSlots originalSeedFrameTag returned passive spare
    (haltList (OriginalSeedFrame h) output) 7 output returned originalSeedInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime (OriginalSeedFrame h) raw (some output) (steinerUnaryForestSeedQueryFrameClock.eval raw.length) :=
    steinerUnaryForestSeedQueryFrameMachine_run h (heightLexBlockCount n h) n graph.toFinset.card ((forestScale graph.toFinset h).log2+1) coords
  have run := StackIndexEmbedding.mountedReturn_run originalSeedFrameSlots originalSeedFrameTag returned passive
    (base := (OriginalSeedFrame h).m) (host := originalSeedProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  exact run

private def originalSeedPrepareLookup (h : ℕ) (query live : List OriginalSeedSymbol) :
    OriginalSeedRun (h := h)
      (originalSeedCfg h (some (.move .saveQuery)) [(7,query),(32,live)])
      (originalSeedCfg h (some originalSeedLookupLabel) [(32,query++originalSeedBoundary::live)]) (2*query.length+3) := by
  let first : List (Fin 36 × List OriginalSeedSymbol) := [(7,query),(32,live)]
  let saved : List (Fin 36 × List OriginalSeedSymbol) := [(32,live),(35,query.reverse)]
  let marked : List (Fin 36 × List OriginalSeedSymbol) := [(32,originalSeedBoundary::live),(35,query.reverse)]
  let ready : List (Fin 36 × List OriginalSeedSymbol) := [(32,query++originalSeedBoundary::live)]
  have save := originalSeedMoveAll h .saveQuery query first saved rfl rfl (by
    change Function.update (Function.update (originalSeedTapes first) (35 : Fin 36) ([]++query.reverse++[])) 7 [] = _
    rw [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have mark := originalSeedMoveAll h .markQuery [] saved marked rfl rfl (by funext slot; fin_cases slot <;> rfl) rfl rfl
  have feed := originalSeedMoveAll h .feedQuery query.reverse marked ready rfl rfl (by
    change Function.update (Function.update (originalSeedTapes marked) (32 : Fin 36)
      ([]++query.reverse.reverse++originalSeedBoundary::live)) 35 [] = _
    rw [List.nil_append,List.reverse_reverse]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := originalSeedThen (originalSeedThen save mark) feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse,List.length_nil]
  omega

private def originalSeedLookupInput (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) : List OriginalSeedSymbol :=
  encodeSteinerUnaryForestSeedLegLookup h graph tape (steinerForestOriginalSeedLegQuery h graph coords)

private noncomputable def originalSeedRunLookup (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) :
    let raw := originalSeedLookupInput h graph tape coords
    let out := steinerUnaryForestOriginalSeedLegAnswer h graph tape coords
    OriginalSeedRun (h := h) (originalSeedCfg h (some originalSeedLookupLabel) [(32,raw)])
      (originalSeedCfg h none [(17,out)]) ((steinerUnaryForestSeedLegLookupClock h).eval raw.length+1) := by
  let raw := originalSeedLookupInput h graph tape coords
  let out := steinerUnaryForestOriginalSeedLegAnswer h graph tape coords
  let empty := originalSeedTapes []
  have entered := StackIndexEmbedding.mountedReturn_singleton originalSeedLookupSlots originalSeedLookupTag .finish empty
    (fun _ => rfl) rfl (initList (OriginalSeedLookup h) raw) 32 raw originalSeedLookupLabel originalSeedInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_singleton originalSeedLookupSlots originalSeedLookupTag .finish empty
    (fun _ => rfl) rfl (haltList (OriginalSeedLookup h) out) 17 out .finish originalSeedInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime (OriginalSeedLookup h) raw (some out) ((steinerUnaryForestSeedLegLookupClock h).eval raw.length) :=
    steinerUnaryForestSeedLegLookupMachine_run h graph tape (steinerForestOriginalSeedLegQuery h graph coords)
  have mounted := StackIndexEmbedding.mountedReturn_run originalSeedLookupSlots originalSeedLookupTag .finish empty
    (base := (OriginalSeedLookup h).m) (host := originalSeedProgram h) (fun _ => rfl) child
  rw [entered,left] at mounted
  have finished : OriginalSeedRun (h := h) (originalSeedCfg h (some .finish) [(17,out)]) (originalSeedCfg h none [(17,out)]) 1 :=
    ⟨⟨1,rfl⟩,le_rfl⟩
  exact originalSeedThen mounted finished

private theorem originalSeedPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro small big order
  change p.eval small ≤ p.eval big
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

private theorem originalSeedInputSize {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) (coords : SteinerForestSeedLegCoordinates) :
    (encodeSteinerUnaryForestOriginalSeedLeg graph tape coords).length =
      (originalSeedCoordinates coords).length+(encodeSteinerUnaryGraphHopCodes graph).length+tape.length+2 := by
  simp only [encodeSteinerUnaryForestOriginalSeedLeg,originalSeedLive_parts,List.length_append,List.length_cons,
    originalSeedGraph,originalSeedTape,List.length_map]
  omega

private theorem originalSeedFrameInputSize (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates) :
    (originalSeedFrameInput h graph coords).length = (originalSeedDimWord h graph).length+(originalSeedCoordinates coords).length+1 := by
  have sizes := congrArg List.length (originalSeedFrameInput_parts h graph coords)
  simp only [List.length_map,List.length_append,List.length_cons] at sizes
  omega

private noncomputable def originalSeedDimensionsBound (h : ℕ) : Polynomial ℕ :=
  steinerUnaryGraphSeedHistoryDimensionsFrame h+Polynomial.X

private noncomputable def originalSeedQueryBound (h : ℕ) : Polynomial ℕ :=
  (steinerUnaryForestSeedQueryAssemblyFrame h).comp (originalSeedDimensionsBound h)

/-- The live framed query and preserved original graph and tape fit a polynomial-size frame. -/
noncomputable def steinerUnaryForestOriginalSeedLegLookupFrame (h : ℕ) : Polynomial ℕ :=
  originalSeedQueryBound h+Polynomial.X

private theorem originalSeedDimWord_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) :
    (originalSeedDimWord h graph).length ≤
      (steinerUnaryGraphSeedHistoryDimensionsFrame h).eval (encodeSteinerUnaryForestOriginalSeedLeg graph tape coords).length := by
  have raw := originalSeedInputSize graph tape coords
  simp only [originalSeedDimWord,List.length_map]
  exact (steinerUnaryGraphSeedHistoryDimensionsAnswer_length_le h graph).trans (originalSeedPolyMono _ (by omega))

private theorem originalSeedFrameInput_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) :
    (originalSeedFrameInput h graph coords).length ≤
      (originalSeedDimensionsBound h).eval (encodeSteinerUnaryForestOriginalSeedLeg graph tape coords).length := by
  have input := originalSeedInputSize graph tape coords
  have dims := originalSeedDimWord_length_le h graph tape coords
  rw [originalSeedFrameInputSize]
  simp only [originalSeedDimensionsBound,Polynomial.eval_add,Polynomial.eval_X]
  omega

private theorem originalSeedQuery_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) :
    (originalSeedQuery h graph coords).length ≤
      (originalSeedQueryBound h).eval (encodeSteinerUnaryForestOriginalSeedLeg graph tape coords).length := by
  rw [originalSeedQueryBound,Polynomial.eval_comp]
  calc
    _ ≤ (steinerUnaryForestSeedQueryAssemblyFrame h).eval (originalSeedFrameInput h graph coords).length :=
      steinerUnaryForestSeedQueryFrameAnswer_length_le h (heightLexBlockCount n h) n graph.toFinset.card
        ((forestScale graph.toFinset h).log2+1) coords
    _ ≤ _ := originalSeedPolyMono _ (originalSeedFrameInput_length_le h graph tape coords)

private theorem originalSeedLookupInput_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) :
    (originalSeedLookupInput h graph tape coords).length ≤
      (steinerUnaryForestOriginalSeedLegLookupFrame h).eval (encodeSteinerUnaryForestOriginalSeedLeg graph tape coords).length := by
  have size := originalSeedQuery_length_le h graph tape coords
  have shape : originalSeedLookupInput h graph tape coords =
      (originalSeedQuery h graph coords).map Sum.inr++originalSeedBoundary::originalSeedLive graph tape := rfl
  rw [shape]
  simp only [List.length_append,List.length_cons,List.length_map,steinerUnaryForestOriginalSeedLegLookupFrame,
    Polynomial.eval_add,Polynomial.eval_X,encodeSteinerUnaryForestOriginalSeedLeg] at *
  omega

/-- At fixed height the clock charges the three native subroutines at polynomial input bounds. -/
noncomputable def steinerUnaryForestOriginalSeedLegClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryGraphSeedHistoryDimensionsClock h+
    steinerUnaryForestSeedQueryFrameClock.comp (originalSeedDimensionsBound h)+
    (steinerUnaryForestSeedLegLookupClock h).comp (steinerUnaryForestOriginalSeedLegLookupFrame h)+
    Polynomial.C 4*Polynomial.X+Polynomial.C 2*(steinerUnaryGraphSeedHistoryDimensionsFrame h+originalSeedQueryBound h)+Polynomial.C 13

/-- Run the graph-derived dimension program, the query framer, and the seed lookup on one original input. -/
noncomputable def steinerUnaryForestOriginalSeedLegMachine_run (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) :
    let raw := encodeSteinerUnaryForestOriginalSeedLeg graph tape coords
    TM2OutputsInTime (steinerUnaryForestOriginalSeedLegMachine h) raw
      (some (steinerUnaryForestOriginalSeedLegAnswer h graph tape coords)) ((steinerUnaryForestOriginalSeedLegClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalSeedLeg graph tape coords
  let live := originalSeedLive graph tape
  let coordinateWord := originalSeedCoordinates coords
  let graphWord := originalSeedGraph graph
  let dims := originalSeedDimWord h graph
  let framed := originalSeedFrameInput h graph coords
  let query : List OriginalSeedSymbol := (originalSeedQuery h graph coords).map Sum.inr
  let lookup := originalSeedLookupInput h graph tape coords
  let out := steinerUnaryForestOriginalSeedLegAnswer h graph tape coords
  have coordsClean : originalSeedBoundary ∉ coordinateWord := by
    intro present
    obtain ⟨symbol,_,same⟩ := List.mem_map.mp present
    cases same
  have graphClean : originalSeedTapeBoundary ∉ graphWord := by
    intro present
    obtain ⟨symbol,_,same⟩ := List.mem_map.mp present
    cases same
  have graphInput : live = graphWord++originalSeedTapeBoundary::originalSeedTape tape := originalSeedLive_parts graph tape
  have prepare := originalSeedPrepare h coordinateWord graphWord (originalSeedTape tape) coordsClean graphClean
  rw [← graphInput] at prepare
  have dimensions := originalSeedRunDims h graph live coordinateWord.reverse
  have framePrep := originalSeedPrepareFrame h dims coordinateWord live
  rw [← show framed.map Sum.inr = dims++originalSeedFrameBoundary::coordinateWord from originalSeedFrameInput_parts h graph coords] at framePrep
  have frame := originalSeedRunFrame h graph coords live
  have toLookup := originalSeedPrepareLookup h query live
  rw [← show lookup = query++originalSeedBoundary::live from rfl] at toLookup
  have searched := originalSeedRunLookup h graph tape coords
  have run := originalSeedThen (originalSeedThen (originalSeedThen (originalSeedThen (originalSeedThen prepare dimensions)
    framePrep) frame) toLookup) searched
  have initial : originalSeedCfg h (some (.move .saveCoords)) [(32,raw)] =
      initList (steinerUnaryForestOriginalSeedLegMachine h) raw := by
    apply congrArg (TM2.Cfg.mk (some (OriginalSeedLabel.move .saveCoords)) originalSeedInitial)
    funext slot; fin_cases slot <;> rfl
  have final : originalSeedCfg h none [(17,out)] = haltList (steinerUnaryForestOriginalSeedLegMachine h) out := by
    apply congrArg (TM2.Cfg.mk none originalSeedInitial)
    funext slot; fin_cases slot <;> rfl
  change OriginalSeedRun (h := h) (originalSeedCfg h (some (.move .saveCoords)) [(32,raw)]) (originalSeedCfg h none [(17,out)]) _ at run
  rw [initial,final] at run
  let X := raw.length
  have input : X = coordinateWord.length+graphWord.length+tape.length+2 := by
    simp only [graphWord,originalSeedGraph,List.length_map]
    exact originalSeedInputSize graph tape coords
  have graphSize : graphWord.length = (encodeSteinerUnaryGraphHopCodes graph).length := List.length_map _
  have dimSize : dims.length ≤ (steinerUnaryGraphSeedHistoryDimensionsFrame h).eval X := originalSeedDimWord_length_le h graph tape coords
  have querySize : query.length ≤ (originalSeedQueryBound h).eval X := by
    simp only [query,List.length_map]
    exact originalSeedQuery_length_le h graph tape coords
  have dimTime : (steinerUnaryGraphSeedHistoryDimensionsClock h).eval (encodeSteinerUnaryGraphHopCodes graph).length ≤
      (steinerUnaryGraphSeedHistoryDimensionsClock h).eval X := originalSeedPolyMono _ (by omega)
  have frameTime : steinerUnaryForestSeedQueryFrameClock.eval framed.length ≤
      steinerUnaryForestSeedQueryFrameClock.eval ((originalSeedDimensionsBound h).eval X) :=
    originalSeedPolyMono _ (originalSeedFrameInput_length_le h graph tape coords)
  have lookupTime : (steinerUnaryForestSeedLegLookupClock h).eval lookup.length ≤
      (steinerUnaryForestSeedLegLookupClock h).eval ((steinerUnaryForestOriginalSeedLegLookupFrame h).eval X) :=
    originalSeedPolyMono _ (originalSeedLookupInput_length_le h graph tape coords)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change coordinateWord.length+4*graphWord.length+6+
    (steinerUnaryGraphSeedHistoryDimensionsClock h).eval (encodeSteinerUnaryGraphHopCodes graph).length+
    (2*dims.length+coordinateWord.length+3)+steinerUnaryForestSeedQueryFrameClock.eval framed.length+
    (2*query.length+3)+((steinerUnaryForestSeedLegLookupClock h).eval lookup.length+1) ≤
      (steinerUnaryForestOriginalSeedLegClock h).eval X
  simp only [steinerUnaryForestOriginalSeedLegClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_C]
  omega

/-- On canonical tier coordinates the native reply is exactly the source decoder projection. -/
noncomputable def steinerUnaryForestOriginalSeedLegMachine_run_original (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    let raw := encodeSteinerUnaryForestOriginalSeedLeg graph tape ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩
    let positions := steinerForestTierSeedPositions h graph.toFinset trial root tier side node
    TM2OutputsInTime (steinerUnaryForestOriginalSeedLegMachine h) raw
      (some ((steinerUnaryGraphSeedLowCellLookupAnswer h graph tape positions).map Sum.inr))
      ((steinerUnaryForestOriginalSeedLegClock h).eval raw.length) := by
  simpa only [steinerUnaryForestOriginalSeedLegAnswer_original h graph tape trial root tier side node] using
    steinerUnaryForestOriginalSeedLegMachine_run h graph tape ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩

/-- Fixing the height gives a polynomial-time native lookup from the original input. -/
noncomputable def steinerUnaryForestOriginalSeedLegMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List Bool × SteinerForestSeedLegCoordinates =>
        encodeSteinerUnaryForestOriginalSeedLeg input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryForestOriginalSeedLegAnswer h input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryForestOriginalSeedLegMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestOriginalSeedLegClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using
      steinerUnaryForestOriginalSeedLegMachine_run h input.2.1 input.2.2.1 input.2.2.2

/-- The replies and unread suffix take polynomially many symbols in the original input length at fixed height. -/
noncomputable def steinerUnaryForestOriginalSeedLegFrame (h : ℕ) : Polynomial ℕ :=
  (steinerUnaryForestSeedLegLookupFrame h).comp (steinerUnaryForestOriginalSeedLegLookupFrame h)

theorem steinerUnaryForestOriginalSeedLegAnswer_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) :
    (steinerUnaryForestOriginalSeedLegAnswer h graph tape coords).length ≤
      (steinerUnaryForestOriginalSeedLegFrame h).eval (encodeSteinerUnaryForestOriginalSeedLeg graph tape coords).length := by
  simp only [steinerUnaryForestOriginalSeedLegFrame,Polynomial.eval_comp]
  exact (steinerUnaryForestSeedLegLookupAnswer_length_le h graph tape (steinerForestOriginalSeedLegQuery h graph coords)).trans
    (originalSeedPolyMono _ (originalSeedLookupInput_length_le h graph tape coords))

end OnlineReachabilityPreservers
