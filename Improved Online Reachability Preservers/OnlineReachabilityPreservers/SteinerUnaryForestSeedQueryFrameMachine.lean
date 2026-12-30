import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryForestSeedQueryMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphSeedHistoryDimensionsMachine

/-! Assemble the native seed query from the original dimensions and unary leg coordinates. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The original query supplies the trial, root, tier, direction, and successive history labels. -/
structure SteinerForestSeedLegCoordinates where
  trial : ℕ
  root : ℕ
  tier : ℕ
  side : Bool
  labels : List ℕ
  deriving DecidableEq

private abbrev QueryFrameSymbol := SteinerSeedLowCellLookupSymbol
private def queryFrameTally : QueryFrameSymbol := Sum.inr (steinerGraphSeedWordSymbol (some true))
private def queryFrameFalse : QueryFrameSymbol := Sum.inr (steinerGraphSeedWordSymbol (some false))
private def queryFrameInner : QueryFrameSymbol := Sum.inr (steinerGraphSeedWordSymbol none)
private def queryFrameOuter : QueryFrameSymbol := Sum.inl ()
private def queryFrameQueryMark : QueryFrameSymbol := steinerSeedLowCellLookupQueryDivider
private def queryFrameRankMark : QueryFrameSymbol := steinerForestSeedPositionRankWire (Sum.inl ())
private def queryFrameTallies (n : ℕ) : List QueryFrameSymbol := List.replicate n queryFrameTally
private def queryFrameSideBit (side : Bool) : QueryFrameSymbol := if side then queryFrameTally else queryFrameFalse

private def queryFrameLabels (coords : SteinerForestSeedLegCoordinates) : List QueryFrameSymbol :=
  (encodeSteinerUnaryHistoryRankWords coords.labels).map steinerForestSeedPositionRankWire

/-- The raw coordinate fields end with the ordered history labels. -/
def encodeSteinerForestSeedLegCoordinates (coords : SteinerForestSeedLegCoordinates) : List SteinerSeedLowCellLookupSymbol :=
  queryFrameTallies coords.trial++queryFrameOuter::(queryFrameTallies coords.root++queryFrameOuter::
    (queryFrameTallies coords.tier++queryFrameOuter::queryFrameSideBit coords.side::queryFrameLabels coords))

private def queryFrameDimensions (histories vertices arcs width : ℕ) : List QueryFrameSymbol :=
  queryFrameTallies histories++queryFrameInner::(queryFrameTallies vertices++queryFrameInner::
    (queryFrameTallies arcs++queryFrameInner::queryFrameTallies width))

/-- The dimension program's option symbols have fixed tags in the seed query alphabet. -/
def steinerForestSeedQueryDimensionWire : SteinerUnaryCappedRowsSymbol → SteinerSeedLowCellLookupSymbol
  | Sum.inl bit => Sum.inr (Sum.inr (Sum.inl bit))
  | Sum.inr word => Sum.inr (steinerGraphSeedWordSymbol word)

/-- Distinct dimension symbols retain distinct tags. -/
theorem steinerForestSeedQueryDimensionWire_injective : Function.Injective steinerForestSeedQueryDimensionWire := by
  intro a b same
  cases a <;> cases b <;> cases same <;> rfl

/-- The whole input contains the native dimension packet, one boundary, and the coordinates. -/
def encodeSteinerUnaryForestSeedQueryFrame (histories vertices arcs width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    List SteinerSeedLowCellLookupSymbol :=
  queryFrameDimensions histories vertices arcs width++queryFrameOuter::encodeSteinerForestSeedLegCoordinates coords

/-- The original graph dimension packet plugs directly into the coordinate frame. -/
theorem encodeSteinerUnaryForestSeedQueryFrame_graph (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) :
    encodeSteinerUnaryForestSeedQueryFrame (heightLexBlockCount n h) n graph.toFinset.card ((forestScale graph.toFinset h).log2+1) coords =
      (steinerUnaryGraphSeedHistoryDimensionsAnswer h graph).map steinerForestSeedQueryDimensionWire++
        Sum.inl ()::encodeSteinerForestSeedLegCoordinates coords := by
  rw [steinerUnaryGraphSeedHistoryDimensionsAnswer_fields]
  change _ = ((List.replicate _ (Sum.inr (some true) : SteinerUnaryCappedRowsSymbol)++Sum.inr none::
    (List.replicate _ (Sum.inr (some true))++Sum.inr none::(List.replicate _ (Sum.inr (some true))++Sum.inr none::
      List.replicate _ (Sum.inr (some true))))).map steinerForestSeedQueryDimensionWire)++queryFrameOuter::encodeSteinerForestSeedLegCoordinates coords
  simp only [List.map_append,List.map_cons,List.map_replicate]
  rfl

/-- Use the decoded dimensions and coordinates to specify the native query. -/
def steinerForestSeedQueryFromDimensions (histories vertices width : ℕ) (coords : SteinerForestSeedLegCoordinates) : SteinerForestSeedQueryInput :=
  ⟨⟨vertices,histories,width,coords.trial,coords.root,coords.tier⟩,if coords.side then histories else 0,coords.labels⟩

/-- The output is the input expected by the native root-and-history query program. -/
def steinerUnaryForestSeedQueryFrameAnswer (h histories vertices width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    List SteinerSeedLowCellLookupSymbol :=
  encodeSteinerUnaryForestSeedQuery h (steinerForestSeedQueryFromDimensions histories vertices width coords)

private def queryFrameRest (h sideBlock : ℕ) (coords : SteinerForestSeedLegCoordinates) : List QueryFrameSymbol :=
  [queryFrameRankMark]++queryFrameTallies h++[queryFrameRankMark]++queryFrameLabels coords++
    [queryFrameQueryMark]++queryFrameTallies sideBlock++[queryFrameRankMark]

private def queryFrameShape (h histories vertices width : ℕ) (coords : SteinerForestSeedLegCoordinates) : List QueryFrameSymbol :=
  queryFrameTallies coords.trial++[queryFrameFalse]++queryFrameTallies vertices++[queryFrameFalse]++queryFrameTallies coords.root++
    [queryFrameFalse,queryFrameTally,queryFrameFalse,queryFrameOuter]++queryFrameTallies histories++[queryFrameOuter]++
    queryFrameTallies width++[queryFrameFalse,queryFrameOuter,queryFrameFalse,queryFrameTally,queryFrameFalse]++
    queryFrameTallies coords.tier++[queryFrameFalse,queryFrameQueryMark]++queryFrameTallies vertices++
    queryFrameRest h (if coords.side then histories else 0) coords

private def queryFrameBaseWire : SteinerForestSeedBaseSymbol → QueryFrameSymbol
  | .inl marker => Sum.inl marker
  | .inr flag => Sum.inr (steinerGraphSeedWordSymbol (some flag))

private theorem queryFramePair (parts : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    encodeSteinerUnaryProductRequests (parts::rest) =
      (List.replicate parts.1 true++false::(List.replicate parts.2 true++[false]))++encodeSteinerUnaryProductRequests rest := by
  simp only [encodeSteinerUnaryProductRequests,List.flatMap_cons]
  rfl

private theorem queryFrameBaseShape (histories vertices width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    (encodeSteinerUnaryForestSeedBase ⟨vertices,histories,width,coords.trial,coords.root,coords.tier⟩).map queryFrameBaseWire =
      queryFrameTallies coords.trial++[queryFrameFalse]++queryFrameTallies vertices++[queryFrameFalse]++queryFrameTallies coords.root++
        [queryFrameFalse,queryFrameTally,queryFrameFalse,queryFrameOuter]++queryFrameTallies histories++[queryFrameOuter]++
        queryFrameTallies width++[queryFrameFalse,queryFrameOuter,queryFrameFalse,queryFrameTally,queryFrameFalse]++
        queryFrameTallies coords.tier++[queryFrameFalse] := by
  change (((encodeSteinerUnaryProductRequests [(coords.trial,vertices),(coords.root,1)]).map Sum.inr)++Sum.inl ()::
    (List.replicate histories (Sum.inr true)++Sum.inl ()::(List.replicate width (Sum.inr true)++[Sum.inr false]++Sum.inl ()::
      Sum.inr false::(encodeSteinerUnaryProductRequests [(1,coords.tier)]).map Sum.inr))).map queryFrameBaseWire = _
  simp only [queryFramePair,show encodeSteinerUnaryProductRequests [] = [] from rfl,List.map_append,List.map_cons,
    List.map_nil,List.map_replicate,List.append_assoc,List.cons_append,List.nil_append,List.append_nil]
  rfl

private theorem queryFrameRanksShape (h vertices : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    (encodeSteinerUnaryHistoryRankScan vertices h coords.labels).map steinerForestSeedPositionRankWire =
      queryFrameTallies vertices++queryFrameRankMark::(queryFrameTallies h++queryFrameRankMark::queryFrameLabels coords) := by
  change ((List.replicate vertices (Sum.inr (some true) : Unit ⊕ Option Bool)++Sum.inl ()::
    (List.replicate h (Sum.inr (some true))++Sum.inl ()::encodeSteinerUnaryHistoryRankWords coords.labels)).map
      steinerForestSeedPositionRankWire) = _
  simp only [List.map_append,List.map_cons,List.map_replicate]
  rfl

private theorem queryFrameAnswerShape (h histories vertices width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    steinerUnaryForestSeedQueryFrameAnswer h histories vertices width coords = queryFrameShape h histories vertices width coords := by
  change (encodeSteinerUnaryForestSeedBase ⟨vertices,histories,width,coords.trial,coords.root,coords.tier⟩).map queryFrameBaseWire++
    queryFrameQueryMark::((encodeSteinerUnaryHistoryRankScan vertices h coords.labels).map steinerForestSeedPositionRankWire++
      queryFrameQueryMark::(queryFrameTallies (if coords.side then histories else 0)++[queryFrameRankMark])) = _
  simp only [queryFrameBaseShape,queryFrameRanksShape,queryFrameShape,queryFrameRest,List.append_assoc,
    List.cons_append,List.nil_append]

private inductive QueryFrameMove where
  | saveHistories | saveVertices | saveWidth | saveTrial | saveRoot | saveTier
  | saveLabels | feedLabels | markRanks | markBase | emitTier | markWidth | emitWidth
  | emitHistories | markRoot | emitRoot | emitVertices | emitTrial
  deriving DecidableEq

private instance : Fintype QueryFrameMove where
  elems := {.saveHistories,.saveVertices,.saveWidth,.saveTrial,.saveRoot,.saveTier,.saveLabels,.feedLabels,.markRanks,.markBase,
    .emitTier,.markWidth,.emitWidth,.emitHistories,.markRoot,.emitRoot,.emitVertices,.emitTrial}
  complete phase := by cases phase <;> decide

private inductive QueryFrameLabel where
  | move (phase : QueryFrameMove) | skipArcs | chooseSide | markSide
  | copy (vertex : Bool) | restore (vertex : Bool)
  deriving Fintype

private abbrev QueryFrameReg := Option QueryFrameSymbol
private abbrev QueryFrameCode := StackMachineTag.Program (Fin 9) QueryFrameSymbol QueryFrameLabel QueryFrameReg

private def queryFrameNext (label : QueryFrameLabel) : QueryFrameCode := load (fun _ => none) (goto fun _ => label)

private def queryFrameTransfer (src dst : Fin 9) (apart : src ≠ dst) (delimiter : Option QueryFrameSymbol)
    (insert : List QueryFrameSymbol) (phase : QueryFrameMove) (after : Option QueryFrameLabel) :
    StackPrefixMove (Fin 9) QueryFrameSymbol QueryFrameLabel QueryFrameReg where
  source := src
  destination := dst
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move phase
  after := after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def queryFrameMove (h : ℕ) : QueryFrameMove → StackPrefixMove (Fin 9) QueryFrameSymbol QueryFrameLabel QueryFrameReg
  | .saveHistories => queryFrameTransfer 0 1 (by decide) (some queryFrameInner) [] .saveHistories (some (.move .saveVertices))
  | .saveVertices => queryFrameTransfer 0 2 (by decide) (some queryFrameInner) [] .saveVertices (some .skipArcs)
  | .saveWidth => queryFrameTransfer 0 3 (by decide) (some queryFrameOuter) [] .saveWidth (some (.move .saveTrial))
  | .saveTrial => queryFrameTransfer 0 4 (by decide) (some queryFrameOuter) [] .saveTrial (some (.move .saveRoot))
  | .saveRoot => queryFrameTransfer 0 5 (by decide) (some queryFrameOuter) [] .saveRoot (some (.move .saveTier))
  | .saveTier => queryFrameTransfer 0 6 (by decide) (some queryFrameOuter) [] .saveTier (some .chooseSide)
  | .saveLabels => queryFrameTransfer 0 8 (by decide) none [] .saveLabels (some (.move .feedLabels))
  | .feedLabels => queryFrameTransfer 8 7 (by decide) none [] .feedLabels (some (.move .markRanks))
  | .markRanks => queryFrameTransfer 8 7 (by decide) none ([queryFrameRankMark]++queryFrameTallies h++[queryFrameRankMark])
      .markRanks (some (.copy true))
  | .markBase => queryFrameTransfer 8 7 (by decide) none [queryFrameFalse,queryFrameQueryMark] .markBase (some (.move .emitTier))
  | .emitTier => queryFrameTransfer 6 7 (by decide) none [queryFrameFalse,queryFrameTally,queryFrameFalse] .emitTier (some (.move .markWidth))
  | .markWidth => queryFrameTransfer 8 7 (by decide) none [queryFrameFalse,queryFrameOuter] .markWidth (some (.move .emitWidth))
  | .emitWidth => queryFrameTransfer 3 7 (by decide) none [queryFrameOuter] .emitWidth (some (.move .emitHistories))
  | .emitHistories => queryFrameTransfer 1 7 (by decide) none [queryFrameOuter] .emitHistories (some (.move .markRoot))
  | .markRoot => queryFrameTransfer 8 7 (by decide) none [queryFrameFalse,queryFrameTally,queryFrameFalse] .markRoot (some (.move .emitRoot))
  | .emitRoot => queryFrameTransfer 5 7 (by decide) none [queryFrameFalse] .emitRoot (some (.move .emitVertices))
  | .emitVertices => queryFrameTransfer 2 7 (by decide) none [queryFrameFalse] .emitVertices (some (.move .emitTrial))
  | .emitTrial => queryFrameTransfer 4 7 (by decide) none [] .emitTrial none

private def queryFrameCopy (vertex : Bool) : StackWordCopy (Fin 9) QueryFrameSymbol QueryFrameLabel QueryFrameReg where
  source := if vertex then 2 else 1
  scratch := 8
  destination := 7
  source_scratch := by cases vertex <;> decide
  source_destination := by cases vertex <;> decide
  scratch_destination := by decide
  scan := .copy vertex
  restore := .restore vertex
  after := some (if vertex then .move .markBase else .markSide)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def queryFrameProgram (h : ℕ) : QueryFrameLabel → QueryFrameCode
  | .move phase => (queryFrameMove h phase).code
  | .skipArcs => pop 0 (fun _ => id) <|
      branch (fun token => decide (token = some queryFrameTally)) (queryFrameNext .skipArcs) (queryFrameNext (.move .saveWidth))
  | .chooseSide => pop 0 (fun _ => id) <| push 7 (fun _ => queryFrameRankMark) <|
      branch (fun token => decide (token = some queryFrameTally)) (queryFrameNext (.copy false)) (queryFrameNext .markSide)
  | .markSide => push 7 (fun _ => queryFrameQueryMark) (queryFrameNext (.move .saveLabels))
  | .copy vertex => (queryFrameCopy vertex).scanCode
  | .restore vertex => (queryFrameCopy vertex).restorePart.code

/-- Frame the exact query by reusing unary dimension and coordinate fields on live tapes. -/
abbrev steinerUnaryForestSeedQueryFrameMachine (h : ℕ) : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 7
  Γ _ := QueryFrameSymbol
  Λ := QueryFrameLabel
  σ := QueryFrameReg
  m := queryFrameProgram h
  main := .move .saveHistories
  initialState := none

private structure QueryFrameBuffers where
  live : List QueryFrameSymbol := []
  histories : List QueryFrameSymbol := []
  vertices : List QueryFrameSymbol := []
  width : List QueryFrameSymbol := []
  trial : List QueryFrameSymbol := []
  root : List QueryFrameSymbol := []
  tier : List QueryFrameSymbol := []
  output : List QueryFrameSymbol := []
  scratch : List QueryFrameSymbol := []

private def queryFrameTapes (b : QueryFrameBuffers) : Fin 9 → List QueryFrameSymbol :=
  ![b.live,b.histories,b.vertices,b.width,b.trial,b.root,b.tier,b.output,b.scratch]

private def queryFrameCfg (h : ℕ) (label : Option QueryFrameLabel) (buffers : QueryFrameBuffers) :
    (steinerUnaryForestSeedQueryFrameMachine h).Cfg := ⟨label,none,queryFrameTapes buffers⟩

private abbrev QueryFrameRun {h : ℕ} (a b : (steinerUnaryForestSeedQueryFrameMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryForestSeedQueryFrameMachine h).step a (some b) time

private def queryFrameThen {h : ℕ} {a b c : (steinerUnaryForestSeedQueryFrameMachine h).Cfg} {x y : ℕ}
    (first : QueryFrameRun (h := h) a b x) (last : QueryFrameRun (h := h) b c y) : QueryFrameRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private theorem queryFrameUpdateLive (b : QueryFrameBuffers) (word : List QueryFrameSymbol) :
    Function.update (queryFrameTapes b) 0 word = queryFrameTapes {b with live := word} := by
  funext slot; fin_cases slot <;> rfl

private theorem queryFrameUpdateOutput (b : QueryFrameBuffers) (word : List QueryFrameSymbol) :
    Function.update (queryFrameTapes b) 7 word = queryFrameTapes {b with output := word} := by
  funext slot; fin_cases slot <;> rfl

private theorem queryFrameTallies_reverse (n : ℕ) : (queryFrameTallies n).reverse = queryFrameTallies n := by
  simp only [queryFrameTallies,List.reverse_replicate]

private def queryFrameSaveCount (h : ℕ) (phase : QueryFrameMove) (count : ℕ) (mark : QueryFrameSymbol)
    (tail : List QueryFrameSymbol) (before after : QueryFrameBuffers)
    (delimiter : (queryFrameMove h phase).delimiter = some mark) (different : queryFrameTally ≠ mark)
    (input : queryFrameTapes before (queryFrameMove h phase).source = queryFrameTallies count++mark::tail)
    (shape : (queryFrameMove h phase).afterTapes (queryFrameTallies count) (mark::tail) (queryFrameTapes before) = queryFrameTapes after)
    (initial : (queryFrameMove h phase).initial = none) (label : (queryFrameMove h phase).again = .move phase) :
    QueryFrameRun (h := h) (queryFrameCfg h (some (.move phase)) before) (queryFrameCfg h (queryFrameMove h phase).after after) (count+1) := by
  let part := queryFrameMove h phase
  have allowed (symbol : QueryFrameSymbol) (inside : symbol ∈ queryFrameTallies count) : part.accept (some symbol) = true := by
    have exactSymbol : symbol = queryFrameTally := List.eq_of_mem_replicate inside
    simp [part,StackPrefixMove.accept,delimiter,exactSymbol,different]
  have stop : part.accept (mark::tail).head? = false := by simp [part,StackPrefixMove.accept,delimiter]
  have on : queryFrameProgram h part.again = part.code := by rw [show part.again = .move phase from label]; rfl
  have run := part.run (host := queryFrameProgram h) on (queryFrameTallies count) (mark::tail) (queryFrameTapes before) input allowed stop
  rw [show part.afterTapes _ _ _ = _ from shape,show part.initial = _ from initial,show part.again = _ from label,
    show (queryFrameTallies count).length = count by simp [queryFrameTallies]] at run
  exact run

private def queryFrameMoveAll (h : ℕ) (phase : QueryFrameMove) (word : List QueryFrameSymbol) (before after : QueryFrameBuffers)
    (delimiter : (queryFrameMove h phase).delimiter = none) (input : queryFrameTapes before (queryFrameMove h phase).source = word)
    (shape : (queryFrameMove h phase).afterTapes word [] (queryFrameTapes before) = queryFrameTapes after)
    (initial : (queryFrameMove h phase).initial = none) (label : (queryFrameMove h phase).again = .move phase) :
    QueryFrameRun (h := h) (queryFrameCfg h (some (.move phase)) before) (queryFrameCfg h (queryFrameMove h phase).after after) (word.length+1) := by
  let part := queryFrameMove h phase
  have on : queryFrameProgram h part.again = part.code := by rw [show part.again = .move phase from label]; rfl
  have run := part.runAll (host := queryFrameProgram h) on word (queryFrameTapes before) input delimiter
  rw [show part.afterTapes _ _ _ = _ from shape,show part.initial = _ from initial,show part.again = _ from label] at run
  exact run

private def queryFrameSkip (h arcs : ℕ) (tail : List QueryFrameSymbol) (buffers : QueryFrameBuffers) :
    QueryFrameRun (h := h) (queryFrameCfg h (some .skipArcs) {buffers with live := queryFrameTallies arcs++queryFrameInner::tail})
      (queryFrameCfg h (some (.move .saveWidth)) {buffers with live := tail}) (arcs+1) := by
  induction arcs with
  | zero =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    let before := {buffers with live := queryFrameInner::tail}
    have seen : queryFrameTapes before 0 = queryFrameInner::tail := rfl
    change some (TM2.stepAux (queryFrameProgram h .skipArcs) none (queryFrameTapes before)) = _
    simp only [queryFrameProgram,TM2.stepAux,seen,List.head?_cons,List.tail_cons,id_eq,queryFrameUpdateLive,queryFrameNext]
    rfl
  | succ arcs ih =>
    let tailWord := queryFrameTallies arcs++queryFrameInner::tail
    have tick : QueryFrameRun (h := h) (queryFrameCfg h (some .skipArcs) {buffers with live := queryFrameTally::tailWord})
        (queryFrameCfg h (some .skipArcs) {buffers with live := tailWord}) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      let before := {buffers with live := queryFrameTally::tailWord}
      have seen : queryFrameTapes before 0 = queryFrameTally::tailWord := rfl
      change some (TM2.stepAux (queryFrameProgram h .skipArcs) none (queryFrameTapes before)) = _
      simp only [queryFrameProgram,TM2.stepAux,seen,List.head?_cons,List.tail_cons,id_eq,queryFrameUpdateLive,queryFrameNext]
      rfl
    simpa only [tailWord,queryFrameTallies,List.replicate_succ,List.cons_append,Nat.add_comm 1] using queryFrameThen tick ih

private def queryFrameParsed (histories vertices width : ℕ) (coords : SteinerForestSeedLegCoordinates) : QueryFrameBuffers :=
  {live := queryFrameSideBit coords.side::queryFrameLabels coords,
   histories := queryFrameTallies histories,vertices := queryFrameTallies vertices,width := queryFrameTallies width,
   trial := queryFrameTallies coords.trial,root := queryFrameTallies coords.root,tier := queryFrameTallies coords.tier}

private theorem queryFrameSavedShape (before after : QueryFrameBuffers) (port : Fin 9)
    (mark : QueryFrameSymbol) (part : StackPrefixMove (Fin 9) QueryFrameSymbol QueryFrameLabel QueryFrameReg)
    (n : ℕ) (tail : List QueryFrameSymbol) (src : part.source = 0) (dst : part.destination = port) (insert : part.insert = [])
    (empty : queryFrameTapes before port = [])
    (exactTapes : Function.update (Function.update (queryFrameTapes before) port (queryFrameTallies n)) 0 tail = queryFrameTapes after) :
    part.afterTapes (queryFrameTallies n) (mark::tail) (queryFrameTapes before) = queryFrameTapes after := by
  simp only [StackPrefixMove.afterTapes,src,dst,insert,empty,queryFrameTallies_reverse,List.nil_append,List.append_nil,List.tail_cons]
  exact exactTapes

private def queryFrameParse (h histories vertices arcs width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    let raw := encodeSteinerUnaryForestSeedQueryFrame histories vertices arcs width coords
    QueryFrameRun (h := h) (queryFrameCfg h (some (.move .saveHistories)) {live := raw})
      (queryFrameCfg h (some .chooseSide) (queryFrameParsed histories vertices width coords))
      (histories+vertices+arcs+width+coords.trial+coords.root+coords.tier+7) := by
  let side := queryFrameSideBit coords.side::queryFrameLabels coords
  let tier := queryFrameTallies coords.tier++queryFrameOuter::side
  let root := queryFrameTallies coords.root++queryFrameOuter::tier
  let trial := queryFrameTallies coords.trial++queryFrameOuter::root
  let wide := queryFrameTallies width++queryFrameOuter::trial
  let arc := queryFrameTallies arcs++queryFrameInner::wide
  let vertex := queryFrameTallies vertices++queryFrameInner::arc
  let beginBuf : QueryFrameBuffers := {live := queryFrameTallies histories++queryFrameInner::vertex}
  let hBuf := {beginBuf with live := vertex,histories := queryFrameTallies histories}
  let nBuf := {hBuf with live := arc,vertices := queryFrameTallies vertices}
  let aBuf := {nBuf with live := wide}
  let wBuf := {aBuf with live := trial,width := queryFrameTallies width}
  let tBuf := {wBuf with live := root,trial := queryFrameTallies coords.trial}
  let rBuf := {tBuf with live := tier,root := queryFrameTallies coords.root}
  let final := {rBuf with live := side,tier := queryFrameTallies coords.tier}
  have historyStage := queryFrameSaveCount h .saveHistories histories queryFrameInner vertex beginBuf hBuf rfl (by decide) rfl
    (queryFrameSavedShape beginBuf hBuf 1 queryFrameInner _ histories vertex rfl rfl rfl rfl (by funext port; fin_cases port <;> rfl)) rfl rfl
  have vertexStage := queryFrameSaveCount h .saveVertices vertices queryFrameInner arc hBuf nBuf rfl (by decide) rfl
    (queryFrameSavedShape hBuf nBuf 2 queryFrameInner _ vertices arc rfl rfl rfl rfl (by funext port; fin_cases port <;> rfl)) rfl rfl
  have arcStage := queryFrameSkip h arcs wide nBuf
  have widthStage := queryFrameSaveCount h .saveWidth width queryFrameOuter trial aBuf wBuf rfl (by decide) rfl
    (queryFrameSavedShape aBuf wBuf 3 queryFrameOuter _ width trial rfl rfl rfl rfl (by funext port; fin_cases port <;> rfl)) rfl rfl
  have trialStage := queryFrameSaveCount h .saveTrial coords.trial queryFrameOuter root wBuf tBuf rfl (by decide) rfl
    (queryFrameSavedShape wBuf tBuf 4 queryFrameOuter _ coords.trial root rfl rfl rfl rfl (by funext port; fin_cases port <;> rfl)) rfl rfl
  have rootStage := queryFrameSaveCount h .saveRoot coords.root queryFrameOuter tier tBuf rBuf rfl (by decide) rfl
    (queryFrameSavedShape tBuf rBuf 5 queryFrameOuter _ coords.root tier rfl rfl rfl rfl (by funext port; fin_cases port <;> rfl)) rfl rfl
  have tierStage := queryFrameSaveCount h .saveTier coords.tier queryFrameOuter side rBuf final rfl (by decide) rfl
    (queryFrameSavedShape rBuf final 6 queryFrameOuter _ coords.tier side rfl rfl rfl rfl (by funext port; fin_cases port <;> rfl)) rfl rfl
  have all := queryFrameThen (queryFrameThen (queryFrameThen (queryFrameThen (queryFrameThen (queryFrameThen historyStage vertexStage)
    arcStage) widthStage) trialStage) rootStage) tierStage
  have startShape : beginBuf.live = encodeSteinerUnaryForestSeedQueryFrame histories vertices arcs width coords := by
    simp only [beginBuf,vertex,arc,wide,trial,root,tier,side,encodeSteinerUnaryForestSeedQueryFrame,queryFrameDimensions,
      encodeSteinerForestSeedLegCoordinates,List.append_assoc,List.cons_append]
  change QueryFrameRun (h := h) (queryFrameCfg h (some (.move .saveHistories)) {live := beginBuf.live})
    (queryFrameCfg h (some .chooseSide) (queryFrameParsed histories vertices width coords)) _ at all
  rw [startShape] at all
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private def queryFrameCopyTally (h : ℕ) (vertex : Bool) (count : ℕ) (b : QueryFrameBuffers)
    (source : queryFrameTapes b (queryFrameCopy vertex).source = queryFrameTallies count) (scratch : b.scratch = []) :
    QueryFrameRun (h := h) (queryFrameCfg h (some (.copy vertex)) b) (queryFrameCfg h (queryFrameCopy vertex).after
      {b with output := queryFrameTallies count++b.output}) (2*count+2) := by
  have run := (queryFrameCopy vertex).run (host := queryFrameProgram h) rfl rfl (queryFrameTallies count) (queryFrameTapes b) source scratch
  have endShape : Function.update (queryFrameTapes b) (queryFrameCopy vertex).destination
      ((queryFrameTallies count).reverse++queryFrameTapes b (queryFrameCopy vertex).destination) =
      queryFrameTapes {b with output := queryFrameTallies count++b.output} := by
    change Function.update (queryFrameTapes b) 7 ((queryFrameTallies count).reverse++b.output) = _
    rw [queryFrameTallies_reverse,queryFrameUpdateOutput]
  rw [endShape,show (queryFrameTallies count).length = count by simp [queryFrameTallies]] at run
  exact run

private def queryFrameChooseSide (h histories vertices width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    let parsed := queryFrameParsed histories vertices width coords
    let side := queryFrameQueryMark::(queryFrameTallies (if coords.side then histories else 0)++[queryFrameRankMark])
    QueryFrameRun (h := h) (queryFrameCfg h (some .chooseSide) parsed)
      (queryFrameCfg h (some (.move .saveLabels)) {parsed with live := queryFrameLabels coords,output := side}) (2*histories+4) := by
  let parsed := queryFrameParsed histories vertices width coords
  let chosen := {parsed with live := queryFrameLabels coords,output := [queryFrameRankMark]}
  have choose : QueryFrameRun (h := h) (queryFrameCfg h (some .chooseSide) parsed)
      (queryFrameCfg h (some (if coords.side then .copy false else .markSide)) chosen) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have head : queryFrameTapes parsed 0 = queryFrameSideBit coords.side::queryFrameLabels coords := rfl
    change some (TM2.stepAux (queryFrameProgram h .chooseSide) none (queryFrameTapes parsed)) = _
    simp only [queryFrameProgram,TM2.stepAux,head,List.tail_cons,List.head?_cons,id_eq,queryFrameUpdateLive,queryFrameUpdateOutput,queryFrameNext]
    cases coords.side <;> rfl
  have mark (b : QueryFrameBuffers) : QueryFrameRun (h := h) (queryFrameCfg h (some .markSide) b)
      (queryFrameCfg h (some (.move .saveLabels)) {b with output := queryFrameQueryMark::b.output}) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (TM2.stepAux (queryFrameProgram h .markSide) none (queryFrameTapes b)) = _
    simp only [queryFrameProgram,TM2.stepAux,queryFrameNext,queryFrameUpdateOutput]
    rfl
  cases side : coords.side
  · simp only [side,Bool.false_eq_true,ite_false,queryFrameTallies,List.replicate_zero,List.nil_append] at choose ⊢
    have all := queryFrameThen choose (mark chosen)
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩
  · simp only [side,ite_true] at choose ⊢
    have copy := queryFrameCopyTally h false histories chosen rfl rfl
    have all := queryFrameThen (queryFrameThen choose copy) (mark {chosen with output := queryFrameTallies histories++[queryFrameRankMark]})
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private def queryFrameAssembleRanks (h histories vertices width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    let b := queryFrameParsed histories vertices width coords
    let sideBlock := if coords.side then histories else 0
    let labels := queryFrameLabels coords
    let side := queryFrameQueryMark::(queryFrameTallies sideBlock++[queryFrameRankMark])
    QueryFrameRun (h := h) (queryFrameCfg h (some (.move .saveLabels)) {b with live := labels,output := side})
      (queryFrameCfg h (some (.move .markBase)) {b with live := [],output := queryFrameTallies vertices++queryFrameRest h sideBlock coords})
      (2*labels.length+2*vertices+5) := by
  let b := queryFrameParsed histories vertices width coords
  let sideBlock := if coords.side then histories else 0
  let labels := queryFrameLabels coords
  let side := queryFrameQueryMark::(queryFrameTallies sideBlock++[queryFrameRankMark])
  let before := {b with live := labels,output := side}
  let saved := {before with live := [],scratch := labels.reverse}
  let joined := {saved with scratch := [],output := labels++side}
  let header := {joined with output := queryFrameRest h sideBlock coords}
  have save := queryFrameMoveAll h .saveLabels labels before saved rfl rfl (by
    change Function.update (Function.update (queryFrameTapes before) (8 : Fin 9) ([]++labels.reverse++[])) 0 [] = _
    rw [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have feed := queryFrameMoveAll h .feedLabels labels.reverse saved joined rfl rfl (by
    change Function.update (Function.update (queryFrameTapes saved) (7 : Fin 9) ([]++labels.reverse.reverse++side)) 8 [] = _
    rw [List.nil_append,List.reverse_reverse]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have mark := queryFrameMoveAll h .markRanks [] joined header rfl rfl (by
    change Function.update (Function.update (queryFrameTapes joined) (7 : Fin 9)
      (([queryFrameRankMark]++queryFrameTallies h++[queryFrameRankMark])++[]++(labels++side))) 8 [] = _
    have same : ([queryFrameRankMark]++queryFrameTallies h++[queryFrameRankMark])++[]++(labels++side) = queryFrameRest h sideBlock coords := by
      simp only [queryFrameRest,side,labels,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
    rw [same]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have copy := queryFrameCopyTally h true vertices header rfl rfl
  have run := queryFrameThen (queryFrameThen (queryFrameThen save feed) mark) copy
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change labels.length+1+(labels.reverse.length+1)+1+(2*vertices+2) ≤ 2*labels.length+2*vertices+5
  simp only [List.length_reverse]
  omega

private theorem queryFrameEmissionShape (part : StackPrefixMove (Fin 9) QueryFrameSymbol QueryFrameLabel QueryFrameReg)
    (source : Fin 9) (inserted : List QueryFrameSymbol) (n : ℕ) (before after : QueryFrameBuffers)
    (src : part.source = source) (dst : part.destination = 7) (insert : part.insert = inserted)
    (last : Function.update (Function.update (queryFrameTapes before) 7 (inserted++queryFrameTallies n++before.output)) source [] =
      queryFrameTapes after) : part.afterTapes (queryFrameTallies n) [] (queryFrameTapes before) = queryFrameTapes after := by
  simp only [StackPrefixMove.afterTapes,src,dst,insert,queryFrameTallies_reverse,List.tail_nil]
  exact last

private def queryFrameEmit (h : ℕ) (phase : QueryFrameMove) (count : ℕ) (before after : QueryFrameBuffers)
    (delimiter : (queryFrameMove h phase).delimiter = none)
    (input : queryFrameTapes before (queryFrameMove h phase).source = queryFrameTallies count)
    (shape : (queryFrameMove h phase).afterTapes (queryFrameTallies count) [] (queryFrameTapes before) = queryFrameTapes after)
    (initial : (queryFrameMove h phase).initial = none) (label : (queryFrameMove h phase).again = .move phase) :
    QueryFrameRun (h := h) (queryFrameCfg h (some (.move phase)) before) (queryFrameCfg h (queryFrameMove h phase).after after) (count+1) := by
  have run := queryFrameMoveAll h phase (queryFrameTallies count) before after delimiter input shape initial label
  rw [show (queryFrameTallies count).length = count by simp [queryFrameTallies]] at run
  exact run

private def queryFrameAssembleBase (h histories vertices width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    let b := queryFrameParsed histories vertices width coords
    let ranked := queryFrameTallies vertices++queryFrameRest h (if coords.side then histories else 0) coords
    QueryFrameRun (h := h) (queryFrameCfg h (some (.move .markBase)) {b with live := [],output := ranked})
      (queryFrameCfg h none {output := steinerUnaryForestSeedQueryFrameAnswer h histories vertices width coords})
      (coords.tier+width+histories+coords.root+vertices+coords.trial+9) := by
  let b := queryFrameParsed histories vertices width coords
  let ranked := queryFrameTallies vertices++queryFrameRest h (if coords.side then histories else 0) coords
  let before := {b with live := [],output := ranked}
  let baseMark := {before with output := [queryFrameFalse,queryFrameQueryMark]++before.output}
  let tier := {baseMark with tier := [],output := [queryFrameFalse,queryFrameTally,queryFrameFalse]++queryFrameTallies coords.tier++baseMark.output}
  let widthMark := {tier with output := [queryFrameFalse,queryFrameOuter]++tier.output}
  let wide := {widthMark with width := [],output := [queryFrameOuter]++queryFrameTallies width++widthMark.output}
  let history := {wide with histories := [],output := [queryFrameOuter]++queryFrameTallies histories++wide.output}
  let rootMark := {history with output := [queryFrameFalse,queryFrameTally,queryFrameFalse]++history.output}
  let root := {rootMark with root := [],output := [queryFrameFalse]++queryFrameTallies coords.root++rootMark.output}
  let vertex := {root with vertices := [],output := [queryFrameFalse]++queryFrameTallies vertices++root.output}
  let done := {vertex with trial := [],output := queryFrameTallies coords.trial++vertex.output}
  have markedBase := queryFrameEmit h .markBase 0 before baseMark rfl rfl
    (queryFrameEmissionShape _ 8 _ 0 before baseMark rfl rfl rfl (by funext slot; fin_cases slot <;> rfl)) rfl rfl
  have wroteTier := queryFrameEmit h .emitTier coords.tier baseMark tier rfl rfl
    (queryFrameEmissionShape _ 6 _ coords.tier baseMark tier rfl rfl rfl (by funext slot; fin_cases slot <;> rfl)) rfl rfl
  have markedWidth := queryFrameEmit h .markWidth 0 tier widthMark rfl rfl
    (queryFrameEmissionShape _ 8 _ 0 tier widthMark rfl rfl rfl (by funext slot; fin_cases slot <;> rfl)) rfl rfl
  have wroteWidth := queryFrameEmit h .emitWidth width widthMark wide rfl rfl
    (queryFrameEmissionShape _ 3 _ width widthMark wide rfl rfl rfl (by funext slot; fin_cases slot <;> rfl)) rfl rfl
  have wroteHistories := queryFrameEmit h .emitHistories histories wide history rfl rfl
    (queryFrameEmissionShape _ 1 _ histories wide history rfl rfl rfl (by funext slot; fin_cases slot <;> rfl)) rfl rfl
  have markedRoot := queryFrameEmit h .markRoot 0 history rootMark rfl rfl
    (queryFrameEmissionShape _ 8 _ 0 history rootMark rfl rfl rfl (by funext slot; fin_cases slot <;> rfl)) rfl rfl
  have wroteRoot := queryFrameEmit h .emitRoot coords.root rootMark root rfl rfl
    (queryFrameEmissionShape _ 5 _ coords.root rootMark root rfl rfl rfl (by funext slot; fin_cases slot <;> rfl)) rfl rfl
  have wroteVertices := queryFrameEmit h .emitVertices vertices root vertex rfl rfl
    (queryFrameEmissionShape _ 2 _ vertices root vertex rfl rfl rfl (by funext slot; fin_cases slot <;> rfl)) rfl rfl
  have wroteTrial := queryFrameEmit h .emitTrial coords.trial vertex done rfl rfl
    (queryFrameEmissionShape _ 4 _ coords.trial vertex done rfl rfl rfl (by funext slot; fin_cases slot <;> rfl)) rfl rfl
  have prefixRun := queryFrameThen (queryFrameThen (queryFrameThen (queryFrameThen markedBase wroteTier) markedWidth) wroteWidth)
    wroteHistories
  have suffix := queryFrameThen (queryFrameThen (queryFrameThen markedRoot wroteRoot) wroteVertices) wroteTrial
  have all := queryFrameThen prefixRun suffix
  have exactFrame : done.output = steinerUnaryForestSeedQueryFrameAnswer h histories vertices width coords := by
    rw [queryFrameAnswerShape]
    simp only [done,vertex,root,rootMark,history,wide,widthMark,tier,baseMark,before,ranked,queryFrameShape,
      List.append_assoc,List.cons_append,List.nil_append]
  change QueryFrameRun (h := h) (queryFrameCfg h (some (.move .markBase)) before)
    (queryFrameCfg h none {output := done.output}) _ at all
  rw [exactFrame] at all
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem queryFrameRawLength (histories vertices arcs width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    (encodeSteinerUnaryForestSeedQueryFrame histories vertices arcs width coords).length =
      histories+vertices+arcs+width+coords.trial+coords.root+coords.tier+(queryFrameLabels coords).length+8 := by
  simp only [encodeSteinerUnaryForestSeedQueryFrame,queryFrameDimensions,encodeSteinerForestSeedLegCoordinates,
    queryFrameTallies,List.length_append,List.length_cons,List.length_replicate]
  omega

/-- The native query assembler takes a linear number of transitions in the unary input length. -/
noncomputable def steinerUnaryForestSeedQueryFrameClock : Polynomial ℕ :=
  Polynomial.C 4*Polynomial.X+Polynomial.C 25

/-- The dimension and leg-coordinate fields assemble to the exact next native input, with every scratch tape empty. -/
noncomputable def steinerUnaryForestSeedQueryFrameMachine_run (h histories vertices arcs width : ℕ)
    (coords : SteinerForestSeedLegCoordinates) :
    let raw := encodeSteinerUnaryForestSeedQueryFrame histories vertices arcs width coords
    TM2OutputsInTime (steinerUnaryForestSeedQueryFrameMachine h) raw
      (some (steinerUnaryForestSeedQueryFrameAnswer h histories vertices width coords))
      (steinerUnaryForestSeedQueryFrameClock.eval raw.length) := by
  let raw := encodeSteinerUnaryForestSeedQueryFrame histories vertices arcs width coords
  let out := steinerUnaryForestSeedQueryFrameAnswer h histories vertices width coords
  have parsed := queryFrameParse h histories vertices arcs width coords
  have side := queryFrameChooseSide h histories vertices width coords
  have ranked := queryFrameAssembleRanks h histories vertices width coords
  have base := queryFrameAssembleBase h histories vertices width coords
  have all := queryFrameThen (queryFrameThen (queryFrameThen parsed side) ranked) base
  have initial : queryFrameCfg h (some (.move .saveHistories)) {live := raw} =
      initList (steinerUnaryForestSeedQueryFrameMachine h) raw := by
    apply congrArg (TM2.Cfg.mk (some (QueryFrameLabel.move .saveHistories)) none)
    funext slot; fin_cases slot <;> rfl
  have final : queryFrameCfg h none {output := out} = haltList (steinerUnaryForestSeedQueryFrameMachine h) out := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot; fin_cases slot <;> rfl
  change QueryFrameRun (h := h) (queryFrameCfg h (some (.move .saveHistories)) {live := raw})
    (queryFrameCfg h none {output := out}) _ at all
  rw [initial,final] at all
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestSeedQueryFrameClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    queryFrameRawLength]
  omega

/-- For fixed height, the assembler computes the typed query frame in polynomial time. -/
noncomputable def steinerUnaryForestSeedQueryFrameMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : ℕ × ℕ × ℕ × ℕ × SteinerForestSeedLegCoordinates =>
        encodeSteinerUnaryForestSeedQueryFrame input.1 input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2)
      id (fun input => steinerUnaryForestSeedQueryFrameAnswer h input.1 input.2.1 input.2.2.2.1 input.2.2.2.2) where
  tm := steinerUnaryForestSeedQueryFrameMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestSeedQueryFrameClock
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using
      steinerUnaryForestSeedQueryFrameMachine_run h input.1 input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2

/-- The output length is linear in the size of the input words at fixed height. -/
noncomputable def steinerUnaryForestSeedQueryAssemblyFrame (h : ℕ) : Polynomial ℕ :=
  Polynomial.C 2*Polynomial.X+Polynomial.C (h+15)

theorem steinerUnaryForestSeedQueryFrameAnswer_length_le (h histories vertices arcs width : ℕ)
    (coords : SteinerForestSeedLegCoordinates) :
    (steinerUnaryForestSeedQueryFrameAnswer h histories vertices width coords).length ≤
      (steinerUnaryForestSeedQueryAssemblyFrame h).eval (encodeSteinerUnaryForestSeedQueryFrame histories vertices arcs width coords).length := by
  rw [queryFrameAnswerShape,queryFrameRawLength]
  have sideFits : (if coords.side then histories else 0) ≤ histories := by split <;> omega
  simp only [steinerUnaryForestSeedQueryAssemblyFrame,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    queryFrameShape,queryFrameRest,List.length_append,List.length_cons,List.length_nil,queryFrameTallies,List.length_replicate]
  omega

end OnlineReachabilityPreservers
