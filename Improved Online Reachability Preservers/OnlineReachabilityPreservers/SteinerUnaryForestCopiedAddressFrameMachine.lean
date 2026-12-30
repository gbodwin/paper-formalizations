import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerUnaryForestCopiedAddressMachine
import OnlineReachabilityPreservers.SteinerUnaryForestSeedQueryFrameMachine

/-! Frame the copied address scan and tier controls from a common graph dimension word. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CopiedFrameSymbol := SteinerSeedLowCellLookupSymbol
private def copiedFrameOuter : CopiedFrameSymbol := Sum.inl ()
private def copiedFrameBit (b : Bool) : CopiedFrameSymbol := Sum.inr (steinerGraphSeedWordSymbol (some b))
private def copiedFrameInner : CopiedFrameSymbol := Sum.inr (steinerGraphSeedWordSymbol none)
private def copiedFrameRankEnd : CopiedFrameSymbol := steinerForestSeedPositionRankWire (Sum.inl ())
private def copiedFrameTallies (n : ℕ) : List CopiedFrameSymbol := List.replicate n (copiedFrameBit true)
private def copiedFrameLabels (coords : SteinerForestSeedLegCoordinates) : List CopiedFrameSymbol :=
  (encodeSteinerUnaryHistoryRankWords coords.labels).map steinerForestSeedPositionRankWire

/-- The copied address frame shares the ordinary seed symbols for the separators and unary tallies. -/
def steinerForestCopiedAddressFrameWire : SteinerForestCopiedAddressSymbol → SteinerSeedLowCellLookupSymbol
  | .inl _ => Sum.inl ()
  | .inr token => steinerForestSeedPositionRankWire token

theorem steinerForestCopiedAddressFrameWire_injective : Function.Injective steinerForestCopiedAddressFrameWire := by
  intro a b same
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> try cases same
  all_goals rfl

/-- The proposal width and tier are retained before the exact copied address input. -/
def steinerUnaryForestCopiedAddressFrameAnswer (h histories vertices width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    List SteinerSeedLowCellLookupSymbol :=
  copiedFrameTallies width++copiedFrameOuter::(copiedFrameTallies coords.tier++copiedFrameOuter::
    (encodeSteinerUnaryForestCopiedAddress h ⟨histories,vertices,coords.root,coords.side,coords.labels⟩).map steinerForestCopiedAddressFrameWire)

private def copiedFrameRankPart (h vertices : ℕ) (coords : SteinerForestSeedLegCoordinates) : List CopiedFrameSymbol :=
  copiedFrameTallies vertices++copiedFrameRankEnd::(copiedFrameTallies h++copiedFrameRankEnd::copiedFrameLabels coords)

private theorem copiedFrameAddressShape (h histories vertices : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    (encodeSteinerUnaryForestCopiedAddress h ⟨histories,vertices,coords.root,coords.side,coords.labels⟩).map steinerForestCopiedAddressFrameWire =
      copiedFrameTallies histories++copiedFrameBit false::(copiedFrameTallies coords.root++copiedFrameBit false::copiedFrameBit coords.side::
        copiedFrameOuter::(copiedFrameRankPart h vertices coords++[copiedFrameOuter,copiedFrameBit coords.side])) := by
  let bit (b : Bool) : SteinerForestCopiedAddressSymbol := Sum.inr (Sum.inr (some b))
  change List.map steinerForestCopiedAddressFrameWire
    ((encodeSteinerUnaryForestCopyRankOffset histories coords.root coords.side).map bit++Sum.inl ()::
      ((encodeSteinerUnaryHistoryRankScan vertices h coords.labels).map Sum.inr++[Sum.inl (),bit coords.side])) = _
  have offset : encodeSteinerUnaryForestCopyRankOffset histories coords.root coords.side =
      List.replicate histories true++false::(List.replicate coords.root true++[false,coords.side]) := rfl
  simp only [offset,encodeSteinerUnaryHistoryRankScan,copiedFrameRankPart,copiedFrameLabels,copiedFrameTallies,List.map_append,
    List.map_cons,List.map_map,List.map_replicate,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private inductive CopiedFrameMove where
  | saveHistories | saveVertices | saveWidth | saveRoot | saveTier | saveLabels | emitLabels | markRanks
  | emitVertices | markOffset | emitSide | emitRoot | emitHistories | markTier | emitTier | emitWidth
  deriving DecidableEq

private instance : Fintype CopiedFrameMove where
  elems := {.saveHistories,.saveVertices,.saveWidth,.saveRoot,.saveTier,.saveLabels,.emitLabels,.markRanks,
    .emitVertices,.markOffset,.emitSide,.emitRoot,.emitHistories,.markTier,.emitTier,.emitWidth}
  complete phase := by cases phase <;> decide

private inductive CopiedFrameLabel where
  | move (phase : CopiedFrameMove) | skip (arcs : Bool) | side
  deriving Fintype

private abbrev CopiedFrameCode := StackMachineTag.Program (Fin 9) CopiedFrameSymbol CopiedFrameLabel (Option CopiedFrameSymbol)

private def copiedFrameNext (label : CopiedFrameLabel) : CopiedFrameCode := load (fun _ => none) (goto fun _ => label)

private def copiedFrameTransfer (source destination : Fin 9) (apart : source ≠ destination) (delimiter : Option CopiedFrameSymbol)
    (insert : List CopiedFrameSymbol) (phase : CopiedFrameMove) (after : Option CopiedFrameLabel) :
    StackPrefixMove (Fin 9) CopiedFrameSymbol CopiedFrameLabel (Option CopiedFrameSymbol) where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move phase
  after := after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def copiedFrameMove (h : ℕ) : CopiedFrameMove → StackPrefixMove (Fin 9) CopiedFrameSymbol CopiedFrameLabel (Option CopiedFrameSymbol)
  | .saveHistories => copiedFrameTransfer 0 1 (by decide) (some copiedFrameInner) [] .saveHistories (some (.move .saveVertices))
  | .saveVertices => copiedFrameTransfer 0 2 (by decide) (some copiedFrameInner) [] .saveVertices (some (.skip true))
  | .saveWidth => copiedFrameTransfer 0 3 (by decide) (some copiedFrameOuter) [] .saveWidth (some (.skip false))
  | .saveRoot => copiedFrameTransfer 0 4 (by decide) (some copiedFrameOuter) [] .saveRoot (some (.move .saveTier))
  | .saveTier => copiedFrameTransfer 0 5 (by decide) (some copiedFrameOuter) [] .saveTier (some .side)
  | .saveLabels => copiedFrameTransfer 0 6 (by decide) none [] .saveLabels (some (.move .emitLabels))
  | .emitLabels => copiedFrameTransfer 6 7 (by decide) none [] .emitLabels (some (.move .markRanks))
  | .markRanks => copiedFrameTransfer 6 7 (by decide) none
      (copiedFrameRankEnd::(copiedFrameTallies h++[copiedFrameRankEnd])) .markRanks (some (.move .emitVertices))
  | .emitVertices => copiedFrameTransfer 2 7 (by decide) none [] .emitVertices (some (.move .markOffset))
  | .markOffset => copiedFrameTransfer 6 7 (by decide) none [copiedFrameOuter] .markOffset (some (.move .emitSide))
  | .emitSide => copiedFrameTransfer 8 7 (by decide) none [copiedFrameBit false] .emitSide (some (.move .emitRoot))
  | .emitRoot => copiedFrameTransfer 4 7 (by decide) none [copiedFrameBit false] .emitRoot (some (.move .emitHistories))
  | .emitHistories => copiedFrameTransfer 1 7 (by decide) none [] .emitHistories (some (.move .markTier))
  | .markTier => copiedFrameTransfer 6 7 (by decide) none [copiedFrameOuter] .markTier (some (.move .emitTier))
  | .emitTier => copiedFrameTransfer 5 7 (by decide) none [copiedFrameOuter] .emitTier (some (.move .emitWidth))
  | .emitWidth => copiedFrameTransfer 3 7 (by decide) none [] .emitWidth none

private def copiedFrameSkipAfter (arcs : Bool) : CopiedFrameLabel :=
  .move (if arcs then .saveWidth else .saveRoot)

private def copiedFrameProgram (h : ℕ) : CopiedFrameLabel → CopiedFrameCode
  | .move phase => (copiedFrameMove h phase).code
  | .skip arcs => pop 0 (fun _ => id) <|
      branch (fun read => decide (read = some (copiedFrameBit true)))
        (copiedFrameNext (.skip arcs)) (copiedFrameNext (copiedFrameSkipAfter arcs))
  | .side => pop 0 (fun _ => id) <|
      push 8 (fun read => read.getD (copiedFrameBit false)) <|
      push 7 (fun read => read.getD (copiedFrameBit false)) <|
      push 7 (fun _ => copiedFrameOuter) (copiedFrameNext (.move .saveLabels))

/-- Translate the shared live dimension and coordinate packet into the copied address scan input. -/
abbrev steinerUnaryForestCopiedAddressFrameMachine (h : ℕ) : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 7
  Γ _ := CopiedFrameSymbol
  Λ := CopiedFrameLabel
  σ := Option CopiedFrameSymbol
  m := copiedFrameProgram h
  main := .move .saveHistories
  initialState := none

private structure CopiedFrameTapes where
  live : List CopiedFrameSymbol := []
  histories : List CopiedFrameSymbol := []
  vertices : List CopiedFrameSymbol := []
  width : List CopiedFrameSymbol := []
  root : List CopiedFrameSymbol := []
  tier : List CopiedFrameSymbol := []
  scratch : List CopiedFrameSymbol := []
  output : List CopiedFrameSymbol := []
  side : List CopiedFrameSymbol := []

private def copiedFrameTapes (tapes : CopiedFrameTapes) : Fin 9 → List CopiedFrameSymbol :=
  ![tapes.live,tapes.histories,tapes.vertices,tapes.width,tapes.root,tapes.tier,tapes.scratch,tapes.output,tapes.side]

private def copiedFrameCfg (h : ℕ) (label : Option CopiedFrameLabel) (tapes : CopiedFrameTapes) :
    (steinerUnaryForestCopiedAddressFrameMachine h).Cfg := ⟨label,none,copiedFrameTapes tapes⟩

private abbrev CopiedFrameRun {h : ℕ} (first last : (steinerUnaryForestCopiedAddressFrameMachine h).Cfg) (steps : ℕ) :=
  EvalsToInTime (steinerUnaryForestCopiedAddressFrameMachine h).step first (some last) steps

private def copiedFrameThen {h : ℕ} {a b c : (steinerUnaryForestCopiedAddressFrameMachine h).Cfg} {x y : ℕ}
    (first : CopiedFrameRun (h := h) a b x) (last : CopiedFrameRun (h := h) b c y) : CopiedFrameRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private theorem copiedFrameTalliesReverse (n : ℕ) : (copiedFrameTallies n).reverse = copiedFrameTallies n := by
  simp only [copiedFrameTallies,List.reverse_replicate]

private theorem copiedFrameUpdateLive (tapes : CopiedFrameTapes) (word : List CopiedFrameSymbol) :
    Function.update (copiedFrameTapes tapes) 0 word = copiedFrameTapes {tapes with live := word} := by
  funext port; fin_cases port <;> rfl

private def copiedFrameSave (h : ℕ) (phase : CopiedFrameMove) (count : ℕ) (mark : CopiedFrameSymbol)
    (tail : List CopiedFrameSymbol) (before after : CopiedFrameTapes) (slot : Fin 9)
    (source : (copiedFrameMove h phase).source = 0) (dest : (copiedFrameMove h phase).destination = slot)
    (separator : (copiedFrameMove h phase).delimiter = some mark) (different : copiedFrameBit true ≠ mark)
    (insert : (copiedFrameMove h phase).insert = []) (empty : copiedFrameTapes before slot = [])
    (input : before.live = copiedFrameTallies count++mark::tail)
    (tapes : Function.update (Function.update (copiedFrameTapes before) slot (copiedFrameTallies count)) 0 tail = copiedFrameTapes after) :
    CopiedFrameRun (h := h) (copiedFrameCfg h (some (.move phase)) before)
      (copiedFrameCfg h (copiedFrameMove h phase).after after) (count+1) := by
  let part := copiedFrameMove h phase
  have label : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = none := by cases phase <;> rfl
  have entry : copiedFrameProgram h part.again = part.code := by rw [label]; rfl
  have words : copiedFrameTapes before part.source = List.replicate count (copiedFrameBit true)++mark::tail := by
    rw [show part.source = 0 from source]
    exact input
  have accept : part.accept (some (copiedFrameBit true)) = true := by simp [StackPrefixMove.accept,show part.delimiter = _ from separator,different]
  have stop : part.accept (mark::tail).head? = false := by simp [StackPrefixMove.accept,show part.delimiter = _ from separator]
  have execution := part.runUnary (host := copiedFrameProgram h) entry (copiedFrameBit true) count (mark::tail)
    (copiedFrameTapes before) words accept stop
  have shape : part.afterTapes (copiedFrameTallies count) (mark::tail) (copiedFrameTapes before) = copiedFrameTapes after := by
    simp only [StackPrefixMove.afterTapes,show part.source = _ from source,show part.destination = _ from dest,
      show part.insert = _ from insert,empty,copiedFrameTalliesReverse,List.nil_append,List.append_nil,List.tail_cons]
    exact tapes
  rw [label,initial,show part.afterTapes (List.replicate count (copiedFrameBit true)) (mark::tail) (copiedFrameTapes before) = _ from shape] at execution
  exact execution

private def copiedFrameSkip (h : ℕ) (arcs : Bool) (count : ℕ) (mark : CopiedFrameSymbol) (tail : List CopiedFrameSymbol)
    (different : mark ≠ copiedFrameBit true) (b : CopiedFrameTapes) :
    CopiedFrameRun (h := h) (copiedFrameCfg h (some (.skip arcs)) {b with live := copiedFrameTallies count++mark::tail})
      (copiedFrameCfg h (some (copiedFrameSkipAfter arcs)) {b with live := tail}) (count+1) := by
  induction count with
  | zero =>
    let start := {b with live := mark::tail}
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have tape : copiedFrameTapes start 0 = mark::tail := rfl
    change some (TM2.stepAux (copiedFrameProgram h (.skip arcs)) none (copiedFrameTapes start)) = _
    simp only [copiedFrameProgram,TM2.stepAux,tape,List.head?_cons,List.tail_cons,id_eq,Option.some.injEq,different,
      decide_false,Bool.cond_false,copiedFrameNext,copiedFrameUpdateLive]
    rfl
  | succ count ih =>
    let rest := copiedFrameTallies count++mark::tail
    let start := {b with live := copiedFrameBit true::rest}
    have next : CopiedFrameRun (h := h) (copiedFrameCfg h (some (.skip arcs)) start)
        (copiedFrameCfg h (some (.skip arcs)) {b with live := rest}) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      have tape : copiedFrameTapes start 0 = copiedFrameBit true::rest := rfl
      change some (TM2.stepAux (copiedFrameProgram h (.skip arcs)) none (copiedFrameTapes start)) = _
      simp only [copiedFrameProgram,TM2.stepAux,tape,List.head?_cons,List.tail_cons,id_eq,decide_true,Bool.cond_true,
        copiedFrameNext,copiedFrameUpdateLive]
      rfl
    simpa only [start,rest,copiedFrameTallies,List.replicate_succ,List.cons_append,Nat.add_comm 1] using copiedFrameThen next ih

private def copiedFrameAsInput (histories vertices arcs width : ℕ) (coords : SteinerForestSeedLegCoordinates) : List CopiedFrameSymbol :=
  copiedFrameTallies histories++copiedFrameInner::(copiedFrameTallies vertices++copiedFrameInner::
    (copiedFrameTallies arcs++copiedFrameInner::(copiedFrameTallies width++copiedFrameOuter::
      (copiedFrameTallies coords.trial++copiedFrameOuter::(copiedFrameTallies coords.root++copiedFrameOuter::
        (copiedFrameTallies coords.tier++copiedFrameOuter::copiedFrameBit coords.side::copiedFrameLabels coords))))))

private theorem copiedFrameAsInput_eq (histories vertices arcs width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    encodeSteinerUnaryForestSeedQueryFrame histories vertices arcs width coords = copiedFrameAsInput histories vertices arcs width coords := by
  change (copiedFrameTallies histories++copiedFrameInner::(copiedFrameTallies vertices++copiedFrameInner::
    (copiedFrameTallies arcs++copiedFrameInner::copiedFrameTallies width)))++copiedFrameOuter::
      (copiedFrameTallies coords.trial++copiedFrameOuter::(copiedFrameTallies coords.root++copiedFrameOuter::
        (copiedFrameTallies coords.tier++copiedFrameOuter::(if coords.side then copiedFrameBit true else copiedFrameBit false)::
          copiedFrameLabels coords))) = _
  have bit : (if coords.side then copiedFrameBit true else copiedFrameBit false) = copiedFrameBit coords.side := by
    cases coords.side <;> rfl
  simp only [bit,copiedFrameAsInput,List.append_assoc,List.cons_append]

private def copiedFrameParsed (histories vertices width : ℕ) (coords : SteinerForestSeedLegCoordinates) : CopiedFrameTapes :=
  {live := copiedFrameBit coords.side::copiedFrameLabels coords,
   histories := copiedFrameTallies histories,vertices := copiedFrameTallies vertices,width := copiedFrameTallies width,
   root := copiedFrameTallies coords.root,tier := copiedFrameTallies coords.tier}

private def copiedFrameParse (h histories vertices arcs width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    CopiedFrameRun (h := h)
      (copiedFrameCfg h (some (.move .saveHistories)) {live := encodeSteinerUnaryForestSeedQueryFrame histories vertices arcs width coords})
      (copiedFrameCfg h (some .side) (copiedFrameParsed histories vertices width coords))
      (histories+vertices+arcs+width+coords.trial+coords.root+coords.tier+7) := by
  let side := copiedFrameBit coords.side::copiedFrameLabels coords
  let tier := copiedFrameTallies coords.tier++copiedFrameOuter::side
  let root := copiedFrameTallies coords.root++copiedFrameOuter::tier
  let trial := copiedFrameTallies coords.trial++copiedFrameOuter::root
  let wide := copiedFrameTallies width++copiedFrameOuter::trial
  let arc := copiedFrameTallies arcs++copiedFrameInner::wide
  let vertex := copiedFrameTallies vertices++copiedFrameInner::arc
  let before : CopiedFrameTapes := {live := copiedFrameAsInput histories vertices arcs width coords}
  let historyBuf := {before with live := vertex,histories := copiedFrameTallies histories}
  let vertexBuf := {historyBuf with live := arc,vertices := copiedFrameTallies vertices}
  let arcBuf := {vertexBuf with live := wide}
  let widthBuf := {arcBuf with live := trial,width := copiedFrameTallies width}
  let trialBuf := {widthBuf with live := root}
  let rootBuf := {trialBuf with live := tier,root := copiedFrameTallies coords.root}
  let saved := copiedFrameParsed histories vertices width coords
  have saveHistory := copiedFrameSave h .saveHistories histories copiedFrameInner vertex before historyBuf 1 rfl rfl rfl
    (by decide) rfl rfl rfl (by funext port; fin_cases port <;> rfl)
  have saveVertices := copiedFrameSave h .saveVertices vertices copiedFrameInner arc historyBuf vertexBuf 2 rfl rfl rfl
    (by decide) rfl rfl rfl (by funext port; fin_cases port <;> rfl)
  have passArcs := copiedFrameSkip h true arcs copiedFrameInner wide (by decide) vertexBuf
  have saveWidth := copiedFrameSave h .saveWidth width copiedFrameOuter trial arcBuf widthBuf 3 rfl rfl rfl
    (by decide) rfl rfl rfl (by funext port; fin_cases port <;> rfl)
  have passTrial := copiedFrameSkip h false coords.trial copiedFrameOuter root (by decide) widthBuf
  have saveRoot := copiedFrameSave h .saveRoot coords.root copiedFrameOuter tier trialBuf rootBuf 4 rfl rfl rfl
    (by decide) rfl rfl rfl (by funext port; fin_cases port <;> rfl)
  have saveTier := copiedFrameSave h .saveTier coords.tier copiedFrameOuter side rootBuf saved 5 rfl rfl rfl
    (by decide) rfl rfl rfl (by funext port; fin_cases port <;> rfl)
  have all := copiedFrameThen (copiedFrameThen (copiedFrameThen (copiedFrameThen (copiedFrameThen (copiedFrameThen saveHistory
    saveVertices) passArcs) saveWidth) passTrial) saveRoot) saveTier
  rw [copiedFrameAsInput_eq]
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private def copiedFrameChoose (h : ℕ) (bit : Bool) (labels : List CopiedFrameSymbol) (before : CopiedFrameTapes) :
    let after := {before with
      live := labels
      side := copiedFrameBit bit::before.side
      output := copiedFrameOuter::copiedFrameBit bit::before.output}
    CopiedFrameRun (h := h) (copiedFrameCfg h (some .side) {before with live := copiedFrameBit bit::labels})
      (copiedFrameCfg h (some (.move .saveLabels)) after) 1 := by
  let b := {before with live := copiedFrameBit bit::labels}
  have head : copiedFrameTapes b 0 = copiedFrameBit bit::labels := rfl
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (TM2.stepAux (copiedFrameProgram h .side) none (copiedFrameTapes b)) = _
  simp only [copiedFrameProgram,TM2.stepAux,head,List.head?_cons,List.tail_cons,id_eq,Option.getD_some,copiedFrameNext]
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some (CopiedFrameLabel.move .saveLabels)) none)
  funext port; fin_cases port <;> rfl

private def copiedFrameMoveAll (h : ℕ) (phase : CopiedFrameMove) (word : List CopiedFrameSymbol) (before after : CopiedFrameTapes)
    (delimiter : (copiedFrameMove h phase).delimiter = none)
    (input : copiedFrameTapes before (copiedFrameMove h phase).source = word)
    (shape : (copiedFrameMove h phase).afterTapes word [] (copiedFrameTapes before) = copiedFrameTapes after) :
    CopiedFrameRun (h := h) (copiedFrameCfg h (some (.move phase)) before)
      (copiedFrameCfg h (copiedFrameMove h phase).after after) (word.length+1) := by
  let part := copiedFrameMove h phase
  have label : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = none := by cases phase <;> rfl
  have entry : copiedFrameProgram h part.again = part.code := by rw [label]; rfl
  have execution := part.runAll (host := copiedFrameProgram h) entry word (copiedFrameTapes before) input delimiter
  rw [label,initial,show part.afterTapes _ _ _ = _ from shape] at execution
  exact execution

private theorem copiedFrameMoved (h : ℕ) (phase : CopiedFrameMove) (fromSlot toSlot : Fin 9)
    (word emitted header : List CopiedFrameSymbol) (before after : CopiedFrameTapes)
    (source : (copiedFrameMove h phase).source = fromSlot) (dest : (copiedFrameMove h phase).destination = toSlot)
    (reverse : word.reverse = emitted) (insert : (copiedFrameMove h phase).insert = header)
    (update : Function.update (Function.update (copiedFrameTapes before) toSlot
      (header++emitted++copiedFrameTapes before toSlot)) fromSlot [] = copiedFrameTapes after) :
    (copiedFrameMove h phase).afterTapes word [] (copiedFrameTapes before) = copiedFrameTapes after := by
  simpa only [StackPrefixMove.afterTapes,source,dest,reverse,insert,List.tail_nil] using update

private def copiedFrameAssemble (h histories vertices width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    let labels := copiedFrameLabels coords
    CopiedFrameRun (h := h) (copiedFrameCfg h (some .side) (copiedFrameParsed histories vertices width coords))
      (copiedFrameCfg h none {output := steinerUnaryForestCopiedAddressFrameAnswer h histories vertices width coords})
      (2*labels.length+vertices+coords.root+histories+coords.tier+width+13) := by
  let labels := copiedFrameLabels coords
  let bit := copiedFrameBit coords.side
  let parsed := copiedFrameParsed histories vertices width coords
  let chosen := {parsed with live := labels,side := [bit],output := [copiedFrameOuter,bit]}
  let held := {chosen with live := [],scratch := labels.reverse}
  let putLabels := {held with scratch := [],output := labels++[copiedFrameOuter,bit]}
  let rankHeader := copiedFrameRankEnd::(copiedFrameTallies h++[copiedFrameRankEnd])
  let putRankHeader := {putLabels with output := rankHeader++putLabels.output}
  let putVertices := {putRankHeader with vertices := [],output := copiedFrameTallies vertices++putRankHeader.output}
  let putMark := {putVertices with output := copiedFrameOuter::putVertices.output}
  let putSide := {putMark with side := [],output := copiedFrameBit false::bit::putMark.output}
  let putRoot := {putSide with root := [],output := copiedFrameBit false::(copiedFrameTallies coords.root++putSide.output)}
  let putHistories := {putRoot with histories := [],output := copiedFrameTallies histories++putRoot.output}
  let putTierMark := {putHistories with output := copiedFrameOuter::putHistories.output}
  let putTier := {putTierMark with tier := [],output := copiedFrameOuter::(copiedFrameTallies coords.tier++putTierMark.output)}
  let putWidth : CopiedFrameTapes := {output := copiedFrameTallies width++putTier.output}
  have choose : CopiedFrameRun (h := h) (copiedFrameCfg h (some .side) parsed)
      (copiedFrameCfg h (some (.move .saveLabels)) chosen) 1 := copiedFrameChoose h coords.side labels parsed
  have save := copiedFrameMoveAll h .saveLabels labels chosen held rfl rfl
    (copiedFrameMoved h .saveLabels 0 6 labels labels.reverse [] chosen held rfl rfl rfl rfl (by
      change Function.update (Function.update (copiedFrameTapes chosen) 6 ([]++labels.reverse++[])) 0 [] = _
      simp only [List.nil_append,List.append_nil]
      funext port; fin_cases port <;> rfl))
  have feed := copiedFrameMoveAll h .emitLabels labels.reverse held putLabels rfl rfl
    (copiedFrameMoved h .emitLabels 6 7 labels.reverse labels [] held putLabels rfl rfl (List.reverse_reverse _) rfl
      (by funext port; fin_cases port <;> rfl))
  have addRankHeader := copiedFrameMoveAll h .markRanks [] putLabels putRankHeader rfl rfl
    (copiedFrameMoved h .markRanks 6 7 [] [] rankHeader putLabels putRankHeader rfl rfl rfl rfl (by
      simp only [List.append_nil]
      funext port; fin_cases port <;> rfl))
  have addVertices := copiedFrameMoveAll h .emitVertices (copiedFrameTallies vertices) putRankHeader putVertices rfl rfl
    (copiedFrameMoved h .emitVertices 2 7 _ _ [] putRankHeader putVertices rfl rfl (copiedFrameTalliesReverse vertices) rfl
      (by funext port; fin_cases port <;> rfl))
  have addMark := copiedFrameMoveAll h .markOffset [] putVertices putMark rfl rfl
    (copiedFrameMoved h .markOffset 6 7 [] [] [copiedFrameOuter] putVertices putMark rfl rfl rfl rfl
      (by funext port; fin_cases port <;> rfl))
  have addSide := copiedFrameMoveAll h .emitSide [bit] putMark putSide rfl rfl
    (copiedFrameMoved h .emitSide 8 7 [bit] [bit] [copiedFrameBit false] putMark putSide rfl rfl rfl rfl
      (by funext port; fin_cases port <;> rfl))
  have addRoot := copiedFrameMoveAll h .emitRoot (copiedFrameTallies coords.root) putSide putRoot rfl rfl
    (copiedFrameMoved h .emitRoot 4 7 _ _ [copiedFrameBit false] putSide putRoot rfl rfl (copiedFrameTalliesReverse coords.root) rfl
      (by funext port; fin_cases port <;> rfl))
  have addHistories := copiedFrameMoveAll h .emitHistories (copiedFrameTallies histories) putRoot putHistories rfl rfl
    (copiedFrameMoved h .emitHistories 1 7 _ _ [] putRoot putHistories rfl rfl (copiedFrameTalliesReverse histories) rfl
      (by funext port; fin_cases port <;> rfl))
  have addTierMark := copiedFrameMoveAll h .markTier [] putHistories putTierMark rfl rfl
    (copiedFrameMoved h .markTier 6 7 [] [] [copiedFrameOuter] putHistories putTierMark rfl rfl rfl rfl
      (by funext port; fin_cases port <;> rfl))
  have addTier := copiedFrameMoveAll h .emitTier (copiedFrameTallies coords.tier) putTierMark putTier rfl rfl
    (copiedFrameMoved h .emitTier 5 7 _ _ [copiedFrameOuter] putTierMark putTier rfl rfl (copiedFrameTalliesReverse coords.tier) rfl
      (by funext port; fin_cases port <;> rfl))
  have addWidth := copiedFrameMoveAll h .emitWidth (copiedFrameTallies width) putTier putWidth rfl rfl
    (copiedFrameMoved h .emitWidth 3 7 _ _ [] putTier putWidth rfl rfl (copiedFrameTalliesReverse width) rfl
      (by funext port; fin_cases port <;> rfl))
  have first := copiedFrameThen (copiedFrameThen (copiedFrameThen (copiedFrameThen (copiedFrameThen choose save) feed)
    addRankHeader) addVertices) addMark
  have last := copiedFrameThen (copiedFrameThen (copiedFrameThen (copiedFrameThen addSide addRoot) addHistories) addTierMark)
    (copiedFrameThen addTier addWidth)
  have execution := copiedFrameThen first last
  have words : putWidth.output = steinerUnaryForestCopiedAddressFrameAnswer h histories vertices width coords := by
    simp only [putWidth,putTier,putTierMark,putHistories,putRoot,putSide,putMark,putVertices,putRankHeader,putLabels,rankHeader,
      bit,labels,steinerUnaryForestCopiedAddressFrameAnswer,copiedFrameAddressShape,copiedFrameRankPart,
      List.append_assoc,List.cons_append,List.nil_append]
  change CopiedFrameRun (h := h) (copiedFrameCfg h (some .side) parsed) (copiedFrameCfg h none {output := putWidth.output}) _ at execution
  rw [words] at execution
  refine ⟨execution.toEvalsTo,execution.steps_le_m.trans ?_⟩
  simp only [labels,List.length_reverse,List.length_nil,List.length_cons,copiedFrameTallies,List.length_replicate]
  omega

private theorem copiedFrameInputSize (histories vertices arcs width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    (encodeSteinerUnaryForestSeedQueryFrame histories vertices arcs width coords).length =
      histories+vertices+arcs+width+coords.trial+coords.root+coords.tier+(copiedFrameLabels coords).length+8 := by
  rw [copiedFrameAsInput_eq]
  simp only [copiedFrameAsInput,copiedFrameTallies,List.length_append,List.length_cons,List.length_replicate]
  omega

/-- The address and tier fields are assembled with a linear number of transitions. -/
noncomputable def steinerUnaryForestCopiedAddressFrameClock : Polynomial ℕ := Polynomial.C 3*Polynomial.X

noncomputable def steinerUnaryForestCopiedAddressFrameMachine_run (h histories vertices arcs width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    let raw := encodeSteinerUnaryForestSeedQueryFrame histories vertices arcs width coords
    let out := steinerUnaryForestCopiedAddressFrameAnswer h histories vertices width coords
    TM2OutputsInTime (steinerUnaryForestCopiedAddressFrameMachine h) raw (some out) (steinerUnaryForestCopiedAddressFrameClock.eval raw.length) := by
  let raw := encodeSteinerUnaryForestSeedQueryFrame histories vertices arcs width coords
  let out := steinerUnaryForestCopiedAddressFrameAnswer h histories vertices width coords
  have all := copiedFrameThen (copiedFrameParse h histories vertices arcs width coords) (copiedFrameAssemble h histories vertices width coords)
  have starts : copiedFrameCfg h (some (.move .saveHistories)) {live := raw} = initList (steinerUnaryForestCopiedAddressFrameMachine h) raw := by
    apply congrArg (TM2.Cfg.mk (some (CopiedFrameLabel.move .saveHistories)) none)
    funext port; fin_cases port <;> rfl
  have ends : copiedFrameCfg h none {output := out} = haltList (steinerUnaryForestCopiedAddressFrameMachine h) out := by
    apply congrArg (TM2.Cfg.mk none none)
    funext port; fin_cases port <;> rfl
  change CopiedFrameRun (h := h) (copiedFrameCfg h (some (.move .saveHistories)) {live := raw}) (copiedFrameCfg h none {output := out}) _ at all
  rw [starts,ends] at all
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestCopiedAddressFrameClock,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,copiedFrameInputSize]
  omega

/-- The graph's native dimension output and original coordinates are the exact accepted packet. -/
noncomputable def steinerUnaryForestCopiedAddressFrameMachine_run_graph (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) :
    let raw := (steinerUnaryGraphSeedHistoryDimensionsAnswer h graph).map steinerForestSeedQueryDimensionWire++
      Sum.inl ()::encodeSteinerForestSeedLegCoordinates coords
    let out := steinerUnaryForestCopiedAddressFrameAnswer h (heightLexBlockCount n h) n ((forestScale graph.toFinset h).log2+1) coords
    TM2OutputsInTime (steinerUnaryForestCopiedAddressFrameMachine h) raw (some out) (steinerUnaryForestCopiedAddressFrameClock.eval raw.length) := by
  dsimp only
  rw [← encodeSteinerUnaryForestSeedQueryFrame_graph]
  exact steinerUnaryForestCopiedAddressFrameMachine_run h _ _ _ _ coords

noncomputable def steinerUnaryForestCopiedAddressFrameMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : ℕ × ℕ × ℕ × ℕ × SteinerForestSeedLegCoordinates =>
        encodeSteinerUnaryForestSeedQueryFrame input.1 input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2)
      id (fun input => steinerUnaryForestCopiedAddressFrameAnswer h input.1 input.2.1 input.2.2.2.1 input.2.2.2.2) where
  tm := steinerUnaryForestCopiedAddressFrameMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestCopiedAddressFrameClock
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using
      steinerUnaryForestCopiedAddressFrameMachine_run h input.1 input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2

/-- Only the fixed height and two extra symbols can increase the length of the packet. -/
theorem steinerUnaryForestCopiedAddressFrameAnswer_length_le (h histories vertices arcs width : ℕ) (coords : SteinerForestSeedLegCoordinates) :
    (steinerUnaryForestCopiedAddressFrameAnswer h histories vertices width coords).length ≤
      (encodeSteinerUnaryForestSeedQueryFrame histories vertices arcs width coords).length+h+2 := by
  rw [copiedFrameInputSize]
  simp only [steinerUnaryForestCopiedAddressFrameAnswer,copiedFrameAddressShape,copiedFrameRankPart,copiedFrameTallies,
    List.length_replicate,List.length_append,List.length_cons,List.length_nil]
  omega

end OnlineReachabilityPreservers
