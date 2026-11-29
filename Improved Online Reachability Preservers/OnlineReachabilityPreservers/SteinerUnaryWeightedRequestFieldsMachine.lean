import OnlineReachabilityPreservers.SteinerUnaryWeightedBootMachine

/-! Derive the exact weighted trace packet from shared controls and one request. -/

namespace OnlineReachabilityPreservers

private abbrev RequestSymbol := SteinerWeightedStoredTraceSymbol

private def traceCapacitySymbol (s : SteinerWeightedCapacityTableSymbol) : RequestSymbol :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr s)))

private def traceGraphSymbol (s : SteinerGraphSeedStartSymbol) : RequestSymbol :=
  traceCapacitySymbol (Sum.inr s)

private def traceGraphWord (s : Option Bool) : RequestSymbol :=
  traceGraphSymbol (steinerGraphSeedWordSymbol s)

private def traceAlignment (s : SteinerAlignmentSymbol) : RequestSymbol :=
  traceGraphSymbol (steinerWeightedCapacityFrameSymbol s)

private def traceFuelTally : RequestSymbol := Sum.inr (Sum.inr (Sum.inl ()))
private def traceLoopBoundary : RequestSymbol := Sum.inr (Sum.inl ())
private def traceStoredBoundary : RequestSymbol := Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
private def traceCapacityBoundary : RequestSymbol := traceCapacitySymbol (Sum.inl ())
private def traceGraphBoundary : RequestSymbol := traceGraphSymbol (Sum.inl ())
private def traceCellBoundary : RequestSymbol := traceAlignment (Sum.inr (false,false))
private def traceStateBoundary : RequestSymbol := traceAlignment (Sum.inr (true,true))
private def traceRequestBoundary : RequestSymbol := Sum.inl ()

private def traceUnary (n : ℕ) : List (Option Bool) := List.replicate n (some true)
private def traceArcs {n : ℕ} (arcs : List (Fin n × Fin n)) : List (Option Bool) :=
  encodeSteinerUnaryArcRows (arcs.map steinerUnaryArcValues)

/-- The fixed graph and controls are shared. Each request supplies its two terminals and free arcs. -/
structure SteinerWeightedRequestFields where
  fuel : List (Option Bool)
  source : List (Option Bool)
  paid : List (Option Bool)
  supply : List (Option Bool)
  target : List (Option Bool)
  vertices : List (Option Bool)
  free : List (Option Bool)
  ceiling : List (Option Bool)

/-- Insert the native boundaries using the same supply word at both positions. -/
def steinerWeightedRequestFrame (fields : SteinerWeightedRequestFields) : List SteinerWeightedStoredTraceSymbol :=
  fields.fuel.map (fun _ => traceFuelTally)++[traceLoopBoundary]++
  fields.source.map traceGraphWord++[traceGraphWord none]++
  fields.paid.map traceGraphWord++[traceGraphBoundary]++
  fields.supply.map traceGraphWord++[traceGraphWord none]++
  fields.target.map traceGraphWord++[traceGraphWord none,traceCapacityBoundary]++
  fields.vertices.map traceGraphWord++[traceGraphWord none,traceCapacityBoundary,traceStoredBoundary]++
  fields.free.map traceGraphWord++[traceCellBoundary]++
  fields.ceiling.map traceGraphWord++[traceCellBoundary,traceGraphBoundary]++
  fields.supply.map traceGraphWord++[traceStateBoundary,traceCapacityBoundary,traceFuelTally,traceLoopBoundary,traceRequestBoundary]

/-- Construct the typed fields used by the raw trace framer. -/
def steinerWeightedRequestFields {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (request : WeightedNetworkRequestRows (Fin n)) : SteinerWeightedRequestFields where
  fuel := traceUnary fuel
  source := traceUnary request.source.val
  paid := traceArcs arcs
  supply := traceUnary supply
  target := traceUnary request.target.val
  vertices := traceUnary n
  free := traceArcs request.free
  ceiling := ceiling.map some

/-- The frame copies only the supply twice and inserts seventeen constant boundary symbols. -/
theorem steinerWeightedRequestFrame_length (fields : SteinerWeightedRequestFields) :
    (steinerWeightedRequestFrame fields).length =
      fields.fuel.length+fields.source.length+fields.paid.length+2*fields.supply.length+fields.target.length+
        fields.vertices.length+fields.free.length+fields.ceiling.length+17 := by
  simp only [steinerWeightedRequestFrame,List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

private def traceGraphUnary (n : ℕ) : List SteinerGraphSeedStartSymbol :=
  List.replicate n (steinerGraphSeedWordSymbol (some true))++[steinerGraphSeedWordSymbol none]

private theorem weightedRequestGraphHeader (n : ℕ) :
    encodeSteinerUnaryResidualGraph (n := n) [] = traceGraphUnary n := by
  change traceGraphUnary n++[] = traceGraphUnary n
  exact List.append_nil _

private theorem weightedRequestCapacityHeader {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ) :
    encodeSteinerUnaryWeightedCapacityTable free ceiling supply [] =
      (traceGraphUnary n).map Sum.inr++[Sum.inl ()] := by
  change (encodeSteinerUnaryResidualGraph (n := n) []).map Sum.inr++[Sum.inl ()] = _
  rw [weightedRequestGraphHeader]

private theorem weightedRequestSeparatorHeader {n : ℕ} (arcs free : List (Fin n × Fin n))
    (ceiling : List Bool) (source target : Fin n) (supply : ℕ) :
    encodeSteinerUnaryWeightedSeparator arcs free ceiling [] source target supply =
      (traceGraphUnary source.val++(encodeSteinerUnaryCutRowStream arcs++Sum.inl ()::
        (traceGraphUnary supply++traceGraphUnary target.val))).map Sum.inr++Sum.inl ()::
        ((traceGraphUnary n).map Sum.inr++[Sum.inl ()]) := by
  rw [← weightedRequestCapacityHeader free ceiling supply]
  rfl

private theorem weightedRequestCapacityContext {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ) :
    encodeSteinerUnaryWeightedCapacityPackets free ceiling supply [] =
      (encodeSteinerUnaryCutRowStream free++steinerWeightedCapacityFrameSymbol (Sum.inr (false,false))::
        (((ceiling.map some).map steinerGraphSeedWordSymbol)++[steinerWeightedCapacityFrameSymbol (Sum.inr (false,false))])++
        Sum.inl ()::(List.replicate supply (steinerGraphSeedWordSymbol (some true))++
          [steinerWeightedCapacityFrameSymbol (Sum.inr (true,true))])).map Sum.inr++[Sum.inl ()] := by
  change (encodeSteinerUnaryWeightedCapacityContext free ceiling supply).map Sum.inr++[Sum.inl ()] = _
  unfold encodeSteinerUnaryWeightedCapacityContext encodeSteinerUnaryWeightedCapacityAttachments
  simp only [encodeSteinerAlignmentWord,List.map_append,List.map_replicate,List.map_singleton,List.map_map,List.append_assoc,Function.comp_def]
  rfl

/-- The field splice is precisely the existing native loop frame with its table left open. -/
theorem steinerWeightedRequestFrame_exact {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (request : WeightedNetworkRequestRows (Fin n)) :
    steinerWeightedRequestFrame (steinerWeightedRequestFields arcs ceiling supply fuel request) =
      (encodeSteinerUnaryWeightedStoredLoop arcs request.free ceiling [] request.source request.target supply fuel).map Sum.inr++
        [Sum.inl ()] := by
  let separator := encodeSteinerUnaryWeightedSeparator arcs request.free ceiling [] request.source request.target supply
  let packets := encodeSteinerUnaryWeightedCapacityPackets request.free ceiling supply []
  let stored : List SteinerWeightedStoredSeparatorSymbol := separator.map Sum.inr++Sum.inl ()::packets.map Sum.inr
  let step : List SteinerWeightedStoredStepSymbol := stored.map Sum.inr++[Sum.inl ()]
  have native :
      encodeSteinerUnaryWeightedStoredLoop arcs request.free ceiling [] request.source request.target supply fuel =
        List.replicate fuel (Sum.inr (Sum.inl ()))++Sum.inl ()::(step.map Sum.inr++[Sum.inl ()]) := rfl
  rw [native]
  dsimp only [step,stored,separator,packets]
  rw [weightedRequestSeparatorHeader,weightedRequestCapacityContext]
  simp only [steinerWeightedRequestFrame,steinerWeightedRequestFields,traceUnary,traceArcs,encodeSteinerUnaryCutRowStream,
    traceGraphUnary,traceGraphWord,traceFuelTally,traceLoopBoundary,traceStoredBoundary,traceCapacityBoundary,
    traceRequestBoundary,traceGraphBoundary,traceCellBoundary,traceStateBoundary,traceAlignment,traceGraphSymbol,traceCapacitySymbol,
    List.map_append,List.map_cons,List.map_nil,List.map_map,List.map_replicate,Function.comp_def,List.cons_append,List.nil_append,
    List.append_assoc]
  rfl

/-- Tag one stable row symbol for the chronological trace host. -/
def steinerWeightedRequestFrameTableSymbol (symbol : SteinerAlignmentSymbol) : SteinerWeightedStoredTraceSymbol :=
  traceAlignment symbol

/-- Tag the stable initial table exactly for the chronological trace host. -/
def steinerWeightedRequestFrameTable (table : List SteinerAlignmentSymbol) : List SteinerWeightedStoredTraceSymbol :=
  table.map steinerWeightedRequestFrameTableSymbol

/-- The chronological trace input is the stable table followed by the assembled request frames. -/
theorem steinerWeightedRequestFrame_trace {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (rows : List (BinaryWeightedPairRow (Fin n))) (requests : List (WeightedNetworkRequestRows (Fin n))) :
    encodeSteinerUnaryWeightedStoredTrace arcs ceiling supply fuel requests rows =
      steinerWeightedRequestFrameTable (encodeSteinerUnaryWeightedStateTable rows)++traceRequestBoundary::
        requests.flatMap (steinerWeightedRequestFrame ∘ steinerWeightedRequestFields arcs ceiling supply fuel) := by
  let packet (request : WeightedNetworkRequestRows (Fin n)) : List RequestSymbol :=
    (encodeSteinerUnaryWeightedStoredLoop arcs request.free ceiling [] request.source request.target supply fuel).map Sum.inr++[Sum.inl ()]
  have same : packet = steinerWeightedRequestFrame ∘ steinerWeightedRequestFields arcs ceiling supply fuel := by
    funext request
    exact (steinerWeightedRequestFrame_exact arcs ceiling supply fuel request).symm
  change ((steinerUnaryWeightedStoredStepTable rows).map Sum.inr).map Sum.inr++Sum.inl ()::requests.flatMap packet = _
  rw [same]
  simp only [steinerUnaryWeightedStoredStepTable,steinerWeightedRequestFrameTable,List.map_map,traceRequestBoundary]
  rfl


open StateTransition Turing Turing.TM2.Stmt

/-- Separate raw fields from the translated trace symbols. -/
abbrev SteinerWeightedRequestAssemblerSymbol := Option (Option Bool) ⊕ SteinerWeightedStoredTraceSymbol
private abbrev FrameSymbol := SteinerWeightedRequestAssemblerSymbol

private inductive FrameField where
  | fuel | source | paid | supply | target | vertices | free | ceiling
  deriving DecidableEq

private instance : Fintype FrameField where
  elems := {.fuel,.source,.paid,.supply,.target,.vertices,.free,.ceiling}
  complete := by intro field; cases field <;> simp

private def frameFieldOrder : List FrameField := [.fuel,.source,.paid,.supply,.target,.vertices,.free,.ceiling]

private def frameValue (fields : SteinerWeightedRequestFields) : FrameField → List (Option Bool)
  | .fuel => fields.fuel
  | .source => fields.source
  | .paid => fields.paid
  | .supply => fields.supply
  | .target => fields.target
  | .vertices => fields.vertices
  | .free => fields.free
  | .ceiling => fields.ceiling

private def frameInputSymbol (raw : Option Bool) : FrameSymbol := Sum.inl (some raw)
private def frameInputBoundary : FrameSymbol := Sum.inl none
/-- Encode one raw field with a boundary distinct from its possible empty symbols. -/
def encodeSteinerUnaryWeightedRequestField (word : List (Option Bool)) : List FrameSymbol :=
  word.map frameInputSymbol++[frameInputBoundary]

/-- Supply each raw field once, including the supply word. -/
def encodeSteinerUnaryWeightedRequestFields (fields : SteinerWeightedRequestFields) : List SteinerWeightedRequestAssemblerSymbol :=
  frameFieldOrder.flatMap (encodeSteinerUnaryWeightedRequestField ∘ frameValue fields)

/-- The native field input has a fixed order suitable for placing the shared fields once per request. -/
theorem encodeSteinerUnaryWeightedRequestFields_components (fields : SteinerWeightedRequestFields) :
    encodeSteinerUnaryWeightedRequestFields fields =
      encodeSteinerUnaryWeightedRequestField fields.fuel++encodeSteinerUnaryWeightedRequestField fields.source++
      encodeSteinerUnaryWeightedRequestField fields.paid++encodeSteinerUnaryWeightedRequestField fields.supply++
      encodeSteinerUnaryWeightedRequestField fields.target++encodeSteinerUnaryWeightedRequestField fields.vertices++
      encodeSteinerUnaryWeightedRequestField fields.free++encodeSteinerUnaryWeightedRequestField fields.ceiling := by
  simp only [encodeSteinerUnaryWeightedRequestFields,frameFieldOrder,List.flatMap_cons,List.flatMap_nil,Function.comp_apply,
    frameValue,List.append_nil,List.append_assoc]

private def frameDataSymbol : FrameField → Option Bool → FrameSymbol
  | .fuel => fun _ => Sum.inr traceFuelTally
  | _ => Sum.inr ∘ traceGraphWord

private def frameDataWord (field : FrameField) (word : List (Option Bool)) : List FrameSymbol :=
  word.map (frameDataSymbol field)

private def frameAfterField : FrameField → List FrameSymbol
  | .fuel => [Sum.inr traceLoopBoundary]
  | .source | .supply => [Sum.inr (traceGraphWord none)]
  | .paid => [Sum.inr traceGraphBoundary]
  | .target => [Sum.inr (traceGraphWord none),Sum.inr traceCapacityBoundary]
  | .vertices => [Sum.inr (traceGraphWord none),Sum.inr traceCapacityBoundary,Sum.inr traceStoredBoundary]
  | .free => [Sum.inr traceCellBoundary]
  | .ceiling => [Sum.inr traceCellBoundary,Sum.inr traceGraphBoundary]

private def frameEndMarkers : List FrameSymbol :=
  [Sum.inr traceStateBoundary,Sum.inr traceCapacityBoundary,Sum.inr traceFuelTally,Sum.inr traceLoopBoundary,
    Sum.inr traceRequestBoundary]

/-- The assembler returns the exact native packet, with the output alphabet tag. -/
def steinerUnaryWeightedRequestFieldsAnswer (fields : SteinerWeightedRequestFields) : List SteinerWeightedRequestAssemblerSymbol :=
  (steinerWeightedRequestFrame fields).map Sum.inr

private theorem frameAnswerShape (fields : SteinerWeightedRequestFields) :
    steinerUnaryWeightedRequestFieldsAnswer fields =
      (frameFieldOrder.flatMap fun field => frameDataWord field (frameValue fields field)++frameAfterField field)++
        frameDataWord .supply fields.supply++frameEndMarkers := by
  simp only [steinerUnaryWeightedRequestFieldsAnswer,steinerWeightedRequestFrame,frameFieldOrder,frameDataWord,frameValue,
    frameAfterField,frameDataSymbol,frameEndMarkers,List.flatMap_cons,List.flatMap_nil,List.map_append,List.map_cons,
    List.map_nil,List.map_map,Function.comp_def,List.append_assoc,List.append_nil]

private inductive FrameMove where
  | restoreSupply | emitSupply | returnResult
  deriving DecidableEq

private instance : Fintype FrameMove where
  elems := {.restoreSupply,.emitSupply,.returnResult}
  complete := by intro part; cases part <;> simp

private inductive FrameLabel where
  | field (field : FrameField)
  | move (part : FrameMove)
  deriving Fintype

private inductive FramePort where
  | input | answer | archive | saved | staged
  deriving DecidableEq

private def frameSlot : FramePort → Fin 5
  | .input => 0
  | .answer => 1
  | .archive => 2
  | .saved => 3
  | .staged => 4

private abbrev FrameRegister := Option FrameSymbol
private abbrev FrameCode := StackMachineTag.Program (Fin 5) FrameSymbol FrameLabel FrameRegister
private def frameGoto (label : FrameLabel) : FrameCode := load (fun _ => none) (goto fun _ => label)
private def frameStop : FrameCode := load (fun _ => none) halt
private def framePop (port : FramePort) (rest : FrameCode) : FrameCode := pop (frameSlot port) (fun _ read => read) rest
private def frameKeep (port : FramePort) (rest : FrameCode) : FrameCode :=
  push (frameSlot port) (fun read => read.getD frameInputBoundary) rest

private def frameStamp (symbols : List FrameSymbol) (rest : FrameCode) : FrameCode :=
  symbols.foldr (fun symbol code => push (frameSlot .archive) (fun _ => symbol) code) rest

private def frameNextField : FrameField → FrameLabel
  | .fuel => .field .source
  | .source => .field .paid
  | .paid => .field .supply
  | .supply => .field .target
  | .target => .field .vertices
  | .vertices => .field .free
  | .free => .field .ceiling
  | .ceiling => .move .restoreSupply

private def frameSource : FrameMove → FramePort
  | .restoreSupply => .saved
  | .emitSupply => .staged
  | .returnResult => .archive

private def frameDestination : FrameMove → FramePort
  | .restoreSupply => .staged
  | .emitSupply => .archive
  | .returnResult => .answer

private def frameAfterMove : FrameMove → Option FrameLabel
  | .restoreSupply => some (.move .emitSupply)
  | .emitSupply => some (.move .returnResult)
  | .returnResult => none

private def frameMoveMarkers : FrameMove → List FrameSymbol
  | .emitSupply => frameEndMarkers
  | _ => []

private def frameHasData : FrameRegister → Bool
  | some (.inl (some _)) => true
  | _ => false

private def frameReadData : FrameRegister → Option Bool
  | some (.inl (some raw)) => raw
  | _ => none

private def frameRecord (field : FrameField) : FrameCode :=
  let value := fun read => frameDataSymbol field (frameReadData read)
  let next := frameGoto (.field field)
  push (frameSlot .archive) value (if field = .supply then push (frameSlot .saved) value next else next)

private def frameProgram : FrameLabel → FrameCode
  | .field field => framePop .input <|
      branch frameHasData (frameRecord field) (frameStamp (frameAfterField field) (frameGoto (frameNextField field)))
  | .move part => framePop (frameSource part) <|
      branch Option.isSome (frameKeep (frameDestination part) (frameGoto (.move part)))
        (frameStamp (frameMoveMarkers part) ((frameAfterMove part).elim frameStop frameGoto))

/-- Frame a request using supplied fields and a second ordered copy of the supply. -/
abbrev steinerUnaryWeightedRequestFieldsMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 1
  Γ _ := FrameSymbol
  Λ := FrameLabel
  main := .field .fuel
  σ := FrameRegister
  initialState := none
  m := frameProgram

@[ext]
private structure FrameTapes where
  input : List FrameSymbol := []
  answer : List FrameSymbol := []
  archive : List FrameSymbol := []
  saved : List FrameSymbol := []
  staged : List FrameSymbol := []

private def frameGet (tapes : FrameTapes) : FramePort → List FrameSymbol
  | .input => tapes.input
  | .answer => tapes.answer
  | .archive => tapes.archive
  | .saved => tapes.saved
  | .staged => tapes.staged

private def framePut (tapes : FrameTapes) (port : FramePort) (word : List FrameSymbol) : FrameTapes :=
  match port with
  | .input => {tapes with input := word}
  | .answer => {tapes with answer := word}
  | .archive => {tapes with archive := word}
  | .saved => {tapes with saved := word}
  | .staged => {tapes with staged := word}

private def frameStacks (tapes : FrameTapes) : Fin 5 → List FrameSymbol :=
  ![tapes.input,tapes.answer,tapes.archive,tapes.saved,tapes.staged]

private def frameCfg (label : Option FrameLabel) (tapes : FrameTapes) : steinerUnaryWeightedRequestFieldsMachine.Cfg :=
  ⟨label,none,frameStacks tapes⟩

private abbrev FrameRun (a b : steinerUnaryWeightedRequestFieldsMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedRequestFieldsMachine.step a (some b) time

private def frameOne {a b : steinerUnaryWeightedRequestFieldsMachine.Cfg}
    (step : steinerUnaryWeightedRequestFieldsMachine.step a = some b) : FrameRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def frameThen {a b c : steinerUnaryWeightedRequestFieldsMachine.Cfg} {x y : ℕ}
    (first : FrameRun a b x) (next : FrameRun b c y) : FrameRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def frameWithin {a b : steinerUnaryWeightedRequestFieldsMachine.Cfg} {x y : ℕ}
    (run : FrameRun a b x) (fits : x ≤ y) : FrameRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem frameRead (tapes : FrameTapes) (port : FramePort) :
    frameStacks tapes (frameSlot port) = frameGet tapes port := by
  cases port <;> rfl

private theorem frameWrite (tapes : FrameTapes) (port : FramePort) (word : List FrameSymbol) :
    Function.update (frameStacks tapes) (frameSlot port) word = frameStacks (framePut tapes port word) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem frameGetPut (tapes : FrameTapes) (port source : FramePort) (word : List FrameSymbol) :
    frameGet (framePut tapes port word) source = if source = port then word else frameGet tapes source := by
  cases port <;> cases source <;> rfl

private theorem framePutPut (tapes : FrameTapes) (port : FramePort) (a b : List FrameSymbol) :
    framePut (framePut tapes port a) port b = framePut tapes port b := by
  cases port <;> rfl

private theorem framePutsCommute (tapes : FrameTapes) (source target : FramePort) (apart : source ≠ target)
    (input output : List FrameSymbol) :
    framePut (framePut tapes source input) target output = framePut (framePut tapes target output) source input := by
  cases source <;> cases target <;> first | rfl | exact (apart rfl).elim

private theorem frameStampAux (marks : List FrameSymbol) (next : FrameCode) (register : FrameRegister) (tapes : FrameTapes) :
    TM2.stepAux (frameStamp marks next) register (frameStacks tapes) =
      TM2.stepAux next register (frameStacks {tapes with archive := marks.reverse++tapes.archive}) := by
  induction marks generalizing tapes with
  | nil => cases tapes; rfl
  | cons mark marks ih =>
    change TM2.stepAux (frameStamp marks next) register (Function.update (frameStacks tapes) (frameSlot .archive)
      (mark::frameStacks tapes (frameSlot .archive))) = _
    rw [frameRead,frameWrite,ih]
    simp only [framePut,frameGet,List.reverse_cons,List.append_assoc,List.singleton_append]

private def frameSave (field : FrameField) (word previous : List FrameSymbol) : List FrameSymbol :=
  if field = .supply then word++previous else previous

private theorem frameFieldOne (field : FrameField) (raw : Option Bool) (tail archive saved : List FrameSymbol) :
    steinerUnaryWeightedRequestFieldsMachine.step (frameCfg (some (.field field))
      {input := frameInputSymbol raw::tail,archive := archive,saved := saved}) =
      some (frameCfg (some (.field field))
        {input := tail,archive := frameDataSymbol field raw::archive,saved := frameSave field [frameDataSymbol field raw] saved}) := by
  change some (TM2.stepAux (frameProgram (.field field)) none
    (frameStacks {input := frameInputSymbol raw::tail,archive := archive,saved := saved})) = _
  simp only [frameProgram,framePop,TM2.stepAux,frameRead,frameWrite,frameGet,framePut,
    List.head?_cons,List.tail_cons,frameInputSymbol,frameHasData,Bool.cond_true]
  cases field <;> simp only [frameRecord,frameSave,frameReadData,TM2.stepAux,frameRead,frameWrite,frameGet,framePut,
    ite_true] <;> rfl

private theorem frameFieldEnd (field : FrameField) (tail archive saved : List FrameSymbol) :
    steinerUnaryWeightedRequestFieldsMachine.step (frameCfg (some (.field field))
      {input := frameInputBoundary::tail,archive := archive,saved := saved}) =
      some (frameCfg (some (frameNextField field))
        {input := tail,archive := (frameAfterField field).reverse++archive,saved := saved}) := by
  change some (TM2.stepAux (frameProgram (.field field)) none
    (frameStacks {input := frameInputBoundary::tail,archive := archive,saved := saved})) = _
  simp only [frameProgram,framePop,TM2.stepAux,frameRead,frameWrite,frameGet,framePut,
    List.head?_cons,List.tail_cons,frameInputBoundary,frameHasData,Bool.cond_false]
  rw [frameStampAux]
  rfl

private def frameReadField (field : FrameField) (word : List (Option Bool)) (tail archive saved : List FrameSymbol) :
    FrameRun (frameCfg (some (.field field)) {input := encodeSteinerUnaryWeightedRequestField word++tail,archive := archive,saved := saved})
      (frameCfg (some (frameNextField field)) {
        input := tail
        archive := (frameDataWord field word++frameAfterField field).reverse++archive
        saved := frameSave field (frameDataWord field word).reverse saved}) (word.length+1) := by
  induction word generalizing archive saved with
  | nil =>
    have unchanged : frameSave field [] saved = saved := by unfold frameSave; split <;> rfl
    simp only [frameDataWord,List.map_nil,List.nil_append,List.reverse_nil,unchanged,List.length_nil,Nat.zero_add]
    exact frameOne (frameFieldEnd field tail archive saved)
  | cons raw word ih =>
    have first := frameOne (frameFieldOne field raw (encodeSteinerUnaryWeightedRequestField word++tail) archive saved)
    have rest := ih (frameDataSymbol field raw::archive) (frameSave field [frameDataSymbol field raw] saved)
    have all := frameThen first rest
    by_cases supply : field = .supply
    · simpa only [encodeSteinerUnaryWeightedRequestField,frameDataWord,List.map_cons,List.cons_append,List.reverse_append,List.reverse_cons,
        List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,Nat.add_left_comm,Nat.add_assoc,frameSave,supply,ite_true] using all
    · simpa only [encodeSteinerUnaryWeightedRequestField,frameDataWord,List.map_cons,List.cons_append,List.reverse_append,List.reverse_cons,
        List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,Nat.add_left_comm,Nat.add_assoc,frameSave,supply,ite_false] using all

private theorem frameMovesApart (part : FrameMove) : frameSource part ≠ frameDestination part := by
  cases part <;> decide +revert

private theorem frameMoveOne (part : FrameMove) (symbol : FrameSymbol) (tail : List FrameSymbol)
    (tapes : FrameTapes) :
    steinerUnaryWeightedRequestFieldsMachine.step (frameCfg (some (.move part)) (framePut tapes (frameSource part) (symbol::tail))) =
      some (frameCfg (some (.move part))
        (framePut (framePut tapes (frameDestination part) (symbol::frameGet tapes (frameDestination part))) (frameSource part) tail)) := by
  change some (TM2.stepAux (frameProgram (.move part)) none
    (frameStacks (framePut tapes (frameSource part) (symbol::tail)))) = _
  simp only [frameProgram,framePop,frameKeep,TM2.stepAux,frameRead,frameWrite,frameGetPut,framePutPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Option.getD_some,Bool.cond_true]
  rw [ite_eq_right (Ne.symm (frameMovesApart part)),framePutsCommute _ _ _ (frameMovesApart part)]
  rfl

private def frameCloseMove (part : FrameMove) (tapes : FrameTapes) : FrameTapes :=
  {tapes with archive := (frameMoveMarkers part).reverse++tapes.archive}

private theorem frameMoveEnd (part : FrameMove) (tapes : FrameTapes) :
    steinerUnaryWeightedRequestFieldsMachine.step (frameCfg (some (.move part)) (framePut tapes (frameSource part) [])) =
      some (frameCfg (frameAfterMove part) (frameCloseMove part (framePut tapes (frameSource part) []))) := by
  change some (TM2.stepAux (frameProgram (.move part)) none (frameStacks (framePut tapes (frameSource part) []))) = _
  simp only [frameProgram,framePop,TM2.stepAux,frameRead,frameWrite,frameGetPut,framePutPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  rw [frameStampAux]
  cases frameAfterMove part <;> rfl

private def frameMove (part : FrameMove) (data : List FrameSymbol) (tapes : FrameTapes) :
    FrameRun (frameCfg (some (.move part)) (framePut tapes (frameSource part) data))
      (frameCfg (frameAfterMove part) (frameCloseMove part (framePut
        (framePut tapes (frameDestination part) (data.reverse++frameGet tapes (frameDestination part))) (frameSource part) [])))
      (data.length+1) := by
  induction data generalizing tapes with
  | nil =>
    have unchanged : framePut tapes (frameDestination part) (frameGet tapes (frameDestination part)) = tapes := by cases part <;> rfl
    rw [List.reverse_nil,List.nil_append,unchanged]
    exact frameOne (frameMoveEnd part tapes)
  | cons symbol data ih =>
    let D := frameDestination part
    have first := frameOne (frameMoveOne part symbol data tapes)
    have rest := ih (framePut tapes D (symbol::frameGet tapes D))
    have all := frameThen first rest
    simpa only [D,frameGetPut,framePutPut,ite_true,List.reverse_cons,List.length_cons,Nat.add_comm,List.append_assoc,
      List.singleton_append] using all

private theorem frameInit (word : List FrameSymbol) :
    initList steinerUnaryWeightedRequestFieldsMachine word = frameCfg (some (.field .fuel)) {input := word} := by
  apply congrArg (fun stk : Fin 5 → List FrameSymbol => (⟨some (.field .fuel),none,stk⟩ :
    steinerUnaryWeightedRequestFieldsMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem frameDone (word : List FrameSymbol) :
    haltList steinerUnaryWeightedRequestFieldsMachine word = frameCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 5 → List FrameSymbol => (⟨none,none,stk⟩ : steinerUnaryWeightedRequestFieldsMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def frameChain : List FrameField → FrameLabel → Prop
  | [], label => label = .move .restoreSupply
  | field::rest, label => label = .field field ∧ frameChain rest (frameNextField field)

private def frameSavedAfter (fields : SteinerWeightedRequestFields) (parts : List FrameField) (saved : List FrameSymbol) :
    List FrameSymbol :=
  parts.foldl (fun backup field => frameSave field (frameDataWord field (frameValue fields field)).reverse backup) saved

private def frameReadParts (fields : SteinerWeightedRequestFields) (parts : List FrameField) (start : FrameLabel)
    (chain : frameChain parts start) (tail archive saved : List FrameSymbol) :
    let input := parts.flatMap (encodeSteinerUnaryWeightedRequestField ∘ frameValue fields)
    let emitted := parts.flatMap (fun field => frameDataWord field (frameValue fields field)++frameAfterField field)
    FrameRun (frameCfg (some start) {input := input++tail,archive := archive,saved := saved})
      (frameCfg (some (.move .restoreSupply))
        {input := tail,archive := emitted.reverse++archive,saved := frameSavedAfter fields parts saved}) input.length := by
  induction parts generalizing start archive saved with
  | nil =>
    change start = .move .restoreSupply at chain
    subst start
    exact ⟨⟨0,rfl⟩,le_rfl⟩
  | cons field parts ih =>
    obtain ⟨rfl,ordered⟩ := chain
    let raw := frameValue fields field
    let rest := parts.flatMap (encodeSteinerUnaryWeightedRequestField ∘ frameValue fields)
    let emitted := frameDataWord field raw++frameAfterField field
    let nextSaved := frameSave field (frameDataWord field raw).reverse saved
    have first := frameReadField field raw (rest++tail) archive saved
    have second := ih (frameNextField field) ordered (emitted.reverse++archive) nextSaved
    simpa only [raw,rest,emitted,nextSaved,frameSavedAfter,List.flatMap_cons,List.append_assoc,List.reverse_append,List.length_append,
      List.foldl_cons,encodeSteinerUnaryWeightedRequestField,List.length_map,List.length_cons,List.length_nil,Function.comp_apply,Nat.add_assoc,Nat.zero_add]
      using frameThen first second

private theorem frameFullChain : frameChain frameFieldOrder (.field .fuel) := by
  simp [frameChain,frameFieldOrder,frameNextField]

private theorem frameSupplyBackup (fields : SteinerWeightedRequestFields) :
    frameSavedAfter fields frameFieldOrder [] = (frameDataWord .supply fields.supply).reverse := by
  simp [frameSavedAfter,frameFieldOrder,frameSave,frameValue]

/-- The compact input counts each of its eight fields once. -/
theorem encodeSteinerUnaryWeightedRequestFields_length (fields : SteinerWeightedRequestFields) :
    (encodeSteinerUnaryWeightedRequestFields fields).length =
      fields.fuel.length+fields.source.length+fields.paid.length+fields.supply.length+fields.target.length+
        fields.vertices.length+fields.free.length+fields.ceiling.length+8 := by
  simp only [encodeSteinerUnaryWeightedRequestFields,frameFieldOrder,encodeSteinerUnaryWeightedRequestField,frameValue,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_map,List.length_cons,List.length_nil,Function.comp_apply]
  omega

/-- The assembled packet adds one supply copy and nine net markers to the input length. -/
theorem steinerUnaryWeightedRequestFieldsAnswer_length (fields : SteinerWeightedRequestFields) :
    (steinerUnaryWeightedRequestFieldsAnswer fields).length =
      (encodeSteinerUnaryWeightedRequestFields fields).length+fields.supply.length+9 := by
  rw [encodeSteinerUnaryWeightedRequestFields_length,steinerUnaryWeightedRequestFieldsAnswer,List.length_map,
    steinerWeightedRequestFrame_length]
  omega

/-- The native assembler returns the exact tagged packet in at most (5X+12) transitions. -/
def steinerUnaryWeightedRequestFieldsMachine_run (fields : SteinerWeightedRequestFields) :
    let input := encodeSteinerUnaryWeightedRequestFields fields
    TM2OutputsInTime steinerUnaryWeightedRequestFieldsMachine input
      (some (steinerUnaryWeightedRequestFieldsAnswer fields)) (5*input.length+12) := by
  let input := encodeSteinerUnaryWeightedRequestFields fields
  let output := steinerUnaryWeightedRequestFieldsAnswer fields
  let supply := frameDataWord .supply fields.supply
  let history := frameFieldOrder.flatMap (fun field => frameDataWord field (frameValue fields field)++frameAfterField field)
  have scan := frameReadParts fields frameFieldOrder (.field .fuel) frameFullChain [] [] []
  change FrameRun (frameCfg (some (.field .fuel)) {input := input++[]})
    (frameCfg (some (.move .restoreSupply)) {archive := history.reverse++[],saved := frameSavedAfter fields frameFieldOrder []})
    input.length at scan
  simp only [List.append_nil,frameSupplyBackup] at scan
  have restore := frameMove .restoreSupply supply.reverse {archive := history.reverse}
  have emit := frameMove .emitSupply supply {archive := history.reverse}
  have finish := frameMove .returnResult output.reverse {}
  simp only [frameSource,frameDestination,frameAfterMove,frameCloseMove,frameMoveMarkers,framePut,frameGet,List.reverse_nil,
    List.nil_append,List.append_nil,List.reverse_reverse,List.length_reverse] at restore emit finish
  have archived : frameEndMarkers.reverse++(supply.reverse++history.reverse) = output.reverse := by
    rw [show output = history++supply++frameEndMarkers from frameAnswerShape fields]
    simp only [List.reverse_append,List.append_assoc]
  rw [archived] at emit
  have all := frameThen (frameThen (frameThen scan restore) emit) finish
  have held : supply.length = fields.supply.length := List.length_map ..
  have fits : fields.supply.length ≤ input.length := by
    rw [show input = encodeSteinerUnaryWeightedRequestFields fields from rfl,encodeSteinerUnaryWeightedRequestFields_length]
    omega
  have size : output.length = input.length+fields.supply.length+9 :=
    steinerUnaryWeightedRequestFieldsAnswer_length fields
  change FrameRun (initList _ _) (haltList _ _) _
  rw [frameInit,frameDone]
  apply frameWithin all
  change input.length+(supply.length+1)+(supply.length+1)+(output.length+1) ≤ 5*input.length+12
  omega

/-- The shared supply is copied in linear time in the supplied raw frame length. -/
noncomputable def steinerUnaryWeightedRequestFieldsMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryWeightedRequestFields id steinerUnaryWeightedRequestFieldsAnswer where
  tm := steinerUnaryWeightedRequestFieldsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 5*Polynomial.X+Polynomial.C 12
  outputsFun fields := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerUnaryWeightedRequestFieldsMachine_run fields

end OnlineReachabilityPreservers
