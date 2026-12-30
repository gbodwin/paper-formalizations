import OnlineReachabilityPreservers.SteinerUnaryBoundedSeparatorMachine
import OnlineReachabilityPreservers.SteinerUnaryThinCapacityCellMachine

/-! Assemble one residual-graph row from the shared thin state and its selected key. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinRowSymbol := SteinerGraphSeedStartSymbol
private def thinRowTally : ThinRowSymbol := steinerGraphSeedWordSymbol (some true)
private def thinRowFalse : ThinRowSymbol := steinerGraphSeedWordSymbol (some false)
private def thinRowEnd : ThinRowSymbol := steinerGraphSeedWordSymbol none
private def thinRowMark : ThinRowSymbol := Sum.inl ()
private abbrev thinRowTallies (n : ℕ) : List ThinRowSymbol := List.replicate n thinRowTally
private def thinRowKey (n : ℕ) : List ThinRowSymbol := thinRowTallies n++[thinRowEnd]

private def thinRowWrite : Option (Option Bool) → ThinRowSymbol
  | none => thinRowMark
  | some bit => steinerGraphSeedWordSymbol bit

private def thinRowRead : ThinRowSymbol → Option (Option (Option Bool))
  | Sum.inl () => some none
  | Sum.inr (Sum.inr (Sum.inr bit)) => some (some bit)
  | _ => none

private theorem thinRowReadWrite (symbol : Option (Option Bool)) : thinRowRead (thinRowWrite symbol) = some symbol := by
  cases symbol <;> rfl

/-- Store the active arc stream, unary base, binary load table, and ceiling once. -/
def encodeSteinerUnaryThinCapacityShared {n : ℕ} (active : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) : List ThinRowSymbol :=
  encodeSteinerUnaryCutRowStream active++thinRowMark::
    (thinRowTallies n++thinRowFalse::((encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol++
      thinRowMark::ceiling.map (steinerGraphSeedWordSymbol ∘ some)))

/-- Precede the shared state with the two unary endpoints of the selected key. -/
def encodeSteinerUnaryThinCapacityRow {n : ℕ} (active : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (arc : Fin n × Fin n) : List ThinRowSymbol :=
  thinRowKey arc.1.val++(thinRowKey arc.2.val++encodeSteinerUnaryThinCapacityShared active cells ceiling)

/-- Emit the exact zero-flow sign and separator, clipped capacity word, and original key. -/
def steinerUnaryThinCapacityRowAnswer {n : ℕ} (active : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (arc : Fin n × Fin n) : List ThinRowSymbol :=
  thinRowFalse::thinRowEnd::((steinerThinCapacityWord active cells ceiling arc).map (steinerGraphSeedWordSymbol ∘ some)++
    thinRowMark::(thinRowKey arc.1.val++thinRowKey arc.2.val))

/-- Each ordered key gets its exact capacity and an empty nonnegative flow. -/
def steinerThinCapacitySignedRows {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) : List (BinaryCapacityFlowRow (Fin n × Fin n)) :=
  steinerZeroFlowRows (keys.map fun arc => (arc,steinerThinCapacityWord active cells ceiling arc))

/-- Consecutive row words are exactly the signed separator's table after its vertex header. -/
theorem steinerUnaryThinCapacityRowAnswer_signed {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) : encodeSteinerUnaryResidualGraph (steinerThinCapacitySignedRows active keys cells ceiling) =
      encodeSteinerUnaryResidualGraph (n := n) []++keys.flatMap (steinerUnaryThinCapacityRowAnswer active cells ceiling) := by
  have header : encodeSteinerUnaryResidualGraph (n := n) [] = thinRowKey n := by
    change thinRowKey n++[] = thinRowKey n
    exact List.append_nil _
  rw [header]
  change thinRowKey n++_ = thinRowKey n++_
  congr 1
  induction keys with
  | nil => rfl
  | cons arc keys ih =>
    change (((encodeSteinerBinaryResidualTest ⟨false,[]⟩ (steinerThinCapacityWord active cells ceiling arc)).map
      steinerGraphSeedWordSymbol++thinRowMark::(thinRowKey arc.1.val++thinRowKey arc.2.val))++_) =
      steinerUnaryThinCapacityRowAnswer active cells ceiling arc++keys.flatMap (steinerUnaryThinCapacityRowAnswer active cells ceiling)
    refine (congrArg (fun tail => (((encodeSteinerBinaryResidualTest ⟨false,[]⟩
      (steinerThinCapacityWord active cells ceiling arc)).map steinerGraphSeedWordSymbol)++
        thinRowMark::(thinRowKey arc.1.val++thinRowKey arc.2.val))++tail) ih).trans ?_
    simp only [encodeSteinerBinaryResidualTest,encodeSteinerBinaryComparison,List.map_nil,List.nil_append,List.map_cons,
      List.map_map,steinerUnaryThinCapacityRowAnswer,List.cons_append,thinRowFalse,thinRowEnd]

/-- The full signed table agrees with the original metered builder before residual augmentation. -/
theorem steinerThinCapacitySignedRows_binary {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (base ceiling : List Bool) (code : Fin n → List Bool) (width : ℕ) (size : binaryWordValue base = n)
    (numeric : ∀ vertex, binaryWordValue (code vertex) = vertex.val) (bounded : ∀ vertex, (code vertex).length ≤ width) :
    (zeroBinaryFlowRowsWithWork
      (binaryThinCapacityRowsWithWork (binaryEncodeArcs code active) base ceiling cells (binaryEncodeArcs code keys)).1).1 =
      binaryEncodeCapacityFlowRows code (steinerThinCapacitySignedRows active keys cells ceiling) := by
  rw [steinerThinCapacityWord_binary active cells base ceiling keys code width size numeric bounded]
  exact steinerZeroFlowRows_binary _ code

private theorem thinRowMappedArc (arcs : List (ℕ × ℕ)) :
    (encodeSteinerUnaryArcRows arcs).map steinerGraphSeedWordSymbol =
      arcs.flatMap (fun arc => thinRowKey arc.1++thinRowKey arc.2) := by
  induction arcs with
  | nil => rfl
  | cons arc arcs ih =>
    rcases arc with ⟨u,v⟩
    rw [encodeSteinerUnaryArcRows_cons,List.flatMap_cons]
    simp only [List.map_append,List.map_cons,List.map_replicate,ih,thinRowKey,thinRowTallies,thinRowTally,thinRowEnd,
      List.append_assoc,List.cons_append,List.nil_append]

/-- The row machine accepts exactly one original unary key followed by the shared state. -/
theorem encodeSteinerUnaryThinCapacityRow_append {n : ℕ} (active : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (arc : Fin n × Fin n) : encodeSteinerUnaryThinCapacityRow active cells ceiling arc =
      encodeSteinerUnaryCutRowStream [arc]++encodeSteinerUnaryThinCapacityShared active cells ceiling := by
  simp only [encodeSteinerUnaryThinCapacityRow,encodeSteinerUnaryCutRowStream,List.map_cons,List.map_nil,thinRowMappedArc,
    List.flatMap_singleton,steinerUnaryArcValues,List.append_assoc]

/-- The signed row fits in the original single-row frame. -/
theorem steinerUnaryThinCapacityRowAnswer_length_le {n : ℕ} (active : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (arc : Fin n × Fin n) :
    (steinerUnaryThinCapacityRowAnswer active cells ceiling arc).length ≤
      (encodeSteinerUnaryThinCapacityRow active cells ceiling arc).length := by
  have capacity := steinerThinCapacityWord_length_le active cells ceiling arc
  simp only [steinerUnaryThinCapacityRowAnswer,encodeSteinerUnaryThinCapacityRow,encodeSteinerUnaryThinCapacityShared,
    List.length_cons,List.length_append,List.length_map,List.length_replicate]
  omega

private theorem thinRowArcQueryShape {n : ℕ} (active : List (Fin n × Fin n)) (arc : Fin n × Fin n) :
    (encodeSteinerUnaryArcQuery (steinerUnaryArcValues arc,active.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol =
      thinRowKey arc.1.val++(thinRowKey arc.2.val++encodeSteinerUnaryCutRowStream active) := by
  rw [encodeSteinerUnaryArcQuery_append,List.map_append,thinRowMappedArc [steinerUnaryArcValues arc]]
  simp only [List.flatMap_singleton,steinerUnaryArcValues,encodeSteinerUnaryCutRowStream,List.append_assoc]

private theorem thinRowLoadShape (cells : List (List Bool)) (base row column : ℕ) :
    (encodeSteinerUnaryLoadAddress cells base row column).map steinerGraphSeedWordSymbol =
      thinRowTallies base++thinRowFalse::(thinRowTallies row++thinRowFalse::thinRowEnd::
        (thinRowKey column++(encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol)) := by
  unfold encodeSteinerUnaryLoadAddress encodeSteinerUnaryFactorProduct encodeSteinerUnaryBitWordLookup
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (((List.replicate base true++[false])++(List.replicate row true++[false])).map some++
    none::(List.replicate column (some true)++none::encodeSteinerUnaryBitCells cells)).map steinerGraphSeedWordSymbol = _
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_replicate,List.append_assoc,
    List.cons_append,List.nil_append,thinRowTallies,thinRowTally,thinRowFalse,thinRowEnd,thinRowKey]

private theorem thinRowChildShape {n : ℕ} (active : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (arc : Fin n × Fin n) :
    (encodeSteinerUnaryThinCapacityCell active cells ceiling arc).map thinRowWrite =
      thinRowKey arc.1.val++(thinRowKey arc.2.val++(encodeSteinerUnaryCutRowStream active++thinRowMark::
        (thinRowTallies n++thinRowFalse::(thinRowTallies arc.1.val++thinRowFalse::thinRowEnd::
          (thinRowKey arc.2.val++((encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol++
            thinRowMark::ceiling.map (steinerGraphSeedWordSymbol ∘ some))))))) := by
  unfold encodeSteinerUnaryThinCapacityCell
  simp only [List.map_append,List.map_cons,List.map_map]
  change (encodeSteinerUnaryArcQuery (steinerUnaryArcValues arc,active.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol++
    thinRowMark::((encodeSteinerUnaryLoadAddress cells n arc.1.val arc.2.val).map steinerGraphSeedWordSymbol++
      thinRowMark::ceiling.map (steinerGraphSeedWordSymbol ∘ some)) = _
  rw [thinRowArcQueryShape,thinRowLoadShape]
  simp only [List.append_assoc,List.cons_append]

private abbrev ThinRowChild := steinerUnaryThinCapacityCellMachine
private instance : Fintype ThinRowChild.Λ := ThinRowChild.ΛFin
private instance : Fintype ThinRowChild.σ := ThinRowChild.σFin

private inductive ThinRowField where
  | first | second | arcs | base | cells
  deriving DecidableEq

private instance : Fintype ThinRowField where
  elems := {.first,.second,.arcs,.base,.cells}
  complete := by intro field; cases field <;> simp

private inductive ThinRowMove where
  | appendFirst | appendSecond | saveCeiling | feedChild | restoreKey | saveCapacity | restoreCapacity
  deriving DecidableEq

private instance : Fintype ThinRowMove where
  elems := {.appendFirst,.appendSecond,.saveCeiling,.feedChild,.restoreKey,.saveCapacity,.restoreCapacity}
  complete := by intro part; cases part <;> simp

private inductive ThinRowLabel where
  | field (field : ThinRowField) | move (part : ThinRowMove) | child (label : ThinRowChild.Λ)
  deriving Fintype

private inductive ThinRowPort where
  | live | frame | key | first | second | answer
  deriving DecidableEq

private def thinRowSlot : ThinRowPort → Fin 17
  | .live => 0
  | .frame => 12
  | .key => 13
  | .first => 14
  | .second => 15
  | .answer => 16

private abbrev ThinRowRegister := Option ThinRowSymbol × ThinRowChild.σ
private abbrev ThinRowCode := StackMachineTag.Program (Fin 17) ThinRowSymbol ThinRowLabel ThinRowRegister

private def thinRowInitial : ThinRowRegister := (none,ThinRowChild.initialState)
private def thinRowNext (label : ThinRowLabel) : ThinRowCode := load (fun _ => thinRowInitial) (goto fun _ => label)
private def thinRowStop : ThinRowCode := load (fun _ => thinRowInitial) halt
private def thinRowPop (port : ThinRowPort) (rest : ThinRowCode) : ThinRowCode :=
  pop (thinRowSlot port) (fun _ word => (word,ThinRowChild.initialState)) rest
private def thinRowKeep (ports : List ThinRowPort) (rest : ThinRowCode) : ThinRowCode :=
  ports.foldr (fun port code => push (thinRowSlot port) (fun r => r.1.getD thinRowMark) code) rest
private def thinRowPush (port : ThinRowPort) (prefixWord : List ThinRowSymbol) (rest : ThinRowCode) : ThinRowCode :=
  prefixWord.reverse.foldr (fun symbol code => push (thinRowSlot port) (fun _ => symbol) code) rest

private def thinRowEndToken : ThinRowField → ThinRowSymbol
  | .first | .second => thinRowEnd
  | .arcs | .cells => thinRowMark
  | .base => thinRowFalse

private def thinRowMorePorts : ThinRowField → List ThinRowPort
  | .first => [.frame,.key,.first]
  | .second => [.frame,.key,.second]
  | .arcs | .base | .cells => [.frame]

private def thinRowEndPorts : ThinRowField → List ThinRowPort
  | .first | .second => [.frame,.key]
  | .arcs | .base | .cells => [.frame]

private def thinRowFieldAfter : ThinRowField → ThinRowLabel
  | .first => .field .second
  | .second => .field .arcs
  | .arcs => .field .base
  | .base => .move .appendFirst
  | .cells => .move .saveCeiling

private def thinRowSource : ThinRowMove → ThinRowPort
  | .appendFirst => .first
  | .appendSecond => .second
  | .saveCeiling | .saveCapacity => .live
  | .feedChild | .restoreCapacity => .frame
  | .restoreKey => .key

private def thinRowDestination : ThinRowMove → ThinRowPort
  | .appendFirst | .appendSecond | .saveCeiling | .saveCapacity => .frame
  | .feedChild => .live
  | .restoreKey | .restoreCapacity => .answer

private def thinRowMovePrefix : ThinRowMove → List ThinRowSymbol
  | .appendFirst => [thinRowEnd,thinRowFalse]
  | .appendSecond => [thinRowEnd]
  | .restoreKey => [thinRowMark]
  | .restoreCapacity => [thinRowFalse,thinRowEnd]
  | .saveCeiling | .feedChild | .saveCapacity => []

private def thinRowChildStart : ThinRowLabel := .child ThinRowChild.main

private def thinRowMoveAfter : ThinRowMove → Option ThinRowLabel
  | .appendFirst => some (.move .appendSecond)
  | .appendSecond => some (.field .cells)
  | .saveCeiling => some (.move .feedChild)
  | .feedChild => some thinRowChildStart
  | .restoreKey => some (.move .saveCapacity)
  | .saveCapacity => some (.move .restoreCapacity)
  | .restoreCapacity => none

private def thinRowChildTag :
    StackMachineTag (Option (Option Bool)) ThinRowSymbol ThinRowChild.Λ ThinRowLabel ThinRowChild.σ ThinRowRegister where
  writeSymbol := thinRowWrite
  readSymbol := thinRowRead
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .child
  read_written_symbol := thinRowReadWrite
  read_written_register _ := rfl

private def thinRowChildSlots : Fin 12 ↪ Fin 17 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 17 → ℕ) same)

private def thinRowChildCode : ThinRowLabel →
    StackMachineTag.Program (Fin 12) ThinRowSymbol ThinRowLabel ThinRowRegister
  | .child label => thinRowChildTag.returningStatement (.move .restoreKey) (ThinRowChild.m label)
  | _ => halt

private def thinRowProgram : ThinRowLabel → ThinRowCode
  | .field field => thinRowPop .live <|
      branch (fun r => decide (r.1 = some (thinRowEndToken field)))
        (thinRowKeep (thinRowEndPorts field) (thinRowNext (thinRowFieldAfter field)))
        (thinRowKeep (thinRowMorePorts field) (thinRowNext (.field field)))
  | .move part => thinRowPop (thinRowSource part) <|
      branch (fun r => r.1.isSome)
        (thinRowKeep [thinRowDestination part] (thinRowNext (.move part)))
        (thinRowPush (thinRowDestination part) (thinRowMovePrefix part) ((thinRowMoveAfter part).elim thinRowStop thinRowNext))
  | .child label => StackIndexEmbedding.statement thinRowChildSlots (thinRowChildCode (.child label))

/-- Construct the exact cell query from a key and the shared tables, then emit its signed row. -/
abbrev steinerUnaryThinCapacityRowMachine : FinTM2 where
  K := Fin 17
  k₀ := 0
  k₁ := 16
  Γ _ := ThinRowSymbol
  Λ := ThinRowLabel
  main := .field .first
  σ := ThinRowRegister
  initialState := thinRowInitial
  m := thinRowProgram

@[ext]
private structure ThinRowWords where
  live : List ThinRowSymbol := []
  frame : List ThinRowSymbol := []
  key : List ThinRowSymbol := []
  first : List ThinRowSymbol := []
  second : List ThinRowSymbol := []
  answer : List ThinRowSymbol := []

private def thinRowGet (words : ThinRowWords) : ThinRowPort → List ThinRowSymbol
  | .live => words.live
  | .frame => words.frame
  | .key => words.key
  | .first => words.first
  | .second => words.second
  | .answer => words.answer

private def thinRowPut (words : ThinRowWords) (port : ThinRowPort) (word : List ThinRowSymbol) : ThinRowWords :=
  match port with
  | .live => {words with live := word}
  | .frame => {words with frame := word}
  | .key => {words with key := word}
  | .first => {words with first := word}
  | .second => {words with second := word}
  | .answer => {words with answer := word}

private def thinRowTapes (words : ThinRowWords) (i : Fin 17) : List ThinRowSymbol :=
  if i = 0 then words.live else if i = 12 then words.frame else if i = 13 then words.key
  else if i = 14 then words.first else if i = 15 then words.second else if i = 16 then words.answer else []

private def thinRowCfg (label : Option ThinRowLabel) (words : ThinRowWords) : steinerUnaryThinCapacityRowMachine.Cfg :=
  ⟨label,thinRowInitial,thinRowTapes words⟩

private abbrev ThinRowRun (a b : steinerUnaryThinCapacityRowMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinCapacityRowMachine.step a (some b) time

private def thinRowOne {a b : steinerUnaryThinCapacityRowMachine.Cfg}
    (step : steinerUnaryThinCapacityRowMachine.step a = some b) : ThinRowRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def thinRowThen {a b c : steinerUnaryThinCapacityRowMachine.Cfg} {x y : ℕ}
    (first : ThinRowRun a b x) (second : ThinRowRun b c y) : ThinRowRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def thinRowWithin {a b : steinerUnaryThinCapacityRowMachine.Cfg} {x y : ℕ}
    (run : ThinRowRun a b x) (fits : x ≤ y) : ThinRowRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem thinRowTapeRead (words : ThinRowWords) (port : ThinRowPort) :
    thinRowTapes words (thinRowSlot port) = thinRowGet words port := by
  cases port <;> rfl

private theorem thinRowTapeWrite (words : ThinRowWords) (port : ThinRowPort) (data : List ThinRowSymbol) :
    Function.update (thinRowTapes words) (thinRowSlot port) data =
      thinRowTapes (thinRowPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem thinRowGetPut (words : ThinRowWords) (port read : ThinRowPort) (data : List ThinRowSymbol) :
    thinRowGet (thinRowPut words port data) read = if read = port then data else thinRowGet words read := by
  cases port <;> cases read <;> rfl

private theorem thinRowPutPut (words : ThinRowWords) (port : ThinRowPort)
    (first second : List ThinRowSymbol) :
    thinRowPut (thinRowPut words port first) port second = thinRowPut words port second := by
  cases port <;> rfl

private theorem thinRowWordsEq {a b : ThinRowWords} (equal : ∀ port, thinRowGet a port = thinRowGet b port) :
    a = b :=
  ThinRowWords.ext (equal .live) (equal .frame) (equal .key) (equal .first) (equal .second) (equal .answer)

private def thinRowPrepend (ports : List ThinRowPort) (data : List ThinRowSymbol)
    (words : ThinRowWords) : ThinRowWords :=
  ports.foldl (fun ws port => thinRowPut ws port (data++thinRowGet ws port)) words

private theorem thinRowPrependRead (ports : List ThinRowPort) (unique : ports.Nodup)
    (data : List ThinRowSymbol) (words : ThinRowWords) (port : ThinRowPort) :
    thinRowGet (thinRowPrepend ports data words) port =
      if port ∈ ports then data++thinRowGet words port else thinRowGet words port := by
  induction ports generalizing words with
  | nil => simp [thinRowPrepend]
  | cons portHead rest ih =>
    let next := thinRowPut words portHead (data++thinRowGet words portHead)
    have separate := List.nodup_cons.mp unique
    change thinRowGet (thinRowPrepend rest data next) port =
      if port ∈ portHead::rest then data++thinRowGet words port else thinRowGet words port
    rw [ih separate.2,thinRowGetPut]
    by_cases same : port = portHead
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem thinRowPrependEmpty (ports : List ThinRowPort) (unique : ports.Nodup) (words : ThinRowWords) :
    thinRowPrepend ports [] words = words := by
  apply thinRowWordsEq
  intro port
  simp only [thinRowPrependRead ports unique,List.nil_append,ite_self]

private theorem thinRowPrependAppend (ports : List ThinRowPort) (unique : ports.Nodup)
    (first second : List ThinRowSymbol) (words : ThinRowWords) :
    thinRowPrepend ports first (thinRowPrepend ports second words) = thinRowPrepend ports (first++second) words := by
  apply thinRowWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [thinRowPrependRead ports unique,present,List.append_assoc]

private theorem thinRowPrependWrite (ports : List ThinRowPort) (unique : ports.Nodup)
    (part : ThinRowPort) (apart : part ∉ ports) (prefixWord data : List ThinRowSymbol) (words : ThinRowWords) :
    thinRowPrepend ports prefixWord (thinRowPut words part data) =
      thinRowPut (thinRowPrepend ports prefixWord words) part data := by
  apply thinRowWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [thinRowPrependRead ports unique,thinRowGetPut,apart]
  · simp [thinRowPrependRead ports unique,thinRowGetPut,same]

private theorem thinRowKeepStepAux (ports : List ThinRowPort) (symbol : ThinRowSymbol)
    (rest : ThinRowCode) (words : ThinRowWords) :
    TM2.stepAux (thinRowKeep ports rest)
        (some symbol,ThinRowChild.initialState)
        (thinRowTapes words) =
      TM2.stepAux rest
        (some symbol,ThinRowChild.initialState)
        (thinRowTapes (thinRowPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (thinRowKeep ports rest) _ (Function.update (thinRowTapes words) (thinRowSlot port)
        (symbol::thinRowTapes words (thinRowSlot port))) = _
    rw [thinRowTapeRead,thinRowTapeWrite]
    exact ih _

private theorem thinRowPutSelf (words : ThinRowWords) (port : ThinRowPort) :
    thinRowPut words port (thinRowGet words port) = words := by
  cases port <;> rfl

private theorem thinRowPushAux (port : ThinRowPort) (symbols : List ThinRowSymbol) (rest : ThinRowCode)
    (register : ThinRowRegister) (words : ThinRowWords) :
    TM2.stepAux (symbols.foldr (fun symbol code => push (thinRowSlot port) (fun _ => symbol) code) rest) register
        (thinRowTapes words) =
      TM2.stepAux rest register (thinRowTapes (thinRowPut words port (symbols.reverse++thinRowGet words port))) := by
  induction symbols generalizing words with
  | nil => simp only [List.foldr_nil,List.reverse_nil,List.nil_append,thinRowPutSelf]
  | cons symbol symbols ih =>
    simp only [List.foldr_cons,TM2.stepAux,thinRowTapeRead,thinRowTapeWrite,ih,thinRowGetPut,ite_true,
      thinRowPutPut,List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem thinRowMoreUnique (field : ThinRowField) : (thinRowMorePorts field).Nodup := by
  cases field <;> decide

private theorem thinRowEndUnique (field : ThinRowField) : (thinRowEndPorts field).Nodup := by
  cases field <;> decide

private theorem thinRowMoreApart (field : ThinRowField) : ThinRowPort.live ∉ thinRowMorePorts field := by
  cases field <;> decide

private theorem thinRowEndApart (field : ThinRowField) : ThinRowPort.live ∉ thinRowEndPorts field := by
  cases field <;> decide

private theorem thinRowReadOne (field : ThinRowField) (symbol : ThinRowSymbol) (remaining : List ThinRowSymbol)
    (words : ThinRowWords) (different : symbol ≠ thinRowEndToken field) :
    steinerUnaryThinCapacityRowMachine.step (thinRowCfg (some (.field field)) {words with live := symbol::remaining}) =
      some (thinRowCfg (some (.field field))
        (thinRowPut (thinRowPrepend (thinRowMorePorts field) [symbol] words) .live remaining)) := by
  change some (TM2.stepAux (thinRowProgram (.field field)) thinRowInitial (thinRowTapes
    (thinRowPut words .live (symbol::remaining)))) = _
  simp only [thinRowProgram,thinRowPop,TM2.stepAux,thinRowTapeRead,thinRowGetPut,ite_true,thinRowTapeWrite,
    thinRowPutPut,List.head?_cons,List.tail_cons,Option.some.injEq,different,decide_false,Bool.cond_false]
  rw [thinRowKeepStepAux,thinRowPrependWrite _ (thinRowMoreUnique field) _ (thinRowMoreApart field)]
  rfl

private theorem thinRowReadLast (field : ThinRowField) (remaining : List ThinRowSymbol) (words : ThinRowWords) :
    steinerUnaryThinCapacityRowMachine.step
      (thinRowCfg (some (.field field)) {words with live := thinRowEndToken field::remaining}) =
      some (thinRowCfg (some (thinRowFieldAfter field))
        (thinRowPut (thinRowPrepend (thinRowEndPorts field) [thinRowEndToken field] words) .live remaining)) := by
  change some (TM2.stepAux (thinRowProgram (.field field)) thinRowInitial (thinRowTapes
    (thinRowPut words .live (thinRowEndToken field::remaining)))) = _
  simp only [thinRowProgram,thinRowPop,TM2.stepAux,thinRowTapeRead,thinRowGetPut,ite_true,thinRowTapeWrite,
    thinRowPutPut,List.head?_cons,List.tail_cons,decide_true,Bool.cond_true]
  rw [thinRowKeepStepAux,thinRowPrependWrite _ (thinRowEndUnique field) _ (thinRowEndApart field)]
  rfl

private def thinRowScan (field : ThinRowField) (data remaining : List ThinRowSymbol) (words : ThinRowWords)
    (noEnd : ∀ s ∈ data, s ≠ thinRowEndToken field) :
    ThinRowRun (thinRowCfg (some (.field field)) {words with live := data++thinRowEndToken field::remaining})
      (thinRowCfg (some (thinRowFieldAfter field)) (thinRowPut
        (thinRowPrepend (thinRowEndPorts field) [thinRowEndToken field]
          (thinRowPrepend (thinRowMorePorts field) data.reverse words)) .live remaining)) (data.length+1) := by
  induction data generalizing words with
  | nil =>
    rw [List.reverse_nil,thinRowPrependEmpty _ (thinRowMoreUnique field)]
    exact thinRowOne (thinRowReadLast field remaining words)
  | cons symbol data ih =>
    have one := thinRowOne (thinRowReadOne field symbol (data++thinRowEndToken field::remaining) words
      (noEnd symbol List.mem_cons_self))
    have tail := ih (thinRowPrepend (thinRowMorePorts field) [symbol] words)
      (fun other present => noEnd other (List.mem_cons_of_mem _ present))
    have all := thinRowThen one tail
    rw [thinRowPrependAppend _ (thinRowMoreUnique field)] at all
    simpa only [List.reverse_cons,List.length_cons,List.cons_append,Nat.add_comm] using all

private theorem thinRowMoveApart (part : ThinRowMove) : thinRowSource part ∉ [thinRowDestination part] := by
  cases part <;> decide

private theorem thinRowMoveOne (part : ThinRowMove) (symbol : ThinRowSymbol) (tail : List ThinRowSymbol)
    (words : ThinRowWords) :
    steinerUnaryThinCapacityRowMachine.step
      (thinRowCfg (some (.move part)) (thinRowPut words (thinRowSource part) (symbol::tail))) =
      some (thinRowCfg (some (.move part))
        (thinRowPut (thinRowPrepend [thinRowDestination part] [symbol] words) (thinRowSource part) tail)) := by
  change some (TM2.stepAux (thinRowProgram (.move part)) thinRowInitial
    (thinRowTapes (thinRowPut words (thinRowSource part) (symbol::tail)))) = _
  simp only [thinRowProgram,thinRowPop,TM2.stepAux,thinRowTapeRead,thinRowGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,thinRowTapeWrite,thinRowPutPut]
  rw [thinRowKeepStepAux,thinRowPrependWrite _ (List.nodup_singleton _) _ (thinRowMoveApart part)]
  rfl

private theorem thinRowMoveLast (part : ThinRowMove) (words : ThinRowWords) :
    steinerUnaryThinCapacityRowMachine.step
      (thinRowCfg (some (.move part)) (thinRowPut words (thinRowSource part) [])) =
      some (thinRowCfg (thinRowMoveAfter part)
        (thinRowPut (thinRowPrepend [thinRowDestination part] (thinRowMovePrefix part) words) (thinRowSource part) [])) := by
  change some (TM2.stepAux (thinRowProgram (.move part)) thinRowInitial
    (thinRowTapes (thinRowPut words (thinRowSource part) []))) = _
  simp only [thinRowProgram,thinRowPop,TM2.stepAux,thinRowTapeRead,thinRowGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,thinRowTapeWrite,thinRowPutPut]
  unfold thinRowPush
  rw [thinRowPushAux,List.reverse_reverse]
  change some (TM2.stepAux _ _ (thinRowTapes (thinRowPrepend [thinRowDestination part]
    (thinRowMovePrefix part) (thinRowPut words (thinRowSource part) [])))) = _
  rw [thinRowPrependWrite _ (List.nodup_singleton _) _ (thinRowMoveApart part)]
  cases thinRowMoveAfter part <;> rfl

private def thinRowMove (part : ThinRowMove) (word : List ThinRowSymbol) (words : ThinRowWords) :
    ThinRowRun (thinRowCfg (some (.move part)) (thinRowPut words (thinRowSource part) word))
      (thinRowCfg (thinRowMoveAfter part) (thinRowPut
        (thinRowPrepend [thinRowDestination part] (thinRowMovePrefix part++word.reverse) words)
        (thinRowSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,List.append_nil]
    exact thinRowOne (thinRowMoveLast part words)
  | cons symbol word ih =>
    have one := thinRowOne (thinRowMoveOne part symbol word words)
    have all := thinRowThen one (ih (thinRowPrepend [thinRowDestination part] [symbol] words))
    rw [thinRowPrependAppend _ (List.nodup_singleton _)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm,List.append_assoc] using all

private theorem thinRowInit (word : List ThinRowSymbol) :
    initList steinerUnaryThinCapacityRowMachine word = thinRowCfg (some (.field .first)) {live := word} := by
  apply congrArg (fun stk : Fin 17 → List ThinRowSymbol =>
    (⟨some (.field .first),thinRowInitial,stk⟩ : steinerUnaryThinCapacityRowMachine.Cfg))
  funext i
  simp [steinerUnaryThinCapacityRowMachine,thinRowTapes]

private theorem thinRowHalt (word : List ThinRowSymbol) :
    haltList steinerUnaryThinCapacityRowMachine word = thinRowCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 17 → List ThinRowSymbol =>
    (⟨none,thinRowInitial,stk⟩ : steinerUnaryThinCapacityRowMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem thinRowNoMark (bits : List (Option Bool)) :
    ∀ s ∈ bits.map steinerGraphSeedWordSymbol, s ≠ thinRowMark := by
  intro s present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private theorem thinRowTallyApart (n : ℕ) (s : ThinRowSymbol) (member : s ∈ thinRowTallies n) :
    s ≠ thinRowEnd ∧ s ≠ thinRowFalse := by
  have exactSymbol : s = thinRowTally := List.eq_of_mem_replicate member
  subst s
  decide

private def thinRowPrepare (u v base : ℕ) (arcs table : List (Option Bool)) (ceiling : List Bool) :
    let A := arcs.map steinerGraphSeedWordSymbol
    let T := table.map steinerGraphSeedWordSymbol
    let C := ceiling.map (steinerGraphSeedWordSymbol ∘ some)
    let F := thinRowTallies u
    let B := thinRowTallies base
    let K := thinRowKey u++thinRowKey v
    let I := thinRowKey u++(thinRowKey v++(A++thinRowMark::(B++thinRowFalse::(T++thinRowMark::C))))
    let P := thinRowKey u++(thinRowKey v++(A++thinRowMark::(B++thinRowFalse::(F++thinRowFalse::thinRowEnd::
      (thinRowKey v++(T++thinRowMark::C))))))
    ThinRowRun (initList steinerUnaryThinCapacityRowMachine I)
      (thinRowCfg (some thinRowChildStart) {live := P,key := K.reverse}) (4*I.length+4) := by
  intro A T C F B K I P
  let S := thinRowTallies v
  let saveFirst := thinRowEnd::F
  let saveKeys := thinRowEnd::(S++saveFirst)
  let saveArcs := thinRowMark::(A.reverse++saveKeys)
  let saveBase := thinRowFalse::(B++saveArcs)
  let withRow := thinRowEnd::thinRowFalse::(F++saveBase)
  let withColumn := thinRowEnd::(S++withRow)
  let saveTable := thinRowMark::(T.reverse++withColumn)
  let saveAll := C.reverse++saveTable
  let afterBase := T++thinRowMark::C
  let beforeBase := B++thinRowFalse::afterBase
  let beforeArcs := A++thinRowMark::beforeBase
  let beforeSecond := S++thinRowEnd::beforeArcs
  have firstPalindrome : F.reverse = F := by simp [F,thinRowTallies]
  have secondPalindrome : S.reverse = S := by simp [S,thinRowTallies]
  have basePalindrome : B.reverse = B := by simp [B,thinRowTallies]
  have readFirst := thinRowScan .first F beforeSecond {} (fun s mem => (thinRowTallyApart u s mem).1)
  have readSecond := thinRowScan .second S beforeArcs {frame := saveFirst,key := saveFirst,first := F}
    (fun s mem => (thinRowTallyApart v s mem).1)
  have readArcs := thinRowScan .arcs A beforeBase {frame := saveKeys,key := saveKeys,first := F,second := S} (thinRowNoMark arcs)
  have readBase := thinRowScan .base B afterBase {frame := saveArcs,key := saveKeys,first := F,second := S}
    (fun s mem => (thinRowTallyApart base s mem).2)
  have appendFirst := thinRowMove .appendFirst F {live := afterBase,frame := saveBase,key := saveKeys,second := S}
  have appendSecond := thinRowMove .appendSecond S {live := afterBase,frame := withRow,key := saveKeys}
  have readTable := thinRowScan .cells T C {frame := withColumn,key := saveKeys} (thinRowNoMark table)
  have readCeiling := thinRowMove .saveCeiling C {frame := saveTable,key := saveKeys}
  have feed := thinRowMove .feedChild saveAll {key := saveKeys}
  simp only [thinRowFieldAfter,thinRowEndToken,thinRowEndPorts,thinRowMorePorts,thinRowPut,thinRowGet,thinRowPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.singleton_append,firstPalindrome,secondPalindrome,basePalindrome]
    at readFirst readSecond readArcs readBase readTable
  simp only [thinRowSource,thinRowDestination,thinRowMoveAfter,thinRowMovePrefix,thinRowPut,thinRowGet,thinRowPrepend,
    List.foldl_cons,List.foldl_nil,List.nil_append,List.append_nil,List.cons_append,firstPalindrome,secondPalindrome]
    at appendFirst appendSecond readCeiling feed
  have all := thinRowThen (thinRowThen (thinRowThen (thinRowThen (thinRowThen (thinRowThen (thinRowThen (thinRowThen
    readFirst readSecond) readArcs) readBase) appendFirst) appendSecond) readTable) readCeiling) feed
  have keyShape : saveKeys = K.reverse := by
    simp only [K,saveKeys,saveFirst,thinRowKey,F,S,thinRowTallies,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.reverse_replicate,List.cons_append,List.nil_append]
  have rawShape : I = F++thinRowEnd::beforeSecond := by
    simp only [I,thinRowKey,beforeSecond,beforeArcs,beforeBase,afterBase,F,S,List.append_assoc,List.cons_append,List.nil_append]
  have preparedShape : saveAll.reverse = P := by
    simp only [saveAll,saveTable,withColumn,withRow,saveBase,saveArcs,saveKeys,saveFirst,P,thinRowKey,F,S,B,thinRowTallies,
      List.reverse_append,List.reverse_cons,List.reverse_reverse,List.reverse_replicate,List.append_assoc,List.cons_append,List.nil_append]
  rw [keyShape,preparedShape] at all
  rw [thinRowInit,rawShape]
  apply thinRowWithin all
  rw [← rawShape]
  have rawSize : I.length = u+v+A.length+base+T.length+C.length+5 := by
    simp only [I,thinRowKey,B,thinRowTallies,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  have savedSize : saveAll.length = 2*u+2*v+A.length+base+T.length+C.length+8 := by
    simp only [saveAll,saveTable,withColumn,withRow,saveBase,saveArcs,saveKeys,saveFirst,F,S,B,thinRowTallies,
      List.length_append,List.length_cons,List.length_reverse,List.length_replicate]
    omega
  simp only [F,S,B,thinRowTallies,List.length_replicate]
  omega

private def thinRowFinish (keys capacity : List ThinRowSymbol) :
    ThinRowRun (thinRowCfg (some (.move .restoreKey)) {live := capacity,key := keys.reverse})
      (haltList steinerUnaryThinCapacityRowMachine (thinRowFalse::thinRowEnd::(capacity++thinRowMark::keys)))
      (keys.length+2*capacity.length+3) := by
  have feedKey := thinRowMove .restoreKey keys.reverse {live := capacity}
  have save := thinRowMove .saveCapacity capacity {answer := thinRowMark::keys}
  have feed := thinRowMove .restoreCapacity capacity.reverse {answer := thinRowMark::keys}
  simp only [thinRowSource,thinRowDestination,thinRowMoveAfter,thinRowMovePrefix,thinRowGet,thinRowPut,thinRowPrepend,
    List.foldl_cons,List.foldl_nil,List.nil_append,List.append_nil,List.cons_append,List.reverse_reverse,List.length_reverse]
    at feedKey save feed
  rw [thinRowHalt]
  apply thinRowWithin (thinRowThen (thinRowThen feedKey save) feed)
  omega

private noncomputable def thinRowMounted (keys : List ThinRowSymbol) (c : ThinRowChild.Cfg) :
    steinerUnaryThinCapacityRowMachine.Cfg :=
  StackIndexEmbedding.configuration thinRowChildSlots (thinRowTapes {key := keys})
    (thinRowChildTag.returningConfiguration (.move .restoreKey) c)

private theorem thinRowMountedBoundary (keys : List ThinRowSymbol) (c : ThinRowChild.Cfg) (label : ThinRowLabel)
    (word : List (Option (Option Bool)))
    (atLabel : (thinRowChildTag.returningConfiguration (.move .restoreKey) c).l = some label)
    (atRegister : c.var = ThinRowChild.initialState) (atTapes : ∀ i, c.stk i = if i = 0 then word else []) :
    thinRowMounted keys c = thinRowCfg (some label) {live := word.map thinRowWrite,key := keys} := by
  have tapes : StackIndexEmbedding.tapesAt thinRowChildSlots (fun i => (c.stk i).map thinRowWrite) (thinRowTapes {key := keys}) =
      thinRowTapes {live := word.map thinRowWrite,key := keys} := by
    funext i
    by_cases used : ∃ j, thinRowChildSlots j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases zero : j = 0
      · subst j; rfl
      · have small : (thinRowChildSlots j).val < 12 := j.isLt
        have nonzero : thinRowChildSlots j ≠ 0 := fun same => zero (thinRowChildSlots.injective same)
        have apart (slot : Fin 17) (greater : 12 ≤ slot.val) : thinRowChildSlots j ≠ slot := by
          intro same
          subst slot
          omega
        simp only [ite_eq_right zero,List.map_nil,thinRowTapes,nonzero,apart 12 (by decide),apart 13 (by decide),
          apart 14 (by decide),apart 15 (by decide),apart 16 (by decide),ite_false]
    · have outside : ∀ j, thinRowChildSlots j ≠ i := fun j eq => used ⟨j,eq⟩
      have nonzero : i ≠ 0 := (outside 0).symm
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
      simp only [thinRowTapes,nonzero,ite_false]
  change (⟨(thinRowChildTag.returningConfiguration (.move .restoreKey) c).l, (none,c.var),
    StackIndexEmbedding.tapesAt thinRowChildSlots (fun i => (c.stk i).map thinRowWrite) (thinRowTapes {key := keys})⟩ :
    steinerUnaryThinCapacityRowMachine.Cfg) = _
  rw [atLabel,atRegister,tapes]
  rfl

private noncomputable def thinRowRunChild (keys : List ThinRowSymbol)
    {input output : List (Option (Option Bool))} {time : ℕ} (run : TM2OutputsInTime ThinRowChild input (some output) time) :
    ThinRowRun (thinRowCfg (some thinRowChildStart) {live := input.map thinRowWrite,key := keys})
      (thinRowCfg (some (.move .restoreKey)) {live := output.map thinRowWrite,key := keys}) time := by
  have move {a b : ThinRowChild.Cfg} (step : ThinRowChild.step a = some b) :
      steinerUnaryThinCapacityRowMachine.step (thinRowMounted keys a) = some (thinRowMounted keys b) := by
    have returned := thinRowChildTag.step_embedded_return (.move .restoreKey) (host := thinRowChildCode) (fun _ => rfl) step
    have embedded := StackIndexEmbedding.step_on thinRowChildSlots (base := thinRowChildCode) (thinRowTapes {key := keys})
      (thinRowChildTag.returningConfiguration (.move .restoreKey) a)
    rw [returned] at embedded
    rcases a with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some label => exact embedded
  have first := thinRowMountedBoundary keys (initList ThinRowChild input) thinRowChildStart input rfl rfl (fun _ => rfl)
  have last := thinRowMountedBoundary keys (haltList ThinRowChild output) (.move .restoreKey) output rfl rfl (fun _ => rfl)
  have trace := iterate_map_some (thinRowMounted keys) move run.steps run.evals_in_steps
  rw [first,last] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

/-- The expanded cell query is at most twice the original row frame's length. -/
theorem steinerUnaryThinCapacityRowQuery_length_le {n : ℕ} (active : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (arc : Fin n × Fin n) :
    (encodeSteinerUnaryThinCapacityCell active cells ceiling arc).length ≤
      2*(encodeSteinerUnaryThinCapacityRow active cells ceiling arc).length := by
  have shape := congrArg List.length (thinRowChildShape active cells ceiling arc)
  simp only [List.length_map,thinRowKey,thinRowTallies,List.length_append,List.length_cons,
    List.length_replicate] at shape
  simp only [encodeSteinerUnaryThinCapacityRow,encodeSteinerUnaryThinCapacityShared,thinRowKey,thinRowTallies,
    List.length_append,List.length_cons,List.length_replicate,List.length_map]
  omega

private theorem thinRowEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- The native row costs one bounded cell query plus linear framing. -/
noncomputable def steinerUnaryThinCapacityRowTime (size : ℕ) : ℕ :=
  steinerUnaryThinCapacityCellMachine_polytime.time.eval (2*size)+6*size+7

/-- The row machine produces one exact signed row with clean auxiliary tapes. -/
noncomputable def steinerUnaryThinCapacityRowMachine_run {n : ℕ} (active : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (arc : Fin n × Fin n) :
    let input := encodeSteinerUnaryThinCapacityRow active cells ceiling arc
    TM2OutputsInTime steinerUnaryThinCapacityRowMachine input (some (steinerUnaryThinCapacityRowAnswer active cells ceiling arc))
      (steinerUnaryThinCapacityRowTime input.length) := by
  let I := encodeSteinerUnaryThinCapacityRow active cells ceiling arc
  let X := I.length
  let P := encodeSteinerUnaryThinCapacityCell active cells ceiling arc
  let K := thinRowKey arc.1.val++thinRowKey arc.2.val
  let W := steinerThinCapacityWord active cells ceiling arc
  let C := W.map (steinerGraphSeedWordSymbol ∘ some)
  let Q := steinerUnaryThinCapacityCellAnswer active cells ceiling arc
  let p := steinerUnaryThinCapacityCellMachine_polytime.time
  let request : Σ n : ℕ, List (Fin n × Fin n) × List (List Bool) × List Bool × (Fin n × Fin n) :=
    ⟨n,active,cells,ceiling,arc⟩
  have child : TM2OutputsInTime ThinRowChild P (some Q) (p.eval P.length) := by
    simpa only [steinerUnaryThinCapacityCellMachine_polytime,Equiv.refl,List.map_id_fun,id_eq,request,p,P,Q] using
      steinerUnaryThinCapacityCellMachine_polytime.outputsFun request
  have prepare : ThinRowRun (initList steinerUnaryThinCapacityRowMachine I)
      (thinRowCfg (some thinRowChildStart) {live := P.map thinRowWrite,key := K.reverse}) (4*X+4) := by
    change ThinRowRun _ (thinRowCfg (some thinRowChildStart)
      {live := (encodeSteinerUnaryThinCapacityCell active cells ceiling arc).map thinRowWrite,key := K.reverse}) _
    rw [thinRowChildShape]
    exact thinRowPrepare arc.1.val arc.2.val n (encodeSteinerUnaryArcRows (active.map steinerUnaryArcValues))
      (encodeSteinerUnaryBitCells cells) ceiling
  have run := thinRowRunChild K.reverse child
  have output : Q.map thinRowWrite = C := by
    change (W.map (some ∘ some)).map thinRowWrite = _
    rw [List.map_map]
    rfl
  rw [output] at run
  change TM2OutputsInTime steinerUnaryThinCapacityRowMachine I (some (steinerUnaryThinCapacityRowAnswer active cells ceiling arc))
    (steinerUnaryThinCapacityRowTime X)
  apply thinRowWithin (thinRowThen (thinRowThen prepare run) (thinRowFinish K C))
  have capSize : C.length ≤ ceiling.length := by
    simpa only [C,W,List.length_map] using steinerThinCapacityWord_length_le active cells ceiling arc
  have keySize : K.length+ceiling.length ≤ X := by
    simp only [X,I,K,encodeSteinerUnaryThinCapacityRow,encodeSteinerUnaryThinCapacityShared,List.length_append,
      List.length_cons,List.length_map]
    omega
  have queryTime := thinRowEvalMono p (steinerUnaryThinCapacityRowQuery_length_le active cells ceiling arc)
  change p.eval P.length ≤ p.eval (2*X) at queryTime
  change 4*X+4+p.eval P.length+(K.length+2*C.length+3) ≤ p.eval (2*X)+6*X+7
  omega

/-- The same signed-row polynomial is uniform in the graph, table and vertex count. -/
noncomputable def steinerUnaryThinCapacityRowMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (List Bool) × List Bool × (Fin n × Fin n) =>
        encodeSteinerUnaryThinCapacityRow input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2)
      id (fun input => steinerUnaryThinCapacityRowAnswer input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2) where
  tm := steinerUnaryThinCapacityRowMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := (steinerUnaryThinCapacityCellMachine_polytime.time.comp (Polynomial.C 2*Polynomial.X))+
    Polynomial.C 6*Polynomial.X+Polynomial.C 7
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_comp,steinerUnaryThinCapacityRowTime] using
      steinerUnaryThinCapacityRowMachine_run input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2

end OnlineReachabilityPreservers
