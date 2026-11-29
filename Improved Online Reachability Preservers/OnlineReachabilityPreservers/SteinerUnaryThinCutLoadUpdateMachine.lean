import OnlineReachabilityPreservers.SteinerUnaryCutRowsMachine
import OnlineReachabilityPreservers.SteinerUnaryLoadIncrementMachine

/-! Apply the original metered load update to every occurrence in a supplied ordered cut. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CutLoadSymbol := SteinerGraphSeedStartSymbol
private def cutLoadTally : CutLoadSymbol := steinerGraphSeedWordSymbol (some true)
private def cutLoadEnd : CutLoadSymbol := steinerGraphSeedWordSymbol none
private def cutLoadFactorEnd : CutLoadSymbol := steinerGraphSeedWordSymbol (some false)
private def cutLoadMark : CutLoadSymbol := Sum.inl ()
private abbrev cutLoadTallies (n : ℕ) : List CutLoadSymbol := List.replicate n cutLoadTally
private def cutLoadKey (n : ℕ) : List CutLoadSymbol := cutLoadTallies n++[cutLoadEnd]
private def cutLoadFactor (n : ℕ) : List CutLoadSymbol := cutLoadTallies n++[cutLoadFactorEnd]

/-- Fold fixed-width increments in the order in which the cut lists its arcs. -/
def steinerThinCutLoadTable {n : ℕ} (base : ℕ) (cells : List (List Bool)) :
    List (Fin n × Fin n) → List (List Bool)
  | [] => cells
  | arc::rest => steinerThinCutLoadTable base
      (steinerIncrementBitLoadCell cells (arc.2.val+base*arc.1.val)) rest

/-- The fold agrees with the metered update, including repeated occurrences. -/
theorem steinerThinCutLoadTable_binary {n : ℕ} (cut : List (Fin n × Fin n)) (cells : List (List Bool))
    (base : List Bool) (code : Fin n → List Bool) (numeric : ∀ v, binaryWordValue (code v) = v.val) :
    (bumpBinaryThinCutWithWork base cells (binaryEncodeArcs code cut)).1 =
      steinerThinCutLoadTable (binaryWordValue base) cells cut := by
  induction cut generalizing cells with
  | nil => rfl
  | cons arc rest ih =>
    change (bumpBinaryThinCutWithWork base (bumpBinaryThinLoadWithWork cells base (code arc.1) (code arc.2)).1
        (binaryEncodeArcs code rest)).1 = _
    rw [steinerIncrementBitLoadCell_binary]
    simp only [numeric,steinerThinCutLoadTable,ih]

/-- Every increment preserves the full delimited table length. -/
theorem steinerThinCutLoadTable_length {n : ℕ} (cut : List (Fin n × Fin n)) (base : ℕ)
    (cells : List (List Bool)) :
    (encodeSteinerUnaryBitCells (steinerThinCutLoadTable base cells cut)).length =
      (encodeSteinerUnaryBitCells cells).length := by
  induction cut generalizing cells with
  | nil => rfl
  | cons arc rest ih =>
    rw [steinerThinCutLoadTable,ih,steinerIncrementBitLoadCell_length]

/-- The unary base factor and cut stream precede the separate load table. -/
def encodeSteinerUnaryThinCutLoadUpdate {n : ℕ} (base : ℕ) (cut : List (Fin n × Fin n))
    (cells : List (List Bool)) : List CutLoadSymbol :=
  cutLoadFactor base++(encodeSteinerUnaryCutRowStream cut++
    cutLoadMark::(encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol)

/-- The exact complete table after processing the supplied ordered cut. -/
def steinerUnaryThinCutLoadUpdateAnswer {n : ℕ} (base : ℕ) (cut : List (Fin n × Fin n))
    (cells : List (List Bool)) : List CutLoadSymbol :=
  (encodeSteinerUnaryBitCells (steinerThinCutLoadTable base cells cut)).map steinerGraphSeedWordSymbol

private theorem cutLoadArcStreamCons {n : ℕ} (arc : Fin n × Fin n) (keys : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (arc::keys) = encodeSteinerUnaryCutRowStream [arc]++encodeSteinerUnaryCutRowStream keys := by
  unfold encodeSteinerUnaryCutRowStream
  change (encodeSteinerUnaryArcRows ([steinerUnaryArcValues arc]++keys.map steinerUnaryArcValues)).map
    steinerGraphSeedWordSymbol = _
  rw [encodeSteinerUnaryArcRows_append,List.map_append]
  rfl

private theorem cutLoadArcStreamOne {n : ℕ} (arc : Fin n × Fin n) : encodeSteinerUnaryCutRowStream [arc] =
    cutLoadKey arc.1.val++cutLoadKey arc.2.val := by
  change (encodeSteinerUnaryArcRows [(arc.1.val,arc.2.val)]).map steinerGraphSeedWordSymbol = _
  rw [encodeSteinerUnaryArcRows_cons]
  simp only [encodeSteinerUnaryArcRows,List.flatMap_nil,List.map_append,List.map_cons,List.map_replicate,
    cutLoadTally,cutLoadTallies,cutLoadEnd,cutLoadKey,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private theorem cutLoadStreamNoMark {n : ℕ} (keys : List (Fin n × Fin n)) :
    ∀ s ∈ encodeSteinerUnaryCutRowStream keys, s ≠ cutLoadMark := by
  intro s member
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp member
  intro same
  cases same

private theorem cutLoadStreamCount {n : ℕ} (keys : List (Fin n × Fin n)) :
    keys.length ≤ (encodeSteinerUnaryCutRowStream keys).length := by
  induction keys with
  | nil => simp
  | cons arc keys ih =>
    rw [cutLoadArcStreamCons,cutLoadArcStreamOne]
    simp only [cutLoadKey,List.length_cons,List.length_append]
    omega

private abbrev CutLoadChild := steinerUnaryLoadIncrementMachine
private instance : Fintype CutLoadChild.Λ := CutLoadChild.ΛFin
private instance : Fintype CutLoadChild.σ := CutLoadChild.σFin

private inductive CutLoadMove where
  | parkCells | restoreCut | feedCells | feedColumn | feedRow | feedBase
  | restoreBase | saveCells | dropBase | finish
  deriving DecidableEq

private instance : Fintype CutLoadMove where
  elems := {.parkCells,.restoreCut,.feedCells,.feedColumn,.feedRow,.feedBase,.restoreBase,.saveCells,.dropBase,.finish}
  complete := by intro part; cases part <;> simp

private inductive CutLoadField where
  | base | cut | row | column
  deriving DecidableEq

private instance : Fintype CutLoadField where
  elems := {.base,.cut,.row,.column}
  complete := by intro field; cases field <;> simp

private inductive CutLoadLabel where
  | field (field : CutLoadField) | move (part : CutLoadMove) | separator
  | child (label : CutLoadChild.Λ)
  deriving Fintype

private inductive CutLoadPort where
  | live | answer | pending | savedCut | base | copy | cells | row | column
  deriving DecidableEq

private def cutLoadSlot : CutLoadPort → Fin 16
  | .live => 0
  | .answer => 3
  | .pending => 9
  | .savedCut => 10
  | .base => 11
  | .copy => 12
  | .cells => 13
  | .row => 14
  | .column => 15

private abbrev CutLoadRegister := Option CutLoadSymbol × CutLoadChild.σ
private abbrev CutLoadCode := StackMachineTag.Program (Fin 16) CutLoadSymbol CutLoadLabel CutLoadRegister

private def cutLoadInitial : CutLoadRegister := (none,CutLoadChild.initialState)
private def cutLoadNext (label : CutLoadLabel) : CutLoadCode := load (fun _ => cutLoadInitial) (goto fun _ => label)
private def cutLoadStop : CutLoadCode := load (fun _ => cutLoadInitial) halt
private def cutLoadPop (port : CutLoadPort) (rest : CutLoadCode) : CutLoadCode :=
  pop (cutLoadSlot port) (fun _ symbol => (symbol,CutLoadChild.initialState)) rest

private def cutLoadKeep (ports : List CutLoadPort) (rest : CutLoadCode) : CutLoadCode :=
  ports.foldr (fun port code => push (cutLoadSlot port) (fun r => r.1.getD cutLoadMark) code) rest

private def cutLoadFieldSource : CutLoadField → CutLoadPort
  | .base | .cut => .live
  | .row | .column => .pending

private def cutLoadFieldMore : CutLoadField → List CutLoadPort
  | .base => [.base]
  | .cut => [.savedCut]
  | .row => [.row]
  | .column => [.column]

private def cutLoadFieldEnd : CutLoadField → List CutLoadPort
  | .cut => []
  | field => cutLoadFieldMore field

private def cutLoadFieldToken : CutLoadField → CutLoadSymbol
  | .base => cutLoadFactorEnd
  | .cut => cutLoadMark
  | .row | .column => cutLoadEnd

private def cutLoadEndSymbol : CutLoadField → CutLoadSymbol
  | .row => cutLoadFactorEnd
  | field => cutLoadFieldToken field

private def cutLoadFieldAfter : CutLoadField → CutLoadLabel
  | .base => .field .cut
  | .cut => .move .parkCells
  | .row => .field .column
  | .column => .move .feedCells

private def cutLoadSource : CutLoadMove → CutLoadPort
  | .parkCells => .live
  | .restoreCut => .savedCut
  | .feedCells | .finish => .cells
  | .feedColumn => .column
  | .feedRow => .row
  | .feedBase | .dropBase => .base
  | .restoreBase => .copy
  | .saveCells => .answer

private def cutLoadDestination : CutLoadMove → List CutLoadPort
  | .parkCells | .saveCells => [.cells]
  | .restoreCut => [.pending]
  | .feedCells | .feedColumn | .feedRow => [.live]
  | .feedBase => [.live,.copy]
  | .restoreBase => [.base]
  | .dropBase => []
  | .finish => [.answer]

private def cutLoadChildStart : CutLoadLabel := .child CutLoadChild.main

private def cutLoadAfter : CutLoadMove → Option CutLoadLabel
  | .parkCells => some (.move .restoreCut)
  | .restoreCut | .saveCells => some (.field .row)
  | .feedCells => some (.move .feedColumn)
  | .feedColumn => some .separator
  | .feedRow => some (.move .feedBase)
  | .feedBase => some (.move .restoreBase)
  | .restoreBase => some cutLoadChildStart
  | .dropBase => some (.move .finish)
  | .finish => none

private def cutLoadDecode : CutLoadSymbol → Option (Option Bool)
  | Sum.inr (Sum.inr (Sum.inr symbol)) => some symbol
  | _ => none

private def cutLoadChildTag :
    StackMachineTag (Option Bool) CutLoadSymbol CutLoadChild.Λ CutLoadLabel CutLoadChild.σ CutLoadRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol := cutLoadDecode
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def cutLoadChildSlots : Fin 9 ↪ Fin 16 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) same)

private def cutLoadChildCode : CutLoadLabel →
    StackMachineTag.Program (Fin 9) CutLoadSymbol CutLoadLabel CutLoadRegister
  | .child label => cutLoadChildTag.returningStatement (.move .saveCells) (CutLoadChild.m label)
  | _ => halt

private def cutLoadProgram : CutLoadLabel → CutLoadCode
  | .field field => cutLoadPop (cutLoadFieldSource field) <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some (cutLoadFieldToken field)))
          (load (fun _ => (some (cutLoadEndSymbol field),CutLoadChild.initialState))
            (cutLoadKeep (cutLoadFieldEnd field) (cutLoadNext (cutLoadFieldAfter field))))
          (cutLoadKeep (cutLoadFieldMore field) (cutLoadNext (.field field))))
        (cutLoadNext (.move .dropBase))
  | .move part => cutLoadPop (cutLoadSource part) <|
      branch (fun r => r.1.isSome)
        (cutLoadKeep (cutLoadDestination part) (cutLoadNext (.move part)))
        ((cutLoadAfter part).elim cutLoadStop cutLoadNext)
  | .separator => push (cutLoadSlot .live) (fun _ => cutLoadEnd) (cutLoadNext (.move .feedRow))
  | .child label => StackIndexEmbedding.statement cutLoadChildSlots (cutLoadChildCode (.child label))

/-- Use one base factor, replacing the table after each row-major update. -/
abbrev steinerUnaryThinCutLoadUpdateMachine : FinTM2 where
  K := Fin 16
  k₀ := 0
  k₁ := 3
  Γ _ := CutLoadSymbol
  Λ := CutLoadLabel
  main := .field .base
  σ := CutLoadRegister
  initialState := cutLoadInitial
  m := cutLoadProgram

@[ext]
private structure CutLoadWords where
  live : List CutLoadSymbol := []
  answer : List CutLoadSymbol := []
  pending : List CutLoadSymbol := []
  savedCut : List CutLoadSymbol := []
  base : List CutLoadSymbol := []
  copy : List CutLoadSymbol := []
  cells : List CutLoadSymbol := []
  row : List CutLoadSymbol := []
  column : List CutLoadSymbol := []

private def cutLoadGet (words : CutLoadWords) : CutLoadPort → List CutLoadSymbol
  | .live => words.live
  | .answer => words.answer
  | .pending => words.pending
  | .savedCut => words.savedCut
  | .base => words.base
  | .copy => words.copy
  | .cells => words.cells
  | .row => words.row
  | .column => words.column

private def cutLoadPut (words : CutLoadWords) (port : CutLoadPort) (word : List CutLoadSymbol) : CutLoadWords :=
  match port with
  | .live => {words with live := word}
  | .answer => {words with answer := word}
  | .pending => {words with pending := word}
  | .savedCut => {words with savedCut := word}
  | .base => {words with base := word}
  | .copy => {words with copy := word}
  | .cells => {words with cells := word}
  | .row => {words with row := word}
  | .column => {words with column := word}

private def cutLoadTapes (words : CutLoadWords) (i : Fin 16) : List CutLoadSymbol :=
  if i = 0 then words.live else if i = 3 then words.answer else if i = 9 then words.pending
  else if i = 10 then words.savedCut else if i = 11 then words.base else if i = 12 then words.copy
  else if i = 13 then words.cells else if i = 14 then words.row else if i = 15 then words.column else []

private def cutLoadCfg (label : Option CutLoadLabel) (words : CutLoadWords) : steinerUnaryThinCutLoadUpdateMachine.Cfg :=
  ⟨label,cutLoadInitial,cutLoadTapes words⟩

private abbrev CutLoadRun (a b : steinerUnaryThinCutLoadUpdateMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinCutLoadUpdateMachine.step a (some b) time

private def cutLoadOne {a b : steinerUnaryThinCutLoadUpdateMachine.Cfg}
    (step : steinerUnaryThinCutLoadUpdateMachine.step a = some b) : CutLoadRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def cutLoadThen {a b c : steinerUnaryThinCutLoadUpdateMachine.Cfg} {x y : ℕ}
    (first : CutLoadRun a b x) (second : CutLoadRun b c y) : CutLoadRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def cutLoadWithin {a b : steinerUnaryThinCutLoadUpdateMachine.Cfg} {x y : ℕ}
    (run : CutLoadRun a b x) (fits : x ≤ y) : CutLoadRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem cutLoadTapeRead (words : CutLoadWords) (port : CutLoadPort) :
    cutLoadTapes words (cutLoadSlot port) = cutLoadGet words port := by
  cases port <;> rfl

private theorem cutLoadTapeWrite (words : CutLoadWords) (port : CutLoadPort) (data : List CutLoadSymbol) :
    Function.update (cutLoadTapes words) (cutLoadSlot port) data =
      cutLoadTapes (cutLoadPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem cutLoadGetPut (words : CutLoadWords) (port read : CutLoadPort) (data : List CutLoadSymbol) :
    cutLoadGet (cutLoadPut words port data) read = if read = port then data else cutLoadGet words read := by
  cases port <;> cases read <;> rfl

private theorem cutLoadPutPut (words : CutLoadWords) (port : CutLoadPort)
    (first second : List CutLoadSymbol) :
    cutLoadPut (cutLoadPut words port first) port second = cutLoadPut words port second := by
  cases port <;> rfl

private theorem cutLoadWordsEq {a b : CutLoadWords} (equal : ∀ port, cutLoadGet a port = cutLoadGet b port) :
    a = b :=
  CutLoadWords.ext
    (equal .live) (equal .answer) (equal .pending) (equal .savedCut) (equal .base) (equal .copy) (equal .cells) (equal .row) (equal .column)

private def cutLoadPrepend (ports : List CutLoadPort) (data : List CutLoadSymbol)
    (words : CutLoadWords) : CutLoadWords :=
  ports.foldl (fun ws port => cutLoadPut ws port (data++cutLoadGet ws port)) words

private theorem cutLoadPrependRead (ports : List CutLoadPort) (unique : ports.Nodup)
    (data : List CutLoadSymbol) (words : CutLoadWords) (port : CutLoadPort) :
    cutLoadGet (cutLoadPrepend ports data words) port =
      if port ∈ ports then data++cutLoadGet words port else cutLoadGet words port := by
  induction ports generalizing words with
  | nil => simp [cutLoadPrepend]
  | cons first rest ih =>
    let next := cutLoadPut words first (data++cutLoadGet words first)
    have separate := List.nodup_cons.mp unique
    change cutLoadGet (cutLoadPrepend rest data next) port =
      if port ∈ first::rest then data++cutLoadGet words port else cutLoadGet words port
    rw [ih separate.2,cutLoadGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem cutLoadPrependEmpty (ports : List CutLoadPort) (unique : ports.Nodup) (words : CutLoadWords) :
    cutLoadPrepend ports [] words = words := by
  apply cutLoadWordsEq
  intro port
  simp only [cutLoadPrependRead ports unique,List.nil_append,ite_self]

private theorem cutLoadPrependAppend (ports : List CutLoadPort) (unique : ports.Nodup)
    (first second : List CutLoadSymbol) (words : CutLoadWords) :
    cutLoadPrepend ports first (cutLoadPrepend ports second words) = cutLoadPrepend ports (first++second) words := by
  apply cutLoadWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [cutLoadPrependRead ports unique,present,List.append_assoc]

private theorem cutLoadPrependWrite (ports : List CutLoadPort) (unique : ports.Nodup)
    (part : CutLoadPort) (apart : part ∉ ports) (prefixWord data : List CutLoadSymbol) (words : CutLoadWords) :
    cutLoadPrepend ports prefixWord (cutLoadPut words part data) =
      cutLoadPut (cutLoadPrepend ports prefixWord words) part data := by
  apply cutLoadWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [cutLoadPrependRead ports unique,cutLoadGetPut,apart]
  · simp [cutLoadPrependRead ports unique,cutLoadGetPut,same]

private theorem cutLoadKeepStepAux (ports : List CutLoadPort) (symbol : CutLoadSymbol)
    (rest : CutLoadCode) (words : CutLoadWords) :
    TM2.stepAux (cutLoadKeep ports rest)
        (some symbol,CutLoadChild.initialState)
        (cutLoadTapes words) =
      TM2.stepAux rest
        (some symbol,CutLoadChild.initialState)
        (cutLoadTapes (cutLoadPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (cutLoadKeep ports rest) _ (Function.update (cutLoadTapes words) (cutLoadSlot port)
        (symbol::cutLoadTapes words (cutLoadSlot port))) = _
    rw [cutLoadTapeRead,cutLoadTapeWrite]
    exact ih _

private theorem cutLoadMoveUnique (part : CutLoadMove) : (cutLoadDestination part).Nodup := by
  cases part <;> decide +revert

private theorem cutLoadMoveApart (part : CutLoadMove) : cutLoadSource part ∉ cutLoadDestination part := by
  cases part <;> decide +revert

private theorem cutLoadMoveOne (part : CutLoadMove) (symbol : CutLoadSymbol) (tail : List CutLoadSymbol)
    (words : CutLoadWords) :
    steinerUnaryThinCutLoadUpdateMachine.step
      (cutLoadCfg (some (.move part)) (cutLoadPut words (cutLoadSource part) (symbol::tail))) =
      some (cutLoadCfg (some (.move part))
        (cutLoadPut (cutLoadPrepend (cutLoadDestination part) [symbol] words) (cutLoadSource part) tail)) := by
  change some (TM2.stepAux (cutLoadProgram (.move part)) cutLoadInitial
    (cutLoadTapes (cutLoadPut words (cutLoadSource part) (symbol::tail)))) = _
  simp only [cutLoadProgram,cutLoadPop,TM2.stepAux,cutLoadTapeRead,cutLoadGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,cutLoadTapeWrite,cutLoadPutPut]
  rw [cutLoadKeepStepAux,cutLoadPrependWrite _ (cutLoadMoveUnique part) _ (cutLoadMoveApart part)]
  rfl

private theorem cutLoadMoveLast (part : CutLoadMove) (words : CutLoadWords) :
    steinerUnaryThinCutLoadUpdateMachine.step
      (cutLoadCfg (some (.move part)) (cutLoadPut words (cutLoadSource part) [])) =
      some (cutLoadCfg (cutLoadAfter part) (cutLoadPut words (cutLoadSource part) [])) := by
  change some (TM2.stepAux (cutLoadProgram (.move part)) cutLoadInitial
    (cutLoadTapes (cutLoadPut words (cutLoadSource part) []))) = _
  simp only [cutLoadProgram,cutLoadPop,TM2.stepAux,cutLoadTapeRead,cutLoadGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,cutLoadTapeWrite,cutLoadPutPut]
  cases cutLoadAfter part <;> rfl

private def cutLoadMove (part : CutLoadMove) (word : List CutLoadSymbol) (words : CutLoadWords) :
    CutLoadRun (cutLoadCfg (some (.move part)) (cutLoadPut words (cutLoadSource part) word))
      (cutLoadCfg (cutLoadAfter part) (cutLoadPut
        (cutLoadPrepend (cutLoadDestination part) word.reverse words) (cutLoadSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,cutLoadPrependEmpty _ (cutLoadMoveUnique part)]
    exact cutLoadOne (cutLoadMoveLast part words)
  | cons symbol word ih =>
    have first := cutLoadOne (cutLoadMoveOne part symbol word words)
    have all := cutLoadThen first (ih (cutLoadPrepend (cutLoadDestination part) [symbol] words))
    rw [cutLoadPrependAppend _ (cutLoadMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem cutLoadMoreUnique (field : CutLoadField) : (cutLoadFieldMore field).Nodup := by
  cases field <;> decide

private theorem cutLoadEndUnique (field : CutLoadField) : (cutLoadFieldEnd field).Nodup := by
  cases field <;> decide

private theorem cutLoadMoreApart (field : CutLoadField) : cutLoadFieldSource field ∉ cutLoadFieldMore field := by
  cases field <;> decide

private theorem cutLoadEndApart (field : CutLoadField) : cutLoadFieldSource field ∉ cutLoadFieldEnd field := by
  cases field <;> decide

private theorem cutLoadReadOne (field : CutLoadField) (symbol : CutLoadSymbol) (remaining : List CutLoadSymbol)
    (words : CutLoadWords) (different : symbol ≠ cutLoadFieldToken field) :
    steinerUnaryThinCutLoadUpdateMachine.step
      (cutLoadCfg (some (.field field)) (cutLoadPut words (cutLoadFieldSource field) (symbol::remaining))) =
      some (cutLoadCfg (some (.field field))
        (cutLoadPut (cutLoadPrepend (cutLoadFieldMore field) [symbol] words) (cutLoadFieldSource field) remaining)) := by
  change some (TM2.stepAux (cutLoadProgram (.field field)) cutLoadInitial (cutLoadTapes
    (cutLoadPut words (cutLoadFieldSource field) (symbol::remaining)))) = _
  simp only [cutLoadProgram,cutLoadPop,TM2.stepAux,cutLoadTapeRead,cutLoadGetPut,ite_true,cutLoadTapeWrite,
    cutLoadPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
    Option.some.injEq,different,decide_false,Bool.cond_false]
  rw [cutLoadKeepStepAux,cutLoadPrependWrite _ (cutLoadMoreUnique field) _ (cutLoadMoreApart field)]
  rfl

private theorem cutLoadReadLast (field : CutLoadField) (remaining : List CutLoadSymbol) (words : CutLoadWords) :
    steinerUnaryThinCutLoadUpdateMachine.step (cutLoadCfg (some (.field field))
      (cutLoadPut words (cutLoadFieldSource field) (cutLoadFieldToken field::remaining))) =
      some (cutLoadCfg (some (cutLoadFieldAfter field))
        (cutLoadPut (cutLoadPrepend (cutLoadFieldEnd field) [cutLoadEndSymbol field] words)
          (cutLoadFieldSource field) remaining)) := by
  change some (TM2.stepAux (cutLoadProgram (.field field)) cutLoadInitial (cutLoadTapes
    (cutLoadPut words (cutLoadFieldSource field) (cutLoadFieldToken field::remaining)))) = _
  simp only [cutLoadProgram,cutLoadPop,TM2.stepAux,cutLoadTapeRead,cutLoadGetPut,ite_true,cutLoadTapeWrite,
    cutLoadPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,decide_true,Bool.cond_true]
  rw [cutLoadKeepStepAux,cutLoadPrependWrite _ (cutLoadEndUnique field) _ (cutLoadEndApart field)]
  rfl

private def cutLoadScan (field : CutLoadField) (data remaining : List CutLoadSymbol) (words : CutLoadWords)
    (noEnd : ∀ s ∈ data, s ≠ cutLoadFieldToken field) :
    CutLoadRun (cutLoadCfg (some (.field field))
        (cutLoadPut words (cutLoadFieldSource field) (data++cutLoadFieldToken field::remaining)))
      (cutLoadCfg (some (cutLoadFieldAfter field)) (cutLoadPut
        (cutLoadPrepend (cutLoadFieldEnd field) [cutLoadEndSymbol field]
          (cutLoadPrepend (cutLoadFieldMore field) data.reverse words)) (cutLoadFieldSource field) remaining))
      (data.length+1) := by
  induction data generalizing words with
  | nil =>
    rw [List.reverse_nil,cutLoadPrependEmpty _ (cutLoadMoreUnique field)]
    exact cutLoadOne (cutLoadReadLast field remaining words)
  | cons symbol data ih =>
    have one := cutLoadOne (cutLoadReadOne field symbol (data++cutLoadFieldToken field::remaining) words
      (noEnd symbol List.mem_cons_self))
    have tail := ih (cutLoadPrepend (cutLoadFieldMore field) [symbol] words)
      (fun other present => noEnd other (List.mem_cons_of_mem _ present))
    have all := cutLoadThen one tail
    rw [cutLoadPrependAppend _ (cutLoadMoreUnique field)] at all
    simpa only [List.reverse_cons,List.length_cons,List.cons_append,Nat.add_comm] using all

private theorem cutLoadInit (word : List CutLoadSymbol) :
    initList steinerUnaryThinCutLoadUpdateMachine word = cutLoadCfg (some (.field .base)) {live := word} := by
  apply congrArg (fun stk : Fin 16 → List CutLoadSymbol =>
    (⟨some (.field .base),cutLoadInitial,stk⟩ : steinerUnaryThinCutLoadUpdateMachine.Cfg))
  funext i
  simp [steinerUnaryThinCutLoadUpdateMachine,cutLoadTapes]

private theorem cutLoadHalt (word : List CutLoadSymbol) :
    haltList steinerUnaryThinCutLoadUpdateMachine word = cutLoadCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 16 → List CutLoadSymbol =>
    (⟨none,cutLoadInitial,stk⟩ : steinerUnaryThinCutLoadUpdateMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem cutLoadTallyDistinct (n : ℕ) (symbol : CutLoadSymbol) (member : symbol ∈ cutLoadTallies n) :
    symbol ≠ cutLoadEnd ∧ symbol ≠ cutLoadFactorEnd := by
  obtain rfl : symbol = cutLoadTally := List.eq_of_mem_replicate member
  decide

private def cutLoadReady (cut base table : List CutLoadSymbol) : steinerUnaryThinCutLoadUpdateMachine.Cfg :=
  cutLoadCfg (some (.field .row)) {pending := cut,base := base.reverse,cells := table.reverse}

private def cutLoadPrepare (base : ℕ) (cut table : List CutLoadSymbol)
    (noMark : ∀ s ∈ cut, s ≠ cutLoadMark) :
    let input := cutLoadFactor base++(cut++cutLoadMark::table)
    CutLoadRun (initList steinerUnaryThinCutLoadUpdateMachine input)
      (cutLoadReady cut (cutLoadFactor base) table) (2*input.length+2) := by
  intro input
  let reversed := (cutLoadFactor base).reverse
  have reverseShape : reversed = cutLoadFactorEnd::(cutLoadTallies base).reverse := by
    simp only [reversed,cutLoadFactor,List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append]
  have readBase := cutLoadScan .base (cutLoadTallies base) (cut++cutLoadMark::table) {}
    (fun s h => (cutLoadTallyDistinct base s h).2)
  have readCut := cutLoadScan .cut cut table {base := reversed} noMark
  have park := cutLoadMove .parkCells table {base := reversed,savedCut := cut.reverse}
  have restore := cutLoadMove .restoreCut cut.reverse {base := reversed,cells := table.reverse}
  simp only [cutLoadFieldSource,cutLoadFieldToken,cutLoadFieldEnd,cutLoadEndSymbol,cutLoadFieldMore,cutLoadFieldAfter,
    cutLoadPut,cutLoadGet,cutLoadPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,List.singleton_append]
    at readBase readCut
  simp only [cutLoadSource,cutLoadDestination,cutLoadAfter,cutLoadPut,cutLoadGet,cutLoadPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at park restore
  rw [← reverseShape] at readBase
  have frame : input = cutLoadTallies base++cutLoadFactorEnd::(cut++cutLoadMark::table) := by
    simp only [input,cutLoadFactor,List.append_assoc,List.singleton_append]
  rw [cutLoadInit,frame]
  apply cutLoadWithin (cutLoadThen (cutLoadThen (cutLoadThen readBase readCut) park) restore)
  simp only [List.length_append,List.length_cons]
  omega

private def cutLoadTakeKey (row column : ℕ) (remaining base table : List CutLoadSymbol) :
    CutLoadRun (cutLoadReady (cutLoadKey row++(cutLoadKey column++remaining)) base table)
      (cutLoadCfg (some (.move .feedCells))
        { pending := remaining, base := base.reverse, cells := table.reverse
          row := (cutLoadFactor row).reverse, column := (cutLoadKey column).reverse })
      ((cutLoadKey row).length+(cutLoadKey column).length) := by
  let R := cutLoadTallies row
  let C := cutLoadTallies column
  let held : CutLoadWords := {base := base.reverse,cells := table.reverse}
  have rowRead := cutLoadScan .row R (C++cutLoadEnd::remaining) held (fun s h => (cutLoadTallyDistinct row s h).1)
  have colRead := cutLoadScan .column C remaining {held with row := cutLoadFactorEnd::R.reverse}
    (fun s h => (cutLoadTallyDistinct column s h).1)
  simp only [cutLoadFieldSource,cutLoadFieldToken,cutLoadFieldEnd,cutLoadEndSymbol,cutLoadFieldMore,cutLoadFieldAfter,
    cutLoadPut,cutLoadGet,cutLoadPrepend,List.foldl_cons,List.foldl_nil,held,List.append_nil,List.singleton_append] at rowRead colRead
  simpa only [cutLoadReady,held,R,C,cutLoadKey,cutLoadFactor,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.append_assoc,List.cons_append,List.singleton_append,List.nil_append,List.length_append,List.length_cons,List.length_nil]
    using cutLoadThen rowRead colRead

private theorem cutLoadSeparatorStep (words : CutLoadWords) :
    steinerUnaryThinCutLoadUpdateMachine.step (cutLoadCfg (some .separator) words) =
      some (cutLoadCfg (some (.move .feedRow)) {words with live := cutLoadEnd::words.live}) := by
  change some (⟨some (.move .feedRow),cutLoadInitial,Function.update
    (cutLoadTapes words) (cutLoadSlot .live) (cutLoadEnd::words.live)⟩ :
      steinerUnaryThinCutLoadUpdateMachine.Cfg) = _
  rw [cutLoadTapeWrite]
  rfl

private def cutLoadFeed (pending base row column table : List CutLoadSymbol) :
    CutLoadRun (cutLoadCfg (some (.move .feedCells))
        { pending := pending, base := base.reverse, cells := table.reverse
          row := row.reverse, column := column.reverse })
      (cutLoadCfg (some cutLoadChildStart)
        {pending := pending,base := base.reverse,live := base++(row++cutLoadEnd::(column++table))})
      (table.length+column.length+row.length+2*base.length+6) := by
  let held : CutLoadWords := {pending := pending,base := base.reverse}
  let tail := column++table
  let rest := row++cutLoadEnd::tail
  have feedTable := cutLoadMove .feedCells table.reverse {held with row := row.reverse,column := column.reverse}
  have feedColumn := cutLoadMove .feedColumn column.reverse {held with row := row.reverse,live := table}
  have divider := cutLoadOne (cutLoadSeparatorStep {held with row := row.reverse,live := tail})
  have feedRow := cutLoadMove .feedRow row.reverse {held with live := cutLoadEnd::tail}
  have feedBase := cutLoadMove .feedBase base.reverse {pending := pending,live := rest}
  have restore := cutLoadMove .restoreBase base {pending := pending,live := base++rest}
  dsimp only [held] at feedTable feedColumn divider feedRow
  simp only [cutLoadSource,cutLoadDestination,cutLoadAfter,cutLoadPut,cutLoadGet,cutLoadPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse]
    at feedTable feedColumn feedRow feedBase restore
  apply cutLoadWithin (cutLoadThen (cutLoadThen (cutLoadThen (cutLoadThen
    (cutLoadThen feedTable feedColumn) divider) feedRow) feedBase) restore)
  omega

private def cutLoadSave (pending base table : List CutLoadSymbol) :
    CutLoadRun (cutLoadCfg (some (.move .saveCells)) {pending := pending,base := base.reverse,answer := table})
      (cutLoadReady pending base table) (table.length+1) := by
  have save := cutLoadMove .saveCells table {pending := pending,base := base.reverse}
  simpa only [cutLoadSource,cutLoadDestination,cutLoadAfter,cutLoadPut,cutLoadGet,cutLoadPrepend,
    cutLoadReady,List.foldl_cons,List.foldl_nil,List.append_nil] using save

private def cutLoadFinish (base table : List CutLoadSymbol) :
    CutLoadRun (cutLoadReady [] base table) (haltList steinerUnaryThinCutLoadUpdateMachine table)
      (base.length+table.length+3) := by
  let held : CutLoadWords := {base := base.reverse,cells := table.reverse}
  have empty : CutLoadRun (cutLoadReady [] base table) (cutLoadCfg (some (.move .dropBase)) held) 1 := by
    apply cutLoadOne
    change some (⟨some (.move .dropBase),cutLoadInitial,Function.update
      (cutLoadTapes held) (cutLoadSlot .pending) []⟩ : steinerUnaryThinCutLoadUpdateMachine.Cfg) = _
    rw [cutLoadTapeWrite]
    rfl
  have drop := cutLoadMove .dropBase base.reverse {cells := table.reverse}
  have finish := cutLoadMove .finish table.reverse {}
  simp only [cutLoadSource,cutLoadDestination,cutLoadAfter,cutLoadPut,cutLoadGet,cutLoadPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at drop finish
  rw [cutLoadHalt]
  apply cutLoadWithin (cutLoadThen (cutLoadThen empty drop) finish)
  omega

private def cutLoadHeld (pending base : List CutLoadSymbol) : CutLoadWords :=
  {pending := pending,base := base.reverse}

private noncomputable def cutLoadMounted (held : CutLoadWords) (c : CutLoadChild.Cfg) :
    steinerUnaryThinCutLoadUpdateMachine.Cfg :=
  StackIndexEmbedding.configuration cutLoadChildSlots (cutLoadTapes held)
    (cutLoadChildTag.returningConfiguration (.move .saveCells) c)

private theorem cutLoadHeldBelow (pending base : List CutLoadSymbol) (i : Fin 16) (below : i.val < 9) :
    cutLoadTapes (cutLoadHeld pending base) i = [] := by
  have apart (j : Fin 16) (above : 9 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [cutLoadHeld,cutLoadTapes,apart 9 (by decide),apart 11 (by decide)]

private theorem cutLoadBoundary (pending base : List CutLoadSymbol) (port : Fin 9)
    (hostPort : CutLoadPort) (portEq : cutLoadChildSlots port = cutLoadSlot hostPort)
    (word : List (Option Bool)) (label : CutLoadLabel) (c : CutLoadChild.Cfg)
    (atLabel : (cutLoadChildTag.returningConfiguration (.move .saveCells) c).l = some label)
    (atRegister : c.var = CutLoadChild.initialState) (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    cutLoadMounted (cutLoadHeld pending base) c =
      cutLoadCfg (some label) (cutLoadPut (cutLoadHeld pending base) hostPort (word.map steinerGraphSeedWordSymbol)) := by
  let held := cutLoadHeld pending base
  have tapes : StackIndexEmbedding.tapesAt cutLoadChildSlots (fun i => (c.stk i).map steinerGraphSeedWordSymbol)
      (cutLoadTapes held) = Function.update (cutLoadTapes held) (cutLoadChildSlots port) (word.map steinerGraphSeedWordSymbol) := by
    funext i
    by_cases used : ∃ j, cutLoadChildSlots j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · have below : (cutLoadChildSlots j).val < 9 := j.isLt
        rw [ite_eq_right same,Function.update_of_ne (cutLoadChildSlots.injective.ne same),
          cutLoadHeldBelow pending base _ below]
        rfl
    · have outside : ∀ j, cutLoadChildSlots j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨(cutLoadChildTag.returningConfiguration (.move .saveCells) c).l,(none,c.var),
    StackIndexEmbedding.tapesAt cutLoadChildSlots (fun i => (c.stk i).map steinerGraphSeedWordSymbol) (cutLoadTapes held)⟩ :
    steinerUnaryThinCutLoadUpdateMachine.Cfg) = _
  rw [atLabel,atRegister,tapes,portEq,cutLoadTapeWrite]
  rfl

private noncomputable def cutLoadRunChild (pending base : List CutLoadSymbol)
    {input output : List (Option Bool)} {time : ℕ}
    (run : TM2OutputsInTime CutLoadChild input (some output) time) :
    CutLoadRun (cutLoadCfg (some cutLoadChildStart)
        {live := input.map steinerGraphSeedWordSymbol,pending := pending,base := base.reverse})
      (cutLoadCfg (some (.move .saveCells))
        {answer := output.map steinerGraphSeedWordSymbol,pending := pending,base := base.reverse}) time := by
  let held := cutLoadHeld pending base
  have move {a b : CutLoadChild.Cfg} (step : CutLoadChild.step a = some b) :
      steinerUnaryThinCutLoadUpdateMachine.step (cutLoadMounted held a) = some (cutLoadMounted held b) := by
    have returned := cutLoadChildTag.step_embedded_return (.move .saveCells) (host := cutLoadChildCode)
      (fun _ => rfl) step
    have lifted := StackIndexEmbedding.step_on cutLoadChildSlots (base := cutLoadChildCode) (cutLoadTapes held)
      (cutLoadChildTag.returningConfiguration (.move .saveCells) a)
    rw [returned] at lifted
    rcases a with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some label => exact lifted
  have first := cutLoadBoundary pending base 0 .live rfl input cutLoadChildStart
    (initList CutLoadChild input) rfl rfl (fun _ => rfl)
  have last := cutLoadBoundary pending base 3 .answer rfl output (.move .saveCells)
    (haltList CutLoadChild output) rfl rfl (fun _ => rfl)
  have trace := iterate_map_some (cutLoadMounted held) move run.steps run.evals_in_steps
  rw [first,last] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem cutLoadChildInput (cells : List (List Bool)) (base row column : ℕ) :
    (encodeSteinerUnaryLoadIncrement cells base row column).map steinerGraphSeedWordSymbol =
      cutLoadFactor base++(cutLoadFactor row++cutLoadEnd::(cutLoadKey column++
        (encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol)) := by
  change (((List.replicate base true++[false])++((List.replicate row true++[false])++[])).map some++
    none::(List.replicate column (some true)++none::encodeSteinerUnaryBitCells cells)).map steinerGraphSeedWordSymbol = _
  simp only [cutLoadFactor,cutLoadTallies,cutLoadTally,cutLoadFactorEnd,cutLoadKey,cutLoadEnd,List.append_nil,
    List.map_append,List.map_cons,List.map_nil,List.map_replicate,List.append_assoc,List.cons_append,List.nil_append]

private theorem cutLoadFactorLength (n : ℕ) : (cutLoadFactor n).length = (cutLoadKey n).length := by
  simp only [cutLoadFactor,cutLoadKey,List.length_append,List.length_cons]

private theorem cutLoadEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

private noncomputable def cutLoadStepTime (size : ℕ) : ℕ :=
  steinerUnaryLoadIncrementMachine_polytime.time.eval size+2*size+7

private noncomputable def cutLoadStep {n : ℕ} (base : ℕ) (arc : Fin n × Fin n) (cells : List (List Bool))
    (pending : List CutLoadSymbol) (size : ℕ) (fits : (encodeSteinerUnaryLoadIncrement cells base arc.1.val arc.2.val).length ≤ size) :
    let B := cutLoadFactor base
    let T := (encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol
    let next := steinerIncrementBitLoadCell cells (arc.2.val+base*arc.1.val)
    CutLoadRun (cutLoadReady (encodeSteinerUnaryCutRowStream [arc]++pending) B T)
      (cutLoadReady pending B ((encodeSteinerUnaryBitCells next).map steinerGraphSeedWordSymbol))
      (cutLoadStepTime size) := by
  intro B T next
  let R := cutLoadKey arc.1.val
  let C := cutLoadKey arc.2.val
  let F := cutLoadFactor arc.1.val
  let raw := encodeSteinerUnaryLoadIncrement cells base arc.1.val arc.2.val
  let result := encodeSteinerUnaryBitCells next
  let newTable := result.map steinerGraphSeedWordSymbol
  let p := steinerUnaryLoadIncrementMachine_polytime.time
  let request : List (List Bool) × ℕ × ℕ × ℕ := (cells,base,arc.1.val,arc.2.val)
  have call : TM2OutputsInTime CutLoadChild raw (some result) (p.eval raw.length) := by
    change TM2OutputsInTime CutLoadChild raw (some (steinerUnaryLoadIncrementAnswer cells base arc.1.val arc.2.val))
      (p.eval raw.length)
    simpa only [steinerUnaryLoadIncrementMachine_polytime,Equiv.refl,List.map_id_fun,id_eq,request,p,raw,result] using
      steinerUnaryLoadIncrementMachine_polytime.outputsFun request
  have inputShape : raw.map steinerGraphSeedWordSymbol = B++(F++cutLoadEnd::(C++T)) :=
    cutLoadChildInput cells base arc.1.val arc.2.val
  have take := cutLoadTakeKey arc.1.val arc.2.val pending B T
  have feed := cutLoadFeed pending B F C T
  have run := cutLoadRunChild pending B call
  rw [inputShape] at run
  have save := cutLoadSave pending B newTable
  rw [cutLoadArcStreamOne,List.append_assoc]
  apply cutLoadWithin (cutLoadThen (cutLoadThen (cutLoadThen take feed) run) save)
  have outputSize : newTable.length = T.length := by
    simp only [newTable,result,T,List.length_map,next,steinerIncrementBitLoadCell_length]
  have inputSize : raw.length = B.length+F.length+1+C.length+T.length := by
    have same := congrArg List.length inputShape
    simp only [List.length_map,List.length_append,List.length_cons] at same
    omega
  have rowSize : F.length = R.length := cutLoadFactorLength arc.1.val
  have callTime := cutLoadEvalMono p fits
  change raw.length ≤ size at fits
  change p.eval raw.length ≤ p.eval size at callTime
  change R.length+C.length+(T.length+C.length+F.length+2*B.length+6)+p.eval raw.length+(newTable.length+1) ≤
    p.eval size+2*size+7
  omega

private noncomputable def cutLoadLoop {n : ℕ} (base : ℕ) (cut : List (Fin n × Fin n))
    (cells : List (List Bool)) (size : ℕ)
    (fits : (encodeSteinerUnaryThinCutLoadUpdate base cut cells).length ≤ size) :
    let B := cutLoadFactor base
    let T := (encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol
    CutLoadRun (cutLoadReady (encodeSteinerUnaryCutRowStream cut) B T)
      (haltList steinerUnaryThinCutLoadUpdateMachine (steinerUnaryThinCutLoadUpdateAnswer base cut cells))
      (cut.length*cutLoadStepTime size+B.length+T.length+3) := by
  intro B T
  induction cut generalizing cells with
  | nil =>
    simpa only [encodeSteinerUnaryCutRowStream,List.map_nil,encodeSteinerUnaryArcRows,List.flatMap_nil,
      encodeSteinerUnaryEndpointValues,List.length_nil,Nat.zero_mul,Nat.zero_add,
      steinerUnaryThinCutLoadUpdateAnswer,steinerThinCutLoadTable] using
      cutLoadFinish B T
  | cons arc rest ih =>
    let key := encodeSteinerUnaryCutRowStream [arc]
    let pending := encodeSteinerUnaryCutRowStream rest
    let next := steinerIncrementBitLoadCell cells (arc.2.val+base*arc.1.val)
    let nextTable := (encodeSteinerUnaryBitCells next).map steinerGraphSeedWordSymbol
    let raw := encodeSteinerUnaryLoadIncrement cells base arc.1.val arc.2.val
    have split : encodeSteinerUnaryCutRowStream (arc::rest) = key++pending := cutLoadArcStreamCons arc rest
    have keySize : key.length = (cutLoadFactor arc.1.val).length+(cutLoadKey arc.2.val).length := by
      change (encodeSteinerUnaryCutRowStream [arc]).length = _
      rw [cutLoadArcStreamOne,List.length_append,cutLoadFactorLength]
    have inputSize : (encodeSteinerUnaryThinCutLoadUpdate base (arc::rest) cells).length =
        B.length+(key.length+pending.length)+1+T.length := by
      change (B++(encodeSteinerUnaryCutRowStream (arc::rest)++cutLoadMark::T)).length = _
      rw [split]
      simp only [List.length_append,List.length_cons]
      omega
    have childSize : raw.length = B.length+key.length+1+T.length := by
      have same := congrArg List.length (cutLoadChildInput cells base arc.1.val arc.2.val)
      simp only [List.length_map,List.length_append,List.length_cons] at same
      change raw.length = B.length+_ at same
      rw [keySize,show T.length = (encodeSteinerUnaryBitCells cells).length from List.length_map steinerGraphSeedWordSymbol]
      omega
    have nextSize : nextTable.length = T.length := by
      simp only [nextTable,T,List.length_map,next,steinerIncrementBitLoadCell_length]
    have restSize : (encodeSteinerUnaryThinCutLoadUpdate base rest next).length =
        B.length+pending.length+1+T.length := by
      change (B++(pending++cutLoadMark::nextTable)).length = _
      simp only [List.length_append,List.length_cons,nextSize]
      omega
    have childFits : raw.length ≤ size := by omega
    have restFits : (encodeSteinerUnaryThinCutLoadUpdate base rest next).length ≤ size := by omega
    have run := cutLoadStep base arc cells pending size childFits
    have restRun := ih next restFits
    change CutLoadRun _ _
      (rest.length*cutLoadStepTime size+B.length+nextTable.length+3) at restRun
    rw [nextSize] at restRun
    rw [split]
    change CutLoadRun _ (haltList steinerUnaryThinCutLoadUpdateMachine (steinerUnaryThinCutLoadUpdateAnswer base rest next))
      ((arc::rest).length*cutLoadStepTime size+B.length+T.length+3)
    apply cutLoadWithin (cutLoadThen run restRun)
    simp only [List.length_cons,Nat.succ_mul]
    omega

/-- The clock charges one native address update per cut entry and the shared scans. -/
noncomputable def steinerUnaryThinCutLoadUpdateTime (size : ℕ) : ℕ :=
  size*cutLoadStepTime size+3*size+5

/-- Run the complete ordered update and return only the new load table. -/
noncomputable def steinerUnaryThinCutLoadUpdateMachine_run {n : ℕ} (base : ℕ) (cut : List (Fin n × Fin n))
    (cells : List (List Bool)) :
    let input := encodeSteinerUnaryThinCutLoadUpdate base cut cells
    TM2OutputsInTime steinerUnaryThinCutLoadUpdateMachine input (some (steinerUnaryThinCutLoadUpdateAnswer base cut cells))
      (steinerUnaryThinCutLoadUpdateTime input.length) := by
  let B := cutLoadFactor base
  let K := encodeSteinerUnaryCutRowStream cut
  let T := (encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol
  let I := encodeSteinerUnaryThinCutLoadUpdate base cut cells
  let X := I.length
  have inputSize : X = B.length+K.length+1+T.length := by
    change (B++(K++cutLoadMark::T)).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have count : cut.length ≤ K.length := cutLoadStreamCount cut
  have fit : cut.length ≤ X := by omega
  have prepare := cutLoadPrepare base K T (cutLoadStreamNoMark cut)
  have loop := cutLoadLoop base cut cells X (show I.length ≤ X from le_rfl)
  change TM2OutputsInTime steinerUnaryThinCutLoadUpdateMachine I
    (some (steinerUnaryThinCutLoadUpdateAnswer base cut cells)) (steinerUnaryThinCutLoadUpdateTime X)
  apply cutLoadWithin (cutLoadThen prepare loop)
  have calls := Nat.mul_le_mul_right (cutLoadStepTime X) fit
  change 2*X+2+(cut.length*cutLoadStepTime X+B.length+T.length+3) ≤ X*cutLoadStepTime X+3*X+5
  omega

/-- One polynomial bounds the entire supplied cut update in its original frame size. -/
noncomputable def steinerUnaryThinCutLoadUpdateMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, ℕ × List (Fin n × Fin n) × List (List Bool) =>
        encodeSteinerUnaryThinCutLoadUpdate input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryThinCutLoadUpdateAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryThinCutLoadUpdateMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*(steinerUnaryLoadIncrementMachine_polytime.time+Polynomial.C 2*Polynomial.X+Polynomial.C 7)+
    Polynomial.C 3*Polynomial.X+Polynomial.C 5
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryThinCutLoadUpdateTime,cutLoadStepTime] using
      steinerUnaryThinCutLoadUpdateMachine_run input.2.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
