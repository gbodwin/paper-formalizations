import OnlineReachabilityPreservers.SteinerUnaryThinCutLoadUpdateMachine
import OnlineReachabilityPreservers.SteinerUnaryThinPreparedSeparatorMachine

/-! Apply one prepared thin separator's exact cut to the current binary table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PreparedLoadSymbol := SteinerGraphSeedStartSymbol
private def preparedLoadTally : PreparedLoadSymbol := steinerGraphSeedWordSymbol (some true)
private def preparedLoadEnd : PreparedLoadSymbol := steinerGraphSeedWordSymbol none
private def preparedLoadFactorEnd : PreparedLoadSymbol := steinerGraphSeedWordSymbol (some false)
private def preparedLoadMark : PreparedLoadSymbol := Sum.inl ()
private def preparedLoadDivider : PreparedLoadSymbol := steinerGraphSeedEarlyDivider
private abbrev preparedLoadTallies (n : ℕ) : List PreparedLoadSymbol := List.replicate n preparedLoadTally
private def preparedLoadFactor (n : ℕ) : List PreparedLoadSymbol := preparedLoadTallies n++[preparedLoadFactorEnd]

/-- Exactly one separator and, when it finds a cut, one ordered load update. -/
def steinerThinPreparedLoadStep {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (source target : Fin n) (supply : ℕ) : Option (List (List Bool)) :=
  (steinerThinPreparedSeparatorRows active keys cells ceiling source target supply).map (steinerThinCutLoadTable n cells)

/-- The computation agrees exactly with one metered prepared separator and its optional update. -/
theorem steinerThinPreparedLoadStep_binary {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (base ceiling : List Bool) (source target : Fin n) (supply : ℕ) (code : Fin n → List Bool) (width : ℕ)
    (size : binaryWordValue base = n) (numeric : ∀ vertex, binaryWordValue (code vertex) = vertex.val)
    (bounded : ∀ vertex, (code vertex).length ≤ width) :
    let cut := (binaryPreparedThinCutWithWork (binaryEncodeArcs code active) (binaryEncodeArcs code keys) base ceiling cells
      (code source) (code target) n supply).1
    cut.map (fun rows => (bumpBinaryThinCutWithWork base cells rows).1) =
      steinerThinPreparedLoadStep active keys cells ceiling source target supply := by
  dsimp only
  rw [steinerThinPreparedSeparatorRows_binary active keys cells base ceiling source target supply code width size numeric bounded]
  unfold steinerThinPreparedLoadStep
  cases steinerThinPreparedSeparatorRows active keys cells ceiling source target supply with
  | none => rfl
  | some cut => simp only [Option.map_some,steinerThinCutLoadTable_binary cut cells base code numeric,size]

/-- Any successful update keeps the full table at its original encoded length. -/
theorem steinerThinPreparedLoadStep_length {n : ℕ} (active keys : List (Fin n × Fin n)) (cells result : List (List Bool))
    (ceiling : List Bool) (source target : Fin n) (supply : ℕ)
    (exactResult : steinerThinPreparedLoadStep active keys cells ceiling source target supply = some result) :
    (encodeSteinerUnaryBitCells result).length = (encodeSteinerUnaryBitCells cells).length := by
  unfold steinerThinPreparedLoadStep at exactResult
  cases reported : steinerThinPreparedSeparatorRows active keys cells ceiling source target supply with
  | none => rw [reported] at exactResult; contradiction
  | some cut =>
    rw [reported] at exactResult
    change some (steinerThinCutLoadTable n cells cut) = some result at exactResult
    rw [← Option.some.inj exactResult]
    exact steinerThinCutLoadTable_length cut n cells

/-- Supply the original table and base before the unchanged prepared separator request. -/
def encodeSteinerUnaryThinPreparedLoadStep {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (source target : Fin n) (supply : ℕ) : List PreparedLoadSymbol :=
  preparedLoadFactor n++((encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol++
    preparedLoadDivider::encodeSteinerUnaryThinPreparedSeparator active keys cells ceiling source target supply)

/-- A leading marker represents a successful update, even when the new table is empty. -/
def encodeSteinerUnaryThinPreparedLoadResult : Option (List (List Bool)) → List PreparedLoadSymbol
  | none => []
  | some cells => preparedLoadMark::(encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol

/-- Encode the optional updated load table. -/
def steinerUnaryThinPreparedLoadStepAnswer {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (source target : Fin n) (supply : ℕ) : List PreparedLoadSymbol :=
  encodeSteinerUnaryThinPreparedLoadResult (steinerThinPreparedLoadStep active keys cells ceiling source target supply)

private theorem preparedLoadStreamSublist {n : ℕ} {cut rows : List (Fin n × Fin n)} (included : List.Sublist cut rows) :
    List.Sublist (encodeSteinerUnaryCutRowStream cut) (encodeSteinerUnaryCutRowStream rows) := by
  unfold encodeSteinerUnaryCutRowStream encodeSteinerUnaryArcRows encodeSteinerUnaryEndpointValues
  exact ((((included.map _).flatMap _).flatMap _).map _)

private theorem preparedLoadCutSublist {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (source target : Fin n) (supply : ℕ) (cut : List (Fin n × Fin n))
    (reported : steinerThinPreparedSeparatorRows active keys cells ceiling source target supply = some cut) :
    List.Sublist cut active := by
  unfold steinerThinPreparedSeparatorRows steinerBoundedSeparatorRows at reported
  dsimp only at reported
  split at reported
  next => contradiction
  next =>
    rw [← Option.some.inj reported]
    exact List.filter_sublist

private theorem preparedLoadRequestLength {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (source target : Fin n) (supply : ℕ) :
    (encodeSteinerUnaryCutRowStream active).length ≤
      (encodeSteinerUnaryThinPreparedSeparator active keys cells ceiling source target supply).length := by
  let word (v : ℕ) : List PreparedLoadSymbol := preparedLoadTallies v++[preparedLoadEnd]
  change _ ≤ ((word source.val++(encodeSteinerUnaryCutRowStream active++preparedLoadMark::
    (word supply++word target.val)))++steinerGraphSeedEarlyDivider::encodeSteinerUnaryThinCapacityTable active keys cells ceiling).length
  simp only [List.length_append,List.length_cons]
  omega

private abbrev PreparedLoadSeparate := steinerUnaryThinPreparedSeparatorMachine
private abbrev PreparedLoadUpdate := steinerUnaryThinCutLoadUpdateMachine
private instance : Fintype PreparedLoadSeparate.Λ := PreparedLoadSeparate.ΛFin
private instance : Fintype PreparedLoadSeparate.σ := PreparedLoadSeparate.σFin
private instance : Fintype PreparedLoadUpdate.Λ := PreparedLoadUpdate.ΛFin
private instance : Fintype PreparedLoadUpdate.σ := PreparedLoadUpdate.σFin

private inductive PreparedLoadMove where
  | parkCut | feedTable | feedCut | feedBase | dropBase | dropTable
  deriving DecidableEq

private instance : Fintype PreparedLoadMove where
  elems := {.parkCut,.feedTable,.feedCut,.feedBase,.dropBase,.dropTable}
  complete := by intro part; cases part <;> simp

private inductive PreparedLoadField where
  | base | table
  deriving DecidableEq

private instance : Fintype PreparedLoadField where
  elems := {.base,.table}
  complete := by intro field; cases field <;> simp

private inductive PreparedLoadLabel where
  | field (field : PreparedLoadField) | move (part : PreparedLoadMove) | inspect | mark | stamp
  | separate (label : PreparedLoadSeparate.Λ) | update (label : PreparedLoadUpdate.Λ)
  deriving Fintype

private inductive PreparedLoadPort where
  | live | answer | base | table | cut
  deriving DecidableEq

private def preparedLoadSlot : PreparedLoadPort → Fin 53
  | .live => 0
  | .answer => 3
  | .base => 50
  | .table => 51
  | .cut => 52

private abbrev PreparedLoadRegister := Option PreparedLoadSymbol × PreparedLoadSeparate.σ × PreparedLoadUpdate.σ
private abbrev PreparedLoadCode := StackMachineTag.Program (Fin 53) PreparedLoadSymbol PreparedLoadLabel PreparedLoadRegister

private def preparedLoadInitial : PreparedLoadRegister := (none,PreparedLoadSeparate.initialState,PreparedLoadUpdate.initialState)
private def preparedLoadNext (label : PreparedLoadLabel) : PreparedLoadCode := load (fun _ => preparedLoadInitial) (goto fun _ => label)
private def preparedLoadStop : PreparedLoadCode := load (fun _ => preparedLoadInitial) halt
private def preparedLoadPop (port : PreparedLoadPort) (rest : PreparedLoadCode) : PreparedLoadCode :=
  pop (preparedLoadSlot port) (fun _ s => (s,PreparedLoadSeparate.initialState,PreparedLoadUpdate.initialState)) rest
private def preparedLoadKeep (ports : List PreparedLoadPort) (rest : PreparedLoadCode) : PreparedLoadCode :=
  ports.foldr (fun port code => push (preparedLoadSlot port) (fun r => r.1.getD preparedLoadDivider) code) rest

private def preparedLoadSeparateStart : PreparedLoadLabel := .separate PreparedLoadSeparate.main
private def preparedLoadUpdateStart : PreparedLoadLabel := .update PreparedLoadUpdate.main
private def preparedLoadFieldMore : PreparedLoadField → List PreparedLoadPort
  | .base => [.base]
  | .table => [.table]
private def preparedLoadFieldEnd : PreparedLoadField → List PreparedLoadPort
  | .base => [.base]
  | .table => []
private def preparedLoadFieldToken : PreparedLoadField → PreparedLoadSymbol
  | .base => preparedLoadFactorEnd
  | .table => preparedLoadDivider
private def preparedLoadFieldAfter : PreparedLoadField → PreparedLoadLabel
  | .base => .field .table
  | .table => preparedLoadSeparateStart

private def preparedLoadSource : PreparedLoadMove → PreparedLoadPort
  | .parkCut => .live
  | .feedTable | .dropTable => .table
  | .feedCut => .cut
  | .feedBase | .dropBase => .base
private def preparedLoadDestination : PreparedLoadMove → List PreparedLoadPort
  | .parkCut => [.cut]
  | .feedTable | .feedCut | .feedBase => [.live]
  | .dropBase | .dropTable => []
private def preparedLoadAfter : PreparedLoadMove → Option PreparedLoadLabel
  | .parkCut => some (.move .feedTable)
  | .feedTable => some .mark
  | .feedCut => some (.move .feedBase)
  | .feedBase => some preparedLoadUpdateStart
  | .dropBase => some (.move .dropTable)
  | .dropTable => none

private def preparedLoadSeparateTag :
    StackMachineTag PreparedLoadSymbol PreparedLoadSymbol PreparedLoadSeparate.Λ PreparedLoadLabel
      PreparedLoadSeparate.σ PreparedLoadRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,PreparedLoadUpdate.initialState)
  readRegister r := r.2.1
  writeLabel := .separate
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def preparedLoadUpdateTag :
    StackMachineTag PreparedLoadSymbol PreparedLoadSymbol PreparedLoadUpdate.Λ PreparedLoadLabel
      PreparedLoadUpdate.σ PreparedLoadRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,PreparedLoadSeparate.initialState,r)
  readRegister r := r.2.2
  writeLabel := .update
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def preparedLoadSlots {k : ℕ} (fits : k ≤ 53) : Fin k ↪ Fin 53 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 53 → ℕ) same)

private def preparedLoadSeparateSlots : Fin 50 ↪ Fin 53 := preparedLoadSlots (by decide)
private def preparedLoadUpdateSlots : Fin 16 ↪ Fin 53 := preparedLoadSlots (by decide)

private def preparedLoadSeparateCode : PreparedLoadLabel →
    StackMachineTag.Program (Fin 50) PreparedLoadSymbol PreparedLoadLabel PreparedLoadRegister
  | .separate label => preparedLoadSeparateTag.returningStatement .inspect (PreparedLoadSeparate.m label)
  | _ => halt

private def preparedLoadUpdateCode : PreparedLoadLabel →
    StackMachineTag.Program (Fin 16) PreparedLoadSymbol PreparedLoadLabel PreparedLoadRegister
  | .update label => preparedLoadUpdateTag.returningStatement .stamp (PreparedLoadUpdate.m label)
  | _ => halt

private def preparedLoadProgram : PreparedLoadLabel → PreparedLoadCode
  | .field field => preparedLoadPop .live <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some (preparedLoadFieldToken field)))
          (preparedLoadKeep (preparedLoadFieldEnd field) (preparedLoadNext (preparedLoadFieldAfter field)))
          (preparedLoadKeep (preparedLoadFieldMore field) (preparedLoadNext (.field field))))
        preparedLoadStop
  | .move part => preparedLoadPop (preparedLoadSource part) <|
      branch (fun r => r.1.isSome)
        (preparedLoadKeep (preparedLoadDestination part) (preparedLoadNext (.move part)))
        ((preparedLoadAfter part).elim preparedLoadStop preparedLoadNext)
  | .inspect => preparedLoadPop .live <| branch (fun r => r.1.isSome)
      (preparedLoadNext (.move .parkCut)) (preparedLoadNext (.move .dropBase))
  | .mark => push (preparedLoadSlot .live) (fun _ => preparedLoadMark) (preparedLoadNext (.move .feedCut))
  | .stamp => push (preparedLoadSlot .answer) (fun _ => preparedLoadMark) preparedLoadStop
  | .separate label => StackIndexEmbedding.statement preparedLoadSeparateSlots (preparedLoadSeparateCode (.separate label))
  | .update label => StackIndexEmbedding.statement preparedLoadUpdateSlots (preparedLoadUpdateCode (.update label))

/-- Execute the exact prepared separator and interpret its optional ordered cut. -/
abbrev steinerUnaryThinPreparedLoadStepMachine : FinTM2 where
  K := Fin 53
  k₀ := 0
  k₁ := 3
  Γ _ := PreparedLoadSymbol
  Λ := PreparedLoadLabel
  main := .field .base
  σ := PreparedLoadRegister
  initialState := preparedLoadInitial
  m := preparedLoadProgram

@[ext]
private structure PreparedLoadWords where
  live : List PreparedLoadSymbol := []
  answer : List PreparedLoadSymbol := []
  base : List PreparedLoadSymbol := []
  table : List PreparedLoadSymbol := []
  cut : List PreparedLoadSymbol := []

private def preparedLoadGet (words : PreparedLoadWords) : PreparedLoadPort → List PreparedLoadSymbol
  | .live => words.live
  | .answer => words.answer
  | .base => words.base
  | .table => words.table
  | .cut => words.cut

private def preparedLoadPut (words : PreparedLoadWords) (port : PreparedLoadPort) (word : List PreparedLoadSymbol) : PreparedLoadWords :=
  match port with
  | .live => {words with live := word}
  | .answer => {words with answer := word}
  | .base => {words with base := word}
  | .table => {words with table := word}
  | .cut => {words with cut := word}

private def preparedLoadTapes (words : PreparedLoadWords) (i : Fin 53) : List PreparedLoadSymbol :=
  if i = 0 then words.live else if i = 3 then words.answer else if i = 50 then words.base
  else if i = 51 then words.table else if i = 52 then words.cut else []

private def preparedLoadCfg (label : Option PreparedLoadLabel) (words : PreparedLoadWords) : steinerUnaryThinPreparedLoadStepMachine.Cfg :=
  ⟨label,preparedLoadInitial,preparedLoadTapes words⟩

private abbrev PreparedLoadRun (a b : steinerUnaryThinPreparedLoadStepMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinPreparedLoadStepMachine.step a (some b) time

private def preparedLoadOne {a b : steinerUnaryThinPreparedLoadStepMachine.Cfg}
    (step : steinerUnaryThinPreparedLoadStepMachine.step a = some b) : PreparedLoadRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def preparedLoadThen {a b c : steinerUnaryThinPreparedLoadStepMachine.Cfg} {x y : ℕ}
    (first : PreparedLoadRun a b x) (second : PreparedLoadRun b c y) : PreparedLoadRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def preparedLoadWithin {a b : steinerUnaryThinPreparedLoadStepMachine.Cfg} {x y : ℕ}
    (run : PreparedLoadRun a b x) (fits : x ≤ y) : PreparedLoadRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem preparedLoadTapeRead (words : PreparedLoadWords) (port : PreparedLoadPort) :
    preparedLoadTapes words (preparedLoadSlot port) = preparedLoadGet words port := by
  cases port <;> rfl

private theorem preparedLoadTapeWrite (words : PreparedLoadWords) (port : PreparedLoadPort) (data : List PreparedLoadSymbol) :
    Function.update (preparedLoadTapes words) (preparedLoadSlot port) data =
      preparedLoadTapes (preparedLoadPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem preparedLoadGetPut (words : PreparedLoadWords) (port read : PreparedLoadPort) (data : List PreparedLoadSymbol) :
    preparedLoadGet (preparedLoadPut words port data) read = if read = port then data else preparedLoadGet words read := by
  cases port <;> cases read <;> rfl

private theorem preparedLoadPutPut (words : PreparedLoadWords) (port : PreparedLoadPort)
    (first second : List PreparedLoadSymbol) :
    preparedLoadPut (preparedLoadPut words port first) port second = preparedLoadPut words port second := by
  cases port <;> rfl

private theorem preparedLoadWordsEq {a b : PreparedLoadWords} (equal : ∀ port, preparedLoadGet a port = preparedLoadGet b port) :
    a = b :=
  PreparedLoadWords.ext
    (equal .live) (equal .answer) (equal .base) (equal .table) (equal .cut)

private def preparedLoadPrepend (ports : List PreparedLoadPort) (data : List PreparedLoadSymbol)
    (words : PreparedLoadWords) : PreparedLoadWords :=
  ports.foldl (fun ws port => preparedLoadPut ws port (data++preparedLoadGet ws port)) words

private theorem preparedLoadPrependRead (ports : List PreparedLoadPort) (unique : ports.Nodup)
    (data : List PreparedLoadSymbol) (words : PreparedLoadWords) (port : PreparedLoadPort) :
    preparedLoadGet (preparedLoadPrepend ports data words) port =
      if port ∈ ports then data++preparedLoadGet words port else preparedLoadGet words port := by
  induction ports generalizing words with
  | nil => simp [preparedLoadPrepend]
  | cons first rest ih =>
    let next := preparedLoadPut words first (data++preparedLoadGet words first)
    have separate := List.nodup_cons.mp unique
    change preparedLoadGet (preparedLoadPrepend rest data next) port =
      if port ∈ first::rest then data++preparedLoadGet words port else preparedLoadGet words port
    rw [ih separate.2,preparedLoadGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem preparedLoadPrependEmpty (ports : List PreparedLoadPort) (unique : ports.Nodup) (words : PreparedLoadWords) :
    preparedLoadPrepend ports [] words = words := by
  apply preparedLoadWordsEq
  intro port
  simp only [preparedLoadPrependRead ports unique,List.nil_append,ite_self]

private theorem preparedLoadPrependAppend (ports : List PreparedLoadPort) (unique : ports.Nodup)
    (first second : List PreparedLoadSymbol) (words : PreparedLoadWords) :
    preparedLoadPrepend ports first (preparedLoadPrepend ports second words) = preparedLoadPrepend ports (first++second) words := by
  apply preparedLoadWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [preparedLoadPrependRead ports unique,present,List.append_assoc]

private theorem preparedLoadPrependWrite (ports : List PreparedLoadPort) (unique : ports.Nodup)
    (part : PreparedLoadPort) (apart : part ∉ ports) (prefixWord data : List PreparedLoadSymbol) (words : PreparedLoadWords) :
    preparedLoadPrepend ports prefixWord (preparedLoadPut words part data) =
      preparedLoadPut (preparedLoadPrepend ports prefixWord words) part data := by
  apply preparedLoadWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [preparedLoadPrependRead ports unique,preparedLoadGetPut,apart]
  · simp [preparedLoadPrependRead ports unique,preparedLoadGetPut,same]

private theorem preparedLoadKeepStepAux (ports : List PreparedLoadPort) (symbol : PreparedLoadSymbol)
    (rest : PreparedLoadCode) (words : PreparedLoadWords) :
    TM2.stepAux (preparedLoadKeep ports rest)
        (some symbol,PreparedLoadSeparate.initialState,PreparedLoadUpdate.initialState)
        (preparedLoadTapes words) =
      TM2.stepAux rest
        (some symbol,PreparedLoadSeparate.initialState,PreparedLoadUpdate.initialState)
        (preparedLoadTapes (preparedLoadPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (preparedLoadKeep ports rest) _ (Function.update (preparedLoadTapes words) (preparedLoadSlot port)
        (symbol::preparedLoadTapes words (preparedLoadSlot port))) = _
    rw [preparedLoadTapeRead,preparedLoadTapeWrite]
    exact ih _

private theorem preparedLoadMoveUnique (part : PreparedLoadMove) : (preparedLoadDestination part).Nodup := by
  cases part <;> decide +revert

private theorem preparedLoadMoveApart (part : PreparedLoadMove) : preparedLoadSource part ∉ preparedLoadDestination part := by
  cases part <;> decide +revert

private theorem preparedLoadMoveOne (part : PreparedLoadMove) (symbol : PreparedLoadSymbol) (tail : List PreparedLoadSymbol)
    (words : PreparedLoadWords) :
    steinerUnaryThinPreparedLoadStepMachine.step
      (preparedLoadCfg (some (.move part)) (preparedLoadPut words (preparedLoadSource part) (symbol::tail))) =
      some (preparedLoadCfg (some (.move part))
        (preparedLoadPut (preparedLoadPrepend (preparedLoadDestination part) [symbol] words) (preparedLoadSource part) tail)) := by
  change some (TM2.stepAux (preparedLoadProgram (.move part)) preparedLoadInitial
    (preparedLoadTapes (preparedLoadPut words (preparedLoadSource part) (symbol::tail)))) = _
  simp only [preparedLoadProgram,preparedLoadPop,TM2.stepAux,preparedLoadTapeRead,preparedLoadGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,preparedLoadTapeWrite,preparedLoadPutPut]
  rw [preparedLoadKeepStepAux,preparedLoadPrependWrite _ (preparedLoadMoveUnique part) _ (preparedLoadMoveApart part)]
  rfl

private theorem preparedLoadMoveLast (part : PreparedLoadMove) (words : PreparedLoadWords) :
    steinerUnaryThinPreparedLoadStepMachine.step
      (preparedLoadCfg (some (.move part)) (preparedLoadPut words (preparedLoadSource part) [])) =
      some (preparedLoadCfg (preparedLoadAfter part) (preparedLoadPut words (preparedLoadSource part) [])) := by
  change some (TM2.stepAux (preparedLoadProgram (.move part)) preparedLoadInitial
    (preparedLoadTapes (preparedLoadPut words (preparedLoadSource part) []))) = _
  simp only [preparedLoadProgram,preparedLoadPop,TM2.stepAux,preparedLoadTapeRead,preparedLoadGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,preparedLoadTapeWrite,preparedLoadPutPut]
  cases preparedLoadAfter part <;> rfl

private def preparedLoadMove (part : PreparedLoadMove) (word : List PreparedLoadSymbol) (words : PreparedLoadWords) :
    PreparedLoadRun (preparedLoadCfg (some (.move part)) (preparedLoadPut words (preparedLoadSource part) word))
      (preparedLoadCfg (preparedLoadAfter part) (preparedLoadPut
        (preparedLoadPrepend (preparedLoadDestination part) word.reverse words) (preparedLoadSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,preparedLoadPrependEmpty _ (preparedLoadMoveUnique part)]
    exact preparedLoadOne (preparedLoadMoveLast part words)
  | cons symbol word ih =>
    have first := preparedLoadOne (preparedLoadMoveOne part symbol word words)
    have all := preparedLoadThen first (ih (preparedLoadPrepend (preparedLoadDestination part) [symbol] words))
    rw [preparedLoadPrependAppend _ (preparedLoadMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem preparedLoadMoreUnique (field : PreparedLoadField) : (preparedLoadFieldMore field).Nodup := by
  cases field <;> decide

private theorem preparedLoadEndUnique (field : PreparedLoadField) : (preparedLoadFieldEnd field).Nodup := by
  cases field <;> decide

private theorem preparedLoadMoreApart (field : PreparedLoadField) : .live ∉ preparedLoadFieldMore field := by
  cases field <;> decide

private theorem preparedLoadEndApart (field : PreparedLoadField) : .live ∉ preparedLoadFieldEnd field := by
  cases field <;> decide

private theorem preparedLoadReadOne (field : PreparedLoadField) (symbol : PreparedLoadSymbol) (remaining : List PreparedLoadSymbol)
    (words : PreparedLoadWords) (different : symbol ≠ preparedLoadFieldToken field) :
    steinerUnaryThinPreparedLoadStepMachine.step
      (preparedLoadCfg (some (.field field)) (preparedLoadPut words .live (symbol::remaining))) =
      some (preparedLoadCfg (some (.field field))
        (preparedLoadPut (preparedLoadPrepend (preparedLoadFieldMore field) [symbol] words) .live remaining)) := by
  change some (TM2.stepAux (preparedLoadProgram (.field field)) preparedLoadInitial (preparedLoadTapes
    (preparedLoadPut words .live (symbol::remaining)))) = _
  simp only [preparedLoadProgram,preparedLoadPop,TM2.stepAux,preparedLoadTapeRead,preparedLoadGetPut,ite_true,preparedLoadTapeWrite,
    preparedLoadPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
    Option.some.injEq,different,decide_false,Bool.cond_false]
  rw [preparedLoadKeepStepAux,preparedLoadPrependWrite _ (preparedLoadMoreUnique field) _ (preparedLoadMoreApart field)]
  rfl

private theorem preparedLoadReadLast (field : PreparedLoadField) (remaining : List PreparedLoadSymbol) (words : PreparedLoadWords) :
    steinerUnaryThinPreparedLoadStepMachine.step (preparedLoadCfg (some (.field field))
      (preparedLoadPut words .live (preparedLoadFieldToken field::remaining))) =
      some (preparedLoadCfg (some (preparedLoadFieldAfter field))
        (preparedLoadPut (preparedLoadPrepend (preparedLoadFieldEnd field) [preparedLoadFieldToken field] words)
          .live remaining)) := by
  change some (TM2.stepAux (preparedLoadProgram (.field field)) preparedLoadInitial (preparedLoadTapes
    (preparedLoadPut words .live (preparedLoadFieldToken field::remaining)))) = _
  simp only [preparedLoadProgram,preparedLoadPop,TM2.stepAux,preparedLoadTapeRead,preparedLoadGetPut,ite_true,preparedLoadTapeWrite,
    preparedLoadPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,decide_true,Bool.cond_true]
  rw [preparedLoadKeepStepAux,preparedLoadPrependWrite _ (preparedLoadEndUnique field) _ (preparedLoadEndApart field)]
  rfl

private def preparedLoadScan (field : PreparedLoadField) (data remaining : List PreparedLoadSymbol) (words : PreparedLoadWords)
    (noEnd : ∀ s ∈ data, s ≠ preparedLoadFieldToken field) :
    PreparedLoadRun (preparedLoadCfg (some (.field field))
        (preparedLoadPut words .live (data++preparedLoadFieldToken field::remaining)))
      (preparedLoadCfg (some (preparedLoadFieldAfter field)) (preparedLoadPut
        (preparedLoadPrepend (preparedLoadFieldEnd field) [preparedLoadFieldToken field]
          (preparedLoadPrepend (preparedLoadFieldMore field) data.reverse words)) .live remaining))
      (data.length+1) := by
  induction data generalizing words with
  | nil =>
    rw [List.reverse_nil,preparedLoadPrependEmpty _ (preparedLoadMoreUnique field)]
    exact preparedLoadOne (preparedLoadReadLast field remaining words)
  | cons symbol data ih =>
    have one := preparedLoadOne (preparedLoadReadOne field symbol (data++preparedLoadFieldToken field::remaining) words
      (noEnd symbol List.mem_cons_self))
    have tail := ih (preparedLoadPrepend (preparedLoadFieldMore field) [symbol] words)
      (fun other present => noEnd other (List.mem_cons_of_mem _ present))
    have all := preparedLoadThen one tail
    rw [preparedLoadPrependAppend _ (preparedLoadMoreUnique field)] at all
    simpa only [List.reverse_cons,List.length_cons,List.cons_append,Nat.add_comm] using all

private theorem preparedLoadInit (word : List PreparedLoadSymbol) :
    initList steinerUnaryThinPreparedLoadStepMachine word = preparedLoadCfg (some (.field .base)) {live := word} := by
  apply congrArg (fun stk : Fin 53 → List PreparedLoadSymbol =>
    (⟨some (.field .base),preparedLoadInitial,stk⟩ : steinerUnaryThinPreparedLoadStepMachine.Cfg))
  funext i
  simp [steinerUnaryThinPreparedLoadStepMachine,preparedLoadTapes]

private theorem preparedLoadHalt (word : List PreparedLoadSymbol) :
    haltList steinerUnaryThinPreparedLoadStepMachine word = preparedLoadCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 53 → List PreparedLoadSymbol =>
    (⟨none,preparedLoadInitial,stk⟩ : steinerUnaryThinPreparedLoadStepMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def preparedLoadHeld (base table : List PreparedLoadSymbol) : PreparedLoadWords :=
  {base := base.reverse,table := table.reverse}

private noncomputable def preparedLoadMounted {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 53)
    (tag : StackMachineTag PreparedLoadSymbol PreparedLoadSymbol L PreparedLoadLabel R PreparedLoadRegister)
    (returnTo : PreparedLoadLabel) (held : PreparedLoadWords) (c : Turing.TM2.Cfg (fun _ : Fin k => PreparedLoadSymbol) L R) :
    steinerUnaryThinPreparedLoadStepMachine.Cfg :=
  StackIndexEmbedding.configuration slot (preparedLoadTapes held) (tag.returningConfiguration returnTo c)

private noncomputable def preparedLoadMountRun {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 53)
    (tag : StackMachineTag PreparedLoadSymbol PreparedLoadSymbol L PreparedLoadLabel R PreparedLoadRegister)
    (returnTo : PreparedLoadLabel) (held : PreparedLoadWords)
    (base : L → StackMachineTag.Program (Fin k) PreparedLoadSymbol L R)
    (code : PreparedLoadLabel → StackMachineTag.Program (Fin k) PreparedLoadSymbol PreparedLoadLabel PreparedLoadRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, preparedLoadProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => PreparedLoadSymbol) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    PreparedLoadRun (preparedLoadMounted slot tag returnTo held a) (preparedLoadMounted slot tag returnTo held b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => PreparedLoadSymbol) L R} (step : TM2.step base c = some d) :
      steinerUnaryThinPreparedLoadStepMachine.step (preparedLoadMounted slot tag returnTo held c) = some (preparedLoadMounted slot tag returnTo held d) := by
    have returned := tag.step_embedded_return returnTo tagged step
    have lifted := StackIndexEmbedding.step_on slot (base := code) (preparedLoadTapes held) (tag.returningConfiguration returnTo c)
    rw [returned] at lifted
    rcases c with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lifted
      rw [← mounted l] at lifted
      exact lifted
  have trace := iterate_map_some (preparedLoadMounted slot tag returnTo held) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem preparedLoadHeldBelow (base table : List PreparedLoadSymbol) (i : Fin 53) (below : i.val < 50) :
    preparedLoadTapes (preparedLoadHeld base table) i = [] := by
  have apart (j : Fin 53) (above : 50 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [preparedLoadTapes,preparedLoadHeld,apart 50 (by decide),apart 51 (by decide),apart 52 (by decide)]

private theorem preparedLoadBoundary {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 53) (below : ∀ i, (slot i).val < 50)
    (tag : StackMachineTag PreparedLoadSymbol PreparedLoadSymbol L PreparedLoadLabel R PreparedLoadRegister) (write : tag.writeSymbol = id)
    (returnTo label : PreparedLoadLabel) (base table : List PreparedLoadSymbol)
    (port : Fin k) (hostPort : PreparedLoadPort) (portEq : slot port = preparedLoadSlot hostPort)
    (word : List PreparedLoadSymbol) (c : Turing.TM2.Cfg (fun _ : Fin k => PreparedLoadSymbol) L R)
    (atLabel : (tag.returningConfiguration returnTo c).l = some label) (atRegister : tag.writeRegister c.var = preparedLoadInitial)
    (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    preparedLoadMounted slot tag returnTo (preparedLoadHeld base table) c =
      preparedLoadCfg (some label) (preparedLoadPut (preparedLoadHeld base table) hostPort word) := by
  let held := preparedLoadHeld base table
  have tapes : StackIndexEmbedding.tapesAt slot c.stk (preparedLoadTapes held) =
      Function.update (preparedLoadTapes held) (slot port) word := by
    funext i
    by_cases used : ∃ j, slot j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · rw [ite_eq_right same,Function.update_of_ne (slot.injective.ne same),preparedLoadHeldBelow base table _ (below j)]
    · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (preparedLoadTapes held)⟩ :
    steinerUnaryThinPreparedLoadStepMachine.Cfg) = _
  simp only [write,List.map_id]
  rw [atLabel,atRegister,tapes,portEq,preparedLoadTapeWrite]
  rfl

private theorem preparedLoadTallySafe (n : ℕ) (symbol : PreparedLoadSymbol) (present : symbol ∈ preparedLoadTallies n) :
    symbol ≠ preparedLoadFactorEnd := by
  obtain rfl : symbol = preparedLoadTally := List.eq_of_mem_replicate present
  decide

private theorem preparedLoadTableSafe (cells : List (List Bool)) :
    ∀ s ∈ (encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol, s ≠ preparedLoadDivider := by
  intro s present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private def preparedLoadPrepare (n : ℕ) (table request : List PreparedLoadSymbol)
    (safe : ∀ s ∈ table, s ≠ preparedLoadDivider) :
    PreparedLoadRun (initList steinerUnaryThinPreparedLoadStepMachine
        (preparedLoadFactor n++(table++preparedLoadDivider::request)))
      (preparedLoadCfg (some preparedLoadSeparateStart) {preparedLoadHeld (preparedLoadFactor n) table with live := request})
      ((preparedLoadFactor n).length+table.length+1) := by
  have base := preparedLoadScan .base (preparedLoadTallies n) (table++preparedLoadDivider::request) {} (preparedLoadTallySafe n)
  have frame : (preparedLoadFactor n).reverse = preparedLoadFactorEnd::(preparedLoadTallies n).reverse := by
    simp only [preparedLoadFactor,List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append]
  have cells := preparedLoadScan .table table request {base := (preparedLoadFactor n).reverse} safe
  simp only [preparedLoadFieldToken,preparedLoadFieldAfter,preparedLoadFieldMore,preparedLoadFieldEnd,
    preparedLoadGet,preparedLoadPut,preparedLoadPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,List.singleton_append]
    at base cells
  rw [← frame] at base
  rw [preparedLoadInit]
  have shape : preparedLoadFactor n++(table++preparedLoadDivider::request) =
      preparedLoadTallies n++preparedLoadFactorEnd::(table++preparedLoadDivider::request) := by
    simp only [preparedLoadFactor,List.append_assoc,List.singleton_append]
  rw [shape]
  apply preparedLoadWithin (preparedLoadThen base cells)
  simp only [preparedLoadFactor,List.length_append,List.length_cons,List.length_nil]
  omega

private noncomputable def preparedLoadRunSeparator (base table : List PreparedLoadSymbol)
    {input output : List PreparedLoadSymbol} {time : ℕ}
    (run : TM2OutputsInTime PreparedLoadSeparate input (some output) time) :
    PreparedLoadRun (preparedLoadCfg (some preparedLoadSeparateStart) {preparedLoadHeld base table with live := input})
      (preparedLoadCfg (some .inspect) {preparedLoadHeld base table with live := output}) time := by
  let held := preparedLoadHeld base table
  have below (i : Fin 50) : (preparedLoadSeparateSlots i).val < 50 := i.isLt
  have first := preparedLoadBoundary preparedLoadSeparateSlots below preparedLoadSeparateTag rfl .inspect preparedLoadSeparateStart
    base table 0 .live rfl input (initList PreparedLoadSeparate input) rfl rfl (fun _ => rfl)
  have last := preparedLoadBoundary preparedLoadSeparateSlots below preparedLoadSeparateTag rfl .inspect .inspect
    base table 0 .live rfl output (haltList PreparedLoadSeparate output) rfl rfl (fun _ => rfl)
  have lifted := preparedLoadMountRun preparedLoadSeparateSlots preparedLoadSeparateTag .inspect held PreparedLoadSeparate.m
    preparedLoadSeparateCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private theorem preparedLoadInspectNone (base table : List PreparedLoadSymbol) :
    steinerUnaryThinPreparedLoadStepMachine.step (preparedLoadCfg (some .inspect) (preparedLoadHeld base table)) =
      some (preparedLoadCfg (some (.move .dropBase)) (preparedLoadHeld base table)) := by
  change some (⟨some (.move .dropBase),preparedLoadInitial,Function.update
    (preparedLoadTapes (preparedLoadHeld base table)) (preparedLoadSlot .live) []⟩ : steinerUnaryThinPreparedLoadStepMachine.Cfg) = _
  rw [preparedLoadTapeWrite]
  rfl

private theorem preparedLoadInspectSome (base table cut : List PreparedLoadSymbol) :
    steinerUnaryThinPreparedLoadStepMachine.step
      (preparedLoadCfg (some .inspect) {preparedLoadHeld base table with live := preparedLoadMark::cut}) =
      some (preparedLoadCfg (some (.move .parkCut)) {preparedLoadHeld base table with live := cut}) := by
  let held := {preparedLoadHeld base table with live := preparedLoadMark::cut}
  change some (⟨some (.move .parkCut),preparedLoadInitial,Function.update
    (preparedLoadTapes held) (preparedLoadSlot .live) cut⟩ : steinerUnaryThinPreparedLoadStepMachine.Cfg) = _
  rw [preparedLoadTapeWrite]
  rfl

private theorem preparedLoadMarkStep (words : PreparedLoadWords) :
    steinerUnaryThinPreparedLoadStepMachine.step (preparedLoadCfg (some .mark) words) =
      some (preparedLoadCfg (some (.move .feedCut)) {words with live := preparedLoadMark::words.live}) := by
  change some (⟨some (.move .feedCut),preparedLoadInitial,Function.update (preparedLoadTapes words)
    (preparedLoadSlot .live) (preparedLoadMark::words.live)⟩ : steinerUnaryThinPreparedLoadStepMachine.Cfg) = _
  rw [preparedLoadTapeWrite]
  rfl

private def preparedLoadNoCut (base table : List PreparedLoadSymbol) :
    PreparedLoadRun (preparedLoadCfg (some .inspect) (preparedLoadHeld base table))
      (haltList steinerUnaryThinPreparedLoadStepMachine []) (base.length+table.length+3) := by
  have inspect := preparedLoadOne (preparedLoadInspectNone base table)
  have dropBase := preparedLoadMove .dropBase base.reverse {table := table.reverse}
  have dropTable := preparedLoadMove .dropTable table.reverse {}
  simp only [preparedLoadSource,preparedLoadDestination,preparedLoadAfter,preparedLoadPut,
    preparedLoadPrepend,List.foldl_nil,List.length_reverse] at dropBase dropTable
  rw [preparedLoadHalt]
  apply preparedLoadWithin (preparedLoadThen (preparedLoadThen inspect dropBase) dropTable)
  omega

private def preparedLoadFeedCut (base table cut : List PreparedLoadSymbol) :
    PreparedLoadRun (preparedLoadCfg (some .inspect) {preparedLoadHeld base table with live := preparedLoadMark::cut})
      (preparedLoadCfg (some preparedLoadUpdateStart) {live := base++(cut++preparedLoadMark::table)})
      (base.length+table.length+2*cut.length+6) := by
  let held := preparedLoadHeld base table
  have inspect := preparedLoadOne (preparedLoadInspectSome base table cut)
  have park := preparedLoadMove .parkCut cut held
  have feedTable := preparedLoadMove .feedTable table.reverse {base := base.reverse,cut := cut.reverse}
  have addMark := preparedLoadOne (preparedLoadMarkStep {base := base.reverse,cut := cut.reverse,live := table})
  have feedCut := preparedLoadMove .feedCut cut.reverse {base := base.reverse,live := preparedLoadMark::table}
  have feedBase := preparedLoadMove .feedBase base.reverse {live := cut++preparedLoadMark::table}
  simp only [held,preparedLoadHeld,preparedLoadSource,preparedLoadDestination,preparedLoadAfter,preparedLoadPut,
    preparedLoadGet,preparedLoadPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse]
    at park feedTable feedCut feedBase
  apply preparedLoadWithin (preparedLoadThen (preparedLoadThen (preparedLoadThen (preparedLoadThen
    (preparedLoadThen inspect park) feedTable) addMark) feedCut) feedBase)
  omega

private theorem preparedLoadStampStep (table : List PreparedLoadSymbol) :
    steinerUnaryThinPreparedLoadStepMachine.step (preparedLoadCfg (some .stamp) {answer := table}) =
      some (haltList steinerUnaryThinPreparedLoadStepMachine (preparedLoadMark::table)) := by
  rw [preparedLoadHalt]
  change some (⟨none,preparedLoadInitial,Function.update (preparedLoadTapes {answer := table})
    (preparedLoadSlot .answer) (preparedLoadMark::table)⟩ : steinerUnaryThinPreparedLoadStepMachine.Cfg) = _
  rw [preparedLoadTapeWrite]
  rfl

private noncomputable def preparedLoadRunUpdate {input output : List PreparedLoadSymbol} {time : ℕ}
    (run : TM2OutputsInTime PreparedLoadUpdate input (some output) time) :
    PreparedLoadRun (preparedLoadCfg (some preparedLoadUpdateStart) {live := input})
      (haltList steinerUnaryThinPreparedLoadStepMachine (preparedLoadMark::output)) (time+1) := by
  have below (i : Fin 16) : (preparedLoadUpdateSlots i).val < 50 := i.isLt.trans_le (by decide)
  have first := preparedLoadBoundary preparedLoadUpdateSlots below preparedLoadUpdateTag rfl .stamp preparedLoadUpdateStart
    [] [] 0 .live rfl input (initList PreparedLoadUpdate input) rfl rfl (fun _ => rfl)
  have last := preparedLoadBoundary preparedLoadUpdateSlots below preparedLoadUpdateTag rfl .stamp .stamp
    [] [] 3 .answer rfl output (haltList PreparedLoadUpdate output) rfl rfl (fun _ => rfl)
  have lifted := preparedLoadMountRun preparedLoadUpdateSlots preparedLoadUpdateTag .stamp (preparedLoadHeld [] [])
    PreparedLoadUpdate.m preparedLoadUpdateCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact preparedLoadThen lifted (preparedLoadOne (preparedLoadStampStep output))

private theorem preparedLoadEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- Both subroutines fit the original frame size, and all additional scans are linear. -/
noncomputable def steinerUnaryThinPreparedLoadStepTime (size : ℕ) : ℕ :=
  steinerUnaryThinPreparedSeparatorMachine_polytime.time.eval size+
    steinerUnaryThinCutLoadUpdateMachine_polytime.time.eval size+2*size+8

/-- Execute one prepared separator and return the exact optional new load table. -/
noncomputable def steinerUnaryThinPreparedLoadStepMachine_run {n : ℕ} (active keys : List (Fin n × Fin n))
    (cells : List (List Bool)) (ceiling : List Bool) (source target : Fin n) (supply : ℕ) :
    let input := encodeSteinerUnaryThinPreparedLoadStep active keys cells ceiling source target supply
    TM2OutputsInTime steinerUnaryThinPreparedLoadStepMachine input
      (some (steinerUnaryThinPreparedLoadStepAnswer active keys cells ceiling source target supply))
      (steinerUnaryThinPreparedLoadStepTime input.length) := by
  let B := preparedLoadFactor n
  let T := (encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol
  let S := encodeSteinerUnaryThinPreparedSeparator active keys cells ceiling source target supply
  let O := steinerUnaryThinPreparedSeparatorAnswer active keys cells ceiling source target supply
  let I := encodeSteinerUnaryThinPreparedLoadStep active keys cells ceiling source target supply
  let X := I.length
  let p := steinerUnaryThinPreparedSeparatorMachine_polytime.time
  let q := steinerUnaryThinCutLoadUpdateMachine_polytime.time
  have frame : X = B.length+T.length+1+S.length := by
    change (B++(T++preparedLoadDivider::S)).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have requestFits : S.length ≤ X := by omega
  have sepEval := preparedLoadEvalMono p requestFits
  change p.eval S.length ≤ p.eval X at sepEval
  have prep := preparedLoadPrepare n T S (preparedLoadTableSafe cells)
  let request : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List (List Bool) × List Bool × Fin n × Fin n × ℕ :=
    ⟨n,active,keys,cells,ceiling,source,target,supply⟩
  have separate : TM2OutputsInTime PreparedLoadSeparate S (some O) (p.eval S.length) := by
    simpa only [steinerUnaryThinPreparedSeparatorMachine_polytime,Equiv.refl,List.map_id_fun,id_eq,request,p,S,O] using
      steinerUnaryThinPreparedSeparatorMachine_polytime.outputsFun request
  have inspect := preparedLoadRunSeparator B T separate
  have rawOutput := steinerUnaryThinPreparedSeparatorAnswer_rows active keys cells ceiling source target supply
  change O = _ at rawOutput
  change TM2OutputsInTime steinerUnaryThinPreparedLoadStepMachine I
    (some (steinerUnaryThinPreparedLoadStepAnswer active keys cells ceiling source target supply))
    (steinerUnaryThinPreparedLoadStepTime X)
  cases reported : steinerThinPreparedSeparatorRows active keys cells ceiling source target supply with
  | none =>
    rw [reported] at rawOutput
    rw [rawOutput] at inspect
    have noneAnswer : steinerUnaryThinPreparedLoadStepAnswer active keys cells ceiling source target supply = [] := by
      simp only [steinerUnaryThinPreparedLoadStepAnswer,steinerThinPreparedLoadStep,reported,Option.map_none,
        encodeSteinerUnaryThinPreparedLoadResult]
    rw [noneAnswer]
    apply preparedLoadWithin (preparedLoadThen (preparedLoadThen prep inspect) (preparedLoadNoCut B T))
    change B.length+T.length+1+p.eval S.length+(B.length+T.length+3) ≤ p.eval X+q.eval X+2*X+8
    omega
  | some cut =>
    rw [reported] at rawOutput
    rw [rawOutput] at inspect
    let K := encodeSteinerUnaryCutRowStream cut
    let U := encodeSteinerUnaryThinCutLoadUpdate n cut cells
    let V := steinerUnaryThinCutLoadUpdateAnswer n cut cells
    have sub := preparedLoadCutSublist active keys cells ceiling source target supply cut reported
    have cutFits : K.length ≤ S.length := (preparedLoadStreamSublist sub).length_le.trans
      (preparedLoadRequestLength active keys cells ceiling source target supply)
    have command : U = B++(K++preparedLoadMark::T) := rfl
    have commandSize : U.length = B.length+K.length+1+T.length := by
      rw [command]
      simp only [List.length_append,List.length_cons]
      omega
    have commandFits : U.length ≤ X := by omega
    have updEval := preparedLoadEvalMono q commandFits
    change q.eval U.length ≤ q.eval X at updEval
    let updateRequest : Σ n : ℕ, ℕ × List (Fin n × Fin n) × List (List Bool) := ⟨n,n,cut,cells⟩
    have update : TM2OutputsInTime PreparedLoadUpdate U (some V) (q.eval U.length) := by
      simpa only [steinerUnaryThinCutLoadUpdateMachine_polytime,Equiv.refl,List.map_id_fun,id_eq,updateRequest,q,U,V] using
        steinerUnaryThinCutLoadUpdateMachine_polytime.outputsFun updateRequest
    have feed := preparedLoadFeedCut B T K
    rw [← command] at feed
    have final : steinerUnaryThinPreparedLoadStepAnswer active keys cells ceiling source target supply =
        preparedLoadMark::V := by
      simp only [steinerUnaryThinPreparedLoadStepAnswer,steinerThinPreparedLoadStep,reported,Option.map_some,
        encodeSteinerUnaryThinPreparedLoadResult,V,steinerUnaryThinCutLoadUpdateAnswer]
    rw [final]
    apply preparedLoadWithin (preparedLoadThen (preparedLoadThen (preparedLoadThen prep inspect) feed)
      (preparedLoadRunUpdate update))
    change B.length+T.length+1+p.eval S.length+(B.length+T.length+2*K.length+6)+(q.eval U.length+1) ≤
      p.eval X+q.eval X+2*X+8
    omega

/-- The full step has one uniform polynomial in the supplied frame size. -/
noncomputable def steinerUnaryThinPreparedLoadStepMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List (List Bool) × List Bool × Fin n × Fin n × ℕ =>
        match input with
        | ⟨_,active,keys,cells,ceiling,source,target,supply⟩ =>
          encodeSteinerUnaryThinPreparedLoadStep active keys cells ceiling source target supply)
      id (fun input => match input with
        | ⟨_,active,keys,cells,ceiling,source,target,supply⟩ =>
          steinerUnaryThinPreparedLoadStepAnswer active keys cells ceiling source target supply) where
  tm := steinerUnaryThinPreparedLoadStepMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryThinPreparedSeparatorMachine_polytime.time+steinerUnaryThinCutLoadUpdateMachine_polytime.time+
    Polynomial.C 2*Polynomial.X+Polynomial.C 8
  outputsFun input := by
    rcases input with ⟨n,active,keys,cells,ceiling,source,target,supply⟩
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryThinPreparedLoadStepTime] using
      steinerUnaryThinPreparedLoadStepMachine_run active keys cells ceiling source target supply

end OnlineReachabilityPreservers
