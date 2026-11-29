import OnlineReachabilityPreservers.SteinerUnaryCutRowsMachine
import OnlineReachabilityPreservers.SteinerUnaryThinRoundingRowMachine

/-! Preserve the original arc key precisely when its supplied sample passes rounding. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RoundPacketSymbol := SteinerGraphSeedStartSymbol
private def roundPacketTally : RoundPacketSymbol := steinerGraphSeedWordSymbol (some true)
private def roundPacketFalse : RoundPacketSymbol := steinerGraphSeedWordSymbol (some false)
private def roundPacketEnd : RoundPacketSymbol := steinerGraphSeedWordSymbol none
private def roundPacketMark : RoundPacketSymbol := Sum.inl ()
private abbrev roundPacketTallies (n : ℕ) : List RoundPacketSymbol := List.replicate n roundPacketTally
private def roundPacketKey (n : ℕ) : List RoundPacketSymbol := roundPacketTallies n++[roundPacketEnd]
private def roundPacketFactor (n : ℕ) : List RoundPacketSymbol := roundPacketTallies n++[roundPacketFalse]
private def roundPacketDigits (bits : List Bool) : List RoundPacketSymbol :=
  bits.map (steinerGraphSeedWordSymbol ∘ some)
private def roundPacketCells (cells : List (List Bool)) : List RoundPacketSymbol :=
  (encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol

/-- Each sample record retains the original two unary endpoint words. -/
def encodeSteinerUnaryThinRoundingSample {n : ℕ} (arc : Fin n × Fin n) (sample : List Bool) : List RoundPacketSymbol :=
  encodeSteinerUnaryCutRowStream [arc]++(roundPacketDigits sample++[roundPacketMark])

/-- The row-major base, comparison factor, and current table are shared between sample queries. -/
def encodeSteinerUnaryThinRoundingShared (base : ℕ) (factor : List Bool) (cells : List (List Bool)) :
    List RoundPacketSymbol :=
  roundPacketFactor base++(roundPacketDigits factor++roundPacketMark::roundPacketCells cells)

/-- A sample record immediately precedes the shared native frame. -/
def encodeSteinerUnaryThinRoundingPacket {n : ℕ} (arc : Fin n × Fin n) (sample factor : List Bool)
    (cells : List (List Bool)) : List RoundPacketSymbol :=
  encodeSteinerUnaryThinRoundingSample arc sample++encodeSteinerUnaryThinRoundingShared n factor cells

/-- Keep exactly the original arc word when this sample qualifies. -/
def steinerUnaryThinRoundingPacketAnswer {n : ℕ} (arc : Fin n × Fin n) (sample factor : List Bool)
    (cells : List (List Bool)) : List RoundPacketSymbol :=
  if steinerThinRoundingRowDecision cells n arc.1.val arc.2.val sample factor
  then encodeSteinerUnaryCutRowStream [arc] else []

theorem steinerUnaryThinRoundingPacketAnswer_length_le {n : ℕ} (arc : Fin n × Fin n) (sample factor : List Bool)
    (cells : List (List Bool)) :
    (steinerUnaryThinRoundingPacketAnswer arc sample factor cells).length ≤
      (encodeSteinerUnaryThinRoundingSample arc sample).length := by
  unfold steinerUnaryThinRoundingPacketAnswer
  split
  · simp [encodeSteinerUnaryThinRoundingSample]
  · exact Nat.zero_le _

private theorem roundPacketArcKey {n : ℕ} (arc : Fin n × Fin n) :
    encodeSteinerUnaryCutRowStream [arc] = roundPacketKey arc.1.val++roundPacketKey arc.2.val := by
  change (encodeSteinerUnaryArcRows [(arc.1.val,arc.2.val)]).map steinerGraphSeedWordSymbol = _
  rw [encodeSteinerUnaryArcRows_cons]
  simp only [encodeSteinerUnaryArcRows,List.flatMap_nil,List.map_append,List.map_cons,List.map_replicate,
    roundPacketTally,roundPacketTallies,roundPacketEnd,roundPacketKey,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private theorem roundPacketRequest (base row column : ℕ) (factor sample : List Bool) (cells : List (List Bool)) :
    encodeSteinerUnaryThinRoundingRow cells base row column sample factor =
      roundPacketDigits factor++roundPacketMark::(roundPacketDigits sample++roundPacketMark::
        (roundPacketFactor base++(roundPacketFactor row++roundPacketEnd::(roundPacketKey column++roundPacketCells cells)))) := by
  change roundPacketDigits factor++roundPacketMark::(roundPacketDigits sample++roundPacketMark::
    ((((List.replicate base true++[false])++((List.replicate row true++[false])++[])).map some++
      none::(List.replicate column (some true)++none::encodeSteinerUnaryBitCells cells)).map steinerGraphSeedWordSymbol)) = _
  simp only [roundPacketFactor,roundPacketTallies,roundPacketTally,roundPacketFalse,roundPacketKey,roundPacketEnd,
    roundPacketCells,List.append_nil,List.map_append,List.map_cons,List.map_nil,List.map_replicate,
    List.append_assoc,List.cons_append,List.nil_append]

private theorem roundPacketDigitsSafe (bits : List Bool) : ∀ s ∈ roundPacketDigits bits, s ≠ roundPacketMark := by
  intro s present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private abbrev RoundPacketChild := steinerUnaryThinRoundingRowMachine
private instance : Fintype RoundPacketChild.Λ := RoundPacketChild.ΛFin
private instance : Fintype RoundPacketChild.σ := RoundPacketChild.σFin

private inductive RoundPacketMove where
  | parkCells | feedCells | feedColumn | feedRow | feedBase | feedSample | feedFactor | keepKey | dropKey
  deriving DecidableEq

private instance : Fintype RoundPacketMove where
  elems := {.parkCells,.feedCells,.feedColumn,.feedRow,.feedBase,.feedSample,.feedFactor,.keepKey,.dropKey}
  complete := by intro part; cases part <;> simp

private inductive RoundPacketField where
  | first | second | sample | base | factor
  deriving DecidableEq

private instance : Fintype RoundPacketField where
  elems := {.first,.second,.sample,.base,.factor}
  complete := by intro f; cases f <;> simp

private inductive RoundPacketDivider where
  | address | sample | factor
  deriving DecidableEq

private instance : Fintype RoundPacketDivider where
  elems := {.address,.sample,.factor}
  complete := by intro d; cases d <;> simp

private inductive RoundPacketLabel where
  | field (field : RoundPacketField) | move (part : RoundPacketMove) | insert (divider : RoundPacketDivider) | inspect
  | child (label : RoundPacketChild.Λ)
  deriving Fintype

private inductive RoundPacketPort where
  | live | row | column | sample | base | factor | cells | key
  deriving DecidableEq

private def roundPacketSlot : RoundPacketPort → Fin 19
  | .live => 0
  | .row => 12
  | .column => 13
  | .sample => 14
  | .base => 15
  | .factor => 16
  | .cells => 17
  | .key => 18

private abbrev RoundPacketRegister := Option RoundPacketSymbol × RoundPacketChild.σ
private abbrev RoundPacketCode := StackMachineTag.Program (Fin 19) RoundPacketSymbol RoundPacketLabel RoundPacketRegister

private def roundPacketInitial : RoundPacketRegister := (none,RoundPacketChild.initialState)
private def roundPacketNext (label : RoundPacketLabel) : RoundPacketCode :=
  load (fun _ => roundPacketInitial) (goto fun _ => label)
private def roundPacketStop : RoundPacketCode := load (fun _ => roundPacketInitial) halt
private def roundPacketPop (port : RoundPacketPort) (rest : RoundPacketCode) : RoundPacketCode :=
  pop (roundPacketSlot port) (fun _ s => (s,RoundPacketChild.initialState)) rest
private def roundPacketKeep (ports : List RoundPacketPort) (rest : RoundPacketCode) : RoundPacketCode :=
  ports.foldr (fun port code => push (roundPacketSlot port) (fun r => r.1.getD roundPacketMark) code) rest
private def roundPacketEndFields (fields : List (RoundPacketPort × RoundPacketSymbol)) (rest : RoundPacketCode) :
    RoundPacketCode :=
  fields.foldr (fun cell code => push (roundPacketSlot cell.1) (fun _ => cell.2) code) rest

private def roundPacketChildStart : RoundPacketLabel := .child RoundPacketChild.main

private def roundPacketFieldMore : RoundPacketField → List RoundPacketPort
  | .first => [.row,.key]
  | .second => [.column,.key]
  | .sample => [.sample]
  | .base => [.base]
  | .factor => [.factor]

private def roundPacketFieldEnds : RoundPacketField → List (RoundPacketPort × RoundPacketSymbol)
  | .first => [(.row,roundPacketFalse),(.key,roundPacketEnd)]
  | .second => [(.column,roundPacketEnd),(.key,roundPacketEnd)]
  | .base => [(.base,roundPacketFalse)]
  | .sample | .factor => []

private def roundPacketFieldToken : RoundPacketField → RoundPacketSymbol
  | .first | .second => roundPacketEnd
  | .base => roundPacketFalse
  | .sample | .factor => roundPacketMark

private def roundPacketFieldAfter : RoundPacketField → RoundPacketLabel
  | .first => .field .second
  | .second => .field .sample
  | .sample => .field .base
  | .base => .field .factor
  | .factor => .move .parkCells

private def roundPacketSource : RoundPacketMove → RoundPacketPort
  | .parkCells => .live
  | .feedCells => .cells
  | .feedColumn => .column
  | .feedRow => .row
  | .feedBase => .base
  | .feedSample => .sample
  | .feedFactor => .factor
  | .keepKey | .dropKey => .key

private def roundPacketDestination : RoundPacketMove → List RoundPacketPort
  | .parkCells => [.cells]
  | .dropKey => []
  | _ => [.live]

private def roundPacketAfter : RoundPacketMove → Option RoundPacketLabel
  | .parkCells => some (.move .feedCells)
  | .feedCells => some (.move .feedColumn)
  | .feedColumn => some (.insert .address)
  | .feedRow => some (.move .feedBase)
  | .feedBase => some (.insert .sample)
  | .feedSample => some (.insert .factor)
  | .feedFactor => some roundPacketChildStart
  | .keepKey | .dropKey => none

private def roundPacketDividerSymbol : RoundPacketDivider → RoundPacketSymbol
  | .address => roundPacketEnd
  | .sample | .factor => roundPacketMark

private def roundPacketDividerAfter : RoundPacketDivider → RoundPacketLabel
  | .address => .move .feedRow
  | .sample => .move .feedSample
  | .factor => .move .feedFactor

private def roundPacketChildTag :
    StackMachineTag RoundPacketSymbol RoundPacketSymbol RoundPacketChild.Λ RoundPacketLabel
      RoundPacketChild.σ RoundPacketRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundPacketChildSlots : Fin 12 ↪ Fin 19 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 19 → ℕ) same)

private def roundPacketChildCode : RoundPacketLabel →
    StackMachineTag.Program (Fin 12) RoundPacketSymbol RoundPacketLabel RoundPacketRegister
  | .child label => roundPacketChildTag.returningStatement .inspect (RoundPacketChild.m label)
  | _ => halt

private def roundPacketProgram : RoundPacketLabel → RoundPacketCode
  | .field field => roundPacketPop .live <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some (roundPacketFieldToken field)))
          (roundPacketEndFields (roundPacketFieldEnds field) (roundPacketNext (roundPacketFieldAfter field)))
          (roundPacketKeep (roundPacketFieldMore field) (roundPacketNext (.field field))))
        roundPacketStop
  | .move part => roundPacketPop (roundPacketSource part) <|
      branch (fun r => r.1.isSome) (roundPacketKeep (roundPacketDestination part) (roundPacketNext (.move part)))
        ((roundPacketAfter part).elim roundPacketStop roundPacketNext)
  | .insert divider => push (roundPacketSlot .live) (fun _ => roundPacketDividerSymbol divider)
      (roundPacketNext (roundPacketDividerAfter divider))
  | .inspect => roundPacketPop .live <|
      branch (fun r => decide (r.1 = some roundPacketTally))
        (roundPacketNext (.move .keepKey)) (roundPacketNext (.move .dropKey))
  | .child label => StackIndexEmbedding.statement roundPacketChildSlots (roundPacketChildCode (.child label))

/-- Prepare one row query and copy the original key on a true result. -/
abbrev steinerUnaryThinRoundingPacketMachine : FinTM2 where
  K := Fin 19
  k₀ := 0
  k₁ := 0
  Γ _ := RoundPacketSymbol
  Λ := RoundPacketLabel
  main := .field .first
  σ := RoundPacketRegister
  initialState := roundPacketInitial
  m := roundPacketProgram

@[ext]
private structure RoundPacketWords where
  live : List RoundPacketSymbol := []
  row : List RoundPacketSymbol := []
  column : List RoundPacketSymbol := []
  sample : List RoundPacketSymbol := []
  base : List RoundPacketSymbol := []
  factor : List RoundPacketSymbol := []
  cells : List RoundPacketSymbol := []
  key : List RoundPacketSymbol := []

private def roundPacketGet (words : RoundPacketWords) : RoundPacketPort → List RoundPacketSymbol
  | .live => words.live
  | .row => words.row
  | .column => words.column
  | .sample => words.sample
  | .base => words.base
  | .factor => words.factor
  | .cells => words.cells
  | .key => words.key

private def roundPacketPut (words : RoundPacketWords) (port : RoundPacketPort)
    (word : List RoundPacketSymbol) : RoundPacketWords :=
  match port with
  | .live => {words with live := word}
  | .row => {words with row := word}
  | .column => {words with column := word}
  | .sample => {words with sample := word}
  | .base => {words with base := word}
  | .factor => {words with factor := word}
  | .cells => {words with cells := word}
  | .key => {words with key := word}

private def roundPacketTapes (words : RoundPacketWords) (i : Fin 19) : List RoundPacketSymbol :=
  if i = 0 then words.live else if i = 12 then words.row else if i = 13 then words.column
  else if i = 14 then words.sample else if i = 15 then words.base else if i = 16 then words.factor
  else if i = 17 then words.cells else if i = 18 then words.key else []

private def roundPacketCfg (label : Option RoundPacketLabel) (words : RoundPacketWords) : steinerUnaryThinRoundingPacketMachine.Cfg :=
  ⟨label,roundPacketInitial,roundPacketTapes words⟩

private abbrev RoundPacketRun (a b : steinerUnaryThinRoundingPacketMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinRoundingPacketMachine.step a (some b) time

private def roundPacketOne {a b : steinerUnaryThinRoundingPacketMachine.Cfg}
    (step : steinerUnaryThinRoundingPacketMachine.step a = some b) : RoundPacketRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def roundPacketThen {a b c : steinerUnaryThinRoundingPacketMachine.Cfg} {x y : ℕ}
    (first : RoundPacketRun a b x) (second : RoundPacketRun b c y) : RoundPacketRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def roundPacketWithin {a b : steinerUnaryThinRoundingPacketMachine.Cfg} {x y : ℕ}
    (run : RoundPacketRun a b x) (fits : x ≤ y) : RoundPacketRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem roundPacketTapeRead (words : RoundPacketWords) (port : RoundPacketPort) :
    roundPacketTapes words (roundPacketSlot port) = roundPacketGet words port := by
  cases port <;> rfl

private theorem roundPacketTapeWrite (words : RoundPacketWords) (port : RoundPacketPort) (data : List RoundPacketSymbol) :
    Function.update (roundPacketTapes words) (roundPacketSlot port) data =
      roundPacketTapes (roundPacketPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem roundPacketGetPut (words : RoundPacketWords) (port read : RoundPacketPort) (data : List RoundPacketSymbol) :
    roundPacketGet (roundPacketPut words port data) read = if read = port then data else roundPacketGet words read := by
  cases port <;> cases read <;> rfl

private theorem roundPacketPutPut (words : RoundPacketWords) (port : RoundPacketPort)
    (first second : List RoundPacketSymbol) :
    roundPacketPut (roundPacketPut words port first) port second = roundPacketPut words port second := by
  cases port <;> rfl

private theorem roundPacketWordsEq {a b : RoundPacketWords} (equal : ∀ port, roundPacketGet a port = roundPacketGet b port) :
    a = b :=
  RoundPacketWords.ext
    (equal .live) (equal .row) (equal .column) (equal .sample) (equal .base) (equal .factor) (equal .cells) (equal .key)

private def roundPacketPrepend (ports : List RoundPacketPort) (data : List RoundPacketSymbol)
    (words : RoundPacketWords) : RoundPacketWords :=
  ports.foldl (fun ws port => roundPacketPut ws port (data++roundPacketGet ws port)) words

private theorem roundPacketPrependRead (ports : List RoundPacketPort) (unique : ports.Nodup)
    (data : List RoundPacketSymbol) (words : RoundPacketWords) (port : RoundPacketPort) :
    roundPacketGet (roundPacketPrepend ports data words) port =
      if port ∈ ports then data++roundPacketGet words port else roundPacketGet words port := by
  induction ports generalizing words with
  | nil => simp [roundPacketPrepend]
  | cons first rest ih =>
    let next := roundPacketPut words first (data++roundPacketGet words first)
    have separate := List.nodup_cons.mp unique
    change roundPacketGet (roundPacketPrepend rest data next) port =
      if port ∈ first::rest then data++roundPacketGet words port else roundPacketGet words port
    rw [ih separate.2,roundPacketGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem roundPacketPrependEmpty (ports : List RoundPacketPort) (unique : ports.Nodup) (words : RoundPacketWords) :
    roundPacketPrepend ports [] words = words := by
  apply roundPacketWordsEq
  intro port
  simp only [roundPacketPrependRead ports unique,List.nil_append,ite_self]

private theorem roundPacketPrependAppend (ports : List RoundPacketPort) (unique : ports.Nodup)
    (first second : List RoundPacketSymbol) (words : RoundPacketWords) :
    roundPacketPrepend ports first (roundPacketPrepend ports second words) = roundPacketPrepend ports (first++second) words := by
  apply roundPacketWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [roundPacketPrependRead ports unique,present,List.append_assoc]

private theorem roundPacketPrependWrite (ports : List RoundPacketPort) (unique : ports.Nodup)
    (part : RoundPacketPort) (apart : part ∉ ports) (prefixWord data : List RoundPacketSymbol) (words : RoundPacketWords) :
    roundPacketPrepend ports prefixWord (roundPacketPut words part data) =
      roundPacketPut (roundPacketPrepend ports prefixWord words) part data := by
  apply roundPacketWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [roundPacketPrependRead ports unique,roundPacketGetPut,apart]
  · simp [roundPacketPrependRead ports unique,roundPacketGetPut,same]

private theorem roundPacketKeepStepAux (ports : List RoundPacketPort) (symbol : RoundPacketSymbol)
    (rest : RoundPacketCode) (words : RoundPacketWords) :
    TM2.stepAux (roundPacketKeep ports rest)
        (some symbol,RoundPacketChild.initialState)
        (roundPacketTapes words) =
      TM2.stepAux rest
        (some symbol,RoundPacketChild.initialState)
        (roundPacketTapes (roundPacketPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (roundPacketKeep ports rest) _ (Function.update (roundPacketTapes words) (roundPacketSlot port)
        (symbol::roundPacketTapes words (roundPacketSlot port))) = _
    rw [roundPacketTapeRead,roundPacketTapeWrite]
    exact ih _

private theorem roundPacketMoveUnique (part : RoundPacketMove) : (roundPacketDestination part).Nodup := by
  cases part <;> decide +revert

private theorem roundPacketMoveApart (part : RoundPacketMove) : roundPacketSource part ∉ roundPacketDestination part := by
  cases part <;> decide +revert

private theorem roundPacketMoveOne (part : RoundPacketMove) (symbol : RoundPacketSymbol) (tail : List RoundPacketSymbol)
    (words : RoundPacketWords) :
    steinerUnaryThinRoundingPacketMachine.step
      (roundPacketCfg (some (.move part)) (roundPacketPut words (roundPacketSource part) (symbol::tail))) =
      some (roundPacketCfg (some (.move part))
        (roundPacketPut (roundPacketPrepend (roundPacketDestination part) [symbol] words) (roundPacketSource part) tail)) := by
  change some (TM2.stepAux (roundPacketProgram (.move part)) roundPacketInitial
    (roundPacketTapes (roundPacketPut words (roundPacketSource part) (symbol::tail)))) = _
  simp only [roundPacketProgram,roundPacketPop,TM2.stepAux,roundPacketTapeRead,roundPacketGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,roundPacketTapeWrite,roundPacketPutPut]
  rw [roundPacketKeepStepAux,roundPacketPrependWrite _ (roundPacketMoveUnique part) _ (roundPacketMoveApart part)]
  rfl

private theorem roundPacketMoveLast (part : RoundPacketMove) (words : RoundPacketWords) :
    steinerUnaryThinRoundingPacketMachine.step
      (roundPacketCfg (some (.move part)) (roundPacketPut words (roundPacketSource part) [])) =
      some (roundPacketCfg (roundPacketAfter part) (roundPacketPut words (roundPacketSource part) [])) := by
  change some (TM2.stepAux (roundPacketProgram (.move part)) roundPacketInitial
    (roundPacketTapes (roundPacketPut words (roundPacketSource part) []))) = _
  simp only [roundPacketProgram,roundPacketPop,TM2.stepAux,roundPacketTapeRead,roundPacketGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,roundPacketTapeWrite,roundPacketPutPut]
  cases roundPacketAfter part <;> rfl

private def roundPacketMove (part : RoundPacketMove) (word : List RoundPacketSymbol) (words : RoundPacketWords) :
    RoundPacketRun (roundPacketCfg (some (.move part)) (roundPacketPut words (roundPacketSource part) word))
      (roundPacketCfg (roundPacketAfter part) (roundPacketPut
        (roundPacketPrepend (roundPacketDestination part) word.reverse words) (roundPacketSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,roundPacketPrependEmpty _ (roundPacketMoveUnique part)]
    exact roundPacketOne (roundPacketMoveLast part words)
  | cons symbol word ih =>
    have first := roundPacketOne (roundPacketMoveOne part symbol word words)
    have all := roundPacketThen first (ih (roundPacketPrepend (roundPacketDestination part) [symbol] words))
    rw [roundPacketPrependAppend _ (roundPacketMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem roundPacketMoreUnique (field : RoundPacketField) : (roundPacketFieldMore field).Nodup := by
  cases field <;> decide

private theorem roundPacketMoreApart (field : RoundPacketField) : .live ∉ roundPacketFieldMore field := by
  cases field <;> decide

private theorem roundPacketReadOne (field : RoundPacketField) (symbol : RoundPacketSymbol) (remaining : List RoundPacketSymbol)
    (words : RoundPacketWords) (different : symbol ≠ roundPacketFieldToken field) :
    steinerUnaryThinRoundingPacketMachine.step
      (roundPacketCfg (some (.field field)) (roundPacketPut words .live (symbol::remaining))) =
      some (roundPacketCfg (some (.field field))
        (roundPacketPut (roundPacketPrepend (roundPacketFieldMore field) [symbol] words) .live remaining)) := by
  change some (TM2.stepAux (roundPacketProgram (.field field)) roundPacketInitial (roundPacketTapes
    (roundPacketPut words .live (symbol::remaining)))) = _
  simp only [roundPacketProgram,roundPacketPop,TM2.stepAux,roundPacketTapeRead,roundPacketGetPut,ite_true,roundPacketTapeWrite,
    roundPacketPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
    Option.some.injEq,different,decide_false,Bool.cond_false]
  rw [roundPacketKeepStepAux,roundPacketPrependWrite _ (roundPacketMoreUnique field) _ (roundPacketMoreApart field)]
  rfl

private theorem roundPacketInit (word : List RoundPacketSymbol) :
    initList steinerUnaryThinRoundingPacketMachine word = roundPacketCfg (some (.field .first)) {live := word} := by
  apply congrArg (fun stk : Fin 19 → List RoundPacketSymbol =>
    (⟨some (.field .first),roundPacketInitial,stk⟩ : steinerUnaryThinRoundingPacketMachine.Cfg))
  funext i
  simp [steinerUnaryThinRoundingPacketMachine,roundPacketTapes]

private theorem roundPacketHalt (word : List RoundPacketSymbol) :
    haltList steinerUnaryThinRoundingPacketMachine word = roundPacketCfg none {live := word} := by
  apply congrArg (fun stk : Fin 19 → List RoundPacketSymbol =>
    (⟨none,roundPacketInitial,stk⟩ : steinerUnaryThinRoundingPacketMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def roundPacketFinishWords (fields : List (RoundPacketPort × RoundPacketSymbol)) (words : RoundPacketWords) :
    RoundPacketWords :=
  fields.foldl (fun state (port,symbol) => roundPacketPut state port (symbol::roundPacketGet state port)) words

private theorem roundPacketEndFieldsStep (fields : List (RoundPacketPort × RoundPacketSymbol))
    (rest : RoundPacketCode) (state : RoundPacketRegister) (words : RoundPacketWords) :
    TM2.stepAux (roundPacketEndFields fields rest) state (roundPacketTapes words) =
      TM2.stepAux rest state (roundPacketTapes (roundPacketFinishWords fields words)) := by
  induction fields generalizing words with
  | nil => rfl
  | cons field fields ih =>
    obtain ⟨port,symbol⟩ := field
    change TM2.stepAux (roundPacketEndFields fields rest) state
      (Function.update (roundPacketTapes words) (roundPacketSlot port)
        (symbol::roundPacketTapes words (roundPacketSlot port))) = _
    rw [roundPacketTapeRead,roundPacketTapeWrite]
    exact ih _

private theorem roundPacketReadLast (field : RoundPacketField) (remaining : List RoundPacketSymbol) (words : RoundPacketWords) :
    steinerUnaryThinRoundingPacketMachine.step (roundPacketCfg (some (.field field))
      (roundPacketPut words .live (roundPacketFieldToken field::remaining))) =
      some (roundPacketCfg (some (roundPacketFieldAfter field))
        (roundPacketFinishWords (roundPacketFieldEnds field) (roundPacketPut words .live remaining))) := by
  change some (TM2.stepAux (roundPacketProgram (.field field)) roundPacketInitial (roundPacketTapes
    (roundPacketPut words .live (roundPacketFieldToken field::remaining)))) = _
  simp only [roundPacketProgram,roundPacketPop,TM2.stepAux,roundPacketTapeRead,roundPacketGetPut,ite_true,roundPacketTapeWrite,
    roundPacketPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,decide_true,Bool.cond_true]
  rw [roundPacketEndFieldsStep]
  rfl

private def roundPacketScan (field : RoundPacketField) (data remaining : List RoundPacketSymbol) (words : RoundPacketWords)
    (noEnd : ∀ s ∈ data, s ≠ roundPacketFieldToken field) :
    RoundPacketRun (roundPacketCfg (some (.field field))
        (roundPacketPut words .live (data++roundPacketFieldToken field::remaining)))
      (roundPacketCfg (some (roundPacketFieldAfter field)) (roundPacketFinishWords (roundPacketFieldEnds field)
        (roundPacketPut (roundPacketPrepend (roundPacketFieldMore field) data.reverse words) .live remaining)))
      (data.length+1) := by
  induction data generalizing words with
  | nil =>
    rw [List.reverse_nil,roundPacketPrependEmpty _ (roundPacketMoreUnique field)]
    exact roundPacketOne (roundPacketReadLast field remaining words)
  | cons symbol data ih =>
    have one := roundPacketOne (roundPacketReadOne field symbol (data++roundPacketFieldToken field::remaining) words
      (noEnd symbol List.mem_cons_self))
    have tail := ih (roundPacketPrepend (roundPacketFieldMore field) [symbol] words)
      (fun other present => noEnd other (List.mem_cons_of_mem _ present))
    have all := roundPacketThen one tail
    rw [roundPacketPrependAppend _ (roundPacketMoreUnique field)] at all
    simpa only [List.reverse_cons,List.length_cons,List.cons_append,Nat.add_comm] using all

private theorem roundPacketTallySafe (symbol : RoundPacketSymbol) (different : roundPacketTally ≠ symbol) (count : ℕ) :
    ∀ s ∈ roundPacketTallies count, s ≠ symbol := by
  intro s present
  rwa [List.eq_of_mem_replicate present]

private theorem roundPacketReverseEnd (n : ℕ) (symbol : RoundPacketSymbol) :
    (roundPacketTallies n++[symbol]).reverse = symbol::(roundPacketTallies n).reverse := by
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append]

private def roundPacketSaved (row column sample base factor cells key : List RoundPacketSymbol) : RoundPacketWords :=
  { row := row.reverse, column := column.reverse, sample := sample.reverse, base := base.reverse
    factor := factor.reverse, cells := cells.reverse, key := key.reverse }

private def roundPacketParse (u v n : ℕ) (sample factor cells : List RoundPacketSymbol)
    (sampleSafe : ∀ s ∈ sample, s ≠ roundPacketMark) (factorSafe : ∀ s ∈ factor, s ≠ roundPacketMark) :
    let key := roundPacketKey u++roundPacketKey v
    let input := key++(sample++roundPacketMark::(roundPacketFactor n++(factor++roundPacketMark::cells)))
    RoundPacketRun (initList steinerUnaryThinRoundingPacketMachine input)
      (roundPacketCfg (some (.move .feedCells))
        (roundPacketSaved (roundPacketFactor u) (roundPacketKey v) sample (roundPacketFactor n) factor cells key))
      (input.length+1) := by
  intro key input
  let U := roundPacketTallies u
  let V := roundPacketTallies v
  let B := roundPacketTallies n
  let tail := sample++roundPacketMark::(B++roundPacketFalse::(factor++roundPacketMark::cells))
  let row := (roundPacketFactor u).reverse
  let second := (roundPacketKey v).reverse
  let both := key.reverse
  let base := (roundPacketFactor n).reverse
  let keys : RoundPacketWords := {row := row,column := second,key := both}
  have first := roundPacketScan .first U (V++roundPacketEnd::tail) {}
    (roundPacketTallySafe roundPacketEnd (by decide) u)
  have next := roundPacketScan .second V tail {row := row,key := (roundPacketKey u).reverse}
    (roundPacketTallySafe roundPacketEnd (by decide) v)
  have readSample := roundPacketScan .sample sample (B++roundPacketFalse::(factor++roundPacketMark::cells)) keys sampleSafe
  have readBase := roundPacketScan .base B (factor++roundPacketMark::cells) {keys with sample := sample.reverse}
    (roundPacketTallySafe roundPacketFalse (by decide) n)
  have readFactor := roundPacketScan .factor factor cells {keys with sample := sample.reverse,base := base} factorSafe
  have park := roundPacketMove .parkCells cells {keys with sample := sample.reverse,base := base,factor := factor.reverse}
  simp only [roundPacketFieldToken,roundPacketFieldAfter,roundPacketFieldMore,roundPacketFieldEnds,roundPacketFinishWords,
    roundPacketGet,roundPacketPut,roundPacketPrepend,keys,List.foldl_cons,List.foldl_nil,List.append_nil]
    at first next readSample readBase readFactor
  simp only [roundPacketSource,roundPacketAfter,roundPacketDestination,roundPacketPut,roundPacketGet,roundPacketPrepend,
    keys,List.foldl_cons,List.foldl_nil,List.append_nil] at park
  have rowShape : row = roundPacketFalse::U.reverse := roundPacketReverseEnd u roundPacketFalse
  have firstShape : (roundPacketKey u).reverse = roundPacketEnd::U.reverse := roundPacketReverseEnd u roundPacketEnd
  have secondShape : second = roundPacketEnd::V.reverse := roundPacketReverseEnd v roundPacketEnd
  have keyShape : both = roundPacketEnd::(V.reverse++(roundPacketKey u).reverse) := by
    simp only [both,key,List.reverse_append,V,List.cons_append,roundPacketKey,List.reverse_cons,
      List.reverse_nil,List.nil_append]
  have baseShape : base = roundPacketFalse::B.reverse := roundPacketReverseEnd n roundPacketFalse
  rw [← rowShape,← firstShape] at first
  rw [← secondShape,← keyShape] at next
  rw [← baseShape] at readBase
  have inputShape : input = U++roundPacketEnd::(V++roundPacketEnd::tail) := by
    simp only [input,key,tail,U,V,B,roundPacketKey,roundPacketFactor,List.append_assoc,List.singleton_append]
  rw [roundPacketInit,inputShape]
  have readKeys := roundPacketThen first next
  have readValues := roundPacketThen (roundPacketThen readSample readBase) readFactor
  apply roundPacketWithin (roundPacketThen (roundPacketThen readKeys readValues) park)
  simp only [tail,List.length_append,List.length_cons]
  omega

private theorem roundPacketInsertStep (divider : RoundPacketDivider) (words : RoundPacketWords) :
    steinerUnaryThinRoundingPacketMachine.step (roundPacketCfg (some (.insert divider)) words) =
      some (roundPacketCfg (some (roundPacketDividerAfter divider))
        {words with live := roundPacketDividerSymbol divider::words.live}) := by
  change some (⟨some (roundPacketDividerAfter divider),roundPacketInitial,Function.update (roundPacketTapes words)
    (roundPacketSlot .live) (roundPacketDividerSymbol divider::words.live)⟩ : steinerUnaryThinRoundingPacketMachine.Cfg) = _
  rw [roundPacketTapeWrite]
  rfl

private def roundPacketFeed (row column sample base factor cells key : List RoundPacketSymbol) :
    RoundPacketRun (roundPacketCfg (some (.move .feedCells)) (roundPacketSaved row column sample base factor cells key))
      (roundPacketCfg (some roundPacketChildStart)
        {live := factor++roundPacketMark::(sample++roundPacketMark::(base++(row++roundPacketEnd::(column++cells)))),
         key := key.reverse})
      (row.length+column.length+sample.length+base.length+factor.length+cells.length+9) := by
  let held : RoundPacketWords := {key := key.reverse}
  let inner := column++cells
  let operands := row++roundPacketEnd::inner
  let table := base++operands
  let test := sample++roundPacketMark::table
  have feedCells := roundPacketMove .feedCells cells.reverse
    {held with row := row.reverse,column := column.reverse,sample := sample.reverse,base := base.reverse,factor := factor.reverse}
  have feedColumn := roundPacketMove .feedColumn column.reverse
    {held with row := row.reverse,sample := sample.reverse,base := base.reverse,factor := factor.reverse,live := cells}
  have endAddress := roundPacketOne (roundPacketInsertStep .address
    {held with row := row.reverse,sample := sample.reverse,base := base.reverse,factor := factor.reverse,live := inner})
  have feedRow := roundPacketMove .feedRow row.reverse
    {held with sample := sample.reverse,base := base.reverse,factor := factor.reverse,live := roundPacketEnd::inner}
  have feedBase := roundPacketMove .feedBase base.reverse
    {held with sample := sample.reverse,factor := factor.reverse,live := operands}
  have endSample := roundPacketOne (roundPacketInsertStep .sample
    {held with sample := sample.reverse,factor := factor.reverse,live := table})
  have feedSample := roundPacketMove .feedSample sample.reverse {held with factor := factor.reverse,live := roundPacketMark::table}
  have endFactor := roundPacketOne (roundPacketInsertStep .factor {held with factor := factor.reverse,live := test})
  have feedFactor := roundPacketMove .feedFactor factor.reverse {held with live := roundPacketMark::test}
  simp only [held,roundPacketSource,roundPacketDestination,roundPacketAfter,roundPacketPut,roundPacketGet,roundPacketPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse]
    at feedCells feedColumn feedRow feedBase feedSample feedFactor
  have address := roundPacketThen (roundPacketThen (roundPacketThen feedCells feedColumn) endAddress) feedRow
  have samples := roundPacketThen (roundPacketThen feedBase endSample) feedSample
  have rounding := roundPacketThen (roundPacketThen address samples) endFactor
  apply roundPacketWithin (roundPacketThen rounding feedFactor)
  omega

private def roundPacketHeld (key : List RoundPacketSymbol) : RoundPacketWords := {key := key.reverse}

private noncomputable def roundPacketMounted (key : List RoundPacketSymbol) (c : RoundPacketChild.Cfg) :
    steinerUnaryThinRoundingPacketMachine.Cfg :=
  StackIndexEmbedding.configuration roundPacketChildSlots (roundPacketTapes (roundPacketHeld key))
    (roundPacketChildTag.returningConfiguration .inspect c)

private theorem roundPacketHeldBelow (key : List RoundPacketSymbol) (i : Fin 19) (below : i.val < 12) :
    roundPacketTapes (roundPacketHeld key) i = [] := by
  have apart : i ≠ 18 := by
    intro same
    subst i
    exact (by decide : ¬ (18 : Fin 19).val < 12) below
  simp [roundPacketTapes,roundPacketHeld,apart]

private theorem roundPacketBoundary (key data : List RoundPacketSymbol) (label : RoundPacketLabel) (c : RoundPacketChild.Cfg)
    (atLabel : (roundPacketChildTag.returningConfiguration .inspect c).l = some label)
    (atState : c.var = RoundPacketChild.initialState) (atTapes : ∀ i, c.stk i = if i = 0 then data else []) :
    roundPacketMounted key c = roundPacketCfg (some label) {roundPacketHeld key with live := data} := by
  let held := roundPacketHeld key
  have tapes : StackIndexEmbedding.tapesAt roundPacketChildSlots c.stk (roundPacketTapes held) =
      Function.update (roundPacketTapes held) (roundPacketSlot .live) data := by
    funext i
    have slot : roundPacketChildSlots 0 = roundPacketSlot .live := rfl
    rw [← slot]
    by_cases used : ∃ j, roundPacketChildSlots j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = 0
      · subst j; simp
      · have below : (roundPacketChildSlots j).val < 12 := j.isLt
        rw [ite_eq_right same,Function.update_of_ne (roundPacketChildSlots.injective.ne same),
          roundPacketHeldBelow key _ below]
    · have outside : ∀ j, roundPacketChildSlots j ≠ i := fun j equal => used ⟨j,equal⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside 0).symm]
  change (⟨(roundPacketChildTag.returningConfiguration .inspect c).l,(none,c.var),
    StackIndexEmbedding.tapesAt roundPacketChildSlots (fun i => (c.stk i).map id) (roundPacketTapes held)⟩ :
    steinerUnaryThinRoundingPacketMachine.Cfg) = _
  simp only [List.map_id]
  rw [atLabel,atState,tapes,roundPacketTapeWrite]
  rfl

private noncomputable def roundPacketCall (key : List RoundPacketSymbol) {input output : List RoundPacketSymbol}
    {time : ℕ} (run : TM2OutputsInTime RoundPacketChild input (some output) time) :
    RoundPacketRun (roundPacketCfg (some roundPacketChildStart) {roundPacketHeld key with live := input})
      (roundPacketCfg (some .inspect) {roundPacketHeld key with live := output}) time := by
  have move {a b : RoundPacketChild.Cfg} (step : RoundPacketChild.step a = some b) :
      steinerUnaryThinRoundingPacketMachine.step (roundPacketMounted key a) = some (roundPacketMounted key b) := by
    have returned := roundPacketChildTag.step_embedded_return .inspect (host := roundPacketChildCode) (fun _ => rfl) step
    have lifted := StackIndexEmbedding.step_on roundPacketChildSlots (base := roundPacketChildCode)
      (roundPacketTapes (roundPacketHeld key)) (roundPacketChildTag.returningConfiguration .inspect a)
    rw [returned] at lifted
    rcases a with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some label => exact lifted
  have first := roundPacketBoundary key input roundPacketChildStart (initList RoundPacketChild input) rfl rfl (fun _ => rfl)
  have last := roundPacketBoundary key output .inspect (haltList RoundPacketChild output) rfl rfl (fun _ => rfl)
  have trace := iterate_map_some (roundPacketMounted key) move run.steps run.evals_in_steps
  rw [first,last] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem roundPacketInspectStep (keep : Bool) (key : List RoundPacketSymbol) :
    steinerUnaryThinRoundingPacketMachine.step (roundPacketCfg (some .inspect)
      {roundPacketHeld key with live := [steinerGraphSeedWordSymbol (some keep)]}) =
      some (roundPacketCfg (some (.move (if keep then .keepKey else .dropKey))) (roundPacketHeld key)) := by
  cases keep
  · change some (⟨some (.move .dropKey),roundPacketInitial,Function.update
      (roundPacketTapes {roundPacketHeld key with live := [steinerGraphSeedWordSymbol (some false)]})
      (roundPacketSlot .live) []⟩ : steinerUnaryThinRoundingPacketMachine.Cfg) = _
    rw [roundPacketTapeWrite]
    rfl
  · change some (⟨some (.move .keepKey),roundPacketInitial,Function.update
      (roundPacketTapes {roundPacketHeld key with live := [steinerGraphSeedWordSymbol (some true)]})
      (roundPacketSlot .live) []⟩ : steinerUnaryThinRoundingPacketMachine.Cfg) = _
    rw [roundPacketTapeWrite]
    rfl

private def roundPacketFinish (keep : Bool) (key : List RoundPacketSymbol) :
    RoundPacketRun (roundPacketCfg (some .inspect) {roundPacketHeld key with live := [steinerGraphSeedWordSymbol (some keep)]})
      (haltList steinerUnaryThinRoundingPacketMachine (if keep then key else [])) (key.length+2) := by
  have inspect := roundPacketOne (roundPacketInspectStep keep key)
  have emit := roundPacketMove .keepKey key.reverse {}
  have drop := roundPacketMove .dropKey key.reverse {}
  simp only [roundPacketSource,roundPacketDestination,roundPacketAfter,roundPacketPut,roundPacketGet,roundPacketPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at emit drop
  rw [roundPacketHalt]
  cases keep
  · exact roundPacketWithin (roundPacketThen inspect drop) (by omega)
  · exact roundPacketWithin (roundPacketThen inspect emit) (by omega)

/-- The child request adds one delimiter to the original sample frame. -/
noncomputable def steinerUnaryThinRoundingPacketTime (size : ℕ) : ℕ :=
  steinerUnaryThinRoundingRowMachine_polytime.time.eval (size+1)+3*size+10

/-- Return the original key exactly when the current load and supplied threshold pass. -/
noncomputable def steinerUnaryThinRoundingPacketMachine_run {n : ℕ} (arc : Fin n × Fin n)
    (sample factor : List Bool) (cells : List (List Bool)) :
    let input := encodeSteinerUnaryThinRoundingPacket arc sample factor cells
    TM2OutputsInTime steinerUnaryThinRoundingPacketMachine input
      (some (steinerUnaryThinRoundingPacketAnswer arc sample factor cells)) (steinerUnaryThinRoundingPacketTime input.length) := by
  let I := encodeSteinerUnaryThinRoundingPacket arc sample factor cells
  let X := I.length
  let K := encodeSteinerUnaryCutRowStream [arc]
  let U := roundPacketKey arc.1.val
  let V := roundPacketKey arc.2.val
  let R := roundPacketFactor arc.1.val
  let B := roundPacketFactor n
  let F := roundPacketDigits factor
  let S := roundPacketDigits sample
  let C := roundPacketCells cells
  let J := encodeSteinerUnaryThinRoundingRow cells n arc.1.val arc.2.val sample factor
  let pass := steinerThinRoundingRowDecision cells n arc.1.val arc.2.val sample factor
  let p := steinerUnaryThinRoundingRowMachine_polytime.time
  have keyShape : K = U++V := roundPacketArcKey arc
  have inputShape : I = (U++V)++(S++roundPacketMark::(B++(F++roundPacketMark::C))) := by
    change (K++(S++[roundPacketMark]))++(B++(F++roundPacketMark::C)) = _
    rw [keyShape]
    simp only [List.append_assoc,List.singleton_append]
  have inputSize : X = U.length+V.length+S.length+B.length+F.length+C.length+2 := by
    dsimp only [X]
    rw [inputShape]
    simp only [List.length_append,List.length_cons]
    omega
  have keySize : K.length = U.length+V.length := by rw [keyShape,List.length_append]
  have rowSize : R.length = U.length := by
    simp only [R,U,roundPacketKey,roundPacketFactor,List.length_append,List.length_cons]
  have requestShape : J = F++roundPacketMark::(S++roundPacketMark::(B++(R++roundPacketEnd::(V++C)))) :=
    roundPacketRequest n arc.1.val arc.2.val factor sample cells
  have requestSize : J.length = X+1 := by
    rw [requestShape]
    simp only [List.length_append,List.length_cons]
    omega
  have read := roundPacketParse arc.1.val arc.2.val n S F C (roundPacketDigitsSafe sample) (roundPacketDigitsSafe factor)
  have prepare : RoundPacketRun (initList steinerUnaryThinRoundingPacketMachine I)
      (roundPacketCfg (some (.move .feedCells)) (roundPacketSaved R V S B F C K)) (X+1) := by
    dsimp only [X]
    rw [inputShape,keyShape]
    exact read
  have feed := roundPacketFeed R V S B F C K
  rw [← requestShape] at feed
  have run := steinerUnaryThinRoundingRowMachine_polytime.outputsFun (cells,n,arc.1.val,arc.2.val,sample,factor)
  change TM2OutputsInTime RoundPacketChild (J.map id)
    (some ([steinerGraphSeedWordSymbol (some pass)].map id)) (p.eval J.length) at run
  simp only [List.map_id] at run
  have call := roundPacketCall K run
  have finish := roundPacketFinish pass K
  change TM2OutputsInTime steinerUnaryThinRoundingPacketMachine I (some (if pass then K else []))
    (steinerUnaryThinRoundingPacketTime X)
  apply roundPacketWithin (roundPacketThen (roundPacketThen (roundPacketThen prepare feed) call) finish)
  change X+1+(R.length+V.length+S.length+B.length+F.length+C.length+9)+p.eval J.length+(K.length+2) ≤
    p.eval (X+1)+3*X+10
  rw [requestSize]
  omega

/-- The complete frame has one uniform native transition polynomial. -/
noncomputable def steinerUnaryThinRoundingPacketMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, (Fin n × Fin n) × List Bool × List Bool × List (List Bool) =>
        match input with
        | ⟨_,arc,sample,factor,cells⟩ => encodeSteinerUnaryThinRoundingPacket arc sample factor cells)
      id (fun input => match input with
        | ⟨_,arc,sample,factor,cells⟩ => steinerUnaryThinRoundingPacketAnswer arc sample factor cells) where
  tm := steinerUnaryThinRoundingPacketMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryThinRoundingRowMachine_polytime.time.comp (Polynomial.X+Polynomial.C 1)+
    Polynomial.C 3*Polynomial.X+Polynomial.C 10
  outputsFun input := by
    rcases input with ⟨n,arc,sample,factor,cells⟩
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_comp,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,steinerUnaryThinRoundingPacketTime]
      using steinerUnaryThinRoundingPacketMachine_run arc sample factor cells

end OnlineReachabilityPreservers
