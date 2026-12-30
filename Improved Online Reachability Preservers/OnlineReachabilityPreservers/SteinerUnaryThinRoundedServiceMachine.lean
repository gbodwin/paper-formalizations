import OnlineReachabilityPreservers.SteinerStackOutputSize
import OnlineReachabilityPreservers.SteinerThinBitServiceWork
import OnlineReachabilityPreservers.SteinerUnaryGraphShortestPathMachine
import OnlineReachabilityPreservers.SteinerUnaryThinRoundedRowsMachine

/-! Decide whether the demand is missed by the exact native rounded graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- A trial reports a miss precisely when the native graph query has no path. -/
def steinerThinRoundedServiceFlag {n : ℕ} (rows : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (cells : List (List Bool)) (source target : Fin n) : Bool :=
  (steinerUnaryGraphShortestPathAnswer (steinerThinRoundedSampleArcs rows factor cells) source target).isEmpty

/-- The miss bit is the reference reachability test on the selected graph. -/
theorem steinerThinRoundedServiceFlag_value {n : ℕ} (rows : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (cells : List (List Bool)) (source target : Fin n) :
    steinerThinRoundedServiceFlag rows factor cells source target =
      decide (source ∉ reaches (steinerThinRoundedSampleArcs rows factor cells).toFinset target) := by
  unfold steinerThinRoundedServiceFlag
  rcases steinerUnaryGraphShortestPathAnswer_spec (steinerThinRoundedSampleArcs rows factor cells) source target with
    ⟨empty,unreachable⟩ | ⟨path,shape,walk,_,_⟩
  · rw [empty]
    simp [mem_reaches,unreachable]
  · rw [shape]
    simp [encodeSteinerUnaryScoredPathAnswer,mem_reaches,walk.1.reachable]

/-- For correctly encoded loads and labels, the miss bit equals the metered service decision. -/
theorem steinerThinRoundedServiceFlag_binary {n labelWidth sampleWidth loadWidth : ℕ}
    (table : FinThinLoadTable n) (base factor : List Bool) (cells : List (List Bool))
    (rows : List (BinaryThinThresholdRow n)) (encoded : EncodesThinLoadTable table cells loadWidth)
    (size : binaryWordValue base = n)
    (bounds : ∀ row ∈ rows, BinaryThinArcMatches labelWidth row.labels row.arc ∧ row.sample.length ≤ sampleWidth)
    (code : Fin n → List Bool) (injective : Function.Injective code) (bounded : ∀ v, (code v).length ≤ labelWidth)
    (labels : ∀ row ∈ rows, row.labels = (code row.arc.1,code row.arc.2))
    (source target : Fin n) :
    (roundBinaryThinServiceWithWork base factor cells rows (code source) (code target) n).1 =
      steinerThinRoundedServiceFlag rows factor cells source target := by
  have flag := (roundBinaryThinServiceWithWork_spec table base factor cells rows encoded size bounds code injective
    bounded labels source target n).1
  have numeric (row : BinaryThinThresholdRow n) (present : row ∈ rows) :
      binaryWordValue row.labels.1 = row.arc.1.val ∧ binaryWordValue row.labels.2 = row.arc.2.val :=
    ⟨(bounds row present).1.1,(bounds row present).1.2.1⟩
  rw [steinerThinRoundedServiceFlag_value]
  rw [steinerThinRoundedSampleArcs_binary rows base factor cells size numeric] at flag
  simpa only [reaches,Fintype.card_fin] using flag

private abbrev RoundServiceSymbol := SteinerGraphSeedStartSymbol
private def roundServiceMark : RoundServiceSymbol := Sum.inl ()
private def roundServiceFlag (miss : Bool) : RoundServiceSymbol := steinerGraphSeedWordSymbol (some miss)
private def roundServicePrefix {n : ℕ} (source target : Fin n) : List RoundServiceSymbol :=
  encodeSteinerUnaryGraphShortestPath [] source target

private theorem roundServicePathFrame {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    encodeSteinerUnaryGraphShortestPath rows source target =
      roundServicePrefix source target++encodeSteinerUnaryCutRowStream rows := by
  unfold roundServicePrefix
  change (encodeSteinerUnaryGraphHopLookup rows source target).map (Sum.inr ∘ Sum.inr) =
    (encodeSteinerUnaryGraphHopLookup [] source target).map (Sum.inr ∘ Sum.inr)++encodeSteinerUnaryCutRowStream rows
  simp only [encodeSteinerUnaryGraphHopLookup,encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,
    encodeSteinerUnaryCutRowStream,List.map_append,List.map_cons,List.map_map,List.map_nil,List.append_assoc,List.cons_append,
    encodeSteinerUnaryArcRows,List.flatMap_nil]
  rfl

private theorem roundServicePrefixSafe {n : ℕ} (source target : Fin n) :
    ∀ s ∈ roundServicePrefix source target, s ≠ roundServiceMark := by
  intro s present
  change s ∈ (encodeSteinerUnaryGraphHopLookup [] source target).map (Sum.inr ∘ Sum.inr) at present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

/-- One separator marks the boundary between graph-query keys and the original rounding request. -/
def encodeSteinerUnaryThinRoundedService {n : ℕ} (rows : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (cells : List (List Bool)) (source target : Fin n) : List RoundServiceSymbol :=
  roundServicePrefix source target++roundServiceMark::encodeSteinerUnaryThinRoundedRows rows factor cells

/-- The current table can be appended after the fixed sample and demand header. -/
theorem encodeSteinerUnaryThinRoundedService_cells {n : ℕ} (rows : List (BinaryThinThresholdRow n))
    (factor : List Bool) (cells : List (List Bool)) (source target : Fin n) :
    encodeSteinerUnaryThinRoundedService rows factor cells source target =
      encodeSteinerUnaryThinRoundedService rows factor [] source target++
        (encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol := by
  simp only [encodeSteinerUnaryThinRoundedService,encodeSteinerUnaryThinRoundedRows,
    encodeSteinerUnaryThinRoundingShared,encodeSteinerUnaryBitCells,List.append_assoc,List.cons_append]
  rfl

/-- The miss flag is followed by the full ordered encoding of the selected graph. -/
def steinerUnaryThinRoundedServiceAnswer {n : ℕ} (rows : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (cells : List (List Bool)) (source target : Fin n) : List RoundServiceSymbol :=
  roundServiceFlag (steinerThinRoundedServiceFlag rows factor cells source target)::
    steinerUnaryThinRoundedRowsAnswer rows factor cells

theorem steinerUnaryThinRoundedServiceAnswer_arcs {n : ℕ} (rows : List (BinaryThinThresholdRow n))
    (factor : List Bool) (cells : List (List Bool)) (source target : Fin n) :
    steinerUnaryThinRoundedServiceAnswer rows factor cells source target =
      steinerGraphSeedWordSymbol (some (steinerThinRoundedServiceFlag rows factor cells source target))::
        encodeSteinerUnaryCutRowStream (steinerThinRoundedSampleArcs rows factor cells) := by
  unfold steinerUnaryThinRoundedServiceAnswer
  rw [steinerUnaryThinRoundedRowsAnswer_arcs]
  rfl

private abbrev RoundServiceRows := steinerUnaryThinRoundedRowsMachine
private abbrev RoundServicePath := steinerUnaryGraphShortestPathMachine
private instance : Fintype RoundServiceRows.Λ := RoundServiceRows.ΛFin
private instance : Fintype RoundServiceRows.σ := RoundServiceRows.σFin
private instance : Fintype RoundServicePath.Λ := RoundServicePath.ΛFin
private instance : Fintype RoundServicePath.σ := RoundServicePath.σFin

private inductive RoundServiceMove where
  | park | feedRows | feedPrefix | drainPath | restore | writeFlag
  deriving DecidableEq

private instance : Fintype RoundServiceMove where
  elems := {.park,.feedRows,.feedPrefix,.drainPath,.restore,.writeFlag}
  complete := by intro p; cases p <;> simp

private inductive RoundServiceLabel where
  | prefix | move (part : RoundServiceMove) | inspect
  | round (label : RoundServiceRows.Λ) | path (label : RoundServicePath.Λ)
  deriving Fintype

private inductive RoundServicePort where
  | live | picked | query | keys | answer | archive
  deriving DecidableEq

private def roundServiceSlot : RoundServicePort → Fin 35
  | .live => 0
  | .picked => 24
  | .query => 5
  | .keys => 32
  | .answer => 33
  | .archive => 34

private abbrev RoundServiceRegister := Option RoundServiceSymbol × RoundServiceRows.σ × RoundServicePath.σ
private abbrev RoundServiceCode := StackMachineTag.Program (Fin 35) RoundServiceSymbol RoundServiceLabel RoundServiceRegister

private def roundServiceInitial : RoundServiceRegister := (none,RoundServiceRows.initialState,RoundServicePath.initialState)
private def roundServiceNext (label : RoundServiceLabel) : RoundServiceCode :=
  load (fun _ => roundServiceInitial) (goto fun _ => label)
private def roundServiceStop : RoundServiceCode := load (fun _ => roundServiceInitial) halt
private def roundServicePop (port : RoundServicePort) (rest : RoundServiceCode) : RoundServiceCode :=
  pop (roundServiceSlot port) (fun _ s => (s,RoundServiceRows.initialState,RoundServicePath.initialState)) rest
private def roundServiceKeep (ports : List RoundServicePort) (rest : RoundServiceCode) : RoundServiceCode :=
  ports.foldr (fun port code => push (roundServiceSlot port) (fun r => r.1.getD roundServiceMark) code) rest

private def roundServiceRowsStart : RoundServiceLabel := .round RoundServiceRows.main
private def roundServicePathStart : RoundServiceLabel := .path RoundServicePath.main

private def roundServiceSource : RoundServiceMove → RoundServicePort
  | .park => .picked
  | .feedRows => .answer
  | .feedPrefix => .keys
  | .drainPath => .live
  | .restore => .archive
  | .writeFlag => .keys

private def roundServiceDestination : RoundServiceMove → List RoundServicePort
  | .park => [.answer,.archive]
  | .feedRows | .feedPrefix => [.query]
  | .drainPath => []
  | .restore | .writeFlag => [.answer]

private def roundServiceAfter : RoundServiceMove → Option RoundServiceLabel
  | .park => some (.move .feedRows)
  | .feedRows => some (.move .feedPrefix)
  | .feedPrefix => some roundServicePathStart
  | .drainPath => some (.move .restore)
  | .restore => some (.move .writeFlag)
  | .writeFlag => none

private def roundServiceRowsTag :
    StackMachineTag RoundServiceSymbol RoundServiceSymbol RoundServiceRows.Λ RoundServiceLabel
      RoundServiceRows.σ RoundServiceRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,RoundServicePath.initialState)
  readRegister r := r.2.1
  writeLabel := .round
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundServicePathTag :
    StackMachineTag RoundServiceSymbol RoundServiceSymbol RoundServicePath.Λ RoundServiceLabel
      RoundServicePath.σ RoundServiceRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,RoundServiceRows.initialState,r)
  readRegister r := r.2.2
  writeLabel := .path
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundServiceSlots {k : ℕ} (fits : k ≤ 35) : Fin k ↪ Fin 35 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 35 → ℕ) same)

private def roundServiceRowsSlots : Fin 25 ↪ Fin 35 := roundServiceSlots (by decide)
private def roundServicePathSlots : Fin 32 ↪ Fin 35 := roundServiceSlots (by decide)

private def roundServiceRowsCode : RoundServiceLabel → StackMachineTag.Program
    (Fin 25) RoundServiceSymbol RoundServiceLabel RoundServiceRegister
  | .round label => roundServiceRowsTag.returningStatement (.move .park) (RoundServiceRows.m label)
  | _ => halt

private def roundServicePathCode : RoundServiceLabel → StackMachineTag.Program
    (Fin 32) RoundServiceSymbol RoundServiceLabel RoundServiceRegister
  | .path label => roundServicePathTag.returningStatement .inspect (RoundServicePath.m label)
  | _ => halt

private def roundServiceProgram : RoundServiceLabel → RoundServiceCode
  | .prefix => roundServicePop .live <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some roundServiceMark)) (roundServiceNext roundServiceRowsStart)
          (roundServiceKeep [.keys] (roundServiceNext .prefix)))
        roundServiceStop
  | .move part => roundServicePop (roundServiceSource part) <|
      branch (fun r => r.1.isSome) (roundServiceKeep (roundServiceDestination part) (roundServiceNext (.move part)))
        ((roundServiceAfter part).elim roundServiceStop roundServiceNext)
  | .inspect => roundServicePop .live <| push (roundServiceSlot .keys) (fun r => roundServiceFlag r.1.isNone)
      (roundServiceNext (.move .drainPath))
  | .round label => StackIndexEmbedding.statement roundServiceRowsSlots (roundServiceRowsCode (.round label))
  | .path label => StackIndexEmbedding.statement roundServicePathSlots (roundServicePathCode (.path label))

/-- Return the rounded arc stream and the miss bit for the supplied demand. -/
abbrev steinerUnaryThinRoundedServiceMachine : FinTM2 where
  K := Fin 35
  k₀ := 0
  k₁ := 33
  Γ _ := RoundServiceSymbol
  Λ := RoundServiceLabel
  main := .prefix
  σ := RoundServiceRegister
  initialState := roundServiceInitial
  m := roundServiceProgram

@[ext]
private structure RoundServiceWords where
  live : List RoundServiceSymbol := []
  picked : List RoundServiceSymbol := []
  query : List RoundServiceSymbol := []
  keys : List RoundServiceSymbol := []
  answer : List RoundServiceSymbol := []
  archive : List RoundServiceSymbol := []

private def roundServiceGet (words : RoundServiceWords) : RoundServicePort → List RoundServiceSymbol
  | .live => words.live
  | .picked => words.picked
  | .query => words.query
  | .keys => words.keys
  | .answer => words.answer
  | .archive => words.archive

private def roundServicePut (words : RoundServiceWords) (port : RoundServicePort)
    (word : List RoundServiceSymbol) : RoundServiceWords :=
  match port with
  | .live => {words with live := word}
  | .picked => {words with picked := word}
  | .query => {words with query := word}
  | .keys => {words with keys := word}
  | .answer => {words with answer := word}
  | .archive => {words with archive := word}

private def roundServiceTapes (words : RoundServiceWords) (i : Fin 35) : List RoundServiceSymbol :=
  if i = 0 then words.live else if i = 24 then words.picked else if i = 5 then words.query
  else if i = 32 then words.keys else if i = 33 then words.answer else if i = 34 then words.archive else []

private def roundServiceCfg (label : Option RoundServiceLabel) (words : RoundServiceWords) : steinerUnaryThinRoundedServiceMachine.Cfg :=
  ⟨label,roundServiceInitial,roundServiceTapes words⟩

private abbrev RoundServiceRun (a b : steinerUnaryThinRoundedServiceMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinRoundedServiceMachine.step a (some b) time

private def roundServiceOne {a b : steinerUnaryThinRoundedServiceMachine.Cfg}
    (step : steinerUnaryThinRoundedServiceMachine.step a = some b) : RoundServiceRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def roundServiceThen {a b c : steinerUnaryThinRoundedServiceMachine.Cfg} {x y : ℕ}
    (first : RoundServiceRun a b x) (second : RoundServiceRun b c y) : RoundServiceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def roundServiceWithin {a b : steinerUnaryThinRoundedServiceMachine.Cfg} {x y : ℕ}
    (run : RoundServiceRun a b x) (fits : x ≤ y) : RoundServiceRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem roundServiceTapeRead (words : RoundServiceWords) (port : RoundServicePort) :
    roundServiceTapes words (roundServiceSlot port) = roundServiceGet words port := by
  cases port <;> rfl

private theorem roundServiceTapeWrite (words : RoundServiceWords) (port : RoundServicePort) (data : List RoundServiceSymbol) :
    Function.update (roundServiceTapes words) (roundServiceSlot port) data =
      roundServiceTapes (roundServicePut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem roundServiceGetPut (words : RoundServiceWords) (port read : RoundServicePort) (data : List RoundServiceSymbol) :
    roundServiceGet (roundServicePut words port data) read = if read = port then data else roundServiceGet words read := by
  cases port <;> cases read <;> rfl

private theorem roundServicePutPut (words : RoundServiceWords) (port : RoundServicePort)
    (first second : List RoundServiceSymbol) :
    roundServicePut (roundServicePut words port first) port second = roundServicePut words port second := by
  cases port <;> rfl

private theorem roundServiceWordsEq {a b : RoundServiceWords} (equal : ∀ port, roundServiceGet a port = roundServiceGet b port) :
    a = b :=
  RoundServiceWords.ext
    (equal .live) (equal .picked) (equal .query) (equal .keys) (equal .answer) (equal .archive)

private def roundServicePrepend (ports : List RoundServicePort) (data : List RoundServiceSymbol)
    (words : RoundServiceWords) : RoundServiceWords :=
  ports.foldl (fun ws port => roundServicePut ws port (data++roundServiceGet ws port)) words

private theorem roundServicePrependRead (ports : List RoundServicePort) (unique : ports.Nodup)
    (data : List RoundServiceSymbol) (words : RoundServiceWords) (port : RoundServicePort) :
    roundServiceGet (roundServicePrepend ports data words) port =
      if port ∈ ports then data++roundServiceGet words port else roundServiceGet words port := by
  induction ports generalizing words with
  | nil => simp [roundServicePrepend]
  | cons first rest ih =>
    let next := roundServicePut words first (data++roundServiceGet words first)
    have separate := List.nodup_cons.mp unique
    change roundServiceGet (roundServicePrepend rest data next) port =
      if port ∈ first::rest then data++roundServiceGet words port else roundServiceGet words port
    rw [ih separate.2,roundServiceGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem roundServicePrependEmpty (ports : List RoundServicePort) (unique : ports.Nodup) (words : RoundServiceWords) :
    roundServicePrepend ports [] words = words := by
  apply roundServiceWordsEq
  intro port
  simp only [roundServicePrependRead ports unique,List.nil_append,ite_self]

private theorem roundServicePrependAppend (ports : List RoundServicePort) (unique : ports.Nodup)
    (first second : List RoundServiceSymbol) (words : RoundServiceWords) :
    roundServicePrepend ports first (roundServicePrepend ports second words) = roundServicePrepend ports (first++second) words := by
  apply roundServiceWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [roundServicePrependRead ports unique,present,List.append_assoc]

private theorem roundServicePrependWrite (ports : List RoundServicePort) (unique : ports.Nodup)
    (part : RoundServicePort) (apart : part ∉ ports) (prefixWord data : List RoundServiceSymbol) (words : RoundServiceWords) :
    roundServicePrepend ports prefixWord (roundServicePut words part data) =
      roundServicePut (roundServicePrepend ports prefixWord words) part data := by
  apply roundServiceWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [roundServicePrependRead ports unique,roundServiceGetPut,apart]
  · simp [roundServicePrependRead ports unique,roundServiceGetPut,same]

private theorem roundServiceKeepStepAux (ports : List RoundServicePort) (symbol : RoundServiceSymbol)
    (rest : RoundServiceCode) (words : RoundServiceWords) :
    TM2.stepAux (roundServiceKeep ports rest)
        (some symbol,RoundServiceRows.initialState,RoundServicePath.initialState)
        (roundServiceTapes words) =
      TM2.stepAux rest
        (some symbol,RoundServiceRows.initialState,RoundServicePath.initialState)
        (roundServiceTapes (roundServicePrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (roundServiceKeep ports rest) _ (Function.update (roundServiceTapes words) (roundServiceSlot port)
        (symbol::roundServiceTapes words (roundServiceSlot port))) = _
    rw [roundServiceTapeRead,roundServiceTapeWrite]
    exact ih _

private theorem roundServiceMoveUnique (part : RoundServiceMove) : (roundServiceDestination part).Nodup := by
  cases part <;> decide +revert

private theorem roundServiceMoveApart (part : RoundServiceMove) : roundServiceSource part ∉ roundServiceDestination part := by
  cases part <;> decide +revert

private theorem roundServiceMoveOne (part : RoundServiceMove) (symbol : RoundServiceSymbol) (tail : List RoundServiceSymbol)
    (words : RoundServiceWords) :
    steinerUnaryThinRoundedServiceMachine.step
      (roundServiceCfg (some (.move part)) (roundServicePut words (roundServiceSource part) (symbol::tail))) =
      some (roundServiceCfg (some (.move part))
        (roundServicePut (roundServicePrepend (roundServiceDestination part) [symbol] words) (roundServiceSource part) tail)) := by
  change some (TM2.stepAux (roundServiceProgram (.move part)) roundServiceInitial
    (roundServiceTapes (roundServicePut words (roundServiceSource part) (symbol::tail)))) = _
  simp only [roundServiceProgram,roundServicePop,TM2.stepAux,roundServiceTapeRead,roundServiceGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,roundServiceTapeWrite,roundServicePutPut]
  rw [roundServiceKeepStepAux,roundServicePrependWrite _ (roundServiceMoveUnique part) _ (roundServiceMoveApart part)]
  rfl

private theorem roundServiceMoveLast (part : RoundServiceMove) (words : RoundServiceWords) :
    steinerUnaryThinRoundedServiceMachine.step
      (roundServiceCfg (some (.move part)) (roundServicePut words (roundServiceSource part) [])) =
      some (roundServiceCfg (roundServiceAfter part) (roundServicePut words (roundServiceSource part) [])) := by
  change some (TM2.stepAux (roundServiceProgram (.move part)) roundServiceInitial
    (roundServiceTapes (roundServicePut words (roundServiceSource part) []))) = _
  simp only [roundServiceProgram,roundServicePop,TM2.stepAux,roundServiceTapeRead,roundServiceGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,roundServiceTapeWrite,roundServicePutPut]
  cases roundServiceAfter part <;> rfl

private def roundServiceMove (part : RoundServiceMove) (word : List RoundServiceSymbol) (words : RoundServiceWords) :
    RoundServiceRun (roundServiceCfg (some (.move part)) (roundServicePut words (roundServiceSource part) word))
      (roundServiceCfg (roundServiceAfter part) (roundServicePut
        (roundServicePrepend (roundServiceDestination part) word.reverse words) (roundServiceSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,roundServicePrependEmpty _ (roundServiceMoveUnique part)]
    exact roundServiceOne (roundServiceMoveLast part words)
  | cons symbol word ih =>
    have first := roundServiceOne (roundServiceMoveOne part symbol word words)
    have all := roundServiceThen first (ih (roundServicePrepend (roundServiceDestination part) [symbol] words))
    rw [roundServicePrependAppend _ (roundServiceMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem roundServiceInit (word : List RoundServiceSymbol) :
    initList steinerUnaryThinRoundedServiceMachine word = roundServiceCfg (some .prefix) {live := word} := by
  apply congrArg (fun stk : Fin 35 → List RoundServiceSymbol =>
    (⟨some .prefix,roundServiceInitial,stk⟩ : steinerUnaryThinRoundedServiceMachine.Cfg))
  funext i
  simp [steinerUnaryThinRoundedServiceMachine,roundServiceTapes]

private theorem roundServiceHalt (word : List RoundServiceSymbol) :
    haltList steinerUnaryThinRoundedServiceMachine word = roundServiceCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 35 → List RoundServiceSymbol =>
    (⟨none,roundServiceInitial,stk⟩ : steinerUnaryThinRoundedServiceMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def roundServiceHeld (keys archive : List RoundServiceSymbol) : RoundServiceWords :=
  {keys := keys.reverse, archive := archive.reverse}

private noncomputable def roundServiceMounted {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 35)
    (tag : StackMachineTag RoundServiceSymbol RoundServiceSymbol L RoundServiceLabel R RoundServiceRegister)
    (returnTo : RoundServiceLabel) (held : RoundServiceWords) (c : Turing.TM2.Cfg (fun _ : Fin k => RoundServiceSymbol) L R) :
    steinerUnaryThinRoundedServiceMachine.Cfg :=
  StackIndexEmbedding.configuration slot (roundServiceTapes held) (tag.returningConfiguration returnTo c)

private noncomputable def roundServiceMountRun {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 35)
    (tag : StackMachineTag RoundServiceSymbol RoundServiceSymbol L RoundServiceLabel R RoundServiceRegister)
    (returnTo : RoundServiceLabel) (held : RoundServiceWords)
    (base : L → StackMachineTag.Program (Fin k) RoundServiceSymbol L R)
    (code : RoundServiceLabel → StackMachineTag.Program (Fin k) RoundServiceSymbol RoundServiceLabel RoundServiceRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, roundServiceProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => RoundServiceSymbol) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    RoundServiceRun (roundServiceMounted slot tag returnTo held a) (roundServiceMounted slot tag returnTo held b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => RoundServiceSymbol) L R} (step : TM2.step base c = some d) :
      steinerUnaryThinRoundedServiceMachine.step (roundServiceMounted slot tag returnTo held c) = some (roundServiceMounted slot tag returnTo held d) := by
    have returned := tag.step_embedded_return returnTo tagged step
    have lifted := StackIndexEmbedding.step_on slot (base := code) (roundServiceTapes held) (tag.returningConfiguration returnTo c)
    rw [returned] at lifted
    rcases c with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lifted
      rw [← mounted l] at lifted
      exact lifted
  have trace := iterate_map_some (roundServiceMounted slot tag returnTo held) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem roundServiceHeldBelow (keys archive : List RoundServiceSymbol) (i : Fin 35) (below : i.val < 32) :
    roundServiceTapes (roundServiceHeld keys archive) i = [] := by
  have apart (j : Fin 35) (above : 32 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [roundServiceTapes,roundServiceHeld,apart 32 (by decide),apart 34 (by decide)]

private theorem roundServiceBoundary {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 35) (below : ∀ i, (slot i).val < 32)
    (tag : StackMachineTag RoundServiceSymbol RoundServiceSymbol L RoundServiceLabel R RoundServiceRegister) (write : tag.writeSymbol = id)
    (returnTo label : RoundServiceLabel) (keys archive : List RoundServiceSymbol)
    (port : Fin k) (hostPort : RoundServicePort) (portEq : slot port = roundServiceSlot hostPort)
    (word : List RoundServiceSymbol) (c : Turing.TM2.Cfg (fun _ : Fin k => RoundServiceSymbol) L R)
    (atLabel : (tag.returningConfiguration returnTo c).l = some label) (atRegister : tag.writeRegister c.var = roundServiceInitial)
    (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    roundServiceMounted slot tag returnTo (roundServiceHeld keys archive) c =
      roundServiceCfg (some label) (roundServicePut (roundServiceHeld keys archive) hostPort word) := by
  let held := roundServiceHeld keys archive
  have tapes : StackIndexEmbedding.tapesAt slot c.stk (roundServiceTapes held) =
      Function.update (roundServiceTapes held) (slot port) word := by
    funext i
    by_cases used : ∃ j, slot j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · rw [ite_eq_right same,Function.update_of_ne (slot.injective.ne same),roundServiceHeldBelow keys archive _ (below j)]
    · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (roundServiceTapes held)⟩ :
    steinerUnaryThinRoundedServiceMachine.Cfg) = _
  simp only [write,List.map_id]
  rw [atLabel,atRegister,tapes,portEq,roundServiceTapeWrite]
  rfl

private theorem roundServiceReadOne (symbol : RoundServiceSymbol) (tail : List RoundServiceSymbol)
    (words : RoundServiceWords) (different : symbol ≠ roundServiceMark) :
    steinerUnaryThinRoundedServiceMachine.step (roundServiceCfg (some .prefix) {words with live := symbol::tail}) =
      some (roundServiceCfg (some .prefix) {words with live := tail,keys := symbol::words.keys}) := by
  change some (TM2.stepAux (roundServiceProgram .prefix) roundServiceInitial
    (roundServiceTapes {words with live := symbol::tail})) = _
  simp only [roundServiceProgram,roundServicePop,TM2.stepAux,roundServiceTapeRead,roundServiceGet,roundServiceTapeWrite,
    roundServicePut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.some.injEq,different,
    decide_false,Bool.cond_false]
  rw [roundServiceKeepStepAux]
  rfl

private theorem roundServiceEndPrefix (remaining : List RoundServiceSymbol) (words : RoundServiceWords) :
    steinerUnaryThinRoundedServiceMachine.step (roundServiceCfg (some .prefix) {words with live := roundServiceMark::remaining}) =
      some (roundServiceCfg (some roundServiceRowsStart) {words with live := remaining}) := by
  change some (⟨some roundServiceRowsStart,roundServiceInitial,Function.update
    (roundServiceTapes {words with live := roundServiceMark::remaining}) (roundServiceSlot .live) remaining⟩ :
    steinerUnaryThinRoundedServiceMachine.Cfg) = _
  rw [roundServiceTapeWrite]
  rfl

private def roundServiceScan (keys remaining : List RoundServiceSymbol) (words : RoundServiceWords)
    (safe : ∀ s ∈ keys, s ≠ roundServiceMark) :
    RoundServiceRun (roundServiceCfg (some .prefix) {words with live := keys++roundServiceMark::remaining})
      (roundServiceCfg (some roundServiceRowsStart) {words with live := remaining,keys := keys.reverse++words.keys})
      (keys.length+1) := by
  induction keys generalizing words with
  | nil => exact roundServiceOne (roundServiceEndPrefix remaining words)
  | cons symbol keys ih =>
    have first := roundServiceOne (roundServiceReadOne symbol (keys++roundServiceMark::remaining) words
      (safe symbol List.mem_cons_self))
    have rest := ih {words with keys := symbol::words.keys}
      (fun s present => safe s (List.mem_cons_of_mem _ present))
    have both := roundServiceThen first rest
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    apply roundServiceWithin both
    omega

private def roundServicePrepare (keys rounding : List RoundServiceSymbol) (safe : ∀ s ∈ keys, s ≠ roundServiceMark) :
    RoundServiceRun (initList steinerUnaryThinRoundedServiceMachine (keys++roundServiceMark::rounding))
      (roundServiceCfg (some roundServiceRowsStart) {roundServiceHeld keys [] with live := rounding}) (keys.length+1) := by
  rw [roundServiceInit]
  simpa only [roundServiceHeld,List.reverse_nil,List.append_nil] using roundServiceScan keys rounding {} safe

private noncomputable def roundServiceRunRows (keys : List RoundServiceSymbol) {input output : List RoundServiceSymbol} {time : ℕ}
    (run : TM2OutputsInTime RoundServiceRows input (some output) time) :
    RoundServiceRun (roundServiceCfg (some roundServiceRowsStart) {roundServiceHeld keys [] with live := input})
      (roundServiceCfg (some (.move .park)) {roundServiceHeld keys [] with picked := output}) time := by
  let returnTo : RoundServiceLabel := .move .park
  have below (i : Fin 25) : (roundServiceRowsSlots i).val < 32 := i.isLt.trans_le (by decide)
  have first := roundServiceBoundary roundServiceRowsSlots below roundServiceRowsTag rfl returnTo roundServiceRowsStart
    keys [] 0 .live rfl input (initList RoundServiceRows input) rfl rfl (fun _ => rfl)
  have last := roundServiceBoundary roundServiceRowsSlots below roundServiceRowsTag rfl returnTo returnTo
    keys [] 24 .picked rfl output (haltList RoundServiceRows output) rfl rfl (fun _ => rfl)
  have lifted := roundServiceMountRun roundServiceRowsSlots roundServiceRowsTag returnTo (roundServiceHeld keys [])
    RoundServiceRows.m roundServiceRowsCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private def roundServiceFeed (keys rows : List RoundServiceSymbol) :
    RoundServiceRun (roundServiceCfg (some (.move .park)) {roundServiceHeld keys [] with picked := rows})
      (roundServiceCfg (some roundServicePathStart) {query := keys++rows,archive := rows.reverse}) (keys.length+2*rows.length+3) := by
  have park := roundServiceMove .park rows {keys := keys.reverse}
  have feed := roundServiceMove .feedRows rows.reverse {keys := keys.reverse,archive := rows.reverse}
  have prefixRun := roundServiceMove .feedPrefix keys.reverse {query := rows,archive := rows.reverse}
  simp only [roundServiceSource,roundServiceDestination,roundServiceAfter,roundServicePut,roundServiceGet,roundServicePrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at park feed prefixRun
  apply roundServiceWithin (roundServiceThen (roundServiceThen park feed) prefixRun)
  omega

private theorem roundServiceInspectStep (path rows : List RoundServiceSymbol) :
    steinerUnaryThinRoundedServiceMachine.step
      (roundServiceCfg (some .inspect) {live := path,archive := rows.reverse}) =
      some (roundServiceCfg (some (.move .drainPath))
        {live := path.tail,keys := [roundServiceFlag path.isEmpty],archive := rows.reverse}) := by
  let tapes := roundServiceTapes {live := path,archive := rows.reverse}
  have flag : path.head?.isNone = path.isEmpty := by cases path <;> rfl
  change some (⟨some (.move .drainPath),roundServiceInitial,Function.update
    (Function.update tapes (roundServiceSlot .live) path.tail) (roundServiceSlot .keys)
      [roundServiceFlag path.head?.isNone]⟩ : steinerUnaryThinRoundedServiceMachine.Cfg) = _
  dsimp only [tapes]
  rw [flag,roundServiceTapeWrite,roundServiceTapeWrite]
  rfl

private def roundServiceFinish (path rows : List RoundServiceSymbol) :
    RoundServiceRun (roundServiceCfg (some .inspect) {live := path,archive := rows.reverse})
      (haltList steinerUnaryThinRoundedServiceMachine (roundServiceFlag path.isEmpty::rows))
      (path.length+rows.length+5) := by
  let flag := roundServiceFlag path.isEmpty
  have inspect := roundServiceOne (roundServiceInspectStep path rows)
  have drain := roundServiceMove .drainPath path.tail {keys := [flag],archive := rows.reverse}
  have restore := roundServiceMove .restore rows.reverse {keys := [flag]}
  have writeFlag := roundServiceMove .writeFlag [flag] {answer := rows}
  simp only [roundServiceSource,roundServiceDestination,roundServiceAfter,roundServicePut,roundServiceGet,
    roundServicePrepend,List.foldl_cons,List.foldl_nil,List.reverse_reverse,List.reverse_singleton,
    List.append_nil,List.singleton_append,List.length_reverse,List.length_singleton] at drain restore writeFlag
  rw [roundServiceHalt]
  have run := roundServiceThen (roundServiceThen (roundServiceThen inspect drain) restore) writeFlag
  apply roundServiceWithin run
  have shorter : path.tail.length ≤ path.length := by cases path <;> simp
  omega

private noncomputable def roundServiceRunPath (rows : List RoundServiceSymbol)
    {input output : List RoundServiceSymbol} {time : ℕ}
    (run : TM2OutputsInTime RoundServicePath input (some output) time) :
    RoundServiceRun (roundServiceCfg (some roundServicePathStart) {query := input,archive := rows.reverse})
      (haltList steinerUnaryThinRoundedServiceMachine (roundServiceFlag output.isEmpty::rows))
      (time+(output.length+rows.length+5)) := by
  have below (i : Fin 32) : (roundServicePathSlots i).val < 32 := i.isLt
  have first := roundServiceBoundary roundServicePathSlots below roundServicePathTag rfl .inspect roundServicePathStart
    [] rows 5 .query rfl input (initList RoundServicePath input) rfl rfl (fun _ => rfl)
  have last := roundServiceBoundary roundServicePathSlots below roundServicePathTag rfl .inspect .inspect
    [] rows 0 .live rfl output (haltList RoundServicePath output) rfl rfl (fun _ => rfl)
  have lifted := roundServiceMountRun roundServicePathSlots roundServicePathTag .inspect (roundServiceHeld [] rows)
    RoundServicePath.m roundServicePathCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact roundServiceThen lifted (roundServiceFinish output rows)

private theorem roundServiceEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- The rounded graph fits in the input frame, and path cleanup has a uniform bound. -/
noncomputable def steinerUnaryThinRoundedServiceTime (size : ℕ) : ℕ :=
  steinerUnaryThinRoundedRowsMachine_polytime.time.eval size+
    (1+steinerFinTM2PushBound steinerUnaryGraphShortestPathMachine)*
      steinerUnaryGraphShortestPathMachine_polytime.time.eval size+4*size+9

/-- Run the exact rounded selection and reachability check. -/
noncomputable def steinerUnaryThinRoundedServiceMachine_run {n : ℕ} (rows : List (BinaryThinThresholdRow n))
    (factor : List Bool) (cells : List (List Bool)) (source target : Fin n) :
    let input := encodeSteinerUnaryThinRoundedService rows factor cells source target
    TM2OutputsInTime steinerUnaryThinRoundedServiceMachine input
      (some (steinerUnaryThinRoundedServiceAnswer rows factor cells source target)) (steinerUnaryThinRoundedServiceTime input.length) := by
  let I := encodeSteinerUnaryThinRoundedService rows factor cells source target
  let X := I.length
  let A := roundServicePrefix source target
  let R := encodeSteinerUnaryThinRoundedRows rows factor cells
  let H := steinerUnaryThinRoundedRowsAnswer rows factor cells
  let arcs := steinerThinRoundedSampleArcs rows factor cells
  let J := encodeSteinerUnaryGraphShortestPath arcs source target
  let O := steinerUnaryGraphShortestPathAnswer arcs source target
  let p := steinerUnaryThinRoundedRowsMachine_polytime.time
  let q := steinerUnaryGraphShortestPathMachine_polytime.time
  let c := steinerFinTM2PushBound RoundServicePath
  have frame : X = A.length+1+R.length := by
    change (A++roundServiceMark::R).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have picked : H.length ≤ R.length := by
    apply (steinerUnaryThinRoundedRowsAnswer_length_le rows factor cells).trans
    unfold R encodeSteinerUnaryThinRoundedRows
    simp only [List.length_append,List.length_cons]
    omega
  have pathShape : J = A++H := by
    change encodeSteinerUnaryGraphShortestPath arcs source target = A++H
    rw [roundServicePathFrame]
    exact congrArg (A++·) (steinerUnaryThinRoundedRowsAnswer_arcs rows factor cells).symm
  have pathSize : J.length = A.length+H.length := by rw [pathShape,List.length_append]
  have roundTime := roundServiceEvalMono p (show R.length ≤ X by omega)
  have pathTime := roundServiceEvalMono q (show J.length ≤ X by omega)
  change p.eval R.length ≤ p.eval X at roundTime
  change q.eval J.length ≤ q.eval X at pathTime
  have start := roundServicePrepare A R (roundServicePrefixSafe source target)
  have selected := steinerUnaryThinRoundedRowsMachine_polytime.outputsFun ⟨n,rows,factor,cells⟩
  change TM2OutputsInTime RoundServiceRows (R.map id) (some (H.map id)) (p.eval R.length) at selected
  simp only [List.map_id] at selected
  have round := roundServiceRunRows A selected
  have feed := roundServiceFeed A H
  rw [← pathShape] at feed
  have query := steinerUnaryGraphShortestPathMachine_polytime.outputsFun ⟨n,arcs,source,target⟩
  change TM2OutputsInTime RoundServicePath (J.map id) (some (O.map id)) (q.eval J.length) at query
  simp only [List.map_id] at query
  have answerBound := steinerFinTM2OutputLength_le RoundServicePath query
  change O.length ≤ J.length+c*q.eval J.length at answerBound
  have cleanupTime := Nat.mul_le_mul_left c pathTime
  have run := roundServiceThen (roundServiceThen (roundServiceThen start round) feed) (roundServiceRunPath H query)
  change TM2OutputsInTime steinerUnaryThinRoundedServiceMachine I (some (roundServiceFlag O.isEmpty::H))
    (steinerUnaryThinRoundedServiceTime X)
  apply roundServiceWithin run
  change A.length+1+p.eval R.length+(A.length+2*H.length+3)+(q.eval J.length+(O.length+H.length+5)) ≤
    p.eval X+(1+c)*q.eval X+4*X+9
  rw [Nat.add_mul,Nat.one_mul]
  omega

/-- The native service decision has one transition polynomial in its original input length. -/
noncomputable def steinerUnaryThinRoundedServiceMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (BinaryThinThresholdRow n) × List Bool × List (List Bool) × Fin n × Fin n =>
        match input with
        | ⟨_,rows,factor,cells,source,target⟩ => encodeSteinerUnaryThinRoundedService rows factor cells source target)
      id (fun input => match input with
        | ⟨_,rows,factor,cells,source,target⟩ => steinerUnaryThinRoundedServiceAnswer rows factor cells source target) where
  tm := steinerUnaryThinRoundedServiceMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryThinRoundedRowsMachine_polytime.time+
    Polynomial.C (1+steinerFinTM2PushBound steinerUnaryGraphShortestPathMachine)*
      steinerUnaryGraphShortestPathMachine_polytime.time+Polynomial.C 4*Polynomial.X+Polynomial.C 9
  outputsFun input := by
    rcases input with ⟨n,rows,factor,cells,source,target⟩
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryThinRoundedServiceTime] using steinerUnaryThinRoundedServiceMachine_run rows factor cells source target

end OnlineReachabilityPreservers
