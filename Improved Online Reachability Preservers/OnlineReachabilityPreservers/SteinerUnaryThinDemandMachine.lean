import OnlineReachabilityPreservers.SteinerBinaryThinDemandWork
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryThinLoadStepMachine
import OnlineReachabilityPreservers.SteinerUnaryThinRoundedServiceMachine

/-! Complete the fractional update and the rounded service test for the same arrival. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinDemandSymbol := SteinerGraphSeedStartSymbol
private def thinDemandDivider : ThinDemandSymbol := steinerGraphSeedEarlyDivider
private def thinDemandTally : ThinDemandSymbol := steinerGraphSeedWordSymbol (some true)
private def thinDemandEnd : ThinDemandSymbol := steinerGraphSeedWordSymbol none
private def thinDemandHeader {n : ℕ} (samples : List (BinaryThinThresholdRow n)) (factor : List Bool) (demand : Fin n × Fin n) :
    List ThinDemandSymbol := encodeSteinerUnaryThinRoundedService samples factor [] demand.1 demand.2
private def thinDemandCells (cells : List (List Bool)) : List ThinDemandSymbol :=
  (encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol

/-- The rounding header precedes the fractional input for the same demand. -/
def encodeSteinerUnaryThinDemand {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ) :
    List ThinDemandSymbol :=
  thinDemandHeader samples factor demand++thinDemandDivider::encodeSteinerUnaryThinLoadStep arcs keys cells ceiling demand supply

/-- Return the miss bit, exact ordered rounded arcs, and a delimited update count and table. -/
def steinerUnaryThinDemandAnswer {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ) :
    List ThinDemandSymbol :=
  let updated := steinerThinLoadStep arcs keys cells ceiling demand supply
  steinerUnaryThinRoundedServiceAnswer samples factor updated.1 demand.1 demand.2++
    thinDemandDivider::encodeSteinerUnaryThinPreparedLoadLoopResult updated.1 updated.2

private theorem thinDemandLoadAnswer {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) :
    let updated := steinerThinLoadStep arcs keys cells ceiling demand supply
    steinerUnaryThinLoadStepAnswer arcs keys cells ceiling demand supply =
      List.replicate updated.2 thinDemandTally++thinDemandEnd::thinDemandCells updated.1 := by
  dsimp only
  let out := steinerThinLoadStep arcs keys cells ceiling demand supply
  change (List.replicate out.2 thinDemandTally++[thinDemandEnd])++thinDemandCells out.1 =
    List.replicate out.2 thinDemandTally++thinDemandEnd::thinDemandCells out.1
  rw [List.append_assoc]
  rfl

/-- The rounding input reads only the updated cells, after the same fixed header. -/
theorem encodeSteinerUnaryThinDemand_serviceInput {n : ℕ} (samples : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (cells : List (List Bool)) (demand : Fin n × Fin n) :
    encodeSteinerUnaryThinRoundedService samples factor cells demand.1 demand.2 =
      thinDemandHeader samples factor demand++thinDemandCells cells :=
  encodeSteinerUnaryThinRoundedService_cells samples factor cells demand.1 demand.2

private theorem thinDemandWordSafe (word : List (Option Bool)) :
    ∀ s ∈ word.map steinerGraphSeedWordSymbol, s ≠ thinDemandDivider := by
  intro s present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private theorem thinDemandSampleSafe {n : ℕ} (row : BinaryThinThresholdRow n) :
    ∀ s ∈ encodeSteinerUnaryThinRoundingSample row.arc row.sample, s ≠ thinDemandDivider := by
  intro s present
  change s ∈ encodeSteinerUnaryCutRowStream [row.arc]++
    (row.sample.map (steinerGraphSeedWordSymbol ∘ some)++[Sum.inl ()]) at present
  rcases List.mem_append.mp present with arc | sample
  · exact thinDemandWordSafe _ s arc
  · rcases List.mem_append.mp sample with bits | mark
    · obtain ⟨bit,_,rfl⟩ := List.mem_map.mp bits
      intro same
      cases same
    · obtain rfl := List.mem_singleton.mp mark
      intro same
      cases same

private theorem thinDemandHeaderSafe {n : ℕ} (samples : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (demand : Fin n × Fin n) : ∀ s ∈ thinDemandHeader samples factor demand, s ≠ thinDemandDivider := by
  intro s present
  change s ∈ encodeSteinerUnaryGraphShortestPath [] demand.1 demand.2++
    Sum.inl ()::(encodeSteinerUnaryThinRoundingSampleStream samples++
      Sum.inr (Sum.inl true)::encodeSteinerUnaryThinRoundingShared n factor []) at present
  rcases List.mem_append.mp present with query | rounding
  · change s ∈ (encodeSteinerUnaryGraphHopLookup [] demand.1 demand.2).map (Sum.inr ∘ Sum.inr) at query
    obtain ⟨bit,_,rfl⟩ := List.mem_map.mp query
    intro same
    cases same
  · rcases List.mem_cons.mp rounding with rfl | rounding
    · intro same
      cases same
    · rcases List.mem_append.mp rounding with all | shared
      · obtain ⟨row,_,entry⟩ := List.mem_flatMap.mp all
        exact thinDemandSampleSafe row s entry
      · rcases List.mem_cons.mp shared with rfl | shared
        · intro same
          cases same
        · change s ∈ (List.replicate n thinDemandTally++[steinerGraphSeedWordSymbol (some false)])++
            (factor.map (steinerGraphSeedWordSymbol ∘ some)++[Sum.inl ()]) at shared
          rcases List.mem_append.mp shared with base | rest
          · rcases List.mem_append.mp base with tally | last
            · obtain ⟨_,rfl⟩ := List.mem_replicate.mp tally
              intro same
              cases same
            · obtain rfl := List.mem_singleton.mp last
              intro same
              cases same
          · rcases List.mem_append.mp rest with bits | mark
            · obtain ⟨bit,_,rfl⟩ := List.mem_map.mp bits
              intro same
              cases same
            · obtain rfl := List.mem_singleton.mp mark
              intro same
              cases same

private theorem thinDemandServiceLength {n : ℕ} (samples : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (cells : List (List Bool)) (demand : Fin n × Fin n) :
    (steinerUnaryThinRoundedServiceAnswer samples factor cells demand.1 demand.2).length ≤
      (encodeSteinerUnaryThinRoundedService samples factor cells demand.1 demand.2).length := by
  unfold steinerUnaryThinRoundedServiceAnswer encodeSteinerUnaryThinRoundedService encodeSteinerUnaryThinRoundedRows
  simp only [List.length_append,List.length_cons]
  have length := steinerUnaryThinRoundedRowsAnswer_length_le samples factor cells
  omega


private abbrev ThinDemandFraction := steinerUnaryThinLoadStepMachine
private abbrev ThinDemandRound := steinerUnaryThinRoundedServiceMachine
private instance : Fintype ThinDemandFraction.Λ := ThinDemandFraction.ΛFin
private instance : Fintype ThinDemandFraction.σ := ThinDemandFraction.σFin
private instance : Fintype ThinDemandRound.Λ := ThinDemandRound.ΛFin
private instance : Fintype ThinDemandRound.σ := ThinDemandRound.σFin

private inductive ThinDemandMove where
  | collect | feedCells | feedHeader | restoreFraction | parkService | feedService
  deriving DecidableEq

private instance : Fintype ThinDemandMove where
  elems := {.collect,.feedCells,.feedHeader,.restoreFraction,.parkService,.feedService}
  complete := by intro p; cases p <;> simp

private inductive ThinDemandLabel where
  | prefix | readCount | move (part : ThinDemandMove) | separator
  | fractional (label : ThinDemandFraction.Λ) | rounded (label : ThinDemandRound.Λ)
  deriving Fintype

private inductive ThinDemandPort where
  | live | fraction | rounding | picked | header | archive | answer
  deriving DecidableEq

private def thinDemandSlot : ThinDemandPort → Fin 70
  | .live => 65
  | .fraction => 3
  | .rounding => 0
  | .picked => 33
  | .header => 67
  | .archive => 68
  | .answer => 69

private abbrev ThinDemandRegister := Option ThinDemandSymbol × ThinDemandFraction.σ × ThinDemandRound.σ
private abbrev ThinDemandCode := StackMachineTag.Program (Fin 70) ThinDemandSymbol ThinDemandLabel ThinDemandRegister

private def thinDemandInitial : ThinDemandRegister := (none,ThinDemandFraction.initialState,ThinDemandRound.initialState)
private def thinDemandNext (label : ThinDemandLabel) : ThinDemandCode :=
  load (fun _ => thinDemandInitial) (goto fun _ => label)
private def thinDemandStop : ThinDemandCode := load (fun _ => thinDemandInitial) halt
private def thinDemandPop (port : ThinDemandPort) (rest : ThinDemandCode) : ThinDemandCode :=
  pop (thinDemandSlot port) (fun _ s => (s,ThinDemandFraction.initialState,ThinDemandRound.initialState)) rest
private def thinDemandKeep (ports : List ThinDemandPort) (rest : ThinDemandCode) : ThinDemandCode :=
  ports.foldr (fun port code => push (thinDemandSlot port) (fun r => r.1.getD thinDemandDivider) code) rest

private def thinDemandFractionStart : ThinDemandLabel := .fractional ThinDemandFraction.main
private def thinDemandRoundStart : ThinDemandLabel := .rounded ThinDemandRound.main

private def thinDemandSource : ThinDemandMove → ThinDemandPort
  | .collect => .fraction
  | .feedCells => .answer
  | .feedHeader => .header
  | .restoreFraction | .feedService => .archive
  | .parkService => .picked

private def thinDemandDestination : ThinDemandMove → List ThinDemandPort
  | .collect => [.archive,.answer]
  | .feedCells | .feedHeader => [.rounding]
  | .restoreFraction | .feedService => [.answer]
  | .parkService => [.archive]

private def thinDemandAfter : ThinDemandMove → Option ThinDemandLabel
  | .collect => some (.move .feedCells)
  | .feedCells => some (.move .feedHeader)
  | .feedHeader => some thinDemandRoundStart
  | .restoreFraction => some .separator
  | .parkService => some (.move .feedService)
  | .feedService => none

private def thinDemandFractionTag :
    StackMachineTag ThinDemandSymbol ThinDemandSymbol ThinDemandFraction.Λ ThinDemandLabel
      ThinDemandFraction.σ ThinDemandRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,ThinDemandRound.initialState)
  readRegister r := r.2.1
  writeLabel := .fractional
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinDemandRoundTag :
    StackMachineTag ThinDemandSymbol ThinDemandSymbol ThinDemandRound.Λ ThinDemandLabel
      ThinDemandRound.σ ThinDemandRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,ThinDemandFraction.initialState,r)
  readRegister r := r.2.2
  writeLabel := .rounded
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinDemandSlots {k : ℕ} (fits : k ≤ 70) : Fin k ↪ Fin 70 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 70 → ℕ) same)

private def thinDemandFractionSlots : Fin 67 ↪ Fin 70 := thinDemandSlots (by decide)
private def thinDemandRoundSlots : Fin 35 ↪ Fin 70 := thinDemandSlots (by decide)

private def thinDemandProgram : ThinDemandLabel → ThinDemandCode
  | .prefix => thinDemandPop .live <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some thinDemandDivider)) (thinDemandNext thinDemandFractionStart)
          (thinDemandKeep [.header] (thinDemandNext .prefix)))
        thinDemandStop
  | .readCount => thinDemandPop .fraction <|
      branch (fun r => r.1.isSome)
        (thinDemandKeep [.archive] (branch (fun r => decide (r.1 = some thinDemandEnd))
          (thinDemandNext (.move .collect)) (thinDemandNext .readCount)))
        thinDemandStop
  | .move part => thinDemandPop (thinDemandSource part) <|
      branch (fun r => r.1.isSome) (thinDemandKeep (thinDemandDestination part) (thinDemandNext (.move part)))
        ((thinDemandAfter part).elim thinDemandStop thinDemandNext)
  | .separator => push (thinDemandSlot .answer) (fun _ => thinDemandDivider) (thinDemandNext (.move .parkService))
  | .fractional label => StackIndexEmbedding.statement thinDemandFractionSlots
      (thinDemandFractionTag.returningStatement .readCount (ThinDemandFraction.m label))
  | .rounded label => StackIndexEmbedding.statement thinDemandRoundSlots
      (thinDemandRoundTag.returningStatement (.move .restoreFraction) (ThinDemandRound.m label))

/-- Run the fractional update and rounded service query on the same arrival. -/
abbrev steinerUnaryThinDemandMachine : FinTM2 where
  K := Fin 70
  k₀ := 65
  k₁ := 69
  Γ _ := ThinDemandSymbol
  Λ := ThinDemandLabel
  main := .prefix
  σ := ThinDemandRegister
  initialState := thinDemandInitial
  m := thinDemandProgram

@[ext]
private structure ThinDemandWords where
  live : List ThinDemandSymbol := []
  fraction : List ThinDemandSymbol := []
  rounding : List ThinDemandSymbol := []
  picked : List ThinDemandSymbol := []
  header : List ThinDemandSymbol := []
  archive : List ThinDemandSymbol := []
  answer : List ThinDemandSymbol := []

private def thinDemandGet (words : ThinDemandWords) : ThinDemandPort → List ThinDemandSymbol
  | .live => words.live
  | .fraction => words.fraction
  | .rounding => words.rounding
  | .picked => words.picked
  | .header => words.header
  | .archive => words.archive
  | .answer => words.answer

private def thinDemandPut (words : ThinDemandWords) (port : ThinDemandPort)
    (word : List ThinDemandSymbol) : ThinDemandWords :=
  match port with
  | .live => {words with live := word}
  | .fraction => {words with fraction := word}
  | .rounding => {words with rounding := word}
  | .picked => {words with picked := word}
  | .header => {words with header := word}
  | .archive => {words with archive := word}
  | .answer => {words with answer := word}

private def thinDemandTapes (words : ThinDemandWords) (i : Fin 70) : List ThinDemandSymbol :=
  if i = 65 then words.live else if i = 3 then words.fraction else if i = 0 then words.rounding
  else if i = 33 then words.picked else if i = 67 then words.header else if i = 68 then words.archive
  else if i = 69 then words.answer else []

private def thinDemandCfg (label : Option ThinDemandLabel) (words : ThinDemandWords) : steinerUnaryThinDemandMachine.Cfg :=
  ⟨label,thinDemandInitial,thinDemandTapes words⟩

private abbrev ThinDemandRun (a b : steinerUnaryThinDemandMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinDemandMachine.step a (some b) time

private def thinDemandOne {a b : steinerUnaryThinDemandMachine.Cfg}
    (step : steinerUnaryThinDemandMachine.step a = some b) : ThinDemandRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def thinDemandThen {a b c : steinerUnaryThinDemandMachine.Cfg} {x y : ℕ}
    (first : ThinDemandRun a b x) (second : ThinDemandRun b c y) : ThinDemandRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def thinDemandWithin {a b : steinerUnaryThinDemandMachine.Cfg} {x y : ℕ}
    (run : ThinDemandRun a b x) (fits : x ≤ y) : ThinDemandRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem thinDemandTapeRead (words : ThinDemandWords) (port : ThinDemandPort) :
    thinDemandTapes words (thinDemandSlot port) = thinDemandGet words port := by
  cases port <;> rfl

private theorem thinDemandTapeWrite (words : ThinDemandWords) (port : ThinDemandPort) (data : List ThinDemandSymbol) :
    Function.update (thinDemandTapes words) (thinDemandSlot port) data =
      thinDemandTapes (thinDemandPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem thinDemandGetPut (words : ThinDemandWords) (port read : ThinDemandPort) (data : List ThinDemandSymbol) :
    thinDemandGet (thinDemandPut words port data) read = if read = port then data else thinDemandGet words read := by
  cases port <;> cases read <;> rfl

private theorem thinDemandPutPut (words : ThinDemandWords) (port : ThinDemandPort)
    (first second : List ThinDemandSymbol) :
    thinDemandPut (thinDemandPut words port first) port second = thinDemandPut words port second := by
  cases port <;> rfl

private theorem thinDemandWordsEq {a b : ThinDemandWords} (equal : ∀ port, thinDemandGet a port = thinDemandGet b port) :
    a = b :=
  ThinDemandWords.ext
    (equal .live) (equal .fraction) (equal .rounding) (equal .picked) (equal .header) (equal .archive) (equal .answer)

private def thinDemandPrepend (ports : List ThinDemandPort) (data : List ThinDemandSymbol)
    (words : ThinDemandWords) : ThinDemandWords :=
  ports.foldl (fun ws port => thinDemandPut ws port (data++thinDemandGet ws port)) words

private theorem thinDemandPrependRead (ports : List ThinDemandPort) (unique : ports.Nodup)
    (data : List ThinDemandSymbol) (words : ThinDemandWords) (port : ThinDemandPort) :
    thinDemandGet (thinDemandPrepend ports data words) port =
      if port ∈ ports then data++thinDemandGet words port else thinDemandGet words port := by
  induction ports generalizing words with
  | nil => simp [thinDemandPrepend]
  | cons first rest ih =>
    let next := thinDemandPut words first (data++thinDemandGet words first)
    have separate := List.nodup_cons.mp unique
    change thinDemandGet (thinDemandPrepend rest data next) port =
      if port ∈ first::rest then data++thinDemandGet words port else thinDemandGet words port
    rw [ih separate.2,thinDemandGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem thinDemandPrependEmpty (ports : List ThinDemandPort) (unique : ports.Nodup) (words : ThinDemandWords) :
    thinDemandPrepend ports [] words = words := by
  apply thinDemandWordsEq
  intro port
  simp only [thinDemandPrependRead ports unique,List.nil_append,ite_self]

private theorem thinDemandPrependAppend (ports : List ThinDemandPort) (unique : ports.Nodup)
    (first second : List ThinDemandSymbol) (words : ThinDemandWords) :
    thinDemandPrepend ports first (thinDemandPrepend ports second words) = thinDemandPrepend ports (first++second) words := by
  apply thinDemandWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [thinDemandPrependRead ports unique,present,List.append_assoc]

private theorem thinDemandPrependWrite (ports : List ThinDemandPort) (unique : ports.Nodup)
    (part : ThinDemandPort) (apart : part ∉ ports) (prefixWord data : List ThinDemandSymbol) (words : ThinDemandWords) :
    thinDemandPrepend ports prefixWord (thinDemandPut words part data) =
      thinDemandPut (thinDemandPrepend ports prefixWord words) part data := by
  apply thinDemandWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [thinDemandPrependRead ports unique,thinDemandGetPut,apart]
  · simp [thinDemandPrependRead ports unique,thinDemandGetPut,same]

private theorem thinDemandKeepStepAux (ports : List ThinDemandPort) (symbol : ThinDemandSymbol)
    (rest : ThinDemandCode) (words : ThinDemandWords) :
    TM2.stepAux (thinDemandKeep ports rest)
        (some symbol,ThinDemandFraction.initialState,ThinDemandRound.initialState)
        (thinDemandTapes words) =
      TM2.stepAux rest
        (some symbol,ThinDemandFraction.initialState,ThinDemandRound.initialState)
        (thinDemandTapes (thinDemandPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (thinDemandKeep ports rest) _ (Function.update (thinDemandTapes words) (thinDemandSlot port)
        (symbol::thinDemandTapes words (thinDemandSlot port))) = _
    rw [thinDemandTapeRead,thinDemandTapeWrite]
    exact ih _

private theorem thinDemandMoveUnique (part : ThinDemandMove) : (thinDemandDestination part).Nodup := by
  cases part <;> decide +revert

private theorem thinDemandMoveApart (part : ThinDemandMove) : thinDemandSource part ∉ thinDemandDestination part := by
  cases part <;> decide +revert

private theorem thinDemandMoveOne (part : ThinDemandMove) (symbol : ThinDemandSymbol) (tail : List ThinDemandSymbol)
    (words : ThinDemandWords) :
    steinerUnaryThinDemandMachine.step
      (thinDemandCfg (some (.move part)) (thinDemandPut words (thinDemandSource part) (symbol::tail))) =
      some (thinDemandCfg (some (.move part))
        (thinDemandPut (thinDemandPrepend (thinDemandDestination part) [symbol] words) (thinDemandSource part) tail)) := by
  change some (TM2.stepAux (thinDemandProgram (.move part)) thinDemandInitial
    (thinDemandTapes (thinDemandPut words (thinDemandSource part) (symbol::tail)))) = _
  simp only [thinDemandProgram,thinDemandPop,TM2.stepAux,thinDemandTapeRead,thinDemandGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,thinDemandTapeWrite,thinDemandPutPut]
  rw [thinDemandKeepStepAux,thinDemandPrependWrite _ (thinDemandMoveUnique part) _ (thinDemandMoveApart part)]
  rfl

private theorem thinDemandMoveLast (part : ThinDemandMove) (words : ThinDemandWords) :
    steinerUnaryThinDemandMachine.step
      (thinDemandCfg (some (.move part)) (thinDemandPut words (thinDemandSource part) [])) =
      some (thinDemandCfg (thinDemandAfter part) (thinDemandPut words (thinDemandSource part) [])) := by
  change some (TM2.stepAux (thinDemandProgram (.move part)) thinDemandInitial
    (thinDemandTapes (thinDemandPut words (thinDemandSource part) []))) = _
  simp only [thinDemandProgram,thinDemandPop,TM2.stepAux,thinDemandTapeRead,thinDemandGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,thinDemandTapeWrite,thinDemandPutPut]
  cases thinDemandAfter part <;> rfl

private def thinDemandMove (part : ThinDemandMove) (word : List ThinDemandSymbol) (words : ThinDemandWords) :
    ThinDemandRun (thinDemandCfg (some (.move part)) (thinDemandPut words (thinDemandSource part) word))
      (thinDemandCfg (thinDemandAfter part) (thinDemandPut
        (thinDemandPrepend (thinDemandDestination part) word.reverse words) (thinDemandSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,thinDemandPrependEmpty _ (thinDemandMoveUnique part)]
    exact thinDemandOne (thinDemandMoveLast part words)
  | cons symbol word ih =>
    have first := thinDemandOne (thinDemandMoveOne part symbol word words)
    have all := thinDemandThen first (ih (thinDemandPrepend (thinDemandDestination part) [symbol] words))
    rw [thinDemandPrependAppend _ (thinDemandMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem thinDemandInit (word : List ThinDemandSymbol) :
    initList steinerUnaryThinDemandMachine word = thinDemandCfg (some .prefix) {live := word} := by
  apply congrArg (fun stk : Fin 70 → List ThinDemandSymbol =>
    (⟨some .prefix,thinDemandInitial,stk⟩ : steinerUnaryThinDemandMachine.Cfg))
  funext i
  simp [steinerUnaryThinDemandMachine,thinDemandTapes]

private theorem thinDemandHalt (word : List ThinDemandSymbol) :
    haltList steinerUnaryThinDemandMachine word = thinDemandCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 70 → List ThinDemandSymbol =>
    (⟨none,thinDemandInitial,stk⟩ : steinerUnaryThinDemandMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem thinDemandReadOne (symbol : ThinDemandSymbol) (tail : List ThinDemandSymbol)
    (words : ThinDemandWords) (different : symbol ≠ thinDemandDivider) :
    steinerUnaryThinDemandMachine.step (thinDemandCfg (some .prefix) {words with live := symbol::tail}) =
      some (thinDemandCfg (some .prefix) {words with live := tail,header := symbol::words.header}) := by
  change some (TM2.stepAux (thinDemandProgram .prefix) thinDemandInitial
    (thinDemandTapes {words with live := symbol::tail})) = _
  simp only [thinDemandProgram,thinDemandPop,TM2.stepAux,thinDemandTapeRead,thinDemandGet,thinDemandTapeWrite,
    thinDemandPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.some.injEq,different,
    decide_false,Bool.cond_false]
  rw [thinDemandKeepStepAux]
  rfl

private theorem thinDemandEndPrefix (remaining : List ThinDemandSymbol) (words : ThinDemandWords) :
    steinerUnaryThinDemandMachine.step (thinDemandCfg (some .prefix) {words with live := thinDemandDivider::remaining}) =
      some (thinDemandCfg (some thinDemandFractionStart) {words with live := remaining}) := by
  change some (⟨some thinDemandFractionStart,thinDemandInitial,Function.update
    (thinDemandTapes {words with live := thinDemandDivider::remaining}) (thinDemandSlot .live) remaining⟩ :
    steinerUnaryThinDemandMachine.Cfg) = _
  rw [thinDemandTapeWrite]
  rfl

private def thinDemandScan (keys remaining : List ThinDemandSymbol) (words : ThinDemandWords)
    (safe : ∀ s ∈ keys, s ≠ thinDemandDivider) :
    ThinDemandRun (thinDemandCfg (some .prefix) {words with live := keys++thinDemandDivider::remaining})
      (thinDemandCfg (some thinDemandFractionStart) {words with live := remaining,header := keys.reverse++words.header})
      (keys.length+1) := by
  induction keys generalizing words with
  | nil => exact thinDemandOne (thinDemandEndPrefix remaining words)
  | cons symbol keys ih =>
    have first := thinDemandOne (thinDemandReadOne symbol (keys++thinDemandDivider::remaining) words
      (safe symbol List.mem_cons_self))
    have rest := ih {words with header := symbol::words.header}
      (fun s present => safe s (List.mem_cons_of_mem _ present))
    have both := thinDemandThen first rest
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    apply thinDemandWithin both
    omega

private def thinDemandPrepare (keys body : List ThinDemandSymbol) (safe : ∀ s ∈ keys, s ≠ thinDemandDivider) :
    ThinDemandRun (initList steinerUnaryThinDemandMachine (keys++thinDemandDivider::body))
      (thinDemandCfg (some thinDemandFractionStart) {header := keys.reverse,live := body}) (keys.length+1) := by
  rw [thinDemandInit]
  simpa only [List.append_nil] using thinDemandScan keys body {} safe

private theorem thinDemandHeldBelow (header archived : List ThinDemandSymbol) (i : Fin 70) (below : i.val < 67) :
    thinDemandTapes {header := header,archive := archived} i = [] := by
  have apart (j : Fin 70) (above : 67 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [thinDemandTapes,apart 67 (by decide),apart 68 (by decide)]

private theorem thinDemandBoundary {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 70) (below : ∀ i, (slot i).val < 67)
    (tag : StackMachineTag ThinDemandSymbol ThinDemandSymbol L ThinDemandLabel R ThinDemandRegister) (write : tag.writeSymbol = id)
    (returnTo label : ThinDemandLabel) (header archived : List ThinDemandSymbol)
    (port : Fin k) (hostPort : ThinDemandPort) (portEq : slot port = thinDemandSlot hostPort)
    (word : List ThinDemandSymbol) (cfg : TM2.Cfg (fun _ : Fin k => ThinDemandSymbol) L R)
    (atLabel : (tag.returningConfiguration returnTo cfg).l = some label) (atRegister : tag.writeRegister cfg.var = thinDemandInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn slot tag returnTo (thinDemandTapes {header := header,archive := archived}) cfg =
      thinDemandCfg (some label) (thinDemandPut {header := header,archive := archived} hostPort word) := by
  rw [StackIndexEmbedding.mountedReturn_singleton slot tag returnTo _
    (fun i => thinDemandHeldBelow header archived _ (below i)) write cfg port word label _ atLabel atRegister atTapes,
    portEq,thinDemandTapeWrite]
  rfl

private noncomputable def thinDemandRunFraction (header : List ThinDemandSymbol)
    {input output : List ThinDemandSymbol} {time : ℕ}
    (run : TM2OutputsInTime ThinDemandFraction input (some output) time) :
    ThinDemandRun (thinDemandCfg (some thinDemandFractionStart) {live := input,header := header.reverse})
      (thinDemandCfg (some .readCount) {fraction := output,header := header.reverse}) time := by
  have below (i : Fin 67) : (thinDemandFractionSlots i).val < 67 := i.isLt
  have first := thinDemandBoundary thinDemandFractionSlots below thinDemandFractionTag rfl .readCount thinDemandFractionStart
    header.reverse [] 65 .live rfl input (initList ThinDemandFraction input) rfl rfl (fun _ => rfl)
  have last := thinDemandBoundary thinDemandFractionSlots below thinDemandFractionTag rfl .readCount .readCount
    header.reverse [] 3 .fraction rfl output (haltList ThinDemandFraction output) rfl rfl (fun _ => rfl)
  have mounted := StackIndexEmbedding.mountedReturn_run thinDemandFractionSlots thinDemandFractionTag .readCount
    (thinDemandTapes {header := header.reverse}) (base := ThinDemandFraction.m) (host := thinDemandProgram) (fun _ => rfl) run
  rw [first,last] at mounted
  exact mounted

private theorem thinDemandCountSymbol (symbol : ThinDemandSymbol) (tail header saved : List ThinDemandSymbol) :
    steinerUnaryThinDemandMachine.step
      (thinDemandCfg (some .readCount) {fraction := symbol::tail,header := header,archive := saved}) =
      some (thinDemandCfg (some (if symbol = thinDemandEnd then .move .collect else .readCount))
        {fraction := tail,header := header,archive := symbol::saved}) := by
  change some (TM2.stepAux (thinDemandProgram .readCount) thinDemandInitial
    (thinDemandTapes {fraction := symbol::tail,header := header,archive := saved})) = _
  simp only [thinDemandProgram,thinDemandPop,TM2.stepAux,thinDemandTapeRead,thinDemandGet,thinDemandTapeWrite,
    thinDemandPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true]
  rw [thinDemandKeepStepAux]
  by_cases isEnd : symbol = thinDemandEnd
  · simp only [TM2.stepAux,isEnd,decide_true,Bool.cond_true,ite_true]
    rfl
  · simp only [TM2.stepAux,Option.some.injEq,isEnd,decide_false,Bool.cond_false,ite_false]
    rfl

private def thinDemandCount (count : ℕ) (cells header saved : List ThinDemandSymbol) :
    ThinDemandRun
      (thinDemandCfg (some .readCount) {
        fraction := List.replicate count thinDemandTally++thinDemandEnd::cells
        header := header
        archive := saved })
      (thinDemandCfg (some (.move .collect)) {
        fraction := cells
        header := header
        archive := (List.replicate count thinDemandTally++[thinDemandEnd]).reverse++saved }) (count+1) := by
  induction count generalizing saved with
  | zero =>
    have first := thinDemandOne (thinDemandCountSymbol thinDemandEnd cells header saved)
    simpa only [ite_true,List.replicate_zero,List.nil_append,List.reverse_singleton,List.singleton_append] using first
  | succ count ih =>
    have different : thinDemandTally ≠ thinDemandEnd := by decide
    have first := thinDemandOne (thinDemandCountSymbol thinDemandTally
      (List.replicate count thinDemandTally++thinDemandEnd::cells) header saved)
    simp only [different,ite_false] at first
    have run := thinDemandThen first (ih (thinDemandTally::saved))
    simpa only [List.replicate_succ,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using run

private def thinDemandFeedRounded (header cells : List ThinDemandSymbol) (count : ℕ) :
    let key := List.replicate count thinDemandTally++[thinDemandEnd]
    let fraction := key++cells
    ThinDemandRun (thinDemandCfg (some .readCount) {fraction := fraction,header := header.reverse})
      (thinDemandCfg (some thinDemandRoundStart) {rounding := header++cells,archive := fraction.reverse})
      (fraction.length+cells.length+header.length+3) := by
  let key := List.replicate count thinDemandTally++[thinDemandEnd]
  have scan := thinDemandCount count cells header.reverse []
  have collect := thinDemandMove .collect cells {header := header.reverse,archive := key.reverse}
  have table := thinDemandMove .feedCells cells.reverse {header := header.reverse,archive := cells.reverse++key.reverse}
  have prefixRun := thinDemandMove .feedHeader header.reverse {rounding := cells,archive := cells.reverse++key.reverse}
  simp only [thinDemandSource,thinDemandDestination,thinDemandAfter,thinDemandPut,thinDemandGet,thinDemandPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at collect table prefixRun scan
  change ThinDemandRun (thinDemandCfg (some .readCount) {fraction := key++cells,header := header.reverse})
    (thinDemandCfg (some thinDemandRoundStart) {rounding := header++cells,archive := (key++cells).reverse})
    ((key++cells).length+cells.length+header.length+3)
  rw [List.reverse_append,List.length_append]
  have scanShape : List.replicate count thinDemandTally++thinDemandEnd::cells = key++cells := by
    simp only [key,List.append_assoc,List.singleton_append]
  rw [scanShape] at scan
  have run := thinDemandThen (thinDemandThen (thinDemandThen scan collect) table) prefixRun
  apply thinDemandWithin run
  simp only [key,List.length_append,List.length_replicate,List.length_singleton]
  omega

private noncomputable def thinDemandRunRound (fraction : List ThinDemandSymbol)
    {input output : List ThinDemandSymbol} {time : ℕ}
    (run : TM2OutputsInTime ThinDemandRound input (some output) time) :
    ThinDemandRun (thinDemandCfg (some thinDemandRoundStart) {rounding := input,archive := fraction.reverse})
      (thinDemandCfg (some (.move .restoreFraction)) {picked := output,archive := fraction.reverse}) time := by
  let ret : ThinDemandLabel := .move .restoreFraction
  have below (i : Fin 35) : (thinDemandRoundSlots i).val < 67 := i.isLt.trans_le (by decide)
  have first := thinDemandBoundary thinDemandRoundSlots below thinDemandRoundTag rfl ret thinDemandRoundStart
    [] fraction.reverse 0 .rounding rfl input (initList ThinDemandRound input) rfl rfl (fun _ => rfl)
  have last := thinDemandBoundary thinDemandRoundSlots below thinDemandRoundTag rfl ret ret
    [] fraction.reverse 33 .picked rfl output (haltList ThinDemandRound output) rfl rfl (fun _ => rfl)
  have mounted := StackIndexEmbedding.mountedReturn_run thinDemandRoundSlots thinDemandRoundTag ret
    (thinDemandTapes {archive := fraction.reverse}) (base := ThinDemandRound.m) (host := thinDemandProgram) (fun _ => rfl) run
  rw [first,last] at mounted
  exact mounted

private theorem thinDemandDividerStep (fraction service : List ThinDemandSymbol) :
    steinerUnaryThinDemandMachine.step (thinDemandCfg (some .separator) {picked := service,answer := fraction}) =
      some (thinDemandCfg (some (.move .parkService)) {picked := service,answer := thinDemandDivider::fraction}) := by
  change some (⟨some (.move .parkService),thinDemandInitial,Function.update
    (thinDemandTapes {picked := service,answer := fraction}) (thinDemandSlot .answer)
      (thinDemandDivider::fraction)⟩ : steinerUnaryThinDemandMachine.Cfg) = _
  rw [thinDemandTapeWrite]
  rfl

private def thinDemandFinish (fraction service : List ThinDemandSymbol) :
    ThinDemandRun (thinDemandCfg (some (.move .restoreFraction)) {picked := service,archive := fraction.reverse})
      (haltList steinerUnaryThinDemandMachine (service++thinDemandDivider::fraction))
      (fraction.length+2*service.length+4) := by
  have restore := thinDemandMove .restoreFraction fraction.reverse {picked := service}
  have separator := thinDemandOne (thinDemandDividerStep fraction service)
  have park := thinDemandMove .parkService service {answer := thinDemandDivider::fraction}
  have feed := thinDemandMove .feedService service.reverse {answer := thinDemandDivider::fraction}
  simp only [thinDemandSource,thinDemandDestination,thinDemandAfter,thinDemandPut,thinDemandGet,thinDemandPrepend,
    List.foldl_cons,List.foldl_nil,List.reverse_reverse,List.append_nil,List.length_reverse] at restore park feed
  rw [thinDemandHalt]
  apply thinDemandWithin (thinDemandThen (thinDemandThen (thinDemandThen restore separator) park) feed)
  omega

private theorem thinDemandEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

private noncomputable def thinDemandHandoffSize (size : ℕ) : ℕ :=
  size+steinerFinTM2PushBound ThinDemandFraction*steinerUnaryThinLoadStepMachine_polytime.time.eval size

/-- The native clock allows for the actual returned table, both subroutines, and the tape transfers. -/
noncomputable def steinerUnaryThinDemandTime (size : ℕ) : ℕ :=
  let image := thinDemandHandoffSize size
  steinerUnaryThinLoadStepMachine_polytime.time.eval size+
    steinerUnaryThinRoundedServiceMachine_polytime.time.eval image+5*image+8

/-- On a valid encoded frame the machine passes exactly the updated loads to rounding. -/
noncomputable def steinerUnaryThinDemandMachine_run {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ) :
    let input := encodeSteinerUnaryThinDemand arcs keys cells ceiling factor samples demand supply
    TM2OutputsInTime steinerUnaryThinDemandMachine input
      (some (steinerUnaryThinDemandAnswer arcs keys cells ceiling factor samples demand supply))
      (steinerUnaryThinDemandTime input.length) := by
  let A := thinDemandHeader samples factor demand
  let I := encodeSteinerUnaryThinLoadStep arcs keys cells ceiling demand supply
  let X := (encodeSteinerUnaryThinDemand arcs keys cells ceiling factor samples demand supply).length
  let U := steinerThinLoadStep arcs keys cells ceiling demand supply
  let B := steinerUnaryThinLoadStepAnswer arcs keys cells ceiling demand supply
  let T := thinDemandCells U.1
  let J := encodeSteinerUnaryThinRoundedService samples factor U.1 demand.1 demand.2
  let S := steinerUnaryThinRoundedServiceAnswer samples factor U.1 demand.1 demand.2
  let p := steinerUnaryThinLoadStepMachine_polytime.time
  let q := steinerUnaryThinRoundedServiceMachine_polytime.time
  let c := steinerFinTM2PushBound ThinDemandFraction
  let Z := X+c*p.eval X
  have inputSize : X = A.length+1+I.length := by
    change (A++thinDemandDivider::I).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have fractionFits := thinDemandEvalMono p (show I.length ≤ X by omega)
  change p.eval I.length ≤ p.eval X at fractionFits
  have fractionRun := steinerUnaryThinLoadStepMachine_polytime.outputsFun ⟨n,arcs,keys,cells,ceiling,demand,supply⟩
  change TM2OutputsInTime ThinDemandFraction (I.map id) (some (B.map id)) (p.eval I.length) at fractionRun
  simp only [List.map_id] at fractionRun
  have fractionBound := steinerFinTM2OutputLength_le ThinDemandFraction fractionRun
  change B.length ≤ I.length+c*p.eval I.length at fractionBound
  have returnedFits : A.length+B.length ≤ Z := by
    have timeBound := Nat.mul_le_mul_left c fractionFits
    change A.length+B.length ≤ X+c*p.eval X
    omega
  have shapeB : B = (List.replicate U.2 thinDemandTally++[thinDemandEnd])++T := by
    change steinerUnaryThinLoadStepAnswer arcs keys cells ceiling demand supply = _
    rw [thinDemandLoadAnswer]
    simp only [U,T,List.append_assoc,List.singleton_append]
  have tableBound : T.length ≤ B.length := by rw [shapeB,List.length_append]; omega
  have shapeJ : J = A++T := encodeSteinerUnaryThinDemand_serviceInput samples factor U.1 demand
  have serviceSize : J.length = A.length+T.length := by rw [shapeJ,List.length_append]
  have serviceFits := thinDemandEvalMono q (show J.length ≤ Z by omega)
  change q.eval J.length ≤ q.eval Z at serviceFits
  have serviceBound : S.length ≤ J.length := thinDemandServiceLength samples factor U.1 demand
  have start := thinDemandPrepare A I (thinDemandHeaderSafe samples factor demand)
  have update := thinDemandRunFraction A fractionRun
  have feed := thinDemandFeedRounded A T U.2
  change ThinDemandRun
    (thinDemandCfg (some .readCount) {
      fraction := (List.replicate U.2 thinDemandTally++[thinDemandEnd])++T
      header := A.reverse })
    (thinDemandCfg (some thinDemandRoundStart) {
      rounding := A++T
      archive := ((List.replicate U.2 thinDemandTally++[thinDemandEnd])++T).reverse })
    (((List.replicate U.2 thinDemandTally++[thinDemandEnd])++T).length+T.length+A.length+3) at feed
  rw [← shapeB,← shapeJ] at feed
  have serviceRun := steinerUnaryThinRoundedServiceMachine_polytime.outputsFun ⟨n,samples,factor,U.1,demand.1,demand.2⟩
  change TM2OutputsInTime ThinDemandRound (J.map id) (some (S.map id)) (q.eval J.length) at serviceRun
  simp only [List.map_id] at serviceRun
  have rounded := thinDemandRunRound B serviceRun
  have finish := thinDemandFinish B S
  change ThinDemandRun (initList steinerUnaryThinDemandMachine (A++thinDemandDivider::I))
    (haltList steinerUnaryThinDemandMachine (S++thinDemandDivider::B)) (steinerUnaryThinDemandTime X)
  apply thinDemandWithin (thinDemandThen (thinDemandThen (thinDemandThen (thinDemandThen start update) feed) rounded) finish)
  change A.length+1+p.eval I.length+(B.length+T.length+A.length+3)+q.eval J.length+(B.length+2*S.length+4) ≤
    p.eval X+q.eval Z+5*Z+8
  omega

private noncomputable def thinDemandHandoffPolynomial : Polynomial ℕ :=
  Polynomial.X+Polynomial.C (steinerFinTM2PushBound ThinDemandFraction)*steinerUnaryThinLoadStepMachine_polytime.time

/-- Both native phases run in one polynomial of the original demand frame. -/
noncomputable def steinerUnaryThinDemandMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List (List Bool) ×
          List Bool × List Bool × List (BinaryThinThresholdRow n) × (Fin n × Fin n) × ℕ =>
        match input with
        | ⟨_,arcs,keys,cells,ceiling,factor,samples,demand,supply⟩ =>
          encodeSteinerUnaryThinDemand arcs keys cells ceiling factor samples demand supply)
      id (fun input => match input with
        | ⟨_,arcs,keys,cells,ceiling,factor,samples,demand,supply⟩ =>
          steinerUnaryThinDemandAnswer arcs keys cells ceiling factor samples demand supply) where
  tm := steinerUnaryThinDemandMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryThinLoadStepMachine_polytime.time+
    steinerUnaryThinRoundedServiceMachine_polytime.time.comp thinDemandHandoffPolynomial+
    Polynomial.C 5*thinDemandHandoffPolynomial+Polynomial.C 8
  outputsFun input := by
    rcases input with ⟨n,arcs,keys,cells,ceiling,factor,samples,demand,supply⟩
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,steinerUnaryThinDemandTime,thinDemandHandoffSize,thinDemandHandoffPolynomial] using
      steinerUnaryThinDemandMachine_run arcs keys cells ceiling factor samples demand supply

/-- For a feasible original demand, the updated table covers its cut and
the returned rounded graph and miss bit use exactly those updated loads. -/
theorem steinerUnaryThinDemand_refines {n labels width : ℕ}
    (arcs keys : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (reachable : Reach arcs.toFinset demand.1 demand.2) (simple : arcs.Nodup) (complete : ∀ e, e ∈ keys)
    (code : Fin n → List Bool) (numeric : ∀ v, binaryWordValue (code v) = v.val)
    (bounded : ∀ v, (code v).length ≤ labels) (base ceiling factor : List Bool)
    (size : binaryWordValue base = n) (supply : binaryWordValue ceiling = arcs.toFinset.card)
    (widthFits : arcs.toFinset.card.log2+1 < 2^width) (table : FinThinLoadTable n) (cells : List (List Bool))
    (encoded : EncodesThinLoadTable table cells width) (invariant : ∀ e ∈ arcs.toFinset, table.read e ≤ arcs.toFinset.card.log2+1)
    (samples : List (BinaryThinThresholdRow n)) :
    let graph := arcs.toFinset
    let updated := steinerThinLoadStep arcs keys cells ceiling demand graph.card
    let rounded := roundedFromThinThresholdRows (samples.map BinaryThinThresholdRow.reference).toFinset (binaryWordValue factor)
    ∃ ending : FinThinLoadTable n, EncodesThinLoadTable ending updated.1 width ∧
      ending.read = thinCoverStep graph demand table.read ∧ CutCovered graph demand ending.read ∧
      updated.2 ≤ graph.card*(graph.card.log2+1) ∧ (∀ e ∈ graph, ending.read e ≤ graph.card.log2+1) ∧
      (steinerThinRoundedSampleArcs samples factor updated.1).toFinset = rounded ending.read ∧
      steinerThinRoundedServiceFlag samples factor updated.1 demand.1 demand.2 =
        decide (demand.1 ∉ reaches (rounded ending.read) demand.2) := by
  dsimp only
  let updated := steinerThinLoadStep arcs keys cells ceiling demand arcs.toFinset.card
  obtain ⟨ending,represented,loads,covered,count,bound⟩ := steinerThinLoadStep_refines arcs keys demand reachable simple
    complete code numeric bounded base ceiling size supply widthFits table cells encoded invariant
  change EncodesThinLoadTable ending updated.1 width at represented
  change updated.2 ≤ _ at count
  have kept : (steinerThinRoundedSampleArcs samples factor updated.1).toFinset =
      roundedFromThinThresholdRows (samples.map BinaryThinThresholdRow.reference).toFinset (binaryWordValue factor) ending.read := by
    rw [steinerThinRoundedSampleArcs_value samples factor updated.1 ending represented]
    apply Finset.ext
    intro arc
    simp only [roundedFromThinThresholdRows,Finset.mem_image,Finset.mem_filter,List.mem_toFinset,List.mem_map,
      List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨row,⟨member,passes⟩,equal⟩
      exact ⟨row.reference,⟨⟨row,member,rfl⟩,passes⟩,equal⟩
    · rintro ⟨_,⟨⟨row,member,rfl⟩,passes⟩,equal⟩
      exact ⟨row,⟨member,passes⟩,equal⟩
  refine ⟨ending,represented,loads,covered,count,bound,kept,?_⟩
  rw [steinerThinRoundedServiceFlag_value,kept]

/-- The full native result agrees with the existing binary per-demand routine. -/
theorem steinerUnaryThinDemand_binary {n labels sampleWidth width : ℕ}
    (arcs keys : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (reachable : Reach arcs.toFinset demand.1 demand.2) (simple : arcs.Nodup) (complete : ∀ e, e ∈ keys)
    (code : Fin n → List Bool) (numeric : ∀ v, binaryWordValue (code v) = v.val)
    (bounded : ∀ v, (code v).length ≤ labels) (base ceiling factor : List Bool)
    (size : binaryWordValue base = n) (supply : binaryWordValue ceiling = arcs.toFinset.card)
    (widthFits : arcs.toFinset.card.log2+1 < 2^width) (table : FinThinLoadTable n) (cells : List (List Bool))
    (encoded : EncodesThinLoadTable table cells width) (invariant : ∀ e ∈ arcs.toFinset, table.read e ≤ arcs.toFinset.card.log2+1)
    (samples : List (BinaryThinThresholdRow n))
    (bounds : ∀ row ∈ samples, BinaryThinArcMatches labels row.labels row.arc ∧ row.sample.length ≤ sampleWidth)
    (matchLabels : ∀ row ∈ samples, row.labels = (code row.arc.1,code row.arc.2)) :
    let count := arcs.toFinset.card
    let updated := steinerThinLoadStep arcs keys cells ceiling demand count
    (binaryThinDemandWithWork (binaryEncodeArcs code arcs) (binaryEncodeArcs code keys)
      base ceiling factor cells samples (code demand.1) (code demand.2) n count (steinerThinLoadFuel count)).1 =
      ⟨updated.1,updated.2,binaryEncodeArcs code (steinerThinRoundedSampleArcs samples factor updated.1),
        steinerThinRoundedServiceFlag samples factor updated.1 demand.1 demand.2⟩ := by
  dsimp only
  let updated := steinerThinLoadStep arcs keys cells ceiling demand arcs.toFinset.card
  have update := steinerThinLoadLoop_binary arcs keys cells base ceiling demand arcs.toFinset.card
    (steinerThinLoadFuel arcs.toFinset.card) code labels size numeric bounded
  change (binaryThinLoopWithWork (binaryEncodeArcs code arcs) (binaryEncodeArcs code keys) base ceiling
    (code demand.1) (code demand.2) n arcs.toFinset.card (steinerThinLoadFuel arcs.toFinset.card) cells).1 = updated at update
  obtain ⟨ending,represented,_,_,_,_,_⟩ := steinerUnaryThinDemand_refines arcs keys demand reachable simple
    complete code numeric bounded base ceiling factor size supply widthFits table cells encoded invariant samples
  change EncodesThinLoadTable ending updated.1 width at represented
  have injective : Function.Injective code := fun a b eq =>
    Fin.ext ((numeric a).symm.trans ((congrArg binaryWordValue eq).trans (numeric b)))
  have miss := steinerThinRoundedServiceFlag_binary ending base factor updated.1 samples represented size
    bounds code injective bounded matchLabels demand.1 demand.2
  change (!((binaryReachTestListWithWork (roundBinaryThinEncodedRowsWithWork base factor updated.1 samples).1
    (code demand.1) (code demand.2) n).1)) = _ at miss
  have exactRows := (roundBinaryThinEncodedRowsWithWork_spec ending base factor updated.1 samples represented size bounds).1
  have kept : (roundBinaryThinEncodedRowsWithWork base factor updated.1 samples).1 =
      binaryEncodeArcs code (steinerThinRoundedSampleArcs samples factor updated.1) := by
    rw [exactRows,steinerThinRoundedSampleArcs_value samples factor updated.1 ending represented,binaryEncodeArcs,List.map_map]
    apply List.map_congr_left
    intro row member
    exact matchLabels row (List.mem_filter.mp member).1
  unfold binaryThinDemandWithWork binaryThinRoundedTrialWithWork
  dsimp only
  rw [update,kept]
  rw [kept] at miss
  rw [miss]

/-- The two static demand fragments share one newly supplied load table. -/
def encodeSteinerUnaryThinDemandCellFrame {n : ℕ} (arcs keys : List (Fin n × Fin n))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ) :
    List ThinDemandSymbol × List ThinDemandSymbol :=
  let frame := encodeSteinerUnaryThinLoadStepCellFrame arcs keys ceiling demand supply
  (thinDemandHeader samples factor demand++thinDemandDivider::frame.1,frame.2)

theorem encodeSteinerUnaryThinDemand_cells {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ) :
    let frame := encodeSteinerUnaryThinDemandCellFrame arcs keys ceiling factor samples demand supply
    encodeSteinerUnaryThinDemand arcs keys cells ceiling factor samples demand supply =
      frame.1++thinDemandCells cells++frame.2 := by
  unfold encodeSteinerUnaryThinDemand encodeSteinerUnaryThinDemandCellFrame thinDemandCells
  rw [encodeSteinerUnaryThinLoadStep_cells]
  simp only [List.append_assoc,List.cons_append]

/-- Expose the two results and the count delimiter for a subsequent arrival. -/
theorem steinerUnaryThinDemandAnswer_payload {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ) :
    let updated := steinerThinLoadStep arcs keys cells ceiling demand supply
    steinerUnaryThinDemandAnswer arcs keys cells ceiling factor samples demand supply =
      steinerUnaryThinRoundedServiceAnswer samples factor updated.1 demand.1 demand.2++
        steinerGraphSeedEarlyDivider::(List.replicate updated.2 (steinerGraphSeedWordSymbol (some true))++
          steinerGraphSeedWordSymbol none::(encodeSteinerUnaryBitCells updated.1).map steinerGraphSeedWordSymbol) := by
  dsimp only
  let updated := steinerThinLoadStep arcs keys cells ceiling demand supply
  exact congrArg (fun tail => steinerUnaryThinRoundedServiceAnswer samples factor updated.1 demand.1 demand.2++
    steinerGraphSeedEarlyDivider::tail) (thinDemandLoadAnswer arcs keys cells ceiling demand supply)

end OnlineReachabilityPreservers
