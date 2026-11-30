import OnlineReachabilityPreservers.SteinerUnaryForestOriginalReplayGraphSetupMachine

/-! Construct the exact initial early context from one raw graph and the supplied fair-bit tape. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ReplayContextSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev ReplayContextWord := List ReplayContextSymbol

private def replayContextBoundary : ReplayContextSymbol := Sum.inl ()
private def replayContextRaw (atom : SteinerUnaryCappedRowsSymbol) : ReplayContextSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr atom)))
private def replayContextReadRaw : ReplayContextSymbol → Option SteinerUnaryCappedRowsSymbol
  | .inr (.inl (.inr (.inr atom))) => some atom
  | _ => none
private def replayContextTally : SteinerUnaryCappedRowsSymbol := Sum.inr (some true)
private def replayContextCountEnd : SteinerUnaryCappedRowsSymbol := Sum.inr none

private def replayContextFixed (atom : SteinerForestOriginalRankedTierSymbol) : ReplayContextSymbol :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl atom))))))
private def replayContextFixedBoundary : ReplayContextSymbol := Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
private def replayContextFrame (atom : SteinerForestRankedTierFrameSymbol) : ReplayContextSymbol :=
  replayContextFixed (Sum.inr (Sum.inl atom))

private def replayContextCapacity (atom : SteinerForestWeightedStartupSymbol) : ReplayContextSymbol :=
  replayContextFrame (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl atom)))))
private def replayContextPrice (atom : SteinerForestPriceFramesSymbol) : ReplayContextSymbol :=
  replayContextCapacity (steinerForestOriginalStartupPriceSymbol (steinerForestPriceTableInputSymbol atom))
private def replayContextCard (atom : Option Bool) : ReplayContextSymbol :=
  replayContextPrice (steinerForestPriceFramesRowSymbol atom)
private def replayContextPriceGraph (atom : SteinerUnaryCappedRowsSymbol) : ReplayContextSymbol :=
  replayContextPrice (Sum.inr (Sum.inr (Sum.inr atom)))
private def replayContextPriceDivider : ReplayContextSymbol := replayContextPrice (Sum.inr (Sum.inr (Sum.inl ())))
private def replayContextPriceStart : ReplayContextSymbol := replayContextPrice (Sum.inl ())
private def replayContextPriceEnd : ReplayContextSymbol := replayContextCapacity steinerForestWeightedStartupBoundary
private def replayContextHeadEnd : ReplayContextSymbol := replayContextFrame (Sum.inl ())
private def replayContextJoin : ReplayContextSymbol := replayContextFixed (Sum.inl ())

private def replayContextDraw : SteinerForestOriginalRankedDrawSymbol → ReplayContextSymbol
  | .inl packet => replayContextFrame (Sum.inr (Sum.inr packet))
  | .inr item => replayContextFixed (Sum.inr (Sum.inr item))
private def replayContextAddressTag : SteinerSeedLowCellLookupSymbol → SteinerForestOriginalRankedDrawSymbol
  | .inr (.inr (.inl false)) => Sum.inl (Sum.inr (Sum.inl (Sum.inl ())))
  | .inr (.inr (.inr (.inr token))) => Sum.inl (Sum.inr (Sum.inl (Sum.inr token)))
  | token => Sum.inr (Sum.inl token)
private def replayContextAddress (atom : SteinerUnaryCappedRowsSymbol) : ReplayContextSymbol :=
  replayContextDraw (replayContextAddressTag (steinerForestSeedQueryDimensionWire atom))
private def replayContextAddressEnd : ReplayContextSymbol := replayContextDraw (replayContextAddressTag (Sum.inl ()))

private def replayContextSeed (token : SteinerForestSeedLegLookupSymbol) : ReplayContextSymbol :=
  replayContextDraw (Sum.inl (Sum.inr (Sum.inr (Sum.inr token))))
private def replayContextSeedStart : ReplayContextSymbol := replayContextSeed (Sum.inl ())
private def replayContextSeedOuter (token : SteinerGraphSeedStartSymbol) : ReplayContextSymbol :=
  replayContextSeed (Sum.inr (Sum.inr token))
private def replayContextSeedGraph (atom : SteinerUnaryCappedRowsSymbol) : ReplayContextSymbol :=
  replayContextSeedOuter (Sum.inr (Sum.inr atom))
private def replayContextSeedDivider : ReplayContextSymbol := replayContextSeedOuter (Sum.inr (Sum.inl false))
private def replayContextSeedBit (value : Bool) : ReplayContextSymbol :=
  replayContextSeedOuter (Sum.inr (Sum.inr (Sum.inr (some value))))

private abbrev replayContextCardTally := replayContextCard (some true)
private abbrev replayContextCardMark := replayContextCard (some false)
private abbrev replayContextCapTally := replayContextPriceGraph replayContextTally
private abbrev replayContextCapEnd := replayContextPriceGraph (Sum.inl false)

private def replayContextCardPrefix (height : ℕ) : ReplayContextWord :=
  List.replicate height replayContextCardTally++[replayContextCardMark]
private def replayContextCardSuffix : ReplayContextWord := [replayContextPriceStart]
private def replayContextCapSuffix : ReplayContextWord := [replayContextCapEnd,replayContextPriceDivider]
private def replayContextPriceSuffix : ReplayContextWord := [replayContextPriceDivider,replayContextPriceEnd,replayContextHeadEnd,replayContextJoin]
private def replayContextAddressSuffix : ReplayContextWord := [replayContextAddressEnd,replayContextFixedBoundary,replayContextSeedStart]

private theorem replayContextCardShape (height n : ℕ) :
    encodeSteinerUnaryForestCardinality height n =
      List.replicate height (some true)++some false::List.replicate n (some true) := by
  change (List.replicate height true++false::List.replicate n true).map some = _
  simp only [List.map_append,List.map_cons,List.map_replicate]

private theorem replayContextPriceInputShape {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    encodeSteinerUnaryForestPriceInput height graph =
      (encodeSteinerUnaryForestCardinality height n).map steinerForestPriceFramesRowSymbol++
        Sum.inl ()::(encodeSteinerUnaryForestPriceGraphShared graph).map Sum.inr := rfl

private theorem replayContextPriceShape {n : ℕ} (graph : List (Fin n × Fin n)) :
    encodeSteinerUnaryForestPriceGraphShared graph =
      (encodeSteinerUnaryRoundCap n).map (fun atom => Sum.inr (Sum.inr atom))++Sum.inr (Sum.inl ())::
        ((encodeSteinerUnaryGraphHopCodes graph).map (fun atom => Sum.inr (Sum.inr atom))++[Sum.inr (Sum.inl ())]) := rfl

private theorem replayContextSeedShape {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) :
    encodeSteinerUnaryGraphSeedStart graph tape =
      (encodeSteinerUnaryGraphHopCodes graph).map (fun atom => Sum.inr (Sum.inr atom))++Sum.inr (Sum.inl false)::
        tape.map (fun value => Sum.inr (Sum.inr (Sum.inr (some value)))) := by
  simp only [encodeSteinerUnaryGraphSeedStart,encodeSteinerUnaryGraphSeedDecoder,List.map_append,List.map_cons,List.map_map]
  rfl

private def replayContextAssemble (height : ℕ) (card cap price address seed : ReplayContextWord) : ReplayContextWord :=
  replayContextCardPrefix height++card++replayContextCardSuffix++cap++replayContextCapSuffix++price++
    replayContextPriceSuffix++address++replayContextAddressSuffix++seed++[replayContextFixedBoundary]

private theorem replayContextShape {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) (tape : List Bool) :
    let raw := encodeSteinerUnaryGraphHopCodes graph
    steinerForestOriginalScheduledRoundContext height graph [] tape =
      replayContextAssemble height (List.replicate n replayContextCardTally) (List.replicate n replayContextCapTally)
        (raw.map replayContextPriceGraph) (raw.map replayContextAddress)
        (raw.map replayContextSeedGraph++replayContextSeedDivider::tape.map replayContextSeedBit) := by
  intro raw
  simp only [steinerForestOriginalScheduledRoundContext,steinerForestOriginalTierPacketHead,steinerForestOriginalTierPacketTail,
    encodeSteinerUnaryForestOriginalCapacities,encodeSteinerUnaryForestOriginalFinalTable,encodeSteinerUnaryForestOriginalWeightedInput,
    encodeSteinerUnaryForestOriginalStartup,encodeSteinerUnaryForestPriceFields,replayContextPriceInputShape,
    replayContextPriceShape,replayContextCardShape,encodeSteinerUnaryRoundCap,replayContextSeedShape,
    replayContextAssemble,replayContextCardPrefix,replayContextCardSuffix,replayContextCapSuffix,replayContextPriceSuffix,replayContextAddressSuffix,
    List.flatMap_nil,List.map_append,List.map_map,List.map_replicate,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
  simp only [Function.comp_def]
  congr! 16
  rename_i atom
  cases atom with
  | inl bit => cases bit <;> rfl
  | inr field => cases field with
    | none => rfl
    | some bit => cases bit <;> rfl

/-- One original graph, one finite fair tape, and the unmodified arriving demands. -/
def encodeSteinerForestOriginalReplayContextSetup {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) (arrivals : List (Fin n × Fin n)) : List SteinerForestScheduledLegEndpointSymbol :=
  encodeSteinerForestOriginalReplayGraphSetup graph
    (tape.map replayContextSeedBit++replayContextBoundary::arrivals.flatMap steinerForestOriginalRoundArrivalWord)

/-- The raw graph is followed by the actual context, before the unmodified demand rows. -/
def steinerForestOriginalReplayContextSetupAnswer {n : ℕ} (height : ℕ)
    (graph : List (Fin n × Fin n)) (tape : List Bool) (arrivals : List (Fin n × Fin n)) :
    List SteinerForestScheduledLegEndpointSymbol :=
  encodeSteinerForestOriginalReplayGraphSetup graph
    (steinerForestOriginalScheduledRoundContext height graph [] tape++replayContextBoundary::
      arrivals.flatMap steinerForestOriginalRoundArrivalWord)

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype ReplayContextSymbol := steinerUnaryForestOriginalEarlyCompletionMachine.Γk₀Fin

private inductive ReplayContextMove where
  | seed | address | price | cap | card | original
  deriving DecidableEq
private instance : Fintype ReplayContextMove where
  elems := {.seed,.address,.price,.cap,.card,.original}
  complete part := by cases part <;> decide

private inductive ReplayContextLabel where
  | count | rows | bits | move (part : ReplayContextMove) | joinOriginal
  deriving Fintype

private abbrev ReplayContextRegister := Option ReplayContextSymbol
private abbrev ReplayContextCode := StackMachineTag.Program (Fin 7) ReplayContextSymbol ReplayContextLabel ReplayContextRegister
private def replayContextNext (label : ReplayContextLabel) : ReplayContextCode :=
  load (fun _ => none) (goto fun _ => label)

private def replayContextMove (source : Fin 7) (away : source ≠ 0) (insert : ReplayContextWord)
    (part : ReplayContextMove) (after : Option ReplayContextLabel) :
    StackPrefixMove (Fin 7) ReplayContextSymbol ReplayContextLabel ReplayContextRegister where
  source := source
  destination := 0
  apart := away
  delimiter := none
  insert := insert
  again := .move part
  after := after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def replayContextMovePart (height : ℕ) : ReplayContextMove →
    StackPrefixMove (Fin 7) ReplayContextSymbol ReplayContextLabel ReplayContextRegister
  | .seed => replayContextMove 6 (by decide) replayContextAddressSuffix .seed (some (.move .address))
  | .address => replayContextMove 5 (by decide) replayContextPriceSuffix .address (some (.move .price))
  | .price => replayContextMove 4 (by decide) replayContextCapSuffix .price (some (.move .cap))
  | .cap => replayContextMove 3 (by decide) replayContextCardSuffix .cap (some (.move .card))
  | .card => replayContextMove 2 (by decide) (replayContextCardPrefix height) .card (some .joinOriginal)
  | .original => replayContextMove 1 (by decide) [] .original none

private def replayContextSeen (register : ReplayContextRegister) : ReplayContextSymbol := register.getD replayContextBoundary
private def replayContextGraphAtom (register : ReplayContextRegister) : SteinerUnaryCappedRowsSymbol :=
  (replayContextReadRaw (replayContextSeen register)).getD replayContextCountEnd

private def replayContextGraphCode (tally : Bool) (next : ReplayContextLabel) : ReplayContextCode :=
  push 1 replayContextSeen <|
    push 4 (replayContextPriceGraph ∘ replayContextGraphAtom) <|
      push 5 (replayContextAddress ∘ replayContextGraphAtom) <|
        push 6 (replayContextSeedGraph ∘ replayContextGraphAtom) <|
          if tally then push 2 (fun _ => replayContextCardTally) <|
            push 3 (fun _ => replayContextCapTally) (replayContextNext next)
          else replayContextNext next

private def replayContextProgram (height : ℕ) : ReplayContextLabel → ReplayContextCode
  | .count => pop 0 (fun _ => id) <|
      branch (fun register => decide (replayContextGraphAtom register = replayContextTally))
        (replayContextGraphCode true .count) (replayContextGraphCode false .rows)
  | .rows => pop 0 (fun _ => id) <|
      branch (fun register => decide (replayContextSeen register = replayContextBoundary))
        (push 6 (fun _ => replayContextSeedDivider) (replayContextNext .bits)) (replayContextGraphCode false .rows)
  | .bits => pop 0 (fun _ => id) <|
      branch (fun register => decide (replayContextSeen register = replayContextBoundary))
        (push 0 (fun _ => replayContextBoundary) <|
          push 0 (fun _ => replayContextFixedBoundary) (replayContextNext (.move .seed)))
        (push 6 replayContextSeen (replayContextNext .bits))
  | .move part => (replayContextMovePart height part).code
  | .joinOriginal => push 0 (fun _ => replayContextBoundary) (replayContextNext (.move .original))

/-- Fill the original unchanged graph, price, address, and tape fields in one native scan. -/
abbrev steinerUnaryForestOriginalReplayContextSetupMachine (height : ℕ) : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 0
  Γ _ := ReplayContextSymbol
  Λ := ReplayContextLabel
  main := .count
  σ := ReplayContextRegister
  initialState := none
  m := replayContextProgram height

private abbrev ReplayContextHost := steinerUnaryForestOriginalReplayContextSetupMachine

private structure ReplayContextFields where
  original : ReplayContextWord
  card : ReplayContextWord
  cap : ReplayContextWord
  price : ReplayContextWord
  address : ReplayContextWord
  seed : ReplayContextWord

private def replayContextEmpty : ReplayContextFields := ⟨[],[],[],[],[],[]⟩
private def replayContextTapes (live : ReplayContextWord) (fields : ReplayContextFields) :
    Fin 7 → List ReplayContextSymbol :=
  fun slot => if slot = 0 then live else if slot = 1 then fields.original else if slot = 2 then fields.card
    else if slot = 3 then fields.cap else if slot = 4 then fields.price else if slot = 5 then fields.address else fields.seed

private def replayContextCfg (height : ℕ) (label : Option ReplayContextLabel)
    (live : ReplayContextWord) (fields : ReplayContextFields) : (ReplayContextHost height).Cfg :=
  ⟨label,none,replayContextTapes live fields⟩

private abbrev ReplayContextRun {height : ℕ} (first last : (ReplayContextHost height).Cfg) (time : ℕ) :=
  EvalsToInTime (ReplayContextHost height).step first (some last) time

private def replayContextTick {height : ℕ} {first last : (ReplayContextHost height).Cfg}
    (step : (ReplayContextHost height).step first = some last) : ReplayContextRun (height := height) first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def replayContextThen {height : ℕ} {first middle last : (ReplayContextHost height).Cfg} {x y : ℕ}
    (before : ReplayContextRun (height := height) first middle x) (after : ReplayContextRun (height := height) middle last y) :
    ReplayContextRun (height := height) first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def replayContextSaveRows (atoms : List SteinerUnaryCappedRowsSymbol) (fields : ReplayContextFields) : ReplayContextFields :=
  { fields with
    original := (atoms.map replayContextRaw).reverse++fields.original
    price := (atoms.map replayContextPriceGraph).reverse++fields.price
    address := (atoms.map replayContextAddress).reverse++fields.address
    seed := (atoms.map replayContextSeedGraph).reverse++fields.seed }

private def replayContextSaveCount (n : ℕ) (fields : ReplayContextFields) : ReplayContextFields :=
  { replayContextSaveRows (List.replicate n replayContextTally) fields with
    card := List.replicate n replayContextCardTally++fields.card
    cap := List.replicate n replayContextCapTally++fields.cap }

private def replayContextSaveBits (tape : List Bool) (fields : ReplayContextFields) : ReplayContextFields :=
  { fields with seed := (tape.map replayContextSeedBit).reverse++fields.seed }

private theorem replayContextSaveRowsAppend (first second : List SteinerUnaryCappedRowsSymbol) (fields : ReplayContextFields) :
    replayContextSaveRows second (replayContextSaveRows first fields) = replayContextSaveRows (first++second) fields := by
  cases fields
  simp [replayContextSaveRows,List.reverse_append,List.append_assoc]

private theorem replayContextSaveCountSucc (n : ℕ) (fields : ReplayContextFields) :
    replayContextSaveCount n (replayContextSaveCount 1 fields) = replayContextSaveCount (n+1) fields := by
  cases fields
  simp only [replayContextSaveCount,replayContextSaveRows,List.map_replicate,List.reverse_replicate,ReplayContextFields.mk.injEq]
  simp only [List.replicate_succ',List.replicate_zero,List.nil_append,List.append_assoc,List.singleton_append,and_self]

private theorem replayContextSaveBitsCons (bit : Bool) (rest : List Bool) (fields : ReplayContextFields) :
    replayContextSaveBits rest (replayContextSaveBits [bit] fields) = replayContextSaveBits (bit::rest) fields := by
  cases fields
  simp [replayContextSaveBits,List.reverse_cons,List.append_assoc]

private def replayContextReadCount (height n : ℕ) (tail : ReplayContextWord) (fields : ReplayContextFields) :
    ReplayContextRun (height := height)
      (replayContextCfg height (some .count)
        (List.replicate n (replayContextRaw replayContextTally)++replayContextRaw replayContextCountEnd::tail) fields)
      (replayContextCfg height (some .rows) tail (replayContextSaveRows [replayContextCountEnd] (replayContextSaveCount n fields)))
      (n+1) := by
  induction n generalizing fields with
  | zero =>
    apply replayContextTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some ReplayContextLabel.rows) (none : ReplayContextRegister))
    funext slot
    fin_cases slot <;> rfl
  | succ n ih =>
    let live := List.replicate n (replayContextRaw replayContextTally)++replayContextRaw replayContextCountEnd::tail
    have one : ReplayContextRun (height := height)
        (replayContextCfg height (some .count) (replayContextRaw replayContextTally::live) fields)
        (replayContextCfg height (some .count) live (replayContextSaveCount 1 fields)) 1 := by
      apply replayContextTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some ReplayContextLabel.count) (none : ReplayContextRegister))
      funext slot
      fin_cases slot <;> rfl
    have rest := ih (replayContextSaveCount 1 fields)
    rw [replayContextSaveCountSucc] at rest
    have run := replayContextThen one rest
    rw [show 1+(n+1) = n+1+1 by omega] at run
    simpa only [live,List.replicate_succ,List.cons_append,Nat.succ_eq_add_one] using run

private def replayContextReadRows (height : ℕ) (atoms : List SteinerUnaryCappedRowsSymbol)
    (tail : ReplayContextWord) (fields : ReplayContextFields) :
    ReplayContextRun (height := height)
      (replayContextCfg height (some .rows) (atoms.map replayContextRaw++replayContextBoundary::tail) fields)
      (replayContextCfg height (some .bits) tail
        { replayContextSaveRows atoms fields with seed := replayContextSeedDivider::(replayContextSaveRows atoms fields).seed })
      (atoms.length+1) := by
  induction atoms generalizing fields with
  | nil =>
    apply replayContextTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some ReplayContextLabel.bits) (none : ReplayContextRegister))
    funext slot
    fin_cases slot <;> rfl
  | cons atom atoms ih =>
    let live := atoms.map replayContextRaw++replayContextBoundary::tail
    have one : ReplayContextRun (height := height)
        (replayContextCfg height (some .rows) (replayContextRaw atom::live) fields)
        (replayContextCfg height (some .rows) live (replayContextSaveRows [atom] fields)) 1 := by
      apply replayContextTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some ReplayContextLabel.rows) (none : ReplayContextRegister))
      funext slot
      fin_cases slot <;> rfl
    have rest := ih (replayContextSaveRows [atom] fields)
    rw [replayContextSaveRowsAppend,List.singleton_append] at rest
    have run := replayContextThen one rest
    rw [show 1+(atoms.length+1) = (atom::atoms).length+1 by simp; omega] at run
    simpa only [live,List.map_cons,List.cons_append] using run

private def replayContextReadBits (height : ℕ) (tape : List Bool) (tail : ReplayContextWord) (fields : ReplayContextFields) :
    ReplayContextRun (height := height)
      (replayContextCfg height (some .bits) (tape.map replayContextSeedBit++replayContextBoundary::tail) fields)
      (replayContextCfg height (some (.move .seed)) (replayContextFixedBoundary::replayContextBoundary::tail)
        (replayContextSaveBits tape fields)) (tape.length+1) := by
  induction tape generalizing fields with
  | nil =>
    apply replayContextTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (ReplayContextLabel.move .seed)) (none : ReplayContextRegister))
    funext slot
    fin_cases slot <;> rfl
  | cons bit tape ih =>
    let live := tape.map replayContextSeedBit++replayContextBoundary::tail
    have one : ReplayContextRun (height := height)
        (replayContextCfg height (some .bits) (replayContextSeedBit bit::live) fields)
        (replayContextCfg height (some .bits) live (replayContextSaveBits [bit] fields)) 1 := by
      apply replayContextTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some ReplayContextLabel.bits) (none : ReplayContextRegister))
      funext slot
      fin_cases slot <;> rfl
    have rest := ih (replayContextSaveBits [bit] fields)
    rw [replayContextSaveBitsCons] at rest
    have run := replayContextThen one rest
    rw [show 1+(tape.length+1) = (bit::tape).length+1 by simp; omega] at run
    simpa only [live,List.map_cons,List.cons_append] using run

private def replayContextField (fields : ReplayContextFields) : ReplayContextMove → ReplayContextWord
  | .original => fields.original
  | .card => fields.card
  | .cap => fields.cap
  | .price => fields.price
  | .address => fields.address
  | .seed => fields.seed

private def replayContextClear (fields : ReplayContextFields) : ReplayContextMove → ReplayContextFields
  | .original => { fields with original := [] }
  | .card => { fields with card := [] }
  | .cap => { fields with cap := [] }
  | .price => { fields with price := [] }
  | .address => { fields with address := [] }
  | .seed => { fields with seed := [] }

private def replayContextRunMove (height : ℕ) (stage : ReplayContextMove) (live : ReplayContextWord)
    (fields : ReplayContextFields) :
    let part := replayContextMovePart height stage
    let word := replayContextField fields stage
    ReplayContextRun (height := height) (replayContextCfg height (some (.move stage)) live fields)
      (replayContextCfg height part.after (part.insert++word.reverse++live) (replayContextClear fields stage))
      (word.length+1) := by
  intro part word
  let tapes := replayContextTapes live fields
  have on : replayContextProgram height part.again = part.code := by cases stage <;> rfl
  have source : tapes part.source = word := by cases stage <;> rfl
  have whole : part.delimiter = none := by cases stage <;> rfl
  have before : part.again = .move stage := by cases stage <;> rfl
  have after : part.afterTapes word [] tapes =
      replayContextTapes (part.insert++word.reverse++live) (replayContextClear fields stage) := by
    funext slot
    cases stage <;> fin_cases slot <;> rfl
  have run := part.runAll on word tapes source whole
  have register : part.initial = none := by cases stage <;> rfl
  rw [before,after,register] at run
  exact run

private def replayContextArchived (original card cap price address seed : ReplayContextWord) : ReplayContextFields :=
  ⟨original.reverse,card.reverse,cap.reverse,price.reverse,address.reverse,seed.reverse⟩

private def replayContextJoinOriginal (height : ℕ) (live original : ReplayContextWord) :
    ReplayContextRun (height := height)
      (replayContextCfg height (some .joinOriginal) live (replayContextArchived original [] [] [] [] []))
      (replayContextCfg height (some (.move .original)) (replayContextBoundary::live)
        (replayContextArchived original [] [] [] [] [])) 1 := by
  apply replayContextTick
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some (ReplayContextLabel.move .original)) (none : ReplayContextRegister))
  funext slot
  fin_cases slot <;> rfl

private def replayContextEmit (height : ℕ) (original card cap price address seed tail : ReplayContextWord) :
    ReplayContextRun (height := height)
      (replayContextCfg height (some (.move .seed)) (replayContextFixedBoundary::replayContextBoundary::tail)
        (replayContextArchived original card cap price address seed))
      (replayContextCfg height none
        (original++replayContextBoundary::(replayContextAssemble height card cap price address seed++replayContextBoundary::tail))
        replayContextEmpty)
      (original.length+card.length+cap.length+price.length+address.length+seed.length+7) := by
  let pending := replayContextFixedBoundary::replayContextBoundary::tail
  let seeded := replayContextAddressSuffix++seed++pending
  let addressed := replayContextPriceSuffix++address++seeded
  let priced := replayContextCapSuffix++price++addressed
  let capped := replayContextCardSuffix++cap++priced
  let context := replayContextCardPrefix height++card++capped
  have emitSeed := replayContextRunMove height .seed pending (replayContextArchived original card cap price address seed)
  have emitAddress := replayContextRunMove height .address seeded (replayContextArchived original card cap price address [])
  have emitPrice := replayContextRunMove height .price addressed (replayContextArchived original card cap price [] [])
  have emitCap := replayContextRunMove height .cap priced (replayContextArchived original card cap [] [] [])
  have emitCard := replayContextRunMove height .card capped (replayContextArchived original card [] [] [] [])
  have join := replayContextJoinOriginal height context original
  have emitOriginal := replayContextRunMove height .original (replayContextBoundary::context) (replayContextArchived original [] [] [] [] [])
  simp only [replayContextArchived,replayContextMovePart,replayContextMove,replayContextClear,replayContextField,List.reverse_reverse,
    List.length_reverse,List.nil_append] at emitSeed emitAddress emitPrice emitCap emitCard emitOriginal
  have run := replayContextThen (replayContextThen (replayContextThen (replayContextThen
    (replayContextThen (replayContextThen emitSeed emitAddress) emitPrice) emitCap) emitCard) join) emitOriginal
  change ReplayContextRun (height := height)
      (replayContextCfg height (some (.move .seed)) pending (replayContextArchived original card cap price address seed))
      (replayContextCfg height none (original++replayContextBoundary::context) replayContextEmpty)
      (seed.length+1+(address.length+1)+(price.length+1)+(cap.length+1)+(card.length+1)+1+(original.length+1)) at run
  rw [show seed.length+1+(address.length+1)+(price.length+1)+(cap.length+1)+(card.length+1)+1+(original.length+1) =
    original.length+card.length+cap.length+price.length+address.length+seed.length+7 by omega] at run
  simpa only [pending,context,capped,priced,addressed,seeded,replayContextAssemble,List.append_assoc,List.cons_append,List.nil_append] using run

private def replayContextRawGraph (n : ℕ) (rows : List SteinerUnaryCappedRowsSymbol) : List SteinerUnaryCappedRowsSymbol :=
  List.replicate n replayContextTally++replayContextCountEnd::rows

private theorem replayContextRawGraphShape {n : ℕ} (graph : List (Fin n × Fin n)) :
    encodeSteinerUnaryGraphHopCodes graph =
      replayContextRawGraph n ((encodeSteinerUnaryArcRows (graph.map steinerUnaryArcValues)).map Sum.inr) := by
  simp only [replayContextRawGraph,encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,
    encodeSteinerUnaryArcEnumerationInput,List.map_append,List.map_cons,List.map_replicate,replayContextTally,replayContextCountEnd]

private def replayContextScan (height n : ℕ) (rows : List SteinerUnaryCappedRowsSymbol) (tape : List Bool) (tail : ReplayContextWord) :
    let raw := replayContextRawGraph n rows
    ReplayContextRun (height := height)
      (replayContextCfg height (some .count)
        (raw.map replayContextRaw++replayContextBoundary::(tape.map replayContextSeedBit++replayContextBoundary::tail)) replayContextEmpty)
      (replayContextCfg height (some (.move .seed)) (replayContextFixedBoundary::replayContextBoundary::tail)
        (replayContextArchived (raw.map replayContextRaw) (List.replicate n replayContextCardTally) (List.replicate n replayContextCapTally)
          (raw.map replayContextPriceGraph) (raw.map replayContextAddress) (raw.map replayContextSeedGraph++replayContextSeedDivider::tape.map replayContextSeedBit)))
      (raw.length+tape.length+2) := by
  intro raw
  let bits := tape.map replayContextSeedBit++replayContextBoundary::tail
  let rest := rows.map replayContextRaw++replayContextBoundary::bits
  let counted := replayContextSaveRows [replayContextCountEnd] (replayContextSaveCount n replayContextEmpty)
  let saved := replayContextSaveRows rows counted
  let graph := { saved with seed := replayContextSeedDivider::saved.seed }
  have countRun := replayContextReadCount height n rest replayContextEmpty
  have rowRun := replayContextReadRows height rows bits counted
  have bitRun := replayContextReadBits height tape tail graph
  have composed := replayContextThen (replayContextThen countRun rowRun) bitRun
  have archive : replayContextSaveBits tape graph =
      replayContextArchived (raw.map replayContextRaw) (List.replicate n replayContextCardTally) (List.replicate n replayContextCapTally)
        (raw.map replayContextPriceGraph) (raw.map replayContextAddress) (raw.map replayContextSeedGraph++replayContextSeedDivider::tape.map replayContextSeedBit) := by
    simp only [graph,saved,counted,replayContextSaveBits,replayContextSaveRows,replayContextSaveCount,replayContextEmpty,replayContextArchived,
      raw,replayContextRawGraph,List.map_append,List.map_replicate,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,
      List.reverse_replicate,List.reverse_nil,List.append_nil,List.nil_append,List.append_assoc,List.cons_append]
  rw [archive] at composed
  have time : n+1+(rows.length+1)+(tape.length+1) = raw.length+tape.length+2 := by
    simp only [raw,replayContextRawGraph,List.length_append,List.length_replicate,List.length_cons]
    omega
  rw [time] at composed
  simpa only [raw,replayContextRawGraph,List.map_append,List.map_cons,List.map_replicate,List.append_assoc,List.cons_append,rest,bits] using composed

/-- The machine performs at most seven transitions per supplied symbol. -/
noncomputable def steinerUnaryForestOriginalReplayContextSetupClock : Polynomial ℕ := Polynomial.C 7 * Polynomial.X

/-- The actual native context is the exact initial context for the original graph and finite tape. -/
noncomputable def steinerUnaryForestOriginalReplayContextSetupMachine_run {n : ℕ} (height : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let input := encodeSteinerForestOriginalReplayContextSetup graph tape arrivals
    let output := steinerForestOriginalReplayContextSetupAnswer height graph tape arrivals
    TM2OutputsInTime (steinerUnaryForestOriginalReplayContextSetupMachine height) input (some output)
      (steinerUnaryForestOriginalReplayContextSetupClock.eval input.length) := by
  intro input output
  let raw := encodeSteinerUnaryGraphHopCodes graph
  let pending := arrivals.flatMap steinerForestOriginalRoundArrivalWord
  let original := raw.map replayContextRaw
  let card := List.replicate n replayContextCardTally
  let cap := List.replicate n replayContextCapTally
  let price := raw.map replayContextPriceGraph
  let address := raw.map replayContextAddress
  let seed := raw.map replayContextSeedGraph++replayContextSeedDivider::tape.map replayContextSeedBit
  have scan := replayContextScan height n ((encodeSteinerUnaryArcRows (graph.map steinerUnaryArcValues)).map Sum.inr) tape pending
  change ReplayContextRun (height := height) _ _ _ at scan
  rw [← replayContextRawGraphShape graph] at scan
  have outputEq : (original++replayContextBoundary::(replayContextAssemble height card cap price address seed++replayContextBoundary::pending)) =
      output := by
    change _ = original++replayContextBoundary::(steinerForestOriginalScheduledRoundContext height graph [] tape++replayContextBoundary::pending)
    rw [replayContextShape]
  have begin : replayContextCfg height (some .count) input replayContextEmpty = initList (ReplayContextHost height) input := by
    apply congrArg (TM2.Cfg.mk (some ReplayContextLabel.count) (none : ReplayContextRegister))
    funext slot
    fin_cases slot <;> rfl
  have finish : replayContextCfg height none output replayContextEmpty = haltList (ReplayContextHost height) output := by
    apply congrArg (TM2.Cfg.mk none (none : ReplayContextRegister))
    funext slot
    fin_cases slot <;> rfl
  have run := replayContextThen scan (replayContextEmit height original card cap price address seed pending)
  change ReplayContextRun (height := height) (replayContextCfg height (some .count) input replayContextEmpty)
    (replayContextCfg height none
      (original++replayContextBoundary::(replayContextAssemble height card cap price address seed++replayContextBoundary::pending)) replayContextEmpty)
    (raw.length+tape.length+2+(original.length+card.length+cap.length+price.length+address.length+seed.length+7)) at run
  rw [outputEq,begin,finish] at run
  have count : n ≤ raw.length := by
    simp only [raw,replayContextRawGraphShape,replayContextRawGraph,List.length_append,List.length_cons,List.length_replicate]
    omega
  have sufficient : raw.length+tape.length+2 ≤ input.length := by
    change raw.length+tape.length+2 ≤ (original++replayContextBoundary::(tape.map replayContextSeedBit++replayContextBoundary::pending)).length
    simp only [original,List.length_append,List.length_map,List.length_cons]
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestOriginalReplayContextSetupClock,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    original,card,cap,price,address,seed,List.length_append,List.length_cons,List.length_map,List.length_replicate]
  omega

/-- For fixed height, the prepared context has linear size in the original input. -/
theorem steinerForestOriginalReplayContextSetupAnswer_length_le {n : ℕ} (height : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    (steinerForestOriginalReplayContextSetupAnswer height graph tape arrivals).length ≤
      6*(encodeSteinerForestOriginalReplayContextSetup graph tape arrivals).length+height+3 := by
  have count : n ≤ (encodeSteinerUnaryGraphHopCodes graph).length := by
    simp only [replayContextRawGraphShape,replayContextRawGraph,List.length_append,List.length_cons,List.length_replicate]
    omega
  simp only [steinerForestOriginalReplayContextSetupAnswer,encodeSteinerForestOriginalReplayContextSetup,
    encodeSteinerForestOriginalReplayGraphSetup,replayContextShape,replayContextAssemble,replayContextCardPrefix,
    replayContextCardSuffix,replayContextCapSuffix,replayContextPriceSuffix,replayContextAddressSuffix,
    List.length_append,List.length_map,List.length_cons,List.length_replicate,List.length_nil]
  omega

end OnlineReachabilityPreservers
