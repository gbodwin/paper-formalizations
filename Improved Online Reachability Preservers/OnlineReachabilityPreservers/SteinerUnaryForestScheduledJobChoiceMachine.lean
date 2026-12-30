import OnlineReachabilityPreservers.SteinerForestScheduledTierDecision

/-! Read the tier verdict and the history guard, preserving the decoded leg and later jobs. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- A choice symbol precedes the unchanged job reply. -/
abbrev SteinerForestScheduledJobChoiceSymbol := Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol
private abbrev ScheduledChoiceSymbol := SteinerForestScheduledJobChoiceSymbol

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : Fintype SteinerForestScheduledTierFrameSymbol := (steinerUnaryForestRawScheduledTierMachine 0).Γk₀Fin
private instance : Fintype SteinerForestScheduledTierOutcome where
  elems := {.finished,.sampleShort,.decodeShort,.decided false,.decided true}
  complete kind := by cases kind with
    | decided accepted => cases accepted <;> decide
    | _ => decide

/-- A successful result is accepted only for a nonempty leg. Exhaustion retains its own status. -/
def steinerForestScheduledJobChoice (kind : SteinerForestScheduledTierOutcome) (history : Bool) : SteinerForestScheduledTierOutcome :=
  match kind with
  | .decided verdict => .decided (verdict && history)
  | .finished => .finished
  | .sampleShort => .sampleShort
  | .decodeShort => .decodeShort

private def scheduledChoiceWorker (token : SteinerForestOriginalTierPacketSymbol) : SteinerForestScheduledTierFrameSymbol := Sum.inr (Sum.inl token)
private def scheduledChoiceJob (token : SteinerForestRoundingJobLegSymbol) : SteinerForestScheduledTierFrameSymbol := Sum.inr (Sum.inr token)
private def scheduledChoiceCoordinate (token : SteinerSeedLowCellLookupSymbol) : ScheduledChoiceSymbol := Sum.inr (scheduledChoiceJob (Sum.inr (Sum.inr token)))
private def scheduledChoiceBoundary : ScheduledChoiceSymbol := Sum.inr (Sum.inl ())
private def scheduledChoiceFound : ScheduledChoiceSymbol := Sum.inr (scheduledChoiceJob (Sum.inl true))
private def scheduledChoiceStop : ScheduledChoiceSymbol := Sum.inr (scheduledChoiceJob (Sum.inl false))
private def scheduledChoiceHistoryEnd : ScheduledChoiceSymbol := scheduledChoiceCoordinate (steinerForestSeedPositionRankWire (Sum.inl ()))
private def scheduledChoiceMark (kind : SteinerForestScheduledTierOutcome) : ScheduledChoiceSymbol := Sum.inl (some kind)

/-- Use the same context and raw job stream as the tier worker. -/
def encodeSteinerForestScheduledJobChoice (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (stream : SteinerForestRoundingJobStream) : List SteinerForestScheduledJobChoiceSymbol :=
  (encodeSteinerForestRawScheduledTier h graph arrivals tape stream).map Sum.inr

/-- A choice marker precedes the identical coordinates and untouched later schedule. -/
def steinerForestScheduledJobChoiceAnswer (h : ℕ) (kind : SteinerForestScheduledTierOutcome) (coords : SteinerForestSeedLegCoordinates)
    (stream : SteinerForestRoundingJobStream) : List SteinerForestScheduledJobChoiceSymbol :=
  scheduledChoiceMark (steinerForestScheduledJobChoice kind (!coords.labels.isEmpty))::
    (steinerForestRoundingJobLegAnswer h stream).map (Sum.inr ∘ scheduledChoiceJob)

private abbrev ScheduledChoiceRaw (h : ℕ) := steinerUnaryForestRawScheduledTierMachine h
private abbrev ScheduledChoiceRawLabel := (ScheduledChoiceRaw 0).Λ
private abbrev ScheduledChoiceRawRegister := (ScheduledChoiceRaw 0).σ
private instance : Fintype ScheduledChoiceRawLabel := (ScheduledChoiceRaw 0).ΛFin
private instance : Fintype ScheduledChoiceRawRegister := (ScheduledChoiceRaw 0).σFin

private inductive ScheduledChoiceLabel where
  | raw (label : ScheduledChoiceRawLabel)
  | inspect | finished | invalid
  | skip (kind : SteinerForestScheduledTierOutcome)
  | leg (kind : SteinerForestScheduledTierOutcome) (hasHistory : Bool)
  | returnLeg (kind : SteinerForestScheduledTierOutcome)
  deriving Fintype

private abbrev ScheduledChoiceRegister := Option ScheduledChoiceSymbol × ScheduledChoiceRawRegister
private abbrev ScheduledChoiceCode := StackMachineTag.Program (Fin 92) ScheduledChoiceSymbol ScheduledChoiceLabel ScheduledChoiceRegister

private def scheduledChoiceRegister (seen : Option ScheduledChoiceSymbol) : ScheduledChoiceRegister := (seen,(ScheduledChoiceRaw 0).initialState)
private def scheduledChoiceInitial := scheduledChoiceRegister none
private def scheduledChoiceRawEntry : ScheduledChoiceLabel := .raw (ScheduledChoiceRaw 0).main
private def scheduledChoiceSlots : Fin 91 ↪ Fin 92 := Fin.castLEEmb (by decide)
private def scheduledChoiceTag : StackMachineTag SteinerForestScheduledTierFrameSymbol ScheduledChoiceSymbol ScheduledChoiceRawLabel
    ScheduledChoiceLabel ScheduledChoiceRawRegister ScheduledChoiceRegister where
  writeSymbol := Sum.inr
  readSymbol
    | .inr token => some token
    | _ => none
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .raw
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def scheduledChoiceRestore (kind : SteinerForestScheduledTierOutcome) :
    StackPrefixMove (Fin 92) ScheduledChoiceSymbol ScheduledChoiceLabel ScheduledChoiceRegister where
  source := 91
  destination := 0
  apart := by decide
  delimiter := none
  insert := [scheduledChoiceMark kind]
  again := .returnLeg kind
  after := none
  initial := scheduledChoiceInitial
  record := scheduledChoiceRegister
  read := Prod.fst
  read_record _ := rfl

private def scheduledChoiceRead : ScheduledChoiceSymbol → Option SteinerForestScheduledTierFrameSymbol
  | .inr token => some token
  | _ => none

private def scheduledChoiceInspect (seen : Option ScheduledChoiceSymbol) : ScheduledChoiceLabel :=
  match steinerForestScheduledTierOutcome (seen.bind scheduledChoiceRead) with
  | some .finished => .finished
  | some kind => .skip kind
  | none => .invalid

private def scheduledChoiceNext (label : ScheduledChoiceLabel) : ScheduledChoiceCode := load (fun _ => scheduledChoiceInitial) (goto fun _ => label)
private def scheduledChoicePut (port : Fin 92) (word : ScheduledChoiceSymbol) (rest : ScheduledChoiceCode) : ScheduledChoiceCode := push port (fun _ => word) rest
private def scheduledChoicePop (rest : ScheduledChoiceCode) : ScheduledChoiceCode := pop 0 (fun _ => scheduledChoiceRegister) rest

private def scheduledChoiceProgram (h : ℕ) : ScheduledChoiceLabel → ScheduledChoiceCode
  | .raw label => StackIndexEmbedding.statement scheduledChoiceSlots
      (scheduledChoiceTag.returningStatement .inspect ((ScheduledChoiceRaw h).m label))
  | .inspect => peek 0 (fun _ => scheduledChoiceRegister) (goto fun r => scheduledChoiceInspect r.1)
  | .finished => scheduledChoicePop (scheduledChoicePut 0 (scheduledChoiceMark .finished) (load (fun _ => scheduledChoiceInitial) halt))
  | .invalid => scheduledChoicePut 0 (Sum.inl none) (load (fun _ => scheduledChoiceInitial) halt)
  | .skip kind => scheduledChoicePop <|
      branch (fun r => decide (r.1 = some scheduledChoiceBoundary)) (scheduledChoiceNext (.leg kind false))
        (branch (fun r => r.1.isNone) (scheduledChoiceNext .invalid) (scheduledChoiceNext (.skip kind)))
  | .leg kind hasHistory => scheduledChoicePop <|
      branch (fun r => decide (r.1 = some scheduledChoiceStop))
        (scheduledChoicePut 0 scheduledChoiceStop (scheduledChoiceNext (.returnLeg (steinerForestScheduledJobChoice kind hasHistory))))
        (branch (fun r => r.1.isNone) (scheduledChoiceNext .invalid)
          (push 91 (fun r => r.1.getD default) <| goto fun r => .leg kind (hasHistory || decide (r.1 = some scheduledChoiceHistoryEnd))))
  | .returnLeg kind => (scheduledChoiceRestore kind).code

/-- Execute a raw scheduled tier and keep its original leg reply after the checked choice. -/
abbrev steinerUnaryForestScheduledJobChoiceMachine (h : ℕ) : FinTM2 where
  K := Fin 92
  k₀ := 0
  k₁ := 0
  Γ _ := ScheduledChoiceSymbol
  Λ := ScheduledChoiceLabel
  σ := ScheduledChoiceRegister
  m := scheduledChoiceProgram h
  initialState := scheduledChoiceInitial
  main := scheduledChoiceRawEntry

private def scheduledChoiceTapes (word held : List ScheduledChoiceSymbol) : Fin 92 → List ScheduledChoiceSymbol :=
  Function.update (Function.update (fun _ => []) 91 held) 0 word

private def scheduledChoiceCfg (h : ℕ) (label : Option ScheduledChoiceLabel) (seen : Option ScheduledChoiceSymbol) (word held : List ScheduledChoiceSymbol) :
    (steinerUnaryForestScheduledJobChoiceMachine h).Cfg := ⟨label,scheduledChoiceRegister seen,scheduledChoiceTapes word held⟩

private abbrev ScheduledChoiceRun {h : ℕ} (a b : (steinerUnaryForestScheduledJobChoiceMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryForestScheduledJobChoiceMachine h).step a (some b) time

private def scheduledChoiceThen {h : ℕ} {a b c : (steinerUnaryForestScheduledJobChoiceMachine h).Cfg} {x y : ℕ}
    (first : ScheduledChoiceRun (h := h) a b x) (second : ScheduledChoiceRun (h := h) b c y) : ScheduledChoiceRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def scheduledChoiceTick (h : ℕ) (label : ScheduledChoiceLabel) (seen : Option ScheduledChoiceSymbol) (word held : List ScheduledChoiceSymbol)
    {out : (steinerUnaryForestScheduledJobChoiceMachine h).Cfg}
    (step : TM2.stepAux (scheduledChoiceProgram h label) (scheduledChoiceRegister seen) (scheduledChoiceTapes word held) = out) :
    ScheduledChoiceRun (h := h) (scheduledChoiceCfg h (some label) seen word held) out 1 := ⟨⟨1,congrArg some step⟩,le_rfl⟩

private theorem scheduledChoiceSingleton (h : ℕ) (label : Option ScheduledChoiceLabel) (word : List ScheduledChoiceSymbol) :
    scheduledChoiceCfg h label none word [] = ⟨label,scheduledChoiceInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label scheduledChoiceInitial)
  funext slot
  by_cases zero : slot = 0
  · subst slot
    rfl
  · simp only [scheduledChoiceTapes,Function.update_eq_self,Function.update_of_ne zero,ite_eq_right zero]

private noncomputable def scheduledChoiceRawStage (h : ℕ) {input output : List SteinerForestScheduledTierFrameSymbol} {time : ℕ}
    (native : TM2OutputsInTime (ScheduledChoiceRaw h) input (some output) time) :
    ScheduledChoiceRun (h := h) (scheduledChoiceCfg h (some scheduledChoiceRawEntry) none (input.map Sum.inr) [])
      (scheduledChoiceCfg h (some .inspect) none (output.map Sum.inr) []) time := by
  let raw := ScheduledChoiceRaw h
  let extra : Fin 92 → List ScheduledChoiceSymbol := fun _ => []
  have start := StackIndexEmbedding.mountedReturn_mappedSingleton scheduledChoiceSlots scheduledChoiceTag .inspect extra (fun _ => rfl)
    (initList raw input) 0 input scheduledChoiceRawEntry scheduledChoiceInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_mappedSingleton scheduledChoiceSlots scheduledChoiceTag .inspect extra (fun _ => rfl)
    (haltList raw output) 0 output .inspect scheduledChoiceInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run scheduledChoiceSlots scheduledChoiceTag .inspect extra
    (base := raw.m) (host := scheduledChoiceProgram h) (fun _ => rfl) native
  rw [start,finish] at run
  unfold scheduledChoiceCfg scheduledChoiceTapes
  rw [Function.update_eq_self]
  exact run

private def scheduledChoiceSkipRun (h : ℕ) (kind : SteinerForestScheduledTierOutcome) (payload : List SteinerForestOriginalTierPacketSymbol)
    (reply : List ScheduledChoiceSymbol) (seen : Option ScheduledChoiceSymbol) :
    let raw := (payload.map (Sum.inr ∘ scheduledChoiceWorker))++scheduledChoiceBoundary::reply
    ScheduledChoiceRun (h := h) (scheduledChoiceCfg h (some (.skip kind)) seen raw [])
      (scheduledChoiceCfg h (some (.leg kind false)) none reply []) (payload.length+1) := by
  induction payload generalizing seen with
  | nil =>
    refine scheduledChoiceTick h (.skip kind) seen (scheduledChoiceBoundary::reply) [] ?_
    change TM2.Cfg.mk (some (ScheduledChoiceLabel.leg kind false)) scheduledChoiceInitial
      (Function.update (scheduledChoiceTapes (scheduledChoiceBoundary::reply) []) 0 reply) = _
    apply congrArg (TM2.Cfg.mk (some (ScheduledChoiceLabel.leg kind false)) scheduledChoiceInitial)
    simp only [scheduledChoiceTapes,Function.update_idem]
  | cons token rest ih =>
    let wire : ScheduledChoiceSymbol := Sum.inr (scheduledChoiceWorker token)
    let more := rest.map (Sum.inr ∘ scheduledChoiceWorker)++scheduledChoiceBoundary::reply
    have step : ScheduledChoiceRun (h := h) (scheduledChoiceCfg h (some (.skip kind)) seen (wire::more) [])
        (scheduledChoiceCfg h (some (.skip kind)) none more []) 1 := by
      refine scheduledChoiceTick h (.skip kind) seen (wire::more) [] ?_
      change TM2.Cfg.mk (some (ScheduledChoiceLabel.skip kind)) scheduledChoiceInitial
        (Function.update (scheduledChoiceTapes (wire::more) []) 0 more) = _
      apply congrArg (TM2.Cfg.mk (some (ScheduledChoiceLabel.skip kind)) scheduledChoiceInitial)
      simp only [scheduledChoiceTapes,Function.update_idem]
    have run := scheduledChoiceThen step (ih none)
    simpa only [List.map_cons,Function.comp_apply,List.cons_append,List.length_cons,Nat.add_comm] using run

private def scheduledChoiceLegRun (h : ℕ) (kind : SteinerForestScheduledTierOutcome) (word rest held : List ScheduledChoiceSymbol)
    (seen : Option ScheduledChoiceSymbol) (hasHistory : Bool) (valid : ∀ token ∈ word, token ≠ scheduledChoiceStop) :
    let chosen := steinerForestScheduledJobChoice kind (hasHistory || word.any (fun token => decide (token = scheduledChoiceHistoryEnd)))
    ScheduledChoiceRun (h := h) (scheduledChoiceCfg h (some (.leg kind hasHistory)) seen (word++scheduledChoiceStop::rest) held)
      (scheduledChoiceCfg h (some (.returnLeg chosen)) none (scheduledChoiceStop::rest) (word.reverse++held)) (word.length+1) := by
  induction word generalizing held seen hasHistory with
  | nil =>
    simp only [List.nil_append,List.reverse_nil,List.length_nil,Nat.zero_add,List.any_nil,Bool.or_false]
    refine scheduledChoiceTick h (.leg kind hasHistory) seen (scheduledChoiceStop::rest) held ?_
    change TM2.Cfg.mk (some (ScheduledChoiceLabel.returnLeg (steinerForestScheduledJobChoice kind hasHistory))) scheduledChoiceInitial
      (Function.update (Function.update (scheduledChoiceTapes (scheduledChoiceStop::rest) held) 0 rest) 0 (scheduledChoiceStop::rest)) = _
    apply congrArg (TM2.Cfg.mk (some (ScheduledChoiceLabel.returnLeg (steinerForestScheduledJobChoice kind hasHistory))) scheduledChoiceInitial)
    simp only [scheduledChoiceTapes,Function.update_idem]
  | cons token word ih =>
    let live := word++scheduledChoiceStop::rest
    let moreHistory := hasHistory || decide (token = scheduledChoiceHistoryEnd)
    have notStop := valid token List.mem_cons_self
    have step : ScheduledChoiceRun (h := h) (scheduledChoiceCfg h (some (.leg kind hasHistory)) seen (token::live) held)
        (scheduledChoiceCfg h (some (.leg kind moreHistory)) (some token) live (token::held)) 1 := by
      refine scheduledChoiceTick h (.leg kind hasHistory) seen (token::live) held ?_
      have readMore : decide (token = scheduledChoiceStop) = false := decide_eq_false notStop
      simp only [scheduledChoiceProgram,scheduledChoicePop,TM2.stepAux,scheduledChoiceRegister,scheduledChoiceTapes,
        Function.update_self,List.head?_cons,List.tail_cons,readMore,Bool.cond_false,Option.isNone_some,Option.getD_some,Option.some.injEq]
      apply congrArg (TM2.Cfg.mk (some (ScheduledChoiceLabel.leg kind moreHistory)) (scheduledChoiceRegister (some token)))
      simp only [scheduledChoiceTapes,Function.update_of_ne (by decide : (91 : Fin 92) ≠ 0),Function.update_self,
        Function.update_comm (by decide : (91 : Fin 92) ≠ 0),Function.update_idem]
    have remaining := ih (token::held) (some token) moreHistory (fun t ht => valid t (List.mem_cons_of_mem token ht))
    have run := scheduledChoiceThen step remaining
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.nil_append,List.any_cons,Bool.or_assoc,moreHistory,List.length_cons,Nat.add_comm] using run

private def scheduledChoiceRestoreRun (h : ℕ) (kind : SteinerForestScheduledTierOutcome) (word rest : List ScheduledChoiceSymbol) :
    ScheduledChoiceRun (h := h) (scheduledChoiceCfg h (some (.returnLeg kind)) none rest word.reverse)
      (scheduledChoiceCfg h none none (scheduledChoiceMark kind::(word++rest)) []) (word.length+1) := by
  let part := scheduledChoiceRestore kind
  let tapes := scheduledChoiceTapes rest word.reverse
  have move := part.runAll (host := scheduledChoiceProgram h) rfl word.reverse tapes rfl rfl
  have result : part.afterTapes word.reverse [] tapes = scheduledChoiceTapes (scheduledChoiceMark kind::(word++rest)) [] := by
    change Function.update (Function.update tapes 0 ([scheduledChoiceMark kind]++word.reverse.reverse++rest)) 91 [] = _
    simp only [tapes,scheduledChoiceTapes,List.reverse_reverse,List.cons_append,List.nil_append,Function.update_idem,
      Function.update_comm (by decide : (91 : Fin 92) ≠ 0)]
  rw [result,List.length_reverse] at move
  exact move

private theorem scheduledChoiceLegHistory (coords : SteinerForestSeedLegCoordinates) :
    (scheduledChoiceFound::(encodeSteinerForestSeedLegCoordinates coords).map scheduledChoiceCoordinate).any (fun token => decide (token = scheduledChoiceHistoryEnd)) =
      !coords.labels.isEmpty := by
  obtain ⟨trial,root,tier,side,labels⟩ := coords
  let outer : SteinerSeedLowCellLookupSymbol := Sum.inl ()
  let tally : SteinerSeedLowCellLookupSymbol := Sum.inr (steinerGraphSeedWordSymbol (some true))
  let bit : SteinerSeedLowCellLookupSymbol := Sum.inr (steinerGraphSeedWordSymbol (some side))
  let rankEnd : Unit ⊕ Option Bool := Sum.inl ()
  let test (token : SteinerSeedLowCellLookupSymbol) := decide (scheduledChoiceCoordinate token = scheduledChoiceHistoryEnd)
  have noOuter : test outer = false := rfl
  have noTally : test tally = false := rfl
  have noSide : test bit = false := by cases side <;> rfl
  have noFound : decide (scheduledChoiceFound = scheduledChoiceHistoryEnd) = false := rfl
  have untagged : encodeSteinerForestSeedLegCoordinates ⟨trial,root,tier,side,labels⟩ =
      List.replicate trial tally++outer::(List.replicate root tally++outer::(List.replicate tier tally++
        outer::bit::(encodeSteinerUnaryHistoryRankWords labels).map steinerForestSeedPositionRankWire)) := by
    cases side <;> rfl
  have noTallies (count : ℕ) : (List.replicate count tally).any test = false := by
    induction count with
    | zero => rfl
    | succ count ih => simp only [List.replicate_succ,List.any_cons,noTally,ih,Bool.false_or]
  have labelsFit : ((encodeSteinerUnaryHistoryRankWords labels).map steinerForestSeedPositionRankWire).any test = !labels.isEmpty := by
    cases labels with
    | nil => rfl
    | cons label tail =>
      change (((List.replicate label (Sum.inr (some true) : Unit ⊕ Option Bool)++[rankEnd])++
        encodeSteinerUnaryHistoryRankWords tail).map steinerForestSeedPositionRankWire).any test = true
      simp only [List.map_append,List.any_append,List.map_cons,List.map_nil,List.any_cons,List.any_nil,show test (steinerForestSeedPositionRankWire rankEnd) = true from rfl,
        Bool.true_or,Bool.or_true]
  rw [untagged]
  simp only [List.any_cons,noFound,Bool.false_or,List.any_map,Function.comp_def,show (fun a => decide (scheduledChoiceCoordinate a = scheduledChoiceHistoryEnd)) = test from rfl,
    List.any_append,noTallies,noOuter,noSide,labelsFit]

private def scheduledChoiceLegWord (coords : SteinerForestSeedLegCoordinates) : List ScheduledChoiceSymbol :=
  scheduledChoiceFound::(encodeSteinerForestSeedLegCoordinates coords).map scheduledChoiceCoordinate

private def scheduledChoiceParseRun (h : ℕ) (payload : List SteinerForestOriginalTierPacketSymbol) (coords : SteinerForestSeedLegCoordinates)
    (later : List ScheduledChoiceSymbol) (kind : SteinerForestScheduledTierOutcome)
    (known : steinerForestScheduledTierOutcome (payload.map scheduledChoiceWorker).head? = some kind) (isJob : kind ≠ .finished) :
    let word := scheduledChoiceLegWord coords
    let carry := word++scheduledChoiceStop::later
    let raw := payload.map (Sum.inr ∘ scheduledChoiceWorker)++scheduledChoiceBoundary::carry
    let chosen := steinerForestScheduledJobChoice kind (!coords.labels.isEmpty)
    ScheduledChoiceRun (h := h) (scheduledChoiceCfg h (some .inspect) none raw [])
      (scheduledChoiceCfg h none none (scheduledChoiceMark chosen::carry) []) (payload.length+2*word.length+4) := by
  let word := scheduledChoiceLegWord coords
  let carry := word++scheduledChoiceStop::later
  let raw := payload.map (Sum.inr ∘ scheduledChoiceWorker)++scheduledChoiceBoundary::carry
  let chosen := steinerForestScheduledJobChoice kind (!coords.labels.isEmpty)
  have see : raw.head?.bind scheduledChoiceRead = (payload.map scheduledChoiceWorker).head? := by
    cases payload with
    | nil =>
      have noneSeen : steinerForestScheduledTierOutcome ([].map scheduledChoiceWorker).head? = none := rfl
      rw [noneSeen] at known
      cases known
    | cons token rest => rfl
  have enter : scheduledChoiceInspect raw.head? = .skip kind := by
    rw [scheduledChoiceInspect,see,known]
    cases kind <;> first | rfl | contradiction
  have inspect : ScheduledChoiceRun (h := h) (scheduledChoiceCfg h (some .inspect) none raw [])
      (scheduledChoiceCfg h (some (.skip kind)) raw.head? raw []) 1 := by
    refine scheduledChoiceTick h .inspect none raw [] ?_
    change TM2.Cfg.mk (some (scheduledChoiceInspect raw.head?)) (scheduledChoiceRegister raw.head?) (scheduledChoiceTapes raw []) = _
    rw [enter]
    rfl
  have skip := scheduledChoiceSkipRun h kind payload carry raw.head?
  have valid (token : ScheduledChoiceSymbol) (present : token ∈ word) : token ≠ scheduledChoiceStop := by
    change token ∈ scheduledChoiceFound::(encodeSteinerForestSeedLegCoordinates coords).map scheduledChoiceCoordinate at present
    rcases List.mem_cons.mp present with rfl|present
    · decide
    · obtain ⟨letter,_,rfl⟩ := List.mem_map.mp present
      intro equal
      change (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr letter)))) : ScheduledChoiceSymbol) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inl false))) at equal
      cases (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj equal)))
  have leg := scheduledChoiceLegRun h kind word later [] none false valid
  have history : word.any (fun token => decide (token = scheduledChoiceHistoryEnd)) = !coords.labels.isEmpty := scheduledChoiceLegHistory coords
  simp only [history,Bool.false_or,List.append_nil] at leg
  have restore := scheduledChoiceRestoreRun h chosen word (scheduledChoiceStop::later)
  have run := scheduledChoiceThen (scheduledChoiceThen (scheduledChoiceThen inspect skip) leg) restore
  have steps : 1+(payload.length+1)+(word.length+1)+(word.length+1) = payload.length+2*word.length+4 := by omega
  rw [steps] at run
  exact run

private def scheduledChoiceFinishedRun (h : ℕ) :
    ScheduledChoiceRun (h := h) (scheduledChoiceCfg h (some .inspect) none [scheduledChoiceStop] [])
      (scheduledChoiceCfg h none none [scheduledChoiceMark .finished] []) 2 := by
  have inspect : ScheduledChoiceRun (h := h) (scheduledChoiceCfg h (some .inspect) none [scheduledChoiceStop] [])
      (scheduledChoiceCfg h (some .finished) (some scheduledChoiceStop) [scheduledChoiceStop] []) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have finish : ScheduledChoiceRun (h := h) (scheduledChoiceCfg h (some .finished) (some scheduledChoiceStop) [scheduledChoiceStop] [])
      (scheduledChoiceCfg h none none [scheduledChoiceMark .finished] []) 1 := by
    refine scheduledChoiceTick h .finished (some scheduledChoiceStop) [scheduledChoiceStop] [] ?_
    change TM2.Cfg.mk (none : Option ScheduledChoiceLabel) scheduledChoiceInitial
      (Function.update (Function.update (scheduledChoiceTapes [scheduledChoiceStop] []) 0 []) 0 [scheduledChoiceMark .finished]) = _
    apply congrArg (TM2.Cfg.mk (none : Option ScheduledChoiceLabel) scheduledChoiceInitial)
    simp only [scheduledChoiceTapes,Function.update_idem]
  exact scheduledChoiceThen inspect finish

private theorem scheduledChoiceReplyParts (h : ℕ) {n : ℕ} (G : Arcs (Fin n)) (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestOriginalRoundingJobs h G) (rest : List SteinerForestRoundingJob) :
    let coords := steinerForestScheduledTierCoordinates h G job member
    let later := (encodeSteinerForestRoundingJobStream ⟨n,rest⟩).map (Sum.inr ∘ scheduledChoiceJob)
    (steinerForestRoundingJobLegAnswer h ⟨n,job::rest⟩).map (Sum.inr ∘ scheduledChoiceJob) = scheduledChoiceLegWord coords++scheduledChoiceStop::later := by
  intro coords later
  rw [steinerForestRoundingJobLegAnswer_original h G job member rest]
  simp only [List.map_cons,List.map_append,List.map_map,scheduledChoiceLegWord,List.cons_append]
  rfl

/-- The choice scan is linear in the raw tier result, so its total cost has a fixed-height polynomial bound. -/
noncomputable def steinerUnaryForestScheduledJobChoiceClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestRawScheduledTierClock h+Polynomial.C 2*steinerUnaryForestRawScheduledTierFrameSize h+Polynomial.C 4

/-- An empty raw schedule stops with its dedicated finished marker. -/
noncomputable def steinerUnaryForestScheduledJobChoiceMachine_run_finished (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let raw := encodeSteinerForestScheduledJobChoice h graph arrivals tape ⟨n,[]⟩
    TM2OutputsInTime (steinerUnaryForestScheduledJobChoiceMachine h) raw (some [scheduledChoiceMark .finished])
      ((steinerUnaryForestScheduledJobChoiceClock h).eval raw.length) := by
  let raw := encodeSteinerForestScheduledJobChoice h graph arrivals tape ⟨n,[]⟩
  have worker := scheduledChoiceRawStage h (steinerUnaryForestRawScheduledTierMachine_run_finished h graph arrivals tape)
  have finish := scheduledChoiceFinishedRun h
  have run := scheduledChoiceThen worker finish
  rw [scheduledChoiceSingleton,scheduledChoiceSingleton] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (steinerUnaryForestRawScheduledTierClock h).eval (encodeSteinerForestRawScheduledTier h graph arrivals tape ⟨n,[]⟩).length+2 ≤
    (steinerUnaryForestScheduledJobChoiceClock h).eval raw.length
  simp only [raw,encodeSteinerForestScheduledJobChoice,List.length_map,steinerUnaryForestScheduledJobChoiceClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C]
  omega

/-- At any original job the native scan consumes the tier result, checks the history, and preserves the whole job reply. -/
noncomputable def steinerUnaryForestScheduledJobChoiceMachine_run_original (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob)
    (kind : SteinerForestScheduledTierOutcome)
    (known : let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
      let reply := steinerForestScheduledTierOriginalReply h graph tape job member
      let output := steinerForestScheduledTierRunAnswer h graph arrivals coords reply ⟨n,job::rest⟩
      steinerForestScheduledTierOutcome output.head? = some kind) (isJob : kind ≠ .finished) :
    let stream : SteinerForestRoundingJobStream := ⟨n,job::rest⟩
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let raw := encodeSteinerForestScheduledJobChoice h graph arrivals tape stream
    TM2OutputsInTime (steinerUnaryForestScheduledJobChoiceMachine h) raw (some (steinerForestScheduledJobChoiceAnswer h kind coords stream))
      ((steinerUnaryForestScheduledJobChoiceClock h).eval raw.length) := by
  let stream : SteinerForestRoundingJobStream := ⟨n,job::rest⟩
  let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
  let reply := steinerForestScheduledTierOriginalReply h graph tape job member
  let payload := steinerUnaryForestOriginalTierFromPacketAnswer h graph arrivals coords reply
  let word := scheduledChoiceLegWord coords
  let later : List ScheduledChoiceSymbol := (encodeSteinerForestRoundingJobStream ⟨n,rest⟩).map (Sum.inr ∘ scheduledChoiceJob)
  let out := steinerForestScheduledTierRunAnswer h graph arrivals coords reply stream
  let raw := encodeSteinerForestScheduledJobChoice h graph arrivals tape stream
  let result := steinerForestScheduledJobChoiceAnswer h kind coords stream
  have shape : out.map Sum.inr = payload.map (Sum.inr ∘ scheduledChoiceWorker)++scheduledChoiceBoundary::(word++scheduledChoiceStop::later) := by
    change (payload.map scheduledChoiceWorker++(Sum.inl () : SteinerForestScheduledTierFrameSymbol)::
      (steinerForestRoundingJobLegAnswer h stream).map scheduledChoiceJob).map Sum.inr = _
    simp only [List.map_append,List.map_cons,List.map_map]
    rw [scheduledChoiceReplyParts h graph.toFinset job member rest]
    rfl
  have first : steinerForestScheduledTierOutcome (payload.map scheduledChoiceWorker).head? = some kind := by
    change steinerForestScheduledTierOutcome (payload.map scheduledChoiceWorker++(Sum.inl () : SteinerForestScheduledTierFrameSymbol)::
      (steinerForestRoundingJobLegAnswer h stream).map scheduledChoiceJob).head? = some kind at known
    cases split : payload with
    | nil =>
      have impossible : steinerForestScheduledTierOutcome (some (Sum.inl ())) = none := rfl
      rw [split] at known
      change steinerForestScheduledTierOutcome (some (Sum.inl ())) = some kind at known
      rw [impossible] at known
      cases known
    | cons token more =>
      rw [split] at known
      exact known
  have worker := scheduledChoiceRawStage h (steinerUnaryForestRawScheduledTierMachine_run_original h graph arrivals tape job member rest)
  have parse := scheduledChoiceParseRun h payload coords later kind first isJob
  have stage : ScheduledChoiceRun (h := h) (scheduledChoiceCfg h (some .inspect) none (out.map Sum.inr) [])
      (scheduledChoiceCfg h none none result []) (payload.length+2*word.length+4) := by
    have shapeOut : result = scheduledChoiceMark (steinerForestScheduledJobChoice kind (!coords.labels.isEmpty))::(word++scheduledChoiceStop::later) := by
      unfold result steinerForestScheduledJobChoiceAnswer
      rw [scheduledChoiceReplyParts h graph.toFinset job member rest]
    rw [shape,shapeOut]
    exact parse
  have run := scheduledChoiceThen worker stage
  rw [scheduledChoiceSingleton,scheduledChoiceSingleton] at run
  have fits := steinerForestRawScheduledTierAnswer_length_le h graph arrivals tape job member rest
  have stageSize : payload.length+2*word.length ≤ 2*out.length := by
    have size := congrArg List.length shape
    simp only [List.length_append,List.length_cons,List.length_map] at size
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (steinerUnaryForestRawScheduledTierClock h).eval (encodeSteinerForestRawScheduledTier h graph arrivals tape stream).length+
    (payload.length+2*word.length+4) ≤ (steinerUnaryForestScheduledJobChoiceClock h).eval raw.length
  change out.length ≤ (steinerUnaryForestRawScheduledTierFrameSize h).eval (encodeSteinerForestRawScheduledTier h graph arrivals tape stream).length at fits
  simp only [raw,encodeSteinerForestScheduledJobChoice,List.length_map,steinerUnaryForestScheduledJobChoiceClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C]
  omega

private theorem scheduledChoiceIsSome {α : Type*} (accept : Bool) (value : α) :
    (if accept then some value else none).isSome = accept := by cases accept <;> rfl

/-- A complete seed decode makes the native choice equal to the original job's selected-arc test. -/
noncomputable def steinerUnaryForestScheduledJobChoiceMachine_run_decoded (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (unread : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob)
    {decoded} (success : decodeCompleteSteinerSeed graph.toFinset h
      (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
      (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (List.ofFn seed) = some decoded) :
    let stream : SteinerForestRoundingJobStream := ⟨n,job::rest⟩
    let raw := encodeSteinerForestScheduledJobChoice h graph arrivals (List.ofFn seed++unread) stream
    let selected := (steinerForestOriginalRoundingJobDecision h graph.toFinset arrivals decoded.1.1 job member).isSome
    let out := scheduledChoiceMark (.decided selected)::(steinerForestRoundingJobLegAnswer h stream).map (Sum.inr ∘ scheduledChoiceJob)
    TM2OutputsInTime (steinerUnaryForestScheduledJobChoiceMachine h) raw (some out) ((steinerUnaryForestScheduledJobChoiceClock h).eval raw.length) := by
  intro stream raw selected out
  let G := graph.toFinset
  let tape := List.ofFn seed++unread
  let coords := steinerForestScheduledTierCoordinates h G job member
  let data := steinerForestOriginalRoundingJobData h G job member
  let root := heightForestRoot data.2.2
  let side := heightForestSide data.2.2
  let node := heightForestHistory data.2.2
  let sample := decoded.1.1 data.1 root data.2.1
  let verdict := decide (sample.1.val < 2^data.2.1.val ∧ forestLegSelected G (forestFractionalRun G h arrivals).1
    (forestScale G h) root data.2.1 sample side node)
  have known := steinerForestScheduledTierOutcome_decoded h graph arrivals seed unread job member rest success
  have native := steinerUnaryForestScheduledJobChoiceMachine_run_original h graph arrivals tape job member rest (.decided verdict) known (by intro same; cases same)
  have semantics := congrArg Option.isSome (steinerForestScheduledTierSelects_decoded h graph arrivals seed unread job member rest success)
  rw [scheduledChoiceIsSome,steinerForestScheduledTierSelects,known] at semantics
  have same : (some (SteinerForestScheduledTierOutcome.decided verdict) == some (SteinerForestScheduledTierOutcome.decided true)) = verdict := by
    cases verdict <;> rfl
  rw [same] at semantics
  have answer : steinerForestScheduledJobChoiceAnswer h (.decided verdict) coords stream = out := by
    change scheduledChoiceMark (.decided (verdict && !coords.labels.isEmpty))::(steinerForestRoundingJobLegAnswer h stream).map (Sum.inr ∘ scheduledChoiceJob) = out
    rw [semantics]
  change TM2OutputsInTime (steinerUnaryForestScheduledJobChoiceMachine h) raw (some (steinerForestScheduledJobChoiceAnswer h (.decided verdict) coords stream)) _ at native
  rw [answer] at native
  exact native

/-- Insufficient sampled bits keep the sampling-exhaustion marker and the exact continuation. -/
noncomputable def steinerUnaryForestScheduledJobChoiceMachine_run_sampleShort (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob)
    (short : tape.length < steinerBitBudget graph.toFinset h) :
    let stream : SteinerForestRoundingJobStream := ⟨n,job::rest⟩
    let raw := encodeSteinerForestScheduledJobChoice h graph arrivals tape stream
    let out := scheduledChoiceMark .sampleShort::(steinerForestRoundingJobLegAnswer h stream).map (Sum.inr ∘ scheduledChoiceJob)
    TM2OutputsInTime (steinerUnaryForestScheduledJobChoiceMachine h) raw (some out) ((steinerUnaryForestScheduledJobChoiceClock h).eval raw.length) :=
  steinerUnaryForestScheduledJobChoiceMachine_run_original h graph arrivals tape job member rest .sampleShort
    (steinerForestScheduledTierOutcome_sampleShort h graph arrivals tape job member rest short) (by decide)

/-- A sampled budget with no decode keeps the separate decoding-exhaustion marker and the exact continuation. -/
noncomputable def steinerUnaryForestScheduledJobChoiceMachine_run_decodeShort (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (unread : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob)
    (failed : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) = none) :
    let stream : SteinerForestRoundingJobStream := ⟨n,job::rest⟩
    let raw := encodeSteinerForestScheduledJobChoice h graph arrivals (List.ofFn seed++unread) stream
    let out := scheduledChoiceMark .decodeShort::(steinerForestRoundingJobLegAnswer h stream).map (Sum.inr ∘ scheduledChoiceJob)
    TM2OutputsInTime (steinerUnaryForestScheduledJobChoiceMachine h) raw (some out) ((steinerUnaryForestScheduledJobChoiceClock h).eval raw.length) :=
  steinerUnaryForestScheduledJobChoiceMachine_run_original h graph arrivals (List.ofFn seed++unread) job member rest .decodeShort
    (steinerForestScheduledTierOutcome_decodeShort h graph arrivals seed unread job member rest failed) (by decide)

/-- The choice output is no longer than the tier result it replaces. -/
theorem steinerForestScheduledJobChoiceAnswer_length_le (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob)
    (kind : SteinerForestScheduledTierOutcome) :
    let stream : SteinerForestRoundingJobStream := ⟨n,job::rest⟩
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    (steinerForestScheduledJobChoiceAnswer h kind coords stream).length ≤
      (steinerUnaryForestRawScheduledTierFrameSize h).eval (encodeSteinerForestScheduledJobChoice h graph arrivals tape stream).length := by
  intro stream coords
  let reply := steinerForestScheduledTierOriginalReply h graph tape job member
  let tierOut := steinerForestScheduledTierRunAnswer h graph arrivals coords reply stream
  have bound : tierOut.length ≤ (steinerUnaryForestRawScheduledTierFrameSize h).eval (encodeSteinerForestRawScheduledTier h graph arrivals tape stream).length :=
    steinerForestRawScheduledTierAnswer_length_le h graph arrivals tape job member rest
  have size : (steinerForestScheduledJobChoiceAnswer h kind coords stream).length ≤ tierOut.length := by
    simp only [tierOut,steinerForestScheduledJobChoiceAnswer,steinerForestScheduledTierRunAnswer,List.length_append,List.length_cons,List.length_map]
    omega
  simpa only [encodeSteinerForestScheduledJobChoice,List.length_map] using size.trans bound

end OnlineReachabilityPreservers
