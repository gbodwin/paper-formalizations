import OnlineReachabilityPreservers.SteinerUnaryForestOriginalReplayStepMachine

/-! Reframe the live step output for the next arrival or forward the untreated stream to fallback. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev FeedbackSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev FeedbackWord := List FeedbackSymbol
private def feedbackBoundary : FeedbackSymbol := Sum.inl ()
private def feedbackMark (outcome : SteinerForestScheduledTierOutcome) : FeedbackSymbol := Sum.inr (Sum.inr (Sum.inl (some outcome)))
private def feedbackShort (sampling : Bool) : SteinerForestScheduledTierOutcome := if sampling then .sampleShort else .decodeShort

/-- Supply the original canonical graph ahead of the exact native replay-step reply. -/
def encodeSteinerForestOriginalReplayFeedback {n : ℕ} (G : Arcs (Fin n)) (reply : List FeedbackSymbol) :
    List SteinerForestScheduledLegEndpointSymbol :=
  steinerForestCanonicalRoundGraphWord G++feedbackBoundary::reply

private def feedbackReply (demand pending context reply : FeedbackWord) : FeedbackWord :=
  demand++feedbackBoundary::(pending++feedbackBoundary::(context++feedbackBoundary::reply))

/-- Name the exact fields returned by a replay step. -/
def encodeSteinerForestOriginalReplayFeedbackFields {n : ℕ} (G : Arcs (Fin n))
    (demand pending context reply : FeedbackWord) : List SteinerForestScheduledLegEndpointSymbol :=
  encodeSteinerForestOriginalReplayFeedback G (feedbackReply demand pending context reply)

/-- The next active frame uses the same graph and the newly purchased graph and context. -/
def steinerForestOriginalReplayFeedbackActive {n : ℕ} (G purchased : Arcs (Fin n)) (context pending : FeedbackWord) :
    List SteinerForestScheduledLegEndpointSymbol :=
  feedbackMark (.decided false)::steinerForestCanonicalRoundGraphWord purchased++feedbackBoundary::
    encodeSteinerForestRoundAdvance G purchased (context++feedbackBoundary::pending)

/-- A permanent miss returns the purchased graph and the later untreated requests. -/
def steinerForestOriginalReplayFeedbackMiss {n : ℕ} (purchased : Arcs (Fin n)) (pending : FeedbackWord) :
    List SteinerForestScheduledLegEndpointSymbol :=
  feedbackMark (.decided true)::steinerForestCanonicalRoundGraphWord purchased++feedbackBoundary::pending

/-- A shortage leaves the current request at the front of the untreated stream. -/
def steinerForestOriginalReplayFeedbackShort (sampling : Bool) (demand pending : FeedbackWord) :
    List SteinerForestScheduledLegEndpointSymbol :=
  feedbackMark (feedbackShort sampling)::(demand++pending)

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype FeedbackSymbol := steinerUnaryForestOriginalDemandNonselfMachine.Γk₀Fin

private inductive ReplayFeedbackTransfer where
  | saveOriginal | saveDemand | savePending | saveContext | saveGraph (permanent : Bool)
  | restorePending (permanent : Bool) | restoreContext | restoreOriginal | emitPurchased (permanent : Bool)
  | shortPending (sampling : Bool) | shortDemand (sampling : Bool)
  deriving Fintype

private inductive ReplayFeedbackClear where
  | consumedDemand (permanent : Bool)
  | shortReply (sampling : Bool) | shortOriginal (sampling : Bool) | shortContext (sampling : Bool)
  | missOriginal | missContext
  deriving Fintype

private inductive ReplayFeedbackLabel where
  | transfer (part : ReplayFeedbackTransfer) | discard (field : ReplayFeedbackClear) | inspect
  | copyPurchased | restorePurchased | separateOriginal
  deriving Fintype

private abbrev FeedbackRegister := Option FeedbackSymbol
private abbrev FeedbackCode := StackMachineTag.Program (Fin 7) FeedbackSymbol ReplayFeedbackLabel FeedbackRegister
private abbrev FeedbackTapes := Fin 7 → FeedbackWord

private def feedbackMove (source destination : Fin 7) (apart : source ≠ destination)
    (delimiter : Option FeedbackSymbol) (insert : FeedbackWord) (part : ReplayFeedbackTransfer)
    (after : Option ReplayFeedbackLabel) : StackPrefixMove (Fin 7) FeedbackSymbol ReplayFeedbackLabel FeedbackRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .transfer part
  after := after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def feedbackLoad (slot : Fin 7) (apart : (0 : Fin 7) ≠ slot) (part : ReplayFeedbackTransfer) (after : ReplayFeedbackLabel) :=
  feedbackMove 0 slot apart (some feedbackBoundary) [] part (some after)

private def feedbackPart : ReplayFeedbackTransfer → StackPrefixMove (Fin 7) FeedbackSymbol ReplayFeedbackLabel FeedbackRegister
  | .saveOriginal => feedbackLoad 1 (by decide) .saveOriginal (.transfer .saveDemand)
  | .saveDemand => feedbackLoad 2 (by decide) .saveDemand (.transfer .savePending)
  | .savePending => feedbackLoad 3 (by decide) .savePending (.transfer .saveContext)
  | .saveContext => feedbackLoad 4 (by decide) .saveContext .inspect
  | .saveGraph permanent => feedbackMove 0 5 (by decide) none [] (.saveGraph permanent)
      (some (if permanent then .discard .missOriginal else .transfer (.restorePending false)))
  | .restorePending permanent => feedbackMove 3 0 (by decide) none [feedbackBoundary] (.restorePending permanent)
      (some (if permanent then .transfer (.emitPurchased true) else .transfer .restoreContext))
  | .restoreContext => feedbackMove 4 0 (by decide) none [feedbackBoundary] .restoreContext (some .copyPurchased)
  | .restoreOriginal => feedbackMove 1 0 (by decide) none [feedbackBoundary] .restoreOriginal (some (.transfer (.emitPurchased false)))
  | .emitPurchased permanent => feedbackMove 5 0 (by decide) none [feedbackMark (.decided permanent)] (.emitPurchased permanent) none
  | .shortPending sampling => feedbackMove 3 0 (by decide) none [] (.shortPending sampling) (some (.transfer (.shortDemand sampling)))
  | .shortDemand sampling => feedbackMove 2 0 (by decide) none [feedbackMark (feedbackShort sampling)] (.shortDemand sampling) none

private def feedbackCopyPurchased : StackWordCopy (Fin 7) FeedbackSymbol ReplayFeedbackLabel FeedbackRegister where
  source := 5
  scratch := 6
  destination := 0
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyPurchased
  restore := .restorePurchased
  after := some .separateOriginal
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def feedbackClearSlot : ReplayFeedbackClear → Fin 7
  | .consumedDemand _ => 2
  | .shortReply _ => 0
  | .shortOriginal _ | .missOriginal => 1
  | .shortContext _ | .missContext => 4
private def feedbackAfterClear : ReplayFeedbackClear → ReplayFeedbackLabel
  | .consumedDemand permanent => .transfer (.saveGraph permanent)
  | .shortReply sampling => .discard (.shortOriginal sampling)
  | .shortOriginal sampling => .discard (.shortContext sampling)
  | .shortContext sampling => .transfer (.shortPending sampling)
  | .missOriginal => .discard .missContext
  | .missContext => .transfer (.restorePending true)

private def feedbackNext (label : ReplayFeedbackLabel) : FeedbackCode := load (fun _ => none) (goto fun _ => label)
private def feedbackProgram : ReplayFeedbackLabel → FeedbackCode
  | .transfer part => (feedbackPart part).code
  | .discard field => pop (feedbackClearSlot field) (fun _ seen => seen) <|
      branch Option.isSome (feedbackNext (.discard field)) (feedbackNext (feedbackAfterClear field))
  | .inspect => pop 0 (fun _ seen => seen) <|
      branch (fun r => decide (r = some (feedbackMark (.decided false)))) (feedbackNext (.discard (.consumedDemand false))) <|
        branch (fun r => decide (r = some (feedbackMark (.decided true)))) (feedbackNext (.discard (.consumedDemand true))) <|
          branch (fun r => decide (r = some (feedbackMark .sampleShort)))
            (feedbackNext (.discard (.shortReply true))) (feedbackNext (.discard (.shortReply false)))
  | .copyPurchased => feedbackCopyPurchased.scanCode
  | .restorePurchased => feedbackCopyPurchased.restorePart.code
  | .separateOriginal => push 0 (fun _ => feedbackBoundary) (feedbackNext (.transfer .restoreOriginal))

/-- Route a replay step's exact native reply according to its current state or shortage marker. -/
abbrev steinerUnaryForestOriginalReplayFeedbackMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 0
  Γ _ := FeedbackSymbol
  Λ := ReplayFeedbackLabel
  σ := FeedbackRegister
  m := feedbackProgram
  main := .transfer .saveOriginal
  initialState := none

private abbrev FeedbackHost := steinerUnaryForestOriginalReplayFeedbackMachine
private def feedbackTapes (live original demand pending context purchased : FeedbackWord) : FeedbackTapes :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (fun _ => [])
    5 purchased) 4 context) 3 pending) 2 demand) 1 original) 0 live
private def feedbackCfg (label : Option ReplayFeedbackLabel) (tapes : FeedbackTapes) : FeedbackHost.Cfg := ⟨label,none,tapes⟩
private abbrev FeedbackRun (a b : FeedbackHost.Cfg) (steps : ℕ) := EvalsToInTime FeedbackHost.step a (some b) steps
private def feedbackThen {a b c : FeedbackHost.Cfg} {x y : ℕ}
    (first : FeedbackRun a b x) (second : FeedbackRun b c y) : FeedbackRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second
private def feedbackTick {a b : FeedbackHost.Cfg} (step : FeedbackHost.step a = some b) : FeedbackRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private theorem feedbackSingleton (label : Option ReplayFeedbackLabel) (live : FeedbackWord) :
    feedbackCfg label (feedbackTapes live [] [] [] [] []) = ⟨label,none,fun slot => if slot = 0 then live else []⟩ := by
  apply congrArg (TM2.Cfg.mk label none)
  simp only [feedbackTapes,Function.update_eq_self]
  exact funext fun slot => Function.update_apply (fun _ : Fin 7 => []) 0 live slot

private theorem feedbackSetLive (live original demand pending context purchased next : FeedbackWord) :
    Function.update (feedbackTapes live original demand pending context purchased) 0 next =
      feedbackTapes next original demand pending context purchased := by
  funext port
  fin_cases port <;> rfl

private theorem feedbackSetOriginal (live original demand pending context purchased next : FeedbackWord) :
    Function.update (feedbackTapes live original demand pending context purchased) 1 next =
      feedbackTapes live next demand pending context purchased := by
  funext port
  fin_cases port <;> rfl

private theorem feedbackSetDemand (live original demand pending context purchased next : FeedbackWord) :
    Function.update (feedbackTapes live original demand pending context purchased) 2 next =
      feedbackTapes live original next pending context purchased := by
  funext port
  fin_cases port <;> rfl

private theorem feedbackSetPending (live original demand pending context purchased next : FeedbackWord) :
    Function.update (feedbackTapes live original demand pending context purchased) 3 next =
      feedbackTapes live original demand next context purchased := by
  funext port
  fin_cases port <;> rfl

private theorem feedbackSetContext (live original demand pending context purchased next : FeedbackWord) :
    Function.update (feedbackTapes live original demand pending context purchased) 4 next =
      feedbackTapes live original demand pending next purchased := by
  funext port
  fin_cases port <;> rfl

private theorem feedbackSetPurchased (live original demand pending context purchased next : FeedbackWord) :
    Function.update (feedbackTapes live original demand pending context purchased) 5 next =
      feedbackTapes live original demand pending context next := by
  funext port
  fin_cases port <;> rfl

private def feedbackDiscardCore (field : ReplayFeedbackClear) (word : FeedbackWord) (tapes : FeedbackTapes) :
    let slot := feedbackClearSlot field
    FeedbackRun (feedbackCfg (some (.discard field)) (Function.update tapes slot word))
      (feedbackCfg (some (feedbackAfterClear field)) (Function.update tapes slot [])) (word.length+1) := by
  intro slot
  induction word with
  | nil =>
    apply feedbackTick
    change some (TM2.stepAux (feedbackProgram (.discard field)) none (Function.update tapes slot [])) = _
    simp only [feedbackProgram,TM2.stepAux,slot,Function.update_self,Function.update_idem,List.head?_nil,List.tail_nil,
      Option.isSome_none,Bool.cond_false]
    rfl
  | cons mark word ih =>
    have one : FeedbackRun (feedbackCfg (some (.discard field)) (Function.update tapes slot (mark::word)))
        (feedbackCfg (some (.discard field)) (Function.update tapes slot word)) 1 := by
      apply feedbackTick
      change some (TM2.stepAux (feedbackProgram (.discard field)) none (Function.update tapes slot (mark::word))) = _
      simp only [feedbackProgram,TM2.stepAux,slot,Function.update_self,Function.update_idem,List.head?_cons,List.tail_cons,
        Option.isSome_some,Bool.cond_true]
      rfl
    simpa only [List.length_cons,Nat.add_comm 1] using feedbackThen one ih

private def feedbackDiscardRun (field : ReplayFeedbackClear) (word : FeedbackWord) (tapes : FeedbackTapes)
    (source : tapes (feedbackClearSlot field) = word) :
    FeedbackRun (feedbackCfg (some (.discard field)) tapes)
      (feedbackCfg (some (feedbackAfterClear field)) (Function.update tapes (feedbackClearSlot field) [])) (word.length+1) := by
  have run := feedbackDiscardCore field word tapes
  dsimp only at run
  rw [← source,Function.update_eq_self] at run
  simpa only [source] using run

private theorem feedbackGraphSafe {n : ℕ} (G : Arcs (Fin n)) : feedbackBoundary ∉ steinerForestCanonicalRoundGraphWord G := by
  intro member
  simp only [steinerForestCanonicalRoundGraphWord,List.mem_cons,List.mem_map] at member
  rcases member with same | ⟨_,_,same⟩ <;> cases same

private def feedbackLoadRun (part : ReplayFeedbackTransfer) (word rest : FeedbackWord) (tapes : FeedbackTapes)
    (sourcePort : (feedbackPart part).source = 0) (delimiter : (feedbackPart part).delimiter = some feedbackBoundary)
    (insert : (feedbackPart part).insert = []) (shape : tapes 0 = word++feedbackBoundary::rest)
    (safe : feedbackBoundary ∉ word) :
    FeedbackRun (feedbackCfg (some ((feedbackPart part).again)) tapes)
      (feedbackCfg (feedbackPart part).after
        (Function.update (Function.update tapes (feedbackPart part).destination (word.reverse++tapes (feedbackPart part).destination)) 0 rest))
      (word.length+1) := by
  let move := feedbackPart part
  have keep : ∀ token ∈ word, move.accept (some token) = true := by
    intro token present
    simp only [StackPrefixMove.accept,move,delimiter]
    exact decide_eq_true (fun eq => safe (Option.some.inj eq ▸ present))
  have stop : move.accept (some feedbackBoundary) = false := by
    simp only [StackPrefixMove.accept,move,delimiter,ne_eq,not_true_eq_false,decide_false]
  have usingMove : feedbackProgram move.again = move.code := by cases part <;> rfl
  have source : tapes move.source = word++feedbackBoundary::rest := by simpa only [move,sourcePort] using shape
  have initial : move.initial = none := by cases part <;> rfl
  have run := move.run (host := feedbackProgram) usingMove word (feedbackBoundary::rest) tapes source keep stop
  simpa only [move,FeedbackRun,FinTM2.step,FinTM2.Cfg,steinerUnaryForestOriginalReplayFeedbackMachine,feedbackCfg,StackPrefixMove.afterTapes,sourcePort,insert,initial,List.nil_append,List.tail_cons] using run

private def feedbackReadFields (original demand pending context reply : FeedbackWord)
    (safeOriginal : feedbackBoundary ∉ original) (safeDemand : feedbackBoundary ∉ demand)
    (safePending : feedbackBoundary ∉ pending) (safeContext : feedbackBoundary ∉ context) :
    FeedbackRun (feedbackCfg (some (.transfer .saveOriginal))
      (feedbackTapes (original++feedbackBoundary::feedbackReply demand pending context reply) [] [] [] [] []))
      (feedbackCfg (some .inspect) (feedbackTapes reply original.reverse demand.reverse pending.reverse context.reverse []))
      (original.length+1+(demand.length+1)+(pending.length+1)+(context.length+1)) := by
  let afterOriginal := feedbackReply demand pending context reply
  let afterDemand := pending++feedbackBoundary::(context++feedbackBoundary::reply)
  let afterPending := context++feedbackBoundary::reply
  let t0 := feedbackTapes (original++feedbackBoundary::afterOriginal) [] [] [] [] []
  have orig := feedbackLoadRun .saveOriginal original afterOriginal t0 rfl rfl rfl rfl safeOriginal
  change FeedbackRun (feedbackCfg (some (.transfer .saveOriginal)) t0)
    (feedbackCfg (some (.transfer .saveDemand)) (Function.update (Function.update t0 1 (original.reverse++[])) 0 afterOriginal))
    (original.length+1) at orig
  simp only [t0,List.append_nil,feedbackSetOriginal,feedbackSetLive] at orig
  let t1 := feedbackTapes afterOriginal original.reverse [] [] [] []
  have request := feedbackLoadRun .saveDemand demand afterDemand t1 rfl rfl rfl rfl safeDemand
  change FeedbackRun (feedbackCfg (some (.transfer .saveDemand)) t1)
    (feedbackCfg (some (.transfer .savePending)) (Function.update (Function.update t1 2 (demand.reverse++[])) 0 afterDemand))
    (demand.length+1) at request
  simp only [t1,List.append_nil,feedbackSetDemand,feedbackSetLive] at request
  let t2 := feedbackTapes afterDemand original.reverse demand.reverse [] [] []
  have future := feedbackLoadRun .savePending pending afterPending t2 rfl rfl rfl rfl safePending
  change FeedbackRun (feedbackCfg (some (.transfer .savePending)) t2)
    (feedbackCfg (some (.transfer .saveContext)) (Function.update (Function.update t2 3 (pending.reverse++[])) 0 afterPending))
    (pending.length+1) at future
  simp only [t2,List.append_nil,feedbackSetPending,feedbackSetLive] at future
  let t3 := feedbackTapes afterPending original.reverse demand.reverse pending.reverse [] []
  have ctx := feedbackLoadRun .saveContext context reply t3 rfl rfl rfl rfl safeContext
  change FeedbackRun (feedbackCfg (some (.transfer .saveContext)) t3)
    (feedbackCfg (some .inspect) (Function.update (Function.update t3 4 (context.reverse++[])) 0 reply))
    (context.length+1) at ctx
  simp only [t3,List.append_nil,feedbackSetContext,feedbackSetLive] at ctx
  exact feedbackThen (feedbackThen (feedbackThen orig request) future) ctx

private theorem feedbackLive (live original demand pending context purchased : FeedbackWord) :
    feedbackTapes live original demand pending context purchased 0 = live := Function.update_self ..

private def feedbackInspectActive (permanent : Bool) (reply original demand pending context : FeedbackWord) :
    FeedbackRun (feedbackCfg (some .inspect)
      (feedbackTapes (feedbackMark (.decided permanent)::reply) original demand pending context []))
      (feedbackCfg (some (.discard (.consumedDemand permanent))) (feedbackTapes reply original demand pending context [])) 1 := by
  cases permanent <;> apply feedbackTick <;>
    change some (TM2.stepAux (feedbackProgram .inspect) none
      (feedbackTapes (_::reply) original demand pending context [])) = _ <;>
    simp only [feedbackProgram,TM2.stepAux,feedbackLive,List.head?_cons,List.tail_cons,feedbackSetLive] <;> rfl

private def feedbackInspectShort (sampling : Bool) (reply original demand pending context : FeedbackWord) :
    FeedbackRun (feedbackCfg (some .inspect)
      (feedbackTapes (feedbackMark (feedbackShort sampling)::reply) original demand pending context []))
      (feedbackCfg (some (.discard (.shortReply sampling))) (feedbackTapes reply original demand pending context [])) 1 := by
  cases sampling <;> apply feedbackTick <;>
    change some (TM2.stepAux (feedbackProgram .inspect) none
      (feedbackTapes (_::reply) original demand pending context [])) = _ <;>
    simp only [feedbackProgram,TM2.stepAux,feedbackLive,List.head?_cons,List.tail_cons,feedbackSetLive] <;> rfl

private def feedbackRestore (part : ReplayFeedbackTransfer) (word live : FeedbackWord) (tapes : FeedbackTapes)
    (destination : (feedbackPart part).destination = 0) (delimiter : (feedbackPart part).delimiter = none)
    (source : tapes (feedbackPart part).source = word.reverse) (target : tapes 0 = live) :
    FeedbackRun (feedbackCfg (some (feedbackPart part).again) tapes)
      (feedbackCfg (feedbackPart part).after (Function.update
        (Function.update tapes 0 ((feedbackPart part).insert++word++live)) (feedbackPart part).source [])) (word.length+1) := by
  let move := feedbackPart part
  have on : feedbackProgram move.again = move.code := by cases part <;> rfl
  have initial : move.initial = none := by cases part <;> rfl
  have run := move.runAll (host := feedbackProgram) on word.reverse tapes source delimiter
  simpa only [FeedbackRun,FinTM2.step,FinTM2.Cfg,steinerUnaryForestOriginalReplayFeedbackMachine,feedbackCfg,StackPrefixMove.afterTapes,move,initial,destination,target,
    List.tail_nil,List.reverse_reverse,List.length_reverse] using run

private def feedbackAcceptGraph (permanent : Bool) (graph original demand pending context : FeedbackWord) :
    FeedbackRun (feedbackCfg (some (.discard (.consumedDemand permanent))) (feedbackTapes graph original demand pending context []))
      (feedbackCfg (some (if permanent then .discard .missOriginal else .transfer (.restorePending false)))
        (feedbackTapes [] original [] pending context graph.reverse)) (demand.length+1+(graph.length+1)) := by
  let t0 := feedbackTapes graph original demand pending context []
  let t1 := feedbackTapes graph original [] pending context []
  have discard := feedbackDiscardRun (.consumedDemand permanent) demand t0 rfl
  change FeedbackRun (feedbackCfg (some (.discard (.consumedDemand permanent))) t0)
    (feedbackCfg (some (.transfer (.saveGraph permanent))) (Function.update t0 2 [])) (demand.length+1) at discard
  simp only [t0,feedbackSetDemand] at discard
  let part := feedbackPart (.saveGraph permanent)
  have save := part.runAll (host := feedbackProgram) rfl graph t1 rfl rfl
  change FeedbackRun (feedbackCfg (some (.transfer (.saveGraph permanent))) t1)
    (feedbackCfg (some (if permanent then .discard .missOriginal else .transfer (.restorePending false)))
      (Function.update (Function.update t1 5 (graph.reverse++[])) 0 [])) (graph.length+1) at save
  simp only [t1,feedbackSetPurchased,feedbackSetLive,List.append_nil] at save
  exact feedbackThen discard save

private def feedbackResume (original pending context graph : FeedbackWord) :
    FeedbackRun (feedbackCfg (some (.transfer (.restorePending false)))
      (feedbackTapes [] original.reverse [] pending.reverse context.reverse graph.reverse))
      (feedbackCfg none (feedbackTapes
        (feedbackMark (.decided false)::(graph++feedbackBoundary::(original++feedbackBoundary::
          (graph++feedbackBoundary::(context++feedbackBoundary::pending))))) [] [] [] [] []))
      (pending.length+1+(context.length+1)+(2*graph.length+2)+1+(original.length+1)+(graph.length+1)) := by
  let future := feedbackBoundary::pending
  let withContext := feedbackBoundary::(context++future)
  let withPrior := graph++withContext
  let originalTail := feedbackBoundary::withPrior
  let withOriginal := feedbackBoundary::(original++originalTail)
  let t0 := feedbackTapes [] original.reverse [] pending.reverse context.reverse graph.reverse
  have emitPending := feedbackRestore (.restorePending false) pending [] t0 rfl rfl rfl rfl
  change FeedbackRun (feedbackCfg (some (.transfer (.restorePending false))) t0)
    (feedbackCfg (some (.transfer .restoreContext)) (Function.update (Function.update t0 0 ([feedbackBoundary]++pending++[])) 3 []))
    (pending.length+1) at emitPending
  simp only [t0,List.append_nil,List.singleton_append,feedbackSetLive,feedbackSetPending] at emitPending
  let t1 := feedbackTapes future original.reverse [] [] context.reverse graph.reverse
  have emitContext := feedbackRestore .restoreContext context future t1 rfl rfl rfl rfl
  change FeedbackRun (feedbackCfg (some (.transfer .restoreContext)) t1)
    (feedbackCfg (some .copyPurchased) (Function.update (Function.update t1 0 ([feedbackBoundary]++context++future)) 4 []))
    (context.length+1) at emitContext
  simp only [t1,List.cons_append,feedbackSetLive,feedbackSetContext] at emitContext
  let t2 := feedbackTapes withContext original.reverse [] [] [] graph.reverse
  have copied := feedbackCopyPurchased.run (host := feedbackProgram) rfl rfl graph.reverse t2 rfl rfl
  change FeedbackRun (feedbackCfg (some .copyPurchased) t2)
    (feedbackCfg (some .separateOriginal) (Function.update t2 0 (graph.reverse.reverse++withContext)))
    (2*graph.reverse.length+2) at copied
  simp only [t2,List.reverse_reverse,List.length_reverse,feedbackSetLive] at copied
  have marked : FeedbackRun (feedbackCfg (some .separateOriginal) (feedbackTapes withPrior original.reverse [] [] [] graph.reverse))
      (feedbackCfg (some (.transfer .restoreOriginal)) (feedbackTapes originalTail original.reverse [] [] [] graph.reverse)) 1 := by
    apply feedbackTick
    change some (TM2.stepAux (feedbackProgram .separateOriginal) none (feedbackTapes withPrior original.reverse [] [] [] graph.reverse)) = _
    rw [feedbackProgram,TM2.stepAux]
    change some (feedbackCfg (some (.transfer .restoreOriginal))
      (Function.update (feedbackTapes withPrior original.reverse [] [] [] graph.reverse) 0 originalTail)) = _
    rw [feedbackSetLive]
  let t3 := feedbackTapes originalTail original.reverse [] [] [] graph.reverse
  have emitOriginal := feedbackRestore .restoreOriginal original originalTail t3 rfl rfl rfl rfl
  change FeedbackRun (feedbackCfg (some (.transfer .restoreOriginal)) t3)
    (feedbackCfg (some (.transfer (.emitPurchased false))) (Function.update (Function.update t3 0 ([feedbackBoundary]++original++originalTail)) 1 []))
    (original.length+1) at emitOriginal
  simp only [t3,List.cons_append,feedbackSetLive,feedbackSetOriginal] at emitOriginal
  let t4 := feedbackTapes withOriginal [] [] [] [] graph.reverse
  have emitGraph := feedbackRestore (.emitPurchased false) graph withOriginal t4 rfl rfl rfl rfl
  change FeedbackRun (feedbackCfg (some (.transfer (.emitPurchased false))) t4)
    (feedbackCfg none (Function.update (Function.update t4 0 ([feedbackMark (.decided false)]++graph++withOriginal)) 5 []))
    (graph.length+1) at emitGraph
  simp only [t4,List.cons_append,feedbackSetLive,feedbackSetPurchased] at emitGraph
  exact feedbackThen (feedbackThen (feedbackThen (feedbackThen (feedbackThen emitPending emitContext) copied) marked) emitOriginal) emitGraph

private def feedbackReturnMiss (original pending context graph : FeedbackWord) :
    FeedbackRun (feedbackCfg (some (.discard .missOriginal)) (feedbackTapes [] original.reverse [] pending.reverse context.reverse graph.reverse))
      (feedbackCfg none (feedbackTapes (feedbackMark (.decided true)::(graph++feedbackBoundary::pending)) [] [] [] [] []))
      (original.length+1+(context.length+1)+(pending.length+1)+(graph.length+1)) := by
  let t0 := feedbackTapes [] original.reverse [] pending.reverse context.reverse graph.reverse
  have discardOriginal := feedbackDiscardRun .missOriginal original.reverse t0 rfl
  change FeedbackRun (feedbackCfg (some (.discard .missOriginal)) t0)
    (feedbackCfg (some (.discard .missContext)) (Function.update t0 1 [])) (original.reverse.length+1) at discardOriginal
  simp only [t0,List.length_reverse,feedbackSetOriginal] at discardOriginal
  let t1 := feedbackTapes [] [] [] pending.reverse context.reverse graph.reverse
  have discardContext := feedbackDiscardRun .missContext context.reverse t1 rfl
  change FeedbackRun (feedbackCfg (some (.discard .missContext)) t1)
    (feedbackCfg (some (.transfer (.restorePending true))) (Function.update t1 4 [])) (context.reverse.length+1) at discardContext
  simp only [t1,List.length_reverse,feedbackSetContext] at discardContext
  let t2 := feedbackTapes [] [] [] pending.reverse [] graph.reverse
  have emitPending := feedbackRestore (.restorePending true) pending [] t2 rfl rfl rfl rfl
  change FeedbackRun (feedbackCfg (some (.transfer (.restorePending true))) t2)
    (feedbackCfg (some (.transfer (.emitPurchased true))) (Function.update (Function.update t2 0 ([feedbackBoundary]++pending++[])) 3 []))
    (pending.length+1) at emitPending
  simp only [t2,List.append_nil,List.singleton_append,feedbackSetLive,feedbackSetPending] at emitPending
  let t3 := feedbackTapes (feedbackBoundary::pending) [] [] [] [] graph.reverse
  have emitGraph := feedbackRestore (.emitPurchased true) graph (feedbackBoundary::pending) t3 rfl rfl rfl rfl
  change FeedbackRun (feedbackCfg (some (.transfer (.emitPurchased true))) t3)
    (feedbackCfg none (Function.update
      (Function.update t3 0 ([feedbackMark (.decided true)]++graph++feedbackBoundary::pending)) 5 [])) (graph.length+1) at emitGraph
  simp only [t3,List.cons_append,List.nil_append,feedbackSetLive,feedbackSetPurchased] at emitGraph
  exact feedbackThen (feedbackThen (feedbackThen discardOriginal discardContext) emitPending) emitGraph

private def feedbackReturnShort (sampling : Bool) (original demand pending context reply : FeedbackWord) :
    FeedbackRun (feedbackCfg (some (.discard (.shortReply sampling)))
      (feedbackTapes reply original.reverse demand.reverse pending.reverse context.reverse []))
      (feedbackCfg none (feedbackTapes (steinerForestOriginalReplayFeedbackShort sampling demand pending) [] [] [] [] []))
      (reply.length+1+(original.length+1)+(context.length+1)+(pending.length+1)+(demand.length+1)) := by
  let t0 := feedbackTapes reply original.reverse demand.reverse pending.reverse context.reverse []
  have discardReply := feedbackDiscardRun (.shortReply sampling) reply t0 rfl
  change FeedbackRun (feedbackCfg (some (.discard (.shortReply sampling))) t0)
    (feedbackCfg (some (.discard (.shortOriginal sampling))) (Function.update t0 0 [])) (reply.length+1) at discardReply
  simp only [t0,feedbackSetLive] at discardReply
  let t1 := feedbackTapes [] original.reverse demand.reverse pending.reverse context.reverse []
  have discardOriginal := feedbackDiscardRun (.shortOriginal sampling) original.reverse t1 rfl
  change FeedbackRun (feedbackCfg (some (.discard (.shortOriginal sampling))) t1)
    (feedbackCfg (some (.discard (.shortContext sampling))) (Function.update t1 1 [])) (original.reverse.length+1) at discardOriginal
  simp only [t1,List.length_reverse,feedbackSetOriginal] at discardOriginal
  let t2 := feedbackTapes [] [] demand.reverse pending.reverse context.reverse []
  have discardContext := feedbackDiscardRun (.shortContext sampling) context.reverse t2 rfl
  change FeedbackRun (feedbackCfg (some (.discard (.shortContext sampling))) t2)
    (feedbackCfg (some (.transfer (.shortPending sampling))) (Function.update t2 4 [])) (context.reverse.length+1) at discardContext
  simp only [t2,List.length_reverse,feedbackSetContext] at discardContext
  let t3 := feedbackTapes [] [] demand.reverse pending.reverse [] []
  have emitPending := feedbackRestore (.shortPending sampling) pending [] t3 rfl rfl rfl rfl
  change FeedbackRun (feedbackCfg (some (.transfer (.shortPending sampling))) t3)
    (feedbackCfg (some (.transfer (.shortDemand sampling))) (Function.update (Function.update t3 0 ([]++pending++[])) 3 []))
    (pending.length+1) at emitPending
  simp only [t3,List.nil_append,List.append_nil,feedbackSetLive,feedbackSetPending] at emitPending
  let t4 := feedbackTapes pending [] demand.reverse [] [] []
  have emitDemand := feedbackRestore (.shortDemand sampling) demand pending t4 rfl rfl rfl rfl
  change FeedbackRun (feedbackCfg (some (.transfer (.shortDemand sampling))) t4)
    (feedbackCfg none (Function.update
      (Function.update t4 0 ([feedbackMark (feedbackShort sampling)]++demand++pending)) 2 [])) (demand.length+1) at emitDemand
  simp only [t4,List.cons_append,List.nil_append,feedbackSetLive,feedbackSetDemand] at emitDemand
  exact feedbackThen (feedbackThen (feedbackThen (feedbackThen discardReply discardOriginal) discardContext) emitPending) emitDemand

/-- Scan each field with a clock linear in the complete returned frame. -/
noncomputable def steinerUnaryForestOriginalReplayFeedbackClock : Polynomial ℕ := Polynomial.C 4*Polynomial.X

private theorem feedbackInputLength {n : ℕ} (G : Arcs (Fin n)) (demand pending context reply : FeedbackWord) :
    (encodeSteinerForestOriginalReplayFeedbackFields G demand pending context reply).length =
      (steinerForestCanonicalRoundGraphWord G).length+demand.length+pending.length+context.length+reply.length+4 := by
  simp only [encodeSteinerForestOriginalReplayFeedbackFields,encodeSteinerForestOriginalReplayFeedback,feedbackReply,
    List.length_append,List.length_cons]
  omega

set_option maxHeartbeats 1000000 in
/-- Expose the current graph and produce the exact next frame, or return the later requests after a permanent miss. -/
noncomputable def steinerUnaryForestOriginalReplayFeedbackMachine_run_decided {n : ℕ} (G purchased : Arcs (Fin n))
    (permanent : Bool) (demand pending context : FeedbackWord)
    (demandSafe : feedbackBoundary ∉ demand) (pendingSafe : feedbackBoundary ∉ pending) (contextSafe : feedbackBoundary ∉ context) :
    let state := steinerForestEarlyPersistentStateWord (permanent,purchased)
    let input := encodeSteinerForestOriginalReplayFeedbackFields G demand pending context state
    let output := if permanent then steinerForestOriginalReplayFeedbackMiss purchased pending
      else steinerForestOriginalReplayFeedbackActive G purchased context pending
    TM2OutputsInTime FeedbackHost input (some output) (steinerUnaryForestOriginalReplayFeedbackClock.eval input.length) := by
  intro state input output
  let original := steinerForestCanonicalRoundGraphWord G
  let graph := steinerForestCanonicalRoundGraphWord purchased
  have shaped : state = feedbackMark (.decided permanent)::graph := rfl
  have inputSize : input.length = original.length+demand.length+pending.length+context.length+graph.length+5 := by
    change (encodeSteinerForestOriginalReplayFeedbackFields G demand pending context state).length = _
    rw [feedbackInputLength,shaped,List.length_cons]
    change original.length+demand.length+pending.length+context.length+(graph.length+1)+4 = _
    omega
  have read := feedbackReadFields original demand pending context state (feedbackGraphSafe G) demandSafe pendingSafe contextSafe
  rw [shaped] at read
  have inspect := feedbackInspectActive permanent graph original.reverse demand.reverse pending.reverse context.reverse
  have accept := feedbackAcceptGraph permanent graph original.reverse demand.reverse pending.reverse context.reverse
  rw [List.length_reverse] at accept
  have prepared := feedbackThen (feedbackThen read inspect) accept
  cases permanent
  · have run := feedbackThen prepared (feedbackResume original pending context graph)
    rw [feedbackSingleton,feedbackSingleton] at run
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change original.length+1+(demand.length+1)+(pending.length+1)+(context.length+1)+1+
      (demand.length+1+(graph.length+1))+(pending.length+1+(context.length+1)+(2*graph.length+2)+1+
        (original.length+1)+(graph.length+1)) ≤ steinerUnaryForestOriginalReplayFeedbackClock.eval input.length
    simp only [steinerUnaryForestOriginalReplayFeedbackClock,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega
  · have run := feedbackThen prepared (feedbackReturnMiss original pending context graph)
    rw [feedbackSingleton,feedbackSingleton] at run
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change original.length+1+(demand.length+1)+(pending.length+1)+(context.length+1)+1+
      (demand.length+1+(graph.length+1))+(original.length+1+(context.length+1)+(pending.length+1)+(graph.length+1)) ≤
        steinerUnaryForestOriginalReplayFeedbackClock.eval input.length
    simp only [steinerUnaryForestOriginalReplayFeedbackClock,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega

/-- Either actual shortage returns the original untreated request stream in full. -/
noncomputable def steinerUnaryForestOriginalReplayFeedbackMachine_run_short {n : ℕ} (G : Arcs (Fin n))
    (sampling : Bool) (demand pending context reply : FeedbackWord)
    (demandSafe : feedbackBoundary ∉ demand) (pendingSafe : feedbackBoundary ∉ pending) (contextSafe : feedbackBoundary ∉ context) :
    let input := encodeSteinerForestOriginalReplayFeedbackFields G demand pending context (feedbackMark (feedbackShort sampling)::reply)
    let output := steinerForestOriginalReplayFeedbackShort sampling demand pending
    TM2OutputsInTime FeedbackHost input (some output) (steinerUnaryForestOriginalReplayFeedbackClock.eval input.length) := by
  intro input output
  let original := steinerForestCanonicalRoundGraphWord G
  let state := feedbackMark (feedbackShort sampling)::reply
  have read := feedbackReadFields original demand pending context state (feedbackGraphSafe G) demandSafe pendingSafe contextSafe
  have inspect := feedbackInspectShort sampling reply original.reverse demand.reverse pending.reverse context.reverse
  have finish := feedbackReturnShort sampling original demand pending context reply
  have run := feedbackThen (feedbackThen read inspect) finish
  rw [feedbackSingleton,feedbackSingleton] at run
  have inputSize : input.length = original.length+demand.length+pending.length+context.length+reply.length+5 := by
    change (encodeSteinerForestOriginalReplayFeedbackFields G demand pending context state).length = _
    rw [feedbackInputLength]
    simp only [state,List.length_cons]
    change original.length+demand.length+pending.length+context.length+(reply.length+1)+4 = _
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change original.length+1+(demand.length+1)+(pending.length+1)+(context.length+1)+1+
      (reply.length+1+(original.length+1)+(context.length+1)+(pending.length+1)+(demand.length+1)) ≤
        steinerUnaryForestOriginalReplayFeedbackClock.eval input.length
  simp only [steinerUnaryForestOriginalReplayFeedbackClock,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Decode the budget prefix of the original tape using the original coordinate and graph indexes. -/
noncomputable abbrev steinerForestOriginalReplaySeed {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) (tape : List Bool) :=
  decodeCompleteSteinerSeed graph.toFinset h
    (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
    (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (tape.take (steinerBitBudget graph.toFinset h))

private theorem feedbackExactInput {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) (demand : Fin n × Fin n) (future : List (Fin n × Fin n)) :
    encodeSteinerForestOriginalReplayFeedback graph.toFinset (steinerForestOriginalReplayStepAnswer h graph past tape prior demand future) =
      encodeSteinerForestOriginalReplayFeedbackFields graph.toFinset (steinerForestOriginalRoundArrivalWord demand)
        (future.flatMap steinerForestOriginalRoundArrivalWord) (steinerForestOriginalScheduledRoundContext h graph (past++[demand]) tape)
        (steinerForestOriginalChronologicalStepReply h graph past tape prior demand) := rfl

/-- A complete decode of the actual step supplies the purchased graph and its matching continuation. -/
noncomputable def steinerUnaryForestOriginalReplayFeedbackMachine_run_decoded {n : ℕ} (h : ℕ)
    (graph past : List (Fin n × Fin n)) (tape : List Bool) (prior : Arcs (Fin n)) (demand : Fin n × Fin n)
    (future : List (Fin n × Fin n)) (enough : steinerBitBudget graph.toFinset h ≤ tape.length) {decoded}
    (read : steinerForestOriginalReplaySeed h graph tape = some decoded) :
    let input := encodeSteinerForestOriginalReplayFeedback graph.toFinset (steinerForestOriginalReplayStepAnswer h graph past tape prior demand future)
    let next := earlyPersistentRoundStep graph.toFinset h (past++[demand]) decoded.1.1 (false,prior)
    let pending := future.flatMap steinerForestOriginalRoundArrivalWord
    let context := steinerForestOriginalScheduledRoundContext h graph (past++[demand]) tape
    let output := if next.1 then steinerForestOriginalReplayFeedbackMiss next.2 pending
      else steinerForestOriginalReplayFeedbackActive graph.toFinset next.2 context pending
    TM2OutputsInTime FeedbackHost input (some output) (steinerUnaryForestOriginalReplayFeedbackClock.eval input.length) := by
  intro input next pending context output
  have reply : steinerForestOriginalChronologicalStepReply h graph past tape prior demand = steinerForestEarlyPersistentStateWord next := by
    dsimp only [steinerForestOriginalChronologicalStepReply]
    rw [ite_eq_right (Nat.not_lt.mpr enough)]
    change (match steinerForestOriginalReplaySeed h graph tape with
      | none => _
      | some seed => steinerForestEarlyPersistentStateWord (earlyPersistentRoundStep graph.toFinset h (past++[demand]) seed.1.1 (false,prior))) = _
    rw [read]
  have proof := steinerUnaryForestOriginalReplayFeedbackMachine_run_decided graph.toFinset next.2 next.1
    (steinerForestOriginalRoundArrivalWord demand) pending context
    (steinerForestOriginalRoundArrivalWord_safe demand) (steinerForestOriginalReplayStream_safe future)
    (steinerForestOriginalChronologicalContext_safe h graph (past++[demand]) tape)
  change TM2OutputsInTime FeedbackHost _ (some output) _
  unfold input
  rw [feedbackExactInput,reply]
  exact proof

private theorem feedbackShortHead {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) (demand : Fin n × Fin n) (sampling : Bool)
    (short : if sampling then tape.length < steinerBitBudget graph.toFinset h
      else steinerBitBudget graph.toFinset h ≤ tape.length ∧ steinerForestOriginalReplaySeed h graph tape = none) :
    (steinerForestOriginalChronologicalStepReply h graph past tape prior demand).head? = some (feedbackMark (feedbackShort sampling)) := by
  cases sampling
  · obtain ⟨enough,read⟩ := short
    dsimp only [steinerForestOriginalChronologicalStepReply]
    rw [ite_eq_right (Nat.not_lt.mpr enough)]
    change (match steinerForestOriginalReplaySeed h graph tape with
      | none => steinerForestOriginalCanonicalRoundAnswer h graph (past++[demand]) tape
      | some decoded => steinerForestEarlyPersistentStateWord (earlyPersistentRoundStep graph.toFinset h (past++[demand]) decoded.1.1 (false,prior))).head? = _
    rw [read]
    exact steinerForestOriginalCanonicalRoundAnswer_decodeShort h graph (past++[demand]) tape demand.1 enough read
  · dsimp only [steinerForestOriginalChronologicalStepReply]
    have tooShort : tape.length < steinerBitBudget graph.toFinset h := short
    rw [ite_eq_left tooShort]
    exact steinerForestOriginalCanonicalRoundAnswer_sampleShort h graph (past++[demand]) tape demand.1 tooShort

/-- Both actual shortage markers keep the unserved current request ahead of the unchanged pending stream. -/
noncomputable def steinerUnaryForestOriginalReplayFeedbackMachine_run_exhausted {n : ℕ} (h : ℕ)
    (graph past : List (Fin n × Fin n)) (tape : List Bool) (prior : Arcs (Fin n)) (demand : Fin n × Fin n)
    (future : List (Fin n × Fin n)) (sampling : Bool)
    (short : if sampling then tape.length < steinerBitBudget graph.toFinset h
      else steinerBitBudget graph.toFinset h ≤ tape.length ∧ steinerForestOriginalReplaySeed h graph tape = none) :
    let input := encodeSteinerForestOriginalReplayFeedback graph.toFinset (steinerForestOriginalReplayStepAnswer h graph past tape prior demand future)
    let output := steinerForestOriginalReplayFeedbackShort sampling (steinerForestOriginalRoundArrivalWord demand)
      (future.flatMap steinerForestOriginalRoundArrivalWord)
    TM2OutputsInTime FeedbackHost input (some output) (steinerUnaryForestOriginalReplayFeedbackClock.eval input.length) := by
  intro input output
  have head := feedbackShortHead h graph past tape prior demand sampling short
  change TM2OutputsInTime FeedbackHost input (some output) _
  unfold input
  rw [feedbackExactInput]
  cases reply : steinerForestOriginalChronologicalStepReply h graph past tape prior demand with
  | nil => simp [reply] at head
  | cons mark tail =>
    have kind : mark = feedbackMark (feedbackShort sampling) := by simpa only [reply,List.head?_cons,Option.some.injEq] using head
    rw [kind]
    exact steinerUnaryForestOriginalReplayFeedbackMachine_run_short graph.toFinset sampling
      (steinerForestOriginalRoundArrivalWord demand) (future.flatMap steinerForestOriginalRoundArrivalWord)
      (steinerForestOriginalScheduledRoundContext h graph (past++[demand]) tape) tail
      (steinerForestOriginalRoundArrivalWord_safe demand) (steinerForestOriginalReplayStream_safe future)
      (steinerForestOriginalChronologicalContext_safe h graph (past++[demand]) tape)

end OnlineReachabilityPreservers
