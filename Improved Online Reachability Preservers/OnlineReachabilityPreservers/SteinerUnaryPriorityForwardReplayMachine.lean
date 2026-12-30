import OnlineReachabilityPreservers.SteinerUnaryPriorityForwardStepMachine

/-! Process an ordered request stream with its purchased adjacency carried across requests. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PriorityReplayArc (n : ℕ) := Fin n × Fin n
private abbrev PriorityReplaySymbol := SteinerGraphSeedStartSymbol
private abbrev PriorityReplayWord := List PriorityReplaySymbol
private abbrev PriorityReplayChild := steinerUnaryPriorityForwardStepMachine
private def priorityReplayDivider : PriorityReplaySymbol := steinerGraphSeedEarlyDivider
private def priorityReplayTally : PriorityReplaySymbol := steinerGraphSeedWordSymbol (some true)
private def priorityReplayEnd : PriorityReplaySymbol := steinerGraphSeedWordSymbol none

private instance : DecidableEq PriorityReplaySymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype PriorityReplaySymbol := PriorityReplayChild.Γk₀Fin
private instance : Fintype PriorityReplayChild.Λ := PriorityReplayChild.ΛFin
private instance : Fintype PriorityReplayChild.σ := PriorityReplayChild.σFin

private inductive PriorityReplayClear where
  | bare | ranks | reach | target | path
  deriving DecidableEq
private instance : Fintype PriorityReplayClear where
  elems := {.bare,.ranks,.reach,.target,.path}
  complete stage := by cases stage <;> decide

private inductive PriorityReplayLabel where
  | next
  | endpoint (second : Bool)
  | step (state : PriorityReplayChild.Λ)
  | clear (stage : PriorityReplayClear)
  deriving Fintype

private abbrev PriorityReplayRegister := Option PriorityReplaySymbol × PriorityReplayChild.σ
private abbrev PriorityReplayCode := StackMachineTag.Program (Fin 95) PriorityReplaySymbol PriorityReplayLabel PriorityReplayRegister
private def priorityReplayInitial : PriorityReplayRegister := (none,PriorityReplayChild.initialState)
private def priorityReplayRecord (seen : Option PriorityReplaySymbol) : PriorityReplayRegister := (seen,PriorityReplayChild.initialState)
private def priorityReplayGoto (label : PriorityReplayLabel) : PriorityReplayCode :=
  load (fun _ => priorityReplayInitial) (goto fun _ => label)

private def priorityReplayPort : PriorityReplayClear → Fin 95
  | .bare => 14
  | .ranks => 15
  | .reach => 16
  | .target => 29
  | .path => 35
private def priorityReplayAfter : PriorityReplayClear → PriorityReplayLabel
  | .bare => .clear .ranks
  | .ranks => .clear .reach
  | .reach => .clear .target
  | .target => .clear .path
  | .path => .next

private def priorityReplayEndpoint (second : Bool) : StackPrefixMove (Fin 95) PriorityReplaySymbol PriorityReplayLabel PriorityReplayRegister where
  source := 94
  destination := if second then 29 else 11
  apart := by cases second <;> decide
  delimiter := some priorityReplayEnd
  insert := []
  again := .endpoint second
  after := some (if second then .step PriorityReplayChild.main else .endpoint true)
  initial := priorityReplayInitial
  record := priorityReplayRecord
  read := Prod.fst
  read_record _ := rfl

private def priorityReplaySlots : Fin 94 ↪ Fin 95 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 95 → ℕ) eq)

private def priorityReplayTag : StackMachineTag PriorityReplaySymbol PriorityReplaySymbol
    PriorityReplayChild.Λ PriorityReplayLabel PriorityReplayChild.σ PriorityReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,s)
  readRegister := Prod.snd
  writeLabel := .step
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def priorityReplayProgram : PriorityReplayLabel → PriorityReplayCode
  | .next => pop 94 (fun _ seen => priorityReplayRecord seen) <|
      branch (fun r => decide (r.1=some priorityReplayDivider))
        (push 94 (fun _ => priorityReplayDivider) (load (fun _ => priorityReplayInitial) halt))
        (push 94 (fun r => r.1.getD default) (push 11 (fun _ => priorityReplayEnd)
          (push 29 (fun _ => priorityReplayEnd) (priorityReplayGoto (.endpoint false)))))
  | .endpoint second => (priorityReplayEndpoint second).code
  | .step state => StackIndexEmbedding.statement priorityReplaySlots <|
      priorityReplayTag.returningStatement (.clear .bare) (PriorityReplayChild.m state)
  | .clear stage => pop (priorityReplayPort stage) (fun _ seen => priorityReplayRecord seen) <|
      branch (fun r => r.1.isSome) (priorityReplayGoto (.clear stage)) (priorityReplayGoto (priorityReplayAfter stage))

/-- Keep the saved graph and purchased adjacency throughout the request stream. -/
abbrev steinerUnaryPriorityForwardReplayMachine : FinTM2 where
  K := Fin 95
  k₀ := 94
  k₁ := 8
  Γ _ := PriorityReplaySymbol
  Λ := PriorityReplayLabel
  σ := PriorityReplayRegister
  m := priorityReplayProgram
  main := .next
  initialState := priorityReplayInitial

private abbrev PriorityReplayHost := steinerUnaryPriorityForwardReplayMachine
private abbrev PriorityReplayTapes := Fin 95 → PriorityReplayWord
private structure PriorityReplayFields where
  old : PriorityReplayWord := []
  source : PriorityReplayWord := []
  bare : PriorityReplayWord := []
  ranks : PriorityReplayWord := []
  reach : PriorityReplayWord := []
  target : PriorityReplayWord := []
  path : PriorityReplayWord := []
  raw : PriorityReplayWord := []
  queue : PriorityReplayWord := []

private def priorityReplayTapes (f : PriorityReplayFields) : PriorityReplayTapes := fun p =>
  if p=8 then f.old else if p=11 then f.source else if p=14 then f.bare else if p=15 then f.ranks
  else if p=16 then f.reach else if p=29 then f.target else if p=35 then f.path else if p=36 then f.raw
  else if p=94 then f.queue else []
private def priorityReplayCfg (label : Option PriorityReplayLabel) (f : PriorityReplayFields) : PriorityReplayHost.Cfg :=
  ⟨label,priorityReplayInitial,priorityReplayTapes f⟩
private abbrev PriorityReplayRun (first last : PriorityReplayHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime PriorityReplayHost.step first (some last) ticks

/-- Frame the ordered demands and leave all following data opaque. -/
def encodeSteinerUnaryPriorityForwardRequests {n : ℕ} (requests : List (PriorityReplayArc n)) (suffix : PriorityReplayWord) :
    PriorityReplayWord :=
  encodeSteinerUnaryCutRowStream requests++priorityReplayDivider::suffix

/-- Start replay on a raw graph, a saved adjacency, and a framed request stream. -/
def steinerUnaryPriorityForwardReplayStart (raw old queue : PriorityReplayWord) : PriorityReplayHost.Cfg :=
  priorityReplayCfg (some .next) {old,raw,queue}

/-- Return the final purchased adjacency and retain the original graph and following data. -/
def steinerUnaryPriorityForwardReplayHalted (raw updated following : PriorityReplayWord) : PriorityReplayHost.Cfg :=
  priorityReplayCfg none {old := updated,raw,queue := following}

/-- Replay the exact list update in request order. -/
noncomputable def steinerUnaryPriorityForwardReplay {n : ℕ} (graph old requests : List (PriorityReplayArc n)) :
    List (PriorityReplayArc n) :=
  requests.foldl (fun seen d => steinerUnaryPriorityForwardUpdated graph seen d.1 d.2) old

/-- Starting with a set of purchased arcs, every replay result represents the corresponding prefix of Algorithm 1. -/
theorem steinerUnaryPriorityForwardReplay_spec {n : ℕ} (graph old requests : List (PriorityReplayArc n)) (unique : old.Nodup) :
    (steinerUnaryPriorityForwardReplay graph old requests).Nodup ∧
      (steinerUnaryPriorityForwardReplay graph old requests).toFinset=requests.foldl (forwardStep graph.toFinset) old.toFinset := by
  induction requests generalizing old with
  | nil => exact ⟨unique,rfl⟩
  | cons request rest ih =>
    have step := steinerUnaryPriorityForwardUpdated_spec graph old request.1 request.2 unique
    have following := ih _ step.1
    change (steinerUnaryPriorityForwardReplay graph (steinerUnaryPriorityForwardUpdated graph old request.1 request.2) rest).Nodup ∧
      (steinerUnaryPriorityForwardReplay graph (steinerUnaryPriorityForwardUpdated graph old request.1 request.2) rest).toFinset=
        rest.foldl (forwardStep graph.toFinset) (forwardStep graph.toFinset old.toFinset request)
    rw [←step.2]
    exact following

private def priorityReplayOne {first last : PriorityReplayHost.Cfg} (step : PriorityReplayHost.step first=some last) :
    PriorityReplayRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def priorityReplayThen {first middle last : PriorityReplayHost.Cfg} {x y : ℕ}
    (before : PriorityReplayRun first middle x) (after : PriorityReplayRun middle last y) :
    PriorityReplayRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem priorityReplaySetSource (f : PriorityReplayFields) (word : PriorityReplayWord) :
    Function.update (priorityReplayTapes f) 11 word=priorityReplayTapes {f with source := word} := by
  funext p
  by_cases same : p=11
  · subst p
    rfl
  · simp [priorityReplayTapes,same]

private theorem priorityReplaySetTarget (f : PriorityReplayFields) (word : PriorityReplayWord) :
    Function.update (priorityReplayTapes f) 29 word=priorityReplayTapes {f with target := word} := by
  funext p
  by_cases same : p=29
  · subst p
    rfl
  · simp [priorityReplayTapes,same]

private theorem priorityReplaySetQueue (f : PriorityReplayFields) (word : PriorityReplayWord) :
    Function.update (priorityReplayTapes f) 94 word=priorityReplayTapes {f with queue := word} := by
  funext p
  by_cases same : p=94
  · subst p
    rfl
  · simp [priorityReplayTapes,same]

private def priorityReplayKey (rank : ℕ) : PriorityReplayWord := List.replicate rank priorityReplayTally++[priorityReplayEnd]

private theorem priorityReplayRows_cons {n : ℕ} (d : PriorityReplayArc n) (rest : List (PriorityReplayArc n)) :
    encodeSteinerUnaryCutRowStream (d::rest)=
      priorityReplayKey d.1.val++priorityReplayKey d.2.val++encodeSteinerUnaryCutRowStream rest := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
    List.map_append,List.map_replicate,List.map_cons,priorityReplayKey,priorityReplayEnd,List.append_assoc]
  rfl

private def priorityReplayBegin (f : PriorityReplayFields) (token : PriorityReplaySymbol) (rest : PriorityReplayWord)
    (nonBoundary : token≠priorityReplayDivider) :
    PriorityReplayRun (priorityReplayCfg (some .next) {f with queue := token::rest})
      (priorityReplayCfg (some (.endpoint false))
        {f with source := priorityReplayEnd::f.source,target := priorityReplayEnd::f.target,queue := token::rest}) 1 := by
  apply priorityReplayOne
  change some (TM2.stepAux (priorityReplayProgram .next) priorityReplayInitial (priorityReplayTapes {f with queue := token::rest}))=_
  simp only [priorityReplayProgram,TM2.stepAux,priorityReplayTapes,show (94 : Fin 95)≠8 by decide,
    show (94 : Fin 95)≠11 by decide,show (94 : Fin 95)≠14 by decide,show (94 : Fin 95)≠15 by decide,
    show (94 : Fin 95)≠16 by decide,show (94 : Fin 95)≠29 by decide,show (94 : Fin 95)≠35 by decide,
    show (94 : Fin 95)≠36 by decide,ite_false,ite_true,List.head?_cons,List.tail_cons,priorityReplayRecord,
    Option.some.injEq,show decide (token=priorityReplayDivider)=false by simp [nonBoundary],Bool.cond_false,
    Function.update_self,Option.getD_some,priorityReplayGoto]
  change some (⟨some (.endpoint false),priorityReplayInitial,Function.update (Function.update (Function.update
    (Function.update (priorityReplayTapes {f with queue := token::rest}) 94 rest) 94 (token::rest)) 11
      (priorityReplayEnd::f.source)) 29 (priorityReplayEnd::f.target)⟩ : PriorityReplayHost.Cfg)=_
  rw [priorityReplaySetQueue,priorityReplaySetQueue,priorityReplaySetSource,priorityReplaySetTarget]
  rfl

private def priorityReplayStop (raw old suffix : PriorityReplayWord) :
    PriorityReplayRun (steinerUnaryPriorityForwardReplayStart raw old (priorityReplayDivider::suffix))
      (steinerUnaryPriorityForwardReplayHalted raw old (priorityReplayDivider::suffix)) 1 := by
  apply priorityReplayOne
  change some (⟨none,priorityReplayInitial,Function.update (Function.update
    (priorityReplayTapes {raw,old,queue := priorityReplayDivider::suffix}) 94 suffix) 94
    (priorityReplayDivider::suffix)⟩ : PriorityReplayHost.Cfg)=_
  rw [priorityReplaySetQueue,priorityReplaySetQueue]
  rfl

private def priorityReplayKeys {n : ℕ} (d : PriorityReplayArc n) (rest : List (PriorityReplayArc n))
    (raw old suffix : PriorityReplayWord) :
    let pending := encodeSteinerUnaryPriorityForwardRequests rest suffix
    let s := priorityReplayKey d.1.val
    let t := priorityReplayKey d.2.val
    PriorityReplayRun (steinerUnaryPriorityForwardReplayStart raw old (encodeSteinerUnaryPriorityForwardRequests (d::rest) suffix))
      (priorityReplayCfg (some (.step PriorityReplayChild.main)) {old,source := s,target := t,raw,queue := pending})
      (s.length+t.length+1) := by
  intro pending s t
  let start : PriorityReplayFields := {raw,old,queue := s++t++pending}
  let marked := {start with source := [priorityReplayEnd],target := [priorityReplayEnd]}
  let gotSource := {marked with source := s,queue := t++pending}
  have gate : PriorityReplayRun (priorityReplayCfg (some .next) start)
      (priorityReplayCfg (some (.endpoint false)) marked) 1 := by
    cases rank : d.1.val with
    | zero =>
      simpa only [start,marked,s,priorityReplayKey,rank,List.replicate_zero,List.nil_append,List.cons_append,
        List.append_assoc] using priorityReplayBegin {raw,old} priorityReplayEnd (t++pending) (by decide)
    | succ r =>
      simpa only [start,marked,s,priorityReplayKey,rank,List.replicate_succ,List.cons_append,List.append_assoc]
        using priorityReplayBegin {raw,old} priorityReplayTally ((List.replicate r priorityReplayTally++[priorityReplayEnd])++t++pending) (by decide)
  have source := (priorityReplayEndpoint false).runUnary (host := priorityReplayProgram) rfl priorityReplayTally d.1.val
    (priorityReplayEnd::(t++pending)) (priorityReplayTapes marked) (by
      change marked.queue=List.replicate d.1.val priorityReplayTally++priorityReplayEnd::(t++pending)
      simp [marked,start,s,priorityReplayKey,List.append_assoc]) rfl rfl
  change PriorityReplayRun (priorityReplayCfg (some (.endpoint false)) marked)
    ⟨some (.endpoint true),priorityReplayInitial,Function.update (Function.update (priorityReplayTapes marked) 11
      ([]++(List.replicate d.1.val priorityReplayTally).reverse++[priorityReplayEnd])) 94 (t++pending)⟩ (d.1.val+1) at source
  simp only [List.nil_append,List.reverse_replicate,priorityReplaySetSource,priorityReplaySetQueue] at source
  have target := (priorityReplayEndpoint true).runUnary (host := priorityReplayProgram) rfl priorityReplayTally d.2.val
    (priorityReplayEnd::pending) (priorityReplayTapes gotSource) (by
      change gotSource.queue=List.replicate d.2.val priorityReplayTally++priorityReplayEnd::pending
      simp [gotSource,t,priorityReplayKey,List.append_assoc]) rfl rfl
  change PriorityReplayRun (priorityReplayCfg (some (.endpoint true)) gotSource)
    ⟨some (.step PriorityReplayChild.main),priorityReplayInitial,Function.update (Function.update (priorityReplayTapes gotSource) 29
      ([]++(List.replicate d.2.val priorityReplayTally).reverse++[priorityReplayEnd])) 94 pending⟩ (d.2.val+1) at target
  simp only [List.nil_append,List.reverse_replicate,priorityReplaySetTarget,priorityReplaySetQueue] at target
  have all := priorityReplayThen (priorityReplayThen gate source) target
  rw [encodeSteinerUnaryPriorityForwardRequests,priorityReplayRows_cons,List.append_assoc]
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [s,t,priorityReplayKey,List.length_append,List.length_replicate,List.length_singleton]
  omega

private theorem priorityReplayChildTapes (f : PriorityReplayFields) (t : Fin 94 → PriorityReplayWord)
    (atSlots : ∀ i, t i=priorityReplayTapes f (priorityReplaySlots i)) :
    StackIndexEmbedding.tapesAt priorityReplaySlots (fun i => (t i).map id)
      (priorityReplayTapes {queue := f.queue})=priorityReplayTapes f := by
  funext p
  by_cases low : p.val<94
  · let i : Fin 94 := ⟨p.val,low⟩
    have same : priorityReplaySlots i=p := Fin.ext rfl
    rw [←same,StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 94) : priorityReplaySlots i≠p := by
      intro same
      apply low
      rw [←same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [priorityReplayTapes,show p≠8 from (outside 8).symm,show p≠11 from (outside 11).symm,
      show p≠14 from (outside 14).symm,show p≠15 from (outside 15).symm,show p≠16 from (outside 16).symm,
      show p≠29 from (outside 29).symm,show p≠35 from (outside 35).symm,show p≠36 from (outside 36).symm,ite_false]

private noncomputable def priorityReplayStep {n : ℕ} (graph old : List (PriorityReplayArc n)) (d : PriorityReplayArc n)
    (queue : PriorityReplayWord) :
    let H := encodeSteinerUnaryCutRowStream old
    let bare := encodeSteinerUnaryCutRowStream graph
    let raw := steinerUnarySccConnectorGraphWord graph
    let s := priorityReplayKey d.1.val
    let t := priorityReplayKey d.2.val
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let reach := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries d.2)
    let answer := encodeSteinerUnaryPriorityPathAnswer [] (forwardPath graph.toFinset old.toFinset d.1 d.2)
    let updated := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityForwardUpdated graph old d.1 d.2)
    PriorityReplayRun (priorityReplayCfg (some (.step PriorityReplayChild.main)) {old := H,source := s,target := t,raw,queue})
      (priorityReplayCfg (some (.clear .bare)) {old := updated,bare,ranks,reach,target := t,path := answer,raw,queue})
      (steinerUnaryPriorityForwardStepClock.eval (raw.length+H.length+s.length+t.length)) := by
  intro H bare raw s t ranks reach answer updated
  let first := steinerUnaryPriorityForwardStepStart raw H s t
  let last := steinerUnaryPriorityForwardStepHalted raw updated bare ranks reach t answer
  let extra := priorityReplayTapes {queue}
  let reset := PriorityReplayLabel.clear .bare
  let mount := StackIndexEmbedding.mountedReturn priorityReplaySlots priorityReplayTag reset extra
  have child := StackIndexEmbedding.mountedReturn_run priorityReplaySlots priorityReplayTag reset extra
    (base := PriorityReplayChild.m) (host := priorityReplayProgram) (fun _ => rfl)
    (steinerUnaryPriorityForwardStepMachine_run graph old d.1 d.2)
  have entered : mount first = priorityReplayCfg (some (.step PriorityReplayChild.main)) {old := H,source := s,target := t,raw,queue} := by
    apply congrArg (fun tapes : PriorityReplayTapes =>
      (⟨some (.step PriorityReplayChild.main),priorityReplayInitial,tapes⟩ : PriorityReplayHost.Cfg))
    apply priorityReplayChildTapes {old := H,source := s,target := t,raw,queue} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = priorityReplayCfg (some reset) {old := updated,bare,ranks,reach,target := t,path := answer,raw,queue} := by
    apply congrArg (fun tapes : PriorityReplayTapes => (⟨some reset,priorityReplayInitial,tapes⟩ : PriorityReplayHost.Cfg))
    apply priorityReplayChildTapes {old := updated,bare,ranks,reach,target := t,path := answer,raw,queue} last.stk
    intro i
    fin_cases i <;> rfl
  change PriorityReplayRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private def priorityReplayClearField (stage : PriorityReplayClear) (f : PriorityReplayFields) (word : PriorityReplayWord) :
    PriorityReplayFields :=
  match stage with
  | .bare => {f with bare := word}
  | .ranks => {f with ranks := word}
  | .reach => {f with reach := word}
  | .target => {f with target := word}
  | .path => {f with path := word}

private theorem priorityReplayClearTapes (stage : PriorityReplayClear) (f : PriorityReplayFields) (word : PriorityReplayWord) :
    Function.update (priorityReplayTapes f) (priorityReplayPort stage) word=
      priorityReplayTapes (priorityReplayClearField stage f word) := by
  funext p
  by_cases same : p=priorityReplayPort stage
  · subst p
    cases stage <;> rfl
  · rw [Function.update_of_ne same]
    cases stage <;> dsimp only [priorityReplayPort] at same <;> simp [priorityReplayClearField,priorityReplayTapes,same]

private theorem priorityReplayClearOverwrite (stage : PriorityReplayClear) (f : PriorityReplayFields)
    (old next : PriorityReplayWord) :
    priorityReplayClearField stage (priorityReplayClearField stage f old) next=priorityReplayClearField stage f next := by
  cases stage <;> rfl

private theorem priorityReplayClearRead (stage : PriorityReplayClear) (f : PriorityReplayFields) (word : PriorityReplayWord) :
    priorityReplayTapes (priorityReplayClearField stage f word) (priorityReplayPort stage)=word := by
  cases stage <;> rfl

private def priorityReplayClearRun (stage : PriorityReplayClear) (f : PriorityReplayFields) (word : PriorityReplayWord) :
    PriorityReplayRun (priorityReplayCfg (some (.clear stage)) (priorityReplayClearField stage f word))
      (priorityReplayCfg (some (priorityReplayAfter stage)) (priorityReplayClearField stage f [])) (word.length+1) := by
  induction word with
  | nil =>
    apply priorityReplayOne
    change some (TM2.stepAux (priorityReplayProgram (.clear stage)) priorityReplayInitial
      (priorityReplayTapes (priorityReplayClearField stage f [])))=_
    simp only [priorityReplayProgram,TM2.stepAux,priorityReplayClearRead,List.head?_nil,List.tail_nil,
      priorityReplayRecord,Option.isSome_none,Bool.cond_false,priorityReplayClearTapes,priorityReplayClearOverwrite,priorityReplayGoto]
    rfl
  | cons token rest ih =>
    have one : PriorityReplayRun (priorityReplayCfg (some (.clear stage)) (priorityReplayClearField stage f (token::rest)))
        (priorityReplayCfg (some (.clear stage)) (priorityReplayClearField stage f rest)) 1 := by
      apply priorityReplayOne
      change some (TM2.stepAux (priorityReplayProgram (.clear stage)) priorityReplayInitial
        (priorityReplayTapes (priorityReplayClearField stage f (token::rest))))=_
      simp only [priorityReplayProgram,TM2.stepAux,priorityReplayClearRead,List.head?_cons,List.tail_cons,
        priorityReplayRecord,Option.isSome_some,Bool.cond_true,priorityReplayClearTapes,priorityReplayClearOverwrite,priorityReplayGoto]
      rfl
    simpa only [List.length_cons,Nat.add_comm 1] using priorityReplayThen one ih

private def priorityReplayReset (old raw bare ranks reach target path queue : PriorityReplayWord) :
    PriorityReplayRun (priorityReplayCfg (some (.clear .bare)) {old,bare,ranks,reach,target,path,raw,queue})
      (steinerUnaryPriorityForwardReplayStart raw old queue) (bare.length+ranks.length+reach.length+target.length+path.length+5) := by
  have a := priorityReplayClearRun .bare {old,ranks,reach,target,path,raw,queue} bare
  have b := priorityReplayClearRun .ranks {old,reach,target,path,raw,queue} ranks
  have c := priorityReplayClearRun .reach {old,target,path,raw,queue} reach
  have d := priorityReplayClearRun .target {old,path,raw,queue} target
  have e := priorityReplayClearRun .path {old,raw,queue} path
  have all := priorityReplayThen (priorityReplayThen (priorityReplayThen (priorityReplayThen a b) c) d) e
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem priorityReplayKeyLen {n : ℕ} (v : Fin n) : (priorityReplayKey v.val).length≤n := by
  have valid := v.isLt
  simp only [priorityReplayKey,List.length_append,List.length_replicate,List.length_singleton]
  omega

private theorem priorityReplayRawLen {n : ℕ} (graph : List (PriorityReplayArc n)) :
    (steinerUnarySccConnectorGraphWord graph).length = n+1+(encodeSteinerUnaryCutRowStream graph).length := by
  simp only [steinerUnarySccConnectorGraphWord,encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,
    encodeSteinerUnaryArcEnumerationInput,encodeSteinerUnaryCutRowStream,List.length_map,List.length_append,List.length_replicate,
    List.length_cons]
  omega

private theorem priorityReplayRankLen (n : ℕ) :
    (encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)).length≤n^2 := by
  have ranks : (List.finRange n).map Fin.val=List.range n := by
    apply List.ext_getElem
    · simp
    · intro index inside _
      simp [List.getElem_range]
  rw [ranks]
  exact encodeSteinerUnaryVertexRanks_range_length_le n

private theorem priorityReplayAnswerLen {n : ℕ} (graph old : List (PriorityReplayArc n)) (d : PriorityReplayArc n) :
    (encodeSteinerUnaryPriorityPathAnswer [] (forwardPath graph.toFinset old.toFinset d.1 d.2)).length≤2*n^2+1 := by
  have width := steinerUnaryPriorityForwardPath_length_le graph old d.1 d.2
  generalize forwardPath graph.toFinset old.toFinset d.1 d.2 = found at width ⊢
  cases found with
  | none => exact Nat.zero_le _
  | some path =>
    simp only [encodeSteinerUnaryPriorityPathAnswer,List.reverse_nil,List.nil_append,Option.getD_some,List.length_cons] at *
    omega

private theorem priorityReplayRequestsLen {n : ℕ} (requests : List (PriorityReplayArc n)) :
    requests.length≤(encodeSteinerUnaryCutRowStream requests).length := by
  induction requests with
  | nil => exact Nat.zero_le _
  | cons request rest ih =>
    rw [List.length_cons,priorityReplayRows_cons]
    simp only [List.length_append,priorityReplayKey,List.length_replicate,List.length_singleton]
    omega

private theorem priorityReplayClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y below
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left below _)

private def priorityReplayOverhead (n bytes : ℕ) : ℕ := bytes+3*n^2+4*n+7

private noncomputable def priorityReplayLoop {n : ℕ} (graph requests old : List (PriorityReplayArc n))
    (suffix : PriorityReplayWord) (capacity : ℕ)
    (room : (steinerUnarySccConnectorGraphWord graph).length+(encodeSteinerUnaryCutRowStream old).length+
      2*n^2*requests.length+2*n≤capacity) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let H := encodeSteinerUnaryCutRowStream old
    let queue := encodeSteinerUnaryPriorityForwardRequests requests suffix
    let answer := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityForwardReplay graph old requests)
    PriorityReplayRun (steinerUnaryPriorityForwardReplayStart raw H queue)
      (steinerUnaryPriorityForwardReplayHalted raw answer (priorityReplayDivider::suffix))
      (requests.length*(steinerUnaryPriorityForwardStepClock.eval capacity+priorityReplayOverhead n raw.length)+1) := by
  induction requests generalizing old with
  | nil =>
    intro raw H queue answer
    simpa only [queue,answer,steinerUnaryPriorityForwardReplay,List.foldl_nil,encodeSteinerUnaryPriorityForwardRequests,
      show encodeSteinerUnaryCutRowStream ([] : List (PriorityReplayArc n))=[] from rfl,List.nil_append,List.length_nil,Nat.zero_mul,
      Nat.zero_add] using priorityReplayStop raw H suffix
  | cons d rest ih =>
    intro raw H queue answer
    let s := priorityReplayKey d.1.val
    let t := priorityReplayKey d.2.val
    let pending := encodeSteinerUnaryPriorityForwardRequests rest suffix
    let next := steinerUnaryPriorityForwardUpdated graph old d.1 d.2
    let updated := encodeSteinerUnaryCutRowStream next
    let bare := encodeSteinerUnaryCutRowStream graph
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let reach := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries d.2)
    let path := encodeSteinerUnaryPriorityPathAnswer [] (forwardPath graph.toFinset old.toFinset d.1 d.2)
    have keys := priorityReplayKeys d rest raw H suffix
    have purchase := priorityReplayStep graph old d pending
    have reset := priorityReplayReset updated raw bare ranks reach t path pending
    have step := priorityReplayThen (priorityReplayThen keys purchase) reset
    have grows : updated.length≤H.length+2*n^2 := steinerUnaryPriorityForwardUpdated_length_le graph old d.1 d.2
    have used : raw.length+H.length+2*n^2*rest.length+2*n^2+2*n≤capacity := by
      simpa only [List.length_cons,Nat.mul_succ,Nat.add_assoc] using room
    have nextFits : raw.length+updated.length+2*n^2*rest.length+2*n≤capacity := by omega
    have more := ih next nextFits
    have all := priorityReplayThen step more
    have sFits : s.length≤n := priorityReplayKeyLen d.1
    have tFits : t.length≤n := priorityReplayKeyLen d.2
    have thisFits : raw.length+H.length+s.length+t.length≤capacity := by omega
    have upper : steinerUnaryPriorityForwardStepClock.eval (raw.length+H.length+s.length+t.length) ≤
        steinerUnaryPriorityForwardStepClock.eval capacity := priorityReplayClockMono _ thisFits
    have bareFits : bare.length≤raw.length := by
      have width : raw.length=n+1+bare.length := priorityReplayRawLen graph
      omega
    have rankFits : ranks.length≤n^2 := priorityReplayRankLen n
    have reachSize : reach.length=n := by simp [reach,steinerUnaryGraphReachBatchAnswer,steinerUnaryPriorityReachQueries]
    have pathFits : path.length≤2*n^2+1 := priorityReplayAnswerLen graph old d
    have passCost : s.length+t.length+1+steinerUnaryPriorityForwardStepClock.eval (raw.length+H.length+s.length+t.length)+
        (bare.length+ranks.length+reach.length+t.length+path.length+5) ≤
        steinerUnaryPriorityForwardStepClock.eval capacity+priorityReplayOverhead n raw.length := by
      unfold priorityReplayOverhead
      omega
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    change s.length+t.length+1+steinerUnaryPriorityForwardStepClock.eval (raw.length+H.length+s.length+t.length)+
      (bare.length+ranks.length+reach.length+t.length+path.length+5)+
      (rest.length*(steinerUnaryPriorityForwardStepClock.eval capacity+priorityReplayOverhead n raw.length)+1)≤_
    rw [List.length_cons,Nat.succ_mul]
    omega

/-- Bound every native priority update and the complete chronological request stream. -/
noncomputable def steinerUnaryPriorityForwardReplayClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  X*(steinerUnaryPriorityForwardStepClock.comp (Polynomial.C 2*X^3+Polynomial.C 3*X)+
    Polynomial.C 3*X^2+Polynomial.C 5*X+Polynomial.C 7)+Polynomial.C 1

/-- Compute the same purchased adjacency as the fold of Algorithm 1 on every supplied prefix. -/
noncomputable def steinerUnaryPriorityForwardReplayMachine_run {n : ℕ} (graph old requests : List (PriorityReplayArc n))
    (suffix : PriorityReplayWord) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let H := encodeSteinerUnaryCutRowStream old
    let queue := encodeSteinerUnaryPriorityForwardRequests requests suffix
    let answer := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityForwardReplay graph old requests)
    let size := raw.length+H.length+(encodeSteinerUnaryCutRowStream requests).length
    PriorityReplayRun (steinerUnaryPriorityForwardReplayStart raw H queue)
      (steinerUnaryPriorityForwardReplayHalted raw answer (priorityReplayDivider::suffix))
      (steinerUnaryPriorityForwardReplayClock.eval size) := by
  intro raw H queue answer size
  have rawFits : raw.length≤size := by dsimp only [size]; omega
  have nFit : n≤size := by
    have shape := priorityReplayRawLen graph
    change raw.length=n+1+(encodeSteinerUnaryCutRowStream graph).length at shape
    omega
  have requestFit : requests.length≤size := by
    have count := priorityReplayRequestsLen requests
    dsimp only [size]
    omega
  let capacity := 2*size^3+3*size
  have growth : 2*n^2*requests.length≤2*size^3 := by
    have fits := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left nFit 2)) requestFit
    exact fits.trans_eq (by ring)
  have room : raw.length+H.length+2*n^2*requests.length+2*n≤capacity := by
    dsimp only [capacity,size] at *
    omega
  have loop := priorityReplayLoop graph requests old suffix capacity room
  have quad := Nat.pow_le_pow_left nFit 2
  have overhead : priorityReplayOverhead n raw.length≤3*size^2+5*size+7 := by
    unfold priorityReplayOverhead
    omega
  have cost := Nat.mul_le_mul requestFit (Nat.add_le_add_left overhead (steinerUnaryPriorityForwardStepClock.eval capacity))
  refine ⟨loop.toEvalsTo,loop.steps_le_m.trans ?_⟩
  change requests.length*(steinerUnaryPriorityForwardStepClock.eval capacity+priorityReplayOverhead n raw.length)+1≤_
  simpa only [steinerUnaryPriorityForwardReplayClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_comp,Polynomial.eval_C,Polynomial.eval_X,capacity,Nat.add_assoc] using Nat.add_le_add_right cost 1

end OnlineReachabilityPreservers
