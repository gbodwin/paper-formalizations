import OnlineReachabilityPreservers.SteinerUnaryLateHubCoverageMachine

/-! Compute the purchases for the admitted hub requests before checking the next requests. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HubPriorArc (n : ℕ) := Fin n × Fin n
private abbrev HubPriorSymbol := SteinerGraphSeedStartSymbol
private abbrev HubPriorWord := List HubPriorSymbol
private abbrev HubPriorPurchase := steinerUnaryLateHubPurchaseMachine
private abbrev HubPriorCoverage := steinerUnaryLateHubCoverageMachine
private abbrev HubPriorPorts := Fin (353+43)

private instance : Fintype HubPriorSymbol := HubPriorPurchase.Γk₀Fin
private instance : Fintype HubPriorPurchase.Λ := HubPriorPurchase.ΛFin
private instance : Fintype HubPriorPurchase.σ := HubPriorPurchase.σFin
private instance : Fintype HubPriorCoverage.Λ := HubPriorCoverage.ΛFin
private instance : Fintype HubPriorCoverage.σ := HubPriorCoverage.σFin

private inductive HubPriorLabel where
  | purchase (state : HubPriorPurchase.Λ)
  | coverage (state : HubPriorCoverage.Λ)
  | finish
  deriving Fintype

private abbrev HubPriorRegister := HubPriorPurchase.σ × HubPriorCoverage.σ
private abbrev HubPriorCode := StackMachineTag.Program HubPriorPorts HubPriorSymbol HubPriorLabel HubPriorRegister
private def hubPriorInitial : HubPriorRegister := (HubPriorPurchase.initialState,HubPriorCoverage.initialState)

private def hubPriorLow : Fin 353 ↪ HubPriorPorts := Fin.castAddEmb 43
private def hubPriorHigh : Fin 43 ↪ HubPriorPorts := Fin.natAddEmb 353
private def hubPriorCoveragePortNumber (i : Fin 43) : ℕ :=
  if i.val=38 then 53 else if i.val=39 then 243 else 353+i.val
private def hubPriorCoveragePort (i : Fin 43) : HubPriorPorts :=
  ⟨hubPriorCoveragePortNumber i,by
    unfold hubPriorCoveragePortNumber
    have width := i.isLt
    split <;> (try split) <;> omega⟩
private def hubPriorCoverageSlots : Fin 43 ↪ HubPriorPorts where
  toFun := hubPriorCoveragePort
  inj' := by
    intro a b same
    have values : hubPriorCoveragePortNumber a=hubPriorCoveragePortNumber b := congrArg Fin.val same
    have aRange := a.isLt
    have bRange := b.isLt
    apply Fin.ext
    unfold hubPriorCoveragePortNumber at values
    repeat (first | omega | split at values)

private def hubPriorPurchaseTag : StackMachineTag HubPriorSymbol HubPriorSymbol
    HubPriorPurchase.Λ HubPriorLabel HubPriorPurchase.σ HubPriorRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (state,HubPriorCoverage.initialState)
  readRegister := Prod.fst
  writeLabel := .purchase
  read_written_symbol _ := rfl
  read_written_register _ := rfl
private def hubPriorCoverageTag : StackMachineTag HubPriorSymbol HubPriorSymbol
    HubPriorCoverage.Λ HubPriorLabel HubPriorCoverage.σ HubPriorRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (HubPriorPurchase.initialState,state)
  readRegister := Prod.snd
  writeLabel := .coverage
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hubPriorProgram : HubPriorLabel → HubPriorCode
  | .purchase state => StackIndexEmbedding.statement hubPriorLow <|
      hubPriorPurchaseTag.returningStatement (.coverage HubPriorCoverage.main) (HubPriorPurchase.m state)
  | .coverage state => StackIndexEmbedding.statement hubPriorCoverageSlots <|
      hubPriorCoverageTag.returningStatement .finish (HubPriorCoverage.m state)
  | .finish => halt

/-- Use live purchased rows and the original graph archive to test the request frontier. -/
abbrev steinerUnaryLateHubPriorMachine : FinTM2 where
  K := HubPriorPorts
  k₀ := hubPriorLow HubPriorPurchase.k₀
  k₁ := hubPriorHigh 37
  Γ _ := HubPriorSymbol
  Λ := HubPriorLabel
  σ := HubPriorRegister
  main := .purchase HubPriorPurchase.main
  initialState := hubPriorInitial
  m := hubPriorProgram

private abbrev HubPriorHost := steinerUnaryLateHubPriorMachine
private abbrev HubPriorTapes := HubPriorPorts → HubPriorWord
private abbrev HubPriorLower := Fin 353 → HubPriorWord
private abbrev HubPriorUpper := Fin 43 → HubPriorWord
private structure HubPriorFields where
  queue : HubPriorWord := []
  raw : HubPriorWord := []
  answer : HubPriorWord := []
  original : HubPriorWord := []

private def hubPriorUpper (f : HubPriorFields) : HubPriorUpper := fun i =>
  if i=0 then f.queue else if i=3 then f.raw else if i=37 then f.answer else if i=40 then f.original else []
private def hubPriorTapes (lower : HubPriorLower) (upper : HubPriorFields) : HubPriorTapes :=
  Fin.addCases lower (hubPriorUpper upper)
private def hubPriorCfg (label : Option HubPriorLabel) (lower : HubPriorLower) (upper : HubPriorFields) : HubPriorHost.Cfg :=
  ⟨label,hubPriorInitial,hubPriorTapes lower upper⟩
private abbrev HubPriorRun (first last : HubPriorHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime HubPriorHost.step first (some last) ticks

/-- Supply the original graph, prior ordered hub legs, and the next directed queries. -/
def steinerUnaryLateHubPriorStart (graph incoming outgoing query graphSuffix : HubPriorWord) : HubPriorHost.Cfg :=
  hubPriorCfg (some HubPriorHost.main) (steinerUnaryLateHubPurchaseStart graph incoming outgoing graphSuffix).stk {queue := query}

/-- Preserve the computed purchases and return the next reachability flags and query continuation. -/
def steinerUnaryLateHubPriorHalted (lower : HubPriorLower) (raw original answer suffix : HubPriorWord) : HubPriorHost.Cfg :=
  hubPriorCfg none lower {raw,original,answer,queue := suffix}

private def hubPriorThen {first middle last : HubPriorHost.Cfg} {x y : ℕ}
    (before : HubPriorRun first middle x) (after : HubPriorRun middle last y) :
    HubPriorRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem hubPriorAtLow (s : HubPriorLower) (f : HubPriorFields) (i : Fin 353) :
    hubPriorTapes s f (hubPriorLow i)=s i := by simp [hubPriorTapes,hubPriorLow,Fin.castAddEmb_apply]
private theorem hubPriorAtHigh (s : HubPriorLower) (f : HubPriorFields) (i : Fin 43) :
    hubPriorTapes s f (hubPriorHigh i)=hubPriorUpper f i := by simp [hubPriorTapes,hubPriorHigh]

private theorem hubPriorTapesExt (a b : HubPriorTapes)
    (left : ∀ i, a (hubPriorLow i)=b (hubPriorLow i)) (right : ∀ i, a (hubPriorHigh i)=b (hubPriorHigh i)) : a=b := by
  funext p
  exact Fin.addCases (motive := fun p => a p=b p) left right p

private theorem hubPriorSelectAway (i : Fin 43) (j : Fin 353) : hubPriorHigh i≠hubPriorLow j := by
  intro same
  have values : 353+i.val=j.val := congrArg Fin.val same
  omega

set_option maxRecDepth 4096 in
/-- Describe the exact input tapes before any prior purchases or coverage queries run. -/
theorem steinerUnaryLateHubPriorStart_stk (graph incoming outgoing queue suffix : HubPriorWord) :
    (steinerUnaryLateHubPriorStart graph incoming outgoing queue suffix).stk=fun p =>
      if p=52 then suffix else if p=63 then incoming else if p=236 then outgoing else if p=346 then graph
      else if p=353 then queue else [] := by
  let lower : HubPriorLower := (steinerUnaryLateHubPurchaseStart graph incoming outgoing suffix).stk
  change hubPriorTapes lower {queue}=_
  apply hubPriorTapesExt
  · intro i
    have atTail : hubPriorLow i=52 ↔ i=52 := by
      change hubPriorLow i=hubPriorLow 52 ↔ i=52
      exact hubPriorLow.injective.eq_iff
    have atIncoming : hubPriorLow i=63 ↔ i=63 := by
      change hubPriorLow i=hubPriorLow 63 ↔ i=63
      exact hubPriorLow.injective.eq_iff
    have atOutgoing : hubPriorLow i=236 ↔ i=236 := by
      change hubPriorLow i=hubPriorLow 236 ↔ i=236
      exact hubPriorLow.injective.eq_iff
    have atGraph : hubPriorLow i=346 ↔ i=346 := by
      change hubPriorLow i=hubPriorLow 346 ↔ i=346
      exact hubPriorLow.injective.eq_iff
    have other : hubPriorLow i≠353 := (hubPriorSelectAway 0 i).symm
    have known : lower i=if i=52 then suffix else if i=63 then incoming else if i=236 then outgoing
        else if i=346 then graph else [] := congrFun (steinerUnaryLateHubPurchaseStart_stk graph incoming outgoing suffix) i
    simp only [hubPriorAtLow,known,atTail,atIncoming,atOutgoing,atGraph,other,ite_false]
  · intro i
    have awayTail : hubPriorHigh i≠52 := hubPriorSelectAway i 52
    have awayIncoming : hubPriorHigh i≠63 := hubPriorSelectAway i 63
    have awayOutgoing : hubPriorHigh i≠236 := hubPriorSelectAway i 236
    have awayGraph : hubPriorHigh i≠346 := hubPriorSelectAway i 346
    have atQueue : hubPriorHigh i=353 ↔ i=0 := by
      change hubPriorHigh i=hubPriorHigh 0 ↔ i=0
      exact hubPriorHigh.injective.eq_iff
    simp only [hubPriorAtHigh,hubPriorUpper,awayTail,awayIncoming,awayOutgoing,awayGraph,atQueue,ite_false,ite_self]

set_option maxRecDepth 4096 in
/-- Install the full graph before computing the prior purchases. -/
theorem steinerUnaryLateHubPriorStart_set_raw (graph incoming outgoing queue suffix word : HubPriorWord) :
    Function.update (steinerUnaryLateHubPriorStart graph incoming outgoing queue suffix).stk 346 word=
      (steinerUnaryLateHubPriorStart word incoming outgoing queue suffix).stk := by
  let original : HubPriorLower := (steinerUnaryLateHubPurchaseStart graph incoming outgoing suffix).stk
  let replaced : HubPriorLower := (steinerUnaryLateHubPurchaseStart word incoming outgoing suffix).stk
  let fields : HubPriorFields := {queue}
  change Function.update (hubPriorTapes original fields) (hubPriorLow 346) word=
    hubPriorTapes replaced fields
  have moved : Function.update (hubPriorTapes original fields) (hubPriorLow 346) word=
      hubPriorTapes (Function.update original 346 word) fields :=
    StackIndexEmbedding.update_addCases_left (m:=353) (n:=43) (A:=HubPriorWord)
      original (hubPriorUpper fields) 346 word
  exact moved.trans (congrArg (fun lower : HubPriorLower => hubPriorTapes lower fields)
    (steinerUnaryLateHubPurchaseStart_set_raw graph incoming outgoing suffix word))

/-- The supplied query word enters on tape 353. -/
theorem steinerUnaryLateHubPriorStart_queue (graph incoming outgoing queue suffix : HubPriorWord) :
    (steinerUnaryLateHubPriorStart graph incoming outgoing queue suffix).stk 353=queue := by
  change hubPriorTapes (steinerUnaryLateHubPurchaseStart graph incoming outgoing suffix).stk {queue} (hubPriorHigh 0)=_
  rw [hubPriorAtHigh]
  rfl

/-- The native query queue can be installed without rewriting the graph or prior leg tapes. -/
theorem steinerUnaryLateHubPriorStart_set_queue (graph incoming outgoing queue next suffix : HubPriorWord) :
    Function.update (steinerUnaryLateHubPriorStart graph incoming outgoing queue suffix).stk 353 next=
      (steinerUnaryLateHubPriorStart graph incoming outgoing next suffix).stk := by
  let old := (steinerUnaryLateHubPurchaseStart graph incoming outgoing suffix).stk
  change Function.update (hubPriorTapes old {queue}) (hubPriorHigh 0) next=
    hubPriorTapes old {queue := next}
  funext p
  refine Fin.addCases (motive := fun p => Function.update (hubPriorTapes old {queue}) (hubPriorHigh 0) next p=
    hubPriorTapes old {queue := next} p) ?_ ?_ p
  · intro i
    have apart : hubPriorLow i≠hubPriorHigh 0 := by
      intro same
      have vals : i.val=353 := congrArg Fin.val same
      omega
    change Function.update (hubPriorTapes old {queue}) (hubPriorHigh 0) next (hubPriorLow i)=
      hubPriorTapes old {queue := next} (hubPriorLow i)
    simp only [Function.update_of_ne apart,hubPriorAtLow]
  · intro i
    change Function.update (hubPriorTapes old {queue}) (hubPriorHigh 0) next (hubPriorHigh i)=
      hubPriorTapes old {queue := next} (hubPriorHigh i)
    by_cases same : i=0
    · subst i
      rw [Function.update_self,hubPriorAtHigh]
      rfl
    · have apart : hubPriorHigh i≠hubPriorHigh 0 := fun eq => same (hubPriorHigh.injective eq)
      simp only [Function.update_of_ne apart,hubPriorAtHigh,hubPriorUpper,same,ite_false]

/-- The returned vector of exact reachability flags is on tape 390. -/
theorem steinerUnaryLateHubPriorHalted_flags (lower : HubPriorLower) (raw original answer suffix : HubPriorWord) :
    (steinerUnaryLateHubPriorHalted lower raw original answer suffix).stk 390=answer := by
  change hubPriorTapes lower {raw,original,answer,queue := suffix} (hubPriorHigh 37)=_
  rw [hubPriorAtHigh]
  rfl

private theorem hubPriorMountLow (s : HubPriorLower) (f : HubPriorFields) :
    StackIndexEmbedding.tapesAt hubPriorLow (fun i => (s i).map id) (hubPriorTapes (fun _ => []) f)=hubPriorTapes s f := by
  apply StackIndexEmbedding.tapesAt_map_id _ s _ _ (fun i => (hubPriorAtLow s f i).symm)
  intro p outside
  apply Fin.addCases (motive := fun p => (∀ i, hubPriorLow i≠p) → hubPriorTapes (fun _ => []) f p=hubPriorTapes s f p) ?_ ?_ p outside
  · intro i missing
    exact (missing i rfl).elim
  · intro i _
    rw [show Fin.natAdd 353 i=hubPriorHigh i from rfl,hubPriorAtHigh,hubPriorAtHigh]

private theorem hubPriorMountCoverage (s : HubPriorLower) (f : HubPriorFields) (t : Fin 43 → HubPriorWord)
    (atSlots : ∀ i, t i=hubPriorTapes s f (hubPriorCoverageSlots i)) :
    StackIndexEmbedding.tapesAt hubPriorCoverageSlots (fun i => (t i).map id) (hubPriorTapes s {})=hubPriorTapes s f := by
  apply StackIndexEmbedding.tapesAt_map_id _ t _ _ atSlots
  intro p outside
  apply Fin.addCases (motive := fun p => (∀ i, hubPriorCoverageSlots i≠p) → hubPriorTapes s {} p=hubPriorTapes s f p) ?_ ?_ p outside
  · intro i _
    rw [show Fin.castAdd 43 i=hubPriorLow i from rfl,hubPriorAtLow,hubPriorAtLow]
  · intro i missing
    rw [show Fin.natAdd 353 i=hubPriorHigh i from rfl,hubPriorAtHigh,hubPriorAtHigh]
    have no0 : i≠0 := fun same => missing 0 (by rw [same]; rfl)
    have no3 : i≠3 := fun same => missing 3 (by rw [same]; rfl)
    have no37 : i≠37 := fun same => missing 37 (by rw [same]; rfl)
    have no40 : i≠40 := fun same => missing 40 (by rw [same]; rfl)
    simp only [hubPriorUpper,no0,no3,no37,no40,ite_false]

private noncomputable def hubPriorRunPurchase {n : ℕ} (graph incoming outgoing : List (HubPriorArc n))
    (queue suffix : HubPriorWord) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let left := encodeSteinerUnaryCutRowStream incoming
    let right := encodeSteinerUnaryCutRowStream outgoing
    let last := steinerUnaryLateHubPurchaseFinal graph incoming outgoing suffix
    HubPriorRun (steinerUnaryLateHubPriorStart raw left right queue suffix)
      (hubPriorCfg (some (.coverage HubPriorCoverage.main)) last.stk {queue})
      (steinerUnaryLateHubPurchaseClock.eval (raw.length+left.length+right.length)) := by
  intro raw left right last
  let first := steinerUnaryLateHubPurchaseStart raw left right suffix
  let resume := HubPriorLabel.coverage HubPriorCoverage.main
  let extra := hubPriorTapes (fun _ => []) {queue}
  let mount := StackIndexEmbedding.mountedReturn hubPriorLow hubPriorPurchaseTag resume extra
  have child := StackIndexEmbedding.mountedReturn_run hubPriorLow hubPriorPurchaseTag resume extra
    (base := HubPriorPurchase.m) (host := hubPriorProgram) (fun _ => rfl) (steinerUnaryLateHubPurchaseMachine_run graph incoming outgoing suffix)
  have entered : mount first=steinerUnaryLateHubPriorStart raw left right queue suffix := by
    apply congrArg (fun t : HubPriorTapes => (⟨some HubPriorHost.main,hubPriorInitial,t⟩ : HubPriorHost.Cfg))
    exact hubPriorMountLow first.stk {queue}
  have returned : mount last=hubPriorCfg (some resume) last.stk {queue} := by
    apply congrArg (fun t : HubPriorTapes => (⟨some resume,hubPriorInitial,t⟩ : HubPriorHost.Cfg))
    exact hubPriorMountLow last.stk {queue}
  change HubPriorRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private noncomputable def hubPriorRunCoverage {n : ℕ} (graph bought queries : List (HubPriorArc n)) (s : HubPriorLower)
    (archiveLive : s 53=(steinerUnarySccConnectorGraphWord graph).reverse)
    (boughtLive : s 243=encodeSteinerUnaryCutRowStream bought) (querySuffix : HubPriorWord) :
    let archive := (steinerUnarySccConnectorGraphWord graph).reverse
    let selected := encodeSteinerUnaryCutRowStream bought
    let queue := encodeSteinerUnaryGraphReachBatch queries querySuffix
    let original := encodeSteinerUnaryCutRowStream graph
    let raw := steinerUnarySccConnectorGraphWord bought
    let answer := steinerUnaryGraphReachBatchAnswer bought queries
    HubPriorRun (hubPriorCfg (some (.coverage HubPriorCoverage.main)) s {queue})
      (hubPriorCfg (some .finish) s {queue := querySuffix,original,raw,answer})
      (steinerUnaryLateHubCoverageClock.eval (archive.length+selected.length+(encodeSteinerUnaryCutRowStream queries).length)) := by
  intro archive selected queue original raw answer
  let first := steinerUnaryLateHubCoverageStart archive selected queue
  let last := steinerUnaryLateHubCoverageHalted archive selected original raw answer querySuffix
  let extra := hubPriorTapes s {}
  let mount := StackIndexEmbedding.mountedReturn hubPriorCoverageSlots hubPriorCoverageTag .finish extra
  have child := StackIndexEmbedding.mountedReturn_run hubPriorCoverageSlots hubPriorCoverageTag .finish extra
    (base := HubPriorCoverage.m) (host := hubPriorProgram) (fun _ => rfl) (steinerUnaryLateHubCoverageMachine_run graph bought queries querySuffix)
  have atArchive (f : HubPriorFields) : hubPriorTapes s f (hubPriorCoverageSlots 38)=archive := by
    change hubPriorTapes s f (hubPriorLow 53)=_
    rw [hubPriorAtLow]
    exact archiveLive
  have atBought (f : HubPriorFields) : hubPriorTapes s f (hubPriorCoverageSlots 39)=selected := by
    change hubPriorTapes s f (hubPriorLow 243)=_
    rw [hubPriorAtLow]
    exact boughtLive
  have atHigher (f : HubPriorFields) (i : Fin 43) (other : i≠38 ∧ i≠39) :
      hubPriorTapes s f (hubPriorCoverageSlots i)=hubPriorUpper f i := by
    have noArchive : i.val≠38 := fun same => other.1 (Fin.ext same)
    have noBought : i.val≠39 := fun same => other.2 (Fin.ext same)
    have same : hubPriorCoverageSlots i=hubPriorHigh i := by
      apply Fin.ext
      change hubPriorCoveragePortNumber i=353+i.val
      simp only [hubPriorCoveragePortNumber,noArchive,noBought,ite_false]
    rw [same,hubPriorAtHigh]
  have entered : mount first=hubPriorCfg (some (.coverage HubPriorCoverage.main)) s {queue} := by
    apply congrArg (fun t : HubPriorTapes => (⟨some (.coverage HubPriorCoverage.main),hubPriorInitial,t⟩ : HubPriorHost.Cfg))
    apply hubPriorMountCoverage s {queue} first.stk
    intro i
    by_cases ar : i=38
    · subst i
      exact (atArchive _).symm
    · by_cases buy : i=39
      · subst i
        exact (atBought _).symm
      · rw [atHigher _ _ ⟨ar,buy⟩]
        fin_cases i <;> first | rfl | contradiction
  have returned : mount last=hubPriorCfg (some .finish) s {queue := querySuffix,original,raw,answer} := by
    apply congrArg (fun t : HubPriorTapes => (⟨some .finish,hubPriorInitial,t⟩ : HubPriorHost.Cfg))
    apply hubPriorMountCoverage s {queue := querySuffix,original,raw,answer} last.stk
    intro i
    by_cases ar : i=38
    · subst i
      exact (atArchive _).symm
    · by_cases buy : i=39
      · subst i
        exact (atBought _).symm
      · rw [atHigher _ _ ⟨ar,buy⟩]
        fin_cases i <;> first | rfl | contradiction
  change HubPriorRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private theorem hubPriorClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- Bound the native purchases and reachability checks in the input word lengths. -/
noncomputable def steinerUnaryLateHubPriorClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryLateHubPurchaseClock+steinerUnaryLateHubCoverageClock.comp (Polynomial.C 4*X^3+Polynomial.C 8*X^2+X)+Polynomial.C 1

/-- The exact final state for the typed ordered legs and original request stream. -/
noncomputable def steinerUnaryLateHubPriorFinal {n : ℕ} (graph incoming outgoing queries : List (HubPriorArc n))
    (graphSuffix querySuffix : HubPriorWord) : HubPriorHost.Cfg :=
  let prior := steinerUnaryLateHubPurchaseFinal graph incoming outgoing graphSuffix
  let purchased := steinerUnaryLateHubPurchaseRows graph incoming outgoing
  steinerUnaryLateHubPriorHalted prior.stk (steinerUnarySccConnectorGraphWord purchased) (encodeSteinerUnaryCutRowStream graph)
    (steinerUnaryGraphReachBatchAnswer purchased queries) querySuffix

/-- Test the next requests against the original purchases accumulated for the supplied hub legs. -/
noncomputable def steinerUnaryLateHubPriorMachine_run {n : ℕ} (graph incoming outgoing queries : List (HubPriorArc n))
    (graphSuffix querySuffix : HubPriorWord) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let left := encodeSteinerUnaryCutRowStream incoming
    let right := encodeSteinerUnaryCutRowStream outgoing
    let query := encodeSteinerUnaryGraphReachBatch queries querySuffix
    let result := steinerUnaryLateHubPurchaseFinal graph incoming outgoing graphSuffix
    let bought := steinerUnaryLateHubPurchaseRows graph incoming outgoing
    let answer := steinerUnaryGraphReachBatchAnswer bought queries
    let size := raw.length+left.length+right.length+(encodeSteinerUnaryCutRowStream queries).length
    HubPriorRun (steinerUnaryLateHubPriorStart raw left right query graphSuffix)
      (steinerUnaryLateHubPriorHalted result.stk (steinerUnarySccConnectorGraphWord bought) (encodeSteinerUnaryCutRowStream graph) answer querySuffix)
      (steinerUnaryLateHubPriorClock.eval size) := by
  intro raw left right query result bought answer size
  have purchases := hubPriorRunPurchase graph incoming outgoing query graphSuffix
  have fields := steinerUnaryLateHubPurchaseFinal_archive graph incoming outgoing graphSuffix
  have archive : result.stk 53=raw.reverse := fields.1
  have paid : result.stk 243=encodeSteinerUnaryCutRowStream bought := fields.2
  have covered := hubPriorRunCoverage graph bought queries result.stk archive paid querySuffix
  let output : HubPriorFields :=
    { raw := steinerUnarySccConnectorGraphWord bought
      original := encodeSteinerUnaryCutRowStream graph
      answer
      queue := querySuffix }
  have halt : HubPriorRun (hubPriorCfg (some .finish) result.stk output)
      (steinerUnaryLateHubPriorHalted result.stk output.raw output.original output.answer querySuffix) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := hubPriorThen (hubPriorThen purchases covered) halt
  have dim : n≤size := by
    have header : raw.length=n+1+(encodeSteinerUnaryCutRowStream graph).length := steinerUnarySccConnectorGraphWord_length graph
    dsimp only [size]
    omega
  have wordWidth : (encodeSteinerUnaryCutRowStream bought).length≤4*size^3+8*size^2 := by
    calc
      _ ≤ 4*n*(2*n+n^2) := steinerUnaryLateHubPurchaseRows_encoded_length_le graph incoming outgoing
      _ = 4*n^3+8*n^2 := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left dim 3))
        (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left dim 2))
  have firstFit : raw.length+left.length+right.length≤size := Nat.le_add_right _ _
  have lastFit : raw.reverse.length+(encodeSteinerUnaryCutRowStream bought).length+(encodeSteinerUnaryCutRowStream queries).length≤
      4*size^3+8*size^2+size := by
    rw [List.length_reverse]
    dsimp only [size] at *
    omega
  have firstTick : steinerUnaryLateHubPurchaseClock.eval (raw.length+left.length+right.length)≤steinerUnaryLateHubPurchaseClock.eval size :=
    hubPriorClockMono _ firstFit
  have lastTick : steinerUnaryLateHubCoverageClock.eval
      (raw.reverse.length+(encodeSteinerUnaryCutRowStream bought).length+(encodeSteinerUnaryCutRowStream queries).length)≤
      steinerUnaryLateHubCoverageClock.eval (4*size^3+8*size^2+size) := hubPriorClockMono _ lastFit
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change steinerUnaryLateHubPurchaseClock.eval (raw.length+left.length+right.length)+
    steinerUnaryLateHubCoverageClock.eval (raw.reverse.length+(encodeSteinerUnaryCutRowStream bought).length+
      (encodeSteinerUnaryCutRowStream queries).length)+1≤steinerUnaryLateHubPriorClock.eval size
  simp only [steinerUnaryLateHubPriorClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_comp,
    Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
