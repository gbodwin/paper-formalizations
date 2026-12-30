import OnlineReachabilityPreservers.SteinerUnaryLateHubStepMachine

/-! Feed the exact seed router's original graph and request to the hub admission step. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalHubStepArc (n : ℕ) := Fin n × Fin n
private abbrev OriginalHubStepSymbol := SteinerGraphSeedStartSymbol
private abbrev OriginalHubStepWord := List OriginalHubStepSymbol
private abbrev OriginalHubStepDecision (height : ℕ) := steinerUnaryOriginalLateDecisionMachine height
private abbrev OriginalHubStepPurchase := steinerUnaryLateHubStepMachine
private abbrev OriginalHubStepPorts := Fin (404+(57+1))

private instance : Fintype OriginalHubStepSymbol := OriginalHubStepPurchase.Γk₀Fin
private instance : Fintype (OriginalHubStepDecision 0).Λ := (OriginalHubStepDecision 0).ΛFin
private instance : Fintype (OriginalHubStepDecision 0).σ := (OriginalHubStepDecision 0).σFin
private instance : Fintype OriginalHubStepPurchase.Λ := OriginalHubStepPurchase.ΛFin
private instance : Fintype OriginalHubStepPurchase.σ := OriginalHubStepPurchase.σFin

private inductive OriginalHubStepLabel where
  | decision (state : (OriginalHubStepDecision 0).Λ)
  | copy | restore
  | purchase (state : OriginalHubStepPurchase.Λ)
  | finish
  deriving Fintype

private abbrev OriginalHubStepRegister := Option OriginalHubStepSymbol × (OriginalHubStepDecision 0).σ × OriginalHubStepPurchase.σ
private abbrev OriginalHubStepCode := StackMachineTag.Program OriginalHubStepPorts OriginalHubStepSymbol OriginalHubStepLabel OriginalHubStepRegister
private def originalHubStepInitial : OriginalHubStepRegister :=
  (none,(OriginalHubStepDecision 0).initialState,OriginalHubStepPurchase.initialState)
private def originalHubStepRecord (seen : Option OriginalHubStepSymbol) : OriginalHubStepRegister := (seen,originalHubStepInitial.2)

private def originalHubStepLow : Fin 404 ↪ OriginalHubStepPorts := Fin.castAddEmb (57+1)
private def originalHubStepHigh : Fin 57 ↪ OriginalHubStepPorts := (Fin.castAddEmb 1).trans (Fin.natAddEmb 404)
private def originalHubStepDecisionPortNumber (port : Fin 57) : ℕ :=
  if port.val=48 then 396 else if port.val=50 then 397 else 404+port.val
private def originalHubStepDecisionPort (port : Fin 57) : OriginalHubStepPorts :=
  ⟨originalHubStepDecisionPortNumber port,by
    unfold originalHubStepDecisionPortNumber
    have fits := port.isLt
    split <;> (try split) <;> omega⟩
private def originalHubStepDecisionSlots : Fin 57 ↪ OriginalHubStepPorts where
  toFun := originalHubStepDecisionPort
  inj' := by
    intro a b equal
    have values : originalHubStepDecisionPortNumber a=originalHubStepDecisionPortNumber b := congrArg Fin.val equal
    have aFits := a.isLt
    have bFits := b.isLt
    apply Fin.ext
    unfold originalHubStepDecisionPortNumber at values
    repeat (first | omega | split at values)

private def originalHubStepDecisionTag : StackMachineTag OriginalHubStepSymbol OriginalHubStepSymbol
    (OriginalHubStepDecision 0).Λ OriginalHubStepLabel (OriginalHubStepDecision 0).σ OriginalHubStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,state,OriginalHubStepPurchase.initialState)
  readRegister := fun state => state.2.1
  writeLabel := .decision
  read_written_symbol _ := rfl
  read_written_register _ := rfl
private def originalHubStepPurchaseTag : StackMachineTag OriginalHubStepSymbol OriginalHubStepSymbol
    OriginalHubStepPurchase.Λ OriginalHubStepLabel OriginalHubStepPurchase.σ OriginalHubStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,(OriginalHubStepDecision 0).initialState,state)
  readRegister := fun state => state.2.2
  writeLabel := .purchase
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalHubStepCopy : StackWordCopy OriginalHubStepPorts OriginalHubStepSymbol OriginalHubStepLabel OriginalHubStepRegister where
  source := originalHubStepHigh 49
  scratch := 461
  destination := originalHubStepLow 346
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some (.purchase OriginalHubStepPurchase.main)
  initial := originalHubStepInitial
  record := originalHubStepRecord
  read := Prod.fst
  read_record _ := rfl

private def originalHubStepProgram (height : ℕ) : OriginalHubStepLabel → OriginalHubStepCode
  | .decision state => StackIndexEmbedding.statement originalHubStepDecisionSlots <|
      originalHubStepDecisionTag.returningStatement .copy ((OriginalHubStepDecision height).m state)
  | .copy => originalHubStepCopy.scanCode
  | .restore => originalHubStepCopy.restorePart.code
  | .purchase state => StackIndexEmbedding.statement originalHubStepLow <|
      originalHubStepPurchaseTag.returningStatement .finish (OriginalHubStepPurchase.m state)
  | .finish => halt

/-- Decode the original finite tape and request, then check and emit the actual late hub legs. -/
abbrev steinerUnaryOriginalLateHubStepMachine (height : ℕ) : FinTM2 where
  K := OriginalHubStepPorts
  k₀ := originalHubStepHigh 56
  k₁ := originalHubStepLow OriginalHubStepPurchase.k₁
  Γ _ := OriginalHubStepSymbol
  Λ := OriginalHubStepLabel
  σ := OriginalHubStepRegister
  main := .decision (OriginalHubStepDecision height).main
  initialState := originalHubStepInitial
  m := originalHubStepProgram height

private abbrev OriginalHubStepHost := steinerUnaryOriginalLateHubStepMachine
private abbrev OriginalHubStepLower := Fin 404 → OriginalHubStepWord
private abbrev OriginalHubStepUpper := Fin 57 → OriginalHubStepWord
private abbrev OriginalHubStepTapes := OriginalHubStepPorts → OriginalHubStepWord
private def originalHubStepStored (decision : OriginalHubStepUpper) (i : Fin 57) : OriginalHubStepWord :=
  if i=48 ∨ i=50 then [] else decision i
private def originalHubStepTapes (lower : OriginalHubStepLower) (decision : OriginalHubStepUpper) : OriginalHubStepTapes :=
  Fin.addCases lower (Fin.addCases (originalHubStepStored decision) (fun _ => []))
private def originalHubStepCfg (height : ℕ) (label : Option OriginalHubStepLabel) (lower : OriginalHubStepLower)
    (decision : OriginalHubStepUpper) : (OriginalHubStepHost height).Cfg := ⟨label,originalHubStepInitial,originalHubStepTapes lower decision⟩
private abbrev OriginalHubStepRun {height : ℕ} (first last : (OriginalHubStepHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (OriginalHubStepHost height).step first (some last) ticks

/-- Supply one original graph and tape frame, with the prior chronological leg histories. -/
def steinerUnaryOriginalLateHubStepStart (height : ℕ) (input incoming outgoing graphSuffix : OriginalHubStepWord) :
    (OriginalHubStepHost height).Cfg :=
  ⟨some (OriginalHubStepHost height).main,originalHubStepInitial,
    fun p => if p=52 then graphSuffix else if p=63 then incoming else if p=236 then outgoing else if p=460 then input else []⟩

/-- The decision frame, the two ordered leg histories, and the graph continuation use separate input tapes. -/
theorem steinerUnaryOriginalLateHubStepStart_stk (height : ℕ) (input incoming outgoing graphSuffix : OriginalHubStepWord) :
    (steinerUnaryOriginalLateHubStepStart height input incoming outgoing graphSuffix).stk=fun p =>
      if p=52 then graphSuffix else if p=63 then incoming else if p=236 then outgoing else if p=460 then input else [] := rfl

/-- Preserve the seed status, its payload and the decision archive alongside the native hub-step result. -/
def steinerUnaryOriginalLateHubStepHalted (height : ℕ) (lower : OriginalHubStepLower) (decision : OriginalHubStepUpper) :
    (OriginalHubStepHost height).Cfg := originalHubStepCfg height none lower decision

private def originalHubStepThen {height : ℕ} {first middle last : (OriginalHubStepHost height).Cfg} {x y : ℕ}
    (before : OriginalHubStepRun first middle x) (after : OriginalHubStepRun middle last y) : OriginalHubStepRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem originalHubStepAtLow (lower : OriginalHubStepLower) (decision : OriginalHubStepUpper) (i : Fin 404) :
    originalHubStepTapes lower decision (originalHubStepLow i)=lower i := by
  simp [originalHubStepTapes,originalHubStepLow,Fin.castAddEmb_apply]

private theorem originalHubStepAtHigh (lower : OriginalHubStepLower) (decision : OriginalHubStepUpper) (i : Fin 57) :
    originalHubStepTapes lower decision (originalHubStepHigh i)=originalHubStepStored decision i := by
  change Fin.addCases (motive := fun _ => OriginalHubStepWord) lower
    (Fin.addCases (motive := fun _ => OriginalHubStepWord) (originalHubStepStored decision) (fun _ => []))
    (Fin.natAdd 404 (Fin.castAdd 1 i))=_
  rw [Fin.addCases_right,Fin.addCases_left]

private theorem originalHubStepScratch (lower : OriginalHubStepLower) (decision : OriginalHubStepUpper) :
    originalHubStepTapes lower decision 461=[] := by
  change Fin.addCases (motive := fun _ => OriginalHubStepWord) lower
    (Fin.addCases (motive := fun _ => OriginalHubStepWord) (originalHubStepStored decision) (fun _ => []))
    (Fin.natAdd 404 (Fin.natAdd 57 (0 : Fin 1)))=_
  rw [Fin.addCases_right,Fin.addCases_right]

private theorem originalHubStepTapesExt (a b : OriginalHubStepTapes)
    (left : ∀ i, a (originalHubStepLow i)=b (originalHubStepLow i))
    (right : ∀ i, a (originalHubStepHigh i)=b (originalHubStepHigh i)) (scratch : a 461=b 461) : a=b := by
  funext p
  refine Fin.addCases (motive := fun p => a p=b p) left ?_ p
  intro i
  refine Fin.addCases (motive := fun j => a (Fin.natAdd 404 j)=b (Fin.natAdd 404 j)) right ?_ i
  intro i
  have last : i=(0 : Fin 1) := Subsingleton.elim _ _
  rw [last]
  exact scratch

private theorem originalHubStepBanksApart (i : Fin 404) (j : Fin 57) : originalHubStepLow i≠originalHubStepHigh j := by
  intro same
  have values : i.val=404+j.val := congrArg Fin.val same
  omega

set_option maxRecDepth 4096 in
private theorem originalHubStepStartMounted (height : ℕ) (input incoming outgoing graphSuffix : OriginalHubStepWord) :
    originalHubStepTapes (steinerUnaryLateHubStepStart [] incoming outgoing [] [] graphSuffix).stk
      (initList (OriginalHubStepDecision height) input).stk=
      (steinerUnaryOriginalLateHubStepStart height input incoming outgoing graphSuffix).stk := by
  rw [steinerUnaryOriginalLateHubStepStart_stk]
  let lower : OriginalHubStepLower := (steinerUnaryLateHubStepStart [] incoming outgoing [] [] graphSuffix).stk
  let upper : OriginalHubStepUpper := (initList (OriginalHubStepDecision height) input).stk
  change originalHubStepTapes lower upper=_
  apply originalHubStepTapesExt
  · intro i
    have atTail : originalHubStepLow i=52 ↔ i=52 := by
      change originalHubStepLow i=originalHubStepLow 52 ↔ i=52
      exact originalHubStepLow.injective.eq_iff
    have atIncoming : originalHubStepLow i=63 ↔ i=63 := by
      change originalHubStepLow i=originalHubStepLow 63 ↔ i=63
      exact originalHubStepLow.injective.eq_iff
    have atOutgoing : originalHubStepLow i=236 ↔ i=236 := by
      change originalHubStepLow i=originalHubStepLow 236 ↔ i=236
      exact originalHubStepLow.injective.eq_iff
    have awayInput : originalHubStepLow i≠460 := originalHubStepBanksApart i 56
    have known := congrFun (steinerUnaryLateHubStepStart_empty_reply_stk [] incoming outgoing graphSuffix) i
    change lower i=(if i=52 then graphSuffix else if i=63 then incoming else if i=236 then outgoing
      else if i=346 then [] else []) at known
    simp only [originalHubStepAtLow,known,atTail,atIncoming,atOutgoing,awayInput,ite_false,ite_self]
  · intro i
    have awayTail : originalHubStepHigh i≠52 := (originalHubStepBanksApart 52 i).symm
    have awayIncoming : originalHubStepHigh i≠63 := (originalHubStepBanksApart 63 i).symm
    have awayOutgoing : originalHubStepHigh i≠236 := (originalHubStepBanksApart 236 i).symm
    have atInput : originalHubStepHigh i=460 ↔ i=56 := by
      change originalHubStepHigh i=originalHubStepHigh 56 ↔ i=56
      exact originalHubStepHigh.injective.eq_iff
    rw [originalHubStepAtHigh]
    simp only [awayTail,awayIncoming,awayOutgoing,atInput,ite_false]
    by_cases here : i=56
    · subst i
      rfl
    · have blank : upper i=[] := by
        change (initList (OriginalHubStepDecision height) input).stk i=[]
        have different : i≠(OriginalHubStepDecision height).k₀ := here
        simp only [initList,dite_eq_right different]
      simp [originalHubStepStored,blank,here]
  · rw [originalHubStepScratch]
    rfl

private theorem originalHubStepHigher (i : Fin 57) (notRoute : i≠48) (notDemand : i≠50) :
    originalHubStepDecisionSlots i=originalHubStepHigh i := by
  have a : i.val≠48 := fun same => notRoute (Fin.ext same)
  have b : i.val≠50 := fun same => notDemand (Fin.ext same)
  apply Fin.ext
  change originalHubStepDecisionPortNumber i=404+i.val
  simp only [originalHubStepDecisionPortNumber,a,b,ite_false]

private theorem originalHubStepDecisionWiring (lower : OriginalHubStepLower) (decision : OriginalHubStepUpper)
    (route : lower 396=decision 48) (demand : lower 397=decision 50) :
    ∀ i, decision i=originalHubStepTapes lower decision (originalHubStepDecisionSlots i) := by
  intro i
  by_cases routePort : i=48
  · subst i
    change decision 48=originalHubStepTapes lower decision (originalHubStepLow 396)
    rw [originalHubStepAtLow,route]
  · by_cases demandPort : i=50
    · subst i
      change decision 50=originalHubStepTapes lower decision (originalHubStepLow 397)
      rw [originalHubStepAtLow,demand]
    · rw [originalHubStepHigher i routePort demandPort,originalHubStepAtHigh]
      simp only [originalHubStepStored,routePort,demandPort,or_self,ite_false]

private theorem originalHubStepDecisionMount (before after : OriginalHubStepLower) (decision : OriginalHubStepUpper)
    (same : ∀ i, i≠396 → i≠397 → before i=after i)
    (route : after 396=decision 48) (demand : after 397=decision 50) :
    StackIndexEmbedding.tapesAt originalHubStepDecisionSlots (fun i => (decision i).map id)
      (originalHubStepTapes before (fun _ => []))=originalHubStepTapes after decision := by
  apply StackIndexEmbedding.tapesAt_map_id _ decision _ _ (originalHubStepDecisionWiring after decision route demand)
  intro p unused
  apply Fin.addCases (motive := fun p => (∀ i, originalHubStepDecisionSlots i≠p) →
    originalHubStepTapes before (fun _ => []) p=originalHubStepTapes after decision p) ?_ ?_ p unused
  · intro i outside
    rw [show Fin.castAdd (57+1) i=originalHubStepLow i from rfl,originalHubStepAtLow,originalHubStepAtLow]
    exact same i (fun eq => outside 48 (by subst i; rfl)) (fun eq => outside 50 (by subst i; rfl))
  · intro i outside
    apply Fin.addCases (motive := fun i => (∀ j, originalHubStepDecisionSlots j≠Fin.natAdd 404 i) →
      originalHubStepTapes before (fun _ => []) (Fin.natAdd 404 i)=originalHubStepTapes after decision (Fin.natAdd 404 i)) ?_ ?_ i outside
    · intro j missing
      rw [show Fin.natAdd 404 (Fin.castAdd 1 j)=originalHubStepHigh j from rfl,originalHubStepAtHigh,originalHubStepAtHigh]
      by_cases live : j=48 ∨ j=50
      · simp only [originalHubStepStored,live,ite_true]
      · exact (missing j (originalHubStepHigher j (fun h => live (.inl h)) (fun h => live (.inr h)))).elim
    · intro j _
      have one : j=0 := Fin.eq_zero _
      subst j
      rw [show Fin.natAdd 404 (Fin.natAdd 57 (0 : Fin 1))=461 from rfl,originalHubStepScratch,originalHubStepScratch]

private theorem originalHubStepPurchaseMount (lower : OriginalHubStepLower) (decision : OriginalHubStepUpper) :
    StackIndexEmbedding.tapesAt originalHubStepLow (fun i => (lower i).map id) (originalHubStepTapes (fun _ => []) decision)=
      originalHubStepTapes lower decision := by
  apply StackIndexEmbedding.tapesAt_map_id _ lower _ _ (fun i => (originalHubStepAtLow lower decision i).symm)
  intro p outside
  apply Fin.addCases (motive := fun p => (∀ i, originalHubStepLow i≠p) →
    originalHubStepTapes (fun _ => []) decision p=originalHubStepTapes lower decision p) ?_ ?_ p outside
  · intro i no
    exact (no i rfl).elim
  · intro i _
    change Fin.addCases (motive := fun _ => OriginalHubStepWord) (fun _ => [])
      (Fin.addCases (motive := fun _ => OriginalHubStepWord) (originalHubStepStored decision) (fun _ => [])) (Fin.natAdd 404 i)=_
    simp only [originalHubStepTapes,Fin.addCases_right]

private def originalHubStepReply {n : ℕ} (answer : Option (SteinerLateIntervalRoute n)) : OriginalHubStepWord :=
  (answer.map (fun route => steinerUnaryLateIntervalRouteReply route [])).getD []

private noncomputable def originalHubStepDecisionFinal (height : ℕ) {n : ℕ} (graph : List (OriginalHubStepArc n))
    (demand : OriginalHubStepArc n) (tape : List Bool) (suffix : OriginalHubStepWord) : (OriginalHubStepDecision height).Cfg :=
  let mode := steinerUnaryOriginalLateDecisionAnswer height graph demand tape
  let result := steinerUnaryLateSeedStatusAnswer height graph tape
  steinerUnaryOriginalLateDecisionHalted height (originalHubStepReply mode) (steinerUnaryOriginalLateGraph graph).reverse
    (steinerUnaryOriginalLateDemand demand).reverse (steinerLateSeedStatusTag result.1::result.2.1) result.2.2 suffix

private noncomputable def originalHubStepRunDecision (height : ℕ) {n : ℕ} (graph : List (OriginalHubStepArc n))
    (demand : OriginalHubStepArc n) (tape : List Bool) (incoming outgoing graphSuffix decisionSuffix : OriginalHubStepWord) :
    let input := encodeSteinerUnaryOriginalLateDecision graph demand tape decisionSuffix
    let mode := steinerUnaryOriginalLateDecisionAnswer height graph demand tape
    let reply := originalHubStepReply mode
    let archive := (steinerUnaryOriginalLateDemand demand).reverse
    let last := originalHubStepDecisionFinal height graph demand tape decisionSuffix
    let after := steinerUnaryLateHubStepStart [] incoming outgoing reply archive graphSuffix
    OriginalHubStepRun (steinerUnaryOriginalLateHubStepStart height input incoming outgoing graphSuffix)
      (originalHubStepCfg height (some .copy) after.stk last.stk)
      ((steinerUnaryOriginalLateDecisionClock height).eval (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length) := by
  intro input mode reply archive last after
  let before := steinerUnaryLateHubStepStart [] incoming outgoing [] [] graphSuffix
  let first := initList (OriginalHubStepDecision height) input
  let extra := originalHubStepTapes before.stk (fun _ => [])
  let mount := StackIndexEmbedding.mountedReturn originalHubStepDecisionSlots originalHubStepDecisionTag .copy extra
  have child := StackIndexEmbedding.mountedReturn_run originalHubStepDecisionSlots originalHubStepDecisionTag .copy extra
    (base := (OriginalHubStepDecision height).m) (host := originalHubStepProgram height) (fun _ => rfl)
    (steinerUnaryOriginalLateDecisionMachine_run height graph demand tape decisionSuffix)
  have entered : mount first=steinerUnaryOriginalLateHubStepStart height input incoming outgoing graphSuffix := by
    apply congrArg (fun t : OriginalHubStepTapes =>
      (⟨some (OriginalHubStepHost height).main,originalHubStepInitial,t⟩ : (OriginalHubStepHost height).Cfg))
    have shape := steinerUnaryLateHubStepStart_reply [] incoming outgoing [] [] graphSuffix
    exact (originalHubStepDecisionMount before.stk before.stk first.stk (fun _ _ _ => rfl) shape.1 shape.2).trans
      (originalHubStepStartMounted height input incoming outgoing graphSuffix)
  have returned : mount last=originalHubStepCfg height (some .copy) after.stk last.stk := by
    apply congrArg (fun t : OriginalHubStepTapes => (⟨some .copy,originalHubStepInitial,t⟩ : (OriginalHubStepHost height).Cfg))
    have shape := steinerUnaryLateHubStepStart_reply [] incoming outgoing reply archive graphSuffix
    exact originalHubStepDecisionMount before.stk after.stk last.stk
      (steinerUnaryLateHubStepStart_reply_other [] incoming outgoing reply archive graphSuffix) shape.1 shape.2
  change OriginalHubStepRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private theorem originalHubStepSetGraph (lower : OriginalHubStepLower) (decision : OriginalHubStepUpper) (word : OriginalHubStepWord) :
    Function.update (originalHubStepTapes lower decision) (originalHubStepLow 346) word=
      originalHubStepTapes (Function.update lower 346 word) decision := by
  unfold originalHubStepTapes
  exact StackIndexEmbedding.update_addCases_left _ _ _ _

private def originalHubStepCopyGraph (height : ℕ) (raw incoming outgoing reply archive graphSuffix : OriginalHubStepWord)
    (decision : OriginalHubStepUpper) (live : decision 49=raw.reverse) :
    let before := (steinerUnaryLateHubStepStart [] incoming outgoing reply archive graphSuffix).stk
    let ready := (steinerUnaryLateHubStepStart raw incoming outgoing reply archive graphSuffix).stk
    OriginalHubStepRun (originalHubStepCfg height (some .copy) before decision)
      (originalHubStepCfg height (some (.purchase OriginalHubStepPurchase.main)) ready decision) (2*raw.length+2) := by
  intro before ready
  let tapes := originalHubStepTapes before decision
  have source : tapes originalHubStepCopy.source=raw.reverse := by
    change originalHubStepTapes before decision (originalHubStepHigh 49)=_
    rw [originalHubStepAtHigh]
    change decision 49=_
    exact live
  have scratch : tapes originalHubStepCopy.scratch=[] := originalHubStepScratch before decision
  have mounted := originalHubStepCopy.run (host := originalHubStepProgram height) rfl rfl raw.reverse tapes source scratch
  change OriginalHubStepRun (originalHubStepCfg height (some .copy) before decision)
    ⟨some (.purchase OriginalHubStepPurchase.main),originalHubStepInitial,Function.update tapes (originalHubStepLow 346)
      (raw.reverse.reverse++tapes (originalHubStepLow 346))⟩ (2*raw.reverse.length+2) at mounted
  have empty : before 346=[] := by
    have keep := congrFun (steinerUnaryLateHubStepStart_set_raw [] incoming outgoing reply archive graphSuffix []) 346
    simpa only [Function.update_self] using keep.symm
  rw [List.reverse_reverse,List.length_reverse,show tapes (originalHubStepLow 346)=before 346 from originalHubStepAtLow _ _ _,
    empty,List.append_nil] at mounted
  simp only [tapes,originalHubStepSetGraph] at mounted
  have shape : Function.update before 346 raw=ready :=
    steinerUnaryLateHubStepStart_set_raw [] incoming outgoing reply archive graphSuffix raw
  change OriginalHubStepRun (originalHubStepCfg height (some .copy) before decision)
    (originalHubStepCfg height (some (.purchase OriginalHubStepPurchase.main)) (Function.update before 346 raw) decision) _ at mounted
  rw [shape] at mounted
  exact mounted

private noncomputable def originalHubStepRunPurchase (height : ℕ) {n : ℕ} (graph incoming outgoing : List (OriginalHubStepArc n))
    (demand : OriginalHubStepArc n) (mode : Option (SteinerLateIntervalRoute n)) (decision : OriginalHubStepUpper)
    (graphSuffix : OriginalHubStepWord) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let left := encodeSteinerUnaryCutRowStream incoming
    let right := encodeSteinerUnaryCutRowStream outgoing
    let reply := originalHubStepReply mode
    let archive := (steinerUnaryOriginalLateDemand demand).reverse
    let first := steinerUnaryLateHubStepStart raw left right reply archive graphSuffix
    let last := steinerUnaryLateHubStepFinal graph incoming outgoing demand mode graphSuffix
    OriginalHubStepRun (originalHubStepCfg height (some (.purchase OriginalHubStepPurchase.main)) first.stk decision)
      (originalHubStepCfg height (some .finish) last.stk decision)
      (steinerUnaryLateHubStepClock.eval (raw.length+left.length+right.length+archive.length+reply.length)) := by
  intro raw left right reply archive first last
  let extra := originalHubStepTapes (fun _ => []) decision
  let mount := StackIndexEmbedding.mountedReturn originalHubStepLow originalHubStepPurchaseTag .finish extra
  have child := StackIndexEmbedding.mountedReturn_run originalHubStepLow originalHubStepPurchaseTag .finish extra
    (base := OriginalHubStepPurchase.m) (host := originalHubStepProgram height) (fun _ => rfl)
    (steinerUnaryLateHubStepMachine_run graph incoming outgoing demand mode graphSuffix)
  have entered : mount first=originalHubStepCfg height (some (.purchase OriginalHubStepPurchase.main)) first.stk decision := by
    apply congrArg (fun t : OriginalHubStepTapes =>
      (⟨some (.purchase OriginalHubStepPurchase.main),originalHubStepInitial,t⟩ : (OriginalHubStepHost height).Cfg))
    exact originalHubStepPurchaseMount first.stk decision
  have returned : mount last=originalHubStepCfg height (some .finish) last.stk decision := by
    apply congrArg (fun t : OriginalHubStepTapes => (⟨some .finish,originalHubStepInitial,t⟩ : (OriginalHubStepHost height).Cfg))
    exact originalHubStepPurchaseMount last.stk decision
  change OriginalHubStepRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private theorem originalHubStepReplyFits {n : ℕ} (mode : Option (SteinerLateIntervalRoute n)) :
    (originalHubStepReply mode).length≤n+3 := by
  cases mode with
  | none => exact Nat.zero_le _
  | some method =>
    cases method with
    | thin => change 2≤n+3; omega
    | missedThick => change 2≤n+3; omega
    | hub vertex =>
      change (steinerUnaryLateIntervalRouteReply (.hub vertex) []).length≤n+3
      change ((.inr (.inr (.inl true)) : OriginalHubStepSymbol)::
        ((List.replicate vertex.val (steinerGraphSeedWordSymbol (some true))++[steinerGraphSeedWordSymbol none])++[.inl ()])).length≤n+3
      simp only [List.length_cons,List.length_append,List.length_replicate,List.length_nil]
      have fits := vertex.isLt
      omega

private theorem originalHubStepInputLength {n : ℕ} (graph : List (OriginalHubStepArc n))
    (demand : OriginalHubStepArc n) (tape : List Bool) :
    (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length=
      (steinerUnarySccConnectorGraphWord graph).length+tape.length+(steinerUnaryOriginalLateDemand demand).length+3 := by
  change (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length=
    (steinerUnaryOriginalLateGraph graph).length+tape.length+(steinerUnaryOriginalLateDemand demand).length+3
  simp only [encodeSteinerUnaryOriginalLateDecision,encodeSteinerUnaryGraphSeedStart,encodeSteinerUnaryGraphSeedDecoder,
    steinerUnaryOriginalLateGraph,List.length_append,List.length_cons,List.length_nil,List.length_map]
  omega

private theorem originalHubStepClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- A single original graph-and-seed request and the previous hub leg histories have a polynomial bound. -/
noncomputable def steinerUnaryOriginalLateHubStepClock (height : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryOriginalLateDecisionClock height+steinerUnaryLateHubStepClock.comp (Polynomial.C 2*X+Polynomial.C 3)+
    Polynomial.C 2*X+Polynomial.C 3

/-- The exact final chart, including both original-direction leg additions and the seed status. -/
noncomputable def steinerUnaryOriginalLateHubStepFinal (height : ℕ) {n : ℕ}
    (graph incoming outgoing : List (OriginalHubStepArc n)) (demand : OriginalHubStepArc n) (tape : List Bool)
    (graphSuffix decisionSuffix : OriginalHubStepWord) : (OriginalHubStepHost height).Cfg :=
  let mode := steinerUnaryOriginalLateDecisionAnswer height graph demand tape
  let decision := originalHubStepDecisionFinal height graph demand tape decisionSuffix
  let result := steinerUnaryLateHubStepFinal graph incoming outgoing demand mode graphSuffix
  steinerUnaryOriginalLateHubStepHalted height result.stk decision.stk

set_option maxRecDepth 4096 in
/-- The late decision and coverage test give the two actual new chronological hub requests. -/
theorem steinerUnaryOriginalLateHubStepFinal_legs (height : ℕ) {n : ℕ}
    (graph incoming outgoing : List (OriginalHubStepArc n)) (demand : OriginalHubStepArc n) (tape : List Bool)
    (graphSuffix decisionSuffix : OriginalHubStepWord) :
    let mode := steinerUnaryOriginalLateDecisionAnswer height graph demand tape
    let rows := steinerUnaryLateHubStepRows graph incoming outgoing demand mode
    let final := steinerUnaryOriginalLateHubStepFinal height graph incoming outgoing demand tape graphSuffix decisionSuffix
    final.stk 398=encodeSteinerUnaryCutRowStream rows.1 ∧ final.stk 399=encodeSteinerUnaryCutRowStream rows.2 := by
  intro mode rows final
  let lower := steinerUnaryLateHubStepFinal graph incoming outgoing demand mode graphSuffix
  let upper := originalHubStepDecisionFinal height graph demand tape decisionSuffix
  change (originalHubStepTapes lower.stk upper.stk (originalHubStepLow 398)=_) ∧
    (originalHubStepTapes lower.stk upper.stk (originalHubStepLow 399)=_)
  simp only [originalHubStepAtLow]
  exact steinerUnaryLateHubStepFinal_legs graph incoming outgoing demand mode graphSuffix

/-- Run the actual finite-seed late router and pass its live fields to the exact hub admission step. -/
noncomputable def steinerUnaryOriginalLateHubStepMachine_run (height : ℕ) {n : ℕ}
    (graph incoming outgoing : List (OriginalHubStepArc n)) (demand : OriginalHubStepArc n) (tape : List Bool)
    (graphSuffix decisionSuffix : OriginalHubStepWord) :
    let input := encodeSteinerUnaryOriginalLateDecision graph demand tape decisionSuffix
    let left := encodeSteinerUnaryCutRowStream incoming
    let right := encodeSteinerUnaryCutRowStream outgoing
    let mode := steinerUnaryOriginalLateDecisionAnswer height graph demand tape
    let decision := originalHubStepDecisionFinal height graph demand tape decisionSuffix
    let result := steinerUnaryLateHubStepFinal graph incoming outgoing demand mode graphSuffix
    let size := (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length+left.length+right.length
    OriginalHubStepRun (steinerUnaryOriginalLateHubStepStart height input left right graphSuffix)
      (steinerUnaryOriginalLateHubStepHalted height result.stk decision.stk) ((steinerUnaryOriginalLateHubStepClock height).eval size) := by
  intro input left right mode decision result size
  let raw := steinerUnarySccConnectorGraphWord graph
  let archive := (steinerUnaryOriginalLateDemand demand).reverse
  let reply := originalHubStepReply mode
  let inputSize := (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length
  have choose := originalHubStepRunDecision height graph demand tape left right graphSuffix decisionSuffix
  have live : decision.stk 49=raw.reverse := rfl
  have graphCopy := originalHubStepCopyGraph height raw left right reply archive graphSuffix decision.stk live
  have admitted := originalHubStepRunPurchase height graph incoming outgoing demand mode decision.stk graphSuffix
  have halt : OriginalHubStepRun (originalHubStepCfg height (some .finish) result.stk decision.stk)
      (steinerUnaryOriginalLateHubStepHalted height result.stk decision.stk) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := originalHubStepThen (originalHubStepThen (originalHubStepThen choose graphCopy) admitted) halt
  have inputWidth : inputSize=raw.length+tape.length+archive.length+3 := by
    change inputSize=raw.length+tape.length+(steinerUnaryOriginalLateDemand demand).reverse.length+3
    rw [List.length_reverse]
    exact originalHubStepInputLength graph demand tape
  have sizeShape : size=inputSize+left.length+right.length := rfl
  have dim : n≤raw.length := by
    have rawShape : raw.length=n+1+(encodeSteinerUnaryCutRowStream graph).length := steinerUnarySccConnectorGraphWord_length graph
    omega
  have replyFit : reply.length≤n+3 := originalHubStepReplyFits mode
  have rawFit : raw.length≤size := by omega
  have stepFit : raw.length+left.length+right.length+archive.length+reply.length≤2*size+3 := by omega
  have decideTick : (steinerUnaryOriginalLateDecisionClock height).eval inputSize≤(steinerUnaryOriginalLateDecisionClock height).eval size :=
    originalHubStepClockMono _ (by omega)
  have stepTick : steinerUnaryLateHubStepClock.eval (raw.length+left.length+right.length+archive.length+reply.length)≤
      steinerUnaryLateHubStepClock.eval (2*size+3) := originalHubStepClockMono _ stepFit
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change (steinerUnaryOriginalLateDecisionClock height).eval inputSize+(2*raw.length+2)+
    steinerUnaryLateHubStepClock.eval (raw.length+left.length+right.length+archive.length+reply.length)+1≤_
  simp only [steinerUnaryOriginalLateHubStepClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
